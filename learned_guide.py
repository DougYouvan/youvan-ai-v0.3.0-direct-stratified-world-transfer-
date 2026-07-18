"""Deterministic learned guides over the exact three-state theorem memory.

This module trains three small, dependency-free, replaceable models:

1. a sparse logistic statement guide that ranks typed implications by the
   probability that the exact finite verifier will certify them;
2. a multinomial naive-Bayes counterexample guide that proposes operations
   likely to refute false implications;
3. a sparse linear utility guide trained on a declared graph-and-compression
   utility proxy for already verified minimal theorems.

The learned models are advisory only.  Exact finite semantics in
``theory_memory`` remains authoritative.

Python 3.10+; standard library only.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import random
from collections import Counter, defaultdict
from dataclasses import dataclass
from pathlib import Path
from typing import Iterable, Mapping, Sequence

import atlas
import theory_memory as tm

__version__ = "2.5.0"
MODEL_SCHEMA_VERSION = 1
DEFAULT_SEED = 230
UNIVERSE_SIZE = atlas.OPERATION_COUNT


# ---------------------------------------------------------------------------
# Deterministic data partitions
# ---------------------------------------------------------------------------


def premise_group_key(row: Mapping[str, object]) -> str:
    return "|".join(str(value) for value in row["premises"])


def split_name(row: Mapping[str, object]) -> str:
    """Partition by complete premise group, preventing target leakage.

    All candidate targets for the same premise set are assigned to the same
    split.  The split is deterministic and independent of input ordering.
    """

    digest = hashlib.sha256(premise_group_key(row).encode("utf-8")).digest()
    bucket = int.from_bytes(digest[:8], "big") % 100
    if bucket < 70:
        return "train"
    if bucket < 85:
        return "validation"
    return "test"


def classification_rows(traces: Sequence[Mapping[str, object]]) -> tuple[Mapping[str, object], ...]:
    """Return the complete width-one/two candidate matrix.

    Width-three traces in v2.2.0 contain only verified minimal rules and have
    no matched negative population.  They are therefore excluded from the
    supervised theorem/counterexample classifier and used only for external
    scoring examples.
    """

    return tuple(row for row in traces if int(row["premise_width"]) <= 2)


def partition_rows(rows: Sequence[Mapping[str, object]]) -> dict[str, tuple[Mapping[str, object], ...]]:
    result: dict[str, list[Mapping[str, object]]] = {"train": [], "validation": [], "test": []}
    for row in rows:
        result[split_name(row)].append(row)
    return {key: tuple(value) for key, value in result.items()}


# ---------------------------------------------------------------------------
# Typed feature extraction
# ---------------------------------------------------------------------------


def _safe_log_fraction(value: int) -> float:
    return math.log1p(value) / math.log1p(UNIVERSE_SIZE)


def _atom_metadata(atom_id: str) -> tm.AtomSpec:
    return tm.ATOM_BY_ID[atom_id]


def _add(features: dict[str, float], name: str, value: float = 1.0) -> None:
    if value:
        features[name] = features.get(name, 0.0) + float(value)


def statement_features(
    row: Mapping[str, object],
    atom_supports: Mapping[str, int],
) -> dict[str, float]:
    """Compile one implication into a sparse, verifier-blind feature vector.

    The vector may use the support of the premise conjunction and the support
    of each atom, but it never uses premise-target violations, validity, the
    minimal counterexample, or any other exact answer field.
    """

    premises = tuple(str(value) for value in row["premises"])
    target = str(row["target"])
    width = len(premises)
    source_support = int(row["support"])
    target_support = int(row["target_support"])
    premise_supports = [int(atom_supports[premise]) for premise in premises]

    features: dict[str, float] = {"bias": 1.0}
    _add(features, f"width={width}")
    _add(features, "num:source_support", _safe_log_fraction(source_support))
    _add(features, "num:target_support", _safe_log_fraction(target_support))
    _add(features, "num:source_density", source_support / UNIVERSE_SIZE)
    _add(features, "num:target_density", target_support / UNIVERSE_SIZE)
    _add(
        features,
        "num:log_support_ratio",
        max(-1.0, min(1.0, math.log((target_support + 1) / (source_support + 1)) / math.log(UNIVERSE_SIZE + 1))),
    )
    min_premise_support = min(premise_supports)
    max_premise_support = max(premise_supports)
    mean_premise_support = sum(premise_supports) / width
    _add(features, "num:min_premise_support", _safe_log_fraction(min_premise_support))
    _add(features, "num:max_premise_support", _safe_log_fraction(max_premise_support))
    _add(features, "num:mean_premise_support", _safe_log_fraction(round(mean_premise_support)))
    _add(features, "num:premise_overlap", source_support / max(1, min_premise_support))
    _add(features, "necessary:support_bound", 1.0 if source_support <= target_support else -1.0)

    target_spec = _atom_metadata(target)
    _add(features, f"target:{target}")
    _add(features, f"target_kind:{target_spec.kind}")
    _add(features, f"target_field:{target_spec.field}")
    _add(features, f"target_operator:{target_spec.operator}")

    same_field_count = 0
    same_kind_count = 0
    for premise in premises:
        premise_spec = _atom_metadata(premise)
        _add(features, f"premise:{premise}")
        _add(features, f"premise_kind:{premise_spec.kind}")
        _add(features, f"premise_field:{premise_spec.field}")
        _add(features, f"premise_operator:{premise_spec.operator}")
        _add(features, f"pair:{premise}->{target}")
        if premise_spec.field == target_spec.field:
            same_field_count += 1
            _add(features, "relation:same_field")
            if premise_spec.operator in {"eq", "ge"} and target_spec.operator in {"eq", "ge"}:
                pv = int(premise_spec.value)
                tv = int(target_spec.value)
                relation = "eq" if pv == tv else "lt" if pv < tv else "gt"
                _add(features, f"relation:same_field_value_{relation}")
        if premise_spec.kind == target_spec.kind:
            same_kind_count += 1
            _add(features, "relation:same_kind")

    _add(features, "num:same_field_fraction", same_field_count / width)
    _add(features, "num:same_kind_fraction", same_kind_count / width)
    if width == 2:
        p0, p1 = sorted(premises)
        _add(features, f"premise_pair:{p0}&{p1}")
        specs = (_atom_metadata(p0), _atom_metadata(p1))
        if specs[0].field == specs[1].field:
            _add(features, "premise_relation:same_field")
        if specs[0].kind == specs[1].kind:
            _add(features, "premise_relation:same_kind")
    return features


def counterexample_tokens(row: Mapping[str, object]) -> tuple[str, ...]:
    premises = tuple(str(value) for value in row["premises"])
    target = str(row["target"])
    tokens = [f"W:{len(premises)}", f"TARGET:{target}"]
    tokens.extend(f"PREMISE:{premise}" for premise in premises)
    tokens.extend(f"PAIR:{premise}->{target}" for premise in premises)
    if len(premises) == 2:
        tokens.append("PREMISE_PAIR:" + "&".join(sorted(premises)))
    target_spec = _atom_metadata(target)
    tokens.extend((f"TARGET_KIND:{target_spec.kind}", f"TARGET_FIELD:{target_spec.field}"))
    return tuple(tokens)


# ---------------------------------------------------------------------------
# Sparse learned models
# ---------------------------------------------------------------------------


def sigmoid(value: float) -> float:
    if value >= 0:
        z = math.exp(-value)
        return 1.0 / (1.0 + z)
    z = math.exp(value)
    return z / (1.0 + z)


@dataclass
class SparseLogisticGuide:
    weights: dict[str, float]
    threshold: float = 0.5

    def score_features(self, features: Mapping[str, float]) -> float:
        return sigmoid(sum(self.weights.get(name, 0.0) * value for name, value in features.items()))

    def score(self, row: Mapping[str, object], atom_supports: Mapping[str, int]) -> float:
        return self.score_features(statement_features(row, atom_supports))

    def as_dict(self) -> dict[str, object]:
        return {
            "schema_version": MODEL_SCHEMA_VERSION,
            "model_type": "sparse_logistic_implication_guide",
            "version": __version__,
            "threshold": self.threshold,
            "feature_count": len(self.weights),
            "weights": {key: round(value, 12) for key, value in sorted(self.weights.items())},
            "authority": "advisory; exact finite verification remains authoritative",
        }

    @classmethod
    def from_dict(cls, value: Mapping[str, object]) -> "SparseLogisticGuide":
        if value.get("model_type") != "sparse_logistic_implication_guide":
            raise ValueError("not a sparse logistic implication guide")
        return cls(
            weights={str(key): float(weight) for key, weight in dict(value["weights"]).items()},
            threshold=float(value["threshold"]),
        )


def binary_log_loss(labels: Sequence[int], probabilities: Sequence[float]) -> float:
    epsilon = 1e-15
    return sum(
        -(label * math.log(max(epsilon, probability)) + (1 - label) * math.log(max(epsilon, 1 - probability)))
        for label, probability in zip(labels, probabilities)
    ) / max(1, len(labels))


def train_logistic_guide(
    rows: Sequence[Mapping[str, object]],
    atom_supports: Mapping[str, int],
    *,
    seed: int = DEFAULT_SEED,
    epochs: int = 18,
    learning_rate: float = 0.45,
    l2: float = 2e-5,
) -> tuple[SparseLogisticGuide, dict[str, object]]:
    examples = [
        (statement_features(row, atom_supports), 1 if bool(row["valid"]) else 0)
        for row in rows
    ]
    positive_count = sum(label for _, label in examples)
    negative_count = len(examples) - positive_count
    positive_weight = math.sqrt(negative_count / max(1, positive_count))
    negative_weight = 1.0

    weights: dict[str, float] = {}
    gradient_squares: dict[str, float] = defaultdict(float)
    indices = list(range(len(examples)))
    rng = random.Random(seed)
    history: list[dict[str, object]] = []

    for epoch in range(1, epochs + 1):
        rng.shuffle(indices)
        weighted_loss = 0.0
        total_weight = 0.0
        for index in indices:
            features, label = examples[index]
            probability = sigmoid(sum(weights.get(name, 0.0) * value for name, value in features.items()))
            sample_weight = positive_weight if label else negative_weight
            clipped = min(max(probability, 1e-15), 1 - 1e-15)
            weighted_loss += sample_weight * (-(label * math.log(clipped) + (1 - label) * math.log(1 - clipped)))
            total_weight += sample_weight
            error = sample_weight * (probability - label)
            for name, value in features.items():
                gradient = error * value + l2 * weights.get(name, 0.0)
                gradient_squares[name] += gradient * gradient
                step = learning_rate / math.sqrt(gradient_squares[name] + 1e-8)
                weights[name] = weights.get(name, 0.0) - step * gradient
        history.append(
            {
                "epoch": epoch,
                "weighted_log_loss": round(weighted_loss / max(total_weight, 1e-12), 10),
                "nonzero_weight_count": len(weights),
            }
        )
    return SparseLogisticGuide(weights=weights), {
        "algorithm": "deterministic sparse AdaGrad logistic regression",
        "seed": seed,
        "epochs": epochs,
        "learning_rate": learning_rate,
        "l2": l2,
        "positive_weight": positive_weight,
        "negative_weight": negative_weight,
        "history": history,
    }


@dataclass
class CounterexampleNaiveBayes:
    class_counts: dict[int, int]
    token_counts: dict[int, dict[str, int]]
    token_totals: dict[int, int]
    vocabulary: tuple[str, ...]
    alpha: float = 0.5

    def rank(self, row: Mapping[str, object], limit: int = 10) -> tuple[tuple[int, float], ...]:
        tokens = counterexample_tokens(row)
        total_examples = sum(self.class_counts.values())
        class_count = len(self.class_counts)
        vocabulary_size = len(self.vocabulary)
        scored: list[tuple[int, float]] = []
        for code, count in self.class_counts.items():
            score = math.log((count + self.alpha) / (total_examples + self.alpha * class_count))
            denominator = self.token_totals[code] + self.alpha * vocabulary_size
            counts = self.token_counts[code]
            for token in tokens:
                score += math.log((counts.get(token, 0) + self.alpha) / denominator)
            scored.append((code, score))
        scored.sort(key=lambda item: (-item[1], item[0]))
        return tuple(scored[:limit])

    def as_dict(self) -> dict[str, object]:
        return {
            "schema_version": MODEL_SCHEMA_VERSION,
            "model_type": "multinomial_naive_bayes_counterexample_guide",
            "version": __version__,
            "alpha": self.alpha,
            "class_count": len(self.class_counts),
            "vocabulary_size": len(self.vocabulary),
            "class_counts": {str(code): count for code, count in sorted(self.class_counts.items())},
            "token_totals": {str(code): count for code, count in sorted(self.token_totals.items())},
            "token_counts": {
                str(code): dict(sorted(counts.items()))
                for code, counts in sorted(self.token_counts.items())
            },
            "vocabulary": list(self.vocabulary),
            "authority": "advisory; every proposed operation must be checked by the exact verifier",
        }

    @classmethod
    def from_dict(cls, value: Mapping[str, object]) -> "CounterexampleNaiveBayes":
        if value.get("model_type") != "multinomial_naive_bayes_counterexample_guide":
            raise ValueError("not a counterexample naive Bayes guide")
        return cls(
            class_counts={int(code): int(count) for code, count in dict(value["class_counts"]).items()},
            token_totals={int(code): int(count) for code, count in dict(value["token_totals"]).items()},
            token_counts={
                int(code): {str(token): int(count) for token, count in dict(counts).items()}
                for code, counts in dict(value["token_counts"]).items()
            },
            vocabulary=tuple(str(token) for token in value["vocabulary"]),
            alpha=float(value["alpha"]),
        )


def train_counterexample_guide(
    rows: Sequence[Mapping[str, object]],
    *,
    alpha: float = 0.5,
) -> CounterexampleNaiveBayes:
    class_counts: Counter[int] = Counter()
    token_counts: dict[int, Counter[str]] = defaultdict(Counter)
    vocabulary: set[str] = set()
    for row in rows:
        code_value = row.get("minimal_counterexample_code")
        if code_value is None:
            continue
        code = int(code_value)
        tokens = counterexample_tokens(row)
        class_counts[code] += 1
        token_counts[code].update(tokens)
        vocabulary.update(tokens)
    token_totals = {code: sum(counts.values()) for code, counts in token_counts.items()}
    return CounterexampleNaiveBayes(
        class_counts=dict(class_counts),
        token_counts={code: dict(counts) for code, counts in token_counts.items()},
        token_totals=token_totals,
        vocabulary=tuple(sorted(vocabulary)),
        alpha=alpha,
    )


@dataclass
class SparseLinearUtilityGuide:
    weights: dict[str, float]

    def predict_features(self, features: Mapping[str, float]) -> float:
        return max(0.0, min(1.0, sum(self.weights.get(name, 0.0) * value for name, value in features.items())))

    def predict(self, row: Mapping[str, object], atom_supports: Mapping[str, int]) -> float:
        return self.predict_features(statement_features(row, atom_supports))

    def as_dict(self) -> dict[str, object]:
        return {
            "schema_version": MODEL_SCHEMA_VERSION,
            "model_type": "sparse_linear_theorem_utility_guide",
            "version": __version__,
            "feature_count": len(self.weights),
            "weights": {key: round(value, 12) for key, value in sorted(self.weights.items())},
            "authority": "advisory ranking of a declared utility proxy; not mathematical truth or novelty",
        }

    @classmethod
    def from_dict(cls, value: Mapping[str, object]) -> "SparseLinearUtilityGuide":
        if value.get("model_type") != "sparse_linear_theorem_utility_guide":
            raise ValueError("not a sparse linear utility guide")
        return cls(weights={str(key): float(weight) for key, weight in dict(value["weights"]).items()})


def theorem_utility_labels(memory: Mapping[str, object]) -> dict[str, float]:
    rules = tuple(memory["minimal_rules"])
    premise_use = Counter(
        premise
        for rule in rules
        for premise in rule["premises"]
    )
    max_use = max(premise_use.values(), default=1)
    labels: dict[str, float] = {}
    for rule in rules:
        coverage = _safe_log_fraction(int(rule["support"]))
        target_information = 1.0 - _safe_log_fraction(int(rule["target_support"]))
        downstream = math.log1p(premise_use[str(rule["target"])]) / math.log1p(max_use)
        width_efficiency = 1.0 / int(rule["premise_width"])
        utility = 0.35 * coverage + 0.25 * target_information + 0.25 * downstream + 0.15 * width_efficiency
        labels[str(rule["statement_id"])] = utility
    return labels


def train_utility_guide(
    rows: Sequence[Mapping[str, object]],
    labels: Mapping[str, float],
    atom_supports: Mapping[str, int],
    *,
    seed: int = DEFAULT_SEED,
    epochs: int = 30,
    learning_rate: float = 0.25,
    l2: float = 5e-5,
) -> tuple[SparseLinearUtilityGuide, dict[str, object]]:
    examples = [
        (statement_features(row, atom_supports), float(labels[str(row["statement_id"])]))
        for row in rows
    ]
    weights: dict[str, float] = {}
    gradient_squares: dict[str, float] = defaultdict(float)
    indices = list(range(len(examples)))
    rng = random.Random(seed + 1)
    history: list[dict[str, object]] = []
    for epoch in range(1, epochs + 1):
        rng.shuffle(indices)
        squared_error = 0.0
        for index in indices:
            features, label = examples[index]
            prediction = sum(weights.get(name, 0.0) * value for name, value in features.items())
            error = prediction - label
            squared_error += error * error
            for name, value in features.items():
                gradient = 2.0 * error * value + l2 * weights.get(name, 0.0)
                gradient_squares[name] += gradient * gradient
                step = learning_rate / math.sqrt(gradient_squares[name] + 1e-8)
                weights[name] = weights.get(name, 0.0) - step * gradient
        history.append({"epoch": epoch, "rmse": round(math.sqrt(squared_error / len(examples)), 10)})
    return SparseLinearUtilityGuide(weights), {
        "algorithm": "deterministic sparse AdaGrad linear regression",
        "seed": seed + 1,
        "epochs": epochs,
        "learning_rate": learning_rate,
        "l2": l2,
        "history": history,
    }


# ---------------------------------------------------------------------------
# Evaluation and calibration
# ---------------------------------------------------------------------------


def _rank_average(values: Sequence[float]) -> list[float]:
    indexed = sorted(enumerate(values), key=lambda item: item[1])
    ranks = [0.0] * len(values)
    index = 0
    while index < len(indexed):
        end = index + 1
        while end < len(indexed) and indexed[end][1] == indexed[index][1]:
            end += 1
        average = (index + 1 + end) / 2.0
        for position in range(index, end):
            ranks[indexed[position][0]] = average
        index = end
    return ranks


def roc_auc(labels: Sequence[int], scores: Sequence[float]) -> float:
    positive = sum(labels)
    negative = len(labels) - positive
    if positive == 0 or negative == 0:
        return 0.0
    ranks = _rank_average(scores)
    positive_rank_sum = sum(rank for rank, label in zip(ranks, labels) if label)
    return (positive_rank_sum - positive * (positive + 1) / 2.0) / (positive * negative)


def average_precision(labels: Sequence[int], scores: Sequence[float]) -> float:
    order = sorted(range(len(scores)), key=lambda index: (-scores[index], index))
    positive = sum(labels)
    if positive == 0:
        return 0.0
    found = 0
    total = 0.0
    for rank, index in enumerate(order, start=1):
        if labels[index]:
            found += 1
            total += found / rank
    return total / positive


def confusion_metrics(labels: Sequence[int], probabilities: Sequence[float], threshold: float) -> dict[str, object]:
    tp = fp = tn = fn = 0
    for label, probability in zip(labels, probabilities):
        prediction = probability >= threshold
        if label and prediction:
            tp += 1
        elif label and not prediction:
            fn += 1
        elif not label and prediction:
            fp += 1
        else:
            tn += 1
    precision = tp / max(1, tp + fp)
    recall = tp / max(1, tp + fn)
    specificity = tn / max(1, tn + fp)
    return {
        "threshold": threshold,
        "true_positive": tp,
        "false_positive": fp,
        "true_negative": tn,
        "false_negative": fn,
        "accuracy": (tp + tn) / max(1, len(labels)),
        "balanced_accuracy": (recall + specificity) / 2.0,
        "precision": precision,
        "recall": recall,
        "specificity": specificity,
        "f1": 2 * precision * recall / max(1e-15, precision + recall),
    }


def select_threshold(labels: Sequence[int], probabilities: Sequence[float]) -> tuple[float, dict[str, object]]:
    candidates = sorted(set(round(probability, 6) for probability in probabilities))
    if len(candidates) > 1000:
        candidates = [index / 1000 for index in range(1, 1000)]
    best: tuple[float, float, float, dict[str, object]] | None = None
    for threshold in candidates:
        metrics = confusion_metrics(labels, probabilities, threshold)
        key = (float(metrics["balanced_accuracy"]), float(metrics["f1"]), -threshold)
        if best is None or key > best[:3]:
            best = (*key, metrics)
    assert best is not None
    return float(best[3]["threshold"]), best[3]


def calibration_bins(labels: Sequence[int], probabilities: Sequence[float], bins: int = 10) -> dict[str, object]:
    rows = []
    ece = 0.0
    for index in range(bins):
        low = index / bins
        high = (index + 1) / bins
        selected = [
            position
            for position, probability in enumerate(probabilities)
            if low <= probability < high or (index == bins - 1 and probability == 1.0)
        ]
        if not selected:
            rows.append({"bin": index, "count": 0, "mean_probability": None, "positive_rate": None})
            continue
        mean_probability = sum(probabilities[position] for position in selected) / len(selected)
        positive_rate = sum(labels[position] for position in selected) / len(selected)
        ece += len(selected) / len(labels) * abs(mean_probability - positive_rate)
        rows.append(
            {
                "bin": index,
                "count": len(selected),
                "mean_probability": mean_probability,
                "positive_rate": positive_rate,
            }
        )
    return {"bin_count": bins, "expected_calibration_error": ece, "bins": rows}


def ranking_metrics(rows: Sequence[Mapping[str, object]], probabilities: Sequence[float]) -> dict[str, object]:
    groups: dict[tuple[str, ...], list[tuple[Mapping[str, object], float]]] = defaultdict(list)
    for row, probability in zip(rows, probabilities):
        groups[tuple(str(value) for value in row["premises"])].append((row, probability))
    reciprocal_ranks = []
    average_precisions = []
    hit_counts = {1: 0, 3: 0, 5: 0, 10: 0}
    eligible = 0
    for entries in groups.values():
        positive_count = sum(bool(row["valid"]) for row, _ in entries)
        if positive_count == 0:
            continue
        eligible += 1
        ranked = sorted(entries, key=lambda item: (-item[1], str(item[0]["target"])))
        positive_ranks = [index for index, (row, _) in enumerate(ranked, start=1) if bool(row["valid"])]
        reciprocal_ranks.append(1.0 / positive_ranks[0])
        found = 0
        precision_sum = 0.0
        for index, (row, _) in enumerate(ranked, start=1):
            if bool(row["valid"]):
                found += 1
                precision_sum += found / index
        average_precisions.append(precision_sum / positive_count)
        for k in hit_counts:
            if positive_ranks[0] <= k:
                hit_counts[k] += 1
    return {
        "premise_group_count": len(groups),
        "eligible_group_count": eligible,
        "mean_reciprocal_rank": sum(reciprocal_ranks) / max(1, len(reciprocal_ranks)),
        "mean_average_precision": sum(average_precisions) / max(1, len(average_precisions)),
        **{f"hit_rate_at_{k}": hit_counts[k] / max(1, eligible) for k in sorted(hit_counts)},
    }


def evaluate_classifier(
    model: SparseLogisticGuide,
    rows: Sequence[Mapping[str, object]],
    atom_supports: Mapping[str, int],
) -> dict[str, object]:
    labels = [1 if bool(row["valid"]) else 0 for row in rows]
    probabilities = [model.score(row, atom_supports) for row in rows]
    confusion = confusion_metrics(labels, probabilities, model.threshold)
    return {
        "row_count": len(rows),
        "positive_count": sum(labels),
        "negative_count": len(labels) - sum(labels),
        "positive_prevalence": sum(labels) / max(1, len(labels)),
        "roc_auc": roc_auc(labels, probabilities),
        "average_precision": average_precision(labels, probabilities),
        "log_loss": binary_log_loss(labels, probabilities),
        "brier_score": sum((probability - label) ** 2 for label, probability in zip(labels, probabilities)) / max(1, len(labels)),
        "confusion": confusion,
        "calibration": calibration_bins(labels, probabilities),
        "target_ranking": ranking_metrics(rows, probabilities),
    }


def target_prior_baseline(
    train_rows: Sequence[Mapping[str, object]],
    test_rows: Sequence[Mapping[str, object]],
) -> dict[str, object]:
    positives = Counter(str(row["target"]) for row in train_rows if bool(row["valid"]))
    totals = Counter(str(row["target"]) for row in train_rows)
    global_rate = sum(positives.values()) / max(1, sum(totals.values()))
    probabilities = [
        (positives[str(row["target"])] + 1.0) / (totals[str(row["target"])] + 2.0)
        if totals[str(row["target"])]
        else global_rate
        for row in test_rows
    ]
    labels = [1 if bool(row["valid"]) else 0 for row in test_rows]
    threshold, _ = select_threshold(labels, probabilities)
    return {
        "model": "Laplace-smoothed target theorem-rate prior",
        "roc_auc": roc_auc(labels, probabilities),
        "average_precision": average_precision(labels, probabilities),
        "log_loss": binary_log_loss(labels, probabilities),
        "confusion": confusion_metrics(labels, probabilities, threshold),
        "target_ranking": ranking_metrics(test_rows, probabilities),
    }


def is_counterexample(code: int, row: Mapping[str, object], extents: Mapping[str, int]) -> bool:
    mask = 1 << code
    return all(extents[str(premise)] & mask for premise in row["premises"]) and not bool(extents[str(row["target"])] & mask)


def evaluate_counterexample_guide(
    model: CounterexampleNaiveBayes,
    rows: Sequence[Mapping[str, object]],
    extents: Mapping[str, int],
    limits: Sequence[int] = (1, 3, 5, 10),
) -> dict[str, object]:
    false_rows = [row for row in rows if row.get("minimal_counterexample_code") is not None]
    exact_hits = {limit: 0 for limit in limits}
    verified_hits = {limit: 0 for limit in limits}
    reciprocal_ranks = []
    verified_reciprocal_ranks = []
    maximum = max(limits)
    for row in false_rows:
        ranked = model.rank(row, maximum)
        codes = [code for code, _ in ranked]
        exact = int(row["minimal_counterexample_code"])
        exact_rank = codes.index(exact) + 1 if exact in codes else None
        valid_ranks = [index for index, code in enumerate(codes, start=1) if is_counterexample(code, row, extents)]
        verified_rank = min(valid_ranks) if valid_ranks else None
        reciprocal_ranks.append(1.0 / exact_rank if exact_rank else 0.0)
        verified_reciprocal_ranks.append(1.0 / verified_rank if verified_rank else 0.0)
        for limit in limits:
            if exact_rank and exact_rank <= limit:
                exact_hits[limit] += 1
            if verified_rank and verified_rank <= limit:
                verified_hits[limit] += 1
    count = max(1, len(false_rows))
    return {
        "false_statement_count": len(false_rows),
        "known_counterexample_class_count": len(model.class_counts),
        "exact_minimal_mean_reciprocal_rank": sum(reciprocal_ranks) / count,
        "verified_counterexample_mean_reciprocal_rank": sum(verified_reciprocal_ranks) / count,
        **{f"exact_minimal_top_{limit}_accuracy": exact_hits[limit] / count for limit in limits},
        **{f"verified_counterexample_top_{limit}_success": verified_hits[limit] / count for limit in limits},
    }


def spearman_correlation(expected: Sequence[float], predicted: Sequence[float]) -> float:
    if len(expected) < 2:
        return 0.0
    x = _rank_average(expected)
    y = _rank_average(predicted)
    mean_x = sum(x) / len(x)
    mean_y = sum(y) / len(y)
    numerator = sum((a - mean_x) * (b - mean_y) for a, b in zip(x, y))
    denominator = math.sqrt(sum((a - mean_x) ** 2 for a in x) * sum((b - mean_y) ** 2 for b in y))
    return numerator / denominator if denominator else 0.0


def evaluate_utility_guide(
    model: SparseLinearUtilityGuide,
    rows: Sequence[Mapping[str, object]],
    labels: Mapping[str, float],
    atom_supports: Mapping[str, int],
) -> dict[str, object]:
    expected = [float(labels[str(row["statement_id"])]) for row in rows]
    predicted = [model.predict(row, atom_supports) for row in rows]
    errors = [prediction - label for prediction, label in zip(predicted, expected)]
    return {
        "row_count": len(rows),
        "rmse": math.sqrt(sum(error * error for error in errors) / max(1, len(errors))),
        "mae": sum(abs(error) for error in errors) / max(1, len(errors)),
        "spearman_rank_correlation": spearman_correlation(expected, predicted),
    }


# ---------------------------------------------------------------------------
# Full build, audit, reports, and CLI
# ---------------------------------------------------------------------------


def _support_map(extents: Mapping[str, int], canonical_atoms: Sequence[str]) -> dict[str, int]:
    return {atom: int(extents[atom].bit_count()) for atom in canonical_atoms}


def _utility_split(row: Mapping[str, object]) -> str:
    digest = hashlib.sha256(str(row["statement_id"]).encode("utf-8")).digest()
    bucket = int.from_bytes(digest[:8], "big") % 100
    if bucket < 70:
        return "train"
    if bucket < 85:
        return "validation"
    return "test"


def model_examples(
    model: SparseLogisticGuide,
    rows: Sequence[Mapping[str, object]],
    atom_supports: Mapping[str, int],
    extents: Mapping[str, int],
    counter_model: CounterexampleNaiveBayes,
    limit: int = 12,
) -> list[dict[str, object]]:
    scored = [(model.score(row, atom_supports), row) for row in rows]
    false_high = sorted((item for item in scored if not bool(item[1]["valid"])), key=lambda item: (-item[0], item[1]["statement_id"]))[:limit]
    true_low = sorted((item for item in scored if bool(item[1]["valid"])), key=lambda item: (item[0], item[1]["statement_id"]))[:limit]
    rows_out: list[dict[str, object]] = []
    for category, entries in (("hard_false_positive", false_high), ("hard_false_negative", true_low)):
        for probability, row in entries:
            suggestions = []
            if not bool(row["valid"]):
                for code, log_score in counter_model.rank(row, 5):
                    suggestions.append(
                        {
                            "operation_code": code,
                            "table": atlas.compact_table(atlas.decode_table(code)),
                            "model_log_score": log_score,
                            "verified_counterexample": is_counterexample(code, row, extents),
                        }
                    )
            rows_out.append(
                {
                    "category": category,
                    "statement_id": row["statement_id"],
                    "premises": row["premises"],
                    "target": row["target"],
                    "learned_probability": probability,
                    "exact_valid": row["valid"],
                    "minimal_counterexample_code": row.get("minimal_counterexample_code"),
                    "counterexample_suggestions": suggestions,
                }
            )
    return rows_out


def train_all() -> dict[str, object]:
    records = atlas.enumerate_orbits()
    extents = tm.build_extents(records)
    memory = tm.theorem_memory(records)
    canonical_atoms = tuple(str(value) for value in memory["canonical_atoms"])
    atom_supports = _support_map(extents, canonical_atoms)
    traces = tm.evaluated_training_traces(canonical_atoms, extents, memory["minimal_rules"])
    classifier_data = classification_rows(traces)
    partitions = partition_rows(classifier_data)

    theorem_model, theorem_training = train_logistic_guide(partitions["train"], atom_supports)
    validation_labels = [1 if bool(row["valid"]) else 0 for row in partitions["validation"]]
    validation_probabilities = [theorem_model.score(row, atom_supports) for row in partitions["validation"]]
    threshold, validation_threshold_metrics = select_threshold(validation_labels, validation_probabilities)
    theorem_model.threshold = threshold

    counter_model = train_counterexample_guide(partitions["train"])

    minimal_rules = tuple(memory["minimal_rules"])
    utility_labels = theorem_utility_labels(memory)
    utility_partitions = {
        name: tuple(row for row in minimal_rules if _utility_split(row) == name)
        for name in ("train", "validation", "test")
    }
    utility_model, utility_training = train_utility_guide(
        utility_partitions["train"], utility_labels, atom_supports
    )

    evaluation = {
        "version": __version__,
        "split_protocol": {
            "classification": "SHA-256 split by complete premise set: 70% train, 15% validation, 15% test; all targets sharing a premise set remain together",
            "utility": "SHA-256 split by theorem statement identifier: 70% train, 15% validation, 15% test",
            "width_three_classifier_policy": "excluded because v2.2.0 records only positive minimal width-three rules, not a complete matched candidate matrix",
        },
        "classification_split_counts": {
            split: {
                "rows": len(rows),
                "theorems": sum(bool(row["valid"]) for row in rows),
                "counterexamples": sum(not bool(row["valid"]) for row in rows),
                "premise_groups": len({tuple(row["premises"]) for row in rows}),
            }
            for split, rows in partitions.items()
        },
        "theorem_guide": {
            "training": theorem_training,
            "validation_threshold_selection": validation_threshold_metrics,
            "train": evaluate_classifier(theorem_model, partitions["train"], atom_supports),
            "validation": evaluate_classifier(theorem_model, partitions["validation"], atom_supports),
            "test": evaluate_classifier(theorem_model, partitions["test"], atom_supports),
            "test_baseline": target_prior_baseline(partitions["train"], partitions["test"]),
        },
        "counterexample_guide": {
            "model": {
                "training_false_statement_count": sum(row.get("minimal_counterexample_code") is not None for row in partitions["train"]),
                "class_count": len(counter_model.class_counts),
                "vocabulary_size": len(counter_model.vocabulary),
                "alpha": counter_model.alpha,
            },
            "validation": evaluate_counterexample_guide(counter_model, partitions["validation"], extents),
            "test": evaluate_counterexample_guide(counter_model, partitions["test"], extents),
        },
        "utility_guide": {
            "utility_proxy": "0.35 coverage + 0.25 target information + 0.25 downstream theorem-memory use + 0.15 inverse premise width",
            "training": utility_training,
            "split_counts": {key: len(value) for key, value in utility_partitions.items()},
            "train": evaluate_utility_guide(utility_model, utility_partitions["train"], utility_labels, atom_supports),
            "validation": evaluate_utility_guide(utility_model, utility_partitions["validation"], utility_labels, atom_supports),
            "test": evaluate_utility_guide(utility_model, utility_partitions["test"], utility_labels, atom_supports),
        },
        "claim_boundary": {
            "learned": "ranking regularities inside the frozen typed order-three conjecture language",
            "not_learned": "mathematical correctness, which remains exactly decided by the finite verifier",
            "not_claimed": "generalization to larger carriers, unrestricted mathematics, literature novelty, or autonomous theorem invention",
        },
    }

    predictions = model_examples(
        theorem_model,
        partitions["test"],
        atom_supports,
        extents,
        counter_model,
    )
    summary = {
        "version": __version__,
        "model_family": "dependency-free sparse learned guides",
        "classifier_training_rows": len(partitions["train"]),
        "classifier_test_rows": len(partitions["test"]),
        "classifier_feature_count": len(theorem_model.weights),
        "classifier_test_roc_auc": evaluation["theorem_guide"]["test"]["roc_auc"],
        "classifier_test_average_precision": evaluation["theorem_guide"]["test"]["average_precision"],
        "classifier_test_balanced_accuracy": evaluation["theorem_guide"]["test"]["confusion"]["balanced_accuracy"],
        "classifier_test_mrr": evaluation["theorem_guide"]["test"]["target_ranking"]["mean_reciprocal_rank"],
        "counterexample_class_count": len(counter_model.class_counts),
        "counterexample_test_verified_top_5": evaluation["counterexample_guide"]["test"]["verified_counterexample_top_5_success"],
        "counterexample_test_exact_top_5": evaluation["counterexample_guide"]["test"]["exact_minimal_top_5_accuracy"],
        "utility_test_spearman": evaluation["utility_guide"]["test"]["spearman_rank_correlation"],
        "verifier_authority": "absolute within the finite atlas; model scores are advisory",
    }
    return {
        "records": records,
        "extents": extents,
        "memory": memory,
        "atom_supports": atom_supports,
        "traces": traces,
        "partitions": partitions,
        "theorem_model": theorem_model,
        "counter_model": counter_model,
        "utility_model": utility_model,
        "evaluation": evaluation,
        "predictions": predictions,
        "summary": summary,
    }


def audit_guide(result: Mapping[str, object], deep: bool = False) -> dict[str, object]:
    checks: list[dict[str, object]] = []

    def check(name: str, passed: bool, detail: object = None) -> None:
        checks.append({"name": name, "passed": bool(passed), "detail": detail})

    partitions = result["partitions"]
    all_ids = [str(row["statement_id"]) for rows in partitions.values() for row in rows]
    check("split_disjoint", len(all_ids) == len(set(all_ids)), len(all_ids))
    groups_by_split = {
        split: {tuple(row["premises"]) for row in rows}
        for split, rows in partitions.items()
    }
    check(
        "premise_group_isolation",
        not (groups_by_split["train"] & groups_by_split["validation"])
        and not (groups_by_split["train"] & groups_by_split["test"])
        and not (groups_by_split["validation"] & groups_by_split["test"]),
    )
    check("classifier_nonempty", len(result["theorem_model"].weights) > 0, len(result["theorem_model"].weights))
    check("classifier_threshold", 0.0 < result["theorem_model"].threshold < 1.0, result["theorem_model"].threshold)
    test_eval = result["evaluation"]["theorem_guide"]["test"]
    baseline = result["evaluation"]["theorem_guide"]["test_baseline"]
    check("classifier_auc_above_chance", float(test_eval["roc_auc"]) > 0.5, test_eval["roc_auc"])
    check("classifier_beats_prior_auc", float(test_eval["roc_auc"]) >= float(baseline["roc_auc"]), (test_eval["roc_auc"], baseline["roc_auc"]))
    check("classifier_probabilities_finite", math.isfinite(float(test_eval["log_loss"])), test_eval["log_loss"])
    counter_eval = result["evaluation"]["counterexample_guide"]["test"]
    check("counterexample_classes", len(result["counter_model"].class_counts) >= 100, len(result["counter_model"].class_counts))
    check("counterexample_top5_nontrivial", float(counter_eval["verified_counterexample_top_5_success"]) > 0.5, counter_eval["verified_counterexample_top_5_success"])
    utility_eval = result["evaluation"]["utility_guide"]["test"]
    check("utility_rank_positive", float(utility_eval["spearman_rank_correlation"]) > 0.0, utility_eval["spearman_rank_correlation"])

    theorem_roundtrip = SparseLogisticGuide.from_dict(result["theorem_model"].as_dict()).as_dict() == result["theorem_model"].as_dict()
    counter_roundtrip = CounterexampleNaiveBayes.from_dict(result["counter_model"].as_dict()).as_dict() == result["counter_model"].as_dict()
    utility_roundtrip = SparseLinearUtilityGuide.from_dict(result["utility_model"].as_dict()).as_dict() == result["utility_model"].as_dict()
    check("model_roundtrip", theorem_roundtrip and counter_roundtrip and utility_roundtrip)

    if deep:
        atom_supports = result["atom_supports"]
        extents = result["extents"]
        sampled = tuple(result["partitions"]["test"])[::257]
        scores = [result["theorem_model"].score(row, atom_supports) for row in sampled]
        check("deep_score_range", all(0.0 <= score <= 1.0 for score in scores), len(scores))
        false_sample = [row for row in sampled if row.get("minimal_counterexample_code") is not None]
        candidates_verified = all(
            any(is_counterexample(code, row, extents) for code, _ in result["counter_model"].rank(row, 10))
            for row in false_sample
        )
        check("deep_counterexample_sample", candidates_verified, len(false_sample))
        leaked_names = {"valid", "violation", "counterexample", "training_label"}
        check(
            "deep_feature_answer_blindness",
            not any(any(token in name for token in leaked_names) for name in result["theorem_model"].weights),
        )

    return {
        "version": __version__,
        "deep": deep,
        "check_count": len(checks),
        "passed_count": sum(bool(row["passed"]) for row in checks),
        "passed": all(bool(row["passed"]) for row in checks),
        "checks": checks,
    }


def write_json(path: Path, value: object) -> None:
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def build(output_dir: Path, deep_audit: bool = False) -> dict[str, object]:
    output_dir.mkdir(parents=True, exist_ok=True)
    result = train_all()
    audit = audit_guide(result, deep=deep_audit)
    write_json(output_dir / "RESULT_GUIDE_MODEL.json", result["theorem_model"].as_dict())
    write_json(output_dir / "RESULT_COUNTEREXAMPLE_GUIDE_MODEL.json", result["counter_model"].as_dict())
    write_json(output_dir / "RESULT_UTILITY_GUIDE_MODEL.json", result["utility_model"].as_dict())
    write_json(output_dir / "RESULT_GUIDE_EVALUATION.json", result["evaluation"])
    write_json(output_dir / "RESULT_GUIDE_PREDICTIONS.json", result["predictions"])
    write_json(output_dir / "RESULT_GUIDE_SUMMARY.json", result["summary"])
    write_json(output_dir / "RESULT_GUIDE_AUDIT.json", audit)
    return {**result, "audit": audit}


def score_statement(
    premises: Sequence[str],
    target: str,
    model_path: Path,
    counter_model_path: Path | None = None,
) -> dict[str, object]:
    records = atlas.enumerate_orbits()
    extents = tm.build_extents(records)
    memory = tm.theorem_memory(records)
    aliases = memory["canonical_alias_map"]
    canonical_premises = tuple(sorted({str(aliases.get(value, value)) for value in premises}))
    canonical_target = str(aliases.get(target, target))
    exact = tm.evaluate_implication(canonical_premises, canonical_target, extents)
    atom_supports = _support_map(extents, tuple(memory["canonical_atoms"]))
    model = SparseLogisticGuide.from_dict(json.loads(model_path.read_text(encoding="utf-8")))
    probability = model.score(exact, atom_supports)
    result: dict[str, object] = {
        "premises": list(canonical_premises),
        "target": canonical_target,
        "learned_theorem_probability": probability,
        "learned_prediction": "theorem" if probability >= model.threshold else "counterexample",
        "decision_threshold": model.threshold,
        "exact_verifier": exact,
        "authority": "the exact_verifier field overrides the learned prediction",
    }
    if counter_model_path is not None and not bool(exact["valid"]):
        counter_model = CounterexampleNaiveBayes.from_dict(
            json.loads(counter_model_path.read_text(encoding="utf-8"))
        )
        result["counterexample_suggestions"] = [
            {
                "operation_code": code,
                "table": atlas.compact_table(atlas.decode_table(code)),
                "model_log_score": score,
                "verified_counterexample": is_counterexample(code, exact, extents),
            }
            for code, score in counter_model.rank(exact, 10)
        ]
    return result


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    subparsers = parser.add_subparsers(dest="command", required=True)

    build_parser = subparsers.add_parser("build", help="train, evaluate, audit, and export all learned guides")
    build_parser.add_argument("--output-dir", type=Path, default=Path("."))
    build_parser.add_argument("--deep-audit", action="store_true")

    audit_parser = subparsers.add_parser("audit", help="retrain and audit the learned guides")
    audit_parser.add_argument("--deep", action="store_true")

    score_parser = subparsers.add_parser("score", help="score and exactly verify one typed implication")
    score_parser.add_argument("--premise", action="append", required=True)
    score_parser.add_argument("--target", required=True)
    score_parser.add_argument("--model", type=Path, default=Path("RESULT_GUIDE_MODEL.json"))
    score_parser.add_argument(
        "--counterexample-model",
        type=Path,
        default=Path("RESULT_COUNTEREXAMPLE_GUIDE_MODEL.json"),
    )

    args = parser.parse_args()
    if args.command == "build":
        result = build(args.output_dir, deep_audit=args.deep_audit)
        print(json.dumps({"output_dir": str(args.output_dir), "passed": result["audit"]["passed"]}, indent=2))
        return 0 if result["audit"]["passed"] else 1
    if args.command == "audit":
        result = train_all()
        report = audit_guide(result, deep=args.deep)
        print(json.dumps(report, indent=2, sort_keys=True))
        return 0 if report["passed"] else 1
    if args.command == "score":
        counter_path = args.counterexample_model if args.counterexample_model.exists() else None
        print(json.dumps(score_statement(args.premise, args.target, args.model, counter_path), indent=2, sort_keys=True))
        return 0
    raise AssertionError("unreachable")


if __name__ == "__main__":
    raise SystemExit(main())
