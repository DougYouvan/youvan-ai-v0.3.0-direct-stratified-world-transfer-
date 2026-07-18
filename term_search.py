"""Verifier-grounded learned term-composition search over three-state operations.

This module is the first generative search layer in Theory-Preserving
Ontogenesis.  It learns to rank candidate term compositions *before* their
result is evaluated.  Every proposed composition is then executed and checked
by the exact finite semantics in :mod:`atlas`.

The release trains two transparent, dependency-free guides:

1. a target-conditioned multinomial log-odds guide for novelty, retractions,
   semilattices, groups, quasigroups, meet bridges, and new derived
   isomorphism types;
2. a sparse linear utility guide for general-purpose candidate ranking.

The models are advisory only.  A candidate receives mathematical status only
after exact evaluation on the finite carrier.

Python 3.10+; standard library only.
"""
from __future__ import annotations

import argparse
import gc
import gzip
import hashlib
import io
import json
import math
import os
import random
from array import array
from collections import Counter, defaultdict
from dataclasses import dataclass, field
from itertools import product
from functools import lru_cache
from pathlib import Path
from typing import Iterable, Mapping, Sequence

import atlas
import learned_guide as lg

__version__ = "2.5.0"
MODEL_SCHEMA_VERSION = 1
DEFAULT_SEED = 240
TRAIN_SOURCE_HEIGHT = 1
TARGET_HEIGHT = 2
UNIVERSE_SIZE = atlas.OPERATION_COUNT

TARGETS: tuple[str, ...] = (
    "novel_function",
    "new_derived_isomorphism_type",
    "new_property_signature",
    "two_state_retraction",
    "semilattice",
    "group",
    "quasigroup",
    "meet_bridge",
    "useful_structure",
)

UNARY_TARGETS = {
    "novel_function",
    "new_derived_isomorphism_type",
    "new_property_signature",
    "two_state_retraction",
    "useful_structure",
}
BINARY_TARGETS = set(TARGETS) - {"two_state_retraction"}


# ---------------------------------------------------------------------------
# Exact finite term-event semantics
# ---------------------------------------------------------------------------


def encode_function(function: Sequence[int]) -> int:
    code = 0
    factor = 1
    for value in function:
        code += int(value) * factor
        factor *= atlas.ORDER
    return code


def unary_conjugate(function: Sequence[int], permutation: atlas.Permutation) -> tuple[int, ...]:
    inverse = atlas.INVERSES[permutation]
    return tuple(permutation[function[inverse[x]]] for x in range(atlas.ORDER))


@lru_cache(maxsize=None)
def _unary_canonical_code_cached(function: tuple[int, ...]) -> int:
    return min(encode_function(unary_conjugate(function, p)) for p in atlas.PERMUTATIONS)


def unary_canonical_code(function: Sequence[int]) -> int:
    return _unary_canonical_code_cached(tuple(function))


@lru_cache(maxsize=None)
def _function_canonical_code_cached(function: tuple[int, ...], arity: int) -> int:
    if arity == 1:
        return unary_canonical_code(function)
    if arity == 2:
        return atlas.canonical_code(atlas.encode_table(function))
    raise ValueError("only unary and binary functions are supported")


def function_canonical_code(function: Sequence[int], arity: int) -> int:
    return _function_canonical_code_cached(tuple(function), arity)


@lru_cache(maxsize=None)
def _unary_signature_cached(function: tuple[int, ...]) -> tuple[object, ...]:
    image = atlas.unary_image(function)
    return (
        len(image),
        atlas.unary_is_idempotent(function),
        len(image) == 1,
        len(image) == atlas.ORDER,
        sum(function[x] == x for x in range(atlas.ORDER)),
    )


def unary_signature(function: Sequence[int]) -> tuple[object, ...]:
    return _unary_signature_cached(tuple(function))


@lru_cache(maxsize=None)
def _binary_signature_cached(function: tuple[int, ...]) -> tuple[object, ...]:
    left, right = atlas.essential_arguments(function)
    _left_ids, _right_ids, identities = atlas.identity_elements(function)
    return (
        len(set(function)),
        left,
        right,
        atlas.is_commutative(function),
        atlas.is_associative(function),
        atlas.is_idempotent(function),
        atlas.is_conservative(function),
        atlas.is_medial(function),
        atlas.is_quasigroup(function),
        atlas.is_group_operation(function),
        bool(identities),
    )


def binary_signature(function: Sequence[int]) -> tuple[object, ...]:
    return _binary_signature_cached(tuple(function))


def property_signature(function: Sequence[int], arity: int) -> tuple[object, ...]:
    return unary_signature(function) if arity == 1 else binary_signature(function)


def is_two_state_retraction(function: Sequence[int]) -> bool:
    return atlas.unary_is_idempotent(function) and len(atlas.unary_image(function)) == 2


def binary_labels(function: Sequence[int], retraction_images: Sequence[Sequence[int]]) -> dict[str, bool]:
    associative = atlas.is_associative(function)
    commutative = atlas.is_commutative(function)
    idempotent = atlas.is_idempotent(function)
    semilattice = associative and commutative and idempotent
    group = atlas.is_group_operation(function)
    quasigroup = atlas.is_quasigroup(function)
    bridge = any(atlas.restriction_is_semilattice(function, image) for image in retraction_images)
    return {
        "semilattice": semilattice,
        "group": group,
        "quasigroup": quasigroup,
        "meet_bridge": bridge,
    }


def _split_name(representative: int) -> str:
    digest = hashlib.sha256(f"term-search:{representative}".encode("utf-8")).digest()
    bucket = int.from_bytes(digest[:8], "big") % 100
    if bucket < 70:
        return "train"
    if bucket < 85:
        return "validation"
    return "test"


def _term_sort_key(item: tuple[tuple[int, ...], tuple[int, atlas.Term]]) -> tuple[object, ...]:
    function, (height, term) = item
    return height, atlas.term_text(term), function


def candidate_events_for_record(record: atlas.OrbitRecord) -> tuple[dict[str, object], ...]:
    """Enumerate every height-two unary and binary composition candidate.

    Inputs are the exact closures through height one.  Labels are computed by
    executing the candidate, but no label-derived field is exposed to the
    learned feature compiler.
    """

    table = atlas.decode_table(record.representative)
    prior: dict[int, dict[tuple[int, ...], tuple[int, atlas.Term]]] = {}
    complete: dict[int, dict[tuple[int, ...], tuple[int, atlas.Term]]] = {}
    for arity in (1, 2):
        prior[arity], _ = atlas.closure_with_witness(table, arity, TRAIN_SOURCE_HEIGHT)
        complete[arity], _ = atlas.closure_with_witness(table, arity, TARGET_HEIGHT)

    retraction_images = sorted(
        {
            atlas.unary_image(function)
            for function in complete[1]
            if is_two_state_retraction(function)
        }
    )
    events: list[dict[str, object]] = []
    split = _split_name(record.representative)

    for arity in (1, 2):
        known = prior[arity]
        items = sorted(known.items(), key=_term_sort_key)
        known_canonical = {function_canonical_code(function, arity) for function in known}
        known_signatures = {property_signature(function, arity) for function in known}
        for left_index, (left, (left_height, left_term)) in enumerate(items):
            for right_index, (right, (right_height, right_term)) in enumerate(items):
                result = atlas.apply_table_pointwise(table, left, right)
                novel = result not in known
                canonical_result = function_canonical_code(result, arity)
                signature = property_signature(result, arity)
                labels = {
                    "novel_function": novel,
                    "new_derived_isomorphism_type": canonical_result not in known_canonical,
                    "new_property_signature": signature not in known_signatures,
                    "two_state_retraction": arity == 1 and is_two_state_retraction(result),
                    "semilattice": False,
                    "group": False,
                    "quasigroup": False,
                    "meet_bridge": False,
                }
                if arity == 2:
                    labels.update(binary_labels(result, retraction_images))
                labels["useful_structure"] = bool(
                    labels["two_state_retraction"]
                    or labels["semilattice"]
                    or labels["group"]
                    or labels["quasigroup"]
                    or labels["meet_bridge"]
                    or labels["new_derived_isomorphism_type"]
                )

                structural_value = (
                    0.36 * int(labels["two_state_retraction"])
                    + 0.44 * int(labels["semilattice"])
                    + 0.72 * int(labels["group"])
                    + 0.56 * int(labels["quasigroup"])
                    + 0.46 * int(labels["meet_bridge"])
                )
                utility = min(
                    1.0,
                    0.15 * int(labels["novel_function"])
                    + 0.20 * int(labels["new_derived_isomorphism_type"])
                    + 0.10 * int(labels["new_property_signature"])
                    + structural_value,
                )
                candidate_term: atlas.Term = (left_term, right_term)
                event_id = f"op{record.representative}:a{arity}:h{TARGET_HEIGHT}:p{left_index}-{right_index}"
                events.append(
                    {
                        "event_id": event_id,
                        "version": __version__,
                        "split": split,
                        "orbit_index": record.orbit_index,
                        "operation_representative": record.representative,
                        "operation_table": record.profile["table"],
                        "arity": arity,
                        "source_height": TRAIN_SOURCE_HEIGHT,
                        "target_height": TARGET_HEIGHT,
                        "candidate_term": atlas.term_text(candidate_term),
                        "left_function_code": encode_function(left),
                        "right_function_code": encode_function(right),
                        "left_function": list(left),
                        "right_function": list(right),
                        "left_height": left_height,
                        "right_height": right_height,
                        "prior_closure_size": len(known),
                        "result_function_code": encode_function(result),
                        "result_function": list(result),
                        "result_canonical_code": canonical_result,
                        "result_first_known_by_height_two": result in complete[arity],
                        "labels": labels,
                        "utility": utility,
                    }
                )
    return tuple(events)


def generate_events(records: Sequence[atlas.OrbitRecord] | None = None) -> tuple[dict[str, object], ...]:
    if records is None:
        records = atlas.enumerate_orbits()
    events: list[dict[str, object]] = []
    for record in records:
        events.extend(candidate_events_for_record(record))
    return tuple(events)


# ---------------------------------------------------------------------------
# Verifier-blind features
# ---------------------------------------------------------------------------


@lru_cache(maxsize=None)
def _binary_property_map_cached(function: tuple[int, ...]) -> tuple[tuple[str, object], ...]:
    left, right = atlas.essential_arguments(function)
    left_ids, right_ids, identities = atlas.identity_elements(function)
    return tuple({
        "output_size": len(set(function)),
        "left_essential": left,
        "right_essential": right,
        "commutative": atlas.is_commutative(function),
        "associative": atlas.is_associative(function),
        "idempotent": atlas.is_idempotent(function),
        "conservative": atlas.is_conservative(function),
        "medial": atlas.is_medial(function),
        "quasigroup": atlas.is_quasigroup(function),
        "group": atlas.is_group_operation(function),
        "left_identity_count": len(left_ids),
        "right_identity_count": len(right_ids),
        "identity_count": len(identities),
    }.items())


def _binary_property_map(function: Sequence[int]) -> dict[str, object]:
    return dict(_binary_property_map_cached(tuple(function)))


@lru_cache(maxsize=None)
def _unary_property_map_cached(function: tuple[int, ...]) -> tuple[tuple[str, object], ...]:
    image = atlas.unary_image(function)
    return tuple({
        "output_size": len(image),
        "idempotent": atlas.unary_is_idempotent(function),
        "constant": len(image) == 1,
        "permutation": len(image) == atlas.ORDER,
        "fixed_point_count": sum(function[x] == x for x in range(atlas.ORDER)),
    }.items())


def _unary_property_map(function: Sequence[int]) -> dict[str, object]:
    return dict(_unary_property_map_cached(tuple(function)))


@lru_cache(maxsize=None)
def _base_property_map_cached(code: int) -> tuple[tuple[str, object], ...]:
    table = atlas.decode_table(code)
    left, right = atlas.essential_arguments(table)
    _left_ids, _right_ids, identities = atlas.identity_elements(table)
    return tuple({
        "output_size": len(set(table)),
        "left_essential": left,
        "right_essential": right,
        "commutative": atlas.is_commutative(table),
        "associative": atlas.is_associative(table),
        "idempotent": atlas.is_idempotent(table),
        "conservative": atlas.is_conservative(table),
        "medial": atlas.is_medial(table),
        "quasigroup": atlas.is_quasigroup(table),
        "group": atlas.is_group_operation(table),
        "identity_count": len(identities),
        "simple": len(atlas.nontrivial_congruences(table)) == 0,
        "rigid": len(atlas.stabilizer(code)) == 1,
    }.items())


def _base_property_map(table: Sequence[int]) -> dict[str, object]:
    return dict(_base_property_map_cached(atlas.encode_table(table)))


def _add(features: dict[str, float], name: str, value: float = 1.0) -> None:
    if value:
        features[name] = features.get(name, 0.0) + float(value)


def candidate_features(event: Mapping[str, object]) -> dict[str, float]:
    """Compile a sparse feature vector without executing the candidate result."""
    representative = int(event["operation_representative"])
    arity = int(event["arity"])
    left = tuple(int(x) for x in event["left_function"])
    right = tuple(int(x) for x in event["right_function"])
    left_props = _unary_property_map(left) if arity == 1 else _binary_property_map(left)
    right_props = _unary_property_map(right) if arity == 1 else _binary_property_map(right)
    base_props = _base_property_map(atlas.decode_table(representative))
    features: dict[str, float] = {"bias": 1.0}
    _add(features, f"arity={arity}")
    _add(features, f"prior_closure_size={event['prior_closure_size']}")
    _add(features, f"left_height={event['left_height']}")
    _add(features, f"right_height={event['right_height']}")
    _add(features, "relation:same_parent", 1.0 if left == right else 0.0)
    _add(features, "num:parent_hamming", sum(a != b for a, b in zip(left, right)) / len(left))
    _add(features, "num:left_code", int(event["left_function_code"]) / (atlas.ORDER ** len(left) - 1))
    _add(features, "num:right_code", int(event["right_function_code"]) / (atlas.ORDER ** len(right) - 1))
    _add(features, f"left_exact:{event['left_function_code']}")
    _add(features, f"right_exact:{event['right_function_code']}")
    _add(features, f"parent_pair:{event['left_function_code']}->{event['right_function_code']}")
    for prefix, props in (("base", base_props), ("left", left_props), ("right", right_props)):
        for key, value in props.items():
            if isinstance(value, bool):
                _add(features, f"{prefix}:{key}", 1.0 if value else 0.0)
            else:
                _add(features, f"{prefix}:{key}={value}")
                _add(features, f"num:{prefix}:{key}", float(value) / 3.0)
    for key in sorted(set(left_props) & set(right_props)):
        if left_props[key] == right_props[key]:
            _add(features, f"relation:parents_same_{key}")
    return features


def candidate_tokens(event: Mapping[str, object]) -> tuple[str, ...]:
    features = candidate_features(event)
    return tuple(sorted(name for name, value in features.items() if value > 0 and not name.startswith("num:")))


# ---------------------------------------------------------------------------
# Learned guides
# ---------------------------------------------------------------------------


@dataclass
class TargetLogOddsGuide:
    target_counts: dict[str, dict[str, int]]
    token_counts_positive: dict[str, dict[str, int]]
    token_counts_negative: dict[str, dict[str, int]]
    token_totals_positive: dict[str, int]
    token_totals_negative: dict[str, int]
    vocabulary: tuple[str, ...]
    alpha: float = 0.5
    _weight_cache: dict[str, tuple[float, dict[str, float]]] = field(default_factory=dict, init=False, repr=False)

    def _weights(self, target: str) -> tuple[float, dict[str, float]]:
        cached = self._weight_cache.get(target)
        if cached is not None:
            return cached
        if target not in self.target_counts:
            raise KeyError(target)
        counts = self.target_counts[target]
        pos_n = counts["positive"]
        neg_n = counts["negative"]
        prior = math.log((pos_n + self.alpha) / (neg_n + self.alpha))
        vocab_size = len(self.vocabulary)
        pos_den = self.token_totals_positive[target] + self.alpha * vocab_size
        neg_den = self.token_totals_negative[target] + self.alpha * vocab_size
        denominator_shift = math.log(neg_den / pos_den)
        pos_counts = self.token_counts_positive[target]
        neg_counts = self.token_counts_negative[target]
        weights = {
            token: math.log((pos_counts.get(token, 0) + self.alpha) / (neg_counts.get(token, 0) + self.alpha)) + denominator_shift
            for token in sorted(set(pos_counts) | set(neg_counts))
        }
        self._weight_cache[target] = (prior, weights)
        return prior, weights

    def score_tokens(self, tokens: Sequence[str], target: str) -> float:
        prior, weights = self._weights(target)
        return prior + sum(weights.get(token, 0.0) for token in tokens)

    def score(self, event: Mapping[str, object], target: str) -> float:
        return self.score_tokens(candidate_tokens(event), target)

    def rank(self, events: Sequence[Mapping[str, object]], target: str) -> tuple[tuple[Mapping[str, object], float], ...]:
        return tuple(sorted(((event, self.score(event, target)) for event in events), key=lambda x: (-x[1], str(x[0]["event_id"]))))

    def as_dict(self) -> dict[str, object]:
        return {
            "schema_version": MODEL_SCHEMA_VERSION,
            "model_type": "target_conditioned_term_log_odds_guide",
            "version": __version__,
            "targets": list(sorted(self.target_counts)),
            "alpha": self.alpha,
            "vocabulary_size": len(self.vocabulary),
            "target_counts": self.target_counts,
            "token_totals_positive": self.token_totals_positive,
            "token_totals_negative": self.token_totals_negative,
            "token_counts_positive": self.token_counts_positive,
            "token_counts_negative": self.token_counts_negative,
            "vocabulary": list(self.vocabulary),
            "authority": "advisory; every proposed term composition must be executed and exactly verified",
        }

    @classmethod
    def from_dict(cls, value: Mapping[str, object]) -> "TargetLogOddsGuide":
        if value.get("model_type") != "target_conditioned_term_log_odds_guide":
            raise ValueError("not a target-conditioned term guide")
        return cls(
            target_counts={str(t): {str(k): int(v) for k, v in dict(c).items()} for t, c in dict(value["target_counts"]).items()},
            token_counts_positive={str(t): {str(k): int(v) for k, v in dict(c).items()} for t, c in dict(value["token_counts_positive"]).items()},
            token_counts_negative={str(t): {str(k): int(v) for k, v in dict(c).items()} for t, c in dict(value["token_counts_negative"]).items()},
            token_totals_positive={str(t): int(v) for t, v in dict(value["token_totals_positive"]).items()},
            token_totals_negative={str(t): int(v) for t, v in dict(value["token_totals_negative"]).items()},
            vocabulary=tuple(str(x) for x in value["vocabulary"]),
            alpha=float(value["alpha"]),
        )


def target_applicable(event: Mapping[str, object], target: str) -> bool:
    arity = int(event["arity"])
    return target in (UNARY_TARGETS if arity == 1 else BINARY_TARGETS)


def train_target_guide(events: Sequence[Mapping[str, object]], alpha: float = 0.5) -> TargetLogOddsGuide:
    target_counts: dict[str, Counter[str]] = {target: Counter() for target in TARGETS}
    positive: dict[str, Counter[str]] = {target: Counter() for target in TARGETS}
    negative: dict[str, Counter[str]] = {target: Counter() for target in TARGETS}
    vocabulary: set[str] = set()
    for event in events:
        tokens = candidate_tokens(event)
        vocabulary.update(tokens)
        labels = event["labels"]
        for target in TARGETS:
            if not target_applicable(event, target):
                continue
            label = bool(labels[target])
            target_counts[target]["positive" if label else "negative"] += 1
            (positive if label else negative)[target].update(tokens)
    return TargetLogOddsGuide(
        target_counts={target: dict(counts) for target, counts in target_counts.items()},
        token_counts_positive={target: dict(counts) for target, counts in positive.items()},
        token_counts_negative={target: dict(counts) for target, counts in negative.items()},
        token_totals_positive={target: sum(counts.values()) for target, counts in positive.items()},
        token_totals_negative={target: sum(counts.values()) for target, counts in negative.items()},
        vocabulary=tuple(sorted(vocabulary)),
        alpha=alpha,
    )


@dataclass
class SparseLinearTermUtilityGuide:
    """Small learned aggregator over target-guide scores.

    The target guide performs the high-dimensional composition analysis.  This
    model learns how those target scores combine into the declared scalar
    search utility, avoiding a second large sparse parameter table.
    """

    weights: dict[str, float]

    def predict(self, event: Mapping[str, object], target_guide: TargetLogOddsGuide) -> float:
        features = utility_features(event, target_guide)
        raw = sum(self.weights.get(name, 0.0) * value for name, value in features.items())
        return max(0.0, min(1.0, raw))

    def rank(
        self, events: Sequence[Mapping[str, object]], target_guide: TargetLogOddsGuide
    ) -> tuple[tuple[Mapping[str, object], float], ...]:
        return tuple(
            sorted(
                ((event, self.predict(event, target_guide)) for event in events),
                key=lambda x: (-x[1], str(x[0]["event_id"])),
            )
        )

    def as_dict(self) -> dict[str, object]:
        return {
            "schema_version": MODEL_SCHEMA_VERSION,
            "model_type": "target_ensemble_linear_term_utility_guide",
            "version": __version__,
            "feature_count": len(self.weights),
            "weights": {key: round(value, 12) for key, value in sorted(self.weights.items())},
            "authority": "advisory aggregation of learned target scores; exact semantics remains authoritative",
        }

    @classmethod
    def from_dict(cls, value: Mapping[str, object]) -> "SparseLinearTermUtilityGuide":
        if value.get("model_type") != "target_ensemble_linear_term_utility_guide":
            raise ValueError("not a target-ensemble term utility guide")
        return cls(weights={str(k): float(v) for k, v in dict(value["weights"]).items()})


def utility_features(event: Mapping[str, object], target_guide: TargetLogOddsGuide) -> dict[str, float]:
    features: dict[str, float] = {
        "bias": 1.0,
        f"arity={int(event['arity'])}": 1.0,
    }
    tokens = candidate_tokens(event)
    for target in TARGETS:
        if target_applicable(event, target):
            score = target_guide.score_tokens(tokens, target)
            features[f"target_probability:{target}"] = lg.sigmoid(max(-30.0, min(30.0, score)))
    return features


def train_utility_guide(
    events: Sequence[Mapping[str, object]],
    target_guide: TargetLogOddsGuide,
    *,
    seed: int = DEFAULT_SEED,
    epochs: int = 20,
    learning_rate: float = 0.18,
    l2: float = 1e-5,
) -> tuple[SparseLinearTermUtilityGuide, dict[str, object]]:
    feature_names = (
        "bias",
        "arity=1",
        "arity=2",
        *(f"target_probability:{target}" for target in TARGETS),
    )
    feature_values = array("f")
    labels = array("f")
    for event in events:
        features = utility_features(event, target_guide)
        feature_values.extend(float(features.get(name, 0.0)) for name in feature_names)
        labels.append(float(event["utility"]))
    width = len(feature_names)
    indices = list(range(len(events)))
    rng = random.Random(seed)
    weights = [0.0] * width
    gradient_squares = [0.0] * width
    history = []
    for epoch in range(1, epochs + 1):
        rng.shuffle(indices)
        squared_error = 0.0
        absolute_error = 0.0
        for index in indices:
            offset = index * width
            label = float(labels[index])
            raw = sum(weights[j] * feature_values[offset + j] for j in range(width))
            prediction = max(0.0, min(1.0, raw))
            error = prediction - label
            sample_weight = 1.0 + 4.0 * label
            squared_error += error * error
            absolute_error += abs(error)
            for j in range(width):
                value = feature_values[offset + j]
                if not value:
                    continue
                gradient = sample_weight * error * value + l2 * weights[j]
                gradient_squares[j] += gradient * gradient
                step = learning_rate / math.sqrt(gradient_squares[j] + 1e-8)
                weights[j] -= step * gradient
        history.append(
            {
                "epoch": epoch,
                "rmse": math.sqrt(squared_error / max(1, len(events))),
                "mae": absolute_error / max(1, len(events)),
                "feature_count": width,
            }
        )
    model = SparseLinearTermUtilityGuide(
        {name: weight for name, weight in zip(feature_names, weights) if weight}
    )
    return model, {
        "algorithm": "deterministic AdaGrad linear aggregation of learned target probabilities",
        "seed": seed,
        "epochs": epochs,
        "learning_rate": learning_rate,
        "l2": l2,
        "history": history,
    }


# ---------------------------------------------------------------------------
# Evaluation
# ---------------------------------------------------------------------------


def _labels_scores(events: Sequence[Mapping[str, object]], target: str, guide: TargetLogOddsGuide) -> tuple[list[int], list[float]]:
    selected = [event for event in events if target_applicable(event, target)]
    return (
        [1 if bool(event["labels"][target]) else 0 for event in selected],
        [guide.score(event, target) for event in selected],
    )


def _probability_rank(scores: Sequence[float]) -> list[float]:
    if not scores:
        return []
    low, high = min(scores), max(scores)
    if high == low:
        return [0.5] * len(scores)
    return [(score - low) / (high - low) for score in scores]


def _group_key(event: Mapping[str, object]) -> tuple[int, int, int]:
    return int(event["operation_representative"]), int(event["arity"]), int(event["target_height"])


def target_ranking_metrics(
    events: Sequence[Mapping[str, object]], target: str, guide: TargetLogOddsGuide,
) -> dict[str, object]:
    groups: dict[tuple[int, int, int], list[Mapping[str, object]]] = defaultdict(list)
    for event in events:
        if target_applicable(event, target):
            groups[_group_key(event)].append(event)
    reciprocal = []
    learned_first_ranks = []
    lexical_first_ranks = []
    hash_first_ranks = []
    hits = {1: 0, 3: 0, 5: 0, 10: 0}
    eligible = 0
    for rows in groups.values():
        if not any(bool(row["labels"][target]) for row in rows):
            continue
        eligible += 1
        learned = [row for row, _ in guide.rank(rows, target)]
        lexical = sorted(rows, key=lambda row: str(row["candidate_term"]))
        hashed = sorted(rows, key=lambda row: hashlib.sha256(str(row["event_id"]).encode()).hexdigest())
        def first_rank(ranked: Sequence[Mapping[str, object]]) -> int:
            return next(i for i, row in enumerate(ranked, 1) if bool(row["labels"][target]))
        rank = first_rank(learned)
        learned_first_ranks.append(rank)
        lexical_first_ranks.append(first_rank(lexical))
        hash_first_ranks.append(first_rank(hashed))
        reciprocal.append(1.0 / rank)
        for k in hits:
            if rank <= k:
                hits[k] += 1
    return {
        "group_count": len(groups),
        "eligible_group_count": eligible,
        "mean_reciprocal_rank": sum(reciprocal) / max(1, eligible),
        "mean_evaluations_to_first": sum(learned_first_ranks) / max(1, eligible),
        "lexicographic_mean_evaluations_to_first": sum(lexical_first_ranks) / max(1, eligible),
        "hash_baseline_mean_evaluations_to_first": sum(hash_first_ranks) / max(1, eligible),
        **{f"hit_rate_at_{k}": hits[k] / max(1, eligible) for k in sorted(hits)},
    }


def target_evaluation(events: Sequence[Mapping[str, object]], target: str, guide: TargetLogOddsGuide) -> dict[str, object]:
    selected = [event for event in events if target_applicable(event, target)]
    positive = sum(bool(event["labels"][target]) for event in selected)
    # Candidate-level AUC/AP are calculated on a deterministic sample to keep
    # memory bounded.  Group ranking uses the full held-out split.
    step = max(1, math.ceil(len(selected) / 20000))
    sampled = selected[::step]
    labels = [1 if bool(event["labels"][target]) else 0 for event in sampled]
    raw_scores = [guide.score(event, target) for event in sampled]
    probabilities = _probability_rank(raw_scores)
    result = {
        "row_count": len(selected),
        "metric_sample_count": len(sampled),
        "positive_count": positive,
        "negative_count": len(selected) - positive,
        "positive_prevalence": positive / max(1, len(selected)),
        "ranking": target_ranking_metrics(events, target, guide),
    }
    sample_positive = sum(labels)
    if sample_positive and sample_positive < len(labels):
        result.update(
            {
                "roc_auc": lg.roc_auc(labels, raw_scores),
                "average_precision": lg.average_precision(labels, raw_scores),
                "rank_scaled_brier": sum((p - y) ** 2 for p, y in zip(probabilities, labels)) / len(labels),
            }
        )
    else:
        result.update({"roc_auc": None, "average_precision": None, "rank_scaled_brier": None})
    return result


def evaluate_targets_combined(
    events: Sequence[Mapping[str, object]], guide: TargetLogOddsGuide
) -> dict[str, dict[str, object]]:
    """Evaluate all targets in one bounded-memory pass over candidate groups."""
    row_counts = {
        target: sum(target_applicable(event, target) for event in events)
        for target in TARGETS
    }
    positive_counts = {
        target: sum(
            bool(event["labels"][target])
            for event in events
            if target_applicable(event, target)
        )
        for target in TARGETS
    }
    sample_modulus = {
        target: max(1, math.ceil(row_counts[target] / 20000))
        for target in TARGETS
    }
    sample_labels: dict[str, list[int]] = {target: [] for target in TARGETS}
    sample_scores: dict[str, list[float]] = {target: [] for target in TARGETS}
    stats = {
        target: {
            "group_count": 0,
            "eligible_group_count": 0,
            "reciprocal_sum": 0.0,
            "learned_rank_sum": 0,
            "lexical_rank_sum": 0,
            "hash_rank_sum": 0,
            "hits": {1: 0, 3: 0, 5: 0, 10: 0},
        }
        for target in TARGETS
    }
    groups: dict[tuple[int, int, int], list[Mapping[str, object]]] = defaultdict(list)
    for event in events:
        groups[_group_key(event)].append(event)

    for rows in groups.values():
        arity = int(rows[0]["arity"])
        applicable_targets = UNARY_TARGETS if arity == 1 else BINARY_TARGETS
        token_rows = [(row, candidate_tokens(row)) for row in rows]
        lexical = sorted(rows, key=lambda row: str(row["candidate_term"]))
        hashed = sorted(rows, key=lambda row: hashlib.sha256(str(row["event_id"]).encode()).hexdigest())
        for target in applicable_targets:
            state = stats[target]
            state["group_count"] += 1
            scored = [
                (row, guide.score_tokens(tokens, target))
                for row, tokens in token_rows
            ]
            for row, score in scored:
                digest = hashlib.sha256(f"sample:{target}:{row['event_id']}".encode()).digest()
                if int.from_bytes(digest[:4], "big") % sample_modulus[target] == 0:
                    sample_labels[target].append(1 if bool(row["labels"][target]) else 0)
                    sample_scores[target].append(score)
            if not any(bool(row["labels"][target]) for row in rows):
                continue
            state["eligible_group_count"] += 1
            learned = [row for row, _ in sorted(scored, key=lambda item: (-item[1], str(item[0]["event_id"])))]
            def first_rank(ranked: Sequence[Mapping[str, object]]) -> int:
                return next(i for i, row in enumerate(ranked, 1) if bool(row["labels"][target]))
            learned_rank = first_rank(learned)
            lexical_rank = first_rank(lexical)
            hash_rank = first_rank(hashed)
            state["reciprocal_sum"] += 1.0 / learned_rank
            state["learned_rank_sum"] += learned_rank
            state["lexical_rank_sum"] += lexical_rank
            state["hash_rank_sum"] += hash_rank
            for k in state["hits"]:
                if learned_rank <= k:
                    state["hits"][k] += 1

    results: dict[str, dict[str, object]] = {}
    for target in TARGETS:
        state = stats[target]
        eligible = int(state["eligible_group_count"])
        labels = sample_labels[target]
        scores = sample_scores[target]
        probabilities = _probability_rank(scores)
        sample_positive = sum(labels)
        ranking = {
            "group_count": state["group_count"],
            "eligible_group_count": eligible,
            "mean_reciprocal_rank": state["reciprocal_sum"] / max(1, eligible),
            "mean_evaluations_to_first": state["learned_rank_sum"] / max(1, eligible),
            "lexicographic_mean_evaluations_to_first": state["lexical_rank_sum"] / max(1, eligible),
            "hash_baseline_mean_evaluations_to_first": state["hash_rank_sum"] / max(1, eligible),
            **{f"hit_rate_at_{k}": state["hits"][k] / max(1, eligible) for k in sorted(state["hits"])},
        }
        result = {
            "row_count": row_counts[target],
            "metric_sample_count": len(labels),
            "positive_count": positive_counts[target],
            "negative_count": row_counts[target] - positive_counts[target],
            "positive_prevalence": positive_counts[target] / max(1, row_counts[target]),
            "ranking": ranking,
        }
        if sample_positive and sample_positive < len(labels):
            result.update({
                "roc_auc": lg.roc_auc(labels, scores),
                "average_precision": lg.average_precision(labels, scores),
                "rank_scaled_brier": sum((p-y)**2 for p,y in zip(probabilities, labels)) / len(labels),
            })
        else:
            result.update({"roc_auc": None, "average_precision": None, "rank_scaled_brier": None})
        results[target] = result
    return results


def _dcg(values: Sequence[float]) -> float:
    return sum((2 ** value - 1) / math.log2(index + 2) for index, value in enumerate(values))


def utility_ranking_metrics(
    events: Sequence[Mapping[str, object]], guide: SparseLinearTermUtilityGuide,
    target_guide: TargetLogOddsGuide,
) -> dict[str, object]:
    """Evaluate utility ranking in one bounded-memory pass."""
    groups: dict[tuple[int, int, int], list[Mapping[str, object]]] = defaultdict(list)
    for event in events:
        groups[_group_key(event)].append(event)
    learned_ndcg = []
    lexical_ndcg = []
    hash_ndcg = []
    learned_top = []
    lexical_top = []
    hash_top = []
    sample_expected: list[float] = []
    sample_predicted: list[float] = []
    modulus = max(1, math.ceil(len(events) / 20000))
    for rows in groups.values():
        scored = [(row, guide.predict(row, target_guide)) for row in rows]
        for row, prediction in scored:
            digest = hashlib.sha256(f"utility-sample:{row['event_id']}".encode()).digest()
            if int.from_bytes(digest[:4], "big") % modulus == 0:
                sample_expected.append(float(row["utility"]))
                sample_predicted.append(prediction)
        ideal = sorted((float(row["utility"]) for row in rows), reverse=True)[:10]
        ideal_dcg = _dcg(ideal)
        if ideal_dcg == 0:
            continue
        learned = [row for row, _ in sorted(scored, key=lambda item: (-item[1], str(item[0]["event_id"])))][:10]
        lexical = sorted(rows, key=lambda row: str(row["candidate_term"]))[:10]
        hashed = sorted(rows, key=lambda row: hashlib.sha256(str(row["event_id"]).encode()).hexdigest())[:10]
        learned_ndcg.append(_dcg([float(row["utility"]) for row in learned]) / ideal_dcg)
        lexical_ndcg.append(_dcg([float(row["utility"]) for row in lexical]) / ideal_dcg)
        hash_ndcg.append(_dcg([float(row["utility"]) for row in hashed]) / ideal_dcg)
        learned_top.append(float(learned[0]["utility"]))
        lexical_top.append(float(lexical[0]["utility"]))
        hash_top.append(float(hashed[0]["utility"]))
    errors = [p - y for p, y in zip(sample_predicted, sample_expected)]
    return {
        "row_count": len(events),
        "metric_sample_count": len(sample_expected),
        "ranked_group_count": len(learned_ndcg),
        "rmse": math.sqrt(sum(e * e for e in errors) / max(1, len(errors))),
        "mae": sum(abs(e) for e in errors) / max(1, len(errors)),
        "spearman_rank_correlation": lg.spearman_correlation(sample_expected, sample_predicted),
        "mean_ndcg_at_10": sum(learned_ndcg) / max(1, len(learned_ndcg)),
        "lexicographic_mean_ndcg_at_10": sum(lexical_ndcg) / max(1, len(lexical_ndcg)),
        "hash_baseline_mean_ndcg_at_10": sum(hash_ndcg) / max(1, len(hash_ndcg)),
        "mean_top1_exact_utility": sum(learned_top) / max(1, len(learned_top)),
        "lexicographic_mean_top1_exact_utility": sum(lexical_top) / max(1, len(lexical_top)),
        "hash_baseline_mean_top1_exact_utility": sum(hash_top) / max(1, len(hash_top)),
    }


def event_census(events: Sequence[Mapping[str, object]]) -> dict[str, object]:
    splits = {}
    for split in ("train", "validation", "test"):
        subset = [event for event in events if event["split"] == split]
        splits[split] = {
            "event_count": len(subset),
            "operation_count": len({event["operation_representative"] for event in subset}),
            "unary_event_count": sum(int(event["arity"]) == 1 for event in subset),
            "binary_event_count": sum(int(event["arity"]) == 2 for event in subset),
            "positive_counts": {
                target: sum(bool(event["labels"][target]) for event in subset if target_applicable(event, target))
                for target in TARGETS
            },
        }
    return {
        "version": __version__,
        "source_height": TRAIN_SOURCE_HEIGHT,
        "target_height": TARGET_HEIGHT,
        "event_count": len(events),
        "operation_count": len({event["operation_representative"] for event in events}),
        "split_census": splits,
        "target_definitions": {
            "novel_function": "candidate result is absent from the exact prior bounded closure",
            "new_derived_isomorphism_type": "candidate result has a carrier-relabeling orbit type absent from the prior closure",
            "new_property_signature": "candidate result adds a new exact unary or binary structural signature",
            "two_state_retraction": "unary candidate is idempotent with a two-element image",
            "semilattice": "binary candidate is associative, commutative, and idempotent on the full carrier",
            "group": "binary candidate is a group operation on the full carrier",
            "quasigroup": "binary candidate is a Latin-square operation",
            "meet_bridge": "binary candidate restricts to a semilattice on the image of a bounded unary retraction",
            "useful_structure": "candidate adds a new isomorphism type or realizes a selected algebraic target",
        },
    }


def representative_predictions(
    events: Sequence[Mapping[str, object]],
    target_guide: TargetLogOddsGuide,
    utility_guide: SparseLinearTermUtilityGuide,
    limit: int = 5,
) -> list[dict[str, object]]:
    selected_operations = [atlas.DISTINGUISHED_SEED_CODE]
    test_operations = sorted({int(event["operation_representative"]) for event in events if event["split"] == "test"})
    selected_operations.extend(test_operations[:4])
    output = []
    for operation in selected_operations:
        rows = [event for event in events if int(event["operation_representative"]) == operation]
        if not rows:
            representative = atlas.canonical_code(operation)
            rows = [event for event in events if int(event["operation_representative"]) == representative]
        for target in ("novel_function", "two_state_retraction", "semilattice", "quasigroup", "meet_bridge"):
            applicable = [row for row in rows if target_applicable(row, target)]
            if not applicable:
                continue
            ranked = target_guide.rank(applicable, target)[:limit]
            output.append(
                {
                    "operation_representative": int(applicable[0]["operation_representative"]),
                    "operation_table": applicable[0]["operation_table"],
                    "target": target,
                    "proposals": [
                        {
                            "event_id": row["event_id"],
                            "candidate_term": row["candidate_term"],
                            "model_score": score,
                            "exact_label": bool(row["labels"][target]),
                            "exact_result_function": row["result_function"],
                            "exact_utility": row["utility"],
                            "utility_prediction": utility_guide.predict(row, target_guide),
                        }
                        for row, score in ranked
                    ],
                }
            )
    return output


def train_all() -> dict[str, object]:
    records = atlas.enumerate_orbits()
    events = generate_events(records)
    partitions = {
        split: tuple(event for event in events if event["split"] == split)
        for split in ("train", "validation", "test")
    }
    # The corpus is an immutable acyclic finite certificate.  Freezing it keeps
    # Python's cyclic collector from repeatedly traversing ~124k nested event
    # dictionaries during model evaluation.
    gc.freeze()
    gc.disable()
    target_guide = train_target_guide(partitions["train"])
    utility_guide, utility_training = train_utility_guide(partitions["train"], target_guide)
    evaluation = {
        "version": __version__,
        "split_protocol": "SHA-256 split by S_3 orbit representative: 70% train, 15% validation, 15% test; no operation orbit crosses a split",
        "candidate_protocol": "all ordered compositions of exact unary and binary closures through height one, evaluated at height two",
        "feature_protocol": "base operation and parent-function features only; candidate result and exact labels are excluded",
        "census": event_census(events),
        "target_guide": {
            split: evaluate_targets_combined(partitions[split], target_guide)
            for split in ("train", "validation", "test")
        },
        "utility_guide": {
            "utility_definition": "0.15 novelty + 0.20 new isomorphism type + 0.10 new property signature + selected structural rewards, capped at 1",
            "training": utility_training,
            "evaluation_policy": "held-out test split only; training history is reported separately",
            "test": utility_ranking_metrics(partitions["test"], utility_guide, target_guide),
        },
        "claim_boundary": {
            "learned": "ranking of bounded term compositions over unseen three-state operation orbits",
            "verified": "every candidate result and target label by exhaustive finite evaluation",
            "not_claimed": "unbounded term discovery, transfer to larger carriers, literature novelty, or autonomous mathematical judgment",
        },
    }
    summary = {
        "version": __version__,
        "model_family": "target-conditioned log-odds term guide plus sparse linear utility guide",
        "event_count": len(events),
        "train_event_count": len(partitions["train"]),
        "validation_event_count": len(partitions["validation"]),
        "test_event_count": len(partitions["test"]),
        "train_operation_count": len({event["operation_representative"] for event in partitions["train"]}),
        "test_operation_count": len({event["operation_representative"] for event in partitions["test"]}),
        "target_count": len(TARGETS),
        "target_vocabulary_size": len(target_guide.vocabulary),
        "utility_feature_count": len(utility_guide.weights),
        "test_novelty_auc": evaluation["target_guide"]["test"]["novel_function"]["roc_auc"],
        "test_novelty_mrr": evaluation["target_guide"]["test"]["novel_function"]["ranking"]["mean_reciprocal_rank"],
        "test_retraction_top5": evaluation["target_guide"]["test"]["two_state_retraction"]["ranking"]["hit_rate_at_5"],
        "test_bridge_top5": evaluation["target_guide"]["test"]["meet_bridge"]["ranking"]["hit_rate_at_5"],
        "test_utility_ndcg_at_10": evaluation["utility_guide"]["test"]["mean_ndcg_at_10"],
        "verifier_authority": "absolute within the finite bounded search; learned scores are advisory",
    }
    predictions = representative_predictions(events, target_guide, utility_guide)
    return {
        "records": records,
        "events": events,
        "partitions": partitions,
        "target_guide": target_guide,
        "utility_guide": utility_guide,
        "evaluation": evaluation,
        "summary": summary,
        "predictions": predictions,
    }


def audit_search(result: Mapping[str, object], deep: bool = False) -> dict[str, object]:
    checks: list[dict[str, object]] = []
    def check(name: str, passed: bool, detail: object = None) -> None:
        checks.append({"name": name, "passed": bool(passed), "detail": detail})

    events = result["events"]
    partitions = result["partitions"]
    ids = [str(event["event_id"]) for event in events]
    check("unique_event_ids", len(ids) == len(set(ids)), len(ids))
    operations = {split: {int(event["operation_representative"]) for event in rows} for split, rows in partitions.items()}
    check("operation_split_isolation", not (operations["train"] & operations["validation"]) and not (operations["train"] & operations["test"]) and not (operations["validation"] & operations["test"]))
    check("complete_orbit_coverage", len(set().union(*operations.values())) == 3330, len(set().union(*operations.values())))
    check("event_result_exact", all(bool(event["result_first_known_by_height_two"]) for event in events))
    check("target_model_nonempty", len(result["target_guide"].vocabulary) > 0, len(result["target_guide"].vocabulary))
    check("utility_model_nonempty", len(result["utility_guide"].weights) > 0, len(result["utility_guide"].weights))
    check("target_model_roundtrip", TargetLogOddsGuide.from_dict(result["target_guide"].as_dict()).as_dict() == result["target_guide"].as_dict())
    check("utility_model_roundtrip", SparseLinearTermUtilityGuide.from_dict(result["utility_guide"].as_dict()).as_dict() == result["utility_guide"].as_dict())
    test = result["evaluation"]["target_guide"]["test"]
    check("novelty_auc_above_chance", float(test["novel_function"]["roc_auc"]) > 0.5, test["novel_function"]["roc_auc"])
    check("retraction_top5_nontrivial", float(test["two_state_retraction"]["ranking"]["hit_rate_at_5"]) > 0.5, test["two_state_retraction"]["ranking"]["hit_rate_at_5"])
    check("bridge_top5_nontrivial", float(test["meet_bridge"]["ranking"]["hit_rate_at_5"]) > 0.5, test["meet_bridge"]["ranking"]["hit_rate_at_5"])
    utility_test = result["evaluation"]["utility_guide"]["test"]
    check("utility_beats_hash_ndcg", float(utility_test["mean_ndcg_at_10"]) > float(utility_test["hash_baseline_mean_ndcg_at_10"]), (utility_test["mean_ndcg_at_10"], utility_test["hash_baseline_mean_ndcg_at_10"]))
    check("utility_rank_positive", float(utility_test["spearman_rank_correlation"]) > 0.0, utility_test["spearman_rank_correlation"])

    if deep:
        sample = tuple(partitions["test"])[::401]
        exact_ok = True
        for event in sample:
            table = atlas.decode_table(int(event["operation_representative"]))
            left = tuple(int(x) for x in event["left_function"])
            right = tuple(int(x) for x in event["right_function"])
            result_function = atlas.apply_table_pointwise(table, left, right)
            if list(result_function) != list(event["result_function"]):
                exact_ok = False
                break
        check("deep_result_reexecution", exact_ok, len(sample))
        forbidden = ("result_", "labels", "exact_utility", "training_label")
        raw_feature_names = set(result["target_guide"].vocabulary)
        check(
            "deep_feature_answer_blindness",
            not any(any(token in name for token in forbidden) for name in raw_feature_names),
        )
        check(
            "deep_utility_uses_learned_scores_only",
            all(name in {"bias", "arity=1", "arity=2"} or name.startswith("target_probability:") for name in result["utility_guide"].weights),
        )
        seed_events = [event for event in events if int(event["operation_representative"]) == atlas.canonical_code(atlas.DISTINGUISHED_SEED_CODE)]
        check("deep_seed_candidates_present", bool(seed_events), len(seed_events))

    return {
        "version": __version__,
        "deep": deep,
        "check_count": len(checks),
        "passed_count": sum(bool(row["passed"]) for row in checks),
        "passed": all(bool(row["passed"]) for row in checks),
        "checks": checks,
    }




def open_trace_text(path: Path, mode: str = "rt"):
    """Open plain or gzip-compressed JSONL trace text."""
    if path.suffix == ".gz":
        return gzip.open(path, mode, encoding="utf-8", newline="")
    return path.open(mode.replace("t", ""), encoding="utf-8", newline="")


def write_gzip_text_deterministic(path: Path, lines: Sequence[str]) -> None:
    """Write reproducible gzip text with mtime=0 and no embedded filename."""
    with path.open("wb") as raw:
        with gzip.GzipFile(filename="", mode="wb", fileobj=raw, mtime=0) as compressed:
            with io.TextIOWrapper(compressed, encoding="utf-8", newline="\n") as handle:
                for line in lines:
                    handle.write(line)

def write_json(path: Path, value: object) -> None:
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def write_events(path: Path, events: Sequence[Mapping[str, object]]) -> None:
    fields = (
        "event_id", "version", "split", "orbit_index", "operation_representative",
        "arity", "source_height", "target_height", "candidate_term",
        "left_function_code", "right_function_code", "left_height", "right_height",
        "prior_closure_size", "result_function_code", "result_canonical_code",
        "labels", "utility",
    )
    lines = (
        json.dumps({field: event[field] for field in fields}, sort_keys=True, separators=(",", ":")) + "\n"
        for event in events
    )
    if path.suffix == ".gz":
        write_gzip_text_deterministic(path, lines)
    else:
        with path.open("w", encoding="utf-8", newline="\n") as handle:
            for line in lines:
                handle.write(line)


def build(output_dir: Path, deep_audit: bool = False, immediate_exit: bool = False) -> dict[str, object]:
    output_dir.mkdir(parents=True, exist_ok=True)
    result = train_all()
    audit = audit_search(result, deep=deep_audit)
    write_json(output_dir / "RESULT_TERM_TARGET_MODEL.json", result["target_guide"].as_dict())
    write_json(output_dir / "RESULT_TERM_UTILITY_MODEL.json", result["utility_guide"].as_dict())
    write_json(output_dir / "RESULT_TERM_SEARCH_EVALUATION.json", result["evaluation"])
    write_json(output_dir / "RESULT_TERM_SEARCH_PREDICTIONS.json", result["predictions"])
    write_json(output_dir / "RESULT_TERM_SEARCH_SUMMARY.json", result["summary"])
    write_json(output_dir / "RESULT_TERM_SEARCH_AUDIT.json", audit)
    write_events(output_dir / "RESULT_TERM_SEARCH_TRACES.jsonl.gz", result["events"])
    if immediate_exit:
        print(json.dumps({"output_dir": str(output_dir), "passed": bool(audit["passed"])}, indent=2), flush=True)
        os._exit(0 if audit["passed"] else 1)
    return {**result, "audit": audit}


def rank_operation(
    operation_code: int,
    arity: int,
    target: str,
    target_model_path: Path,
    utility_model_path: Path,
    limit: int = 10,
) -> dict[str, object]:
    representative = atlas.canonical_code(operation_code)
    record = next(record for record in atlas.enumerate_orbits() if record.representative == representative)
    events = [event for event in candidate_events_for_record(record) if int(event["arity"]) == arity]
    target_model = TargetLogOddsGuide.from_dict(json.loads(target_model_path.read_text(encoding="utf-8")))
    utility_model = SparseLinearTermUtilityGuide.from_dict(json.loads(utility_model_path.read_text(encoding="utf-8")))
    ranked = target_model.rank(events, target)[:limit]
    return {
        "input_operation_code": operation_code,
        "canonical_representative": representative,
        "operation_table": record.profile["table"],
        "arity": arity,
        "target": target,
        "proposals": [
            {
                "candidate_term": event["candidate_term"],
                "learned_target_score": score,
                "learned_utility": utility_model.predict(event, target_model),
                "exact_result": event["result_function"],
                "exact_labels": event["labels"],
                "exact_utility": event["utility"],
            }
            for event, score in ranked
        ],
        "authority": "exact_result, exact_labels, and exact_utility are authoritative; learned scores only order evaluation",
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    build_parser = sub.add_parser("build", help="train, evaluate, audit, and export the term-search guides")
    build_parser.add_argument("--output-dir", type=Path, default=Path("."))
    build_parser.add_argument("--deep-audit", action="store_true")
    audit_parser = sub.add_parser("audit", help="retrain and audit the term-search layer")
    audit_parser.add_argument("--deep", action="store_true")
    rank_parser = sub.add_parser("rank", help="rank and exactly evaluate candidate term compositions")
    rank_parser.add_argument("--operation", type=int, required=True)
    rank_parser.add_argument("--arity", type=int, choices=(1, 2), required=True)
    rank_parser.add_argument("--target", choices=TARGETS, required=True)
    rank_parser.add_argument("--limit", type=int, default=10)
    rank_parser.add_argument("--target-model", type=Path, default=Path("RESULT_TERM_TARGET_MODEL.json"))
    rank_parser.add_argument("--utility-model", type=Path, default=Path("RESULT_TERM_UTILITY_MODEL.json"))
    args = parser.parse_args()
    if args.command == "build":
        build(args.output_dir, deep_audit=args.deep_audit, immediate_exit=True)
        raise AssertionError("unreachable")
    if args.command == "audit":
        result = train_all()
        report = audit_search(result, deep=args.deep)
        print(json.dumps(report, indent=2, sort_keys=True), flush=True)
        os._exit(0 if report["passed"] else 1)
    if args.command == "rank":
        print(json.dumps(rank_operation(args.operation, args.arity, args.target, args.target_model, args.utility_model, args.limit), indent=2, sort_keys=True))
        return 0
    raise AssertionError("unreachable")


if __name__ == "__main__":
    raise SystemExit(main())
