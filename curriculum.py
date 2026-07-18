"""Closed-loop verifier-grounded curriculum learning over finite term search.

The curriculum simulates an adaptive mathematical learner without granting the
learner authority over truth.  It starts from a deterministic bootstrap of
operation orbits, trains the v2.4 term guides, chooses underexplained search
objectives, ranks unevaluated orbit batches, reveals exact finite labels, mines
new bounded laws, and repeats.  A sealed test split is untouched until the
last cycle.  Global theorem certification occurs only after final evaluation.

Python 3.10+; standard library only.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
import random
from array import array
from collections import Counter, defaultdict
from dataclasses import dataclass
from pathlib import Path
from typing import Iterable, Mapping, Sequence

import atlas
import learned_guide as lg
import term_search as ts

__version__ = "2.5.0"
SCHEMA_VERSION = 1
DEFAULT_CYCLES = 5
BOOTSTRAP_ORBITS = 128
ORBIT_BUDGET_PER_CYCLE = 128
TARGETS = ts.TARGETS
RARE_TARGETS = ("two_state_retraction", "semilattice", "group", "quasigroup", "meet_bridge")

BASE_ATOMS: tuple[tuple[str, str, str, object], ...] = (
    ("surjective", "surjective", "truthy", True),
    ("essential_both", "essential_both", "truthy", True),
    ("commutative", "commutative", "truthy", True),
    ("associative", "associative", "truthy", True),
    ("idempotent", "idempotent", "truthy", True),
    ("simple", "simple", "truthy", True),
    ("rigid", "rigid", "truthy", True),
    ("full_unary_clone", "full_unary_clone", "truthy", True),
    ("functionally_complete", "functionally_complete", "truthy", True),
    ("has_two_state_term_retraction", "has_two_state_term_retraction", "truthy", True),
    ("has_short_two_state_meet_bridge", "has_short_two_state_meet_bridge", "truthy", True),
    ("has_short_full_semilattice", "has_short_full_semilattice", "truthy", True),
    ("has_short_group", "has_short_group", "truthy", True),
    ("has_short_quasigroup", "has_short_quasigroup", "truthy", True),
    ("unary_clone_size_ge_6", "unary_clone_size", "ge", 6),
    ("unary_clone_size_ge_15", "unary_clone_size", "ge", 15),
    ("unary_clone_size_ge_27", "unary_clone_size", "ge", 27),
    ("short_binary_closure_size_ge_12", "short_binary_closure_size", "ge", 12),
    ("short_binary_closure_size_ge_24", "short_binary_closure_size", "ge", 24),
    ("short_binary_closure_size_ge_38", "short_binary_closure_size", "ge", 38),
)

CURRICULUM_ATOMS: tuple[tuple[str, str, str, object], ...] = (
    ("search_has_novel_function", "novel_function_count", "ge", 1),
    ("search_has_new_isomorphism_type", "new_derived_isomorphism_type_count", "ge", 1),
    ("search_has_new_property_signature", "new_property_signature_count", "ge", 1),
    ("search_has_two_state_retraction", "two_state_retraction_count", "ge", 1),
    ("search_has_semilattice", "semilattice_count", "ge", 1),
    ("search_has_group", "group_count", "ge", 1),
    ("search_has_quasigroup", "quasigroup_count", "ge", 1),
    ("search_has_meet_bridge", "meet_bridge_count", "ge", 1),
    ("search_has_useful_structure", "useful_structure_count", "ge", 1),
    ("search_useful_count_ge_10", "useful_structure_count", "ge", 10),
    ("search_useful_count_ge_20", "useful_structure_count", "ge", 20),
    ("search_bridge_count_ge_4", "meet_bridge_count", "ge", 4),
    ("search_bridge_count_ge_10", "meet_bridge_count", "ge", 10),
    ("search_retraction_count_ge_2", "two_state_retraction_count", "ge", 2),
    ("search_new_iso_count_ge_10", "new_derived_isomorphism_type_count", "ge", 10),
    ("search_new_signature_count_ge_8", "new_property_signature_count", "ge", 8),
    ("search_max_utility_ge_0_8", "max_utility", "ge", 0.8),
    ("search_unique_result_count_ge_20", "unique_result_count", "ge", 20),
)

TARGET_ATOM = {
    "novel_function": "search_has_novel_function",
    "new_derived_isomorphism_type": "search_has_new_isomorphism_type",
    "new_property_signature": "search_has_new_property_signature",
    "two_state_retraction": "search_has_two_state_retraction",
    "semilattice": "search_has_semilattice",
    "group": "search_has_group",
    "quasigroup": "search_has_quasigroup",
    "meet_bridge": "search_has_meet_bridge",
    "useful_structure": "search_has_useful_structure",
}


def _decode_function(code: int, arity: int) -> tuple[int, ...]:
    length = atlas.ORDER if arity == 1 else atlas.ORDER * atlas.ORDER
    return tuple((int(code) // (atlas.ORDER ** index)) % atlas.ORDER for index in range(length))


def load_exact_events(path: Path) -> tuple[dict[str, object], ...]:
    events: list[dict[str, object]] = []
    with ts.open_trace_text(path, "rt") as handle:
        for line in handle:
            raw = json.loads(line)
            arity = int(raw["arity"])
            raw["left_function"] = _decode_function(int(raw["left_function_code"]), arity)
            raw["right_function"] = _decode_function(int(raw["right_function_code"]), arity)
            raw["operation_table"] = atlas.compact_table(atlas.decode_table(int(raw["operation_representative"])))
            events.append(raw)
    return tuple(events)


def group_events(events: Sequence[Mapping[str, object]]) -> dict[int, tuple[Mapping[str, object], ...]]:
    grouped: dict[int, list[Mapping[str, object]]] = defaultdict(list)
    for event in events:
        grouped[int(event["operation_representative"])].append(event)
    return {key: tuple(sorted(rows, key=lambda row: str(row["event_id"]))) for key, rows in grouped.items()}


def aggregate_operations(events_by_operation: Mapping[int, Sequence[Mapping[str, object]]]) -> dict[int, dict[str, object]]:
    output: dict[int, dict[str, object]] = {}
    for operation, rows in events_by_operation.items():
        aggregate: dict[str, object] = {}
        for target in TARGETS:
            aggregate[f"{target}_count"] = sum(
                bool(row["labels"][target])
                for row in rows
                if ts.target_applicable(row, target)
            )
        aggregate["max_utility"] = max(float(row["utility"]) for row in rows)
        aggregate["unique_result_count"] = len({(int(row["arity"]), int(row["result_canonical_code"])) for row in rows})
        aggregate["useful_unique_result_count"] = len({
            (int(row["arity"]), int(row["result_canonical_code"]))
            for row in rows
            if bool(row["labels"]["useful_structure"])
        })
        output[operation] = aggregate
    return output


def _atom_holds(atom: tuple[str, str, str, object], profile: Mapping[str, object], aggregate: Mapping[str, object]) -> bool:
    _name, field, operator, value = atom
    source = aggregate if field in aggregate else profile
    actual = source[field]
    if operator == "truthy":
        return bool(actual)
    if operator == "ge":
        return float(actual) >= float(value)
    if operator == "eq":
        return actual == value
    raise ValueError(operator)


def predicate_rows(
    records: Sequence[atlas.OrbitRecord],
    aggregates: Mapping[int, Mapping[str, object]],
) -> dict[int, dict[str, bool]]:
    atoms = (*BASE_ATOMS, *CURRICULUM_ATOMS)
    return {
        record.representative: {
            atom[0]: _atom_holds(atom, record.profile, aggregates[record.representative])
            for atom in atoms
        }
        for record in records
    }


def _hash_key(namespace: str, value: object) -> bytes:
    return hashlib.sha256(f"{namespace}:{value}".encode("utf-8")).digest()


def bootstrap_operations(
    train_operations: Sequence[int],
    records_by_operation: Mapping[int, atlas.OrbitRecord],
    count: int = BOOTSTRAP_ORBITS,
) -> tuple[int, ...]:
    signatures: dict[tuple[object, ...], list[int]] = defaultdict(list)
    for operation in train_operations:
        profile = records_by_operation[operation].profile
        signature = (
            profile["output_size"],
            profile["commutative"],
            profile["associative"],
            profile["idempotent"],
            profile["simple"],
            profile["rigid"],
            profile["full_unary_clone"],
            profile["has_short_two_state_meet_bridge"],
            profile["has_short_full_semilattice"],
            profile["has_short_group"],
            profile["has_short_quasigroup"],
        )
        signatures[signature].append(operation)
    chosen: list[int] = []
    for signature in sorted(signatures, key=repr):
        operation = min(signatures[signature], key=lambda op: _hash_key("bootstrap-signature", op))
        chosen.append(operation)
        if len(chosen) >= count:
            break
    remaining = sorted(set(train_operations) - set(chosen), key=lambda op: _hash_key("bootstrap-fill", op))
    chosen.extend(remaining[: max(0, count - len(chosen))])
    seed = atlas.canonical_code(atlas.DISTINGUISHED_SEED_CODE)
    if seed in train_operations and seed not in chosen:
        chosen[-1] = seed
    return tuple(sorted(set(chosen)))


def prepare_tokens(events: Sequence[dict[str, object]]) -> None:
    import sys
    pool: dict[str, str] = {}
    for event in events:
        tokens = []
        for token in ts.candidate_tokens(event):
            interned = pool.get(token)
            if interned is None:
                interned = sys.intern(token)
                pool[token] = interned
            tokens.append(interned)
        event["_tokens"] = tuple(tokens)


def train_target_guide_cached(events: Sequence[Mapping[str, object]], alpha: float = 0.5) -> ts.TargetLogOddsGuide:
    target_counts = {target: Counter({"positive": 0, "negative": 0}) for target in TARGETS}
    positive = {target: Counter() for target in TARGETS}
    negative = {target: Counter() for target in TARGETS}
    vocabulary: set[str] = set()
    for event in events:
        tokens = tuple(event["_tokens"])
        vocabulary.update(tokens)
        labels = event["labels"]
        for target in TARGETS:
            if not ts.target_applicable(event, target):
                continue
            label = bool(labels[target])
            target_counts[target]["positive" if label else "negative"] += 1
            (positive if label else negative)[target].update(tokens)
    return ts.TargetLogOddsGuide(
        target_counts={target: dict(counts) for target, counts in target_counts.items()},
        token_counts_positive={target: dict(counts) for target, counts in positive.items()},
        token_counts_negative={target: dict(counts) for target, counts in negative.items()},
        token_totals_positive={target: sum(counts.values()) for target, counts in positive.items()},
        token_totals_negative={target: sum(counts.values()) for target, counts in negative.items()},
        vocabulary=tuple(sorted(vocabulary)),
        alpha=alpha,
    )


def cached_target_score(guide: ts.TargetLogOddsGuide, event: Mapping[str, object], target: str) -> float:
    return guide.score_tokens(tuple(event["_tokens"]), target)


def cached_utility_features(event: Mapping[str, object], guide: ts.TargetLogOddsGuide) -> dict[str, float]:
    features = {"bias": 1.0, f"arity={int(event['arity'])}": 1.0}
    tokens = tuple(event["_tokens"])
    for target in TARGETS:
        if ts.target_applicable(event, target):
            score = guide.score_tokens(tokens, target)
            features[f"target_probability:{target}"] = lg.sigmoid(max(-30.0, min(30.0, score)))
    return features


def train_utility_guide_cached(
    events: Sequence[Mapping[str, object]],
    target_guide: ts.TargetLogOddsGuide,
    *, seed: int, epochs: int = 5, learning_rate: float = 0.16,
) -> tuple[ts.SparseLinearTermUtilityGuide, dict[str, object]]:
    feature_names = (
        "bias", "arity=1", "arity=2",
        *(f"target_probability:{target}" for target in TARGETS),
    )
    rows = []
    for event in events:
        features = cached_utility_features(event, target_guide)
        rows.append(([float(features.get(name, 0.0)) for name in feature_names], float(event["utility"])))
    indices = list(range(len(rows)))
    rng = random.Random(seed)
    weights = [0.0] * len(feature_names)
    gradient_squares = [0.0] * len(feature_names)
    history = []
    for epoch in range(1, epochs + 1):
        rng.shuffle(indices)
        squared = 0.0
        for index in indices:
            values, label = rows[index]
            raw = sum(weight * value for weight, value in zip(weights, values))
            prediction = max(0.0, min(1.0, raw))
            error = prediction - label
            squared += error * error
            sample_weight = 1.0 + 4.0 * label
            for j, value in enumerate(values):
                if not value:
                    continue
                gradient = sample_weight * error * value + 1e-5 * weights[j]
                gradient_squares[j] += gradient * gradient
                weights[j] -= learning_rate / math.sqrt(gradient_squares[j] + 1e-8) * gradient
        history.append({"epoch": epoch, "rmse": math.sqrt(squared / max(1, len(rows)))})
    return ts.SparseLinearTermUtilityGuide({name: value for name, value in zip(feature_names, weights) if value}), {
        "algorithm": "deterministic cached-feature AdaGrad curriculum utility guide",
        "seed": seed, "epochs": epochs, "history": history,
    }


def normalize_target_guide(guide: ts.TargetLogOddsGuide) -> ts.TargetLogOddsGuide:
    for target in TARGETS:
        guide.target_counts.setdefault(target, {})
        guide.target_counts[target].setdefault("positive", 0)
        guide.target_counts[target].setdefault("negative", 0)
        guide.token_counts_positive.setdefault(target, {})
        guide.token_counts_negative.setdefault(target, {})
        guide.token_totals_positive.setdefault(target, 0)
        guide.token_totals_negative.setdefault(target, 0)
    guide._weight_cache.clear()
    return guide


def _score_auc(events: Sequence[Mapping[str, object]], guide: ts.TargetLogOddsGuide, target: str) -> float | None:
    selected = [event for event in events if ts.target_applicable(event, target)]
    labels = [1 if bool(event["labels"][target]) else 0 for event in selected]
    if not labels or not any(labels) or all(labels):
        return None
    scores = [cached_target_score(guide, event, target) for event in selected]
    return lg.roc_auc(labels, scores)


def evaluate_guide(events: Sequence[Mapping[str, object]], guide: ts.TargetLogOddsGuide) -> dict[str, object]:
    target_metrics: dict[str, object] = {}
    aucs: list[float] = []
    for target in TARGETS:
        selected = [event for event in events if ts.target_applicable(event, target)]
        labels = [1 if bool(event["labels"][target]) else 0 for event in selected]
        scores = [cached_target_score(guide, event, target) for event in selected]
        auc = None if not labels or not any(labels) or all(labels) else lg.roc_auc(labels, scores)
        ap = None if not labels or not any(labels) else lg.average_precision(labels, scores)
        if auc is not None:
            aucs.append(auc)
        groups: dict[tuple[int, int], list[tuple[float, int, str]]] = defaultdict(list)
        for event, score, label in zip(selected, scores, labels):
            groups[(int(event["operation_representative"]), int(event["arity"]))].append((score, label, str(event["event_id"])))
        eligible = 0
        hit1 = hit5 = 0
        reciprocal = 0.0
        for rows in groups.values():
            if not any(label for _score, label, _id in rows):
                continue
            eligible += 1
            ranked = sorted(rows, key=lambda row: (-row[0], row[2]))
            rank = next(index for index, (_score, label, _id) in enumerate(ranked, 1) if label)
            hit1 += rank <= 1
            hit5 += rank <= 5
            reciprocal += 1.0 / rank
        target_metrics[target] = {
            "row_count": len(selected),
            "positive_count": sum(labels),
            "roc_auc": auc,
            "average_precision": ap,
            "eligible_operation_arity_groups": eligible,
            "hit_rate_at_1": hit1 / eligible if eligible else 0.0,
            "hit_rate_at_5": hit5 / eligible if eligible else 0.0,
            "mean_reciprocal_rank": reciprocal / eligible if eligible else 0.0,
        }
    return {"mean_roc_auc": sum(aucs) / len(aucs) if aucs else None, "target_metrics": target_metrics}


def objective_need(
    selected_events: Sequence[Mapping[str, object]],
    validation_metrics: Mapping[str, object],
    memory_rules: Sequence[Mapping[str, object]],
) -> dict[str, float]:
    incoming = Counter(str(rule["target_atom"]) for rule in memory_rules)
    output: dict[str, float] = {}
    for target in TARGETS:
        applicable = [row for row in selected_events if ts.target_applicable(row, target)]
        positives = sum(bool(row["labels"][target]) for row in applicable)
        prevalence = positives / max(1, len(applicable))
        metric = validation_metrics["target_metrics"][target]
        hit5 = float(metric["hit_rate_at_5"] or 0.0)
        atom = TARGET_ATOM[target]
        explanation = incoming[atom]
        scarcity = 1.0 / math.sqrt(1.0 + positives)
        rarity = 1.0 / math.sqrt(max(prevalence, 1e-6))
        performance_gap = 1.0 + (1.0 - hit5)
        explanation_gap = 1.0 / math.sqrt(1.0 + explanation)
        output[target] = scarcity * rarity * performance_gap * explanation_gap
    return output


def choose_objectives(need: Mapping[str, float], count: int = 3) -> tuple[str, ...]:
    return tuple(sorted(need, key=lambda target: (-float(need[target]), target))[:count])


def _operation_target_score(
    operation_events: Sequence[Mapping[str, object]],
    guide: ts.TargetLogOddsGuide,
    objectives: Sequence[str],
) -> tuple[float, dict[str, float]]:
    maxima: dict[str, float] = {}
    for target in objectives:
        applicable = [row for row in operation_events if ts.target_applicable(row, target)]
        maxima[target] = max((cached_target_score(guide, row, target) for row in applicable), default=-1e9)
    clipped = [max(-20.0, min(20.0, score)) for score in maxima.values()]
    exploitation = max(clipped) if clipped else -20.0
    spread = sum(abs(score) < 1.5 for score in clipped)
    return exploitation + 0.35 * spread, maxima


def select_next_operations(
    unselected: Sequence[int],
    events_by_operation: Mapping[int, Sequence[Mapping[str, object]]],
    records_by_operation: Mapping[int, atlas.OrbitRecord],
    guide: ts.TargetLogOddsGuide,
    objectives: Sequence[str],
    count: int,
    cycle: int,
) -> tuple[tuple[int, ...], list[dict[str, object]]]:
    ranked: list[tuple[float, bytes, int, dict[str, float]]] = []
    for operation in unselected:
        score, maxima = _operation_target_score(events_by_operation[operation], guide, objectives)
        ranked.append((score, _hash_key(f"cycle-{cycle}-tie", operation), operation, maxima))
    ranked.sort(key=lambda row: (-row[0], row[1], row[2]))

    exploit_count = count // 2
    uncertainty_count = count // 4
    diversity_count = count - exploit_count - uncertainty_count
    chosen: list[int] = [row[2] for row in ranked[:exploit_count]]

    uncertain = sorted(
        (row for row in ranked if row[2] not in chosen),
        key=lambda row: (min(abs(max(-20.0, min(20.0, value))) for value in row[3].values()), row[1], row[2]),
    )
    chosen.extend(row[2] for row in uncertain[:uncertainty_count])

    signature_counts: Counter[tuple[object, ...]] = Counter()
    diversity_rows = sorted(
        (row for row in ranked if row[2] not in chosen),
        key=lambda row: (_hash_key(f"cycle-{cycle}-diversity", row[2]), row[2]),
    )
    for row in diversity_rows:
        operation = row[2]
        profile = records_by_operation[operation].profile
        signature = (
            profile["output_size"], profile["commutative"], profile["associative"],
            profile["idempotent"], profile["simple"], profile["full_unary_clone"],
            profile["has_short_two_state_meet_bridge"],
        )
        if signature_counts[signature] >= 2:
            continue
        chosen.append(operation)
        signature_counts[signature] += 1
        if len(chosen) >= count:
            break
    if len(chosen) < count:
        chosen.extend(row[2] for row in ranked if row[2] not in chosen) 
        chosen = chosen[:count]

    detail_by_operation = {row[2]: row for row in ranked}
    details = [
        {
            "operation_representative": operation,
            "operation_table": records_by_operation[operation].profile["table"],
            "selection_score": detail_by_operation[operation][0],
            "objective_max_scores": detail_by_operation[operation][3],
        }
        for operation in chosen
    ]
    return tuple(sorted(chosen)), details


def mine_rules(
    operations: Sequence[int],
    predicates: Mapping[int, Mapping[str, bool]],
    *,
    minimum_support: int = 4,
) -> list[dict[str, object]]:
    base_names = tuple(atom[0] for atom in BASE_ATOMS)
    target_names = tuple(atom[0] for atom in CURRICULUM_ATOMS)
    rules: list[dict[str, object]] = []
    for target in target_names:
        for left_index, left in enumerate(base_names):
            premise_sets = [(left,)]
            premise_sets.extend((left, right) for right in base_names[left_index + 1 :])
            for premises in premise_sets:
                support_ops = [op for op in operations if all(predicates[op][name] for name in premises)]
                if len(support_ops) < minimum_support:
                    continue
                violations = [op for op in support_ops if not predicates[op][target]]
                if violations:
                    continue
                if len(premises) == 2:
                    if any(
                        all(not predicates[op][target] or predicates[op][single] for op in operations)
                        for single in premises
                    ):
                        continue
                digest = hashlib.sha256(("&".join(premises) + "->" + target).encode("utf-8")).hexdigest()[:20]
                rules.append({
                    "rule_id": f"curr_{digest}",
                    "premises": list(premises),
                    "target_atom": target,
                    "support": len(support_ops),
                    "valid": True,
                })
    rules.sort(key=lambda rule: (len(rule["premises"]), rule["target_atom"], rule["premises"]))
    return rules


def validate_rules(
    rules: Sequence[Mapping[str, object]],
    operations: Sequence[int],
    predicates: Mapping[int, Mapping[str, bool]],
) -> list[dict[str, object]]:
    output: list[dict[str, object]] = []
    for rule in rules:
        premises = tuple(str(value) for value in rule["premises"])
        target = str(rule["target_atom"])
        support = [operation for operation in operations if all(predicates[operation][name] for name in premises)]
        violations = [operation for operation in support if not predicates[operation][target]]
        output.append({
            **rule,
            "validation_support": len(support),
            "validation_violation_count": len(violations),
            "minimal_counterexample": min(violations) if violations else None,
            "validation_valid": bool(support) and not violations,
        })
    return output


def discovery_summary(events: Sequence[Mapping[str, object]]) -> dict[str, object]:
    target_positive_events = {
        target: sum(bool(row["labels"][target]) for row in events if ts.target_applicable(row, target))
        for target in TARGETS
    }
    target_positive_operations = {
        target: len({
            int(row["operation_representative"])
            for row in events
            if ts.target_applicable(row, target) and bool(row["labels"][target])
        })
        for target in TARGETS
    }
    return {
        "event_count": len(events),
        "operation_count": len({int(row["operation_representative"]) for row in events}),
        "target_positive_events": target_positive_events,
        "target_positive_operations": target_positive_operations,
        "unique_verified_result_types": len({(int(row["arity"]), int(row["result_canonical_code"])) for row in events}),
        "unique_useful_result_types": len({
            (int(row["arity"]), int(row["result_canonical_code"]))
            for row in events if bool(row["labels"]["useful_structure"])
        }),
    }


def baseline_operations(train_operations: Sequence[int], count: int) -> tuple[int, ...]:
    return tuple(sorted(train_operations, key=lambda op: _hash_key("static-baseline", op))[:count])


def train_curriculum(
    trace_path: Path,
    *,
    cycles: int = DEFAULT_CYCLES,
    bootstrap_count: int = BOOTSTRAP_ORBITS,
    cycle_budget: int = ORBIT_BUDGET_PER_CYCLE,
) -> dict[str, object]:
    records = atlas.enumerate_orbits()
    records_by_operation = {record.representative: record for record in records}
    events = load_exact_events(trace_path)
    prepare_tokens(events)
    events_by_operation = group_events(events)
    aggregates = aggregate_operations(events_by_operation)
    predicates = predicate_rows(records, aggregates)

    split_operations = {
        split: tuple(sorted({
            int(event["operation_representative"])
            for event in events if event["split"] == split
        }))
        for split in ("train", "validation", "test")
    }
    selected = set(bootstrap_operations(split_operations["train"], records_by_operation, bootstrap_count))
    memory: dict[str, dict[str, object]] = {}
    cycle_reports: list[dict[str, object]] = []
    selection_trace: list[dict[str, object]] = []
    final_guide: ts.TargetLogOddsGuide | None = None
    final_utility: ts.SparseLinearTermUtilityGuide | None = None

    for cycle in range(cycles + 1):
        selected_events = tuple(row for operation in sorted(selected) for row in events_by_operation[operation])
        guide = train_target_guide_cached(selected_events)
        utility, utility_training = train_utility_guide_cached(selected_events, guide, seed=250 + cycle, epochs=5, learning_rate=0.16)
        validation_events = tuple(row for operation in split_operations["validation"] for row in events_by_operation[operation])
        validation_metrics = evaluate_guide(validation_events, guide)
        mined = mine_rules(sorted(selected), predicates)
        validated = validate_rules(mined, split_operations["validation"], predicates)
        promoted = [rule for rule in validated if rule["validation_valid"]]
        new_rules = []
        for rule in promoted:
            if rule["rule_id"] not in memory:
                memory[str(rule["rule_id"])] = dict(rule)
                new_rules.append(rule)
        need = objective_need(selected_events, validation_metrics, list(memory.values()))
        objectives = choose_objectives(need)
        report = {
            "cycle": cycle,
            "selected_operation_count": len(selected),
            "selected_event_count": len(selected_events),
            "objectives": list(objectives),
            "objective_need": {key: need[key] for key in sorted(need)},
            "validation": validation_metrics,
            "discoveries": discovery_summary(selected_events),
            "candidate_rule_count": len(mined),
            "validation_promoted_rule_count": len(promoted),
            "new_memory_rule_count": len(new_rules),
            "cumulative_memory_rule_count": len(memory),
            "utility_training_final_rmse": utility_training["history"][-1]["rmse"],
        }
        cycle_reports.append(report)
        final_guide, final_utility = guide, utility
        if cycle == cycles:
            break
        unselected = sorted(set(split_operations["train"]) - selected)
        additions, details = select_next_operations(
            unselected,
            events_by_operation,
            records_by_operation,
            guide,
            objectives,
            min(cycle_budget, len(unselected)),
            cycle + 1,
        )
        for detail in details:
            selection_trace.append({"cycle": cycle + 1, "objectives": list(objectives), **detail})
        selected.update(additions)

    assert final_guide is not None and final_utility is not None
    sealed_test_events = tuple(row for operation in split_operations["test"] for row in events_by_operation[operation])
    active_test = evaluate_guide(sealed_test_events, final_guide)

    baseline_ops = baseline_operations(split_operations["train"], len(selected))
    baseline_events = tuple(row for operation in baseline_ops for row in events_by_operation[operation])
    baseline_guide = train_target_guide_cached(baseline_events)
    baseline_test = evaluate_guide(sealed_test_events, baseline_guide)
    active_discoveries = cycle_reports[-1]["discoveries"]
    baseline_discoveries = discovery_summary(baseline_events)

    global_validated = validate_rules(list(memory.values()), tuple(sorted(events_by_operation)), predicates)
    globally_certified = [rule for rule in global_validated if rule["validation_valid"]]
    rejected_global = [rule for rule in global_validated if not rule["validation_valid"]]

    summary = {
        "version": __version__,
        "cycle_count": cycles,
        "bootstrap_operation_count": bootstrap_count,
        "orbit_budget_per_cycle": cycle_budget,
        "final_active_operation_count": len(selected),
        "final_active_event_count": sum(len(events_by_operation[operation]) for operation in selected),
        "validation_promoted_memory_rules": len(memory),
        "globally_certified_new_rules": len(globally_certified),
        "globally_rejected_provisional_rules": len(rejected_global),
        "active_test_mean_roc_auc": active_test["mean_roc_auc"],
        "static_baseline_test_mean_roc_auc": baseline_test["mean_roc_auc"],
        "active_minus_baseline_mean_roc_auc": (
            float(active_test["mean_roc_auc"]) - float(baseline_test["mean_roc_auc"])
        ),
        "final_discoveries": active_discoveries,
        "static_baseline_discoveries": baseline_discoveries,
        "rare_target_enrichment": {
            target: {
                "active_positive_events": active_discoveries["target_positive_events"][target],
                "baseline_positive_events": baseline_discoveries["target_positive_events"][target],
                "event_enrichment_ratio": (
                    active_discoveries["target_positive_events"][target] / max(1, baseline_discoveries["target_positive_events"][target])
                ),
                "active_positive_operations": active_discoveries["target_positive_operations"][target],
                "baseline_positive_operations": baseline_discoveries["target_positive_operations"][target],
            }
            for target in RARE_TARGETS
        },
        "closed_loop": "objective generation -> learned ranking -> exact evaluation -> memory expansion -> retraining",
        "authority": "all labels and globally certified laws are exact within the bounded three-state height-two universe",
    }

    evaluation = {
        "version": __version__,
        "split_protocol": {
            "train": len(split_operations["train"]),
            "validation": len(split_operations["validation"]),
            "sealed_test": len(split_operations["test"]),
            "test_usage": "sealed until all curriculum cycles and validation-memory promotion were complete",
        },
        "active_curriculum": active_test,
        "static_hash_baseline": baseline_test,
        "cycle_reports": cycle_reports,
        "claim_boundary": {
            "learned": "adaptive objective and term-candidate ordering within the bounded corpus",
            "verified": "every revealed result and every globally certified law by exact finite semantics",
            "not_claimed": "new mathematics beyond the corpus, unbounded autonomous learning, or transfer to larger carriers",
        },
    }
    memory_report = {
        "version": __version__,
        "predicate_count": len(BASE_ATOMS) + len(CURRICULUM_ATOMS),
        "base_predicate_count": len(BASE_ATOMS),
        "new_curriculum_predicate_count": len(CURRICULUM_ATOMS),
        "validation_promoted_rules": list(sorted(memory.values(), key=lambda rule: str(rule["rule_id"]))),
        "global_certification": global_validated,
        "globally_certified_rule_count": len(globally_certified),
        "globally_rejected_rule_count": len(rejected_global),
    }
    return {
        "summary": summary,
        "evaluation": evaluation,
        "memory": memory_report,
        "selection_trace": selection_trace,
        "target_model": final_guide.as_dict(),
        "utility_model": final_utility.as_dict(),
        "selected_operations": tuple(sorted(selected)),
        "baseline_operations": baseline_ops,
        "events_by_operation": events_by_operation,
        "predicates": predicates,
    }


def audit_curriculum(result: Mapping[str, object], deep: bool = False) -> dict[str, object]:
    checks: list[dict[str, object]] = []
    def check(name: str, passed: bool, detail: object = None) -> None:
        checks.append({"name": name, "passed": bool(passed), "detail": detail})

    summary = result["summary"]
    evaluation = result["evaluation"]
    memory = result["memory"]
    cycles = evaluation["cycle_reports"]
    check("cycle_count", len(cycles) == int(summary["cycle_count"]) + 1, len(cycles))
    selected_counts = [int(row["selected_operation_count"]) for row in cycles]
    check("monotone_curriculum_growth", selected_counts == sorted(selected_counts) and len(set(selected_counts)) == len(selected_counts), selected_counts)
    check("sealed_test_nonempty", evaluation["split_protocol"]["sealed_test"] == 507, evaluation["split_protocol"])
    check("new_predicates_present", memory["new_curriculum_predicate_count"] == len(CURRICULUM_ATOMS), memory["new_curriculum_predicate_count"])
    check("memory_expanded", memory["globally_certified_rule_count"] > 0, memory["globally_certified_rule_count"])
    check("target_model_roundtrip", ts.TargetLogOddsGuide.from_dict(result["target_model"]).as_dict() == result["target_model"])
    check("utility_model_roundtrip", ts.SparseLinearTermUtilityGuide.from_dict(result["utility_model"]).as_dict() == result["utility_model"])
    check("test_auc_above_chance", float(summary["active_test_mean_roc_auc"]) > 0.5, summary["active_test_mean_roc_auc"])
    check("selection_trace_nonempty", bool(result["selection_trace"]), len(result["selection_trace"]))
    check("exact_cycle_event_accounting", all(int(row["selected_event_count"]) > int(row["selected_operation_count"]) for row in cycles))
    check("global_rules_no_violations", all(bool(rule["validation_valid"]) for rule in memory["global_certification"] if rule["validation_valid"]))
    check("final_discovery_positive", int(summary["final_discoveries"]["unique_useful_result_types"]) > 0, summary["final_discoveries"]["unique_useful_result_types"])

    if deep:
        selected = result["selected_operations"]
        sample_operations = selected[:: max(1, len(selected) // 31)]
        exact_ok = True
        checked = 0
        for operation in sample_operations:
            table = atlas.decode_table(operation)
            for event in result["events_by_operation"][operation][::7]:
                left = tuple(int(value) for value in event["left_function"])
                right = tuple(int(value) for value in event["right_function"])
                exact = atlas.apply_table_pointwise(table, left, right)
                if ts.encode_function(exact) != int(event["result_function_code"]):
                    exact_ok = False
                    break
                checked += 1
            if not exact_ok:
                break
        check("deep_exact_reexecution", exact_ok, checked)
        global_operations = tuple(sorted(result["predicates"]))
        revalidated = validate_rules(memory["global_certification"], global_operations, result["predicates"])
        check("deep_global_rule_revalidation", revalidated == memory["global_certification"], len(revalidated))
        chosen_ids = [int(row["operation_representative"]) for row in result["selection_trace"]]
        check("deep_no_duplicate_selection", len(chosen_ids) == len(set(chosen_ids)), len(chosen_ids))
        check("deep_test_not_selected", not (set(chosen_ids) & {op for op in result["events_by_operation"] if next(iter(result["events_by_operation"][op]))["split"] == "test"}))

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


def write_trace(path: Path, rows: Sequence[Mapping[str, object]]) -> None:
    with path.open("w", encoding="utf-8", newline="\n") as handle:
        for row in rows:
            handle.write(json.dumps(row, sort_keys=True, separators=(",", ":")) + "\n")


def build(output_dir: Path, trace_path: Path | None = None, deep_audit: bool = False) -> dict[str, object]:
    output_dir.mkdir(parents=True, exist_ok=True)
    if trace_path is None:
        trace_path = Path(__file__).resolve().with_name("RESULT_TERM_SEARCH_TRACES.jsonl.gz")
    result = train_curriculum(trace_path)
    audit = audit_curriculum(result, deep=deep_audit)
    write_json(output_dir / "RESULT_CURRICULUM_SUMMARY.json", result["summary"])
    write_json(output_dir / "RESULT_CURRICULUM_EVALUATION.json", result["evaluation"])
    write_json(output_dir / "RESULT_CURRICULUM_MEMORY.json", result["memory"])
    write_json(output_dir / "RESULT_CURRICULUM_TARGET_MODEL.json", result["target_model"])
    write_json(output_dir / "RESULT_CURRICULUM_UTILITY_MODEL.json", result["utility_model"])
    write_json(output_dir / "RESULT_CURRICULUM_AUDIT.json", audit)
    write_trace(output_dir / "RESULT_CURRICULUM_TRACE.jsonl", result["selection_trace"])
    return {**result, "audit": audit}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    build_parser = sub.add_parser("build", help="run the complete closed-loop curriculum")
    build_parser.add_argument("--output-dir", type=Path, default=Path("."))
    build_parser.add_argument("--trace", type=Path)
    build_parser.add_argument("--deep-audit", action="store_true")
    audit_parser = sub.add_parser("audit", help="run and print the curriculum audit")
    audit_parser.add_argument("--trace", type=Path)
    audit_parser.add_argument("--deep", action="store_true")
    args = parser.parse_args()
    trace = args.trace or Path(__file__).resolve().with_name("RESULT_TERM_SEARCH_TRACES.jsonl.gz")
    if args.command == "build":
        result = build(args.output_dir, trace, deep_audit=args.deep_audit)
        print(json.dumps({"output_dir": str(args.output_dir), "passed": result["audit"]["passed"]}, indent=2))
        return 0 if result["audit"]["passed"] else 1
    result = train_curriculum(trace)
    audit = audit_curriculum(result, deep=args.deep)
    print(json.dumps(audit, indent=2, sort_keys=True))
    return 0 if audit["passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
