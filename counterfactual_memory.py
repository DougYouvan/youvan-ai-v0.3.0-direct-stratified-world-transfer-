"""Counterfactual theorem-memory analysis for the causal curriculum.

The analysis freezes each acquisition state from a completed causal run,
reconstructs its learned target guide from the operations available at that
moment, and intervenes only on theorem-memory rules.  It measures:

* full memory versus no memory at every acquisition cycle;
* leave-one-rule-out changes in selected operations and exact one-step yield;
* a validation-only irredundant decision basis that reproduces every original
  acquisition decision without consulting the sealed test or global atlas;
* an end-to-end rerun using only that basis.

The leave-one-out effects are local policy counterfactuals, not claims about a
rule's total long-run causal effect under every possible retraining history.
"""
from __future__ import annotations

import argparse
import json
import math
from collections import defaultdict
from dataclasses import dataclass
from itertools import combinations
from pathlib import Path
from typing import Callable, Mapping, Sequence

import atlas
import causal_curriculum as cc
import curriculum as replay
import term_search as ts

__version__ = "2.7.0-dev"
SCHEMA_VERSION = 1


def read_json(path: Path) -> object:
    return json.loads(path.read_text(encoding="utf-8"))


def read_jsonl(path: Path) -> list[dict[str, object]]:
    return [json.loads(line) for line in path.read_text(encoding="utf-8").splitlines() if line]


def rule_bonus_value(rule: Mapping[str, object]) -> float:
    support = int(rule.get("validation_support", rule.get("support", 0)))
    return min(1.25, 0.10 * math.log1p(support))


def rule_is_actionable(rule: Mapping[str, object], objectives: Sequence[str]) -> bool:
    target = cc.target_from_atom(str(rule["target_atom"]))
    return target in objectives


def rule_matches_operation(
    rule: Mapping[str, object], operation: int, base_rows: Mapping[int, Mapping[str, bool]]
) -> bool:
    row = base_rows[operation]
    return all(bool(row.get(str(name), False)) for name in rule["premises"])


def details_with_rules(
    base_details: Mapping[int, Mapping[str, object]],
    rules: Sequence[Mapping[str, object]],
    objectives: Sequence[str],
    base_rows: Mapping[int, Mapping[str, bool]],
) -> dict[int, dict[str, object]]:
    actionable = [rule for rule in rules if rule_is_actionable(rule, objectives)]
    output: dict[int, dict[str, object]] = {}
    for operation, detail in base_details.items():
        matched: list[str] = []
        bonus = 0.0
        for rule in actionable:
            if rule_matches_operation(rule, operation, base_rows):
                matched.append(str(rule["rule_id"]))
                bonus += rule_bonus_value(rule)
        row = dict(detail)
        row["memory_bonus"] = bonus
        row["matched_memory_rules"] = matched
        row["combined_score"] = float(detail["combined_score"]) + bonus
        output[operation] = row
    return output


def selection_for_rules(
    state: "FrozenCycleState", rule_ids: frozenset[str], records_by_operation: Mapping[int, atlas.OrbitRecord]
) -> tuple[int, ...]:
    rules = [state.rules_by_id[rule_id] for rule_id in sorted(rule_ids) if rule_id in state.active_rule_ids]
    details = details_with_rules(state.base_score_details, rules, state.objectives, state.base_rows)
    return cc.select_from_score_details(
        state.unselected_operations,
        details,
        records_by_operation,
        state.budget,
        state.selection_cycle,
    )


def exact_yield(
    operations: Sequence[int], verifier: cc.ExactFiniteVerifier, objectives: Sequence[str], *, purpose: str
) -> dict[str, object]:
    events = verifier.evaluate_many(tuple(sorted(operations)), purpose=purpose)
    summary = replay.discovery_summary(events)
    return {
        "operation_count": len(operations),
        "event_count": len(events),
        "objective_positive_events": {
            target: sum(
                bool(row["labels"][target])
                for row in events
                if ts.target_applicable(row, target)
            )
            for target in objectives
        },
        "objective_positive_operations": {
            target: len({
                int(row["operation_representative"])
                for row in events
                if ts.target_applicable(row, target) and bool(row["labels"][target])
            })
            for target in objectives
        },
        "unique_verified_result_types": summary["unique_verified_result_types"],
        "unique_useful_result_types": summary["unique_useful_result_types"],
    }


def yield_delta(left: Mapping[str, object], right: Mapping[str, object]) -> dict[str, object]:
    targets = sorted(set(left["objective_positive_events"]) | set(right["objective_positive_events"]))
    return {
        "objective_positive_events": {
            target: int(left["objective_positive_events"][target]) - int(right["objective_positive_events"][target])
            for target in targets
        },
        "objective_positive_operations": {
            target: int(left["objective_positive_operations"][target]) - int(right["objective_positive_operations"][target])
            for target in targets
        },
        "unique_verified_result_types": int(left["unique_verified_result_types"]) - int(right["unique_verified_result_types"]),
        "unique_useful_result_types": int(left["unique_useful_result_types"]) - int(right["unique_useful_result_types"]),
        "event_count": int(left["event_count"]) - int(right["event_count"]),
    }


@dataclass(frozen=True)
class FrozenCycleState:
    selection_cycle: int
    source_cycle: int
    objectives: tuple[str, ...]
    budget: int
    selected_before: tuple[int, ...]
    unselected_operations: tuple[int, ...]
    active_rule_ids: frozenset[str]
    rules_by_id: Mapping[str, Mapping[str, object]]
    base_score_details: Mapping[int, Mapping[str, object]]
    base_rows: Mapping[int, Mapping[str, bool]]
    actual_selection: tuple[int, ...]


def reconstruct_states(
    source_dir: Path,
    records: Sequence[atlas.OrbitRecord],
    verifier: cc.ExactFiniteVerifier,
) -> tuple[list[FrozenCycleState], dict[str, Mapping[str, object]], dict[str, object]]:
    evaluation = read_json(source_dir / "RESULT_CAUSAL_CURRICULUM_EVALUATION.json")
    memory_doc = read_json(source_dir / "RESULT_CAUSAL_CURRICULUM_MEMORY.json")
    summary = read_json(source_dir / "RESULT_CAUSAL_CURRICULUM_SUMMARY.json")
    selection_trace = read_jsonl(source_dir / "RESULT_CAUSAL_CURRICULUM_SELECTION.jsonl")
    if not isinstance(evaluation, dict) or not isinstance(memory_doc, dict) or not isinstance(summary, dict):
        raise TypeError("causal result documents must be JSON objects")

    records_by_operation = {record.representative: record for record in records}
    splits = cc.split_operations(records)
    base_rows = {record.representative: cc.base_predicates(record) for record in records}
    rules = memory_doc["validation_promoted_rules"]
    rules_by_id = {str(rule["rule_id"]): rule for rule in rules}
    trace_by_cycle: dict[int, list[int]] = {}
    for row in selection_trace:
        trace_by_cycle.setdefault(int(row["cycle"]), []).append(int(row["operation_representative"]))

    states: list[FrozenCycleState] = []
    cycle_reports = evaluation["cycle_reports"]
    dummy_utility = ts.SparseLinearTermUtilityGuide(weights={})
    for selection_cycle in range(1, len(cycle_reports)):
        report = cycle_reports[selection_cycle - 1]
        selected_before = tuple(int(value) for value in report["selected_operations"])
        selected_events = verifier.evaluate_many(
            selected_before, purpose="counterfactual_state_reconstruction", cycle=selection_cycle - 1
        )
        target_guide = replay.train_target_guide_cached(selected_events)
        unselected = tuple(sorted(set(splits["train"]) - set(selected_before)))
        objectives = tuple(str(value) for value in report["objectives"])
        base_details: dict[int, dict[str, object]] = {}
        for operation in unselected:
            base_details[operation] = cc.operation_score(
                operation,
                verifier.proposals(operation),
                target_guide,
                dummy_utility,
                objectives,
                (),
                base_rows,
                use_utility=False,
                use_memory=False,
                scout_limit=int(summary["scout_proposals_per_operation"]),
            )
        active_ids = frozenset(
            rule_id
            for rule_id, rule in rules_by_id.items()
            if int(rule["first_validation_cycle"]) <= selection_cycle - 1
        )
        actual = tuple(sorted(trace_by_cycle[selection_cycle]))
        states.append(FrozenCycleState(
            selection_cycle=selection_cycle,
            source_cycle=selection_cycle - 1,
            objectives=objectives,
            budget=int(summary["orbit_budget_per_cycle"]),
            selected_before=selected_before,
            unselected_operations=unselected,
            active_rule_ids=active_ids,
            rules_by_id=rules_by_id,
            base_score_details=base_details,
            base_rows=base_rows,
            actual_selection=actual,
        ))
    return states, rules_by_id, summary


def greedy_irredundant_basis(
    rule_ids: Sequence[str],
    preserves: Callable[[frozenset[str]], bool],
) -> tuple[frozenset[str], list[dict[str, object]]]:
    """Deterministically delete every rule that is unnecessary for decisions.

    The result is irredundant under single-rule deletion for the declared
    frozen decision states.  It is not asserted to be a globally minimum-cardinality set.
    """
    active = set(rule_ids)
    trace: list[dict[str, object]] = []
    changed = True
    while changed:
        changed = False
        for rule_id in sorted(tuple(active)):
            trial = frozenset(active - {rule_id})
            removable = preserves(trial)
            trace.append({
                "rule_id": rule_id,
                "basis_size_before": len(active),
                "removable": removable,
            })
            if removable:
                active.remove(rule_id)
                changed = True
    return frozenset(active), trace


def analyze(
    source_dir: Path,
    *,
    global_predicates_path: Path | None = None,
    rerun_basis: bool = True,
) -> dict[str, object]:
    records = atlas.enumerate_orbits()
    records_by_operation = {record.representative: record for record in records}
    verifier = cc.ExactFiniteVerifier(records_by_operation)
    states, rules_by_id, source_summary = reconstruct_states(source_dir, records, verifier)

    global_status: dict[str, bool] = {}
    memory_doc = read_json(source_dir / "RESULT_CAUSAL_CURRICULUM_MEMORY.json")
    for row in memory_doc["global_certification"]:
        global_status[str(row["rule_id"])] = bool(row["global_valid"])

    cycle_results: list[dict[str, object]] = []
    local_rule_effects: list[dict[str, object]] = []
    actionable_union: set[str] = set()
    target_selections: dict[int, tuple[int, ...]] = {}

    for state in states:
        actionable = frozenset(
            rule_id for rule_id in state.active_rule_ids
            if rule_is_actionable(rules_by_id[rule_id], state.objectives)
            and any(
                rule_matches_operation(rules_by_id[rule_id], operation, state.base_rows)
                for operation in state.unselected_operations
            )
        )
        actionable_union.update(actionable)
        full_selection = selection_for_rules(state, actionable, records_by_operation)
        no_memory_selection = selection_for_rules(state, frozenset(), records_by_operation)
        if full_selection != state.actual_selection:
            raise AssertionError(
                f"failed to reproduce cycle {state.selection_cycle}: "
                f"expected {state.actual_selection[:5]}, obtained {full_selection[:5]}"
            )
        target_selections[state.selection_cycle] = full_selection
        full_yield = exact_yield(
            full_selection, verifier, state.objectives,
            purpose=f"counterfactual_full_cycle_{state.selection_cycle}",
        )
        no_memory_yield = exact_yield(
            no_memory_selection, verifier, state.objectives,
            purpose=f"counterfactual_none_cycle_{state.selection_cycle}",
        )
        cycle_results.append({
            "selection_cycle": state.selection_cycle,
            "source_cycle": state.source_cycle,
            "objectives": list(state.objectives),
            "active_memory_rule_count": len(state.active_rule_ids),
            "actionable_memory_rule_count": len(actionable),
            "full_selection": list(full_selection),
            "no_memory_selection": list(no_memory_selection),
            "changed_operation_count": len(set(full_selection) ^ set(no_memory_selection)) // 2,
            "full_yield": full_yield,
            "no_memory_yield": no_memory_yield,
            "full_minus_no_memory_yield": yield_delta(full_yield, no_memory_yield),
        })

        for rule_id in sorted(actionable):
            counterfactual_ids = actionable - {rule_id}
            without = selection_for_rules(state, counterfactual_ids, records_by_operation)
            admitted = tuple(sorted(set(full_selection) - set(without)))
            displaced = tuple(sorted(set(without) - set(full_selection)))
            without_yield = exact_yield(
                without, verifier, state.objectives,
                purpose=f"counterfactual_without_{rule_id}_cycle_{state.selection_cycle}",
            )
            rule = rules_by_id[rule_id]
            local_rule_effects.append({
                "selection_cycle": state.selection_cycle,
                "rule_id": rule_id,
                "premises": list(rule["premises"]),
                "target_atom": rule["target_atom"],
                "first_validation_cycle": rule["first_validation_cycle"],
                "global_valid": global_status.get(rule_id),
                "bonus_per_match": rule_bonus_value(rule),
                "matched_candidate_operation_count": sum(
                    rule_matches_operation(rule, operation, state.base_rows)
                    for operation in state.unselected_operations
                ),
                "changed_operation_count": len(admitted),
                "operations_admitted_by_rule": list(admitted),
                "operations_displaced_by_rule": list(displaced),
                "full_minus_without_rule_yield": yield_delta(full_yield, without_yield),
            })

    # Rules whose targets are outside the active objectives, or whose premises
    # match no candidate operation, have identically zero policy contribution.
    # They are eliminated analytically before the exact decision-basis search.
    actionable_rule_ids = tuple(sorted(actionable_union))

    def preserves(rule_ids: frozenset[str]) -> bool:
        for state in states:
            active = frozenset(rule_ids & state.active_rule_ids)
            if selection_for_rules(state, active, records_by_operation) != target_selections[state.selection_cycle]:
                return False
        return True

    basis, elimination_trace = greedy_irredundant_basis(actionable_rule_ids, preserves)
    elimination_trace = [
        {
            "rule_id": rule_id,
            "basis_size_before": len(rules_by_id),
            "removable": True,
            "removal_reason": "zero policy contribution under all declared objectives",
        }
        for rule_id in sorted(set(rules_by_id) - actionable_union)
    ] + elimination_trace
    if not preserves(basis):
        raise AssertionError("derived basis does not preserve all acquisition decisions")

    aggregated: list[dict[str, object]] = []
    for rule_id in sorted(actionable_union):
        rows = [row for row in local_rule_effects if row["rule_id"] == rule_id]
        targets = sorted({
            target
            for row in rows
            for target in row["full_minus_without_rule_yield"]["objective_positive_events"]
        })
        aggregated.append({
            "rule_id": rule_id,
            "premises": list(rules_by_id[rule_id]["premises"]),
            "target_atom": rules_by_id[rule_id]["target_atom"],
            "first_validation_cycle": rules_by_id[rule_id]["first_validation_cycle"],
            "global_valid": global_status.get(rule_id),
            "in_irredundant_decision_basis": rule_id in basis,
            "active_cycle_count": len(rows),
            "cycles_changing_selection": sum(int(row["changed_operation_count"]) > 0 for row in rows),
            "total_changed_operations": sum(int(row["changed_operation_count"]) for row in rows),
            "net_objective_positive_event_delta": {
                target: sum(
                    int(row["full_minus_without_rule_yield"]["objective_positive_events"].get(target, 0))
                    for row in rows
                )
                for target in targets
            },
            "net_unique_useful_result_type_delta": sum(
                int(row["full_minus_without_rule_yield"]["unique_useful_result_types"])
                for row in rows
            ),
        })

    rerun: dict[str, object] | None = None
    if rerun_basis:
        if global_predicates_path is None:
            global_predicates_path = source_dir / "RESULT_GLOBAL_PREDICATE_CERTIFICATE.json"
        rerun_result = cc.run_causal_curriculum(
            cycles=int(source_summary["cycle_count"]),
            bootstrap_count=int(source_summary["bootstrap_operation_count"]),
            cycle_budget=int(source_summary["orbit_budget_per_cycle"]),
            use_utility=False,
            use_memory=True,
            global_predicates_path=global_predicates_path,
            objective_policy=str(source_summary["objective_policy"]),
            scout_limit=int(source_summary["scout_proposals_per_operation"]),
            memory_rule_ids=basis,
        )
        source_eval = read_json(source_dir / "RESULT_CAUSAL_CURRICULUM_EVALUATION.json")
        source_selection = tuple(sorted(
            int(row["operation_representative"])
            for row in read_jsonl(source_dir / "RESULT_CAUSAL_CURRICULUM_SELECTION.jsonl")
        ))
        rerun_selection = tuple(sorted(
            int(row["operation_representative"])
            for row in rerun_result["selection_trace"]
        ))
        rerun = {
            "audit": rerun_result["audit"],
            "summary": rerun_result["summary"],
            "selection_trace_identical": source_selection == rerun_selection,
            "final_selected_operations_identical": tuple(rerun_result["selected_operations"]) == tuple(
                source_eval["cycle_reports"][-1]["selected_operations"]
            ),
            "active_test_metrics_identical": rerun_result["evaluation"]["active_curriculum"] == source_eval["active_curriculum"],
            "target_model_identical": rerun_result["target_model"] == read_json(
                source_dir / "RESULT_CAUSAL_CURRICULUM_TARGET_MODEL.json"
            ),
        }

    basis_rows = [{
        **rules_by_id[rule_id],
        "global_valid_posthoc": global_status.get(rule_id),
    } for rule_id in sorted(basis)]
    non_actionable_count = len(rules_by_id) - len(actionable_union)
    result = {
        "summary": {
            "version": __version__,
            "protocol": "frozen-state theorem-memory interventions plus validation-only decision-basis compression",
            "source_validation_memory_rule_count": len(rules_by_id),
            "actionable_rule_count": len(actionable_union),
            "non_actionable_rule_count": non_actionable_count,
            "irredundant_decision_basis_rule_count": len(basis),
            "compression_ratio": len(rules_by_id) / max(1, len(basis)),
            "cycle_count": len(states),
            "basis_uses_sealed_test": False,
            "basis_uses_global_certificate": False,
            "basis_claim": "irredundant under deterministic single-rule deletion for the five frozen acquisition states; not proven minimum-cardinality",
        },
        "cycle_counterfactuals": cycle_results,
        "local_rule_effects": local_rule_effects,
        "aggregated_rule_effects": aggregated,
        "decision_basis": basis_rows,
        "basis_elimination_trace": elimination_trace,
        "basis_rerun": rerun,
    }
    result["audit"] = audit(result)
    return result


def audit(result: Mapping[str, object]) -> dict[str, object]:
    checks: list[dict[str, object]] = []

    def check(name: str, passed: bool, detail: object = None) -> None:
        checks.append({"name": name, "passed": bool(passed), "detail": detail})

    summary = result["summary"]
    cycles = result["cycle_counterfactuals"]
    basis = result["decision_basis"]
    rerun = result["basis_rerun"]
    check("all_cycles_reconstructed", all(row["full_selection"] for row in cycles), len(cycles))
    check("basis_nonempty", len(basis) > 0, len(basis))
    check("basis_strictly_compresses_memory", len(basis) < int(summary["source_validation_memory_rule_count"]), len(basis))
    check("basis_is_validation_only", not summary["basis_uses_sealed_test"] and not summary["basis_uses_global_certificate"])
    check("local_effects_only_actionable_rules", all(row["matched_candidate_operation_count"] > 0 for row in result["local_rule_effects"]))
    if rerun is not None:
        check("basis_rerun_audit_passed", bool(rerun["audit"]["passed"]), rerun["audit"]["passed_count"])
        check("basis_rerun_selection_identical", bool(rerun["selection_trace_identical"]))
        check("basis_rerun_final_operations_identical", bool(rerun["final_selected_operations_identical"]))
        check("basis_rerun_test_metrics_identical", bool(rerun["active_test_metrics_identical"]))
        check("basis_rerun_target_model_identical", bool(rerun["target_model_identical"]))
    return {
        "version": __version__,
        "check_count": len(checks),
        "passed_count": sum(bool(row["passed"]) for row in checks),
        "passed": all(bool(row["passed"]) for row in checks),
        "checks": checks,
    }


def write_json(path: Path, value: object) -> None:
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def write_jsonl(path: Path, rows: Sequence[Mapping[str, object]]) -> None:
    with path.open("w", encoding="utf-8", newline="\n") as handle:
        for row in rows:
            handle.write(json.dumps(row, sort_keys=True, separators=(",", ":")) + "\n")


def build(source_dir: Path, output_dir: Path, *, global_predicates_path: Path | None = None, rerun_basis: bool = True) -> dict[str, object]:
    output_dir.mkdir(parents=True, exist_ok=True)
    result = analyze(
        source_dir,
        global_predicates_path=global_predicates_path,
        rerun_basis=rerun_basis,
    )
    write_json(output_dir / "RESULT_COUNTERFACTUAL_MEMORY_SUMMARY.json", result["summary"])
    write_json(output_dir / "RESULT_COUNTERFACTUAL_MEMORY_CYCLES.json", result["cycle_counterfactuals"])
    write_jsonl(output_dir / "RESULT_COUNTERFACTUAL_RULE_EFFECTS.jsonl", result["local_rule_effects"])
    write_json(output_dir / "RESULT_COUNTERFACTUAL_RULE_AGGREGATES.json", result["aggregated_rule_effects"])
    write_json(output_dir / "RESULT_IRREDUNDANT_DECISION_BASIS.json", result["decision_basis"])
    write_jsonl(output_dir / "RESULT_DECISION_BASIS_ELIMINATION.jsonl", result["basis_elimination_trace"])
    write_json(output_dir / "RESULT_DECISION_BASIS_RERUN.json", result["basis_rerun"])
    write_json(output_dir / "RESULT_COUNTERFACTUAL_MEMORY_AUDIT.json", result["audit"])
    return result


# ---------------------------------------------------------------------------
# v3.7.0 semantic-replay firewall and bounded Boolean grammar growth.
#
# This stage is intentionally implemented beside the earlier counterfactual
# analysis because both are interventions on certified theorem memory.  The
# historical v2.7 functions above remain unchanged.
# ---------------------------------------------------------------------------
BOOLEAN_GROWTH_VERSION = "3.7.0"
BOOLEAN_GROWTH_SCHEMA_VERSION = 1
BOOLEAN_GROWTH_RESULT_FILENAME = "RESULT_AUTONOMOUS_BOOLEAN_THEORY_GROWTH.json"
BOOLEAN_NEGATION_PREFIX = "not:"
BOOLEAN_MIN_SUPPORT = 2
BOOLEAN_CONCEPT_CAPACITY = 4
BOOLEAN_DEFINITION_TOKEN_COST = 5
BOOLEAN_QUERY_TOKEN_COST = 3
BOOLEAN_MAX_CYCLES = 8

BOOLEAN_GUIDED_PUBLIC_FIELDS = frozenset({
    "policy",
    "cycle_index",
    "query_rank",
    "concept_rank",
    "concept_id",
    "extent_sha256",
    "support",
    "signed_literals",
    "target",
    "source_query_id",
    "source_literals",
    "repair_literal",
    "prior_counterexample_operation_code",
    "prior_counterexample_table",
    "prior_counterexample_excluded",
    "definition_token_cost",
    "query_token_cost",
})
BOOLEAN_STATIC_PUBLIC_FIELDS = frozenset({
    "policy",
    "cycle_index",
    "query_rank",
    "concept_rank",
    "concept_id",
    "extent_sha256",
    "support",
    "signed_literals",
    "target",
    "source_query_id",
    "source_literals",
    "repair_literal",
    "definition_token_cost",
    "query_token_cost",
})
BOOLEAN_VERIFIER_ONLY_FIELDS = frozenset({
    "valid",
    "strict_repair",
    "repair_literal_alone_valid",
    "counterexample_operation_code",
    "counterexample_table",
    "minimal_signed_premises",
    "normalized_rule_ids",
})


def _boolean_imports():
    import sparse_theorem_transfer as stt
    import vocabulary_birth as vb

    return stt, vb


def _boolean_universe_mask() -> int:
    return (1 << atlas.OPERATION_COUNT) - 1


def _is_negative_literal(literal: str) -> bool:
    return str(literal).startswith(BOOLEAN_NEGATION_PREFIX)


def _literal_atom(literal: str) -> str:
    value = str(literal)
    return value[len(BOOLEAN_NEGATION_PREFIX):] if _is_negative_literal(value) else value


def _literal_complement(literal: str) -> str:
    value = str(literal)
    return _literal_atom(value) if _is_negative_literal(value) else BOOLEAN_NEGATION_PREFIX + value


def _canonical_signed_literals(literals: Sequence[str]) -> tuple[str, ...]:
    values = tuple(sorted(set(str(value) for value in literals)))
    for value in values:
        if _literal_complement(value) in values:
            raise ValueError("signed premise contains a literal and its complement")
    return values


def _literal_extent(literal: str, extents: Mapping[str, int]) -> int:
    atom = _literal_atom(literal)
    if atom not in extents:
        raise KeyError(f"unknown Boolean-growth atom: {atom}")
    extent = int(extents[atom])
    return (_boolean_universe_mask() ^ extent) if _is_negative_literal(literal) else extent


def _signed_extent(literals: Sequence[str], extents: Mapping[str, int]) -> int:
    canonical = _canonical_signed_literals(literals)
    if not canonical:
        raise ValueError("a Boolean-growth implication source must be nonempty")
    extent = _boolean_universe_mask()
    for literal in canonical:
        extent &= _literal_extent(literal, extents)
    return extent


def _boolean_query_key(source_extent: int, target: str) -> tuple[int, str]:
    return int(source_extent), str(target)


def _boolean_rule_id(premises: Sequence[str], target: str) -> str:
    stt, _vb = _boolean_imports()
    return stt.stable_id("boolean_memory_rule", {
        "premises": list(_canonical_signed_literals(premises)),
        "target": str(target),
    })


def _make_boolean_rule(
    premises: Sequence[str],
    target: str,
    extents: Mapping[str, int],
    *,
    source_stage: str,
) -> dict[str, object]:
    stt, _vb = _boolean_imports()
    canonical = _canonical_signed_literals(premises)
    source_extent = _signed_extent(canonical, extents)
    target_extent = int(extents[str(target)])
    if not stt.exact_implication_from_extent(source_extent, target_extent):
        raise ValueError("attempted to promote a non-theorem")
    return {
        "rule_id": _boolean_rule_id(canonical, str(target)),
        "premises": list(canonical),
        "target": str(target),
        "premise_width": len(canonical),
        "negative_premise_count": sum(_is_negative_literal(value) for value in canonical),
        "support": source_extent.bit_count(),
        "source_stage": str(source_stage),
    }


def boolean_horn_closure(
    seed_literals: Sequence[str],
    rules: Sequence[Mapping[str, object]],
) -> frozenset[str]:
    closure = set(str(value) for value in seed_literals)
    changed = True
    while changed:
        changed = False
        for rule in rules:
            target = str(rule["target"])
            if target in closure:
                continue
            if all(str(value) in closure for value in rule["premises"]):
                closure.add(target)
                changed = True
    return frozenset(closure)


def _rule_clause(rule: Mapping[str, object]) -> tuple[tuple[str, bool], ...] | None:
    """Translate a signed implication into one propositional clause.

    A pair ``(atom, True)`` denotes the positive literal and ``False`` its
    negation.  ``None`` denotes a tautological clause.
    """
    literals: set[tuple[str, bool]] = {(str(rule["target"]), True)}
    for premise in rule["premises"]:
        value = str(premise)
        atom = _literal_atom(value)
        literals.add((atom, True if _is_negative_literal(value) else False))
    for atom, polarity in tuple(literals):
        if (atom, not polarity) in literals:
            return None
    return tuple(sorted(literals))


def _simplify_clauses(
    clauses: Sequence[tuple[tuple[str, bool], ...]],
    assignment: Mapping[str, bool],
) -> tuple[tuple[tuple[str, bool], ...], ...] | None:
    simplified: list[tuple[tuple[str, bool], ...]] = []
    for clause in clauses:
        residual: list[tuple[str, bool]] = []
        satisfied = False
        for atom, polarity in clause:
            if atom in assignment:
                if bool(assignment[atom]) == polarity:
                    satisfied = True
                    break
            else:
                residual.append((atom, polarity))
        if satisfied:
            continue
        if not residual:
            return None
        simplified.append(tuple(residual))
    return tuple(simplified)


def _dpll_satisfiable(
    clauses: Sequence[tuple[tuple[str, bool], ...]],
    assignment: Mapping[str, bool] | None = None,
) -> bool:
    current = dict(assignment or {})
    remaining = tuple(clauses)
    while True:
        simplified = _simplify_clauses(remaining, current)
        if simplified is None:
            return False
        if not simplified:
            return True
        units = sorted(clause[0] for clause in simplified if len(clause) == 1)
        if not units:
            remaining = simplified
            break
        changed = False
        for atom, polarity in units:
            prior = current.get(atom)
            if prior is not None and bool(prior) != polarity:
                return False
            if prior is None:
                current[atom] = polarity
                changed = True
        remaining = simplified
        if not changed:
            break

    polarities: dict[str, set[bool]] = defaultdict(set)
    for clause in remaining:
        for atom, polarity in clause:
            if atom not in current:
                polarities[atom].add(polarity)
    pure = sorted(
        (atom, next(iter(values)))
        for atom, values in polarities.items()
        if len(values) == 1
    )
    if pure:
        extended = dict(current)
        for atom, polarity in pure:
            extended[atom] = polarity
        return _dpll_satisfiable(remaining, extended)

    shortest = min(remaining, key=lambda clause: (len(clause), clause))
    branch_atom = min(atom for atom, _polarity in shortest if atom not in current)
    for polarity in (False, True):
        extended = dict(current)
        extended[branch_atom] = polarity
        if _dpll_satisfiable(remaining, extended):
            return True
    return False


def _boolean_rule_entailed(
    premises: Sequence[str],
    target: str,
    rules: Sequence[Mapping[str, object]],
) -> bool:
    clauses: list[tuple[tuple[str, bool], ...]] = []
    for rule in rules:
        clause = _rule_clause(rule)
        if clause is not None:
            clauses.append(clause)
    for premise in _canonical_signed_literals(premises):
        clauses.append(((_literal_atom(premise), not _is_negative_literal(premise)),))
    clauses.append(((str(target), False),))
    return not _dpll_satisfiable(tuple(clauses))


def _boolean_rule_sort_key(rule: Mapping[str, object]) -> tuple[object, ...]:
    return (
        int(rule["premise_width"]),
        int(rule["negative_premise_count"]),
        -int(rule["support"]),
        tuple(str(value) for value in rule["premises"]),
        str(rule["target"]),
        str(rule["rule_id"]),
    )


def boolean_irredundant_basis(
    rules: Sequence[Mapping[str, object]],
) -> tuple[dict[str, object], ...]:
    unique: dict[str, dict[str, object]] = {
        str(rule["rule_id"]): dict(rule) for rule in rules
    }
    active = sorted(unique.values(), key=_boolean_rule_sort_key)
    index = 0
    while index < len(active):
        candidate = active.pop(index)
        if _boolean_rule_entailed(candidate["premises"], str(candidate["target"]), active):
            continue
        active.insert(index, candidate)
        index += 1
    return tuple(active)


def premise_minimal_signed_subsets(
    literals: Sequence[str],
    target: str,
    extents: Mapping[str, int],
) -> tuple[tuple[str, ...], ...]:
    stt, _vb = _boolean_imports()
    canonical = _canonical_signed_literals(literals)
    target_extent = int(extents[str(target)])
    minimal: list[tuple[str, ...]] = []
    for width in range(1, len(canonical) + 1):
        for premises in combinations(canonical, width):
            source_extent = _signed_extent(premises, extents)
            if source_extent == 0:
                continue
            if stt.exact_implication_from_extent(source_extent, target_extent):
                if not any(set(row).issubset(premises) for row in minimal):
                    minimal.append(tuple(premises))
        if minimal:
            break
    return tuple(minimal)


def _load_exact_v360(source_dir: Path) -> tuple[dict[str, object], dict[str, object]]:
    stt, _vb = _boolean_imports()
    frozen_path = source_dir / stt.RECURSIVE_RESULT_FILENAME
    frozen = read_json(frozen_path)
    if not isinstance(frozen, Mapping):
        raise TypeError("invalid frozen v3.6.0 result")
    rebuilt = stt.build_recursive_theory_growth(source_dir)
    exact = dict(frozen) == rebuilt
    audit = {
        "version": stt.RECURSIVE_VERSION,
        "result": frozen_path.name,
        "frozen_audit_passed": bool(frozen.get("audit", {}).get("passed")),
        "rebuilt_audit_passed": bool(rebuilt.get("audit", {}).get("passed")),
        "semantic_document_identical": exact,
        "frozen_identity_sha256": frozen.get("identity_sha256"),
        "rebuilt_identity_sha256": rebuilt.get("identity_sha256"),
        "passed": bool(frozen.get("audit", {}).get("passed"))
        and bool(rebuilt.get("audit", {}).get("passed"))
        and exact,
    }
    if not audit["passed"]:
        raise ValueError("v3.6.0 fail-closed audit rejected Boolean-growth input")
    return dict(frozen), audit


def _normalized_v350_memory(
    v350: Mapping[str, object],
    extents: Mapping[str, int],
) -> tuple[dict[str, object], ...]:
    stt, _vb = _boolean_imports()
    unique: dict[str, dict[str, object]] = {}
    for fold in v350["folds"]:
        for row in fold["verified_ledger"]:
            if not bool(row["valid"]):
                continue
            target = str(row["target"])
            for premises in stt.premise_minimal_subsets(row["definition_atoms"], target, extents):
                rule = _make_boolean_rule(premises, target, extents, source_stage="v350_normalized")
                unique[str(rule["rule_id"])] = rule
    return tuple(sorted(unique.values(), key=_boolean_rule_sort_key))


def _v350_query_keys(
    v350: Mapping[str, object],
    extents: Mapping[str, int],
) -> frozenset[tuple[int, str]]:
    stt, _vb = _boolean_imports()
    return frozenset(
        _boolean_query_key(stt._premise_extent(row["definition_atoms"], extents), str(row["target"]))
        for fold in v350["folds"]
        for row in fold["verified_ledger"]
    )


def _seed_memory_and_replay_audit(
    v350: Mapping[str, object],
    v360: Mapping[str, object],
    atoms: Sequence[str],
    extents: Mapping[str, int],
) -> tuple[
    tuple[dict[str, object], ...],
    frozenset[tuple[int, str]],
    tuple[dict[str, object], ...],
    dict[str, object],
]:
    stt, vb = _boolean_imports()
    normalized_v350 = _normalized_v350_memory(v350, extents)
    v350_basis = boolean_irredundant_basis(normalized_v350)
    v350_seen = set(_v350_query_keys(v350, extents))
    candidates = stt.build_repair_candidate_pool(atoms, extents, v350)
    extent_by_id = {str(row["concept_id"]): int(row["extent"]) for row in candidates}

    all_seen = set(v350_seen)
    replay_rows: list[dict[str, object]] = []
    novel_rows: list[dict[str, object]] = []
    novel_failed: list[dict[str, object]] = []
    novel_rule_candidates: dict[str, dict[str, object]] = {}
    for row in v360["counterexample_guided_policy"]["verified_ledger"]:
        source_extent = extent_by_id[str(row["concept_id"])]
        key = _boolean_query_key(source_extent, str(row["target"]))
        replay = key in v350_seen
        summary = {
            "query_id": stt.stable_id("semantic_query", {
                "extent_sha256": vb.extent_sha256(source_extent),
                "target": str(row["target"]),
            }),
            "source_extent_sha256": vb.extent_sha256(source_extent),
            "target": str(row["target"]),
            "valid": bool(row["valid"]),
            "semantic_replay_of_v350": replay,
            "source_v360_query_rank": int(row["query_rank"]),
        }
        (replay_rows if replay else novel_rows).append(summary)
        all_seen.add(key)
        if not replay and not bool(row["valid"]):
            novel_failed.append({
                "source_query_id": summary["query_id"],
                "literals": list(_canonical_signed_literals((
                    *row["source_parent_definition_atoms"],
                    str(row["repair_atom"]),
                ))),
                "target": str(row["target"]),
                "counterexample_operation_code": int(row["counterexample_operation_code"]),
                "counterexample_table": row["counterexample_table"],
            })
        if not replay and bool(row["valid"]):
            for premises in row["minimal_old_language_premises"]:
                rule = _make_boolean_rule(
                    premises,
                    str(row["target"]),
                    extents,
                    source_stage="v360_semantically_novel",
                )
                novel_rule_candidates[str(rule["rule_id"])] = rule

    basis = list(v350_basis)
    promoted: list[dict[str, object]] = []
    for rule in sorted(novel_rule_candidates.values(), key=_boolean_rule_sort_key):
        if _boolean_rule_entailed(rule["premises"], str(rule["target"]), basis):
            continue
        basis.append(rule)
        promoted.append(rule)
    final_basis = boolean_irredundant_basis(basis)
    replay_audit = {
        "v350_semantic_query_count": len(v350_seen),
        "v360_total_query_count": len(replay_rows) + len(novel_rows),
        "v360_semantic_replay_count": len(replay_rows),
        "v360_semantically_novel_query_count": len(novel_rows),
        "v360_accepted_replay_count": sum(bool(row["valid"]) for row in replay_rows),
        "v360_accepted_novel_query_count": sum(bool(row["valid"]) for row in novel_rows),
        "v360_failed_novel_query_count": sum(not bool(row["valid"]) for row in novel_rows),
        "v360_unique_normalized_novel_rule_candidate_count": len(novel_rule_candidates),
        "v360_propositionally_novel_promoted_rule_count": len(promoted),
        "v350_normalized_rule_count": len(normalized_v350),
        "v350_irredundant_basis_rule_count": len(v350_basis),
        "seed_basis_after_v360_rule_count": len(final_basis),
        "semantic_replay_query_ids_sha256": stt.canonical_json_sha256(sorted(
            str(row["query_id"]) for row in replay_rows
        )),
        "semantic_novel_query_ids_sha256": stt.canonical_json_sha256(sorted(
            str(row["query_id"]) for row in novel_rows
        )),
        "promoted_rules": promoted,
    }
    return final_basis, frozenset(all_seen), tuple(novel_failed), replay_audit


def _initial_signed_frontier(v350: Mapping[str, object]) -> tuple[dict[str, object], ...]:
    stt, _vb = _boolean_imports()
    concepts, failed, _outcomes = stt._parent_memory(v350)
    frontier: list[dict[str, object]] = []
    for concept_id in sorted(failed):
        parent = concepts[concept_id]
        base = _canonical_signed_literals(parent["canonical_definition_atoms"])
        for target in sorted(failed[concept_id]):
            row = failed[concept_id][target]
            frontier.append({
                "source_query_id": str(row["theorem_id"]),
                "literals": list(base),
                "target": str(target),
                "counterexample_operation_code": int(row["counterexample_operation_code"]),
                "counterexample_table": row["counterexample_table"],
            })
    return tuple(frontier)


def _repair_literal_options(
    atoms: Sequence[str],
    operation_code: int,
    extents: Mapping[str, int],
    *,
    mode: str,
    guided: bool,
) -> tuple[str, ...]:
    options: list[str] = []
    for atom in sorted(str(value) for value in atoms):
        holds = bool((int(extents[atom]) >> int(operation_code)) & 1)
        if mode in ("positive", "both") and (not guided or not holds):
            options.append(atom)
        if mode in ("negative", "both") and (not guided or holds):
            options.append(BOOLEAN_NEGATION_PREFIX + atom)
    return tuple(options)


def _candidate_trace_order(trace: Mapping[str, object]) -> tuple[object, ...]:
    return (
        tuple(str(value) for value in trace["source_literals"]),
        str(trace["repair_literal"]),
        str(trace["source_query_id"]),
        str(trace["target"]),
    )


def build_boolean_candidate_pool(
    frontier: Sequence[Mapping[str, object]],
    atoms: Sequence[str],
    extents: Mapping[str, int],
    seen_queries: frozenset[tuple[int, str]] | set[tuple[int, str]],
    active_rules: Sequence[Mapping[str, object]],
    *,
    cycle_index: int,
    mode: str,
    guided: bool,
) -> tuple[dict[str, object], ...]:
    stt, vb = _boolean_imports()
    grouped: dict[int, dict[str, object]] = {}
    for source in frontier:
        source_literals = _canonical_signed_literals(source["literals"])
        source_extent = _signed_extent(source_literals, extents)
        target = str(source["target"])
        operation_code = int(source["counterexample_operation_code"])
        if operation_code < 0 or operation_code >= atlas.OPERATION_COUNT:
            raise ValueError("frontier counterexample lies outside the complete atlas")
        if not ((source_extent >> operation_code) & 1):
            raise ValueError("frontier counterexample does not satisfy its source")
        if (int(extents[target]) >> operation_code) & 1:
            raise ValueError("frontier counterexample satisfies its failed target")

        for repair_literal in _repair_literal_options(
            atoms,
            operation_code,
            extents,
            mode=mode,
            guided=guided,
        ):
            if repair_literal in source_literals or _literal_complement(repair_literal) in source_literals:
                continue
            if repair_literal in (target, BOOLEAN_NEGATION_PREFIX + target):
                continue
            signed_literals = _canonical_signed_literals((*source_literals, repair_literal))
            extent = source_extent & _literal_extent(repair_literal, extents)
            if extent.bit_count() < BOOLEAN_MIN_SUPPORT or extent == source_extent:
                continue
            query_key = _boolean_query_key(extent, target)
            if query_key in seen_queries:
                continue
            if _boolean_rule_entailed(signed_literals, target, active_rules):
                continue
            if guided and ((extent >> operation_code) & 1):
                raise AssertionError("guided repair failed to exclude its retained counterexample")
            group = grouped.setdefault(extent, {
                "concept_id": "boolean_" + vb.extent_sha256(extent)[:16],
                "extent": extent,
                "extent_sha256": vb.extent_sha256(extent),
                "support": extent.bit_count(),
                "traces": [],
            })
            group["traces"].append({
                "source_query_id": str(source["source_query_id"]),
                "source_literals": list(source_literals),
                "repair_literal": repair_literal,
                "signed_literals": list(signed_literals),
                "target": target,
                "prior_counterexample_operation_code": operation_code,
                "prior_counterexample_table": source["counterexample_table"],
            })

    candidates: list[dict[str, object]] = []
    for extent, group in grouped.items():
        trace_by_key: dict[tuple[object, ...], dict[str, object]] = {}
        for trace in group["traces"]:
            key = _candidate_trace_order(trace)
            trace_by_key[key] = trace
        traces = [trace_by_key[key] for key in sorted(trace_by_key)]
        unique_targets = sorted({str(trace["target"]) for trace in traces})
        unique_witnesses = sorted({
            (str(trace["target"]), int(trace["prior_counterexample_operation_code"]))
            for trace in traces
        })
        aliases = sorted({
            (
                tuple(str(value) for value in trace["source_literals"]),
                str(trace["repair_literal"]),
            )
            for trace in traces
        })
        candidates.append({
            "concept_id": str(group["concept_id"]),
            "extent": extent,
            "extent_sha256": str(group["extent_sha256"]),
            "support": int(group["support"]),
            "definition_aliases": [
                {"source_literals": list(source_literals), "repair_literal": repair_literal}
                for source_literals, repair_literal in aliases
            ],
            "definition_alias_count": len(aliases),
            "unique_target_count": len(unique_targets),
            "witness_trace_count": len(unique_witnesses),
            "traces": traces,
            "cycle_index": int(cycle_index),
            "grammar_mode": str(mode),
        })
    if guided:
        candidates.sort(key=lambda row: (
            -int(row["unique_target_count"]),
            -int(row["witness_trace_count"]),
            -int(row["support"]),
            str(row["concept_id"]),
        ))
    else:
        candidates.sort(key=lambda row: (
            -int(row["unique_target_count"]),
            -int(row["support"]),
            str(row["concept_id"]),
        ))
    return tuple(candidates)


def _canonical_trace_per_target(candidate: Mapping[str, object]) -> tuple[dict[str, object], ...]:
    by_target: dict[str, dict[str, object]] = {}
    for trace in candidate["traces"]:
        target = str(trace["target"])
        prior = by_target.get(target)
        if prior is None or _candidate_trace_order(trace) < _candidate_trace_order(prior):
            by_target[target] = dict(trace)
    return tuple(by_target[target] for target in sorted(by_target))


def build_boolean_schedule(
    candidates: Sequence[Mapping[str, object]],
    *,
    cycle_index: int,
    guided: bool,
    selected_concept_count: int,
    query_cap: int | None,
) -> tuple[tuple[dict[str, object], ...], tuple[dict[str, object], ...], int]:
    selected = tuple(candidates[:selected_concept_count])
    public_concepts = tuple({
        "concept_rank": rank,
        "concept_id": str(candidate["concept_id"]),
        "extent_sha256": str(candidate["extent_sha256"]),
        "support": int(candidate["support"]),
        "definition_alias_count": int(candidate["definition_alias_count"]),
        "definition_aliases": list(candidate["definition_aliases"]),
        "unique_target_count": int(candidate["unique_target_count"]),
        "witness_trace_count": int(candidate["witness_trace_count"]),
    } for rank, candidate in enumerate(selected, start=1))

    queues = [_canonical_trace_per_target(candidate) for candidate in selected]
    ordered: list[tuple[int, Mapping[str, object], Mapping[str, object]]] = []
    level = 0
    while True:
        added = False
        for concept_rank, (candidate, queue) in enumerate(zip(selected, queues), start=1):
            if level < len(queue):
                ordered.append((concept_rank, candidate, queue[level]))
                added = True
        if not added:
            break
        level += 1
    if query_cap is not None:
        ordered = ordered[:query_cap]

    schedule: list[dict[str, object]] = []
    for concept_rank, candidate, trace in ordered:
        common = {
            "policy": "counterexample_guided_boolean_growth" if guided else "failure_status_only_boolean_control",
            "cycle_index": int(cycle_index),
            "query_rank": len(schedule) + 1,
            "concept_rank": int(concept_rank),
            "concept_id": str(candidate["concept_id"]),
            "extent_sha256": str(candidate["extent_sha256"]),
            "support": int(candidate["support"]),
            "signed_literals": list(trace["signed_literals"]),
            "target": str(trace["target"]),
            "source_query_id": str(trace["source_query_id"]),
            "source_literals": list(trace["source_literals"]),
            "repair_literal": str(trace["repair_literal"]),
            "definition_token_cost": BOOLEAN_DEFINITION_TOKEN_COST,
            "query_token_cost": BOOLEAN_QUERY_TOKEN_COST,
        }
        if guided:
            common.update({
                "prior_counterexample_operation_code": int(trace["prior_counterexample_operation_code"]),
                "prior_counterexample_table": trace["prior_counterexample_table"],
                "prior_counterexample_excluded": True,
            })
            if set(common) != BOOLEAN_GUIDED_PUBLIC_FIELDS:
                raise AssertionError("guided Boolean schedule violates its public schema")
        else:
            if set(common) != BOOLEAN_STATIC_PUBLIC_FIELDS:
                raise AssertionError("static Boolean schedule violates its public schema")
        schedule.append(common)
    token_cost = len(selected) * BOOLEAN_DEFINITION_TOKEN_COST + len(schedule) * BOOLEAN_QUERY_TOKEN_COST
    return public_concepts, tuple(schedule), token_cost


def verify_boolean_schedule(
    schedule: Sequence[Mapping[str, object]],
    candidate_extent_by_id: Mapping[str, int],
    extents: Mapping[str, int],
) -> tuple[dict[str, object], ...]:
    stt, _vb = _boolean_imports()
    verified: list[dict[str, object]] = []
    for proposal in schedule:
        fields = set(proposal)
        if fields not in (BOOLEAN_GUIDED_PUBLIC_FIELDS, BOOLEAN_STATIC_PUBLIC_FIELDS):
            raise ValueError("Boolean-growth proposal violates the label firewall")
        concept_id = str(proposal["concept_id"])
        source_extent = int(candidate_extent_by_id[concept_id])
        signed_literals = _canonical_signed_literals(proposal["signed_literals"])
        if source_extent != _signed_extent(signed_literals, extents):
            raise ValueError("public Boolean concept does not match its certified extent")
        target = str(proposal["target"])
        target_extent = int(extents[target])
        parent_extent = _signed_extent(proposal["source_literals"], extents)
        repair_extent = _literal_extent(str(proposal["repair_literal"]), extents)
        valid = stt.exact_implication_from_extent(source_extent, target_extent)
        repair_alone_valid = stt.exact_implication_from_extent(repair_extent, target_extent)
        strict = bool(
            valid
            and not stt.exact_implication_from_extent(parent_extent, target_extent)
            and not repair_alone_valid
        )
        counterexample = stt._counterexample_code(source_extent, target_extent)
        minimal = premise_minimal_signed_subsets(signed_literals, target, extents) if valid else ()
        verified.append({
            **proposal,
            "valid": valid,
            "strict_repair": strict,
            "repair_literal_alone_valid": repair_alone_valid,
            "counterexample_operation_code": counterexample,
            "counterexample_table": (
                atlas.compact_table(atlas.decode_table(counterexample))
                if counterexample is not None else None
            ),
            "minimal_signed_premises": [list(row) for row in minimal],
            "normalized_rule_ids": sorted(_boolean_rule_id(row, target) for row in minimal),
        })
    return tuple(verified)


def _promote_boolean_rules(
    verified: Sequence[Mapping[str, object]],
    active_basis: Sequence[Mapping[str, object]],
    extents: Mapping[str, int],
    *,
    source_stage: str,
) -> tuple[tuple[dict[str, object], ...], tuple[dict[str, object], ...], tuple[str, ...]]:
    candidates: dict[str, dict[str, object]] = {}
    for row in verified:
        if not bool(row["valid"]):
            continue
        target = str(row["target"])
        for premises in row["minimal_signed_premises"]:
            rule = _make_boolean_rule(premises, target, extents, source_stage=source_stage)
            candidates[str(rule["rule_id"])] = rule

    basis_before_ids = {str(rule["rule_id"]) for rule in active_basis}
    working = [dict(rule) for rule in active_basis]
    promoted: list[dict[str, object]] = []
    for rule in sorted(candidates.values(), key=_boolean_rule_sort_key):
        if _boolean_rule_entailed(rule["premises"], str(rule["target"]), working):
            continue
        working.append(rule)
        promoted.append(rule)
    basis_after = boolean_irredundant_basis(working)
    basis_after_ids = {str(rule["rule_id"]) for rule in basis_after}
    removed = tuple(sorted(basis_before_ids - basis_after_ids))
    return basis_after, tuple(promoted), removed


def _next_frontier(verified: Sequence[Mapping[str, object]]) -> tuple[dict[str, object], ...]:
    stt, vb = _boolean_imports()
    frontier: list[dict[str, object]] = []
    for row in verified:
        if bool(row["valid"]):
            continue
        query_id = stt.stable_id("boolean_failed_query", {
            "extent_sha256": str(row["extent_sha256"]),
            "target": str(row["target"]),
        })
        frontier.append({
            "source_query_id": query_id,
            "literals": list(row["signed_literals"]),
            "target": str(row["target"]),
            "counterexample_operation_code": int(row["counterexample_operation_code"]),
            "counterexample_table": row["counterexample_table"],
        })
    frontier.sort(key=lambda row: (
        tuple(str(value) for value in row["literals"]),
        str(row["target"]),
        str(row["source_query_id"]),
    ))
    return tuple(frontier)


def _cycle_metrics(
    selected_concepts: Sequence[Mapping[str, object]],
    schedule: Sequence[Mapping[str, object]],
    verified: Sequence[Mapping[str, object]],
    promoted: Sequence[Mapping[str, object]],
    token_cost: int,
    basis_before_count: int,
    basis_after_count: int,
) -> dict[str, object]:
    accepted = [row for row in verified if bool(row["valid"])]
    strict = [row for row in accepted if bool(row["strict_repair"])]
    return {
        "selected_concept_count": len(selected_concepts),
        "query_count": len(schedule),
        "token_cost": int(token_cost),
        "accepted_query_count": len(accepted),
        "strict_repair_count": len(strict),
        "retained_counterexample_count": len(verified) - len(accepted),
        "propositionally_novel_promoted_rule_count": len(promoted),
        "basis_rule_count_before": int(basis_before_count),
        "basis_rule_count_after": int(basis_after_count),
        "accepted_queries_per_100_tokens": 100.0 * len(accepted) / token_cost if token_cost else 0.0,
        "promoted_rules_per_100_tokens": 100.0 * len(promoted) / token_cost if token_cost else 0.0,
    }


def run_boolean_growth_trajectory(
    initial_frontier: Sequence[Mapping[str, object]],
    atoms: Sequence[str],
    extents: Mapping[str, int],
    initial_seen: frozenset[tuple[int, str]],
    initial_basis: Sequence[Mapping[str, object]],
    *,
    guided: bool,
    matched_plan: Sequence[Mapping[str, int]] | None = None,
) -> dict[str, object]:
    stt, _vb = _boolean_imports()
    frontier = tuple(dict(row) for row in initial_frontier)
    seen = set(initial_seen)
    basis = tuple(dict(rule) for rule in initial_basis)
    cycles: list[dict[str, object]] = []
    terminal: dict[str, object] | None = None

    for cycle_index in range(1, BOOLEAN_MAX_CYCLES + 1):
        mode = "negative" if cycle_index == 1 else "both"
        candidates = build_boolean_candidate_pool(
            frontier,
            atoms,
            extents,
            seen,
            basis,
            cycle_index=cycle_index,
            mode=mode,
            guided=guided,
        )
        if matched_plan is None:
            selected_count = min(BOOLEAN_CONCEPT_CAPACITY, len(candidates))
            query_cap = None
        else:
            if cycle_index > len(matched_plan):
                selected_count = 0
                query_cap = 0
            else:
                selected_count = int(matched_plan[cycle_index - 1]["selected_concept_count"])
                query_cap = int(matched_plan[cycle_index - 1]["query_count"])
                if len(candidates) < selected_count:
                    raise ValueError("static control lacks enough concepts for the matched budget")

        if not candidates or selected_count == 0:
            fixed = len(candidates) == 0
            terminal = {
                "cycle_index": cycle_index,
                "frontier_failed_query_count": len(frontier),
                "candidate_extent_count": len(candidates),
                "candidate_query_count": sum(int(row["unique_target_count"]) for row in candidates),
                "reason": (
                    "no admissible unseen propositionally unsettled refinement"
                    if fixed else "matched control budget exhausted"
                ),
                "certified_fixed_point_under_declared_grammar": fixed,
            }
            break

        public_concepts, schedule, token_cost = build_boolean_schedule(
            candidates,
            cycle_index=cycle_index,
            guided=guided,
            selected_concept_count=selected_count,
            query_cap=query_cap,
        )
        if matched_plan is not None and len(schedule) != query_cap:
            raise ValueError("static control cannot spend the exact matched query budget")
        extent_by_id = {str(row["concept_id"]): int(row["extent"]) for row in candidates}
        verified = verify_boolean_schedule(schedule, extent_by_id, extents)
        basis_before = basis
        basis, promoted, removed = _promote_boolean_rules(
            verified,
            basis,
            extents,
            source_stage=f"v370_cycle_{cycle_index}_{'guided' if guided else 'static'}",
        )
        for row in schedule:
            source_extent = extent_by_id[str(row["concept_id"])]
            seen.add(_boolean_query_key(source_extent, str(row["target"])))
        metrics = _cycle_metrics(
            public_concepts,
            schedule,
            verified,
            promoted,
            token_cost,
            len(basis_before),
            len(basis),
        )
        cycles.append({
            "cycle_index": cycle_index,
            "grammar_mode": mode,
            "frontier_failed_query_count": len(frontier),
            "candidate_extent_count": len(candidates),
            "candidate_query_count": sum(int(row["unique_target_count"]) for row in candidates),
            "selected_concepts": list(public_concepts),
            "public_schedule_sha256": stt.canonical_json_sha256(schedule),
            "public_schedule": list(schedule),
            "verified_ledger": list(verified),
            "promoted_propositionally_novel_rules": list(promoted),
            "basis_removed_rule_ids_after_reminimization": list(removed),
            "metrics": metrics,
        })
        frontier = _next_frontier(verified)

    if terminal is None:
        terminal = {
            "cycle_index": BOOLEAN_MAX_CYCLES + 1,
            "frontier_failed_query_count": len(frontier),
            "candidate_extent_count": None,
            "candidate_query_count": None,
            "reason": "maximum cycle cap reached",
            "certified_fixed_point_under_declared_grammar": False,
        }

    aggregate = {
        "query_cycle_count": len(cycles),
        "selected_concept_count": sum(int(row["metrics"]["selected_concept_count"]) for row in cycles),
        "query_count": sum(int(row["metrics"]["query_count"]) for row in cycles),
        "token_cost": sum(int(row["metrics"]["token_cost"]) for row in cycles),
        "accepted_query_count": sum(int(row["metrics"]["accepted_query_count"]) for row in cycles),
        "strict_repair_count": sum(int(row["metrics"]["strict_repair_count"]) for row in cycles),
        "retained_counterexample_count": sum(int(row["metrics"]["retained_counterexample_count"]) for row in cycles),
        "propositionally_novel_promoted_rule_count": sum(
            int(row["metrics"]["propositionally_novel_promoted_rule_count"]) for row in cycles
        ),
        "initial_basis_rule_count": len(initial_basis),
        "final_basis_rule_count": len(basis),
        "net_basis_growth": len(basis) - len(initial_basis),
        "fixed_point_reached": bool(terminal["certified_fixed_point_under_declared_grammar"]),
    }
    return {
        "cycles": cycles,
        "terminal_check": terminal,
        "aggregate": aggregate,
        "final_irredundant_memory_basis": list(basis),
        "seen_semantic_query_count": len(seen),
    }


def _positive_frontier_certificate(
    novel_failed_v360: Sequence[Mapping[str, object]],
    atoms: Sequence[str],
    extents: Mapping[str, int],
    seen_queries: frozenset[tuple[int, str]],
    active_basis: Sequence[Mapping[str, object]],
) -> dict[str, object]:
    candidates = build_boolean_candidate_pool(
        novel_failed_v360,
        atoms,
        extents,
        seen_queries,
        active_basis,
        cycle_index=0,
        mode="positive",
        guided=True,
    )
    return {
        "source_novel_failed_query_count": len(novel_failed_v360),
        "candidate_extent_count": len(candidates),
        "candidate_query_count": sum(int(row["unique_target_count"]) for row in candidates),
        "positive_one_literal_frontier_exhausted": len(candidates) == 0,
        "triggered_next_grammar": "one negated old-language literal" if len(candidates) == 0 else None,
    }


def audit_boolean_growth_result(
    result: Mapping[str, object],
    v350: Mapping[str, object],
    v360: Mapping[str, object],
    atoms: Sequence[str],
    extents: Mapping[str, int],
) -> dict[str, object]:
    stt, _vb = _boolean_imports()
    checks: list[dict[str, object]] = []

    def check(name: str, passed: bool, detail: object = None) -> None:
        checks.append({"name": name, "passed": bool(passed), "detail": detail})

    seed_basis, seen, novel_failed, replay = _seed_memory_and_replay_audit(
        v350, v360, atoms, extents
    )
    check("semantic_replay_audit_exact", replay == result["semantic_replay_audit"])
    check("v360_replay_count_is_22", int(replay["v360_semantic_replay_count"]) == 22)
    check("v360_novel_query_count_is_56", int(replay["v360_semantically_novel_query_count"]) == 56)
    check("v360_propositionally_novel_rule_count_is_1", int(replay["v360_propositionally_novel_promoted_rule_count"]) == 1)
    check("seed_basis_has_45_rules", len(seed_basis) == 45, len(seed_basis))

    positive = _positive_frontier_certificate(
        novel_failed, atoms, extents, seen, seed_basis
    )
    check("positive_frontier_certificate_exact", positive == result["positive_grammar_frontier"])
    check("positive_frontier_is_exhausted", bool(positive["positive_one_literal_frontier_exhausted"]))

    initial_frontier = _initial_signed_frontier(v350)
    guided = run_boolean_growth_trajectory(
        initial_frontier,
        atoms,
        extents,
        seen,
        seed_basis,
        guided=True,
    )
    plan = tuple({
        "selected_concept_count": int(row["metrics"]["selected_concept_count"]),
        "query_count": int(row["metrics"]["query_count"]),
    } for row in guided["cycles"])
    static = run_boolean_growth_trajectory(
        initial_frontier,
        atoms,
        extents,
        seen,
        seed_basis,
        guided=False,
        matched_plan=plan,
    )
    check("guided_trajectory_exact", guided == result["counterexample_guided_policy"])
    check("static_trajectory_exact", static == result["failure_status_only_static_control"])
    check("exact_matched_token_budget", guided["aggregate"]["token_cost"] == static["aggregate"]["token_cost"] == 262)
    check("exact_matched_query_count", guided["aggregate"]["query_count"] == static["aggregate"]["query_count"] == 74)
    check("exact_matched_definition_count", guided["aggregate"]["selected_concept_count"] == static["aggregate"]["selected_concept_count"] == 8)
    check("guided_promotes_four_propositionally_novel_rules", guided["aggregate"]["propositionally_novel_promoted_rule_count"] == 4)
    check("static_promotes_one_propositionally_novel_rule", static["aggregate"]["propositionally_novel_promoted_rule_count"] == 1)
    check("guided_final_basis_has_48_rules", guided["aggregate"]["final_basis_rule_count"] == 48)
    check("guided_fixed_point_certified", guided["aggregate"]["fixed_point_reached"])
    check("public_schedules_hide_verifier_fields", all(
        set(row).isdisjoint(BOOLEAN_VERIFIER_ONLY_FIELDS)
        for policy in (guided, static)
        for cycle in policy["cycles"]
        for row in cycle["public_schedule"]
    ))
    check("all_promoted_rules_are_exact", all(
        stt.exact_implication_from_extent(
            _signed_extent(rule["premises"], extents),
            int(extents[str(rule["target"])]),
        )
        for policy in (guided, static)
        for cycle in policy["cycles"]
        for rule in cycle["promoted_propositionally_novel_rules"]
    ))
    check("guided_schedule_hashes_exact", all(
        cycle["public_schedule_sha256"] == stt.canonical_json_sha256(cycle["public_schedule"])
        for cycle in guided["cycles"]
    ))
    check("static_schedule_hashes_exact", all(
        cycle["public_schedule_sha256"] == stt.canonical_json_sha256(cycle["public_schedule"])
        for cycle in static["cycles"]
    ))
    return {
        "version": BOOLEAN_GROWTH_VERSION,
        "check_count": len(checks),
        "passed_count": sum(bool(row["passed"]) for row in checks),
        "passed": all(bool(row["passed"]) for row in checks),
        "checks": checks,
    }


def build_boolean_growth_result(source_dir: Path) -> dict[str, object]:
    stt, vb = _boolean_imports()
    v360, upstream_audit = _load_exact_v360(source_dir)
    v350 = read_json(source_dir / stt.PROSPECTIVE_RESULT_FILENAME)
    if not isinstance(v350, Mapping):
        raise TypeError("invalid v3.5.0 result")
    world = vb.load_exact_world(source_dir)
    atoms = tuple(str(value) for value in world["canonical_atoms"])
    extents = world["extents"]

    seed_basis, seen, novel_failed, replay_audit = _seed_memory_and_replay_audit(
        v350, v360, atoms, extents
    )
    positive_frontier = _positive_frontier_certificate(
        novel_failed, atoms, extents, seen, seed_basis
    )
    if not positive_frontier["positive_one_literal_frontier_exhausted"]:
        raise AssertionError("Boolean grammar expansion activated before positive-frontier exhaustion")

    initial_frontier = _initial_signed_frontier(v350)
    guided = run_boolean_growth_trajectory(
        initial_frontier,
        atoms,
        extents,
        seen,
        seed_basis,
        guided=True,
    )
    matched_plan = tuple({
        "selected_concept_count": int(row["metrics"]["selected_concept_count"]),
        "query_count": int(row["metrics"]["query_count"]),
    } for row in guided["cycles"])
    static = run_boolean_growth_trajectory(
        initial_frontier,
        atoms,
        extents,
        seen,
        seed_basis,
        guided=False,
        matched_plan=matched_plan,
    )

    guided_agg = guided["aggregate"]
    static_agg = static["aggregate"]
    result: dict[str, object] = {
        "version": BOOLEAN_GROWTH_VERSION,
        "schema_version": BOOLEAN_GROWTH_SCHEMA_VERSION,
        "title": "Semantic Replay Firewall and Autonomous Boolean Grammar Growth to a Certified Fixed Point",
        "protocol": {
            "seed": "the exact v3.5.0 theorem/counterexample ledger plus the exact v3.6.0 repair result",
            "semantic_replay_key": "source extent SHA-256 plus target atom",
            "memory_novelty": "a theorem is promoted only when active memory does not propositionally entail it; entailment is decided exactly by deterministic DPLL over the rule clauses",
            "positive_frontier_test": "before adding negation, exhaust every unseen support-at-least-two one-positive-literal repair that excludes the retained counterexample",
            "grammar_expansion_trigger": "activate one negated old-language literal only after the positive repair frontier is empty",
            "cycle_1_grammar": "failed two-positive-literal concept plus one negated old-language atom",
            "later_cycle_grammar": "failed signed concept plus one additional positive or negated old-language literal",
            "concept_capacity_per_query_cycle": BOOLEAN_CONCEPT_CAPACITY,
            "minimum_support": BOOLEAN_MIN_SUPPORT,
            "token_model": {
                "definition_tokens": BOOLEAN_DEFINITION_TOKEN_COST,
                "query_tokens": BOOLEAN_QUERY_TOKEN_COST,
            },
            "fixed_point": "no admissible unseen propositionally unsettled one-signed-literal refinement remains from retained failures",
        },
        "problem": {
            "operation_count": atlas.OPERATION_COUNT,
            "old_atom_count": len(atoms),
            "initial_v350_failed_query_count": len(initial_frontier),
            "seed_irredundant_memory_rule_count": len(seed_basis),
        },
        "upstream_v360_audit": upstream_audit,
        "semantic_replay_audit": replay_audit,
        "normalized_seed_memory_basis": list(seed_basis),
        "positive_grammar_frontier": positive_frontier,
        "counterexample_guided_policy": guided,
        "failure_status_only_static_control": static,
        "gain": {
            "additional_accepted_queries": int(guided_agg["accepted_query_count"]) - int(static_agg["accepted_query_count"]),
            "additional_propositionally_novel_rules": int(guided_agg["propositionally_novel_promoted_rule_count"]) - int(static_agg["propositionally_novel_promoted_rule_count"]),
            "additional_final_basis_rules": int(guided_agg["final_basis_rule_count"]) - int(static_agg["final_basis_rule_count"]),
            "same_query_count": guided_agg["query_count"] == static_agg["query_count"],
            "same_definition_count": guided_agg["selected_concept_count"] == static_agg["selected_concept_count"],
            "same_token_cost": guided_agg["token_cost"] == static_agg["token_cost"],
        },
        "authority": "failure memory and grammar policy choose proposals; exhaustive finite verification, signed premise minimization, exact propositional-memory novelty, and deterministic irredundant-basis reduction alone change theorem memory",
        "claim_boundary": {
            "computed": (
                "A semantic replay audit reduces v3.6.0 to 56 extensionally novel repair queries and one propositionally novel normalized rule. "
                "After the unseen positive repair frontier is certified empty, a frontier-triggered signed-literal grammar runs two query-bearing cycles. "
                "Under exactly 74 queries, eight concept definitions, and 262 tokens, counterexample guidance promotes four propositionally novel rules and grows the irredundant active memory from 45 to 48 rules; "
                "the matched failure-status-only control promotes one rule and reaches 46. The guided policy then certifies a fixed point under the declared bounded grammar."
            ),
            "not_claimed": (
                "global completion of the 43-predicate theory, autonomous invention of negation itself, transfer beyond the complete order-three operation atlas, "
                "unbounded formula grammar, quantified theorem proving, autonomous verifier modification, natural-language understanding, or general mathematical intelligence."
            ),
        },
        "source_sha256": {
            name: stt.file_sha256(source_dir / name)
            for name in (
                stt.PROSPECTIVE_RESULT_FILENAME,
                stt.RECURSIVE_RESULT_FILENAME,
                "RESULT_CERTIFIED_VOCABULARY_BIRTH.json",
                "RESULT_CERTIFIED_IRREDUNDANT_THEORY_BASIS.json",
                "RESULT_THEOREM_MEMORY.json",
                "atlas.py",
                "theory_memory.py",
                "self_training_math_ai.py",
                "vocabulary_birth.py",
                "sparse_theorem_transfer.py",
                "counterfactual_memory.py",
            )
        },
    }
    result["audit"] = audit_boolean_growth_result(result, v350, v360, atoms, extents)
    result["identity_sha256"] = stt.canonical_json_sha256(result)
    if not result["audit"]["passed"]:
        failed = [row["name"] for row in result["audit"]["checks"] if not row["passed"]]
        raise AssertionError("Boolean-growth audit failed: " + ", ".join(failed))
    return result


def write_boolean_growth_result(source_dir: Path, output_path: Path) -> dict[str, object]:
    result = build_boolean_growth_result(source_dir)
    write_json(output_path, result)
    return result


def audit_frozen_boolean_growth(source_dir: Path, result_path: Path) -> dict[str, object]:
    frozen = read_json(result_path)
    rebuilt = build_boolean_growth_result(source_dir)
    if not isinstance(frozen, Mapping):
        raise TypeError("invalid frozen v3.7.0 result")
    return {
        "version": BOOLEAN_GROWTH_VERSION,
        "result": result_path.name,
        "frozen_audit_passed": bool(frozen.get("audit", {}).get("passed")),
        "rebuilt_audit_passed": bool(rebuilt.get("audit", {}).get("passed")),
        "semantic_document_identical": dict(frozen) == rebuilt,
        "frozen_identity_sha256": frozen.get("identity_sha256"),
        "rebuilt_identity_sha256": rebuilt.get("identity_sha256"),
        "passed": bool(frozen.get("audit", {}).get("passed"))
        and bool(rebuilt.get("audit", {}).get("passed"))
        and dict(frozen) == rebuilt,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)

    build_parser = sub.add_parser("build")
    build_parser.add_argument("--source-dir", type=Path, default=Path("."))
    build_parser.add_argument("--output-dir", type=Path, default=Path("."))
    build_parser.add_argument("--global-predicates", type=Path)
    build_parser.add_argument("--no-rerun", action="store_true")

    boolean_parser = sub.add_parser(
        "boolean-growth",
        help="run the v3.7.0 semantic-replay and bounded Boolean-growth stage",
    )
    boolean_parser.add_argument("--source-dir", type=Path, default=Path("."))
    boolean_parser.add_argument("--output", type=Path, default=Path(BOOLEAN_GROWTH_RESULT_FILENAME))

    audit_parser = sub.add_parser(
        "audit-boolean-growth",
        help="rebuild and compare the frozen v3.7.0 result",
    )
    audit_parser.add_argument("--source-dir", type=Path, default=Path("."))
    audit_parser.add_argument("--result", type=Path, default=Path(BOOLEAN_GROWTH_RESULT_FILENAME))

    args = parser.parse_args()
    if args.command == "build":
        result = build(
            args.source_dir,
            args.output_dir,
            global_predicates_path=args.global_predicates,
            rerun_basis=not args.no_rerun,
        )
        report = {
            "output_dir": str(args.output_dir),
            "basis_rule_count": result["summary"]["irredundant_decision_basis_rule_count"],
            "passed": result["audit"]["passed"],
        }
    elif args.command == "boolean-growth":
        result = write_boolean_growth_result(args.source_dir, args.output)
        report = {
            "result": str(args.output),
            "guided_queries": result["counterexample_guided_policy"]["aggregate"]["query_count"],
            "guided_promoted_rules": result["counterexample_guided_policy"]["aggregate"]["propositionally_novel_promoted_rule_count"],
            "final_basis_rules": result["counterexample_guided_policy"]["aggregate"]["final_basis_rule_count"],
            "fixed_point": result["counterexample_guided_policy"]["aggregate"]["fixed_point_reached"],
            "passed": result["audit"]["passed"],
        }
    else:
        report = audit_frozen_boolean_growth(args.source_dir, args.result)
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0 if report["passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
