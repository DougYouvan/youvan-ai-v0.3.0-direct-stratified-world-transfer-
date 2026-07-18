"""Sparse cross-episode theorem transfer with dominance-safe bonus calibration.

The v2.8 theorem archive contains hundreds of certified implications but only
two direct rules control the active rare-structure curriculum.  This module
screens globally certified *indirect* theorem gates on the validation split,
constructs bounded transfer hypotheses, and calibrates their policy weight
against the weakest protected direct theorem.

The transfer conclusion is empirical and validation-local.  The source gates
remain exact certified implications; the transfer from a gate to a rare search
objective is not promoted to a theorem.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
from collections import defaultdict
from itertools import combinations
from pathlib import Path
from typing import Mapping, Sequence

import atlas
import causal_curriculum as cc
import counterfactual_memory as cm
import vocabulary_birth as vb

__version__ = "2.9.0-dev"
SCHEMA_VERSION = 1
PROTECTED_OBJECTIVES = ("group", "quasigroup", "semilattice")
DEFAULT_SAFETY_FACTOR = 0.90
MAX_VALIDATION_SUPPORT = 100
MIN_POSTERIOR_LIFT = 2.0

# v3.5.0 prospective vocabulary-transfer protocol.  The historical v2.9
# sparse-policy functions above remain unchanged because later frozen layers
# import them.
PROSPECTIVE_VERSION = "3.5.0"
PROSPECTIVE_SCHEMA_VERSION = 1
PROSPECTIVE_RESULT_FILENAME = "RESULT_PROSPECTIVE_VOCABULARY_TRANSFER.json"
TARGET_FOLD_COUNT = 5
CONCEPT_CAPACITY = 4
MIN_CONCEPT_SUPPORT = 2
DEFINITION_TOKEN_COST = 5
CONCEPT_QUERY_TOKEN_COST = 3
RAW_PAIR_QUERY_TOKEN_COST = 5
THEOREM_USE_TOKEN_SAVINGS = RAW_PAIR_QUERY_TOKEN_COST - CONCEPT_QUERY_TOKEN_COST
TARGET_FOLD_NAMESPACE = "v350-target"
PROPOSAL_PUBLIC_FIELDS = frozenset({
    "fold",
    "query_rank",
    "concept_rank",
    "concept_id",
    "definition_atoms",
    "target",
    "train_synergistic_theorem_count",
    "train_valid_theorem_count",
    "concept_support",
    "concept_query_token_cost",
    "raw_pair_query_token_cost",
})
VERIFIER_ONLY_FIELDS = frozenset({
    "valid",
    "synergistic",
    "single_premise_validity",
    "counterexample_operation_code",
    "counterexample_table",
    "theorem_id",
})


def read_json(path: Path) -> object:
    return json.loads(path.read_text(encoding="utf-8"))


def write_json(path: Path, value: object) -> None:
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def stable_id(prefix: str, value: object) -> str:
    encoded = json.dumps(value, sort_keys=True, separators=(",", ":"))
    return f"{prefix}_{hashlib.sha256(encoded.encode()).hexdigest()[:20]}"


def theorem_bonus(rule: Mapping[str, object]) -> float:
    support = int(rule.get("validation_support", rule.get("support", 0)))
    return min(1.25, 0.10 * math.log1p(support))


def posterior_lift(positive: int, support: int, total_positive: int, total: int) -> float:
    """Jeffreys-smoothed positive-rate lift."""
    posterior = (positive + 0.5) / (support + 1.0)
    prior = (total_positive + 0.5) / (total + 1.0)
    return posterior / prior


def raw_transfer_bonus(support: int, lift: float) -> float:
    """Bounded validation-evidence score used before stability calibration."""
    return min(0.22, 0.035 * math.log1p(support) * math.log1p(lift))


def load_global_status(memory_doc: Mapping[str, object]) -> dict[str, bool]:
    return {
        str(row["rule_id"]): bool(row["global_valid"])
        for row in memory_doc["global_certification"]
    }


def screen_candidates(source_dir: Path) -> tuple[list[dict[str, object]], dict[str, object]]:
    memory_doc = read_json(source_dir / "RESULT_CAUSAL_CURRICULUM_MEMORY.json")
    basis = read_json(source_dir / "RESULT_IRREDUNDANT_DECISION_BASIS.json")
    global_rows = read_json(source_dir / "RESULT_GLOBAL_PREDICATE_CERTIFICATE.json")
    if not isinstance(memory_doc, Mapping) or not isinstance(global_rows, Mapping) or not isinstance(basis, list):
        raise TypeError("invalid source documents")

    records = atlas.enumerate_orbits()
    splits = cc.split_operations(records)
    validation = tuple(int(op) for op in splits["validation"])
    test = set(int(op) for op in splits["test"])
    if set(validation) & test:
        raise AssertionError("validation/test overlap")
    rows = {operation: global_rows[str(operation)] for operation in validation}

    status = load_global_status(memory_doc)
    certified = [
        rule for rule in memory_doc["validation_promoted_rules"]
        if status.get(str(rule["rule_id"]), False)
    ]
    grouped: dict[tuple[str, ...], list[Mapping[str, object]]] = defaultdict(list)
    for rule in certified:
        grouped[tuple(str(value) for value in rule["premises"])].append(rule)

    direct_signatures = {
        tuple(str(value) for value in rule["premises"])
        for rule in certified
        if cc.target_from_atom(str(rule["target_atom"])) in PROTECTED_OBJECTIVES
    }
    basis_rule_ids = {str(rule["rule_id"]) for rule in basis}
    basis_bonuses = [theorem_bonus(rule) for rule in basis]
    direct_bonus_floor = min(basis_bonuses)

    objective_atoms = {target: cc.TARGET_ATOM[target] for target in PROTECTED_OBJECTIVES}
    total_positive = {
        target: sum(bool(rows[operation][atom]) for operation in validation)
        for target, atom in objective_atoms.items()
    }
    candidates: list[dict[str, object]] = []
    for premises, rules in grouped.items():
        premise_set = set(premises)
        # Direct rare-objective rules and every stricter refinement of their
        # premise are not indirect transfer candidates.
        if any(set(signature) <= premise_set for signature in direct_signatures):
            continue
        matched = [
            operation for operation in validation
            if all(bool(rows[operation].get(name, False)) for name in premises)
        ]
        if not 2 <= len(matched) <= MAX_VALIDATION_SUPPORT:
            continue
        for target, atom in objective_atoms.items():
            positive = sum(bool(rows[operation][atom]) for operation in matched)
            if positive == 0:
                continue
            lift = posterior_lift(positive, len(matched), total_positive[target], len(validation))
            if lift < MIN_POSTERIOR_LIFT:
                continue
            raw_bonus = raw_transfer_bonus(len(matched), lift)
            applied_bonus = min(raw_bonus, DEFAULT_SAFETY_FACTOR * direct_bonus_floor)
            payload = {
                "premises": list(premises),
                "objective": target,
                "validation_support": len(matched),
                "validation_positive_operations": positive,
                "validation_total_positive_operations": total_positive[target],
                "validation_posterior_lift": lift,
                "source_rule_ids": sorted(str(rule["rule_id"]) for rule in rules),
                "source_conclusions": sorted({str(rule["target_atom"]) for rule in rules}),
                "all_source_rules_globally_certified": all(status[str(rule["rule_id"])] for rule in rules),
                "source_contains_decision_basis_rule": any(str(rule["rule_id"]) in basis_rule_ids for rule in rules),
                "raw_transfer_bonus": raw_bonus,
                "protected_direct_bonus_floor": direct_bonus_floor,
                "safety_factor": DEFAULT_SAFETY_FACTOR,
                "applied_transfer_bonus": applied_bonus,
                "screen_score": positive * math.log1p(lift) * math.log1p(len(matched)),
            }
            payload["candidate_id"] = stable_id("transfer_candidate", payload)
            candidates.append(payload)
    candidates.sort(key=lambda row: (-float(row["screen_score"]), row["candidate_id"]))
    metadata = {
        "validation_operation_count": len(validation),
        "test_operation_count": len(test),
        "validation_operation_sha256": hashlib.sha256(
            ",".join(map(str, validation)).encode()
        ).hexdigest(),
        "validation_and_test_disjoint": not bool(set(validation) & test),
        "validation_positive_operations": total_positive,
        "globally_certified_source_rule_count": len(certified),
        "unique_globally_certified_premise_signatures": len(grouped),
        "direct_rare_premise_signature_count": len(direct_signatures),
        "protected_direct_bonus_floor": direct_bonus_floor,
    }
    return candidates, metadata


def frozen_selections(
    source_dir: Path,
    premises: Sequence[str],
    objective: str,
    bonus: float,
) -> tuple[tuple[int, tuple[int, ...]], ...]:
    records = atlas.enumerate_orbits()
    records_by_operation = {record.representative: record for record in records}
    verifier = cc.ExactFiniteVerifier(records_by_operation)
    states, _, _ = cm.reconstruct_states(source_dir, records, verifier)
    basis_ids = cc.load_memory_rule_ids(source_dir / "POLICY_MEMORY_BALANCED_RARE.json")
    output: list[tuple[int, tuple[int, ...]]] = []
    for state in states:
        active = basis_ids & state.active_rule_ids
        rules = [state.rules_by_id[rule_id] for rule_id in sorted(active)]
        details = cm.details_with_rules(
            state.base_score_details, rules, state.objectives, state.base_rows
        )
        if objective in state.objectives:
            for operation, row in details.items():
                if all(state.base_rows[operation].get(name, False) for name in premises):
                    row["combined_score"] = float(row["combined_score"]) + bonus
        selected = cc.select_from_score_details(
            state.unselected_operations,
            details,
            records_by_operation,
            state.budget,
            state.selection_cycle,
        )
        output.append((state.selection_cycle, selected))
    return tuple(output)


def critical_transition(
    source_dir: Path,
    candidate: Mapping[str, object],
    *,
    low_bonus: float,
    high_bonus: float,
    iterations: int = 60,
) -> dict[str, object]:
    premises = tuple(str(value) for value in candidate["premises"])
    objective = str(candidate["objective"])
    records = atlas.enumerate_orbits()
    records_by_operation = {record.representative: record for record in records}
    verifier = cc.ExactFiniteVerifier(records_by_operation)
    states, _, _ = cm.reconstruct_states(source_dir, records, verifier)
    basis_ids = cc.load_memory_rule_ids(source_dir / "POLICY_MEMORY_BALANCED_RARE.json")
    frozen: list[tuple[cm.FrozenCycleState, dict[int, dict[str, object]]]] = []
    for state in states:
        active = basis_ids & state.active_rule_ids
        rules = [state.rules_by_id[rule_id] for rule_id in sorted(active)]
        details = cm.details_with_rules(
            state.base_score_details, rules, state.objectives, state.base_rows
        )
        frozen.append((state, details))

    global_rows = read_json(source_dir / "RESULT_GLOBAL_PREDICATE_CERTIFICATE.json")
    if not isinstance(global_rows, Mapping):
        raise TypeError("global predicate certificate must be an object")

    def selections(bonus: float) -> tuple[tuple[int, tuple[int, ...]], ...]:
        output = []
        for state, base_details in frozen:
            details = {operation: dict(row) for operation, row in base_details.items()}
            if objective in state.objectives:
                for operation, row in details.items():
                    if all(state.base_rows[operation].get(name, False) for name in premises):
                        row["combined_score"] = float(row["combined_score"]) + bonus
            selected = cc.select_from_score_details(
                state.unselected_operations,
                details,
                records_by_operation,
                state.budget,
                state.selection_cycle,
            )
            output.append((state.selection_cycle, selected))
        return tuple(output)

    def protected_counts(selection: tuple[tuple[int, tuple[int, ...]], ...]) -> tuple[int, int, int]:
        totals = []
        for target in PROTECTED_OBJECTIVES:
            atom = cc.TARGET_ATOM[target]
            totals.append(sum(
                bool(global_rows[str(operation)][atom])
                for _, operations in selection
                for operation in operations
            ))
        return tuple(totals)  # type: ignore[return-value]

    reference = selections(low_bonus)
    reference_counts = protected_counts(reference)

    def bisect_change(left: float, right: float, predicate) -> tuple[float, float]:
        for _ in range(iterations):
            middle = (left + right) / 2.0
            if predicate(middle):
                left = middle
            else:
                right = middle
        return left, right

    # Find the first selection transition and the first transition that loses a
    # protected rare-objective operation.  A deterministic scan brackets each
    # event; bisection then resolves the exact floating-point boundary.
    first_selection_bracket = None
    first_loss_bracket = None
    previous_bonus = low_bonus
    previous_selection = reference
    scan_steps = 512
    for index in range(1, scan_steps + 1):
        bonus = low_bonus + (high_bonus - low_bonus) * index / scan_steps
        current = selections(bonus)
        if first_selection_bracket is None and current != reference:
            first_selection_bracket = (previous_bonus, bonus)
        counts = protected_counts(current)
        if first_loss_bracket is None and any(
            counts[i] < reference_counts[i] for i in range(len(PROTECTED_OBJECTIVES))
        ):
            first_loss_bracket = (previous_bonus, bonus)
            break
        previous_bonus = bonus
        previous_selection = current

    def changed_rows(left_selection, right_selection):
        changed = []
        for (cycle, low), (_, high) in zip(left_selection, right_selection):
            admitted = sorted(set(high) - set(low))
            displaced = sorted(set(low) - set(high))
            if admitted or displaced:
                delta = {}
                for target in PROTECTED_OBJECTIVES:
                    atom = cc.TARGET_ATOM[target]
                    delta[target] = sum(bool(global_rows[str(op)][atom]) for op in admitted) - sum(
                        bool(global_rows[str(op)][atom]) for op in displaced
                    )
                changed.append({
                    "cycle": cycle,
                    "admitted_operations": admitted,
                    "displaced_operations": displaced,
                    "changed_operation_count": len(admitted),
                    "protected_positive_operation_delta": delta,
                })
        return changed

    first_selection = None
    if first_selection_bracket is not None:
        left, right = bisect_change(
            *first_selection_bracket,
            lambda bonus: selections(bonus) == reference,
        )
        first_selection = {
            "low_stable_boundary": left,
            "high_transition_boundary": right,
            "interval_width": right - left,
            "changed_cycles": changed_rows(reference, selections(right)),
        }

    first_loss = None
    if first_loss_bracket is not None:
        left, right = bisect_change(
            *first_loss_bracket,
            lambda bonus: all(
                protected_counts(selections(bonus))[i] >= reference_counts[i]
                for i in range(len(PROTECTED_OBJECTIVES))
            ),
        )
        first_loss = {
            "low_safe_boundary": left,
            "high_loss_boundary": right,
            "interval_width": right - left,
            "changed_cycles": changed_rows(reference, selections(right)),
        }

    return {
        "transition_found": first_selection is not None,
        "protected_loss_found": first_loss is not None,
        "reference_bonus": low_bonus,
        "raw_bonus": high_bonus,
        "reference_protected_positive_operation_counts": dict(zip(PROTECTED_OBJECTIVES, reference_counts)),
        "first_selection_transition": first_selection,
        "first_protected_loss_transition": first_loss,
    }


def build(source_dir: Path, output_dir: Path) -> dict[str, object]:
    output_dir.mkdir(parents=True, exist_ok=True)
    candidates, metadata = screen_candidates(source_dir)
    if not candidates:
        raise RuntimeError("no sparse transfer candidate passed the declared screen")
    selected = candidates[0]
    transition = critical_transition(
        source_dir,
        selected,
        low_bonus=float(selected["applied_transfer_bonus"]),
        high_bonus=float(selected["raw_transfer_bonus"]),
    )
    policy_rule = {
        "policy_id": "transfer_idempotent_closure12_to_semilattice",
        "premises": selected["premises"],
        "objective_bonuses": {
            str(selected["objective"]): float(selected["applied_transfer_bonus"])
        },
        "source_rule_ids": selected["source_rule_ids"],
        "validation_support": selected["validation_support"],
        "validation_positive_operations": selected["validation_positive_operations"],
        "validation_posterior_lift": selected["validation_posterior_lift"],
        "raw_uncapped_bonus": selected["raw_transfer_bonus"],
        "stability_cap": selected["applied_transfer_bonus"],
        "claim_boundary": (
            "Source premises belong to globally certified theorem gates; the "
            "semilattice transfer is a validation-only policy hypothesis."
        ),
    }
    policy = {
        "version": __version__,
        "protocol": "dominance-safe sparse prior-episode theorem transfer",
        "protected_objectives": list(PROTECTED_OBJECTIVES),
        "transfer_rules": [policy_rule],
    }
    audit = audit_result(candidates, metadata, transition, policy)
    result = {
        "summary": {
            "version": __version__,
            "schema_version": SCHEMA_VERSION,
            "protocol": "globally-certified gate screening plus dominance-safe transfer calibration",
            "screened_candidate_count": len(candidates),
            "selected_candidate_id": selected["candidate_id"],
            "raw_bonus": selected["raw_transfer_bonus"],
            "applied_bonus": selected["applied_transfer_bonus"],
            "protected_direct_bonus_floor": metadata["protected_direct_bonus_floor"],
            "first_selection_transition_boundary": (
                transition.get("first_selection_transition") or {}
            ).get("high_transition_boundary"),
            "first_protected_loss_boundary": (
                transition.get("first_protected_loss_transition") or {}
            ).get("high_loss_boundary"),
            "claim_boundary": (
                "The screen transfers predictive policy value, not theorem truth, "
                "and uses only the fixed validation split for candidate evidence."
            ),
        },
        "metadata": metadata,
        "candidates": candidates,
        "selected_policy": policy,
        "transition": transition,
        "audit": audit,
    }
    write_json(output_dir / "RESULT_SPARSE_THEOREM_TRANSFER_SUMMARY.json", result["summary"])
    write_json(output_dir / "RESULT_SPARSE_THEOREM_TRANSFER_SCREEN.json", candidates)
    write_json(output_dir / "RESULT_TRANSFER_STABILITY_BOUNDARY.json", transition)
    write_json(output_dir / "POLICY_TRANSFER_STABILITY_CAPPED.json", policy)
    write_json(output_dir / "RESULT_SPARSE_THEOREM_TRANSFER_AUDIT.json", audit)
    return result


def audit_result(
    candidates: Sequence[Mapping[str, object]],
    metadata: Mapping[str, object],
    transition: Mapping[str, object],
    policy: Mapping[str, object],
) -> dict[str, object]:
    checks: list[dict[str, object]] = []

    def check(name: str, passed: bool, detail: object = None) -> None:
        checks.append({"name": name, "passed": bool(passed), "detail": detail})

    check("validation_and_test_disjoint", bool(metadata["validation_and_test_disjoint"]))
    check("screen_nonempty", len(candidates) > 0, len(candidates))
    check(
        "source_gates_globally_certified",
        all(bool(row["all_source_rules_globally_certified"]) for row in candidates),
    )
    check(
        "candidates_are_indirect",
        all(not bool(row["source_contains_decision_basis_rule"]) for row in candidates),
    )
    rule = policy["transfer_rules"][0]
    applied = max(float(value) for value in rule["objective_bonuses"].values())
    floor = float(metadata["protected_direct_bonus_floor"])
    check("transfer_strictly_below_direct_floor", applied < floor, {"applied": applied, "floor": floor})
    check("transition_found", bool(transition.get("transition_found")))
    check("protected_loss_found", bool(transition.get("protected_loss_found")))
    if transition.get("transition_found"):
        first = transition["first_selection_transition"]
        check("transition_changes_selection", bool(first["changed_cycles"]))
        check(
            "applied_bonus_below_next_transition",
            applied < float(first["high_transition_boundary"]),
            {"applied": applied, "boundary": first["high_transition_boundary"]},
        )
    if transition.get("protected_loss_found"):
        loss = transition["first_protected_loss_transition"]
        boundary = float(loss["high_loss_boundary"])
        check(
            "protected_loss_equals_weakest_direct_bonus",
            math.isclose(boundary, floor, rel_tol=0.0, abs_tol=1e-12),
            {"boundary": boundary, "floor": floor},
        )
        check(
            "protected_loss_is_negative",
            any(
                value < 0
                for row in loss["changed_cycles"]
                for value in row["protected_positive_operation_delta"].values()
            ),
        )
    return {
        "version": __version__,
        "check_count": len(checks),
        "passed_count": sum(bool(row["passed"]) for row in checks),
        "passed": all(bool(row["passed"]) for row in checks),
        "checks": checks,
    }


def canonical_json_sha256(value: object) -> str:
    encoded = json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=True)
    return hashlib.sha256(encoded.encode("utf-8")).hexdigest()


def file_sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for block in iter(lambda: handle.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


def target_fold(atom: str, fold_count: int = TARGET_FOLD_COUNT) -> int:
    if fold_count <= 1:
        raise ValueError("fold_count must exceed one")
    digest = hashlib.sha256(f"{TARGET_FOLD_NAMESPACE}:{atom}".encode("utf-8")).hexdigest()
    return int(digest[:8], 16) % fold_count


def exact_implication_from_extent(source_extent: int, target_extent: int) -> bool:
    return source_extent != 0 and (source_extent & ~target_extent) == 0


def synergistic_implication(
    definition_atoms: Sequence[str],
    concept_extent: int,
    target: str,
    extents: Mapping[str, int],
) -> bool:
    if len(definition_atoms) != 2:
        raise ValueError("prospective concepts must have exactly two defining atoms")
    if not exact_implication_from_extent(concept_extent, int(extents[target])):
        return False
    return all(
        not exact_implication_from_extent(int(extents[atom]), int(extents[target]))
        for atom in definition_atoms
    )


def _counterexample_code(source_extent: int, target_extent: int) -> int | None:
    violations = source_extent & ~target_extent
    if not violations:
        return None
    least = violations & -violations
    return least.bit_length() - 1


def _concept_groups(
    training_atoms: Sequence[str],
    extents: Mapping[str, int],
    old_extents: frozenset[int],
) -> dict[int, tuple[tuple[str, str], ...]]:
    aliases: dict[int, list[tuple[str, str]]] = defaultdict(list)
    for first, second in combinations(sorted(str(atom) for atom in training_atoms), 2):
        extent = int(extents[first]) & int(extents[second])
        if extent.bit_count() < MIN_CONCEPT_SUPPORT or extent in old_extents:
            continue
        aliases[extent].append((first, second))
    return {
        extent: tuple(sorted(rows))
        for extent, rows in aliases.items()
    }


def _train_alias_score(
    pair: tuple[str, str],
    extent: int,
    training_targets: Sequence[str],
    extents: Mapping[str, int],
) -> tuple[int, int, int, tuple[str, str]]:
    eligible_targets = [target for target in training_targets if target not in pair]
    synergistic_count = sum(
        synergistic_implication(pair, extent, target, extents)
        for target in eligible_targets
    )
    valid_count = sum(
        exact_implication_from_extent(extent, int(extents[target]))
        for target in eligible_targets
    )
    return synergistic_count, valid_count, -sum(len(atom) for atom in pair), pair


def learn_fold_concepts(
    atoms: Sequence[str],
    extents: Mapping[str, int],
    heldout_fold: int,
    *,
    capacity: int = CONCEPT_CAPACITY,
) -> tuple[dict[str, object], ...]:
    """Learn definitions using no theorem labels whose conclusion is held out.

    Held-out atoms are also excluded from definition premises.  Their known
    extents are used only as part of the declared old vocabulary when rejecting
    aliases of existing atoms; no held-out implication label enters ranking.
    """
    if not 0 <= heldout_fold < TARGET_FOLD_COUNT:
        raise ValueError("heldout_fold outside declared target partition")
    if capacity <= 0:
        raise ValueError("capacity must be positive")
    training_atoms = tuple(atom for atom in atoms if target_fold(str(atom)) != heldout_fold)
    heldout_atoms = tuple(atom for atom in atoms if target_fold(str(atom)) == heldout_fold)
    if set(training_atoms) & set(heldout_atoms):
        raise AssertionError("training and held-out atoms overlap")
    old_extents = frozenset(int(extents[atom]) for atom in atoms)
    groups = _concept_groups(training_atoms, extents, old_extents)
    candidates: list[dict[str, object]] = []
    for extent, aliases in groups.items():
        scored = [(_train_alias_score(pair, extent, training_atoms, extents), pair) for pair in aliases]
        best_score, canonical_pair = max(scored)
        train_synergistic_count, train_valid_count, _negative_length, _pair = best_score
        train_net = THEOREM_USE_TOKEN_SAVINGS * train_synergistic_count - DEFINITION_TOKEN_COST
        if train_net <= 0:
            continue
        candidates.append({
            "concept_id": "prospective_" + vb.extent_sha256(extent)[:16],
            "definition_atoms": list(canonical_pair),
            "definition_alias_count": len(aliases),
            "extent": extent,
            "extent_sha256": vb.extent_sha256(extent),
            "support": extent.bit_count(),
            "train_synergistic_theorem_count": train_synergistic_count,
            "train_valid_theorem_count": train_valid_count,
            "train_net_token_savings": train_net,
        })
    candidates.sort(key=lambda row: (
        -int(row["train_synergistic_theorem_count"]),
        -int(row["train_valid_theorem_count"]),
        -int(row["support"]),
        tuple(str(atom) for atom in row["definition_atoms"]),
        str(row["concept_id"]),
    ))
    selected = candidates[:capacity]
    return tuple({**row, "concept_rank": rank + 1} for rank, row in enumerate(selected))


def build_public_fold_schedule(
    atoms: Sequence[str],
    concepts: Sequence[Mapping[str, object]],
    heldout_fold: int,
) -> tuple[dict[str, object], ...]:
    heldout_targets = tuple(sorted(str(atom) for atom in atoms if target_fold(str(atom)) == heldout_fold))
    schedule: list[dict[str, object]] = []
    for concept in sorted(concepts, key=lambda row: int(row["concept_rank"])):
        definition_atoms = tuple(str(atom) for atom in concept["definition_atoms"])
        if any(target_fold(atom) == heldout_fold for atom in definition_atoms):
            raise ValueError("held-out atom leaked into concept definition")
        for target in heldout_targets:
            schedule.append({
                "fold": heldout_fold,
                "query_rank": len(schedule) + 1,
                "concept_rank": int(concept["concept_rank"]),
                "concept_id": str(concept["concept_id"]),
                "definition_atoms": list(definition_atoms),
                "target": target,
                "train_synergistic_theorem_count": int(concept["train_synergistic_theorem_count"]),
                "train_valid_theorem_count": int(concept["train_valid_theorem_count"]),
                "concept_support": int(concept["support"]),
                "concept_query_token_cost": CONCEPT_QUERY_TOKEN_COST,
                "raw_pair_query_token_cost": RAW_PAIR_QUERY_TOKEN_COST,
            })
    if any(set(row) != PROPOSAL_PUBLIC_FIELDS for row in schedule):
        raise AssertionError("public schedule contains verifier-only or undeclared fields")
    return tuple(schedule)


def verify_public_schedule(
    schedule: Sequence[Mapping[str, object]],
    concept_extent_by_id: Mapping[str, int],
    extents: Mapping[str, int],
) -> tuple[dict[str, object], ...]:
    verified: list[dict[str, object]] = []
    for proposal in schedule:
        if set(proposal) != PROPOSAL_PUBLIC_FIELDS:
            raise ValueError("proposal violates public label-firewall schema")
        concept_id = str(proposal["concept_id"])
        source_extent = int(concept_extent_by_id[concept_id])
        target = str(proposal["target"])
        target_extent = int(extents[target])
        definition_atoms = tuple(str(atom) for atom in proposal["definition_atoms"])
        valid = exact_implication_from_extent(source_extent, target_extent)
        single_validity = {
            atom: exact_implication_from_extent(int(extents[atom]), target_extent)
            for atom in definition_atoms
        }
        synergistic = bool(valid and not any(single_validity.values()))
        counterexample = _counterexample_code(source_extent, target_extent)
        theorem_payload = {
            "definition_atoms": list(definition_atoms),
            "target": target,
        }
        verified.append({
            **proposal,
            "valid": valid,
            "synergistic": synergistic,
            "single_premise_validity": single_validity,
            "counterexample_operation_code": counterexample,
            "counterexample_table": (
                atlas.compact_table(atlas.decode_table(counterexample))
                if counterexample is not None else None
            ),
            "theorem_id": stable_id("prospective_theorem", theorem_payload),
        })
    return tuple(verified)


def _policy_metrics(rows: Sequence[Mapping[str, object]], token_cost: int) -> dict[str, object]:
    valid_ids = sorted(str(row["theorem_id"]) for row in rows if bool(row["valid"]))
    synergistic_ids = sorted(str(row["theorem_id"]) for row in rows if bool(row["synergistic"]))
    counterexample_ids = sorted(str(row["theorem_id"]) for row in rows if not bool(row["valid"]))
    return {
        "query_count": len(rows),
        "token_cost": token_cost,
        "valid_theorem_count": len(valid_ids),
        "synergistic_theorem_count": len(synergistic_ids),
        "counterexample_count": len(counterexample_ids),
        "valid_theorem_ids": valid_ids,
        "synergistic_theorem_ids": synergistic_ids,
        "counterexample_query_ids": counterexample_ids,
        "valid_theorems_per_100_tokens": 100.0 * len(valid_ids) / token_cost if token_cost else 0.0,
        "synergistic_theorems_per_100_tokens": 100.0 * len(synergistic_ids) / token_cost if token_cost else 0.0,
    }


def run_prospective_fold(
    atoms: Sequence[str],
    extents: Mapping[str, int],
    heldout_fold: int,
    *,
    capacity: int = CONCEPT_CAPACITY,
) -> dict[str, object]:
    concepts = learn_fold_concepts(atoms, extents, heldout_fold, capacity=capacity)
    if len(concepts) != capacity:
        raise RuntimeError(f"fold {heldout_fold} admitted only {len(concepts)} concepts")
    schedule = build_public_fold_schedule(atoms, concepts, heldout_fold)
    schedule_hash = canonical_json_sha256(schedule)
    extent_by_id = {str(row["concept_id"]): int(row["extent"]) for row in concepts}
    verified = verify_public_schedule(schedule, extent_by_id, extents)

    definition_cost = DEFINITION_TOKEN_COST * len(concepts)
    concept_query_cost = CONCEPT_QUERY_TOKEN_COST * len(schedule)
    matched_budget = definition_cost + concept_query_cost
    baseline_query_count = min(len(schedule), matched_budget // RAW_PAIR_QUERY_TOKEN_COST)
    baseline_rows = verified[:baseline_query_count]
    baseline_cost = RAW_PAIR_QUERY_TOKEN_COST * baseline_query_count
    concept_metrics = _policy_metrics(verified, matched_budget)
    baseline_metrics = _policy_metrics(baseline_rows, baseline_cost)
    public_concepts = [{key: value for key, value in row.items() if key != "extent"} for row in concepts]
    return {
        "fold": heldout_fold,
        "training_atoms": sorted(str(atom) for atom in atoms if target_fold(str(atom)) != heldout_fold),
        "heldout_target_atoms": sorted(str(atom) for atom in atoms if target_fold(str(atom)) == heldout_fold),
        "concept_capacity": capacity,
        "selected_concepts": public_concepts,
        "public_schedule_sha256": schedule_hash,
        "public_schedule": list(schedule),
        "verified_ledger": list(verified),
        "budget": {
            "matched_token_budget": matched_budget,
            "definition_token_cost": definition_cost,
            "concept_query_token_cost": concept_query_cost,
            "raw_baseline_spend": baseline_cost,
            "raw_baseline_unspent_tokens": matched_budget - baseline_cost,
        },
        "concept_policy": concept_metrics,
        "raw_language_baseline": baseline_metrics,
        "gain": {
            "additional_queries": int(concept_metrics["query_count"]) - int(baseline_metrics["query_count"]),
            "additional_valid_theorems": int(concept_metrics["valid_theorem_count"]) - int(baseline_metrics["valid_theorem_count"]),
            "additional_synergistic_theorems": int(concept_metrics["synergistic_theorem_count"]) - int(baseline_metrics["synergistic_theorem_count"]),
        },
    }


def _aggregate_policy(folds: Sequence[Mapping[str, object]], key: str) -> dict[str, object]:
    policies = [fold[key] for fold in folds]
    token_cost = sum(int(row["token_cost"]) for row in policies)
    valid_ids = sorted({str(value) for row in policies for value in row["valid_theorem_ids"]})
    synergistic_ids = sorted({str(value) for row in policies for value in row["synergistic_theorem_ids"]})
    counterexample_ids = sorted({str(value) for row in policies for value in row["counterexample_query_ids"]})
    query_count = sum(int(row["query_count"]) for row in policies)
    return {
        "query_count": query_count,
        "token_cost": token_cost,
        "valid_theorem_count": len(valid_ids),
        "synergistic_theorem_count": len(synergistic_ids),
        "counterexample_count": len(counterexample_ids),
        "valid_theorem_ids": valid_ids,
        "synergistic_theorem_ids": synergistic_ids,
        "counterexample_query_ids": counterexample_ids,
        "valid_theorems_per_100_tokens": 100.0 * len(valid_ids) / token_cost if token_cost else 0.0,
        "synergistic_theorems_per_100_tokens": 100.0 * len(synergistic_ids) / token_cost if token_cost else 0.0,
    }


def audit_prospective_result(
    result: Mapping[str, object],
    atoms: Sequence[str],
    extents: Mapping[str, int],
) -> dict[str, object]:
    checks: list[dict[str, object]] = []

    def check(name: str, passed: bool, detail: object = None) -> None:
        checks.append({"name": name, "passed": bool(passed), "detail": detail})

    folds = result["folds"]
    check("five_target_folds_present", len(folds) == TARGET_FOLD_COUNT, len(folds))
    heldout_union: list[str] = []
    for fold in folds:
        fold_index = int(fold["fold"])
        heldout = set(str(atom) for atom in fold["heldout_target_atoms"])
        training = set(str(atom) for atom in fold["training_atoms"])
        heldout_union.extend(sorted(heldout))
        check(f"fold_{fold_index}_partition_disjoint", not bool(heldout & training))
        check(f"fold_{fold_index}_partition_complete", heldout | training == set(atoms))
        check(
            f"fold_{fold_index}_definitions_exclude_heldout_atoms",
            all(not (set(row["definition_atoms"]) & heldout) for row in fold["selected_concepts"]),
        )
        schedule = tuple(fold["public_schedule"])
        check(
            f"fold_{fold_index}_public_schedule_schema",
            all(set(row) == PROPOSAL_PUBLIC_FIELDS and not (set(row) & VERIFIER_ONLY_FIELDS) for row in schedule),
        )
        check(
            f"fold_{fold_index}_schedule_hash_valid",
            fold["public_schedule_sha256"] == canonical_json_sha256(schedule),
        )
        concept_extent_by_id = {
            str(row["concept_id"]): int(extents[row["definition_atoms"][0]]) & int(extents[row["definition_atoms"][1]])
            for row in fold["selected_concepts"]
        }
        rebuilt = verify_public_schedule(schedule, concept_extent_by_id, extents)
        check(f"fold_{fold_index}_verified_ledger_exact", list(rebuilt) == fold["verified_ledger"])
        budget = fold["budget"]
        concept = fold["concept_policy"]
        baseline = fold["raw_language_baseline"]
        check(
            f"fold_{fold_index}_concept_budget_exact",
            int(concept["token_cost"]) == int(budget["matched_token_budget"]),
        )
        check(
            f"fold_{fold_index}_baseline_within_budget",
            int(baseline["token_cost"]) <= int(budget["matched_token_budget"]),
        )
        check(
            f"fold_{fold_index}_baseline_is_schedule_prefix",
            int(baseline["query_count"]) == min(len(schedule), int(budget["matched_token_budget"]) // RAW_PAIR_QUERY_TOKEN_COST),
        )
        check(
            f"fold_{fold_index}_positive_synergistic_gain",
            int(fold["gain"]["additional_synergistic_theorems"]) > 0,
            fold["gain"],
        )
    check("heldout_targets_cover_each_atom_once", sorted(heldout_union) == sorted(atoms))

    concept = result["aggregate"]["concept_policy"]
    baseline = result["aggregate"]["raw_language_baseline"]
    check("matched_aggregate_budget", int(concept["token_cost"]) >= int(baseline["token_cost"]))
    check("concept_queries_more_candidates", int(concept["query_count"]) > int(baseline["query_count"]))
    check("concept_acquires_more_valid_theorems", int(concept["valid_theorem_count"]) > int(baseline["valid_theorem_count"]))
    check("concept_acquires_more_synergistic_theorems", int(concept["synergistic_theorem_count"]) > int(baseline["synergistic_theorem_count"]))
    return {
        "version": PROSPECTIVE_VERSION,
        "check_count": len(checks),
        "passed_count": sum(bool(row["passed"]) for row in checks),
        "passed": all(bool(row["passed"]) for row in checks),
        "checks": checks,
    }


def build_prospective_vocabulary_transfer(source_dir: Path) -> dict[str, object]:
    vocabulary_path = source_dir / "RESULT_CERTIFIED_VOCABULARY_BIRTH.json"
    basis_path = source_dir / "RESULT_CERTIFIED_IRREDUNDANT_THEORY_BASIS.json"
    upstream_audit = vb.audit_result(source_dir, vocabulary_path, basis_path)
    if not upstream_audit["passed"]:
        raise ValueError("v3.4.2 fail-closed audit rejected prospective transfer input")
    # Normalize invocation-dependent paths so reproduction is byte-identical
    # from relative or absolute source directories.
    upstream_audit = dict(upstream_audit)
    upstream_audit["result"] = vocabulary_path.name
    upstream_audit["basis"] = basis_path.name
    world = vb.load_exact_world(source_dir)
    atoms = tuple(str(atom) for atom in world["canonical_atoms"])
    extents = world["extents"]
    folds = tuple(run_prospective_fold(atoms, extents, fold) for fold in range(TARGET_FOLD_COUNT))
    concept = _aggregate_policy(folds, "concept_policy")
    baseline = _aggregate_policy(folds, "raw_language_baseline")
    result: dict[str, object] = {
        "version": PROSPECTIVE_VERSION,
        "schema_version": PROSPECTIVE_SCHEMA_VERSION,
        "title": "Prospective Vocabulary Transfer under Sealed Target Labels",
        "protocol": {
            "target_partition": f"SHA-256 deterministic {TARGET_FOLD_COUNT}-fold partition over canonical atom names",
            "concept_grammar": "one new predicate is an exact conjunction of two training-fold atoms",
            "concept_capacity": CONCEPT_CAPACITY,
            "capacity_source": "frozen from the four-concept capacity admitted in v3.4.2",
            "selection_evidence": "only exact implication outcomes whose conclusion atom is in the training folds",
            "heldout_firewall": "held-out atoms are excluded from concept definitions and held-out implication labels do not enter ranking or scheduling",
            "verification": "exact extent inclusion over all 19,683 operations",
            "budget_model": {
                "definition_tokens": DEFINITION_TOKEN_COST,
                "concept_query_tokens": CONCEPT_QUERY_TOKEN_COST,
                "raw_pair_query_tokens": RAW_PAIR_QUERY_TOKEN_COST,
            },
            "baseline": "same frozen semantic candidate order expressed as raw two-premise implications under the same token cap",
        },
        "problem": {
            "operation_count": atlas.OPERATION_COUNT,
            "old_atom_count": len(atoms),
            "target_fold_count": TARGET_FOLD_COUNT,
            "concept_capacity_per_fold": CONCEPT_CAPACITY,
            "initial_heldout_theorem_label_count": 0,
        },
        "upstream_v342_audit": upstream_audit,
        "folds": list(folds),
        "aggregate": {
            "concept_policy": concept,
            "raw_language_baseline": baseline,
            "gain": {
                "additional_queries": int(concept["query_count"]) - int(baseline["query_count"]),
                "additional_valid_theorems": int(concept["valid_theorem_count"]) - int(baseline["valid_theorem_count"]),
                "additional_synergistic_theorems": int(concept["synergistic_theorem_count"]) - int(baseline["synergistic_theorem_count"]),
                "valid_theorem_gain_fraction": (int(concept["valid_theorem_count"]) / int(baseline["valid_theorem_count"]) - 1.0),
                "synergistic_theorem_gain_fraction": (int(concept["synergistic_theorem_count"]) / int(baseline["synergistic_theorem_count"]) - 1.0),
            },
        },
        "authority": "the learner ranks and compresses proposals; exact finite verification alone promotes theorems",
        "claim_boundary": {
            "computed": (
                "Across five sealed conclusion folds, four concepts learned only from the other folds permit more exact theorem queries and "
                "more globally valid held-out implications than a matched raw-language prefix under the declared token budget."
            ),
            "not_claimed": (
                "temporal deployment, transfer beyond the order-three operation atlas, hidden predicate semantics, a globally optimal raw-language "
                "scheduler, natural-language concept naming, autonomous verifier modification, or general mathematical intelligence."
            ),
        },
        "source_sha256": {
            name: file_sha256(source_dir / name)
            for name in (
                "RESULT_CERTIFIED_VOCABULARY_BIRTH.json",
                "RESULT_CERTIFIED_IRREDUNDANT_THEORY_BASIS.json",
                "RESULT_THEOREM_MEMORY.json",
                "RESULT_TRAINING_TRACES.jsonl",
                "atlas.py",
                "theory_memory.py",
                "self_training_math_ai.py",
                "vocabulary_birth.py",
                "sparse_theorem_transfer.py",
            )
        },
    }
    result["audit"] = audit_prospective_result(result, atoms, extents)
    result["identity_sha256"] = canonical_json_sha256(result)
    if not result["audit"]["passed"]:
        failed = [row["name"] for row in result["audit"]["checks"] if not row["passed"]]
        raise AssertionError("prospective vocabulary transfer audit failed: " + ", ".join(failed))
    return result


def write_prospective_result(source_dir: Path, output_path: Path) -> dict[str, object]:
    result = build_prospective_vocabulary_transfer(source_dir)
    write_json(output_path, result)
    return result



# v3.6.0 recursive theory-growth protocol.  The learner treats the frozen
# counterexamples from v3.5.0 as certified negative memory, proposes exact
# refinements that exclude those witnesses, freezes the repair curriculum, and
# delegates all promotion and normalization to the exhaustive finite verifier.
RECURSIVE_VERSION = "3.6.0"
RECURSIVE_SCHEMA_VERSION = 1
RECURSIVE_RESULT_FILENAME = "RESULT_RECURSIVE_THEORY_GROWTH.json"
REPAIR_CONCEPT_CAPACITY = 4
REPAIR_MIN_SUPPORT = 2
REPAIR_DEFINITION_TOKEN_COST = 5
REPAIR_QUERY_TOKEN_COST = 3
GUIDED_REPAIR_PUBLIC_FIELDS = frozenset({
    "policy",
    "query_rank",
    "concept_rank",
    "concept_id",
    "extent_sha256",
    "support",
    "definition_aliases",
    "target",
    "source_failed_theorem_id",
    "source_parent_concept_id",
    "source_parent_definition_atoms",
    "repair_atom",
    "retained_counterexample_operation_code",
    "retained_counterexample_table",
    "retained_counterexample_excluded",
    "definition_token_cost",
    "query_token_cost",
})
STATIC_REPAIR_PUBLIC_FIELDS = frozenset({
    "policy",
    "query_rank",
    "concept_rank",
    "concept_id",
    "extent_sha256",
    "support",
    "definition_aliases",
    "target",
    "source_failed_theorem_id",
    "source_parent_concept_id",
    "source_parent_definition_atoms",
    "repair_atom",
    "definition_token_cost",
    "query_token_cost",
})
REPAIR_VERIFIER_ONLY_FIELDS = frozenset({
    "valid",
    "strict_relative_to_failed_parent_and_repair_atom",
    "single_repair_atom_valid",
    "counterexample_operation_code",
    "counterexample_table",
    "minimal_old_language_premises",
    "normalized_theorem_ids",
    "new_normalized_theorem_ids",
})


def _extent_contains(extent: int, operation_code: int) -> bool:
    if operation_code < 0 or operation_code >= atlas.OPERATION_COUNT:
        raise ValueError("operation code outside the complete atlas")
    return bool((int(extent) >> int(operation_code)) & 1)


def _v350_semantic_theorems(result: Mapping[str, object]) -> frozenset[tuple[tuple[str, ...], str]]:
    rows: set[tuple[tuple[str, ...], str]] = set()
    for fold in result["folds"]:
        for ledger_row in fold["verified_ledger"]:
            if bool(ledger_row["valid"]):
                rows.add((
                    tuple(sorted(str(atom) for atom in ledger_row["definition_atoms"])),
                    str(ledger_row["target"]),
                ))
    return frozenset(rows)


def _load_exact_v350(source_dir: Path) -> tuple[dict[str, object], dict[str, object]]:
    frozen_path = source_dir / PROSPECTIVE_RESULT_FILENAME
    frozen = read_json(frozen_path)
    if not isinstance(frozen, Mapping):
        raise TypeError("invalid frozen v3.5.0 result")
    rebuilt = build_prospective_vocabulary_transfer(source_dir)
    exact = dict(frozen) == rebuilt
    audit = {
        "version": PROSPECTIVE_VERSION,
        "result": frozen_path.name,
        "frozen_audit_passed": bool(frozen.get("audit", {}).get("passed")),
        "rebuilt_audit_passed": bool(rebuilt.get("audit", {}).get("passed")),
        "semantic_document_identical": exact,
        "frozen_identity_sha256": frozen.get("identity_sha256"),
        "rebuilt_identity_sha256": rebuilt.get("identity_sha256"),
        "passed": bool(frozen.get("audit", {}).get("passed")) and bool(rebuilt.get("audit", {}).get("passed")) and exact,
    }
    if not audit["passed"]:
        raise ValueError("v3.5.0 fail-closed audit rejected recursive-growth input")
    return dict(frozen), audit


def _parent_memory(v350: Mapping[str, object]) -> tuple[
    dict[str, dict[str, object]],
    dict[str, dict[str, dict[str, object]]],
    dict[str, dict[str, int]],
]:
    concept_occurrences: dict[str, list[dict[str, object]]] = defaultdict(list)
    failed: dict[str, dict[str, dict[str, object]]] = defaultdict(dict)
    outcomes: dict[str, dict[str, int]] = defaultdict(lambda: {
        "query_count": 0,
        "valid_theorem_count": 0,
        "synergistic_theorem_count": 0,
        "counterexample_count": 0,
    })
    for fold in v350["folds"]:
        fold_concepts = {str(row["concept_id"]): dict(row) for row in fold["selected_concepts"]}
        for concept_id, row in fold_concepts.items():
            concept_occurrences[concept_id].append(row)
        for row in fold["verified_ledger"]:
            concept_id = str(row["concept_id"])
            if concept_id not in fold_concepts:
                raise ValueError("verified row references an unknown fold concept")
            outcomes[concept_id]["query_count"] += 1
            if bool(row["valid"]):
                outcomes[concept_id]["valid_theorem_count"] += 1
                if bool(row["synergistic"]):
                    outcomes[concept_id]["synergistic_theorem_count"] += 1
            else:
                outcomes[concept_id]["counterexample_count"] += 1
                target = str(row["target"])
                prior = failed[concept_id].get(target)
                if prior is not None and prior != row:
                    raise ValueError("duplicate failed parent-target row is inconsistent")
                failed[concept_id][target] = dict(row)

    concepts: dict[str, dict[str, object]] = {}
    for concept_id, occurrences in concept_occurrences.items():
        supports = {int(row["support"]) for row in occurrences}
        hashes = {str(row["extent_sha256"]) for row in occurrences}
        if len(supports) != 1 or len(hashes) != 1:
            raise ValueError("inconsistent repeated v3.5.0 concept extent metadata")
        best = sorted(occurrences, key=lambda row: (
            -int(row["train_synergistic_theorem_count"]),
            -int(row["train_valid_theorem_count"]),
            tuple(str(atom) for atom in row["definition_atoms"]),
        ))[0]
        definition_aliases = sorted({
            tuple(sorted(str(atom) for atom in row["definition_atoms"]))
            for row in occurrences
        })
        concepts[concept_id] = {
            "concept_id": concept_id,
            "definition_aliases": [list(row) for row in definition_aliases],
            "canonical_definition_atoms": sorted(str(atom) for atom in best["definition_atoms"]),
            "extent_sha256": next(iter(hashes)),
            "support": next(iter(supports)),
            "train_synergistic_theorem_count": int(best["train_synergistic_theorem_count"]),
            "train_valid_theorem_count": int(best["train_valid_theorem_count"]),
            "fold_occurrence_count": len(occurrences),
        }
    return concepts, dict(failed), dict(outcomes)


def _repair_alias_payload(
    concept_id: str,
    parent: Mapping[str, object],
    repair_atom: str,
    parent_outcome: Mapping[str, int],
) -> dict[str, object]:
    return {
        "parent_concept_id": concept_id,
        "parent_definition_aliases": [list(row) for row in parent["definition_aliases"]],
        "parent_canonical_definition_atoms": list(parent["canonical_definition_atoms"]),
        "repair_atom": repair_atom,
        "parent_train_synergistic_theorem_count": int(parent["train_synergistic_theorem_count"]),
        "parent_train_valid_theorem_count": int(parent["train_valid_theorem_count"]),
        "parent_prospective_valid_theorem_count": int(parent_outcome["valid_theorem_count"]),
        "parent_prospective_synergistic_theorem_count": int(parent_outcome["synergistic_theorem_count"]),
        "parent_prospective_counterexample_count": int(parent_outcome["counterexample_count"]),
    }


def build_repair_candidate_pool(
    atoms: Sequence[str],
    extents: Mapping[str, int],
    v350: Mapping[str, object],
) -> tuple[dict[str, object], ...]:
    concepts, failed, outcomes = _parent_memory(v350)
    old_extents = frozenset(int(extents[atom]) for atom in atoms)
    grouped: dict[int, dict[str, object]] = {}
    for concept_id in sorted(concepts):
        parent = concepts[concept_id]
        parent_aliases = tuple(tuple(str(atom) for atom in row) for row in parent["definition_aliases"])
        if not parent_aliases or any(len(row) != 2 for row in parent_aliases):
            raise ValueError("v3.5.0 parent concept lacks an exact two-atom definition")
        parent_extent = _premise_extent(parent_aliases[0], extents)
        if any(_premise_extent(row, extents) != parent_extent for row in parent_aliases):
            raise ValueError("v3.5.0 parent definition aliases disagree extensionally")
        for repair_atom in sorted(str(atom) for atom in atoms):
            extent = parent_extent & int(extents[repair_atom])
            if extent.bit_count() < REPAIR_MIN_SUPPORT:
                continue
            if extent == parent_extent or extent in old_extents:
                continue
            group = grouped.setdefault(extent, {
                "concept_id": "recursive_" + vb.extent_sha256(extent)[:16],
                "extent": extent,
                "extent_sha256": vb.extent_sha256(extent),
                "support": extent.bit_count(),
                "aliases": [],
            })
            group["aliases"].append(_repair_alias_payload(
                concept_id,
                parent,
                repair_atom,
                outcomes[concept_id],
            ))

    candidates: list[dict[str, object]] = []
    for extent, group in grouped.items():
        aliases = sorted(group["aliases"], key=lambda row: (
            tuple(tuple(str(atom) for atom in alias) for alias in row["parent_definition_aliases"]),
            str(row["repair_atom"]),
            str(row["parent_concept_id"]),
        ))
        guided_traces: dict[tuple[str, str], dict[str, object]] = {}
        target_names: set[str] = set()
        for alias in aliases:
            concept_id = str(alias["parent_concept_id"])
            repair_atom = str(alias["repair_atom"])
            for target, failed_row in failed.get(concept_id, {}).items():
                code = int(failed_row["counterexample_operation_code"])
                if _extent_contains(int(extents[repair_atom]), code):
                    continue
                trace_key = (concept_id, target)
                trace = {
                    "source_parent_concept_id": concept_id,
                    "source_parent_definition_atoms": list(failed_row["definition_atoms"]),
                    "repair_atom": repair_atom,
                    "target": target,
                    "source_failed_theorem_id": str(failed_row["theorem_id"]),
                    "retained_counterexample_operation_code": code,
                    "retained_counterexample_table": failed_row["counterexample_table"],
                }
                prior = guided_traces.get(trace_key)
                trace_order = (
                    tuple(trace["source_parent_definition_atoms"]),
                    trace["repair_atom"],
                    trace["source_parent_concept_id"],
                )
                if prior is None or trace_order < (
                    tuple(prior["source_parent_definition_atoms"]),
                    prior["repair_atom"],
                    prior["source_parent_concept_id"],
                ):
                    guided_traces[trace_key] = trace
                target_names.add(target)

        static_alias = sorted(aliases, key=lambda row: (
            -int(row["parent_train_synergistic_theorem_count"]),
            -int(row["parent_train_valid_theorem_count"]),
            -int(row["parent_prospective_synergistic_theorem_count"]),
            tuple(tuple(str(atom) for atom in alias) for alias in row["parent_definition_aliases"]),
            str(row["repair_atom"]),
            str(row["parent_concept_id"]),
        ))[0]
        alias_atom_union = sorted({
            str(atom)
            for alias in aliases
            for atom in (
                *(atom for definition in alias["parent_definition_aliases"] for atom in definition),
                alias["repair_atom"],
            )
        })
        candidates.append({
            **{key: value for key, value in group.items() if key != "extent"},
            "extent": extent,
            "aliases": aliases,
            "definition_alias_count": len(aliases),
            "definition_atom_union": alias_atom_union,
            "guided_witness_trace_count": len(guided_traces),
            "guided_unique_target_count": len(target_names),
            "guided_traces": [guided_traces[key] for key in sorted(guided_traces)],
            "static_canonical_alias": static_alias,
            "static_parent_failed_target_count": len(failed.get(str(static_alias["parent_concept_id"]), {})),
        })
    candidates.sort(key=lambda row: str(row["concept_id"]))
    return tuple(candidates)


def _guided_candidate_order(candidate: Mapping[str, object]) -> tuple[object, ...]:
    return (
        -int(candidate["guided_unique_target_count"]),
        -int(candidate["guided_witness_trace_count"]),
        -int(candidate["support"]),
        -max(int(alias["parent_prospective_synergistic_theorem_count"]) for alias in candidate["aliases"]),
        str(candidate["concept_id"]),
    )


def _static_candidate_order(candidate: Mapping[str, object]) -> tuple[object, ...]:
    alias = candidate["static_canonical_alias"]
    return (
        -int(alias["parent_train_synergistic_theorem_count"]),
        -int(alias["parent_train_valid_theorem_count"]),
        -int(candidate["support"]),
        str(candidate["concept_id"]),
    )


def _public_aliases(candidate: Mapping[str, object]) -> list[dict[str, object]]:
    return [
        {
            "parent_concept_id": str(alias["parent_concept_id"]),
            "parent_definition_aliases": [list(row) for row in alias["parent_definition_aliases"]],
            "repair_atom": str(alias["repair_atom"]),
        }
        for alias in candidate["aliases"]
    ]


def build_guided_repair_schedule(
    candidates: Sequence[Mapping[str, object]],
) -> tuple[tuple[dict[str, object], ...], tuple[dict[str, object], ...], int]:
    selected = tuple(sorted(candidates, key=_guided_candidate_order)[:REPAIR_CONCEPT_CAPACITY])
    schedule: list[dict[str, object]] = []
    public_concepts: list[dict[str, object]] = []
    for concept_rank, candidate in enumerate(selected, start=1):
        aliases = _public_aliases(candidate)
        public_concepts.append({
            "concept_rank": concept_rank,
            "concept_id": str(candidate["concept_id"]),
            "extent_sha256": str(candidate["extent_sha256"]),
            "support": int(candidate["support"]),
            "definition_aliases": aliases,
            "guided_witness_trace_count": int(candidate["guided_witness_trace_count"]),
            "guided_unique_target_count": int(candidate["guided_unique_target_count"]),
        })
        alias_atom_union = set(str(atom) for atom in candidate["definition_atom_union"])
        target_traces: dict[str, dict[str, object]] = {}
        for trace in candidate["guided_traces"]:
            target = str(trace["target"])
            if target in alias_atom_union:
                continue
            trace_key = (
                tuple(str(atom) for atom in trace["source_parent_definition_atoms"]),
                str(trace["repair_atom"]),
                str(trace["source_parent_concept_id"]),
            )
            prior = target_traces.get(target)
            if prior is None or trace_key < (
                tuple(str(atom) for atom in prior["source_parent_definition_atoms"]),
                str(prior["repair_atom"]),
                str(prior["source_parent_concept_id"]),
            ):
                target_traces[target] = dict(trace)
        for target in sorted(target_traces):
            trace = target_traces[target]
            proposal = {
                "policy": "counterexample_guided_recursive_repair",
                "query_rank": len(schedule) + 1,
                "concept_rank": concept_rank,
                "concept_id": str(candidate["concept_id"]),
                "extent_sha256": str(candidate["extent_sha256"]),
                "support": int(candidate["support"]),
                "definition_aliases": aliases,
                "target": target,
                "source_failed_theorem_id": str(trace["source_failed_theorem_id"]),
                "source_parent_concept_id": str(trace["source_parent_concept_id"]),
                "source_parent_definition_atoms": list(trace["source_parent_definition_atoms"]),
                "repair_atom": str(trace["repair_atom"]),
                "retained_counterexample_operation_code": int(trace["retained_counterexample_operation_code"]),
                "retained_counterexample_table": trace["retained_counterexample_table"],
                "retained_counterexample_excluded": True,
                "definition_token_cost": REPAIR_DEFINITION_TOKEN_COST,
                "query_token_cost": REPAIR_QUERY_TOKEN_COST,
            }
            if set(proposal) != GUIDED_REPAIR_PUBLIC_FIELDS:
                raise AssertionError("guided repair proposal violates its public schema")
            schedule.append(proposal)
    token_cost = REPAIR_DEFINITION_TOKEN_COST * len(selected) + REPAIR_QUERY_TOKEN_COST * len(schedule)
    return tuple(public_concepts), tuple(schedule), token_cost


def build_static_repair_schedule(
    candidates: Sequence[Mapping[str, object]],
    v350: Mapping[str, object],
    token_budget: int,
) -> tuple[tuple[dict[str, object], ...], tuple[dict[str, object], ...], int]:
    _concepts, failed, _outcomes = _parent_memory(v350)
    selected: list[dict[str, object]] = []
    schedule: list[dict[str, object]] = []
    spent = 0
    for candidate in sorted(candidates, key=_static_candidate_order):
        if spent + REPAIR_DEFINITION_TOKEN_COST > token_budget:
            break
        spent += REPAIR_DEFINITION_TOKEN_COST
        concept_rank = len(selected) + 1
        aliases = _public_aliases(candidate)
        static_alias = candidate["static_canonical_alias"]
        selected.append({
            "concept_rank": concept_rank,
            "concept_id": str(candidate["concept_id"]),
            "extent_sha256": str(candidate["extent_sha256"]),
            "support": int(candidate["support"]),
            "definition_aliases": aliases,
            "training_only_rank": {
                "parent_train_synergistic_theorem_count": int(static_alias["parent_train_synergistic_theorem_count"]),
                "parent_train_valid_theorem_count": int(static_alias["parent_train_valid_theorem_count"]),
            },
        })
        alias_atom_union = set(str(atom) for atom in candidate["definition_atom_union"])
        concept_id = str(static_alias["parent_concept_id"])
        for target in sorted(failed.get(concept_id, {})):
            if target in alias_atom_union:
                continue
            if spent + REPAIR_QUERY_TOKEN_COST > token_budget:
                return tuple(selected), tuple(schedule), spent
            failed_row = failed[concept_id][target]
            proposal = {
                "policy": "training_only_static_refinement",
                "query_rank": len(schedule) + 1,
                "concept_rank": concept_rank,
                "concept_id": str(candidate["concept_id"]),
                "extent_sha256": str(candidate["extent_sha256"]),
                "support": int(candidate["support"]),
                "definition_aliases": aliases,
                "target": target,
                "source_failed_theorem_id": str(failed_row["theorem_id"]),
                "source_parent_concept_id": concept_id,
                "source_parent_definition_atoms": list(static_alias["parent_canonical_definition_atoms"]),
                "repair_atom": str(static_alias["repair_atom"]),
                "definition_token_cost": REPAIR_DEFINITION_TOKEN_COST,
                "query_token_cost": REPAIR_QUERY_TOKEN_COST,
            }
            if set(proposal) != STATIC_REPAIR_PUBLIC_FIELDS:
                raise AssertionError("static repair proposal violates its public schema")
            schedule.append(proposal)
            spent += REPAIR_QUERY_TOKEN_COST
    return tuple(selected), tuple(schedule), spent


def _premise_extent(premises: Sequence[str], extents: Mapping[str, int]) -> int:
    if not premises:
        raise ValueError("an implication source must be nonempty")
    extent = (1 << atlas.OPERATION_COUNT) - 1
    for atom in premises:
        extent &= int(extents[str(atom)])
    return extent


def premise_minimal_subsets(
    primitive_atoms: Sequence[str],
    target: str,
    extents: Mapping[str, int],
) -> tuple[tuple[str, ...], ...]:
    atoms = tuple(sorted(set(str(atom) for atom in primitive_atoms)))
    target_extent = int(extents[target])
    minimal: list[tuple[str, ...]] = []
    for width in range(1, len(atoms) + 1):
        for premises in combinations(atoms, width):
            if exact_implication_from_extent(_premise_extent(premises, extents), target_extent):
                if not any(set(row).issubset(premises) for row in minimal):
                    minimal.append(tuple(premises))
        if minimal:
            break
    return tuple(minimal)


def _semantic_theorem_id(premises: Sequence[str], target: str) -> str:
    return stable_id("normalized_theorem", {
        "premises": sorted(str(atom) for atom in premises),
        "target": target,
    })


def verify_repair_schedule(
    schedule: Sequence[Mapping[str, object]],
    candidate_extent_by_id: Mapping[str, int],
    extents: Mapping[str, int],
    existing_v350_theorems: frozenset[tuple[tuple[str, ...], str]],
) -> tuple[dict[str, object], ...]:
    verified: list[dict[str, object]] = []
    for proposal in schedule:
        fields = set(proposal)
        if fields not in (GUIDED_REPAIR_PUBLIC_FIELDS, STATIC_REPAIR_PUBLIC_FIELDS):
            raise ValueError("repair proposal violates the public label-firewall schema")
        concept_id = str(proposal["concept_id"])
        source_extent = int(candidate_extent_by_id[concept_id])
        target = str(proposal["target"])
        target_extent = int(extents[target])
        parent_atoms = tuple(str(atom) for atom in proposal["source_parent_definition_atoms"])
        repair_atom = str(proposal["repair_atom"])
        parent_extent = _premise_extent(parent_atoms, extents)
        valid = exact_implication_from_extent(source_extent, target_extent)
        repair_atom_valid = exact_implication_from_extent(int(extents[repair_atom]), target_extent)
        strict = bool(valid and not exact_implication_from_extent(parent_extent, target_extent) and not repair_atom_valid)
        counterexample = _counterexample_code(source_extent, target_extent)
        minimal = premise_minimal_subsets((*parent_atoms, repair_atom), target, extents) if valid else ()
        normalized_ids = sorted(_semantic_theorem_id(row, target) for row in minimal)
        new_ids = sorted(
            _semantic_theorem_id(row, target)
            for row in minimal
            if (tuple(sorted(row)), target) not in existing_v350_theorems
        )
        verified.append({
            **proposal,
            "valid": valid,
            "strict_relative_to_failed_parent_and_repair_atom": strict,
            "single_repair_atom_valid": repair_atom_valid,
            "counterexample_operation_code": counterexample,
            "counterexample_table": (
                atlas.compact_table(atlas.decode_table(counterexample))
                if counterexample is not None else None
            ),
            "minimal_old_language_premises": [list(row) for row in minimal],
            "normalized_theorem_ids": normalized_ids,
            "new_normalized_theorem_ids": new_ids,
        })
    return tuple(verified)


def _repair_policy_metrics(rows: Sequence[Mapping[str, object]], token_cost: int) -> dict[str, object]:
    accepted = [row for row in rows if bool(row["valid"])]
    strict = [row for row in accepted if bool(row["strict_relative_to_failed_parent_and_repair_atom"])]
    normalized = sorted({
        str(theorem_id)
        for row in accepted
        for theorem_id in row["normalized_theorem_ids"]
    })
    new_normalized = sorted({
        str(theorem_id)
        for row in accepted
        for theorem_id in row["new_normalized_theorem_ids"]
    })
    counterexample_count = sum(not bool(row["valid"]) for row in rows)
    return {
        "query_count": len(rows),
        "token_cost": token_cost,
        "accepted_repair_count": len(accepted),
        "strict_repair_count": len(strict),
        "normalized_theorem_count": len(normalized),
        "new_normalized_theorem_count": len(new_normalized),
        "retained_counterexample_count": counterexample_count,
        "normalized_theorem_ids": normalized,
        "new_normalized_theorem_ids": new_normalized,
        "accepted_repairs_per_100_tokens": 100.0 * len(accepted) / token_cost if token_cost else 0.0,
        "strict_repairs_per_100_tokens": 100.0 * len(strict) / token_cost if token_cost else 0.0,
    }



def normalized_memory_rows(
    rows: Sequence[Mapping[str, object]],
    existing_v350_theorems: frozenset[tuple[tuple[str, ...], str]],
) -> tuple[dict[str, object], ...]:
    memory: dict[tuple[tuple[str, ...], str], dict[str, object]] = {}
    for row in rows:
        if not bool(row["valid"]):
            continue
        target = str(row["target"])
        for premises in row["minimal_old_language_premises"]:
            key = (tuple(sorted(str(atom) for atom in premises)), target)
            theorem_id = _semantic_theorem_id(key[0], target)
            memory[key] = {
                "theorem_id": theorem_id,
                "premises": list(key[0]),
                "target": target,
                "already_present_in_v350_memory": key in existing_v350_theorems,
                "newly_promoted_in_v360": key not in existing_v350_theorems,
            }
    return tuple(memory[key] for key in sorted(memory))


def audit_recursive_theory_growth(
    result: Mapping[str, object],
    atoms: Sequence[str],
    extents: Mapping[str, int],
    v350: Mapping[str, object],
) -> dict[str, object]:
    checks: list[dict[str, object]] = []

    def check(name: str, passed: bool, detail: object = None) -> None:
        checks.append({"name": name, "passed": bool(passed), "detail": detail})

    candidates = build_repair_candidate_pool(atoms, extents, v350)
    check("candidate_pool_exact", [
        {key: value for key, value in row.items() if key != "extent"}
        for row in candidates
    ] == result["candidate_pool"]["candidates"])
    check("ten_unique_second_generation_extents", len(candidates) == 10, len(candidates))
    extent_by_id = {str(row["concept_id"]): int(row["extent"]) for row in candidates}
    old_extents = {int(extents[atom]) for atom in atoms}
    check("candidate_extents_are_new", all(extent not in old_extents for extent in extent_by_id.values()))
    check("candidate_support_floor", all(extent.bit_count() >= REPAIR_MIN_SUPPORT for extent in extent_by_id.values()))

    guided_schedule = tuple(result["counterexample_guided_policy"]["public_schedule"])
    static_schedule = tuple(result["training_only_static_control"]["public_schedule"])
    check("guided_public_schema", all(set(row) == GUIDED_REPAIR_PUBLIC_FIELDS and not (set(row) & REPAIR_VERIFIER_ONLY_FIELDS) for row in guided_schedule))
    check("static_public_schema", all(set(row) == STATIC_REPAIR_PUBLIC_FIELDS and not (set(row) & REPAIR_VERIFIER_ONLY_FIELDS) for row in static_schedule))
    check("guided_schedule_hash", result["counterexample_guided_policy"]["public_schedule_sha256"] == canonical_json_sha256(guided_schedule))
    check("static_schedule_hash", result["training_only_static_control"]["public_schedule_sha256"] == canonical_json_sha256(static_schedule))
    check("guided_retained_witnesses_excluded", all(
        not _extent_contains(extent_by_id[str(row["concept_id"])], int(row["retained_counterexample_operation_code"]))
        for row in guided_schedule
    ))
    check("guided_targets_not_definition_atoms", all(
        str(row["target"]) not in {
            str(atom)
            for alias in row["definition_aliases"]
            for atom in (
                *(atom for definition in alias["parent_definition_aliases"] for atom in definition),
                alias["repair_atom"],
            )
        }
        for row in guided_schedule
    ))
    check("static_targets_not_definition_atoms", all(
        str(row["target"]) not in {
            str(atom)
            for alias in row["definition_aliases"]
            for atom in (
                *(atom for definition in alias["parent_definition_aliases"] for atom in definition),
                alias["repair_atom"],
            )
        }
        for row in static_schedule
    ))

    _parent_concepts, failed_parent_rows, _parent_outcomes = _parent_memory(v350)
    def source_row_matches(proposal: Mapping[str, object]) -> bool:
        parent_id = str(proposal["source_parent_concept_id"])
        target = str(proposal["target"])
        source = failed_parent_rows.get(parent_id, {}).get(target)
        return source is not None and str(source["theorem_id"]) == str(proposal["source_failed_theorem_id"]) and not bool(source["valid"])
    check("guided_sources_are_frozen_failed_queries", all(source_row_matches(row) for row in guided_schedule))
    check("static_sources_are_frozen_failed_queries", all(source_row_matches(row) for row in static_schedule))
    check("guided_counterexample_memory_exact", all(
        int(failed_parent_rows[str(row["source_parent_concept_id"])][str(row["target"])]["counterexample_operation_code"])
        == int(row["retained_counterexample_operation_code"])
        and failed_parent_rows[str(row["source_parent_concept_id"])][str(row["target"])]["counterexample_table"]
        == row["retained_counterexample_table"]
        for row in guided_schedule
    ))

    existing = _v350_semantic_theorems(v350)
    guided_rebuilt = verify_repair_schedule(guided_schedule, extent_by_id, extents, existing)
    static_rebuilt = verify_repair_schedule(static_schedule, extent_by_id, extents, existing)
    check("guided_verified_ledger_exact", list(guided_rebuilt) == result["counterexample_guided_policy"]["verified_ledger"])
    check("static_verified_ledger_exact", list(static_rebuilt) == result["training_only_static_control"]["verified_ledger"])
    guided_metrics = _repair_policy_metrics(guided_rebuilt, int(result["counterexample_guided_policy"]["metrics"]["token_cost"]))
    static_metrics = _repair_policy_metrics(static_rebuilt, int(result["training_only_static_control"]["metrics"]["token_cost"]))
    check("guided_metrics_exact", guided_metrics == result["counterexample_guided_policy"]["metrics"])
    check("static_metrics_exact", static_metrics == result["training_only_static_control"]["metrics"])
    check("exact_matched_token_budget", guided_metrics["token_cost"] == static_metrics["token_cost"] == 254)
    check("exact_matched_query_count", guided_metrics["query_count"] == static_metrics["query_count"] == 78)
    check("guided_accepts_four_repairs", guided_metrics["accepted_repair_count"] == 4)
    check("static_accepts_no_repairs", static_metrics["accepted_repair_count"] == 0)
    check("guided_adds_four_acceptances_over_static", guided_metrics["accepted_repair_count"] - static_metrics["accepted_repair_count"] == 4)
    check("all_guided_acceptances_are_strict_repairs", guided_metrics["strict_repair_count"] == guided_metrics["accepted_repair_count"])
    check("normalization_promotes_only_exact_theorems", all(
        exact_implication_from_extent(_premise_extent(premises, extents), int(extents[str(row["target"])]))
        for row in guided_rebuilt
        if bool(row["valid"])
        for premises in row["minimal_old_language_premises"]
    ))
    check("guided_adds_two_new_normalized_theorems", guided_metrics["new_normalized_theorem_count"] == 2)
    check("static_adds_no_normalized_theorems", static_metrics["new_normalized_theorem_count"] == 0)
    check(
        "guided_normalized_memory_exact",
        list(normalized_memory_rows(guided_rebuilt, existing)) == result["counterexample_guided_policy"]["promoted_normalized_memory"],
    )
    check(
        "static_normalized_memory_exact",
        list(normalized_memory_rows(static_rebuilt, existing)) == result["training_only_static_control"]["promoted_normalized_memory"],
    )
    return {
        "version": RECURSIVE_VERSION,
        "check_count": len(checks),
        "passed_count": sum(bool(row["passed"]) for row in checks),
        "passed": all(bool(row["passed"]) for row in checks),
        "checks": checks,
    }


def build_recursive_theory_growth(source_dir: Path) -> dict[str, object]:
    v350, upstream_audit = _load_exact_v350(source_dir)
    world = vb.load_exact_world(source_dir)
    atoms = tuple(str(atom) for atom in world["canonical_atoms"])
    extents = world["extents"]
    candidates = build_repair_candidate_pool(atoms, extents, v350)
    public_candidates = [
        {key: value for key, value in row.items() if key != "extent"}
        for row in candidates
    ]
    extent_by_id = {str(row["concept_id"]): int(row["extent"]) for row in candidates}
    guided_concepts, guided_schedule, guided_cost = build_guided_repair_schedule(candidates)
    static_concepts, static_schedule, static_cost = build_static_repair_schedule(candidates, v350, guided_cost)
    existing = _v350_semantic_theorems(v350)
    guided_ledger = verify_repair_schedule(guided_schedule, extent_by_id, extents, existing)
    static_ledger = verify_repair_schedule(static_schedule, extent_by_id, extents, existing)
    guided_metrics = _repair_policy_metrics(guided_ledger, guided_cost)
    static_metrics = _repair_policy_metrics(static_ledger, static_cost)
    guided_memory = normalized_memory_rows(guided_ledger, existing)
    static_memory = normalized_memory_rows(static_ledger, existing)
    result: dict[str, object] = {
        "version": RECURSIVE_VERSION,
        "schema_version": RECURSIVE_SCHEMA_VERSION,
        "title": "Counterexample-Guided Recursive Theory Growth with Exact Premise Normalization",
        "protocol": {
            "input_memory": "the exact v3.5.0 theorem and least-counterexample ledger",
            "second_generation_grammar": "D(x) <-> C(x) AND R(x), where C is a learned v3.5.0 two-atom concept and R is one old atom",
            "candidate_requirements": {
                "minimum_support": REPAIR_MIN_SUPPORT,
                "proper_refinement": True,
                "extent_must_not_equal_an_old_atom": True,
                "extensional_aliases_are_grouped": True,
            },
            "counterexample_guidance": "rank new extents by the number of failed parent targets whose retained witness they exclude; query only those witness-excluding repairs",
            "static_control": "rank the same extensional candidate pool from v3.5.0 training-only concept statistics and schedule failed parent targets without counterexample access",
            "concept_capacity": REPAIR_CONCEPT_CAPACITY,
            "token_model": {
                "second_generation_definition_tokens": REPAIR_DEFINITION_TOKEN_COST,
                "repair_query_tokens": REPAIR_QUERY_TOKEN_COST,
            },
            "promotion": "exact extent inclusion over all 19,683 operations, followed by exhaustive premise minimization in the old language",
        },
        "problem": {
            "operation_count": atlas.OPERATION_COUNT,
            "old_atom_count": len(atoms),
            "v350_promoted_theorem_count": int(v350["aggregate"]["concept_policy"]["valid_theorem_count"]),
            "v350_retained_counterexample_count": int(v350["aggregate"]["concept_policy"]["counterexample_count"]),
            "second_generation_candidate_extent_count": len(candidates),
        },
        "upstream_v350_audit": upstream_audit,
        "candidate_pool": {
            "candidate_count": len(candidates),
            "candidates": public_candidates,
        },
        "counterexample_guided_policy": {
            "selected_concepts": list(guided_concepts),
            "public_schedule_sha256": canonical_json_sha256(guided_schedule),
            "public_schedule": list(guided_schedule),
            "verified_ledger": list(guided_ledger),
            "promoted_normalized_memory": list(guided_memory),
            "metrics": guided_metrics,
        },
        "training_only_static_control": {
            "selected_concepts": list(static_concepts),
            "public_schedule_sha256": canonical_json_sha256(static_schedule),
            "public_schedule": list(static_schedule),
            "verified_ledger": list(static_ledger),
            "promoted_normalized_memory": list(static_memory),
            "metrics": static_metrics,
        },
        "gain": {
            "additional_accepted_repairs": int(guided_metrics["accepted_repair_count"]) - int(static_metrics["accepted_repair_count"]),
            "additional_strict_repairs": int(guided_metrics["strict_repair_count"]) - int(static_metrics["strict_repair_count"]),
            "accepted_repair_gain_fraction": None,
            "strict_repair_gain_fraction": None,
            "static_control_zero_denominator": True,
            "additional_new_normalized_theorems": int(guided_metrics["new_normalized_theorem_count"]) - int(static_metrics["new_normalized_theorem_count"]),
        },
        "authority": "counterexamples alter proposal priority but never certify a repair; exhaustive finite verification and premise minimization alone promote memory",
        "claim_boundary": {
            "computed": (
                "Using only the v3.5.0 retained counterexamples, the recursive policy freezes 78 nondefinitional second-generation repair queries under 254 tokens, "
                "certifies four strict repairs, normalizes them to three unique old-language theorems, and adds two theorem statements not present in the v3.5.0 promoted memory. "
                "A matched training-only static control certifies no repair under the same 78-query, 254-token budget."
            ),
            "not_claimed": (
                "irreducible three-premise theorems, transfer outside this atlas, autonomous verifier modification, "
                "open-ended concept grammar growth, natural-language theorem understanding, or general mathematical intelligence."
            ),
        },
        "source_sha256": {
            name: file_sha256(source_dir / name)
            for name in (
                PROSPECTIVE_RESULT_FILENAME,
                "RESULT_CERTIFIED_VOCABULARY_BIRTH.json",
                "RESULT_CERTIFIED_IRREDUNDANT_THEORY_BASIS.json",
                "RESULT_THEOREM_MEMORY.json",
                "atlas.py",
                "theory_memory.py",
                "self_training_math_ai.py",
                "vocabulary_birth.py",
                "sparse_theorem_transfer.py",
            )
        },
    }
    result["audit"] = audit_recursive_theory_growth(result, atoms, extents, v350)
    result["identity_sha256"] = canonical_json_sha256(result)
    if not result["audit"]["passed"]:
        failed = [row["name"] for row in result["audit"]["checks"] if not row["passed"]]
        raise AssertionError("recursive theory-growth audit failed: " + ", ".join(failed))
    return result


def write_recursive_theory_growth(source_dir: Path, output_path: Path) -> dict[str, object]:
    result = build_recursive_theory_growth(source_dir)
    write_json(output_path, result)
    return result

def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    subparsers = parser.add_subparsers(dest="command")

    legacy_parser = subparsers.add_parser("legacy", help="run the historical v2.9 sparse-policy transfer")
    legacy_parser.add_argument("--source-dir", type=Path, default=Path("."))
    legacy_parser.add_argument("--output-dir", type=Path, default=Path("."))

    prospective_parser = subparsers.add_parser("prospective", help="run the v3.5.0 sealed-target vocabulary transfer")
    prospective_parser.add_argument("--source-dir", type=Path, default=Path("."))
    prospective_parser.add_argument("--output", type=Path, default=Path(PROSPECTIVE_RESULT_FILENAME))

    audit_parser = subparsers.add_parser("audit-prospective", help="rebuild and compare the frozen v3.5.0 result")
    audit_parser.add_argument("--source-dir", type=Path, default=Path("."))
    audit_parser.add_argument("--result", type=Path, default=Path(PROSPECTIVE_RESULT_FILENAME))

    recursive_parser = subparsers.add_parser("recursive", help="run the v3.6.0 counterexample-guided recursive theory-growth stage")
    recursive_parser.add_argument("--source-dir", type=Path, default=Path("."))
    recursive_parser.add_argument("--output", type=Path, default=Path(RECURSIVE_RESULT_FILENAME))

    recursive_audit_parser = subparsers.add_parser("audit-recursive", help="rebuild and compare the frozen v3.6.0 result")
    recursive_audit_parser.add_argument("--source-dir", type=Path, default=Path("."))
    recursive_audit_parser.add_argument("--result", type=Path, default=Path(RECURSIVE_RESULT_FILENAME))

    args = parser.parse_args()
    command = args.command or "legacy"
    if command == "legacy":
        source_dir = getattr(args, "source_dir", Path("."))
        output_dir = getattr(args, "output_dir", Path("."))
        result = build(source_dir, output_dir)
        print(json.dumps({
            "output_dir": str(output_dir),
            "candidate_count": len(result["candidates"]),
            "passed": result["audit"]["passed"],
        }, indent=2))
        return 0 if result["audit"]["passed"] else 1
    if command == "prospective":
        result = write_prospective_result(args.source_dir, args.output)
        print(json.dumps({
            "output": str(args.output),
            "valid_theorems": result["aggregate"]["concept_policy"]["valid_theorem_count"],
            "synergistic_theorems": result["aggregate"]["concept_policy"]["synergistic_theorem_count"],
            "passed": result["audit"]["passed"],
        }, indent=2))
        return 0 if result["audit"]["passed"] else 1
    if command == "recursive":
        result = write_recursive_theory_growth(args.source_dir, args.output)
        print(json.dumps({
            "output": str(args.output),
            "guided_repairs": result["counterexample_guided_policy"]["metrics"]["accepted_repair_count"],
            "static_repairs": result["training_only_static_control"]["metrics"]["accepted_repair_count"],
            "new_normalized_theorems": result["counterexample_guided_policy"]["metrics"]["new_normalized_theorem_count"],
            "passed": result["audit"]["passed"],
        }, indent=2))
        return 0 if result["audit"]["passed"] else 1
    frozen = json.loads(args.result.read_text(encoding="utf-8"))
    rebuilt = (
        build_recursive_theory_growth(args.source_dir)
        if command == "audit-recursive"
        else build_prospective_vocabulary_transfer(args.source_dir)
    )
    identical = frozen == rebuilt
    print(json.dumps({
        "result": str(args.result),
        "byte_semantic_identical": identical,
        "frozen_audit_passed": bool(frozen.get("audit", {}).get("passed")),
        "rebuilt_audit_passed": bool(rebuilt.get("audit", {}).get("passed")),
        "passed": identical and bool(frozen.get("audit", {}).get("passed")) and bool(rebuilt.get("audit", {}).get("passed")),
    }, indent=2))
    return 0 if identical and frozen.get("audit", {}).get("passed") and rebuilt.get("audit", {}).get("passed") else 1


if __name__ == "__main__":
    raise SystemExit(main())
