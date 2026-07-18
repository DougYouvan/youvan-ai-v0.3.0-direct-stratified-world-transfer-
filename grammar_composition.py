"""Prospective grammar composition for theory-preserving ontogenesis v3.9.0.

The learner receives a small menu of short formula templates assembled from
previously available Boolean operators.  A deterministic, label-free candidate
stream is partitioned into three training folds, one post-selection validation
fold, and one sealed prospective fold.  Exact finite truth and exact
propositional entailment remain the only theorem authority.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
from typing import Mapping, Sequence

import atlas
import grammar_operator_selection as gos
from counterfactual_memory import (
    BOOLEAN_NEGATION_PREFIX,
    _boolean_universe_mask,
    _is_negative_literal,
    _literal_extent,
    read_json,
    write_json,
)

__version__ = "3.9.0"

GRAMMAR_COMPOSITION_VERSION = "3.9.0"
GRAMMAR_COMPOSITION_SCHEMA_VERSION = 1
GRAMMAR_COMPOSITION_RESULT_FILENAME = "RESULT_AUTONOMOUS_GRAMMAR_COMPOSITION.json"
GRAMMAR_COMPOSITION_STREAM_SIZE = 16_000
GRAMMAR_COMPOSITION_FOLD_COUNT = 5
GRAMMAR_COMPOSITION_FOLD_BUDGET = 300
GRAMMAR_COMPOSITION_TRAIN_FOLDS = (0, 1, 2)
GRAMMAR_COMPOSITION_VALIDATION_FOLD = 3
GRAMMAR_COMPOSITION_SEALED_FOLD = 4

GRAMMAR_COMPOSITION_MENU: tuple[dict[str, object], ...] = (
    {
        "template": "exception_implication",
        "formula": "(A AND NOT B) -> C",
        "arity": 3,
        "activation_token_cost": 8,
        "query_token_cost": 4,
        "compiled_clause_count": 1,
    },
    {
        "template": "conditional_disjunction",
        "formula": "(A AND B) -> (C OR D)",
        "arity": 4,
        "activation_token_cost": 10,
        "query_token_cost": 5,
        "compiled_clause_count": 1,
    },
    {
        "template": "scoped_equivalence",
        "formula": "A -> (B IFF C)",
        "arity": 3,
        "activation_token_cost": 12,
        "query_token_cost": 6,
        "compiled_clause_count": 2,
    },
    {
        "template": "scoped_exclusive",
        "formula": "A -> (B XOR C)",
        "arity": 3,
        "activation_token_cost": 12,
        "query_token_cost": 6,
        "compiled_clause_count": 2,
    },
)

GRAMMAR_COMPOSITION_PUBLIC_FIELDS = frozenset({
    "template",
    "fold_index",
    "query_rank",
    "formula_id",
    "symbols",
    "compiled_clauses",
    "activation_token_cost",
    "query_token_cost",
})
GRAMMAR_COMPOSITION_VERIFIER_ONLY_FIELDS = frozenset({
    "exact_valid",
    "compositional_nondegenerate",
    "accepted",
    "nondegeneracy_certificate",
    "minimum_exact_subclauses",
    "promoted_clause_ids",
})


def _template_spec(template: str) -> dict[str, object]:
    for row in GRAMMAR_COMPOSITION_MENU:
        if str(row["template"]) == str(template):
            return dict(row)
    raise KeyError(f"unknown grammar-composition template: {template}")


def _load_exact_v380(source_dir: Path) -> tuple[dict[str, object], dict[str, object]]:
    frozen_path = source_dir / gos.GRAMMAR_OPERATOR_RESULT_FILENAME
    frozen = read_json(frozen_path)
    if not isinstance(frozen, Mapping):
        raise TypeError("invalid frozen v3.8.0 result")
    rebuilt = gos.build_grammar_operator_result(source_dir)
    exact = dict(frozen) == rebuilt
    audit = {
        "version": gos.GRAMMAR_OPERATOR_VERSION,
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
        raise ValueError("v3.8.0 fail-closed audit rejected grammar-composition input")
    return dict(frozen), audit


def _initial_clause_basis(v380: Mapping[str, object]) -> tuple[tuple[str, ...], ...]:
    return gos.generalized_irredundant_clause_basis(
        tuple(
            tuple(str(value) for value in clause)
            for clause in v380["selected_operator_transfer"]["final_irredundant_clause_basis"]
        )
    )


def _compile_template(
    template: str,
    symbols: Sequence[str],
) -> tuple[tuple[str, ...], ...]:
    values = tuple(str(value) for value in symbols)
    if template == "exception_implication":
        a, b, c = values
        candidates = ((BOOLEAN_NEGATION_PREFIX + a, b, c),)
    elif template == "conditional_disjunction":
        a, b, c, d = values
        candidates = ((
            BOOLEAN_NEGATION_PREFIX + a,
            BOOLEAN_NEGATION_PREFIX + b,
            c,
            d,
        ),)
    elif template == "scoped_equivalence":
        a, b, c = values
        candidates = (
            (BOOLEAN_NEGATION_PREFIX + a, BOOLEAN_NEGATION_PREFIX + b, c),
            (BOOLEAN_NEGATION_PREFIX + a, b, BOOLEAN_NEGATION_PREFIX + c),
        )
    elif template == "scoped_exclusive":
        a, b, c = values
        candidates = (
            (BOOLEAN_NEGATION_PREFIX + a, b, c),
            (
                BOOLEAN_NEGATION_PREFIX + a,
                BOOLEAN_NEGATION_PREFIX + b,
                BOOLEAN_NEGATION_PREFIX + c,
            ),
        )
    else:
        raise KeyError(f"unknown grammar-composition template: {template}")
    clauses = tuple(gos._canonical_clause(candidate) for candidate in candidates)
    if any(clause is None for clause in clauses):
        raise ValueError("grammar-composition template compiled to a tautology")
    return tuple(clause for clause in clauses if clause is not None)


def _canonical_symbols(template: str, symbols: Sequence[str]) -> tuple[str, ...]:
    values = tuple(str(value) for value in symbols)
    if template == "conditional_disjunction":
        return tuple(sorted(values[:2])) + tuple(sorted(values[2:]))
    if template in ("scoped_equivalence", "scoped_exclusive"):
        return (values[0],) + tuple(sorted(values[1:]))
    return values


def _stream_symbols(
    template: str,
    atoms: Sequence[str],
    unique_count: int,
) -> tuple[tuple[str, ...], ...]:
    spec = _template_spec(template)
    arity = int(spec["arity"])
    canonical_atoms = tuple(str(atom) for atom in atoms)
    seen: set[tuple[str, ...]] = set()
    counter = 0
    while len(seen) < int(unique_count):
        digest = hashlib.sha256(
            f"tpo-v390-stream|{template}|{counter}".encode("utf-8")
        ).digest()
        counter += 1
        indices = tuple(
            int.from_bytes(digest[index * 4:(index + 1) * 4], "big")
            % len(canonical_atoms)
            for index in range(arity)
        )
        if len(set(indices)) != arity:
            continue
        values = _canonical_symbols(
            template,
            tuple(canonical_atoms[index] for index in indices),
        )
        seen.add(values)
    return tuple(sorted(seen))


def build_composition_candidate_folds(
    template: str,
    atoms: Sequence[str],
    initial_basis: Sequence[Sequence[str]],
) -> tuple[tuple[dict[str, object], ...], ...]:
    folds: list[list[dict[str, object]]] = [
        [] for _ in range(GRAMMAR_COMPOSITION_FOLD_COUNT)
    ]
    for symbols in _stream_symbols(
        template, atoms, GRAMMAR_COMPOSITION_STREAM_SIZE
    ):
        compiled = _compile_template(template, symbols)
        if all(gos._clause_entailed(clause, initial_basis) for clause in compiled):
            continue
        digest = hashlib.sha256(
            (template + "|" + ",".join(symbols)).encode("utf-8")
        ).hexdigest()
        fold_index = int(digest, 16) % GRAMMAR_COMPOSITION_FOLD_COUNT
        formula_id = "grammar_composition_formula_" + digest[:20]
        folds[fold_index].append({
            "template": str(template),
            "fold_index": int(fold_index),
            "formula_id": formula_id,
            "symbols": list(symbols),
            "compiled_clauses": [list(clause) for clause in compiled],
            "candidate_sha256": digest,
        })
    for fold in folds:
        fold.sort(key=lambda row: (
            str(row["candidate_sha256"]),
            tuple(str(value) for value in row["symbols"]),
        ))
    return tuple(tuple(fold) for fold in folds)


def build_composition_schedule(
    candidates: Sequence[Mapping[str, object]],
    template: str,
    fold_index: int,
    *,
    token_budget: int = GRAMMAR_COMPOSITION_FOLD_BUDGET,
) -> tuple[tuple[dict[str, object], ...], int]:
    spec = _template_spec(template)
    activation_cost = int(spec["activation_token_cost"])
    query_cost = int(spec["query_token_cost"])
    if token_budget < activation_cost:
        raise ValueError("grammar-composition budget cannot activate template")
    query_cap = (int(token_budget) - activation_cost) // query_cost
    if activation_cost + query_cap * query_cost != int(token_budget):
        raise ValueError("grammar-composition budget must be spent exactly")
    if len(candidates) < query_cap:
        raise ValueError("grammar-composition fold lacks enough candidates")
    schedule: list[dict[str, object]] = []
    for rank, candidate in enumerate(candidates[:query_cap], start=1):
        proposal = {
            "template": str(template),
            "fold_index": int(fold_index),
            "query_rank": rank,
            "formula_id": str(candidate["formula_id"]),
            "symbols": list(candidate["symbols"]),
            "compiled_clauses": [list(clause) for clause in candidate["compiled_clauses"]],
            "activation_token_cost": activation_cost,
            "query_token_cost": query_cost,
        }
        if set(proposal) != GRAMMAR_COMPOSITION_PUBLIC_FIELDS:
            raise AssertionError("grammar-composition schedule violates public schema")
        schedule.append(proposal)
    return tuple(schedule), int(token_budget)


def _nondegeneracy_certificate(
    proposal: Mapping[str, object],
    extents: Mapping[str, int],
) -> dict[str, object]:
    template = str(proposal["template"])
    symbols = tuple(str(value) for value in proposal["symbols"])
    universe = _boolean_universe_mask()
    if template == "exception_implication":
        a, b, c = symbols
        antecedent = int(extents[a]) & (universe ^ int(extents[b]))
        parent_a_exact = gos._clause_is_exact((BOOLEAN_NEGATION_PREFIX + a, c), extents)
        parent_not_b_exact = gos._clause_is_exact((b, c), extents)
        passed = bool(antecedent) and antecedent != int(extents[a]) and not parent_a_exact and not parent_not_b_exact
        return {
            "antecedent_support": antecedent.bit_count(),
            "guard_strictly_reduces_A": antecedent != int(extents[a]),
            "A_implies_C": bool(parent_a_exact),
            "NOT_B_implies_C": bool(parent_not_b_exact),
            "passed": passed,
        }
    if template == "conditional_disjunction":
        a, b, c, d = symbols
        antecedent = int(extents[a]) & int(extents[b])
        c_alone = not bool(antecedent & (universe ^ int(extents[c])))
        d_alone = not bool(antecedent & (universe ^ int(extents[d])))
        passed = bool(antecedent) and not c_alone and not d_alone
        return {
            "antecedent_support": antecedent.bit_count(),
            "C_alone_suffices": c_alone,
            "D_alone_suffices": d_alone,
            "passed": passed,
        }
    if template == "scoped_equivalence":
        a, b, c = symbols
        scope = int(extents[a])
        both_true = bool(scope & int(extents[b]) & int(extents[c]))
        both_false = bool(scope & (universe ^ int(extents[b])) & (universe ^ int(extents[c])))
        passed = bool(scope) and both_true and both_false
        return {
            "scope_support": scope.bit_count(),
            "both_true_observed": both_true,
            "both_false_observed": both_false,
            "passed": passed,
        }
    if template == "scoped_exclusive":
        a, b, c = symbols
        scope = int(extents[a])
        b_only = bool(scope & int(extents[b]) & (universe ^ int(extents[c])))
        c_only = bool(scope & (universe ^ int(extents[b])) & int(extents[c]))
        passed = bool(scope) and b_only and c_only
        return {
            "scope_support": scope.bit_count(),
            "B_only_observed": b_only,
            "C_only_observed": c_only,
            "passed": passed,
        }
    raise KeyError(f"unknown grammar-composition template: {template}")


def verify_composition_schedule(
    schedule: Sequence[Mapping[str, object]],
    extents: Mapping[str, int],
) -> tuple[dict[str, object], ...]:
    verified: list[dict[str, object]] = []
    for proposal in schedule:
        if set(proposal) != GRAMMAR_COMPOSITION_PUBLIC_FIELDS:
            raise ValueError("grammar-composition proposal violates label firewall")
        compiled = tuple(
            tuple(str(value) for value in clause)
            for clause in proposal["compiled_clauses"]
        )
        if compiled != _compile_template(
            str(proposal["template"]), proposal["symbols"]
        ):
            raise ValueError("public grammar composition does not match compiled CNF")
        exact_valid = all(gos._clause_is_exact(clause, extents) for clause in compiled)
        certificate = _nondegeneracy_certificate(proposal, extents)
        compositional = bool(certificate["passed"]) if exact_valid else False
        accepted = bool(exact_valid and compositional)
        minimum: set[tuple[str, ...]] = set()
        if accepted:
            for clause in compiled:
                minimum.update(gos.minimum_exact_subclauses(clause, extents))
        verified.append({
            **proposal,
            "exact_valid": bool(exact_valid),
            "compositional_nondegenerate": compositional,
            "accepted": accepted,
            "nondegeneracy_certificate": certificate,
            "minimum_exact_subclauses": [
                list(clause)
                for clause in sorted(minimum, key=gos._clause_sort_key)
            ],
            "promoted_clause_ids": [],
        })
    return tuple(verified)


def _promote_composition_clauses(
    verified: Sequence[Mapping[str, object]],
    initial_basis: Sequence[Sequence[str]],
) -> tuple[
    tuple[tuple[str, ...], ...],
    tuple[dict[str, object], ...],
    tuple[str, ...],
    tuple[dict[str, object], ...],
]:
    basis = gos.generalized_irredundant_clause_basis(initial_basis)
    initial_ids = {gos._clause_id(clause) for clause in basis}
    promoted: list[dict[str, object]] = []
    ledger: list[dict[str, object]] = []
    for row in verified:
        promoted_ids: list[str] = []
        if bool(row["accepted"]):
            for clause_values in row["minimum_exact_subclauses"]:
                clause = tuple(str(value) for value in clause_values)
                if gos._clause_entailed(clause, basis):
                    continue
                record = {
                    "clause_id": gos._clause_id(clause),
                    "literals": list(clause),
                    "width": len(clause),
                    "negative_literal_count": sum(
                        _is_negative_literal(value) for value in clause
                    ),
                    "source_formula_id": str(row["formula_id"]),
                    "source_template": str(row["template"]),
                    "source_fold_index": int(row["fold_index"]),
                    "source_symbols": list(row["symbols"]),
                }
                basis = gos.generalized_irredundant_clause_basis((*basis, clause))
                promoted.append(record)
                promoted_ids.append(str(record["clause_id"]))
        ledger.append({**row, "promoted_clause_ids": sorted(promoted_ids)})
    final_ids = {gos._clause_id(clause) for clause in basis}
    return (
        basis,
        tuple(promoted),
        tuple(sorted(initial_ids - final_ids)),
        tuple(ledger),
    )


def run_composition_fold(
    candidates: Sequence[Mapping[str, object]],
    template: str,
    fold_index: int,
    extents: Mapping[str, int],
    initial_basis: Sequence[Sequence[str]],
) -> dict[str, object]:
    stt, _vb = gos._boolean_imports()
    schedule, token_cost = build_composition_schedule(
        candidates,
        template,
        fold_index,
        token_budget=GRAMMAR_COMPOSITION_FOLD_BUDGET,
    )
    verified = verify_composition_schedule(schedule, extents)
    final_basis, promoted, removed, ledger = _promote_composition_clauses(
        verified, initial_basis
    )
    initial_count = len(gos.generalized_irredundant_clause_basis(initial_basis))
    accepted = [row for row in ledger if bool(row["accepted"])]
    exact = [row for row in ledger if bool(row["exact_valid"])]
    return {
        "template": str(template),
        "fold_index": int(fold_index),
        "token_budget": GRAMMAR_COMPOSITION_FOLD_BUDGET,
        "public_schedule_sha256": stt.canonical_json_sha256(schedule),
        "public_schedule": list(schedule),
        "verified_ledger": list(ledger),
        "promoted_clauses": list(promoted),
        "basis_removed_clause_ids_after_reminimization": list(removed),
        "final_irredundant_clause_basis": [list(clause) for clause in final_basis],
        "metrics": {
            "query_count": len(schedule),
            "token_cost": int(token_cost),
            "exact_valid_formula_count": len(exact),
            "compositional_accepted_formula_count": len(accepted),
            "promoted_clause_count": len(promoted),
            "initial_clause_basis_count": initial_count,
            "final_clause_basis_count": len(final_basis),
            "net_clause_basis_growth": len(final_basis) - initial_count,
        },
    }


def _run_template_trajectory(
    template: str,
    folds: Sequence[Sequence[Mapping[str, object]]],
    extents: Mapping[str, int],
    initial_basis: Sequence[Sequence[str]],
) -> dict[str, object]:
    basis = gos.generalized_irredundant_clause_basis(initial_basis)
    rows: list[dict[str, object]] = []
    for fold_index in range(GRAMMAR_COMPOSITION_FOLD_COUNT):
        row = run_composition_fold(
            folds[fold_index], template, fold_index, extents, basis
        )
        rows.append(row)
        basis = tuple(
            tuple(str(value) for value in clause)
            for clause in row["final_irredundant_clause_basis"]
        )
    training_growth = sum(
        int(rows[index]["metrics"]["net_clause_basis_growth"])
        for index in GRAMMAR_COMPOSITION_TRAIN_FOLDS
    )
    validation_growth = int(
        rows[GRAMMAR_COMPOSITION_VALIDATION_FOLD]["metrics"]["net_clause_basis_growth"]
    )
    sealed_growth = int(
        rows[GRAMMAR_COMPOSITION_SEALED_FOLD]["metrics"]["net_clause_basis_growth"]
    )
    return {
        "template": str(template),
        "template_specification": _template_spec(template),
        "folds": rows,
        "aggregate": {
            "training_token_cost": 3 * GRAMMAR_COMPOSITION_FOLD_BUDGET,
            "validation_token_cost": GRAMMAR_COMPOSITION_FOLD_BUDGET,
            "sealed_token_cost": GRAMMAR_COMPOSITION_FOLD_BUDGET,
            "total_token_cost": GRAMMAR_COMPOSITION_FOLD_COUNT * GRAMMAR_COMPOSITION_FOLD_BUDGET,
            "training_net_clause_basis_growth": training_growth,
            "validation_net_clause_basis_growth": validation_growth,
            "sealed_net_clause_basis_growth": sealed_growth,
            "cumulative_net_clause_basis_growth": len(basis) - len(
                gos.generalized_irredundant_clause_basis(initial_basis)
            ),
            "final_clause_basis_count": len(basis),
            "total_promoted_clause_count": sum(
                int(row["metrics"]["promoted_clause_count"]) for row in rows
            ),
            "total_compositional_accepted_formula_count": sum(
                int(row["metrics"]["compositional_accepted_formula_count"])
                for row in rows
            ),
        },
        "final_irredundant_clause_basis": [list(clause) for clause in basis],
    }


def _selection_key(trajectory: Mapping[str, object]) -> tuple[object, ...]:
    aggregate = trajectory["aggregate"]
    spec = trajectory["template_specification"]
    return (
        int(aggregate["training_net_clause_basis_growth"]),
        int(aggregate["total_promoted_clause_count"]),
        int(aggregate["total_compositional_accepted_formula_count"]),
        -int(spec["activation_token_cost"]),
        str(trajectory["template"]),
    )


def audit_grammar_composition_result(
    result: Mapping[str, object],
    atoms: Sequence[str],
    extents: Mapping[str, int],
) -> dict[str, object]:
    checks: list[dict[str, object]] = []

    def check(name: str, passed: bool, detail: object = None) -> None:
        checks.append({"name": name, "passed": bool(passed), "detail": detail})

    trajectories = result["template_trajectories"]
    by_template = {str(row["template"]): row for row in trajectories}
    selected = str(result["selected_template"])
    selected_row = by_template[selected]
    expected_training = {
        "exception_implication": 5,
        "conditional_disjunction": 1,
        "scoped_equivalence": 1,
        "scoped_exclusive": 2,
    }
    expected_final = {
        "exception_implication": 68,
        "conditional_disjunction": 62,
        "scoped_equivalence": 62,
        "scoped_exclusive": 63,
    }
    check("operation_count_is_19683", int(result["problem"]["operation_count"]) == 19_683)
    check("old_atom_count_is_43", len(atoms) == 43, len(atoms))
    check("initial_clause_basis_has_61_clauses", len(result["initial_clause_basis"]) == 61)
    check("four_templates_evaluated", len(trajectories) == 4)
    check("five_folds_per_template", all(len(row["folds"]) == 5 for row in trajectories))
    check("all_fold_budgets_equal_300", all(
        int(fold["metrics"]["token_cost"]) == 300
        for row in trajectories for fold in row["folds"]
    ))
    check("training_growth_vector_exact", {
        name: int(row["aggregate"]["training_net_clause_basis_growth"])
        for name, row in by_template.items()
    } == expected_training)
    check("exception_template_selected", selected == "exception_implication", selected)
    check("selection_uses_training_folds_only", not bool(
        result["selection_certificate"]["selection_uses_validation_or_sealed_labels"]
    ))
    check("validation_growth_is_zero_for_all_templates", all(
        int(row["aggregate"]["validation_net_clause_basis_growth"]) == 0
        for row in trajectories
    ))
    check("selected_sealed_growth_is_two", int(
        selected_row["aggregate"]["sealed_net_clause_basis_growth"]
    ) == 2)
    check("unselected_sealed_growth_is_zero", all(
        int(row["aggregate"]["sealed_net_clause_basis_growth"]) == 0
        for row in trajectories if str(row["template"]) != selected
    ))
    check("final_basis_vector_exact", {
        name: int(row["aggregate"]["final_clause_basis_count"])
        for name, row in by_template.items()
    } == expected_final)
    check("selected_cumulative_growth_is_seven", int(
        selected_row["aggregate"]["cumulative_net_clause_basis_growth"]
    ) == 7)
    check("selected_advantage_is_five", int(
        result["gain"]["selected_advantage_over_best_unselected"]
    ) == 5)
    check("selected_final_basis_is_irredundant", gos.generalized_irredundant_clause_basis(
        selected_row["final_irredundant_clause_basis"]
    ) == tuple(tuple(clause) for clause in selected_row["final_irredundant_clause_basis"]))
    check("selected_final_basis_is_exact", all(
        gos._clause_is_exact(clause, extents)
        for clause in selected_row["final_irredundant_clause_basis"]
    ))
    check("public_schedules_hide_verifier_fields", all(
        set(proposal).isdisjoint(GRAMMAR_COMPOSITION_VERIFIER_ONLY_FIELDS)
        for row in trajectories for fold in row["folds"]
        for proposal in fold["public_schedule"]
    ))
    check("all_accepted_formulas_are_exact_and_compositional", all(
        bool(verified["exact_valid"]) and bool(verified["compositional_nondegenerate"])
        for row in trajectories for fold in row["folds"]
        for verified in fold["verified_ledger"] if bool(verified["accepted"])
    ))
    check("candidate_fold_counts_match_certificate", all(
        len(result["candidate_stream_certificate"][name]["fold_candidate_counts"]) == 5
        for name in by_template
    ))
    passed = all(bool(row["passed"]) for row in checks)
    return {
        "check_count": len(checks),
        "checks": checks,
        "passed": passed,
    }


def build_grammar_composition_result(source_dir: Path) -> dict[str, object]:
    stt, vb = gos._boolean_imports()
    v380, upstream_audit = _load_exact_v380(source_dir)
    world = vb.load_exact_world(source_dir)
    atoms = tuple(str(value) for value in world["canonical_atoms"])
    extents = world["extents"]
    initial_basis = _initial_clause_basis(v380)

    candidate_folds: dict[str, tuple[tuple[dict[str, object], ...], ...]] = {}
    candidate_certificate: dict[str, object] = {}
    trajectories: list[dict[str, object]] = []
    for spec in GRAMMAR_COMPOSITION_MENU:
        template = str(spec["template"])
        folds = build_composition_candidate_folds(template, atoms, initial_basis)
        candidate_folds[template] = folds
        candidate_certificate[template] = {
            "syntactically_unique_stream_size": GRAMMAR_COMPOSITION_STREAM_SIZE,
            "fold_candidate_counts": [len(fold) for fold in folds],
            "fold_candidate_ids_sha256": [
                stt.canonical_json_sha256(tuple(
                    str(row["formula_id"]) for row in fold
                ))
                for fold in folds
            ],
            "candidate_labels_used_during_stream_construction": False,
            "current_memory_entailment_used_only_to_remove_already_settled_formulas": True,
        }
        trajectories.append(_run_template_trajectory(
            template, folds, extents, initial_basis
        ))

    selected_row = max(trajectories, key=_selection_key)
    selected = str(selected_row["template"])
    best_unselected = max(
        int(row["aggregate"]["cumulative_net_clause_basis_growth"])
        for row in trajectories if str(row["template"]) != selected
    )
    result: dict[str, object] = {
        "version": GRAMMAR_COMPOSITION_VERSION,
        "schema_version": GRAMMAR_COMPOSITION_SCHEMA_VERSION,
        "title": "Prospective Grammar Composition and Exception-Template Synthesis",
        "protocol": {
            "starting_memory": "the exact 61-clause generalized propositional basis certified by v3.8.0",
            "human_supplied_template_menu": [dict(row) for row in GRAMMAR_COMPOSITION_MENU],
            "candidate_stream": "16,000 deterministic syntactically unique symbol tuples per template generated by a SHA-256 counter stream; truth labels are unavailable during generation",
            "partition": "candidate identities are assigned by SHA-256 to three training folds, one post-selection validation fold, and one final sealed fold",
            "fold_token_budget_per_template": GRAMMAR_COMPOSITION_FOLD_BUDGET,
            "selection_rule": "after folds 0-2 only, maximize cumulative irredundant clause-basis growth, then promoted clauses, accepted compositional formulas, and lower activation cost",
            "validation_rule": "fold 3 is evaluated only after the template is frozen and cannot change selection",
            "sealed_rule": "fold 4 remains untouched until both selection and validation are complete",
            "composition_test": "accepted formulas must be exact and must require their declared composition rather than collapse to a simpler parent formula",
            "normalization": "compile to CNF, extract minimum-width exact subclauses, reject propositionally entailed clauses, and deterministically re-minimize memory after every promotion",
            "authority": "only exhaustive truth over all 19,683 operations and exact DPLL entailment may change theorem memory",
        },
        "problem": {
            "operation_count": atlas.OPERATION_COUNT,
            "old_atom_count": len(atoms),
            "initial_clause_basis_count": len(initial_basis),
            "template_count": len(GRAMMAR_COMPOSITION_MENU),
            "fold_count": GRAMMAR_COMPOSITION_FOLD_COUNT,
            "candidate_stream_size_per_template": GRAMMAR_COMPOSITION_STREAM_SIZE,
        },
        "upstream_v380_audit": upstream_audit,
        "initial_clause_basis": [list(clause) for clause in initial_basis],
        "candidate_stream_certificate": candidate_certificate,
        "template_trajectories": trajectories,
        "selection_certificate": {
            "selected_template": selected,
            "selection_key": list(_selection_key(selected_row)),
            "training_fold_indices": list(GRAMMAR_COMPOSITION_TRAIN_FOLDS),
            "validation_fold_index": GRAMMAR_COMPOSITION_VALIDATION_FOLD,
            "sealed_fold_index": GRAMMAR_COMPOSITION_SEALED_FOLD,
            "selection_uses_validation_or_sealed_labels": False,
            "selected_training_growth": selected_row["aggregate"]["training_net_clause_basis_growth"],
        },
        "selected_template": selected,
        "selected_template_trajectory": selected_row,
        "gain": {
            "selected_training_clause_basis_growth": selected_row["aggregate"]["training_net_clause_basis_growth"],
            "selected_validation_clause_basis_growth": selected_row["aggregate"]["validation_net_clause_basis_growth"],
            "selected_sealed_clause_basis_growth": selected_row["aggregate"]["sealed_net_clause_basis_growth"],
            "selected_cumulative_clause_basis_growth": selected_row["aggregate"]["cumulative_net_clause_basis_growth"],
            "selected_final_clause_basis_count": selected_row["aggregate"]["final_clause_basis_count"],
            "best_unselected_cumulative_clause_basis_growth": best_unselected,
            "selected_advantage_over_best_unselected": int(
                selected_row["aggregate"]["cumulative_net_clause_basis_growth"]
            ) - best_unselected,
        },
        "authority": "the learner chooses a short formula composition from a declared menu; exact finite truth and exact propositional novelty alone promote clauses",
        "claim_boundary": {
            "computed": (
                "Four human-supplied short formula templates receive three matched 300-token training folds. "
                "The exception implication (A AND NOT B) -> C is selected after adding five irredundant clauses, versus two or fewer for every competitor. "
                "Selection is frozen before a validation fold and a sealed fold. Validation adds no clause for any template; the selected exception template then adds two further irredundant clauses on the sealed fold, reaching a 68-clause basis from the v3.8.0 starting basis of 61."
            ),
            "not_claimed": (
                "unconstrained syntax invention, invention of the four template families, transfer beyond the complete order-three atlas, quantified or higher-order reasoning, autonomous verifier modification, or general mathematical intelligence."
            ),
        },
        "source_sha256": {
            name: stt.file_sha256(source_dir / name)
            for name in (
                gos.GRAMMAR_OPERATOR_RESULT_FILENAME,
                "RESULT_AUTONOMOUS_BOOLEAN_THEORY_GROWTH.json",
                "RESULT_RECURSIVE_THEORY_GROWTH.json",
                "RESULT_PROSPECTIVE_VOCABULARY_TRANSFER.json",
                "RESULT_CERTIFIED_VOCABULARY_BIRTH.json",
                "RESULT_CERTIFIED_IRREDUNDANT_THEORY_BASIS.json",
                "RESULT_THEOREM_MEMORY.json",
                "atlas.py",
                "theory_memory.py",
                "self_training_math_ai.py",
                "vocabulary_birth.py",
                "sparse_theorem_transfer.py",
                "counterfactual_memory.py",
                "grammar_operator_selection.py",
                "grammar_composition.py",
            )
        },
    }
    result["audit"] = audit_grammar_composition_result(result, atoms, extents)
    result["identity_sha256"] = stt.canonical_json_sha256(result)
    if not result["audit"]["passed"]:
        failed = [
            row["name"] for row in result["audit"]["checks"]
            if not row["passed"]
        ]
        raise AssertionError("grammar-composition audit failed: " + ", ".join(failed))
    return result


def write_grammar_composition_result(
    source_dir: Path,
    output_path: Path,
) -> dict[str, object]:
    result = build_grammar_composition_result(source_dir)
    write_json(output_path, result)
    return result


def audit_frozen_grammar_composition(
    source_dir: Path,
    result_path: Path,
) -> dict[str, object]:
    frozen = read_json(result_path)
    rebuilt = build_grammar_composition_result(source_dir)
    if not isinstance(frozen, Mapping):
        raise TypeError("invalid frozen v3.9.0 result")
    return {
        "version": GRAMMAR_COMPOSITION_VERSION,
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
    build_parser = sub.add_parser(
        "grammar-composition",
        help="run the v3.9.0 prospective grammar-composition tournament",
    )
    build_parser.add_argument("--source-dir", type=Path, default=Path("."))
    build_parser.add_argument(
        "--output",
        type=Path,
        default=Path(GRAMMAR_COMPOSITION_RESULT_FILENAME),
    )
    audit_parser = sub.add_parser(
        "audit-grammar-composition",
        help="rebuild and compare the frozen v3.9.0 result",
    )
    audit_parser.add_argument("--source-dir", type=Path, default=Path("."))
    audit_parser.add_argument(
        "--result",
        type=Path,
        default=Path(GRAMMAR_COMPOSITION_RESULT_FILENAME),
    )
    args = parser.parse_args()
    if args.command == "grammar-composition":
        result = write_grammar_composition_result(args.source_dir, args.output)
        report = {
            "result": str(args.output),
            "selected_template": result["selected_template"],
            "training_clause_growth": result["gain"]["selected_training_clause_basis_growth"],
            "sealed_clause_growth": result["gain"]["selected_sealed_clause_basis_growth"],
            "final_clause_basis_count": result["gain"]["selected_final_clause_basis_count"],
            "passed": result["audit"]["passed"],
        }
    else:
        report = audit_frozen_grammar_composition(args.source_dir, args.result)
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0 if report["passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
