"""Prospective grammar-operator selection for theory-preserving ontogenesis v3.8.0.

The learner receives a human-declared menu of consequent operators, evaluates
each under an exact matched training budget, freezes the winning operator, and
then tests it on an operator-sealed frontier.  Exhaustive finite verification
and exact propositional entailment remain the only theorem authority.
"""
from __future__ import annotations

import argparse
import json
from itertools import combinations
from pathlib import Path
from typing import Mapping, Sequence

import atlas
from counterfactual_memory import (
    BOOLEAN_GROWTH_RESULT_FILENAME,
    BOOLEAN_GROWTH_VERSION,
    BOOLEAN_NEGATION_PREFIX,
    _boolean_imports,
    _boolean_universe_mask,
    _canonical_signed_literals,
    _dpll_satisfiable,
    _is_negative_literal,
    _literal_atom,
    _literal_complement,
    _literal_extent,
    _rule_clause,
    _signed_extent,
    build_boolean_growth_result,
    read_json,
    write_json,
)

__version__ = "3.8.0"

# ---------------------------------------------------------------------------
# v3.8.0: prospective grammar-operator selection and generalized clause memory
# ---------------------------------------------------------------------------

GRAMMAR_OPERATOR_VERSION = "3.8.0"
GRAMMAR_OPERATOR_SCHEMA_VERSION = 1
GRAMMAR_OPERATOR_RESULT_FILENAME = "RESULT_AUTONOMOUS_GRAMMAR_OPERATOR_SELECTION.json"
GRAMMAR_OPERATOR_TRAIN_BUDGET = 500
GRAMMAR_OPERATOR_TEST_BUDGET = 260

GRAMMAR_OPERATOR_MENU: tuple[dict[str, object], ...] = (
    {
        "operator": "negative_consequent",
        "activation_token_cost": 4,
        "query_token_cost": 4,
        "formula": "P -> NOT R",
        "compiled_clause_count": 1,
    },
    {
        "operator": "disjunctive_consequent",
        "activation_token_cost": 8,
        "query_token_cost": 4,
        "formula": "P -> (Q OR R)",
        "compiled_clause_count": 1,
    },
    {
        "operator": "exclusive_or_consequent",
        "activation_token_cost": 10,
        "query_token_cost": 5,
        "formula": "P -> (Q XOR R)",
        "compiled_clause_count": 2,
    },
    {
        "operator": "biconditional_consequent",
        "activation_token_cost": 10,
        "query_token_cost": 5,
        "formula": "P -> (Q IFF R)",
        "compiled_clause_count": 2,
    },
)

GRAMMAR_OPERATOR_PUBLIC_FIELDS = frozenset({
    "operator",
    "phase",
    "query_rank",
    "formula_id",
    "source_query_id",
    "source_literals",
    "target",
    "repair_literal",
    "compiled_clauses",
    "prior_counterexample_operation_code",
    "prior_counterexample_table",
    "counterexample_compatibility",
    "activation_token_cost",
    "query_token_cost",
})
GRAMMAR_OPERATOR_VERIFIER_ONLY_FIELDS = frozenset({
    "exact_valid",
    "nondegenerate",
    "accepted",
    "minimum_exact_subclauses",
    "promoted_clause_ids",
})


def _operator_spec(operator: str) -> dict[str, object]:
    for row in GRAMMAR_OPERATOR_MENU:
        if str(row["operator"]) == str(operator):
            return dict(row)
    raise KeyError(f"unknown grammar operator: {operator}")


def _canonical_clause(literals: Sequence[str]) -> tuple[str, ...] | None:
    values = tuple(sorted(set(str(value) for value in literals)))
    for value in values:
        if _literal_complement(value) in values:
            return None
    return values


def _clause_id(clause: Sequence[str]) -> str:
    stt, _vb = _boolean_imports()
    canonical = _canonical_clause(clause)
    if canonical is None:
        raise ValueError("tautological clause has no theorem-memory identity")
    return stt.stable_id("generalized_clause", {"literals": list(canonical)})


def _clause_extent(clause: Sequence[str], extents: Mapping[str, int]) -> int:
    canonical = _canonical_clause(clause)
    if canonical is None:
        return _boolean_universe_mask()
    extent = 0
    for literal in canonical:
        extent |= _literal_extent(literal, extents)
    return extent


def _clause_is_exact(clause: Sequence[str], extents: Mapping[str, int]) -> bool:
    return _clause_extent(clause, extents) == _boolean_universe_mask()


def _clause_pairs(clause: Sequence[str]) -> tuple[tuple[str, bool], ...]:
    canonical = _canonical_clause(clause)
    if canonical is None:
        raise ValueError("tautological clauses are omitted from CNF memory")
    return tuple(
        (_literal_atom(literal), not _is_negative_literal(literal))
        for literal in canonical
    )


def _pair_clause_to_literals(
    clause: Sequence[tuple[str, bool]],
) -> tuple[str, ...]:
    return tuple(sorted(
        str(atom) if bool(polarity) else BOOLEAN_NEGATION_PREFIX + str(atom)
        for atom, polarity in clause
    ))


def _clause_entailed(
    clause: Sequence[str],
    memory_clauses: Sequence[Sequence[str]],
) -> bool:
    canonical = _canonical_clause(clause)
    if canonical is None:
        return True
    clauses = [_clause_pairs(row) for row in memory_clauses]
    # Refute the candidate clause: every positive literal is false and every
    # negative literal is false, hence its underlying atom is true.
    for literal in canonical:
        clauses.append(((_literal_atom(literal), _is_negative_literal(literal)),))
    return not _dpll_satisfiable(tuple(clauses))


def _clause_sort_key(clause: Sequence[str]) -> tuple[object, ...]:
    canonical = tuple(str(value) for value in clause)
    return (
        len(canonical),
        sum(_is_negative_literal(value) for value in canonical),
        canonical,
        _clause_id(canonical),
    )


def generalized_irredundant_clause_basis(
    clauses: Sequence[Sequence[str]],
) -> tuple[tuple[str, ...], ...]:
    unique = {
        _clause_id(clause): tuple(_canonical_clause(clause) or ())
        for clause in clauses
        if _canonical_clause(clause) is not None
    }
    active = sorted(unique.values(), key=_clause_sort_key)
    index = 0
    while index < len(active):
        candidate = active.pop(index)
        if _clause_entailed(candidate, active):
            continue
        active.insert(index, candidate)
        index += 1
    return tuple(active)


def minimum_exact_subclauses(
    clause: Sequence[str],
    extents: Mapping[str, int],
) -> tuple[tuple[str, ...], ...]:
    canonical = _canonical_clause(clause)
    if canonical is None:
        return ()
    minimal: list[tuple[str, ...]] = []
    for width in range(1, len(canonical) + 1):
        for candidate in combinations(canonical, width):
            if not _clause_is_exact(candidate, extents):
                continue
            if not any(set(prior).issubset(candidate) for prior in minimal):
                minimal.append(tuple(candidate))
        if minimal:
            break
    return tuple(minimal)


def _v370_clause_basis(v370: Mapping[str, object]) -> tuple[tuple[str, ...], ...]:
    clauses: list[tuple[str, ...]] = []
    for rule in v370["counterexample_guided_policy"]["final_irredundant_memory_basis"]:
        clause = _rule_clause(rule)
        if clause is not None:
            clauses.append(_pair_clause_to_literals(clause))
    return generalized_irredundant_clause_basis(clauses)


def _load_exact_v370(source_dir: Path) -> tuple[dict[str, object], dict[str, object]]:
    frozen_path = source_dir / BOOLEAN_GROWTH_RESULT_FILENAME
    frozen = read_json(frozen_path)
    if not isinstance(frozen, Mapping):
        raise TypeError("invalid frozen v3.7.0 result")
    rebuilt = build_boolean_growth_result(source_dir)
    exact = dict(frozen) == rebuilt
    audit = {
        "version": BOOLEAN_GROWTH_VERSION,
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
        raise ValueError("v3.7.0 fail-closed audit rejected grammar-operator input")
    return dict(frozen), audit


def _operator_frontier(
    v370: Mapping[str, object],
    cycle_index: int,
) -> tuple[dict[str, object], ...]:
    cycles = v370["counterexample_guided_policy"]["cycles"]
    if cycle_index < 1 or cycle_index > len(cycles):
        raise ValueError("grammar-operator frontier cycle is unavailable")
    frontier: list[dict[str, object]] = []
    for row in cycles[cycle_index - 1]["verified_ledger"]:
        if bool(row["valid"]):
            continue
        frontier.append({
            "source_query_id": str(row["source_query_id"]),
            "source_literals": list(_canonical_signed_literals(row["signed_literals"])),
            "target": str(row["target"]),
            "counterexample_operation_code": int(row["counterexample_operation_code"]),
            "counterexample_table": row["counterexample_table"],
        })
    frontier.sort(key=lambda row: (
        str(row["source_query_id"]),
        str(row["target"]),
        tuple(str(value) for value in row["source_literals"]),
    ))
    return tuple(frontier)


def _compile_operator_formula(
    source_literals: Sequence[str],
    target: str,
    repair_literal: str,
    operator: str,
) -> tuple[tuple[str, ...], ...] | None:
    antecedent_complements = [
        _literal_complement(value)
        for value in _canonical_signed_literals(source_literals)
    ]
    target = str(target)
    repair_literal = str(repair_literal)
    if operator == "negative_consequent":
        candidates = (antecedent_complements + [repair_literal],)
    elif operator == "disjunctive_consequent":
        candidates = (antecedent_complements + [target, repair_literal],)
    elif operator == "exclusive_or_consequent":
        candidates = (
            antecedent_complements + [target, repair_literal],
            antecedent_complements + [
                _literal_complement(target),
                _literal_complement(repair_literal),
            ],
        )
    elif operator == "biconditional_consequent":
        candidates = (
            antecedent_complements + [
                _literal_complement(target),
                repair_literal,
            ],
            antecedent_complements + [
                target,
                _literal_complement(repair_literal),
            ],
        )
    else:
        raise KeyError(f"unknown grammar operator: {operator}")
    clauses = tuple(_canonical_clause(candidate) for candidate in candidates)
    if any(clause is None for clause in clauses):
        return None
    return tuple(clause for clause in clauses if clause is not None)


def _operator_repair_literals(
    source: Mapping[str, object],
    operator: str,
    atoms: Sequence[str],
    extents: Mapping[str, int],
) -> tuple[str, ...]:
    operation_code = int(source["counterexample_operation_code"])
    target = str(source["target"])
    source_literals = set(str(value) for value in source["source_literals"])
    options: set[str] = set()
    for atom in sorted(str(value) for value in atoms):
        if atom == target:
            continue
        holds = bool((int(extents[atom]) >> operation_code) & 1)
        if operator == "negative_consequent":
            if holds:
                continue
            repair_literal = BOOLEAN_NEGATION_PREFIX + atom
        elif operator in ("disjunctive_consequent", "exclusive_or_consequent"):
            repair_literal = atom if holds else BOOLEAN_NEGATION_PREFIX + atom
        elif operator == "biconditional_consequent":
            repair_literal = BOOLEAN_NEGATION_PREFIX + atom if holds else atom
        else:
            raise KeyError(f"unknown grammar operator: {operator}")
        if repair_literal in source_literals:
            continue
        clauses = _compile_operator_formula(
            source["source_literals"],
            target,
            repair_literal,
            operator,
        )
        if clauses is None:
            continue
        options.add(repair_literal)
    return tuple(sorted(options))


def build_grammar_operator_schedule(
    frontier: Sequence[Mapping[str, object]],
    operator: str,
    atoms: Sequence[str],
    extents: Mapping[str, int],
    *,
    phase: str,
    token_budget: int,
) -> tuple[tuple[dict[str, object], ...], int]:
    stt, _vb = _boolean_imports()
    spec = _operator_spec(operator)
    activation_cost = int(spec["activation_token_cost"])
    query_cost = int(spec["query_token_cost"])
    if token_budget < activation_cost:
        raise ValueError("grammar-operator budget cannot activate the operator")
    query_cap = (int(token_budget) - activation_cost) // query_cost
    if activation_cost + query_cap * query_cost != int(token_budget):
        raise ValueError("grammar-operator budget must be spent exactly")

    queues: list[tuple[Mapping[str, object], tuple[str, ...]]] = []
    for source in sorted(frontier, key=lambda row: (
        str(row["source_query_id"]),
        str(row["target"]),
        tuple(str(value) for value in row["source_literals"]),
    )):
        queues.append((source, _operator_repair_literals(
            source, operator, atoms, extents
        )))

    proposals: list[dict[str, object]] = []
    level = 0
    while len(proposals) < query_cap:
        added = False
        for source, options in queues:
            if level >= len(options):
                continue
            repair_literal = str(options[level])
            compiled = _compile_operator_formula(
                source["source_literals"],
                str(source["target"]),
                repair_literal,
                operator,
            )
            if compiled is None:
                raise AssertionError("scheduled grammar formula became tautological")
            formula_id = stt.stable_id("grammar_operator_formula", {
                "operator": operator,
                "source_literals": list(source["source_literals"]),
                "target": str(source["target"]),
                "repair_literal": repair_literal,
            })
            proposal = {
                "operator": str(operator),
                "phase": str(phase),
                "query_rank": len(proposals) + 1,
                "formula_id": formula_id,
                "source_query_id": str(source["source_query_id"]),
                "source_literals": list(source["source_literals"]),
                "target": str(source["target"]),
                "repair_literal": repair_literal,
                "compiled_clauses": [list(clause) for clause in compiled],
                "prior_counterexample_operation_code": int(source["counterexample_operation_code"]),
                "prior_counterexample_table": source["counterexample_table"],
                "counterexample_compatibility": True,
                "activation_token_cost": activation_cost,
                "query_token_cost": query_cost,
            }
            if set(proposal) != GRAMMAR_OPERATOR_PUBLIC_FIELDS:
                raise AssertionError("grammar-operator schedule violates its public schema")
            proposals.append(proposal)
            added = True
            if len(proposals) >= query_cap:
                break
        if not added:
            break
        level += 1
    if len(proposals) != query_cap:
        raise ValueError("grammar operator lacks enough canonical proposals for its exact budget")
    return tuple(proposals), int(token_budget)


def _operator_formula_nondegenerate(
    proposal: Mapping[str, object],
    extents: Mapping[str, int],
) -> bool:
    operator = str(proposal["operator"])
    source_extent = _signed_extent(proposal["source_literals"], extents)
    target_extent = int(extents[str(proposal["target"])])
    repair_extent = _literal_extent(str(proposal["repair_literal"]), extents)
    universe = _boolean_universe_mask()
    if operator == "negative_consequent":
        return True
    if operator == "disjunctive_consequent":
        return bool(source_extent & (universe ^ target_extent)) and bool(
            source_extent & (universe ^ repair_extent)
        )
    if operator == "exclusive_or_consequent":
        return bool(source_extent & target_extent & (universe ^ repair_extent)) and bool(
            source_extent & (universe ^ target_extent) & repair_extent
        )
    if operator == "biconditional_consequent":
        return bool(source_extent & target_extent & repair_extent) and bool(
            source_extent & (universe ^ target_extent) & (universe ^ repair_extent)
        )
    raise KeyError(f"unknown grammar operator: {operator}")


def verify_grammar_operator_schedule(
    schedule: Sequence[Mapping[str, object]],
    extents: Mapping[str, int],
) -> tuple[dict[str, object], ...]:
    verified: list[dict[str, object]] = []
    for proposal in schedule:
        if set(proposal) != GRAMMAR_OPERATOR_PUBLIC_FIELDS:
            raise ValueError("grammar-operator proposal violates the label firewall")
        compiled = tuple(
            tuple(str(value) for value in clause)
            for clause in proposal["compiled_clauses"]
        )
        recomputed = _compile_operator_formula(
            proposal["source_literals"],
            str(proposal["target"]),
            str(proposal["repair_literal"]),
            str(proposal["operator"]),
        )
        if recomputed != compiled:
            raise ValueError("public grammar formula does not match its compiled clauses")
        exact_valid = all(_clause_is_exact(clause, extents) for clause in compiled)
        nondegenerate = _operator_formula_nondegenerate(proposal, extents) if exact_valid else False
        accepted = bool(exact_valid and nondegenerate)
        minimal: set[tuple[str, ...]] = set()
        if accepted:
            for clause in compiled:
                minimal.update(minimum_exact_subclauses(clause, extents))
        verified.append({
            **proposal,
            "exact_valid": bool(exact_valid),
            "nondegenerate": bool(nondegenerate),
            "accepted": accepted,
            "minimum_exact_subclauses": [
                list(clause) for clause in sorted(minimal, key=_clause_sort_key)
            ],
            "promoted_clause_ids": [],
        })
    return tuple(verified)


def _promote_generalized_clauses(
    verified: Sequence[Mapping[str, object]],
    initial_basis: Sequence[Sequence[str]],
) -> tuple[
    tuple[tuple[str, ...], ...],
    tuple[dict[str, object], ...],
    tuple[str, ...],
    tuple[dict[str, object], ...],
]:
    basis = generalized_irredundant_clause_basis(initial_basis)
    initial_ids = {_clause_id(clause) for clause in basis}
    promoted: list[dict[str, object]] = []
    ledger: list[dict[str, object]] = []
    for row in verified:
        promoted_ids: list[str] = []
        if bool(row["accepted"]):
            for clause_values in row["minimum_exact_subclauses"]:
                clause = tuple(str(value) for value in clause_values)
                if _clause_entailed(clause, basis):
                    continue
                clause_record = {
                    "clause_id": _clause_id(clause),
                    "literals": list(clause),
                    "width": len(clause),
                    "negative_literal_count": sum(
                        _is_negative_literal(value) for value in clause
                    ),
                    "source_formula_id": str(row["formula_id"]),
                    "source_operator": str(row["operator"]),
                    "source_phase": str(row["phase"]),
                }
                basis = generalized_irredundant_clause_basis((*basis, clause))
                promoted.append(clause_record)
                promoted_ids.append(str(clause_record["clause_id"]))
        ledger.append({**row, "promoted_clause_ids": sorted(promoted_ids)})
    final_ids = {_clause_id(clause) for clause in basis}
    removed = tuple(sorted(initial_ids - final_ids))
    return basis, tuple(promoted), removed, tuple(ledger)


def run_grammar_operator(
    frontier: Sequence[Mapping[str, object]],
    operator: str,
    atoms: Sequence[str],
    extents: Mapping[str, int],
    initial_basis: Sequence[Sequence[str]],
    *,
    phase: str,
    token_budget: int,
) -> dict[str, object]:
    stt, _vb = _boolean_imports()
    schedule, token_cost = build_grammar_operator_schedule(
        frontier,
        operator,
        atoms,
        extents,
        phase=phase,
        token_budget=token_budget,
    )
    verified = verify_grammar_operator_schedule(schedule, extents)
    final_basis, promoted, removed, ledger = _promote_generalized_clauses(
        verified, initial_basis
    )
    accepted = [row for row in ledger if bool(row["accepted"])]
    exact_valid = [row for row in ledger if bool(row["exact_valid"])]
    initial_count = len(generalized_irredundant_clause_basis(initial_basis))
    return {
        "operator": str(operator),
        "operator_specification": _operator_spec(operator),
        "phase": str(phase),
        "token_budget": int(token_budget),
        "public_schedule_sha256": stt.canonical_json_sha256(schedule),
        "public_schedule": list(schedule),
        "verified_ledger": list(ledger),
        "promoted_clauses": list(promoted),
        "basis_removed_clause_ids_after_reminimization": list(removed),
        "final_irredundant_clause_basis": [list(clause) for clause in final_basis],
        "metrics": {
            "query_count": len(schedule),
            "token_cost": int(token_cost),
            "exact_valid_formula_count": len(exact_valid),
            "nondegenerate_accepted_formula_count": len(accepted),
            "promoted_clause_count": len(promoted),
            "initial_clause_basis_count": initial_count,
            "final_clause_basis_count": len(final_basis),
            "net_clause_basis_growth": len(final_basis) - initial_count,
            "accepted_formulas_per_100_tokens": (
                100.0 * len(accepted) / token_cost if token_cost else 0.0
            ),
            "promoted_clauses_per_100_tokens": (
                100.0 * len(promoted) / token_cost if token_cost else 0.0
            ),
        },
    }


def _grammar_operator_selection_key(
    result: Mapping[str, object],
) -> tuple[object, ...]:
    metrics = result["metrics"]
    spec = result["operator_specification"]
    # Every tournament contestant has exactly the same token budget.  The
    # lexicographic score is therefore an exact per-budget selection rule.
    return (
        int(metrics["net_clause_basis_growth"]),
        int(metrics["promoted_clause_count"]),
        int(metrics["nondegenerate_accepted_formula_count"]),
        -int(spec["activation_token_cost"]),
        str(result["operator"]),
    )


def audit_grammar_operator_result(
    result: Mapping[str, object],
    v370: Mapping[str, object],
    atoms: Sequence[str],
    extents: Mapping[str, int],
) -> dict[str, object]:
    stt, _vb = _boolean_imports()
    checks: list[dict[str, object]] = []

    def check(name: str, passed: bool, detail: object = None) -> None:
        checks.append({"name": name, "passed": bool(passed), "detail": detail})

    base = _v370_clause_basis(v370)
    train_frontier = _operator_frontier(v370, 1)
    test_frontier = _operator_frontier(v370, 2)
    training = tuple(
        run_grammar_operator(
            train_frontier,
            str(spec["operator"]),
            atoms,
            extents,
            base,
            phase="operator_training",
            token_budget=GRAMMAR_OPERATOR_TRAIN_BUDGET,
        )
        for spec in GRAMMAR_OPERATOR_MENU
    )
    selected = max(training, key=_grammar_operator_selection_key)
    selected_operator = str(selected["operator"])
    transfer = tuple(
        run_grammar_operator(
            test_frontier,
            str(spec["operator"]),
            atoms,
            extents,
            tuple(tuple(clause) for clause in next(
                row for row in training
                if str(row["operator"]) == str(spec["operator"])
            )["final_irredundant_clause_basis"]),
            phase="sealed_operator_transfer",
            token_budget=GRAMMAR_OPERATOR_TEST_BUDGET,
        )
        for spec in GRAMMAR_OPERATOR_MENU
    )
    selected_transfer = next(
        row for row in transfer if str(row["operator"]) == selected_operator
    )

    check("base_v370_clause_basis_has_48_clauses", len(base) == 48, len(base))
    check("training_frontier_has_47_failures", len(train_frontier) == 47, len(train_frontier))
    check("sealed_frontier_has_21_failures", len(test_frontier) == 21, len(test_frontier))
    check("training_tournament_exact", list(training) == result["operator_training_tournament"])
    check("selected_operator_exact", selected_operator == result["selected_operator"])
    check("selected_operator_is_negative_consequent", selected_operator == "negative_consequent")
    check("sealed_transfer_exact", list(transfer) == result["sealed_transfer_evaluation"])
    check("selected_transfer_exact", selected_transfer == result["selected_operator_transfer"])
    check("all_training_budgets_equal_500", all(
        row["metrics"]["token_cost"] == GRAMMAR_OPERATOR_TRAIN_BUDGET
        for row in training
    ))
    check("all_transfer_budgets_equal_260", all(
        row["metrics"]["token_cost"] == GRAMMAR_OPERATOR_TEST_BUDGET
        for row in transfer
    ))
    check("selected_training_net_growth_is_9", selected["metrics"]["net_clause_basis_growth"] == 9)
    check("selected_transfer_incremental_growth_is_4", selected_transfer["metrics"]["net_clause_basis_growth"] == 4)
    check("selected_cumulative_basis_has_61_clauses", selected_transfer["metrics"]["final_clause_basis_count"] == 61)
    check("best_unselected_cumulative_growth_is_1", max(
        row["metrics"]["final_clause_basis_count"] - len(base)
        for row in transfer if str(row["operator"]) != selected_operator
    ) == 1)
    check("selected_sealed_schedule_frozen", selected_transfer["public_schedule_sha256"] == stt.canonical_json_sha256(selected_transfer["public_schedule"]))
    check("public_schedules_hide_verifier_fields", all(
        set(proposal).isdisjoint(GRAMMAR_OPERATOR_VERIFIER_ONLY_FIELDS)
        for phase_rows in (training, transfer)
        for operator_row in phase_rows
        for proposal in operator_row["public_schedule"]
    ))
    check("all_promoted_clauses_exact", all(
        _clause_is_exact(clause["literals"], extents)
        for phase_rows in (training, transfer)
        for operator_row in phase_rows
        for clause in operator_row["promoted_clauses"]
    ))
    check("selected_final_basis_irredundant", tuple(
        tuple(clause) for clause in selected_transfer["final_irredundant_clause_basis"]
    ) == generalized_irredundant_clause_basis(
        tuple(tuple(clause) for clause in selected_transfer["final_irredundant_clause_basis"])
    ))
    return {
        "version": GRAMMAR_OPERATOR_VERSION,
        "check_count": len(checks),
        "passed_count": sum(bool(row["passed"]) for row in checks),
        "passed": all(bool(row["passed"]) for row in checks),
        "checks": checks,
    }


def build_grammar_operator_result(source_dir: Path) -> dict[str, object]:
    stt, vb = _boolean_imports()
    v370, upstream_audit = _load_exact_v370(source_dir)
    world = vb.load_exact_world(source_dir)
    atoms = tuple(str(value) for value in world["canonical_atoms"])
    extents = world["extents"]
    base = _v370_clause_basis(v370)
    train_frontier = _operator_frontier(v370, 1)
    test_frontier = _operator_frontier(v370, 2)

    training = tuple(
        run_grammar_operator(
            train_frontier,
            str(spec["operator"]),
            atoms,
            extents,
            base,
            phase="operator_training",
            token_budget=GRAMMAR_OPERATOR_TRAIN_BUDGET,
        )
        for spec in GRAMMAR_OPERATOR_MENU
    )
    selected = max(training, key=_grammar_operator_selection_key)
    selected_operator = str(selected["operator"])

    transfer: list[dict[str, object]] = []
    for spec in GRAMMAR_OPERATOR_MENU:
        operator = str(spec["operator"])
        training_row = next(row for row in training if str(row["operator"]) == operator)
        trained_basis = tuple(
            tuple(str(value) for value in clause)
            for clause in training_row["final_irredundant_clause_basis"]
        )
        transfer.append(run_grammar_operator(
            test_frontier,
            operator,
            atoms,
            extents,
            trained_basis,
            phase="sealed_operator_transfer",
            token_budget=GRAMMAR_OPERATOR_TEST_BUDGET,
        ))
    selected_transfer = next(
        row for row in transfer if str(row["operator"]) == selected_operator
    )
    selected_training = next(
        row for row in training if str(row["operator"]) == selected_operator
    )
    unselected_cumulative = {
        str(row["operator"]): int(row["metrics"]["final_clause_basis_count"]) - len(base)
        for row in transfer if str(row["operator"]) != selected_operator
    }

    result: dict[str, object] = {
        "version": GRAMMAR_OPERATOR_VERSION,
        "schema_version": GRAMMAR_OPERATOR_SCHEMA_VERSION,
        "title": "Prospective Grammar-Operator Selection and Generalized Clause Memory",
        "protocol": {
            "starting_memory": "the exact 48-clause propositional image of the v3.7.0 irredundant signed-rule basis",
            "human_supplied_operator_menu": [dict(row) for row in GRAMMAR_OPERATOR_MENU],
            "operator_training_frontier": "the 47 exact failures retained after v3.7.0 cycle 1",
            "operator_sealed_transfer_frontier": "the 21 exact failures retained after v3.7.0 cycle 2; no candidate-operator labels are available during selection",
            "counterexample_compatibility": "the retained failed witness determines only which repair literal makes the proposed consequent true at that witness",
            "schedule": "canonical round-robin over failed sources and lexicographically ordered compatible repair literals",
            "training_token_budget_per_operator": GRAMMAR_OPERATOR_TRAIN_BUDGET,
            "sealed_token_budget_per_operator": GRAMMAR_OPERATOR_TEST_BUDGET,
            "selection_rule": "maximize net irredundant generalized-clause basis growth, then promoted clauses, then nondegenerate accepted formulas, then prefer lower activation cost",
            "normalization": "compile each accepted formula to CNF, exhaustively find minimum-width exact subclauses, reject clauses already propositionally entailed, and deterministically re-minimize the full clause memory",
            "authority": "only exhaustive evaluation over all 19,683 operations and exact DPLL entailment may promote or remove a clause",
        },
        "problem": {
            "operation_count": atlas.OPERATION_COUNT,
            "old_atom_count": len(atoms),
            "v370_initial_clause_basis_count": len(base),
            "operator_training_failure_count": len(train_frontier),
            "operator_sealed_transfer_failure_count": len(test_frontier),
        },
        "upstream_v370_audit": upstream_audit,
        "initial_generalized_clause_basis": [list(clause) for clause in base],
        "operator_training_tournament": list(training),
        "selection_certificate": {
            "selected_operator": selected_operator,
            "selected_training_score": {
                "net_clause_basis_growth": selected_training["metrics"]["net_clause_basis_growth"],
                "promoted_clause_count": selected_training["metrics"]["promoted_clause_count"],
                "nondegenerate_accepted_formula_count": selected_training["metrics"]["nondegenerate_accepted_formula_count"],
                "token_cost": selected_training["metrics"]["token_cost"],
            },
            "training_selection_key": list(_grammar_operator_selection_key(selected_training)),
            "selection_uses_sealed_operator_labels": False,
        },
        "selected_operator": selected_operator,
        "sealed_transfer_evaluation": transfer,
        "selected_operator_transfer": selected_transfer,
        "gain": {
            "selected_training_net_clause_basis_growth": selected_training["metrics"]["net_clause_basis_growth"],
            "selected_sealed_incremental_clause_basis_growth": selected_transfer["metrics"]["net_clause_basis_growth"],
            "selected_cumulative_clause_basis_growth": selected_transfer["metrics"]["final_clause_basis_count"] - len(base),
            "selected_final_clause_basis_count": selected_transfer["metrics"]["final_clause_basis_count"],
            "best_unselected_cumulative_clause_basis_growth": max(unselected_cumulative.values()),
            "selected_advantage_over_best_unselected": (
                selected_transfer["metrics"]["final_clause_basis_count"] - len(base)
                - max(unselected_cumulative.values())
            ),
            "all_training_budgets_equal": len({row["metrics"]["token_cost"] for row in training}) == 1,
            "all_sealed_budgets_equal": len({row["metrics"]["token_cost"] for row in transfer}) == 1,
        },
        "authority": "the learner selects a grammar operator from a declared menu; exact finite truth, exact clause normalization, exact propositional novelty, and deterministic irredundant reduction alone change memory",
        "claim_boundary": {
            "computed": (
                "A label-firewalled tournament gives four human-supplied consequent operators exactly 500 training tokens each. "
                "Negative consequents are selected after growing the generalized clause basis from 48 to 57 clauses. "
                "The selected operator is then frozen and transferred to a 21-failure operator-sealed frontier under 260 tokens, where it adds four further irredundant clauses and reaches a 61-clause cumulative basis. "
                "The best unselected operator reaches only 49 clauses cumulatively."
            ),
            "not_claimed": (
                "unconstrained invention of logical syntax, invention of the four-operator menu itself, proof beyond the complete order-three atlas, "
                "quantified or higher-order reasoning, autonomous verifier modification, transfer to larger carriers, or general mathematical intelligence."
            ),
        },
        "source_sha256": {
            name: stt.file_sha256(source_dir / name)
            for name in (
                BOOLEAN_GROWTH_RESULT_FILENAME,
                stt.RECURSIVE_RESULT_FILENAME,
                stt.PROSPECTIVE_RESULT_FILENAME,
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
            )
        },
    }
    result["audit"] = audit_grammar_operator_result(result, v370, atoms, extents)
    result["identity_sha256"] = stt.canonical_json_sha256(result)
    if not result["audit"]["passed"]:
        failed = [row["name"] for row in result["audit"]["checks"] if not row["passed"]]
        raise AssertionError("grammar-operator audit failed: " + ", ".join(failed))
    return result


def write_grammar_operator_result(source_dir: Path, output_path: Path) -> dict[str, object]:
    result = build_grammar_operator_result(source_dir)
    write_json(output_path, result)
    return result


def audit_frozen_grammar_operator(source_dir: Path, result_path: Path) -> dict[str, object]:
    frozen = read_json(result_path)
    rebuilt = build_grammar_operator_result(source_dir)
    if not isinstance(frozen, Mapping):
        raise TypeError("invalid frozen v3.8.0 result")
    return {
        "version": GRAMMAR_OPERATOR_VERSION,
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
        "grammar-operator-selection",
        help="run the v3.8.0 matched grammar-operator tournament and sealed transfer",
    )
    build_parser.add_argument("--source-dir", type=Path, default=Path("."))
    build_parser.add_argument("--output", type=Path, default=Path(GRAMMAR_OPERATOR_RESULT_FILENAME))

    audit_parser = sub.add_parser(
        "audit-grammar-operator-selection",
        help="rebuild and compare the frozen v3.8.0 result",
    )
    audit_parser.add_argument("--source-dir", type=Path, default=Path("."))
    audit_parser.add_argument("--result", type=Path, default=Path(GRAMMAR_OPERATOR_RESULT_FILENAME))

    args = parser.parse_args()
    if args.command == "grammar-operator-selection":
        result = write_grammar_operator_result(args.source_dir, args.output)
        report = {
            "result": str(args.output),
            "selected_operator": result["selected_operator"],
            "training_net_clause_growth": result["gain"]["selected_training_net_clause_basis_growth"],
            "sealed_incremental_clause_growth": result["gain"]["selected_sealed_incremental_clause_basis_growth"],
            "final_clause_basis_count": result["gain"]["selected_final_clause_basis_count"],
            "passed": result["audit"]["passed"],
        }
    else:
        report = audit_frozen_grammar_operator(args.source_dir, args.result)
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0 if report["passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
