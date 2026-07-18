"""Certified vocabulary birth over a fail-closed exact finite world.

v3.4.2 repairs the v3.4.1 compression claim.  The theorem-memory rules are
premise-minimal implications, not a minimum theory.  This release first derives
a deterministic closure-equivalent irredundant Horn basis, then performs exact
subset selection of repair-grounded derived predicates against that fixed
basis.  Every admitted predicate is a nonrecursive conjunction of two old
atoms, and every rewritten rule is re-audited after definitional expansion.

The learner proposes; exact finite semantics, fail-closed upstream auditing,
Horn closure, and definitional elimination dispose.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
from typing import Iterable, Mapping, Sequence

import atlas
import self_training_math_ai as st
import theory_memory as tm

__version__ = "3.4.2"
SCHEMA_VERSION = 3
DEFAULT_CONCEPT_LIMIT = 16
MIN_CONCEPT_SUPPORT = 2
DEFINITION_TOKEN_COST = 5
THEOREM_USE_TOKEN_SAVINGS = 2
BASIS_FILENAME = "RESULT_CERTIFIED_IRREDUNDANT_THEORY_BASIS.json"


def canonical_json_sha256(value: object) -> str:
    payload = json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=True)
    return hashlib.sha256(payload.encode("utf-8")).hexdigest()


def file_sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for block in iter(lambda: handle.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


def extent_sha256(extent: int) -> str:
    byte_length = (atlas.OPERATION_COUNT + 7) // 8
    return hashlib.sha256(extent.to_bytes(byte_length, "little")).hexdigest()


def read_jsonl(path: Path) -> tuple[dict[str, object], ...]:
    rows: list[dict[str, object]] = []
    with path.open(encoding="utf-8") as handle:
        for line in handle:
            if line.strip():
                rows.append(json.loads(line))
    return tuple(rows)


def write_json(path: Path, value: Mapping[str, object]) -> None:
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def concept_id(extent: int) -> str:
    return "concept_" + extent_sha256(extent)[:16]


def _row_key(premises: Sequence[str], target: str) -> tuple[tuple[str, ...], str]:
    return tuple(sorted(str(value) for value in premises)), str(target)


def _upstream_audit(self_training: Mapping[str, object], source_dir: Path) -> dict[str, object]:
    problem = st.load_problem(source_dir)
    recomputed = st.audit_result(self_training, problem)
    identity_payload = {key: value for key, value in self_training.items() if key != "identity_sha256"}
    identity_valid = self_training.get("identity_sha256") == st.canonical_json_sha256(identity_payload)
    embedded_audit_matches = self_training.get("audit") == recomputed
    checks = {
        "recomputed_v330_audit_passed": bool(recomputed["passed"]),
        "v330_identity_valid": bool(identity_valid),
        "embedded_v330_audit_matches_recomputed": bool(embedded_audit_matches),
        "v330_source_hashes_match_live_inputs": bool(
            self_training.get("source_sha256") == problem.get("source_sha256")
        ),
    }
    return {
        "checks": checks,
        "recomputed_audit": recomputed,
        "passed": all(checks.values()),
    }


def load_exact_world(source_dir: Path) -> dict[str, object]:
    memory_path = source_dir / "RESULT_THEOREM_MEMORY.json"
    traces_path = source_dir / "RESULT_TRAINING_TRACES.jsonl"
    self_training_path = source_dir / "RESULT_SELF_TRAINING_MATHEMATICAL_AI.json"
    required = (memory_path, traces_path, self_training_path)
    missing = [path.name for path in required if not path.is_file()]
    if missing:
        raise FileNotFoundError("missing frozen inputs: " + ", ".join(missing))

    memory = json.loads(memory_path.read_text(encoding="utf-8"))
    self_training = json.loads(self_training_path.read_text(encoding="utf-8"))
    upstream = _upstream_audit(self_training, source_dir)
    if not upstream["passed"]:
        failed = [name for name, passed in upstream["checks"].items() if not passed]
        raise ValueError("v3.3.0 fail-closed audit rejected frozen input: " + ", ".join(failed))

    rows = tuple(row for row in read_jsonl(traces_path) if int(row["premise_width"]) <= 2)
    row_by_key: dict[tuple[tuple[str, ...], str], dict[str, object]] = {}
    row_by_id: dict[str, dict[str, object]] = {}
    for row in rows:
        key = _row_key(row["premises"], str(row["target"]))
        statement_id = str(row["statement_id"])
        if key in row_by_key or statement_id in row_by_id:
            raise ValueError("duplicate frozen theorem-trace row")
        row_by_key[key] = row
        row_by_id[statement_id] = row

    records = atlas.enumerate_orbits()
    extents = tm.build_extents(records)
    canonical_atoms = tuple(str(atom) for atom in memory["canonical_atoms"])
    if set(canonical_atoms) - set(extents):
        raise ValueError("theorem memory refers to atoms absent from the exact grammar")

    class_by_atom = {str(row["canonical_atom"]): row for row in memory["equivalence_classes"]}
    extent_mismatches: list[str] = []
    for atom in canonical_atoms:
        row = class_by_atom[atom]
        extent = extents[atom]
        if int(row["support"]) != extent.bit_count() or str(row["extent_sha256"]) != extent_sha256(extent):
            extent_mismatches.append(atom)
    if extent_mismatches:
        raise ValueError("frozen atom extent mismatch: " + ", ".join(extent_mismatches))

    source_files = (
        "RESULT_THEOREM_MEMORY.json",
        "RESULT_TRAINING_TRACES.jsonl",
        "RESULT_SELF_TRAINING_MATHEMATICAL_AI.json",
        "atlas.py",
        "theory_memory.py",
        "self_training_math_ai.py",
        "vocabulary_birth.py",
    )
    source_sha256 = {name: file_sha256(source_dir / name) for name in source_files}
    return {
        "memory": memory,
        "self_training": self_training,
        "upstream_audit": upstream,
        "rows": rows,
        "row_by_key": row_by_key,
        "row_by_id": row_by_id,
        "records": records,
        "extents": extents,
        "canonical_atoms": canonical_atoms,
        "source_sha256": source_sha256,
    }


def horn_closure(
    seed_atoms: Sequence[str],
    rules: Sequence[Mapping[str, object]],
    fixed_rules: Sequence[Mapping[str, object]] = (),
) -> frozenset[str]:
    closure = set(str(atom) for atom in seed_atoms)
    changed = True
    all_rules = (*fixed_rules, *rules)
    while changed:
        changed = False
        for row in all_rules:
            target = str(row["target"])
            if target in closure:
                continue
            if all(str(atom) in closure for atom in row["premises"]):
                closure.add(target)
                changed = True
    return frozenset(closure)


def _basis_sort_key(row: Mapping[str, object]) -> tuple[object, ...]:
    return (
        int(row["premise_width"]),
        -float(row.get("compression_score", 0.0)),
        -int(row["support"]),
        tuple(str(value) for value in row["premises"]),
        str(row["target"]),
        str(row["statement_id"]),
    )


def deterministic_irredundant_basis(
    premise_minimal_rules: Sequence[Mapping[str, object]],
) -> tuple[dict[str, object], ...]:
    """Greedily remove Horn rules in a declared deterministic order.

    The result is closure-equivalent and irredundant, but is not claimed to
    have minimum cardinality or minimum description length.
    """
    active = [dict(row) for row in sorted(premise_minimal_rules, key=_basis_sort_key)]
    index = 0
    while index < len(active):
        candidate = active.pop(index)
        target = str(candidate["target"])
        if target in horn_closure(tuple(candidate["premises"]), active):
            continue
        active.insert(index, candidate)
        index += 1
    return tuple(active)


def _width_distribution(rules: Sequence[Mapping[str, object]]) -> dict[str, int]:
    counts = Counter(int(row["premise_width"]) for row in rules)
    return {str(width): counts[width] for width in sorted(counts)}


def build_basis_document(world: Mapping[str, object]) -> dict[str, object]:
    premise_minimal = tuple(world["memory"]["minimal_rules"])
    basis = deterministic_irredundant_basis(premise_minimal)
    basis_ids = {str(row["statement_id"]) for row in basis}
    closure_equivalent = all(
        str(row["target"]) in horn_closure(tuple(row["premises"]), basis)
        for row in premise_minimal
    )
    irredundant = all(
        str(row["target"]) not in horn_closure(
            tuple(row["premises"]),
            tuple(other for other in basis if str(other["statement_id"]) != str(row["statement_id"])),
        )
        for row in basis
    )
    exact = all(
        bool(tm.evaluate_implication(tuple(row["premises"]), str(row["target"]), world["extents"])["valid"])
        for row in basis
    )
    document: dict[str, object] = {
        "version": __version__,
        "schema_version": SCHEMA_VERSION,
        "title": "Deterministic Closure-Equivalent Irredundant Horn Basis",
        "algorithm": {
            "name": "ordered greedy Horn-redundancy elimination",
            "removal_order": [
                "premise width ascending",
                "compression score descending",
                "support descending",
                "premises lexical",
                "target lexical",
                "statement id lexical",
            ],
            "claim_boundary": (
                "closure-equivalent and irredundant under the declared order; "
                "not minimum-cardinality and not minimum-description-length"
            ),
        },
        "premise_minimal_rule_count": len(premise_minimal),
        "premise_minimal_width_distribution": _width_distribution(premise_minimal),
        "irredundant_basis_rule_count": len(basis),
        "irredundant_basis_width_distribution": _width_distribution(basis),
        "removed_redundant_rule_count": len(premise_minimal) - len(basis),
        "removed_rule_ids_sha256": canonical_json_sha256(sorted(
            str(row["statement_id"]) for row in premise_minimal
            if str(row["statement_id"]) not in basis_ids
        )),
        "rules": list(basis),
        "audit": {
            "checks": {
                "all_basis_rules_exact": exact,
                "basis_entails_every_premise_minimal_rule": closure_equivalent,
                "every_retained_rule_is_indispensable": irredundant,
                "strict_reduction_obtained": len(basis) < len(premise_minimal),
            },
        },
        "source_sha256": {
            "RESULT_THEOREM_MEMORY.json": world["source_sha256"]["RESULT_THEOREM_MEMORY.json"],
            "theory_memory.py": world["source_sha256"]["theory_memory.py"],
            "vocabulary_birth.py": world["source_sha256"]["vocabulary_birth.py"],
        },
    }
    document["audit"]["passed"] = all(document["audit"]["checks"].values())
    document["identity_sha256"] = canonical_json_sha256(document)
    return document


def exact_implication(source_extent: int, target_extent: int) -> dict[str, object]:
    violations = source_extent & ~target_extent
    counterexample = tm.lowest_member(violations)
    support = source_extent.bit_count()
    return {
        "valid": support > 0 and violations == 0,
        "vacuous": support == 0,
        "support": support,
        "violation_count": violations.bit_count(),
        "minimal_counterexample_code": counterexample,
    }


def _one_premise_parent(
    pair: tuple[str, str],
    target: str,
    row_by_key: Mapping[tuple[tuple[str, ...], str], Mapping[str, object]],
) -> tuple[Mapping[str, object], Mapping[str, object]] | None:
    first = row_by_key.get(((pair[0],), target))
    second = row_by_key.get(((pair[1],), target))
    if first is None or second is None:
        return None
    return first, second


def _pair_evidence(
    pair: tuple[str, str],
    canonical_atoms: Sequence[str],
    row_by_key: Mapping[tuple[tuple[str, ...], str], Mapping[str, object]],
    adaptive_theorem_ids: set[str],
    adaptive_counterexample_ids: set[str],
    basis_rule_ids: set[str],
) -> dict[str, object]:
    exact_theorems: list[Mapping[str, object]] = []
    acquired_theorems: list[Mapping[str, object]] = []
    acquired_synergistic: list[Mapping[str, object]] = []
    basis_width_two: list[Mapping[str, object]] = []
    synergistic_targets: list[str] = []
    repair_parent_ids: set[str] = set()

    for target in canonical_atoms:
        if target in pair:
            continue
        row = row_by_key.get((pair, target))
        if row is None or not bool(row["valid"]):
            continue
        exact_theorems.append(row)
        statement_id = str(row["statement_id"])
        if statement_id in adaptive_theorem_ids:
            acquired_theorems.append(row)
        if statement_id in basis_rule_ids:
            basis_width_two.append(row)

        parents = _one_premise_parent(pair, target, row_by_key)
        if parents is None:
            continue
        if not bool(parents[0]["valid"]) and not bool(parents[1]["valid"]):
            synergistic_targets.append(target)
            if statement_id in adaptive_theorem_ids:
                acquired_synergistic.append(row)
                for parent in parents:
                    parent_id = str(parent["statement_id"])
                    if parent_id in adaptive_counterexample_ids:
                        repair_parent_ids.add(parent_id)

    return {
        "pair": pair,
        "exact_theorems": tuple(exact_theorems),
        "acquired_theorems": tuple(acquired_theorems),
        "acquired_synergistic": tuple(acquired_synergistic),
        "basis_width_two": tuple(basis_width_two),
        "synergistic_targets": tuple(sorted(set(synergistic_targets))),
        "repair_parent_ids": tuple(sorted(repair_parent_ids)),
    }


def propose_concepts(
    world: Mapping[str, object],
    basis_rules: Sequence[Mapping[str, object]],
) -> tuple[dict[str, object], ...]:
    self_training = world["self_training"]
    canonical_atoms = tuple(world["canonical_atoms"])
    extents = world["extents"]
    row_by_key = world["row_by_key"]

    adaptive_theorem_ids = set(str(value) for value in self_training["adaptive"]["certified_theorem_ids"])
    adaptive_counterexample_ids = set(
        str(value) for value in self_training["adaptive"]["certified_counterexample_ids"]
    )
    basis_rule_ids = {str(row["statement_id"]) for row in basis_rules}
    old_extents = {int(extents[atom]) for atom in canonical_atoms}

    aliases_by_extent: dict[int, list[tuple[str, str]]] = defaultdict(list)
    for first, second in combinations(canonical_atoms, 2):
        extent = int(extents[first]) & int(extents[second])
        if extent == 0 or extent.bit_count() < MIN_CONCEPT_SUPPORT or extent in old_extents:
            continue
        aliases_by_extent[extent].append((first, second))

    candidates: list[dict[str, object]] = []
    for extent, aliases in aliases_by_extent.items():
        evidence = [
            _pair_evidence(
                pair,
                canonical_atoms,
                row_by_key,
                adaptive_theorem_ids,
                adaptive_counterexample_ids,
                basis_rule_ids,
            )
            for pair in aliases
        ]
        acquired_synergistic_ids = {
            str(row["statement_id"])
            for item in evidence
            for row in item["acquired_synergistic"]
        }
        repair_parent_ids = {
            str(statement_id)
            for item in evidence
            for statement_id in item["repair_parent_ids"]
        }
        if not acquired_synergistic_ids or not repair_parent_ids:
            continue

        eligible_evidence = [
            item for item in evidence
            if item["acquired_synergistic"] and item["repair_parent_ids"]
        ]
        if not eligible_evidence:
            continue

        def definition_score(item: Mapping[str, object]) -> tuple[object, ...]:
            pair = tuple(item["pair"])
            rewrite_count = sum(set(pair) <= set(str(value) for value in row["premises"]) for row in basis_rules)
            return (
                rewrite_count,
                len(item["basis_width_two"]),
                len(item["acquired_synergistic"]),
                len(item["repair_parent_ids"]),
                len(item["acquired_theorems"]),
                len(item["synergistic_targets"]),
                len(item["exact_theorems"]),
                -sum(len(atom) for atom in pair),
                tuple(reversed(pair)),
            )

        canonical_evidence = max(eligible_evidence, key=definition_score)
        canonical_pair = tuple(canonical_evidence["pair"])
        rewrite_rule_ids = tuple(sorted(
            str(row["statement_id"])
            for row in basis_rules
            if set(canonical_pair) <= set(str(value) for value in row["premises"])
        ))
        exact_theorem_ids = sorted({
            str(row["statement_id"]) for item in evidence for row in item["exact_theorems"]
        })
        acquired_theorem_ids = sorted({
            str(row["statement_id"]) for item in evidence for row in item["acquired_theorems"]
        })
        basis_width_two_ids = sorted({
            str(row["statement_id"]) for item in evidence for row in item["basis_width_two"]
        })
        exact_targets = sorted({
            str(row["target"]) for item in evidence for row in item["exact_theorems"]
        })
        synergistic_targets = sorted({
            str(target) for item in evidence for target in item["synergistic_targets"]
        })
        candidates.append({
            "concept_id": concept_id(extent),
            "extent": extent,
            "extent_sha256": extent_sha256(extent),
            "support": extent.bit_count(),
            "canonical_definition": canonical_pair,
            "definition_aliases": tuple(sorted(aliases)),
            "exact_theorem_ids": tuple(sorted(str(row["statement_id"]) for row in canonical_evidence["exact_theorems"])),
            "exact_theorem_targets": tuple(sorted(str(row["target"]) for row in canonical_evidence["exact_theorems"])),
            "acquired_theorem_ids": tuple(sorted(str(row["statement_id"]) for row in canonical_evidence["acquired_theorems"])),
            "acquired_synergistic_theorem_ids": tuple(sorted(str(row["statement_id"]) for row in canonical_evidence["acquired_synergistic"])),
            "repair_parent_counterexample_ids": tuple(canonical_evidence["repair_parent_ids"]),
            "basis_width_two_theorem_ids": tuple(sorted(str(row["statement_id"]) for row in canonical_evidence["basis_width_two"])),
            "basis_rewrite_rule_ids": rewrite_rule_ids,
            "synergistic_targets": tuple(canonical_evidence["synergistic_targets"]),
            "alias_aggregate": {
                "exact_theorem_count": len(exact_theorem_ids),
                "acquired_theorem_count": len(acquired_theorem_ids),
                "acquired_synergistic_theorem_count": len(acquired_synergistic_ids),
                "repair_parent_counterexample_count": len(repair_parent_ids),
                "basis_width_two_theorem_count": len(basis_width_two_ids),
                "synergistic_target_count": len(synergistic_targets),
            },
        })

    candidates.sort(
        key=lambda row: (
            len(row["basis_rewrite_rule_ids"]),
            len(row["acquired_synergistic_theorem_ids"]),
            len(row["repair_parent_counterexample_ids"]),
            len(row["acquired_theorem_ids"]),
            len(row["synergistic_targets"]),
            int(row["support"]),
            tuple(row["canonical_definition"]),
        ),
        reverse=True,
    )
    return tuple(candidates)


def _selection_score(selected: Sequence[Mapping[str, object]]) -> tuple[int, int, tuple[str, ...]]:
    covered = {
        str(statement_id)
        for concept in selected
        for statement_id in concept["basis_rewrite_rule_ids"]
    }
    net = THEOREM_USE_TOKEN_SAVINGS * len(covered) - DEFINITION_TOKEN_COST * len(selected)
    return net, len(covered), tuple(sorted(str(row["concept_id"]) for row in selected))


def select_concepts(
    candidates: Sequence[Mapping[str, object]],
    limit: int = DEFAULT_CONCEPT_LIMIT,
) -> tuple[dict[str, object], ...]:
    """Return the exact optimum under the fixed coverage coding model.

    A candidate whose standalone gross saving does not exceed its definition
    cost can never have positive marginal value, because overlap only decreases
    coverage.  Exhaustive enumeration is therefore restricted without loss to
    standalone-positive candidates.
    """
    if limit <= 0:
        raise ValueError("concept limit must be positive")
    eligible = [
        dict(row) for row in candidates
        if THEOREM_USE_TOKEN_SAVINGS * len(row["basis_rewrite_rule_ids"]) > DEFINITION_TOKEN_COST
    ]
    best: tuple[dict[str, object], ...] = ()
    best_score = _selection_score(best)
    for width in range(1, min(limit, len(eligible)) + 1):
        for subset in combinations(eligible, width):
            score = _selection_score(subset)
            if score[0] > best_score[0] or (
                score[0] == best_score[0]
                and (score[1] > best_score[1] or (score[1] == best_score[1] and score[2] < best_score[2]))
            ):
                best = tuple(dict(row) for row in subset)
                best_score = score
    return tuple(sorted(best, key=lambda row: str(row["concept_id"])))


def definition_horn_rules(selected: Sequence[Mapping[str, object]]) -> tuple[dict[str, object], ...]:
    rules: list[dict[str, object]] = []
    for concept in selected:
        concept_name = str(concept["concept_id"])
        first, second = tuple(str(value) for value in concept["canonical_definition"])
        rules.extend((
            {"premises": (first, second), "target": concept_name},
            {"premises": (concept_name,), "target": first},
            {"premises": (concept_name,), "target": second},
        ))
    return tuple(rules)


def rewrite_basis(
    basis_rules: Sequence[Mapping[str, object]],
    selected: Sequence[Mapping[str, object]],
) -> tuple[dict[str, object], ...]:
    pair_to_concept = {
        tuple(sorted(str(value) for value in row["canonical_definition"])): str(row["concept_id"])
        for row in selected
    }
    rewritten: list[dict[str, object]] = []
    for row in basis_rules:
        original_premises = tuple(str(value) for value in row["premises"])
        choices: list[tuple[tuple[str, ...], str]] = []
        for first, second in combinations(original_premises, 2):
            pair = tuple(sorted((first, second)))
            if pair not in pair_to_concept:
                continue
            remaining = list(original_premises)
            remaining.remove(first)
            remaining.remove(second)
            concept_name = pair_to_concept[pair]
            new_premises = tuple(sorted((*remaining, concept_name)))
            choices.append((new_premises, concept_name))
        if choices:
            new_premises, used_concept = min(choices)
        else:
            new_premises, used_concept = original_premises, ""
        rewritten.append({
            "statement_id": str(row["statement_id"]),
            "original_premises": list(original_premises),
            "premises": list(new_premises),
            "target": str(row["target"]),
            "original_premise_width": len(original_premises),
            "premise_width": len(new_premises),
            "used_concept_id": used_concept or None,
        })
    return tuple(rewritten)


def reminimize_rewritten_basis(
    rewritten_rules: Sequence[Mapping[str, object]],
    definition_rules: Sequence[Mapping[str, object]],
) -> tuple[dict[str, object], ...]:
    active = [dict(row) for row in rewritten_rules]
    index = 0
    while index < len(active):
        candidate = active.pop(index)
        if str(candidate["target"]) in horn_closure(tuple(candidate["premises"]), active, definition_rules):
            continue
        active.insert(index, candidate)
        index += 1
    return tuple(active)


def rule_token_cost(row: Mapping[str, object]) -> int:
    width = len(tuple(row["premises"]))
    return 2 * width + 1


def expand_new_premises(
    premises: Sequence[str],
    selected: Sequence[Mapping[str, object]],
) -> tuple[str, ...]:
    definitions = {
        str(row["concept_id"]): tuple(str(value) for value in row["canonical_definition"])
        for row in selected
    }
    expanded: list[str] = []
    for atom in premises:
        if atom in definitions:
            expanded.extend(definitions[atom])
        else:
            expanded.append(str(atom))
    return tuple(sorted(set(expanded)))

def _expanded_extent_map(
    selected: Sequence[Mapping[str, object]],
    old_extents: Mapping[str, int],
) -> dict[str, int]:
    result = {str(atom): int(extent) for atom, extent in old_extents.items()}
    for concept in selected:
        identifier = str(concept["concept_id"])
        if identifier in result:
            raise ValueError("concept identifier collides with old vocabulary")
        result[identifier] = int(concept["extent"])
    return result


def atom_formula(atom: str) -> dict[str, object]:
    return {"operator": "atom", "atom": str(atom)}


def eliminate_formula(
    formula: Mapping[str, object],
    definitions: Mapping[str, Sequence[str]],
) -> dict[str, object]:
    """Recursively eliminate defined atoms from a Boolean formula AST."""
    operator = str(formula.get("operator", ""))
    if operator == "atom":
        atom = str(formula["atom"])
        definition = definitions.get(atom)
        if definition is None:
            return atom_formula(atom)
        return {
            "operator": "and",
            "operands": [atom_formula(value) for value in definition],
        }
    if operator == "not":
        return {
            "operator": "not",
            "operand": eliminate_formula(formula["operand"], definitions),
        }
    if operator in {"and", "or"}:
        operands = formula.get("operands")
        if not isinstance(operands, Sequence) or isinstance(operands, (str, bytes)) or not operands:
            raise ValueError(f"{operator} requires a nonempty operand sequence")
        return {
            "operator": operator,
            "operands": [eliminate_formula(operand, definitions) for operand in operands],
        }
    if operator == "implies":
        return {
            "operator": "implies",
            "left": eliminate_formula(formula["left"], definitions),
            "right": eliminate_formula(formula["right"], definitions),
        }
    raise ValueError(f"unsupported formula operator: {operator!r}")


def formula_extent(
    formula: Mapping[str, object],
    extents: Mapping[str, int],
    universe_mask: int,
) -> int:
    """Evaluate a Boolean formula exactly as a bitset over the finite atlas."""
    operator = str(formula.get("operator", ""))
    if operator == "atom":
        atom = str(formula["atom"])
        if atom not in extents:
            raise KeyError(f"unknown formula atom: {atom}")
        return int(extents[atom])
    if operator == "not":
        return universe_mask & ~formula_extent(formula["operand"], extents, universe_mask)
    if operator in {"and", "or"}:
        operands = formula.get("operands")
        if not isinstance(operands, Sequence) or isinstance(operands, (str, bytes)) or not operands:
            raise ValueError(f"{operator} requires a nonempty operand sequence")
        if operator == "and":
            result = universe_mask
            for operand in operands:
                result &= formula_extent(operand, extents, universe_mask)
            return result
        result = 0
        for operand in operands:
            result |= formula_extent(operand, extents, universe_mask)
        return result
    if operator == "implies":
        left = formula_extent(formula["left"], extents, universe_mask)
        right = formula_extent(formula["right"], extents, universe_mask)
        return universe_mask & (~left | right)
    raise ValueError(f"unsupported formula operator: {operator!r}")


def depth_one_formula_suite(atoms: Sequence[str]) -> Iterable[dict[str, object]]:
    """Yield every atom, negated atom, and binary depth-one Boolean formula."""
    atom_nodes = {atom: atom_formula(atom) for atom in atoms}
    for atom in atoms:
        yield atom_nodes[atom]
        yield {"operator": "not", "operand": atom_nodes[atom]}
    for operator in ("and", "or"):
        for left in atoms:
            for right in atoms:
                yield {
                    "operator": operator,
                    "operands": [atom_nodes[left], atom_nodes[right]],
                }
    for left in atoms:
        for right in atoms:
            yield {
                "operator": "implies",
                "left": atom_nodes[left],
                "right": atom_nodes[right],
            }


def conservative_certificate(
    world: Mapping[str, object],
    selected: Sequence[Mapping[str, object]],
) -> dict[str, object]:
    canonical_atoms = tuple(world["canonical_atoms"])
    exact_old_extents = {atom: int(world["extents"][atom]) for atom in canonical_atoms}
    expanded_extents = _expanded_extent_map(selected, exact_old_extents)
    selected_by_id = {str(row["concept_id"]): row for row in selected}
    definitions = {
        identifier: tuple(str(value) for value in row["canonical_definition"])
        for identifier, row in selected_by_id.items()
    }
    universe_mask = (1 << atlas.OPERATION_COUNT) - 1

    definition_mismatches: list[str] = []
    membership_checks = 0
    for concept in selected:
        first, second = tuple(concept["canonical_definition"])
        expected = exact_old_extents[first] & exact_old_extents[second]
        observed = int(concept["extent"])
        membership_checks += atlas.OPERATION_COUNT
        if observed != expected:
            definition_mismatches.append(str(concept["concept_id"]))

    old_statement_mismatches: list[str] = []
    old_statement_rechecks = 0
    for row in world["rows"]:
        source_extent = tm.premise_extent(tuple(row["premises"]), exact_old_extents)
        verdict = exact_implication(source_extent, exact_old_extents[str(row["target"])])
        old_statement_rechecks += 1
        for field in ("valid", "vacuous", "support", "violation_count", "minimal_counterexample_code"):
            if verdict[field] != row[field]:
                old_statement_mismatches.append(str(row["statement_id"]))
                break

    expanded_atoms = tuple((*canonical_atoms, *(str(row["concept_id"]) for row in selected)))
    atomic_implication_mismatches: list[str] = []
    valid_count = 0
    vacuous_count = 0
    involving_new_count = 0
    involving_new_valid_count = 0
    implication_count = 0
    for source in expanded_atoms:
        for target in expanded_atoms:
            if source == target:
                continue
            implication_count += 1
            verdict = exact_implication(expanded_extents[source], expanded_extents[target])
            if verdict["valid"]:
                valid_count += 1
            if verdict["vacuous"]:
                vacuous_count += 1
            if source in selected_by_id or target in selected_by_id:
                involving_new_count += 1
                if verdict["valid"]:
                    involving_new_valid_count += 1

            formula = {
                "operator": "implies",
                "left": atom_formula(source),
                "right": atom_formula(target),
            }
            translated = eliminate_formula(formula, definitions)
            expanded_truth = formula_extent(formula, expanded_extents, universe_mask)
            translated_truth = formula_extent(translated, exact_old_extents, universe_mask)
            if expanded_truth != translated_truth:
                atomic_implication_mismatches.append(f"{source}->{target}")

    depth_one_formula_mismatches: list[str] = []
    depth_one_formula_checks = 0
    for index, formula in enumerate(depth_one_formula_suite(expanded_atoms)):
        depth_one_formula_checks += 1
        translated = eliminate_formula(formula, definitions)
        expanded_truth = formula_extent(formula, expanded_extents, universe_mask)
        translated_truth = formula_extent(translated, exact_old_extents, universe_mask)
        if expanded_truth != translated_truth:
            depth_one_formula_mismatches.append(str(index))

    old_extent_digests = {
        atom: extent_sha256(exact_old_extents[atom])
        for atom in canonical_atoms
    }
    expanded_old_extent_digests = {
        atom: extent_sha256(expanded_extents[atom])
        for atom in canonical_atoms
    }
    old_atoms_unchanged = old_extent_digests == expanded_old_extent_digests

    return {
        "certificate_type": "finite definitional conservative extension",
        "formula_language": ["atom", "not", "and", "or", "implies"],
        "translation": "recursively replace each new concept atom by its old-language conjunction definition",
        "mathematical_proof_method": "structural induction on the Boolean formula AST",
        "structural_induction_statement": (
            "for every formula phi generated by the declared Boolean grammar and every operation a, "
            "a satisfies phi iff a satisfies eliminate(phi)"
        ),
        "conservativity_statement": "Th(L_new) restricted to L_old equals Th(L_old)",
        "definition_dependency_depth": 1,
        "definitions_are_nonrecursive": True,
        "definitions_use_only_old_atoms": True,
        "operation_count": atlas.OPERATION_COUNT,
        "definition_membership_checks": membership_checks,
        "definition_mismatches": definition_mismatches,
        "old_atom_extent_count": len(canonical_atoms),
        "old_atoms_unchanged": old_atoms_unchanged,
        "old_statement_rechecks": old_statement_rechecks,
        "old_statement_mismatches": old_statement_mismatches,
        "expanded_atom_count": len(expanded_atoms),
        "expanded_width_one_implication_count": implication_count,
        "expanded_width_one_valid_count": valid_count,
        "expanded_width_one_vacuous_count": vacuous_count,
        "implications_involving_new_concepts": involving_new_count,
        "valid_implications_involving_new_concepts": involving_new_valid_count,
        "atomic_implication_elimination_checks": implication_count,
        "atomic_implication_elimination_mismatches": atomic_implication_mismatches,
        "exhaustive_formula_depth_checked": 1,
        "exhaustive_depth_one_formula_checks": depth_one_formula_checks,
        "exhaustive_depth_one_formula_mismatches": depth_one_formula_mismatches,
        "executable_scope_statement": (
            "the implementation exhaustively checks all formulas of depth at most one over the expanded atoms "
            "and all nonreflexive atomic implications; the unrestricted formula theorem is mathematical, by structural induction"
        ),
        "passed": (
            not definition_mismatches
            and old_atoms_unchanged
            and not old_statement_mismatches
            and not atomic_implication_mismatches
            and not depth_one_formula_mismatches
        ),
    }



def compression_report(
    basis_document: Mapping[str, object],
    selected: Sequence[Mapping[str, object]],
    candidates: Sequence[Mapping[str, object]],
    concept_limit: int = DEFAULT_CONCEPT_LIMIT,
) -> dict[str, object]:
    basis_rules = tuple(basis_document["rules"])
    definitions = definition_horn_rules(selected)
    rewritten = rewrite_basis(basis_rules, selected)
    reduced = reminimize_rewritten_basis(rewritten, definitions)

    old_cost = sum(rule_token_cost(row) for row in basis_rules)
    rewritten_rule_cost = sum(rule_token_cost(row) for row in reduced)
    definition_cost = DEFINITION_TOKEN_COST * len(selected)
    total_new_cost = rewritten_rule_cost + definition_cost
    rewritten_ids = sorted(
        str(row["statement_id"]) for row in reduced if row.get("used_concept_id")
    )

    original_entailment_checks = all(
        str(row["target"]) in horn_closure(tuple(row["premises"]), reduced, definitions)
        for row in basis_rules
    )
    reverse_entailment_checks = all(
        str(row["target"]) in horn_closure(expand_new_premises(tuple(row["premises"]), selected), basis_rules)
        for row in reduced
    )
    reduced_irredundant = all(
        str(row["target"]) not in horn_closure(
            tuple(row["premises"]),
            tuple(other for other in reduced if str(other["statement_id"]) != str(row["statement_id"])),
            definitions,
        )
        for row in reduced
    )

    standalone_positive = [
        row for row in candidates
        if THEOREM_USE_TOKEN_SAVINGS * len(row["basis_rewrite_rule_ids"]) > DEFINITION_TOKEN_COST
    ]
    evaluated_subset_count = sum(
        1 for width in range(0, min(concept_limit, len(standalone_positive)) + 1)
        for _ in combinations(standalone_positive, width)
    )
    sensitivity = []
    for definition_cost_per_concept in (5, 6, 8, 10):
        eligible = [
            row for row in candidates
            if THEOREM_USE_TOKEN_SAVINGS * len(row["basis_rewrite_rule_ids"]) > definition_cost_per_concept
        ]
        best_net = 0
        best_ids: tuple[str, ...] = ()
        for width in range(1, min(concept_limit, len(eligible)) + 1):
            for subset in combinations(eligible, width):
                covered = {
                    str(statement_id)
                    for concept in subset
                    for statement_id in concept["basis_rewrite_rule_ids"]
                }
                net = THEOREM_USE_TOKEN_SAVINGS * len(covered) - definition_cost_per_concept * len(subset)
                ids = tuple(sorted(str(row["concept_id"]) for row in subset))
                if net > best_net or (net == best_net and ids < best_ids):
                    best_net = net
                    best_ids = ids
        sensitivity.append({
            "definition_token_cost_per_concept": definition_cost_per_concept,
            "optimal_concept_count": len(best_ids),
            "optimal_net_token_savings": best_net,
            "optimal_concept_ids": list(best_ids),
        })

    return {
        "coding_model": (
            "a k-premise Horn rule costs 2k+1 tokens (atoms, conjunctions, implication); "
            "each definition C iff P and Q costs five tokens; replacing P and Q by C saves two tokens"
        ),
        "basis_scope": (
            "exact global subset optimization over repair-grounded canonical pair definitions relative to the "
            "declared deterministic irredundant basis; the basis itself is not claimed minimum"
        ),
        "premise_minimal_rule_count": int(basis_document["premise_minimal_rule_count"]),
        "irredundant_basis_rule_count": len(basis_rules),
        "irredundant_basis_token_cost": old_cost,
        "standalone_positive_candidate_count": len(standalone_positive),
        "exact_subset_count_evaluated": evaluated_subset_count,
        "selected_concept_count": len(selected),
        "selected_concept_ids": sorted(str(row["concept_id"]) for row in selected),
        "rewritten_basis_rule_count_before_reminimization": len(rewritten),
        "rewritten_basis_rule_count_after_reminimization": len(reduced),
        "basis_rules_rewritten_with_concepts": len(rewritten_ids),
        "rewritten_rule_ids": rewritten_ids,
        "rewritten_basis_token_cost": rewritten_rule_cost,
        "definition_cost_tokens": definition_cost,
        "expanded_theory_token_cost": total_new_cost,
        "net_token_savings": old_cost - total_new_cost,
        "compression_is_positive": total_new_cost < old_cost,
        "selection_is_exact_global_optimum_for_fixed_basis_and_candidates": True,
        "old_basis_entails_rewritten_theory_under_definitions": reverse_entailment_checks,
        "rewritten_theory_entails_old_basis_under_definitions": original_entailment_checks,
        "rewritten_basis_is_irredundant_with_definitions_fixed": reduced_irredundant,
        "coding_model_sensitivity": sensitivity,
        "claim_boundary": (
            "positive compression of one deterministic irredundant basis under one explicit token model; "
            "not a proof of a minimum equivalent basis or universal semantic utility"
        ),
    }


def public_concept_record(concept: Mapping[str, object], rank: int) -> dict[str, object]:
    rewrite_count = len(concept["basis_rewrite_rule_ids"])
    return {
        "rank": rank,
        "concept_id": concept["concept_id"],
        "definition": {
            "operator": "and",
            "atoms": list(concept["canonical_definition"]),
        },
        "definition_aliases": [list(pair) for pair in concept["definition_aliases"]],
        "support": concept["support"],
        "extent_sha256": concept["extent_sha256"],
        "provenance": {
            "repair_parent_counterexample_count": len(concept["repair_parent_counterexample_ids"]),
            "repair_parent_counterexample_ids": list(concept["repair_parent_counterexample_ids"]),
            "acquired_synergistic_theorem_count": len(concept["acquired_synergistic_theorem_ids"]),
            "acquired_synergistic_theorem_ids": list(concept["acquired_synergistic_theorem_ids"]),
            "acquired_theorem_count": len(concept["acquired_theorem_ids"]),
            "acquired_theorem_ids": list(concept["acquired_theorem_ids"]),
        },
        "utility": {
            "exact_theorem_count": len(concept["exact_theorem_ids"]),
            "exact_theorem_targets": list(concept["exact_theorem_targets"]),
            "synergistic_target_count": len(concept["synergistic_targets"]),
            "synergistic_targets": list(concept["synergistic_targets"]),
            "irredundant_basis_rewrite_count": rewrite_count,
            "irredundant_basis_rewrite_rule_ids": list(concept["basis_rewrite_rule_ids"]),
            "standalone_net_token_savings": THEOREM_USE_TOKEN_SAVINGS * rewrite_count - DEFINITION_TOKEN_COST,
        },
        "certified_alias_summary": dict(concept["alias_aggregate"]),
    }


def build_result(source_dir: Path, concept_limit: int = DEFAULT_CONCEPT_LIMIT) -> tuple[dict[str, object], dict[str, object]]:
    world = load_exact_world(source_dir)
    basis_document = build_basis_document(world)
    if not basis_document["audit"]["passed"]:
        raise ValueError("irredundant basis audit failed")
    candidates = propose_concepts(world, basis_document["rules"])
    selected = select_concepts(candidates, concept_limit)
    certificate = conservative_certificate(world, selected)
    compression = compression_report(basis_document, selected, candidates, concept_limit)

    nonempty_new_pair_count = 0
    support_one_new_pair_count = 0
    eligible_pair_count = 0
    unique_nonempty_extents: set[int] = set()
    unique_support_one_extents: set[int] = set()
    unique_eligible_extents: set[int] = set()
    old_extents = {int(world["extents"][atom]) for atom in world["canonical_atoms"]}
    for first, second in combinations(tuple(world["canonical_atoms"]), 2):
        extent = int(world["extents"][first]) & int(world["extents"][second])
        if not extent or extent in old_extents:
            continue
        nonempty_new_pair_count += 1
        unique_nonempty_extents.add(extent)
        if extent.bit_count() < MIN_CONCEPT_SUPPORT:
            support_one_new_pair_count += 1
            unique_support_one_extents.add(extent)
            continue
        eligible_pair_count += 1
        unique_eligible_extents.add(extent)

    checks = {
        "v330_fail_closed_audit_passed": bool(world["upstream_audit"]["passed"]),
        "irredundant_basis_audit_passed": bool(basis_document["audit"]["passed"]),
        "selected_concept_count_within_limit": 0 < len(selected) <= concept_limit,
        "all_selected_extents_unique": len({int(row["extent"]) for row in selected}) == len(selected),
        "all_selected_extents_nonempty": all(int(row["support"]) >= MIN_CONCEPT_SUPPORT for row in selected),
        "all_selected_extents_new": all(int(row["extent"]) not in old_extents for row in selected),
        "all_concepts_repair_grounded": all(row["repair_parent_counterexample_ids"] for row in selected),
        "all_concepts_have_acquired_synergistic_theorem": all(
            row["acquired_synergistic_theorem_ids"] for row in selected
        ),
        "conservative_extension_passed": bool(certificate["passed"]),
        "positive_irredundant_basis_compression": bool(compression["compression_is_positive"]),
        "rewritten_theory_closure_equivalent": bool(
            compression["old_basis_entails_rewritten_theory_under_definitions"]
            and compression["rewritten_theory_entails_old_basis_under_definitions"]
        ),
        "rewritten_basis_irredundant": bool(compression["rewritten_basis_is_irredundant_with_definitions_fixed"]),
    }
    result: dict[str, object] = {
        "version": __version__,
        "schema_version": SCHEMA_VERSION,
        "title": "Certified Vocabulary Birth over an Irredundant Theory Basis",
        "authority": (
            "derived concepts are advisory names; exact old-language definitions, finite semantics, "
            "and Horn-closure audits remain authoritative"
        ),
        "problem": {
            "carrier": [0, 1, 2],
            "primitive_operation": "w : A x A -> A",
            "operation_count": atlas.OPERATION_COUNT,
            "old_language_atom_count": len(world["canonical_atoms"]),
            "old_width_one_two_statement_count": len(world["rows"]),
            "input_certified_theorem_count": int(world["self_training"]["adaptive"]["certified_theorem_count"]),
            "input_certified_counterexample_count": int(world["self_training"]["adaptive"]["certified_counterexample_count"]),
        },
        "upstream_v330_audit": world["upstream_audit"],
        "basis_certificate": {
            key: value for key, value in basis_document.items() if key != "rules"
        },
        "protocol": {
            "proposal_source": "v3.3.0 adaptive certified theorem and counterexample memory",
            "candidate_form": "nonrecursive conjunction of two canonical old-language atoms",
            "basis_form": "deterministic closure-equivalent irredundant Horn basis",
            "admission_requirements": [
                "nonempty support of at least two operations",
                "extent not equivalent to an existing old-language atom",
                "at least one acquired theorem requiring both defining atoms",
                "at least one acquired one-premise counterexample parent",
                "exact definition over all 19,683 operations",
                "membership in the exact globally optimal positive-compression subset for the fixed irredundant basis",
            ],
            "selection_method": (
                "enumerate every subset of standalone-positive candidates up to the concept limit; "
                "maximize covered irredundant-basis rules minus definition cost"
            ),
            "concept_limit": concept_limit,
            "minimum_concept_support": MIN_CONCEPT_SUPPORT,
        },
        "candidate_pool": {
            "nonempty_new_pair_definition_count": nonempty_new_pair_count,
            "support_one_new_pair_definition_count": support_one_new_pair_count,
            "eligible_pair_definition_count": eligible_pair_count,
            "unique_new_nonempty_extent_count": len(unique_nonempty_extents),
            "unique_new_support_one_extent_count": len(unique_support_one_extents),
            "unique_new_eligible_extent_count": len(unique_eligible_extents),
            "eligibility_support_threshold": MIN_CONCEPT_SUPPORT,
            "repair_grounded_candidate_count": len(candidates),
            "standalone_positive_candidate_count": sum(
                THEOREM_USE_TOKEN_SAVINGS * len(row["basis_rewrite_rule_ids"]) > DEFINITION_TOKEN_COST
                for row in candidates
            ),
            "selected_concept_count": len(selected),
        },
        "concepts": [public_concept_record(concept, rank) for rank, concept in enumerate(selected, 1)],
        "conservative_extension_certificate": certificate,
        "compression": compression,
        "audit": {
            "checks": checks,
            "passed": all(checks.values()),
        },
        "claim_boundary": {
            "computed": (
                f"{len(selected)} repair-grounded exact derived predicates form the exact optimal positive-compression subset "
                "for one deterministic closure-equivalent irredundant basis under the declared token model; "
                "the definitional extension and rewritten theory are closure-equivalent to the old language"
            ),
            "not_claimed": [
                "a minimum-cardinality or minimum-description-length equivalent Horn basis",
                "basis-independent compression",
                "semantic novelty beyond definitional abbreviation",
                "transfer beyond the complete three-state operation atlas",
                "natural-language concept naming",
                "autonomous modification of the exact verifier",
                "open-ended mathematical intelligence",
            ],
        },
        "source_sha256": world["source_sha256"],
    }
    result["identity_sha256"] = canonical_json_sha256(result)
    return result, basis_document


def audit_result(source_dir: Path, result_path: Path, basis_path: Path | None = None) -> dict[str, object]:
    frozen = json.loads(result_path.read_text(encoding="utf-8"))
    frozen_basis = None
    if basis_path is not None and basis_path.is_file():
        frozen_basis = json.loads(basis_path.read_text(encoding="utf-8"))
    identity = str(frozen.get("identity_sha256", ""))
    payload = {key: value for key, value in frozen.items() if key != "identity_sha256"}
    identity_valid = identity == canonical_json_sha256(payload)
    rebuilt, rebuilt_basis = build_result(
        source_dir,
        int(frozen.get("protocol", {}).get("concept_limit", DEFAULT_CONCEPT_LIMIT)),
    )
    result_identical = frozen == rebuilt
    basis_identical = frozen_basis == rebuilt_basis if frozen_basis is not None else True
    source_hashes_valid = frozen.get("source_sha256") == rebuilt.get("source_sha256")
    internal_passed = bool(frozen.get("audit", {}).get("passed"))
    return {
        "version": __version__,
        "result": str(result_path),
        "basis": None if basis_path is None else str(basis_path),
        "identity_valid": identity_valid,
        "source_hashes_valid": source_hashes_valid,
        "deterministic_result_rebuild_identical": result_identical,
        "deterministic_basis_rebuild_identical": basis_identical,
        "internal_audit_passed": internal_passed,
        "passed": identity_valid and source_hashes_valid and result_identical and basis_identical and internal_passed,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    subparsers = parser.add_subparsers(dest="command", required=True)

    run_parser = subparsers.add_parser("run", help="build the certified vocabulary-birth result and basis")
    run_parser.add_argument("--source-dir", type=Path, default=Path("."))
    run_parser.add_argument("--output", type=Path, default=Path("RESULT_CERTIFIED_VOCABULARY_BIRTH.json"))
    run_parser.add_argument("--basis-output", type=Path, default=Path(BASIS_FILENAME))
    run_parser.add_argument("--concept-limit", type=int, default=DEFAULT_CONCEPT_LIMIT)

    audit_parser = subparsers.add_parser("audit", help="audit and deterministically rebuild frozen results")
    audit_parser.add_argument("--source-dir", type=Path, default=Path("."))
    audit_parser.add_argument("--result", type=Path, default=Path("RESULT_CERTIFIED_VOCABULARY_BIRTH.json"))
    audit_parser.add_argument("--basis", type=Path, default=Path(BASIS_FILENAME))

    args = parser.parse_args()
    if args.command == "run":
        result, basis = build_result(args.source_dir, args.concept_limit)
        write_json(args.output, result)
        write_json(args.basis_output, basis)
        summary = {
            "output": str(args.output),
            "basis_output": str(args.basis_output),
            "premise_minimal_rules": basis["premise_minimal_rule_count"],
            "irredundant_basis_rules": basis["irredundant_basis_rule_count"],
            "selected_concepts": result["candidate_pool"]["selected_concept_count"],
            "basis_rules_rewritten": result["compression"]["basis_rules_rewritten_with_concepts"],
            "net_token_savings": result["compression"]["net_token_savings"],
            "conservative_extension_passed": result["conservative_extension_certificate"]["passed"],
            "passed": result["audit"]["passed"],
        }
    else:
        summary = audit_result(args.source_dir, args.result, args.basis)
    print(json.dumps(summary, indent=2, sort_keys=True))
    return 0 if summary["passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
