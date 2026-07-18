"""Typed conjecture grammar and exact theorem memory for the three-state atlas.

The module compiles a finite statement language into exact bit-set evaluators
on all 19,683 labeled binary operations.  It compresses extensionally
equivalent predicates, computes the atomic implication poset, mines all
minimal conjunction implications of width at most three, records exact
counterexamples for failed width-one and width-two searches, and exports
machine-readable training traces.

Python 3.10+; standard library only.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
from collections import Counter, defaultdict
from dataclasses import dataclass
from itertools import combinations
from pathlib import Path
from typing import Iterable, Iterator, Mapping, Sequence

import atlas

__version__ = "2.5.0"

MAX_PREMISE_WIDTH = 3
MINIMUM_SUPPORT = 2
UNIVERSE_SIZE = atlas.OPERATION_COUNT
UNIVERSE_MASK = (1 << UNIVERSE_SIZE) - 1


@dataclass(frozen=True)
class AtomSpec:
    """One typed atomic predicate in the conjecture grammar."""

    atom_id: str
    kind: str
    field: str
    operator: str
    value: int | bool
    description: str

    def evaluate(self, profile: Mapping[str, object]) -> bool:
        observed = profile[self.field]
        if self.operator == "truthy":
            return bool(observed)
        if self.operator == "eq":
            return observed == self.value
        if self.operator == "ge":
            return int(observed) >= int(self.value)
        raise ValueError(f"unsupported operator: {self.operator}")

    def as_dict(self) -> dict[str, object]:
        return {
            "atom_id": self.atom_id,
            "kind": self.kind,
            "field": self.field,
            "operator": self.operator,
            "value": self.value,
            "description": self.description,
        }


def _boolean_atoms() -> list[AtomSpec]:
    return [
        AtomSpec(
            atom_id=feature,
            kind="boolean_feature",
            field=feature,
            operator="truthy",
            value=True,
            description=f"the atlas Boolean feature {feature} holds",
        )
        for feature in atlas.BOOLEAN_FEATURES
    ]


def _comparison_atom(field: str, operator: str, value: int, description: str) -> AtomSpec:
    return AtomSpec(
        atom_id=f"{field}_{operator}_{value}",
        kind="integer_comparison",
        field=field,
        operator=operator,
        value=value,
        description=description,
    )


def atom_vocabulary() -> tuple[AtomSpec, ...]:
    """Return the frozen typed atom vocabulary in priority order."""

    atoms = _boolean_atoms()
    atoms.extend(
        _comparison_atom("output_size", "eq", value, f"the operation has exactly {value} output values")
        for value in (1, 2, 3)
    )
    for field in ("orbit_size", "stabilizer_size"):
        atoms.extend(
            _comparison_atom(field, "eq", value, f"{field.replace('_', ' ')} equals {value}")
            for value in (1, 2, 3, 6)
        )
    atoms.extend(
        _comparison_atom("unary_clone_size", "ge", value, f"the unary term clone has at least {value} maps")
        for value in (3, 6, 9, 15, 27)
    )
    atoms.extend(
        _comparison_atom(
            "short_binary_closure_size",
            "ge",
            value,
            f"the binary closure through height two contains at least {value} maps",
        )
        for value in (6, 12, 24, 38)
    )
    atoms.extend(
        _comparison_atom(
            "proper_subalgebra_count",
            "ge",
            value,
            f"the operation has at least {value} proper nonempty subalgebras",
        )
        for value in (1, 3, 6)
    )
    atoms.extend(
        (
            _comparison_atom(
                "nontrivial_congruence_count",
                "eq",
                0,
                "the operation has no nontrivial congruence",
            ),
            _comparison_atom(
                "nontrivial_congruence_count",
                "ge",
                1,
                "the operation has a nontrivial congruence",
            ),
            _comparison_atom(
                "nontrivial_congruence_count",
                "ge",
                2,
                "the operation has at least two nontrivial congruences",
            ),
            _comparison_atom(
                "nontrivial_congruence_count",
                "eq",
                3,
                "all three two-block partitions are congruences",
            ),
        )
    )
    atoms.extend(
        _comparison_atom(
            "two_state_term_retraction_count",
            "ge",
            value,
            f"the unary term clone contains at least {value} two-state retractions",
        )
        for value in (1, 2, 4, 6)
    )
    atoms.extend(
        (
            _comparison_atom(
                "unary_permutation_count",
                "ge",
                2,
                "the unary term clone contains at least two permutations",
            ),
            _comparison_atom(
                "unary_permutation_count",
                "eq",
                6,
                "the unary term clone contains all six carrier permutations",
            ),
        )
    )
    ids = [atom.atom_id for atom in atoms]
    if len(ids) != len(set(ids)):
        raise AssertionError("duplicate atom identifiers")
    return tuple(atoms)


ATOM_SPECS = atom_vocabulary()
ATOM_BY_ID = {atom.atom_id: atom for atom in ATOM_SPECS}


def profile_with_orbit(record: atlas.OrbitRecord) -> dict[str, object]:
    profile = dict(record.profile)
    profile["orbit_size"] = record.orbit_size
    profile["stabilizer_size"] = record.stabilizer_size
    return profile


def operation_profiles(records: Sequence[atlas.OrbitRecord]) -> tuple[Mapping[str, object], ...]:
    profiles: list[Mapping[str, object] | None] = [None] * UNIVERSE_SIZE
    for record in records:
        profile = profile_with_orbit(record)
        for code in record.members:
            profiles[code] = profile
    if any(profile is None for profile in profiles):
        raise AssertionError("incomplete operation profile table")
    return tuple(profile for profile in profiles if profile is not None)


def build_extents(records: Sequence[atlas.OrbitRecord]) -> dict[str, int]:
    profiles = operation_profiles(records)
    extents: dict[str, int] = {}
    for atom in ATOM_SPECS:
        extent = 0
        for code, profile in enumerate(profiles):
            if atom.evaluate(profile):
                extent |= 1 << code
        extents[atom.atom_id] = extent
    return extents


def lowest_member(extent: int) -> int | None:
    if extent == 0:
        return None
    low_bit = extent & -extent
    return low_bit.bit_length() - 1


def extent_digest(extent: int) -> str:
    byte_length = (UNIVERSE_SIZE + 7) // 8
    return hashlib.sha256(extent.to_bytes(byte_length, "little")).hexdigest()


def statement_id(payload: Mapping[str, object]) -> str:
    canonical = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return "stmt_" + hashlib.sha256(canonical).hexdigest()[:20]


def equivalence_classes(extents: Mapping[str, int]) -> tuple[dict[str, object], ...]:
    grouped: dict[int, list[str]] = defaultdict(list)
    priority = {atom.atom_id: index for index, atom in enumerate(ATOM_SPECS)}
    for atom_id, extent in extents.items():
        grouped[extent].append(atom_id)
    classes = []
    for extent, aliases in grouped.items():
        aliases.sort(key=lambda atom_id: priority[atom_id])
        classes.append(
            {
                "canonical_atom": aliases[0],
                "aliases": aliases,
                "support": extent.bit_count(),
                "extent_sha256": extent_digest(extent),
            }
        )
    classes.sort(key=lambda row: priority[str(row["canonical_atom"])])
    return tuple(classes)


def canonical_map(classes: Sequence[Mapping[str, object]]) -> dict[str, str]:
    result: dict[str, str] = {}
    for row in classes:
        canonical = str(row["canonical_atom"])
        for alias in row["aliases"]:
            result[str(alias)] = canonical
    return result


def premise_extent(premises: Sequence[str], extents: Mapping[str, int]) -> int:
    extent = UNIVERSE_MASK
    for premise in premises:
        extent &= extents[premise]
    return extent


def evaluate_implication(
    premises: Sequence[str],
    target: str,
    extents: Mapping[str, int],
) -> dict[str, object]:
    if not premises:
        raise ValueError("at least one premise is required")
    unknown = [atom_id for atom_id in (*premises, target) if atom_id not in extents]
    if unknown:
        raise ValueError(f"unknown atoms: {unknown}")
    canonical_premises = tuple(sorted(set(premises)))
    source_extent = premise_extent(canonical_premises, extents)
    violations = source_extent & ~extents[target]
    support = source_extent.bit_count()
    violation_count = violations.bit_count()
    counterexample = lowest_member(violations)
    payload = {
        "kind": "implication",
        "premises": list(canonical_premises),
        "target": target,
    }
    return {
        "statement_id": statement_id(payload),
        **payload,
        "valid": support > 0 and violation_count == 0,
        "vacuous": support == 0,
        "support": support,
        "target_support": extents[target].bit_count(),
        "violation_count": violation_count,
        "minimal_counterexample_code": counterexample,
        "minimal_counterexample_table": (
            atlas.compact_table(atlas.decode_table(counterexample)) if counterexample is not None else None
        ),
    }


def atomic_implication_poset(
    canonical_atoms: Sequence[str],
    extents: Mapping[str, int],
) -> tuple[tuple[dict[str, object], ...], tuple[dict[str, object], ...]]:
    implications: list[dict[str, object]] = []
    strict_pairs: set[tuple[str, str]] = set()
    for source in canonical_atoms:
        for target in canonical_atoms:
            if source == target:
                continue
            source_extent = extents[source]
            if source_extent and source_extent & ~extents[target] == 0:
                row = evaluate_implication((source,), target, extents)
                implications.append(row)
                strict_pairs.add((source, target))
    covers: list[dict[str, object]] = []
    for source, target in sorted(strict_pairs):
        intermediate = any(
            middle not in (source, target)
            and (source, middle) in strict_pairs
            and (middle, target) in strict_pairs
            for middle in canonical_atoms
        )
        if not intermediate:
            covers.append(evaluate_implication((source,), target, extents))
    implications.sort(key=lambda row: (-int(row["support"]), row["premises"], row["target"]))
    covers.sort(key=lambda row: (-int(row["support"]), row["premises"], row["target"]))
    return tuple(implications), tuple(covers)


def proper_nonempty_subsets(values: tuple[str, ...]) -> Iterator[tuple[str, ...]]:
    for width in range(1, len(values)):
        yield from combinations(values, width)


def mine_minimal_rules(
    canonical_atoms: Sequence[str],
    extents: Mapping[str, int],
    maximum_width: int = MAX_PREMISE_WIDTH,
    minimum_support: int = MINIMUM_SUPPORT,
) -> tuple[dict[str, object], ...]:
    valid_cache: dict[tuple[tuple[str, ...], str], tuple[bool, int]] = {}

    def valid(premises: tuple[str, ...], target: str) -> tuple[bool, int]:
        key = (premises, target)
        if key not in valid_cache:
            extent = premise_extent(premises, extents)
            valid_cache[key] = (extent != 0 and extent & ~extents[target] == 0, extent.bit_count())
        return valid_cache[key]

    rules: list[dict[str, object]] = []
    atoms = tuple(canonical_atoms)
    for target in atoms:
        candidates = tuple(atom_id for atom_id in atoms if atom_id != target)
        for width in range(1, maximum_width + 1):
            for premises in combinations(candidates, width):
                holds, support = valid(premises, target)
                if not holds or support < minimum_support:
                    continue
                if any(valid(subset, target)[0] for subset in proper_nonempty_subsets(premises)):
                    continue
                row = evaluate_implication(premises, target, extents)
                row["minimal_premises"] = True
                row["premise_width"] = width
                row["compression_score"] = round(math.log2(support + 1) / width, 8)
                rules.append(row)
    rules.sort(
        key=lambda row: (
            int(row["premise_width"]),
            -float(row["compression_score"]),
            -int(row["support"]),
            row["premises"],
            row["target"],
        )
    )
    return tuple(rules)


def evaluated_training_traces(
    canonical_atoms: Sequence[str],
    extents: Mapping[str, int],
    exact_rules: Sequence[Mapping[str, object]],
) -> tuple[dict[str, object], ...]:
    """Return all width-one/two candidates plus exact width-three positives."""

    traces: dict[str, dict[str, object]] = {}
    atoms = tuple(canonical_atoms)
    for width in (1, 2):
        for premises in combinations(atoms, width):
            for target in atoms:
                if target in premises:
                    continue
                row = evaluate_implication(premises, target, extents)
                row["premise_width"] = width
                row["training_label"] = "theorem" if row["valid"] else "counterexample"
                traces[str(row["statement_id"])] = row
    for rule in exact_rules:
        if int(rule["premise_width"]) == 3:
            row = dict(rule)
            row["training_label"] = "theorem"
            traces[str(row["statement_id"])] = row
    return tuple(
        sorted(
            traces.values(),
            key=lambda row: (int(row["premise_width"]), row["premises"], row["target"]),
        )
    )


def hard_negative_memory(
    traces: Sequence[Mapping[str, object]],
    limit: int = 500,
) -> tuple[dict[str, object], ...]:
    false_rows = [row for row in traces if not bool(row["valid"]) and not bool(row["vacuous"])]
    false_rows.sort(
        key=lambda row: (
            int(row["violation_count"]),
            -int(row["support"]),
            int(row["premise_width"]),
            row["premises"],
            row["target"],
        )
    )
    return tuple(dict(row) for row in false_rows[:limit])


def counterexample_index(
    traces: Sequence[Mapping[str, object]],
    records: Sequence[atlas.OrbitRecord],
) -> tuple[dict[str, object], ...]:
    by_code: dict[int, list[str]] = defaultdict(list)
    for row in traces:
        code = row["minimal_counterexample_code"]
        if code is not None:
            by_code[int(code)].append(str(row["statement_id"]))
    orbit_lookup = {code: record for record in records for code in record.members}
    result = []
    for code, statements in by_code.items():
        record = orbit_lookup[code]
        result.append(
            {
                "code": code,
                "table": atlas.compact_table(atlas.decode_table(code)),
                "orbit_index": record.orbit_index,
                "canonical_representative": record.representative,
                "refuted_statement_count": len(statements),
                "statement_ids": sorted(statements),
            }
        )
    result.sort(key=lambda row: (-int(row["refuted_statement_count"]), int(row["code"])))
    return tuple(result)


def structural_laws(records: Sequence[atlas.OrbitRecord]) -> dict[str, object]:
    checks: list[dict[str, object]] = []

    def add(law_id: str, statement: str, passed: bool, witness: object = None) -> None:
        checks.append(
            {
                "law_id": law_id,
                "statement": statement,
                "passed": bool(passed),
                "witness": witness,
            }
        )

    add(
        "orbit_stabilizer",
        "orbit_size(u) * stabilizer_size(u) = 6",
        all(record.orbit_size * record.stabilizer_size == len(atlas.PERMUTATIONS) for record in records),
    )
    add(
        "functional_completeness_certificate",
        "functionally_complete iff full_unary_clone and surjective and essential_both",
        all(
            bool(record.profile["functionally_complete"])
            == (
                bool(record.profile["full_unary_clone"])
                and bool(record.profile["surjective"])
                and bool(record.profile["essential_both"])
            )
            for record in records
        ),
    )
    add(
        "simplicity_certificate",
        "simple iff nontrivial_congruence_count = 0",
        all(
            bool(record.profile["simple"])
            == (int(record.profile["nontrivial_congruence_count"]) == 0)
            for record in records
        ),
    )
    add(
        "unary_growth_monotone",
        "unary_clone_growth is nondecreasing and terminates at unary_clone_size",
        all(
            list(record.profile["unary_clone_growth"])
            == sorted(record.profile["unary_clone_growth"])
            and int(record.profile["unary_clone_growth"][-1]) == int(record.profile["unary_clone_size"])
            for record in records
        ),
    )
    add(
        "short_growth_monotone",
        "short unary and binary closure growth sequences are nondecreasing",
        all(
            list(record.profile["short_unary_growth"]) == sorted(record.profile["short_unary_growth"])
            and list(record.profile["short_binary_growth"]) == sorted(record.profile["short_binary_growth"])
            for record in records
        ),
    )
    add(
        "burnside_orbit_count",
        "Burnside fixed-point average equals 3,330 orbits",
        bool(atlas.burnside_certificate(records)["verified"]),
        atlas.burnside_certificate(records),
    )
    return {
        "version": __version__,
        "law_count": len(checks),
        "passed_count": sum(1 for row in checks if row["passed"]),
        "passed": all(row["passed"] for row in checks),
        "laws": checks,
    }


def grammar_report() -> dict[str, object]:
    return {
        "version": __version__,
        "grammar_name": "TPO finite typed conjecture grammar",
        "universe": "all 19,683 binary operations on a fixed three-element carrier",
        "productions": {
            "atom": [
                "BooleanFeature(field)",
                "IntegerComparison(field, eq, value)",
                "IntegerComparison(field, ge, value)",
            ],
            "premise": "And(atom_1, ..., atom_k), 1 <= k <= 3",
            "conjecture": "Implies(premise, atom)",
            "structural_law": [
                "ProductEquality(orbit_size, stabilizer_size, 6)",
                "DefinitionEquality(BooleanFeature, BooleanFormula)",
                "MonotoneGrowth(sequence_field)",
                "BurnsideFixedPointAverage",
            ],
        },
        "typing_rules": {
            "BooleanFeature": "field has Boolean semantics",
            "IntegerComparison": "field has integer semantics and comparison value is frozen",
            "And": "all children are atoms",
            "Implies": "premise is nonempty and target is one atom",
        },
        "atom_count": len(ATOM_SPECS),
        "atoms": [atom.as_dict() for atom in ATOM_SPECS],
        "claim_boundary": "Every compiled statement has exact finite semantics. The grammar does not certify novelty or generalization beyond order three.",
    }


def theorem_memory(records: Sequence[atlas.OrbitRecord]) -> dict[str, object]:
    extents = build_extents(records)
    classes = equivalence_classes(extents)
    aliases = canonical_map(classes)
    canonical_atoms = tuple(str(row["canonical_atom"]) for row in classes)
    atomic_all, atomic_covers = atomic_implication_poset(canonical_atoms, extents)
    rules = mine_minimal_rules(canonical_atoms, extents)
    width_counts = Counter(int(row["premise_width"]) for row in rules)

    definition_nodes = [
        {
            "node_id": "def_" + atom.atom_id,
            "node_type": "atom_definition",
            "atom": atom.as_dict(),
        }
        for atom in ATOM_SPECS
    ]
    theorem_nodes = [
        {
            "node_id": str(rule["statement_id"]),
            "node_type": "verified_implication",
            "premises": rule["premises"],
            "target": rule["target"],
            "support": rule["support"],
            "premise_width": rule["premise_width"],
        }
        for rule in rules
    ]
    dependency_edges = []
    for rule in rules:
        theorem_id = str(rule["statement_id"])
        dependency_edges.extend(
            {
                "source": "def_" + premise,
                "target": theorem_id,
                "relation": "premise_definition",
            }
            for premise in rule["premises"]
        )
        dependency_edges.append(
            {
                "source": "def_" + str(rule["target"]),
                "target": theorem_id,
                "relation": "target_definition",
            }
        )

    return {
        "version": __version__,
        "operation_count": UNIVERSE_SIZE,
        "raw_atom_count": len(ATOM_SPECS),
        "extensional_atom_count": len(classes),
        "equivalence_class_count": len(classes),
        "equivalence_classes": list(classes),
        "canonical_alias_map": aliases,
        "canonical_atoms": list(canonical_atoms),
        "atomic_implication_count": len(atomic_all),
        "atomic_cover_count": len(atomic_covers),
        "atomic_implications": list(atomic_all),
        "atomic_transitive_reduction": list(atomic_covers),
        "minimal_rule_count": len(rules),
        "minimal_rule_width_distribution": {str(key): value for key, value in sorted(width_counts.items())},
        "minimal_rules": list(rules),
        "proof_dependency_dag": {
            "node_count": len(definition_nodes) + len(theorem_nodes),
            "edge_count": len(dependency_edges),
            "nodes": definition_nodes + theorem_nodes,
            "edges": dependency_edges,
            "acyclic_by_construction": True,
            "semantics": "Definition nodes precede theorem nodes; semantic implication cycles are handled separately by extensional equivalence compression.",
        },
        "semantics": "All supports count labeled operations. Equivalent atoms are collapsed before implication-poset and minimal-premise mining.",
    }


def memory_summary(
    records: Sequence[atlas.OrbitRecord],
    memory: Mapping[str, object],
    traces: Sequence[Mapping[str, object]],
    hard_negatives: Sequence[Mapping[str, object]],
    counterexamples: Sequence[Mapping[str, object]],
    laws: Mapping[str, object],
) -> dict[str, object]:
    trace_labels = Counter(str(row["training_label"]) for row in traces)
    return {
        "version": __version__,
        "operation_count": UNIVERSE_SIZE,
        "orbit_count": len(records),
        "typed_atom_count": memory["raw_atom_count"],
        "extensional_atom_count": memory["extensional_atom_count"],
        "collapsed_alias_count": int(memory["raw_atom_count"]) - int(memory["extensional_atom_count"]),
        "atomic_implication_count": memory["atomic_implication_count"],
        "atomic_cover_count": memory["atomic_cover_count"],
        "minimal_rule_count": memory["minimal_rule_count"],
        "minimal_rule_width_distribution": memory["minimal_rule_width_distribution"],
        "training_trace_count": len(traces),
        "training_trace_label_distribution": dict(sorted(trace_labels.items())),
        "hard_negative_count": len(hard_negatives),
        "counterexample_operation_count": len(counterexamples),
        "structural_law_count": laws["law_count"],
        "all_structural_laws_passed": laws["passed"],
        "claim_boundary": {
            "computed": "typed finite statement semantics, extensional atom compression, exact implication poset, all minimal conjunction rules through width three, exact width-one/two training traces, and indexed counterexamples",
            "not_claimed": "a learned model, autonomous theorem selection, novelty against the literature, or validity beyond the three-element operation universe",
        },
    }


def audit_memory(
    records: Sequence[atlas.OrbitRecord],
    grammar: Mapping[str, object],
    memory: Mapping[str, object],
    traces: Sequence[Mapping[str, object]],
    counterexamples: Sequence[Mapping[str, object]],
    laws: Mapping[str, object],
    deep: bool = False,
) -> dict[str, object]:
    checks: list[dict[str, object]] = []

    def check(name: str, condition: bool, detail: object = None) -> None:
        checks.append({"name": name, "passed": bool(condition), "detail": detail})

    extents = build_extents(records)
    classes = equivalence_classes(extents)
    canonical_atoms = tuple(str(row["canonical_atom"]) for row in classes)
    check("grammar_version", grammar["version"] == __version__)
    check("atom_count", grammar["atom_count"] == len(ATOM_SPECS), grammar["atom_count"])
    check("unique_atom_ids", len(ATOM_BY_ID) == len(ATOM_SPECS))
    check("equivalence_partition", sum(len(row["aliases"]) for row in classes) == len(ATOM_SPECS))
    check("memory_class_count", memory["extensional_atom_count"] == len(classes))
    check("canonical_atoms_unique", len(canonical_atoms) == len(set(canonical_atoms)))

    atomic_ok = all(
        bool(evaluate_implication(tuple(row["premises"]), str(row["target"]), extents)["valid"])
        for row in memory["atomic_implications"]
    )
    check("atomic_implications_exact", atomic_ok, memory["atomic_implication_count"])

    covers = {(tuple(row["premises"])[0], str(row["target"])) for row in memory["atomic_transitive_reduction"]}
    all_pairs = {(tuple(row["premises"])[0], str(row["target"])) for row in memory["atomic_implications"]}
    cover_ok = all(
        not any(
            middle not in (source, target)
            and (source, middle) in all_pairs
            and (middle, target) in all_pairs
            for middle in canonical_atoms
        )
        for source, target in covers
    )
    check("atomic_transitive_reduction", cover_ok, len(covers))

    rules_ok = True
    minimal_ok = True
    for row in memory["minimal_rules"]:
        premises = tuple(row["premises"])
        target = str(row["target"])
        evaluated = evaluate_implication(premises, target, extents)
        if not evaluated["valid"] or evaluated["support"] != row["support"]:
            rules_ok = False
            break
        if any(evaluate_implication(subset, target, extents)["valid"] for subset in proper_nonempty_subsets(premises)):
            minimal_ok = False
            break
    check("minimal_rules_exact", rules_ok, memory["minimal_rule_count"])
    check("minimal_premises", minimal_ok)

    trace_ids = [str(row["statement_id"]) for row in traces]
    check("training_trace_ids_unique", len(trace_ids) == len(set(trace_ids)), len(trace_ids))
    trace_ok = all(
        bool(row["valid"])
        == bool(evaluate_implication(tuple(row["premises"]), str(row["target"]), extents)["valid"])
        for row in traces
    )
    check("training_trace_labels_exact", trace_ok)

    counter_index_ids = {statement_id for row in counterexamples for statement_id in row["statement_ids"]}
    false_trace_ids = {str(row["statement_id"]) for row in traces if row["minimal_counterexample_code"] is not None}
    check("counterexample_index_complete", counter_index_ids == false_trace_ids, len(counter_index_ids))
    check("structural_laws", bool(laws["passed"]), laws["passed_count"])

    if deep:
        sampled_rules = list(memory["minimal_rules"])[::37]
        sampled_rule_ids_ok = all(
            statement_id({
                "kind": "implication",
                "premises": list(row["premises"]),
                "target": row["target"],
            }) == row["statement_id"]
            for row in sampled_rules
        )
        check("deep_statement_id_sample", sampled_rule_ids_ok, len(sampled_rules))

        sampled_traces = tuple(traces)[::211]
        sampled_trace_ok = all(
            evaluate_implication(tuple(row["premises"]), str(row["target"]), extents)["statement_id"]
            == row["statement_id"]
            for row in sampled_traces
        )
        check("deep_trace_sample", sampled_trace_ok, len(sampled_traces))

        dag = memory["proof_dependency_dag"]
        definition_nodes = {node["node_id"] for node in dag["nodes"] if node["node_type"] == "atom_definition"}
        theorem_nodes = {node["node_id"] for node in dag["nodes"] if node["node_type"] == "verified_implication"}
        dag_ok = all(
            edge["source"] in definition_nodes and edge["target"] in theorem_nodes
            for edge in dag["edges"]
        )
        check("deep_dependency_dag", dag_ok, dag["edge_count"])

    return {
        "version": __version__,
        "deep": deep,
        "check_count": len(checks),
        "passed_count": sum(1 for row in checks if row["passed"]),
        "passed": all(row["passed"] for row in checks),
        "checks": checks,
    }


def write_json(path: Path, value: object) -> None:
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def write_jsonl(path: Path, rows: Iterable[Mapping[str, object]]) -> None:
    with path.open("w", encoding="utf-8", newline="\n") as handle:
        for row in rows:
            handle.write(json.dumps(row, sort_keys=True, separators=(",", ":")) + "\n")


def build(output_dir: Path, deep_audit: bool = False) -> dict[str, object]:
    output_dir.mkdir(parents=True, exist_ok=True)
    records = atlas.enumerate_orbits()
    grammar = grammar_report()
    memory = theorem_memory(records)
    extents = build_extents(records)
    canonical_atoms = tuple(str(value) for value in memory["canonical_atoms"])
    traces = evaluated_training_traces(canonical_atoms, extents, memory["minimal_rules"])
    hard_negatives = hard_negative_memory(traces)
    counterexamples = counterexample_index(traces, records)
    laws = structural_laws(records)
    summary = memory_summary(records, memory, traces, hard_negatives, counterexamples, laws)
    audit = audit_memory(records, grammar, memory, traces, counterexamples, laws, deep=deep_audit)

    write_json(output_dir / "RESULT_GRAMMAR.json", grammar)
    write_json(output_dir / "RESULT_THEOREM_MEMORY.json", memory)
    write_jsonl(output_dir / "RESULT_TRAINING_TRACES.jsonl", traces)
    write_json(output_dir / "RESULT_HARD_NEGATIVES.json", list(hard_negatives))
    write_json(output_dir / "RESULT_COUNTEREXAMPLE_INDEX.json", list(counterexamples))
    write_json(output_dir / "RESULT_STRUCTURAL_LAWS.json", laws)
    write_json(output_dir / "RESULT_MEMORY_SUMMARY.json", summary)
    write_json(output_dir / "RESULT_MEMORY_AUDIT.json", audit)
    return {
        "grammar": grammar,
        "memory": memory,
        "traces": traces,
        "hard_negatives": hard_negatives,
        "counterexamples": counterexamples,
        "laws": laws,
        "summary": summary,
        "audit": audit,
    }


def query_atom(atom_id: str) -> dict[str, object]:
    if atom_id not in ATOM_BY_ID:
        raise ValueError(f"unknown atom: {atom_id}")
    records = atlas.enumerate_orbits()
    extents = build_extents(records)
    classes = equivalence_classes(extents)
    aliases = canonical_map(classes)
    extent = extents[atom_id]
    return {
        "atom": ATOM_BY_ID[atom_id].as_dict(),
        "canonical_atom": aliases[atom_id],
        "support": extent.bit_count(),
        "extent_sha256": extent_digest(extent),
        "minimal_operation_code": lowest_member(extent),
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    subparsers = parser.add_subparsers(dest="command", required=True)

    build_parser = subparsers.add_parser("build", help="build frozen grammar, theorem memory, and training traces")
    build_parser.add_argument("--output-dir", type=Path, default=Path("."))
    build_parser.add_argument("--deep-audit", action="store_true")

    audit_parser = subparsers.add_parser("audit", help="run the exact memory audit")
    audit_parser.add_argument("--deep", action="store_true")

    query_parser = subparsers.add_parser("query-atom", help="inspect one typed atom")
    query_parser.add_argument("atom_id")

    implication_parser = subparsers.add_parser("evaluate", help="evaluate one implication exactly")
    implication_parser.add_argument("--premise", action="append", required=True)
    implication_parser.add_argument("--target", required=True)

    args = parser.parse_args()
    if args.command == "build":
        report = build(args.output_dir, deep_audit=args.deep_audit)
        print(json.dumps({"output_dir": str(args.output_dir), "passed": report["audit"]["passed"]}, indent=2))
        return 0 if report["audit"]["passed"] else 1
    if args.command == "audit":
        records = atlas.enumerate_orbits()
        grammar = grammar_report()
        memory = theorem_memory(records)
        extents = build_extents(records)
        traces = evaluated_training_traces(tuple(memory["canonical_atoms"]), extents, memory["minimal_rules"])
        counterexamples = counterexample_index(traces, records)
        laws = structural_laws(records)
        report = audit_memory(records, grammar, memory, traces, counterexamples, laws, deep=args.deep)
        print(json.dumps(report, indent=2, sort_keys=True))
        return 0 if report["passed"] else 1
    if args.command == "query-atom":
        print(json.dumps(query_atom(args.atom_id), indent=2, sort_keys=True))
        return 0
    if args.command == "evaluate":
        records = atlas.enumerate_orbits()
        extents = build_extents(records)
        print(json.dumps(evaluate_implication(args.premise, args.target, extents), indent=2, sort_keys=True))
        return 0
    raise AssertionError("unreachable")


if __name__ == "__main__":
    raise SystemExit(main())
