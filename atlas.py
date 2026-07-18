"""Complete moduli atlas of binary operations on a three-element carrier.

The module exhaustively enumerates all 3^9 binary tables, quotients them by
carrier relabeling under S_3, computes exact orbit/stabilizer and elementary
algebraic profiles, mines finite implications, and returns minimal
counterexamples for false one-premise conjectures.

Python 3.10+; standard library only.
"""
from __future__ import annotations

import argparse
import csv
import json
from collections import Counter, defaultdict
from dataclasses import dataclass
from functools import lru_cache
from itertools import combinations, permutations, product
from pathlib import Path
from typing import Iterable, Iterator, Mapping, Sequence

__version__ = "2.5.0"

ORDER = 3
TABLE_CELLS = ORDER * ORDER
OPERATION_COUNT = ORDER ** TABLE_CELLS
DISTINGUISHED_SEED_CODE = 2873
SHORT_TERM_HEIGHT = 2

Permutation = tuple[int, ...]
Table = tuple[int, ...]
Term = str | tuple["Term", "Term"]


@dataclass(frozen=True)
class OrbitRecord:
    orbit_index: int
    representative: int
    members: tuple[int, ...]
    stabilizer: tuple[Permutation, ...]
    profile: Mapping[str, object]

    @property
    def orbit_size(self) -> int:
        return len(self.members)

    @property
    def stabilizer_size(self) -> int:
        return len(self.stabilizer)


def decode_table(code: int, order: int = ORDER) -> Table:
    if not 0 <= code < order ** (order * order):
        raise ValueError("operation code outside universe")
    return tuple((code // (order ** i)) % order for i in range(order * order))


def encode_table(table: Sequence[int], order: int = ORDER) -> int:
    if len(table) != order * order:
        raise ValueError("wrong table length")
    code = 0
    factor = 1
    for value in table:
        if not 0 <= value < order:
            raise ValueError("table value outside carrier")
        code += value * factor
        factor *= order
    return code


def compact_table(table: Sequence[int], order: int = ORDER) -> str:
    return "/".join(
        "".join(str(value) for value in table[start : start + order])
        for start in range(0, len(table), order)
    )


def operation_value(table: Sequence[int], left: int, right: int, order: int = ORDER) -> int:
    return table[order * left + right]


def inverse_permutation(permutation: Sequence[int]) -> Permutation:
    values = tuple(permutation)
    if sorted(values) != list(range(len(values))):
        raise ValueError("not a permutation")
    inverse = [0] * len(values)
    for old, new in enumerate(values):
        inverse[new] = old
    return tuple(inverse)


PERMUTATIONS: tuple[Permutation, ...] = tuple(permutations(range(ORDER)))
INVERSES: dict[Permutation, Permutation] = {p: inverse_permutation(p) for p in PERMUTATIONS}


def conjugate_table(table: Sequence[int], permutation: Permutation, order: int = ORDER) -> Table:
    inverse = INVERSES[permutation]
    return tuple(
        permutation[operation_value(table, inverse[a], inverse[b], order)]
        for a, b in product(range(order), repeat=2)
    )


def conjugate_code(code: int, permutation: Permutation) -> int:
    return encode_table(conjugate_table(decode_table(code), permutation))


@lru_cache(maxsize=None)
def orbit_codes(code: int) -> tuple[int, ...]:
    return tuple(sorted({conjugate_code(code, p) for p in PERMUTATIONS}))


@lru_cache(maxsize=None)
def canonical_code(code: int) -> int:
    return min(orbit_codes(code))


@lru_cache(maxsize=None)
def stabilizer(code: int) -> tuple[Permutation, ...]:
    table = decode_table(code)
    return tuple(p for p in PERMUTATIONS if conjugate_table(table, p) == table)


def is_commutative(table: Sequence[int]) -> bool:
    return all(operation_value(table, a, b) == operation_value(table, b, a) for a in range(ORDER) for b in range(ORDER))


def is_associative(table: Sequence[int]) -> bool:
    return all(
        operation_value(table, operation_value(table, a, b), c)
        == operation_value(table, a, operation_value(table, b, c))
        for a, b, c in product(range(ORDER), repeat=3)
    )


def is_idempotent(table: Sequence[int]) -> bool:
    return all(operation_value(table, a, a) == a for a in range(ORDER))


def is_conservative(table: Sequence[int]) -> bool:
    return all(operation_value(table, a, b) in (a, b) for a, b in product(range(ORDER), repeat=2))


def is_medial(table: Sequence[int]) -> bool:
    return all(
        operation_value(
            table,
            operation_value(table, a, b),
            operation_value(table, c, d),
        )
        == operation_value(
            table,
            operation_value(table, a, c),
            operation_value(table, b, d),
        )
        for a, b, c, d in product(range(ORDER), repeat=4)
    )


def essential_arguments(table: Sequence[int]) -> tuple[bool, bool]:
    left = any(
        operation_value(table, a, b) != operation_value(table, aa, b)
        for a, aa, b in product(range(ORDER), repeat=3)
    )
    right = any(
        operation_value(table, a, b) != operation_value(table, a, bb)
        for a, b, bb in product(range(ORDER), repeat=3)
    )
    return left, right


def identity_elements(table: Sequence[int]) -> tuple[tuple[int, ...], tuple[int, ...], tuple[int, ...]]:
    left = tuple(e for e in range(ORDER) if all(operation_value(table, e, x) == x for x in range(ORDER)))
    right = tuple(e for e in range(ORDER) if all(operation_value(table, x, e) == x for x in range(ORDER)))
    two_sided = tuple(e for e in left if e in right)
    return left, right, two_sided


def zero_elements(table: Sequence[int]) -> tuple[int, ...]:
    return tuple(
        z
        for z in range(ORDER)
        if all(operation_value(table, z, x) == z and operation_value(table, x, z) == z for x in range(ORDER))
    )


def is_quasigroup(table: Sequence[int]) -> bool:
    target = set(range(ORDER))
    rows = all(set(table[ORDER * a : ORDER * (a + 1)]) == target for a in range(ORDER))
    columns = all({operation_value(table, a, b) for a in range(ORDER)} == target for b in range(ORDER))
    return rows and columns


def is_group_operation(table: Sequence[int]) -> bool:
    if not is_associative(table):
        return False
    _left, _right, identities = identity_elements(table)
    if not identities:
        return False
    e = identities[0]
    return all(
        any(operation_value(table, a, b) == e and operation_value(table, b, a) == e for b in range(ORDER))
        for a in range(ORDER)
    )


def closed_subsets(table: Sequence[int]) -> tuple[tuple[int, ...], ...]:
    subsets = []
    for mask in range(1, 1 << ORDER):
        subset = tuple(i for i in range(ORDER) if mask & (1 << i))
        if all(operation_value(table, a, b) in subset for a in subset for b in subset):
            subsets.append(subset)
    return tuple(subsets)


TWO_BLOCK_PARTITIONS: tuple[tuple[int, ...], ...] = (
    (0, 0, 1),
    (0, 1, 0),
    (0, 1, 1),
)


def partition_is_congruence(table: Sequence[int], labels: Sequence[int]) -> bool:
    for a, aa, b, bb in product(range(ORDER), repeat=4):
        if labels[a] == labels[aa] and labels[b] == labels[bb]:
            if labels[operation_value(table, a, b)] != labels[operation_value(table, aa, bb)]:
                return False
    return True


def nontrivial_congruences(table: Sequence[int]) -> tuple[tuple[int, ...], ...]:
    return tuple(labels for labels in TWO_BLOCK_PARTITIONS if partition_is_congruence(table, labels))


def projection(arity: int, variable: int) -> tuple[int, ...]:
    return tuple(values[variable] for values in product(range(ORDER), repeat=arity))


def apply_table_pointwise(table: Sequence[int], left: Sequence[int], right: Sequence[int]) -> tuple[int, ...]:
    return tuple(operation_value(table, a, b) for a, b in zip(left, right))


def term_text(term: Term) -> str:
    if isinstance(term, str):
        return term
    return f"w({term_text(term[0])},{term_text(term[1])})"


def closure_with_witness(table: Sequence[int], arity: int, maximum_height: int | None = None) -> tuple[dict[tuple[int, ...], tuple[int, Term]], tuple[int, ...]]:
    names = tuple(f"x{i}" for i in range(arity))
    known: dict[tuple[int, ...], tuple[int, Term]] = {
        projection(arity, i): (0, names[i]) for i in range(arity)
    }
    growth = [len(known)]
    height = 0
    while maximum_height is None or height < maximum_height:
        height += 1
        previous = tuple(known.items())
        candidates: dict[tuple[int, ...], Term] = {}
        for left, (_hl, left_term) in previous:
            for right, (_hr, right_term) in previous:
                result = apply_table_pointwise(table, left, right)
                if result not in known:
                    candidate = (left_term, right_term)
                    old = candidates.get(result)
                    if old is None or term_text(candidate) < term_text(old):
                        candidates[result] = candidate
        if not candidates:
            break
        for result, candidate in sorted(candidates.items()):
            known[result] = (height, candidate)
        growth.append(len(known))
    return known, tuple(growth)


def compose_unary(mapping: Sequence[int], value: int) -> int:
    return mapping[value]


def unary_image(mapping: Sequence[int]) -> tuple[int, ...]:
    return tuple(sorted(set(mapping)))


def unary_is_idempotent(mapping: Sequence[int]) -> bool:
    return all(compose_unary(mapping, compose_unary(mapping, x)) == compose_unary(mapping, x) for x in range(ORDER))


def restriction_is_semilattice(binary: Sequence[int], subset: Sequence[int]) -> bool:
    values = tuple(subset)
    if not all(operation_value(binary, a, b) in values for a in values for b in values):
        return False
    if not all(operation_value(binary, a, a) == a for a in values):
        return False
    if not all(operation_value(binary, a, b) == operation_value(binary, b, a) for a in values for b in values):
        return False
    return all(
        operation_value(binary, operation_value(binary, a, b), c)
        == operation_value(binary, a, operation_value(binary, b, c))
        for a, b, c in product(values, repeat=3)
    )


def first_full_semilattice_witness(binary_terms: Mapping[tuple[int, ...], tuple[int, Term]]) -> dict[str, object] | None:
    for function, (height, term) in sorted(binary_terms.items(), key=lambda item: (item[1][0], term_text(item[1][1]), item[0])):
        if is_idempotent(function) and is_commutative(function) and is_associative(function):
            return {"height": height, "term": term_text(term), "table": compact_table(function)}
    return None


def first_group_witness(binary_terms: Mapping[tuple[int, ...], tuple[int, Term]]) -> dict[str, object] | None:
    for function, (height, term) in sorted(binary_terms.items(), key=lambda item: (item[1][0], term_text(item[1][1]), item[0])):
        if is_group_operation(function):
            return {"height": height, "term": term_text(term), "table": compact_table(function)}
    return None


def first_quasigroup_witness(binary_terms: Mapping[tuple[int, ...], tuple[int, Term]]) -> dict[str, object] | None:
    for function, (height, term) in sorted(binary_terms.items(), key=lambda item: (item[1][0], term_text(item[1][1]), item[0])):
        if is_quasigroup(function):
            return {"height": height, "term": term_text(term), "table": compact_table(function)}
    return None


def first_short_meet_bridge(
    unary_terms: Mapping[tuple[int, ...], tuple[int, Term]],
    binary_terms: Mapping[tuple[int, ...], tuple[int, Term]],
) -> dict[str, object] | None:
    retractions = [
        (mapping, data)
        for mapping, data in unary_terms.items()
        if unary_is_idempotent(mapping) and len(unary_image(mapping)) == 2
    ]
    retractions.sort(key=lambda item: (item[1][0], term_text(item[1][1]), item[0]))
    binaries = sorted(binary_terms.items(), key=lambda item: (item[1][0], term_text(item[1][1]), item[0]))
    for mapping, (r_height, r_term) in retractions:
        subset = unary_image(mapping)
        for binary, (m_height, m_term) in binaries:
            if restriction_is_semilattice(binary, subset):
                return {
                    "retraction_height": r_height,
                    "retraction_term": term_text(r_term),
                    "retraction": list(mapping),
                    "image": list(subset),
                    "meet_height": m_height,
                    "meet_term": term_text(m_term),
                    "meet_table": compact_table(binary),
                }
    return None


def operation_profile(code: int, short_height: int = SHORT_TERM_HEIGHT) -> dict[str, object]:
    table = decode_table(code)
    outputs = set(table)
    left_essential, right_essential = essential_arguments(table)
    left_ids, right_ids, identities = identity_elements(table)
    zeros = zero_elements(table)
    associative = is_associative(table)
    commutative = is_commutative(table)
    idempotent = is_idempotent(table)
    quasigroup = is_quasigroup(table)
    group = is_group_operation(table) if associative and identities else False
    closed = closed_subsets(table)
    congruences = nontrivial_congruences(table)

    unary_all, unary_growth = closure_with_witness(table, 1, None)
    unary_short, unary_short_growth = closure_with_witness(table, 1, short_height)
    binary_short, binary_short_growth = closure_with_witness(table, 2, short_height)

    proper_retractions = [
        mapping
        for mapping in unary_all
        if unary_is_idempotent(mapping) and len(unary_image(mapping)) < ORDER
    ]
    two_state_retractions = [mapping for mapping in proper_retractions if len(unary_image(mapping)) == 2]
    constants = [mapping for mapping in unary_all if len(unary_image(mapping)) == 1]
    unary_permutations = [mapping for mapping in unary_all if len(set(mapping)) == ORDER]

    full_unary = len(unary_all) == ORDER ** ORDER
    functionally_complete = full_unary and len(outputs) == ORDER and left_essential and right_essential
    bridge = first_short_meet_bridge(unary_short, binary_short)
    semilattice_witness = first_full_semilattice_witness(binary_short)
    group_witness = first_group_witness(binary_short)
    quasigroup_witness = first_quasigroup_witness(binary_short)

    is_left_projection = table == projection(2, 0)
    is_right_projection = table == projection(2, 1)
    is_constant = len(outputs) == 1
    monoid = associative and bool(identities)
    semilattice = associative and commutative and idempotent

    return {
        "code": code,
        "table": compact_table(table),
        "output_size": len(outputs),
        "surjective": len(outputs) == ORDER,
        "left_essential": left_essential,
        "right_essential": right_essential,
        "essential_both": left_essential and right_essential,
        "constant": is_constant,
        "left_projection": is_left_projection,
        "right_projection": is_right_projection,
        "commutative": commutative,
        "associative": associative,
        "idempotent": idempotent,
        "conservative": is_conservative(table),
        "medial": is_medial(table),
        "quasigroup": quasigroup,
        "semigroup": associative,
        "monoid": monoid,
        "group": group,
        "band": associative and idempotent,
        "semilattice": semilattice,
        "left_identities": list(left_ids),
        "right_identities": list(right_ids),
        "identities": list(identities),
        "zeros": list(zeros),
        "proper_subalgebra_count": sum(1 for subset in closed if len(subset) < ORDER),
        "singleton_subalgebra_count": sum(1 for subset in closed if len(subset) == 1),
        "two_element_subalgebra_count": sum(1 for subset in closed if len(subset) == 2),
        "nontrivial_congruence_count": len(congruences),
        "simple": len(congruences) == 0,
        "unary_clone_size": len(unary_all),
        "unary_clone_growth": list(unary_growth),
        "full_unary_clone": full_unary,
        "unary_constant_count": len(constants),
        "unary_permutation_count": len(unary_permutations),
        "proper_term_retraction_count": len(proper_retractions),
        "two_state_term_retraction_count": len(two_state_retractions),
        "has_two_state_term_retraction": bool(two_state_retractions),
        "functionally_complete": functionally_complete,
        "slupecki_certificate": functionally_complete,
        "short_term_height": short_height,
        "short_unary_closure_size": len(unary_short),
        "short_unary_growth": list(unary_short_growth),
        "short_binary_closure_size": len(binary_short),
        "short_binary_growth": list(binary_short_growth),
        "short_two_state_meet_bridge": bridge,
        "has_short_two_state_meet_bridge": bridge is not None,
        "short_full_semilattice": semilattice_witness,
        "has_short_full_semilattice": semilattice_witness is not None,
        "short_group": group_witness,
        "has_short_group": group_witness is not None,
        "short_quasigroup": quasigroup_witness,
        "has_short_quasigroup": quasigroup_witness is not None,
    }


@lru_cache(maxsize=2)
def enumerate_orbits(short_height: int = SHORT_TERM_HEIGHT) -> tuple[OrbitRecord, ...]:
    unseen = set(range(OPERATION_COUNT))
    records: list[OrbitRecord] = []
    while unseen:
        representative = min(unseen)
        members = orbit_codes(representative)
        unseen.difference_update(members)
        profile = operation_profile(representative, short_height)
        profile = dict(profile)
        profile["rigid"] = len(stabilizer(representative)) == 1
        records.append(
            OrbitRecord(
                orbit_index=len(records),
                representative=representative,
                members=members,
                stabilizer=stabilizer(representative),
                profile=profile,
            )
        )
    return tuple(records)


BOOLEAN_FEATURES: tuple[str, ...] = (
    "constant",
    "left_projection",
    "right_projection",
    "commutative",
    "associative",
    "idempotent",
    "conservative",
    "medial",
    "surjective",
    "essential_both",
    "quasigroup",
    "semigroup",
    "monoid",
    "group",
    "band",
    "semilattice",
    "simple",
    "rigid",
    "full_unary_clone",
    "has_two_state_term_retraction",
    "functionally_complete",
    "has_short_two_state_meet_bridge",
    "has_short_full_semilattice",
    "has_short_group",
    "has_short_quasigroup",
)


def weighted_operations(records: Sequence[OrbitRecord]) -> Iterator[tuple[int, Mapping[str, object]]]:
    for record in records:
        for code in record.members:
            yield code, record.profile


def implication_holds(records: Sequence[OrbitRecord], premises: Sequence[str], target: str) -> tuple[bool, int, int | None]:
    support = 0
    counterexample: int | None = None
    for record in records:
        profile = record.profile
        if all(bool(profile[p]) for p in premises):
            support += record.orbit_size
            if not bool(profile[target]) and counterexample is None:
                counterexample = min(record.members)
    return counterexample is None and support > 0, support, counterexample


def mine_implications(records: Sequence[OrbitRecord], minimum_support: int = 2) -> dict[str, object]:
    exact: list[dict[str, object]] = []
    single_truth: dict[tuple[str, str], bool] = {}
    false_singles: list[dict[str, object]] = []

    for premise in BOOLEAN_FEATURES:
        for target in BOOLEAN_FEATURES:
            if premise == target:
                continue
            valid, support, counterexample = implication_holds(records, (premise,), target)
            single_truth[(premise, target)] = valid
            if valid and support >= minimum_support:
                exact.append({"premises": [premise], "target": target, "support": support})
            elif support >= minimum_support and counterexample is not None:
                false_singles.append(
                    {
                        "premises": [premise],
                        "target": target,
                        "support": support,
                        "minimal_counterexample_code": counterexample,
                        "minimal_counterexample_table": compact_table(decode_table(counterexample)),
                    }
                )

    for left, right in combinations(BOOLEAN_FEATURES, 2):
        for target in BOOLEAN_FEATURES:
            if target in (left, right):
                continue
            valid, support, _counterexample = implication_holds(records, (left, right), target)
            if not valid or support < minimum_support:
                continue
            if single_truth.get((left, target), False) or single_truth.get((right, target), False):
                continue
            exact.append({"premises": [left, right], "target": target, "support": support})

    exact.sort(key=lambda row: (len(row["premises"]), -int(row["support"]), row["premises"], row["target"]))
    false_singles.sort(key=lambda row: (row["premises"], row["target"]))
    return {
        "feature_vocabulary": list(BOOLEAN_FEATURES),
        "minimum_support": minimum_support,
        "exact_irredundant_implications": exact,
        "exact_implication_count": len(exact),
        "false_single_premise_conjectures": false_singles,
        "false_single_premise_count": len(false_singles),
        "semantics": "All implications are exact over all 19,683 binary operations. Two-premise implications are omitted when either premise alone already implies the target.",
    }


def fixed_operation_count(permutation: Permutation) -> int:
    return sum(1 for code in range(OPERATION_COUNT) if conjugate_code(code, permutation) == code)


def burnside_certificate(records: Sequence[OrbitRecord]) -> dict[str, object]:
    fixed = {"".join(map(str, p)): fixed_operation_count(p) for p in PERMUTATIONS}
    numerator = sum(fixed.values())
    return {
        "group_order": len(PERMUTATIONS),
        "fixed_operation_counts": fixed,
        "fixed_count_sum": numerator,
        "orbit_count_from_burnside": numerator // len(PERMUTATIONS),
        "enumerated_orbit_count": len(records),
        "verified": numerator % len(PERMUTATIONS) == 0 and numerator // len(PERMUTATIONS) == len(records),
    }


def distribution(records: Sequence[OrbitRecord], key: str) -> dict[str, int]:
    counts: Counter[str] = Counter()
    for record in records:
        value = record.profile[key]
        if isinstance(value, list):
            label = json.dumps(value, separators=(",", ":"))
        else:
            label = str(value)
        counts[label] += record.orbit_size
    return dict(sorted(counts.items(), key=lambda item: item[0]))


def atlas_summary(records: Sequence[OrbitRecord], conjectures: Mapping[str, object] | None = None) -> dict[str, object]:
    seed_rep = canonical_code(DISTINGUISHED_SEED_CODE)
    seed_record = next(record for record in records if record.representative == seed_rep)
    property_counts = {
        feature: sum(record.orbit_size for record in records if bool(record.profile[feature]))
        for feature in BOOLEAN_FEATURES
    }
    property_orbit_counts = {
        feature: sum(1 for record in records if bool(record.profile[feature]))
        for feature in BOOLEAN_FEATURES
    }
    selected_intersections: dict[str, dict[str, int]] = {}
    for left, right in (
        ("functionally_complete", "has_short_two_state_meet_bridge"),
        ("functionally_complete", "has_short_full_semilattice"),
        ("functionally_complete", "has_short_group"),
        ("functionally_complete", "has_short_quasigroup"),
    ):
        label = f"{left}_and_{right}"
        selected_intersections[label] = {
            "labeled_operations": sum(
                record.orbit_size
                for record in records
                if bool(record.profile[left]) and bool(record.profile[right])
            ),
            "orbits": sum(
                1
                for record in records
                if bool(record.profile[left]) and bool(record.profile[right])
            ),
        }
    orbit_size_distribution = Counter(record.orbit_size for record in records)
    stabilizer_distribution = Counter(record.stabilizer_size for record in records)
    return {
        "version": __version__,
        "carrier_order": ORDER,
        "operation_count": OPERATION_COUNT,
        "relabeling_group": "S_3",
        "relabeling_group_order": len(PERMUTATIONS),
        "orbit_count": len(records),
        "orbit_size_distribution": {str(k): v for k, v in sorted(orbit_size_distribution.items())},
        "stabilizer_size_distribution": {str(k): v for k, v in sorted(stabilizer_distribution.items())},
        "burnside": burnside_certificate(records),
        "property_counts_over_labeled_operations": property_counts,
        "property_counts_over_orbits": property_orbit_counts,
        "selected_intersections": selected_intersections,
        "unary_clone_size_distribution": distribution(records, "unary_clone_size"),
        "short_binary_closure_size_distribution": distribution(records, "short_binary_closure_size"),
        "distinguished_seed": {
            "code": DISTINGUISHED_SEED_CODE,
            "table": compact_table(decode_table(DISTINGUISHED_SEED_CODE)),
            "canonical_representative": seed_rep,
            "orbit_index": seed_record.orbit_index,
            "orbit_size": seed_record.orbit_size,
            "stabilizer_size": seed_record.stabilizer_size,
            "profile": seed_record.profile,
        },
        "conjecture_mining": {
            "exact_implication_count": conjectures["exact_implication_count"] if conjectures else None,
            "false_single_premise_count": conjectures["false_single_premise_count"] if conjectures else None,
        },
        "claim_boundary": {
            "computed": "complete finite atlas, exact S_3 quotient, finite property profiles, bounded-height term bridges, and finite implication mining",
            "not_claimed": "classification of all clones on three elements, unbounded derived-theory discovery, or autonomous mathematical intelligence",
        },
    }


def audit(records: Sequence[OrbitRecord], conjectures: Mapping[str, object], deep: bool = False) -> dict[str, object]:
    checks: list[dict[str, object]] = []

    def check(name: str, condition: bool, detail: object = None) -> None:
        checks.append({"name": name, "passed": bool(condition), "detail": detail})

    members = [code for record in records for code in record.members]
    check("complete_partition", sorted(members) == list(range(OPERATION_COUNT)), len(members))
    check("unique_partition", len(set(members)) == OPERATION_COUNT)
    check("canonical_representatives", all(record.representative == min(record.members) for record in records))
    check("orbit_stabilizer", all(record.orbit_size * record.stabilizer_size == len(PERMUTATIONS) for record in records))
    check("orbit_sizes", all(record.orbit_size in (1, 2, 3, 6) for record in records))
    burnside = burnside_certificate(records)
    check("burnside", bool(burnside["verified"]), burnside)
    seed = next(record for record in records if DISTINGUISHED_SEED_CODE in record.members)
    check("seed_found", seed.profile["table"] == compact_table(decode_table(seed.representative)))
    check("seed_rigid", seed.stabilizer_size == 1)
    check("seed_functionally_complete", bool(seed.profile["functionally_complete"]))
    check("seed_short_meet_bridge", bool(seed.profile["has_short_two_state_meet_bridge"]))

    implications = conjectures["exact_irredundant_implications"]
    implication_ok = True
    for row in implications:
        valid, support, _ = implication_holds(records, tuple(row["premises"]), str(row["target"]))
        if not valid or support != row["support"]:
            implication_ok = False
            break
    check("exact_implications", implication_ok, len(implications))

    false_rows = conjectures["false_single_premise_conjectures"]
    counterexamples_ok = True
    for row in false_rows:
        code = int(row["minimal_counterexample_code"])
        record = next(r for r in records if code in r.members)
        premise = str(row["premises"][0])
        target = str(row["target"])
        if not bool(record.profile[premise]) or bool(record.profile[target]):
            counterexamples_ok = False
            break
    check("counterexamples", counterexamples_ok, len(false_rows))

    if deep:
        elementary_keys = (
            "constant", "left_projection", "right_projection", "commutative",
            "associative", "idempotent", "conservative", "medial",
            "surjective", "essential_both", "quasigroup", "semigroup",
            "monoid", "group", "band", "semilattice", "simple", "rigid",
        )
        invariance_ok = True
        for record in records:
            base = record.profile
            for member in record.members:
                table = decode_table(member)
                left_essential, right_essential = essential_arguments(table)
                associative = is_associative(table)
                commutative = is_commutative(table)
                idempotent = is_idempotent(table)
                _left_ids, _right_ids, identities = identity_elements(table)
                candidate = {
                    "constant": len(set(table)) == 1,
                    "left_projection": table == projection(2, 0),
                    "right_projection": table == projection(2, 1),
                    "commutative": commutative,
                    "associative": associative,
                    "idempotent": idempotent,
                    "conservative": is_conservative(table),
                    "medial": is_medial(table),
                    "surjective": len(set(table)) == ORDER,
                    "essential_both": left_essential and right_essential,
                    "quasigroup": is_quasigroup(table),
                    "semigroup": associative,
                    "monoid": associative and bool(identities),
                    "group": is_group_operation(table) if associative and identities else False,
                    "band": associative and idempotent,
                    "semilattice": associative and commutative and idempotent,
                    "simple": len(nontrivial_congruences(table)) == 0,
                    "rigid": len(stabilizer(member)) == 1,
                }
                if any(bool(base[key]) != bool(candidate[key]) for key in elementary_keys):
                    invariance_ok = False
                    break
            if not invariance_ok:
                break
        check("deep_elementary_profile_isomorphism_invariance", invariance_ok)

        sampled_indices = sorted({0, len(records) - 1, *(range(0, len(records), 53))})
        if seed.orbit_index not in sampled_indices:
            sampled_indices.append(seed.orbit_index)
        sampled_indices = sorted(set(sampled_indices))
        full_profile_ok = True
        term_keys = (
            "full_unary_clone", "has_two_state_term_retraction",
            "functionally_complete", "has_short_two_state_meet_bridge",
            "has_short_full_semilattice", "has_short_group",
            "has_short_quasigroup",
        )
        for index in sampled_indices:
            record = records[index]
            for member in record.members:
                candidate = operation_profile(member)
                if any(bool(record.profile[key]) != bool(candidate[key]) for key in term_keys):
                    full_profile_ok = False
                    break
            if not full_profile_ok:
                break
        check("deep_term_profile_sample_invariance", full_profile_ok, len(sampled_indices))

        canonical_ok = all(canonical_code(code) in orbit_codes(code) for code in range(OPERATION_COUNT))
        check("deep_canonical_map", canonical_ok)

    return {
        "version": __version__,
        "deep": deep,
        "check_count": len(checks),
        "passed_count": sum(1 for row in checks if row["passed"]),
        "passed": all(row["passed"] for row in checks),
        "checks": checks,
    }


def orbit_rows(records: Sequence[OrbitRecord]) -> Iterator[dict[str, object]]:
    scalar_keys = [
        "table", "output_size", "surjective", "left_essential", "right_essential", "essential_both",
        "constant", "left_projection", "right_projection", "commutative", "associative", "idempotent",
        "conservative", "medial", "quasigroup", "semigroup", "monoid", "group", "band", "semilattice",
        "proper_subalgebra_count", "singleton_subalgebra_count", "two_element_subalgebra_count",
        "nontrivial_congruence_count", "simple", "unary_clone_size", "full_unary_clone",
        "unary_constant_count", "unary_permutation_count", "proper_term_retraction_count",
        "two_state_term_retraction_count", "has_two_state_term_retraction", "functionally_complete",
        "short_unary_closure_size", "short_binary_closure_size", "has_short_two_state_meet_bridge",
        "has_short_full_semilattice", "has_short_group", "has_short_quasigroup", "rigid",
    ]
    for record in records:
        row: dict[str, object] = {
            "orbit_index": record.orbit_index,
            "representative": record.representative,
            "orbit_size": record.orbit_size,
            "stabilizer_size": record.stabilizer_size,
            "members": " ".join(map(str, record.members)),
            "stabilizer": " ".join("".join(map(str, p)) for p in record.stabilizer),
        }
        for key in scalar_keys:
            row[key] = record.profile[key]
        row["unary_clone_growth"] = json.dumps(record.profile["unary_clone_growth"], separators=(",", ":"))
        row["short_binary_growth"] = json.dumps(record.profile["short_binary_growth"], separators=(",", ":"))
        bridge = record.profile["short_two_state_meet_bridge"]
        row["short_meet_bridge"] = json.dumps(bridge, sort_keys=True, separators=(",", ":")) if bridge else ""
        yield row


def operation_rows(records: Sequence[OrbitRecord]) -> Iterator[dict[str, object]]:
    lookup: dict[int, OrbitRecord] = {member: record for record in records for member in record.members}
    for code in range(OPERATION_COUNT):
        record = lookup[code]
        yield {
            "code": code,
            "table": compact_table(decode_table(code)),
            "orbit_index": record.orbit_index,
            "canonical_representative": record.representative,
            "orbit_size": record.orbit_size,
            "stabilizer_size": record.stabilizer_size,
        }


def write_json(path: Path, value: object) -> None:
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def write_csv(path: Path, rows: Iterable[Mapping[str, object]]) -> None:
    iterator = iter(rows)
    try:
        first = next(iterator)
    except StopIteration:
        path.write_text("", encoding="utf-8")
        return
    with path.open("w", newline="", encoding="utf-8") as handle:
        writer = csv.DictWriter(handle, fieldnames=list(first))
        writer.writeheader()
        writer.writerow(first)
        writer.writerows(iterator)


def build(output_dir: Path, deep_audit: bool = False) -> dict[str, object]:
    output_dir.mkdir(parents=True, exist_ok=True)
    records = enumerate_orbits()
    conjectures = mine_implications(records)
    summary = atlas_summary(records, conjectures)
    audit_report = audit(records, conjectures, deep=deep_audit)
    write_json(output_dir / "RESULT_ATLAS_SUMMARY.json", summary)
    write_json(output_dir / "RESULT_CONJECTURES.json", conjectures)
    write_json(output_dir / "RESULT_ATLAS_AUDIT.json", audit_report)
    write_csv(output_dir / "RESULT_ORBITS.csv", orbit_rows(records))
    write_csv(output_dir / "RESULT_OPERATIONS.csv", operation_rows(records))
    return {"summary": summary, "conjectures": conjectures, "audit": audit_report}


def query_code(code: int) -> dict[str, object]:
    if not 0 <= code < OPERATION_COUNT:
        raise ValueError("operation code outside universe")
    representative = canonical_code(code)
    return {
        "code": code,
        "table": compact_table(decode_table(code)),
        "canonical_representative": representative,
        "orbit": list(orbit_codes(code)),
        "stabilizer": [list(p) for p in stabilizer(code)],
        "profile": operation_profile(code),
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    subparsers = parser.add_subparsers(dest="command", required=True)

    build_parser = subparsers.add_parser("build", help="build the complete atlas and frozen reports")
    build_parser.add_argument("--output-dir", type=Path, default=Path("."))
    build_parser.add_argument("--deep-audit", action="store_true")

    audit_parser = subparsers.add_parser("audit", help="run the exact atlas audit")
    audit_parser.add_argument("--deep", action="store_true")

    query_parser = subparsers.add_parser("query", help="inspect one operation code")
    query_parser.add_argument("code", type=int)

    args = parser.parse_args()
    if args.command == "build":
        report = build(args.output_dir, args.deep_audit)
        print(json.dumps({"output_dir": str(args.output_dir), "passed": report["audit"]["passed"]}, indent=2))
        return 0 if report["audit"]["passed"] else 1
    if args.command == "audit":
        records = enumerate_orbits()
        conjectures = mine_implications(records)
        report = audit(records, conjectures, deep=args.deep)
        print(json.dumps(report, indent=2, sort_keys=True))
        return 0 if report["passed"] else 1
    if args.command == "query":
        print(json.dumps(query_code(args.code), indent=2, sort_keys=True))
        return 0
    raise AssertionError("unreachable")


if __name__ == "__main__":
    raise SystemExit(main())
