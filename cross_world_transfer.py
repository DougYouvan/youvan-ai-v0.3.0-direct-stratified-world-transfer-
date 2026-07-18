"""Prospective theorem transfer to a direct stratified four-state benchmark.

Public release: Youvan.ai v0.3.0.
Internal lineage: Theory-Preserving Ontogenesis v3.13.0.

The v0.2.0 shortest-first theorem schedule is hash-frozen before exhaustive
evaluation on a deterministic, structurally stratified 16,384-operation benchmark built directly on
the four-element carrier. The stage replaces raw basis size as the primary
ranking objective with monotonic recall of the complete transferred theory.

Python 3.13+; standard library only.
"""
from __future__ import annotations

import argparse
import hashlib
import heapq
import itertools
import json
import statistics
from functools import lru_cache
from pathlib import Path
from typing import Iterable, Mapping, Sequence

import atlas
import grammar_operator_selection as gos
import syntax_tree_mutation as stm

PUBLIC_VERSION = "0.3.0"
LINEAGE_VERSION = "3.13.0"
SCHEMA_VERSION = "youvan.ai.prospective-direct-stratified-transfer.v4"
RESULT_FILENAME = "RESULT_CROSS_WORLD_TRANSFER.json"
PARENT_RESULT_FILENAME = "RESULT_AUTONOMOUS_SYNTAX_TREE_MUTATION.json"

THREE_ORDER = 3
FOUR_ORDER = 4
BASE_OPERATION_COUNT = 4_096
CONSTRUCTOR_NAMES = (
    "absorbing_new",
    "adjoined_identity",
    "left_zero_right_identity",
    "duplicated_state_2",
)
FOUR_WORLD_SIZE = BASE_OPERATION_COUNT * len(CONSTRUCTOR_NAMES)
PRIMARY_QUERY_BUDGET = 256
ROBUSTNESS_BUDGETS = (64, 128, 256)
LEGACY_COLD_CONTROL_COUNT = 16
CALIBRATION_CONTROL_COUNT = 64
V010_IDENTITY_SHA256 = "32249b0243694aa2d8d12bd6c41112bdaa477a2a9f5c706896258f794d86c1d9"
NEGATION_PREFIX = "not:"

# These predicates retain the same field/operator semantics at orders three
# and four. Order-specific term-clone and short-term predicates are omitted.
PORTABLE_ATOMS = (
    "associative",
    "band",
    "commutative",
    "conservative",
    "constant",
    "essential_both",
    "group",
    "idempotent",
    "left_projection",
    "medial",
    "monoid",
    "nontrivial_congruence_count_eq_3",
    "nontrivial_congruence_count_ge_1",
    "nontrivial_congruence_count_ge_2",
    "orbit_size_eq_1",
    "orbit_size_eq_2",
    "orbit_size_eq_3",
    "output_size_eq_2",
    "proper_subalgebra_count_ge_1",
    "proper_subalgebra_count_ge_3",
    "quasigroup",
    "right_projection",
    "rigid",
    "semigroup",
    "semilattice",
    "simple",
    "surjective",
)

VERIFIER_ONLY_FIELDS = frozenset(
    {
        "exact_valid",
        "literal_minimal_exact",
        "counterexample",
        "promoted",
        "basis_member",
    }
)


def canonical_json_bytes(value: object) -> bytes:
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode("utf-8")


def canonical_json_sha256(value: object) -> str:
    return hashlib.sha256(canonical_json_bytes(value)).hexdigest()


def file_sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for block in iter(lambda: handle.read(1 << 20), b""):
            digest.update(block)
    return digest.hexdigest()


def write_json(path: Path, value: object) -> None:
    path.write_text(json.dumps(value, sort_keys=True, indent=2) + "\n", encoding="utf-8")


def _literal_atom(literal: str) -> str:
    return literal[len(NEGATION_PREFIX) :] if literal.startswith(NEGATION_PREFIX) else literal


def _literal_is_negative(literal: str) -> bool:
    return literal.startswith(NEGATION_PREFIX)


def _literal_extent(literal: str, extents: Mapping[str, int], universe_mask: int) -> int:
    extent = int(extents[_literal_atom(literal)])
    return universe_mask ^ extent if _literal_is_negative(literal) else extent


def _clause_extent(
    clause: Sequence[str],
    extents: Mapping[str, int],
    universe_mask: int,
) -> int:
    extent = 0
    for literal in clause:
        extent |= _literal_extent(str(literal), extents, universe_mask)
    return extent


def _clause_is_exact(
    clause: Sequence[str],
    extents: Mapping[str, int],
    universe_mask: int,
) -> bool:
    return _clause_extent(clause, extents, universe_mask) == universe_mask


def _clause_is_literal_minimal_exact(
    clause: Sequence[str],
    extents: Mapping[str, int],
    universe_mask: int,
) -> bool:
    values = tuple(str(value) for value in clause)
    return _clause_is_exact(values, extents, universe_mask) and all(
        not _clause_is_exact(values[:index] + values[index + 1 :], extents, universe_mask)
        for index in range(len(values))
    )


def _stable_clause_hash(clause: Sequence[str], salt: str) -> str:
    return hashlib.sha256(
        canonical_json_bytes({"salt": salt, "clause": list(clause)})
    ).hexdigest()


def _base_code_sort_key(code: int) -> bytes:
    return hashlib.sha256(
        f"youvan-ai-v0.1.0-cross-world-base|{int(code)}".encode("ascii")
    ).digest()


def select_base_operation_codes() -> tuple[int, ...]:
    """Select a deterministic label-free 4,096-operation source panel."""

    ordered = sorted(range(atlas.OPERATION_COUNT), key=_base_code_sort_key)
    selected = [atlas.DISTINGUISHED_SEED_CODE]
    selected.extend(
        code
        for code in ordered
        if code != atlas.DISTINGUISHED_SEED_CODE
    )
    result = tuple(selected[:BASE_OPERATION_COUNT])
    if len(result) != BASE_OPERATION_COUNT or len(set(result)) != BASE_OPERATION_COUNT:
        raise AssertionError("invalid deterministic base-operation panel")
    return result


def lift_table(base: Sequence[int], constructor: str) -> tuple[int, ...]:
    if len(base) != 9:
        raise ValueError("expected one three-element binary table")
    if constructor not in CONSTRUCTOR_NAMES:
        raise ValueError(f"unknown four-world constructor: {constructor}")
    table = [0] * 16
    for left in range(FOUR_ORDER):
        for right in range(FOUR_ORDER):
            if constructor == "absorbing_new":
                value = 3 if left == 3 or right == 3 else int(base[3 * left + right])
            elif constructor == "adjoined_identity":
                if left == 3:
                    value = right
                elif right == 3:
                    value = left
                else:
                    value = int(base[3 * left + right])
            elif constructor == "left_zero_right_identity":
                if left == 3:
                    value = 3
                elif right == 3:
                    value = left
                else:
                    value = int(base[3 * left + right])
            else:  # duplicated_state_2
                collapsed_left = 2 if left == 3 else left
                collapsed_right = 2 if right == 3 else right
                value = int(base[3 * collapsed_left + collapsed_right])
            table[4 * left + right] = value
    return tuple(table)


def _restricted_growth_partitions(order: int) -> tuple[tuple[int, ...], ...]:
    partitions: list[tuple[int, ...]] = []

    def extend(prefix: list[int], maximum: int) -> None:
        if len(prefix) == order:
            partitions.append(tuple(prefix))
            return
        for value in range(maximum + 2):
            extend(prefix + [value], max(maximum, value))

    extend([0], 0)
    return tuple(partitions)


FOUR_PERMUTATIONS = tuple(itertools.permutations(range(FOUR_ORDER)))
FOUR_NONTRIVIAL_PARTITIONS = tuple(
    partition
    for partition in _restricted_growth_partitions(FOUR_ORDER)
    if len(set(partition)) not in (1, FOUR_ORDER)
)


def _permutation_data() -> tuple[tuple[tuple[int, ...], tuple[int, ...]], ...]:
    rows = []
    for permutation in FOUR_PERMUTATIONS:
        inverse = [0] * FOUR_ORDER
        for old, new in enumerate(permutation):
            inverse[new] = old
        source_indices = tuple(
            FOUR_ORDER * inverse[left] + inverse[right]
            for left in range(FOUR_ORDER)
            for right in range(FOUR_ORDER)
        )
        rows.append((tuple(permutation), source_indices))
    return tuple(rows)


FOUR_PERMUTATION_DATA = _permutation_data()


def _operation_value(table: Sequence[int], left: int, right: int) -> int:
    return int(table[4 * left + right])


def _is_associative(table: Sequence[int]) -> bool:
    for left in range(FOUR_ORDER):
        for middle in range(FOUR_ORDER):
            left_middle = _operation_value(table, left, middle)
            for right in range(FOUR_ORDER):
                if _operation_value(table, left_middle, right) != _operation_value(
                    table, left, _operation_value(table, middle, right)
                ):
                    return False
    return True


def _is_medial(table: Sequence[int]) -> bool:
    for a, b, c, d in itertools.product(range(FOUR_ORDER), repeat=4):
        if _operation_value(
            table,
            _operation_value(table, a, b),
            _operation_value(table, c, d),
        ) != _operation_value(
            table,
            _operation_value(table, a, c),
            _operation_value(table, b, d),
        ):
            return False
    return True


def _proper_subalgebra_count(table: Sequence[int]) -> int:
    count = 0
    for mask in range(1, (1 << FOUR_ORDER) - 1):
        closed = True
        for left in range(FOUR_ORDER):
            if not (mask >> left) & 1:
                continue
            for right in range(FOUR_ORDER):
                if (mask >> right) & 1 and not (
                    mask >> _operation_value(table, left, right)
                ) & 1:
                    closed = False
                    break
            if not closed:
                break
        count += int(closed)
    return count


def _nontrivial_congruence_count(table: Sequence[int]) -> int:
    count = 0
    for labels in FOUR_NONTRIVIAL_PARTITIONS:
        valid = True
        for left in range(FOUR_ORDER):
            for left_alt in range(FOUR_ORDER):
                if labels[left] != labels[left_alt]:
                    continue
                for right in range(FOUR_ORDER):
                    for right_alt in range(FOUR_ORDER):
                        if labels[right] != labels[right_alt]:
                            continue
                        if labels[_operation_value(table, left, right)] != labels[
                            _operation_value(table, left_alt, right_alt)
                        ]:
                            valid = False
                            break
                    if not valid:
                        break
                if not valid:
                    break
            if not valid:
                break
        count += int(valid)
    return count


def _stabilizer_size(table: Sequence[int]) -> int:
    count = 0
    for permutation, source_indices in FOUR_PERMUTATION_DATA:
        if all(
            permutation[int(table[source])] == int(table[target])
            for target, source in enumerate(source_indices)
        ):
            count += 1
    return count


def four_table_profile(table: Sequence[int]) -> dict[str, bool]:
    if len(table) != 16 or any(not 0 <= int(value) < 4 for value in table):
        raise ValueError("invalid four-element binary table")
    output_size = len(set(int(value) for value in table))
    commutative = all(
        _operation_value(table, left, right) == _operation_value(table, right, left)
        for left in range(FOUR_ORDER)
        for right in range(FOUR_ORDER)
    )
    associative = _is_associative(table)
    idempotent = all(
        _operation_value(table, value, value) == value
        for value in range(FOUR_ORDER)
    )
    conservative = all(
        _operation_value(table, left, right) in (left, right)
        for left in range(FOUR_ORDER)
        for right in range(FOUR_ORDER)
    )
    medial = _is_medial(table)
    left_essential = any(
        _operation_value(table, left, right)
        != _operation_value(table, left_alt, right)
        for left in range(FOUR_ORDER)
        for left_alt in range(FOUR_ORDER)
        for right in range(FOUR_ORDER)
    )
    right_essential = any(
        _operation_value(table, left, right)
        != _operation_value(table, left, right_alt)
        for left in range(FOUR_ORDER)
        for right in range(FOUR_ORDER)
        for right_alt in range(FOUR_ORDER)
    )
    target = set(range(FOUR_ORDER))
    quasigroup = all(
        set(int(value) for value in table[4 * row : 4 * row + 4]) == target
        for row in range(FOUR_ORDER)
    ) and all(
        {
            _operation_value(table, row, column)
            for row in range(FOUR_ORDER)
        }
        == target
        for column in range(FOUR_ORDER)
    )
    identities = tuple(
        identity
        for identity in range(FOUR_ORDER)
        if all(
            _operation_value(table, identity, value) == value
            and _operation_value(table, value, identity) == value
            for value in range(FOUR_ORDER)
        )
    )
    monoid = associative and bool(identities)
    group = False
    if monoid:
        identity = identities[0]
        group = all(
            any(
                _operation_value(table, value, inverse) == identity
                and _operation_value(table, inverse, value) == identity
                for inverse in range(FOUR_ORDER)
            )
            for value in range(FOUR_ORDER)
        )
    proper_subalgebras = _proper_subalgebra_count(table)
    nontrivial_congruences = _nontrivial_congruence_count(table)
    stabilizer_size = _stabilizer_size(table)
    orbit_size = 24 // stabilizer_size
    result = {
        "constant": output_size == 1,
        "left_projection": all(
            _operation_value(table, left, right) == left
            for left in range(FOUR_ORDER)
            for right in range(FOUR_ORDER)
        ),
        "right_projection": all(
            _operation_value(table, left, right) == right
            for left in range(FOUR_ORDER)
            for right in range(FOUR_ORDER)
        ),
        "commutative": commutative,
        "associative": associative,
        "idempotent": idempotent,
        "conservative": conservative,
        "medial": medial,
        "surjective": output_size == FOUR_ORDER,
        "essential_both": left_essential and right_essential,
        "quasigroup": quasigroup,
        "semigroup": associative,
        "monoid": monoid,
        "group": group,
        "band": associative and idempotent,
        "semilattice": associative and idempotent and commutative,
        "simple": nontrivial_congruences == 0,
        "rigid": stabilizer_size == 1,
        "output_size_eq_2": output_size == 2,
        "orbit_size_eq_1": orbit_size == 1,
        "orbit_size_eq_2": orbit_size == 2,
        "orbit_size_eq_3": orbit_size == 3,
        "proper_subalgebra_count_ge_1": proper_subalgebras >= 1,
        "proper_subalgebra_count_ge_3": proper_subalgebras >= 3,
        "nontrivial_congruence_count_eq_3": nontrivial_congruences == 3,
        "nontrivial_congruence_count_ge_1": nontrivial_congruences >= 1,
        "nontrivial_congruence_count_ge_2": nontrivial_congruences >= 2,
    }
    if tuple(sorted(result)) != tuple(sorted(PORTABLE_ATOMS)):
        raise AssertionError("four-world profile does not match portable vocabulary")
    return result


def build_four_world() -> dict[str, object]:
    base_codes = select_base_operation_codes()
    extents = {atom: 0 for atom in PORTABLE_ATOMS}
    constructor_extents = {
        constructor: {atom: 0 for atom in PORTABLE_ATOMS}
        for constructor in CONSTRUCTOR_NAMES
    }
    records: list[dict[str, object]] = []
    tables_seen: set[tuple[int, ...]] = set()
    index = 0
    for constructor in CONSTRUCTOR_NAMES:
        for local_index, base_code in enumerate(base_codes):
            table = lift_table(atlas.decode_table(base_code), constructor)
            if table in tables_seen:
                raise AssertionError("four-world constructors produced a duplicate table")
            tables_seen.add(table)
            profile = four_table_profile(table)
            for atom, value in profile.items():
                if value:
                    extents[atom] |= 1 << index
                    constructor_extents[constructor][atom] |= 1 << local_index
            records.append(
                {
                    "index": index,
                    "constructor": constructor,
                    "base_code": base_code,
                    "table": table,
                }
            )
            index += 1
    if index != FOUR_WORLD_SIZE or len(tables_seen) != FOUR_WORLD_SIZE:
        raise AssertionError("unexpected four-world size")
    byte_length = (FOUR_WORLD_SIZE + 7) // 8
    constructor_byte_length = (BASE_OPERATION_COUNT + 7) // 8
    return {
        "base_codes": base_codes,
        "records": tuple(records),
        "extents": extents,
        "constructor_extents": constructor_extents,
        "extent_sha256": {
            atom: hashlib.sha256(int(extent).to_bytes(byte_length, "little")).hexdigest()
            for atom, extent in extents.items()
        },
        "constructor_extent_sha256": {
            constructor: {
                atom: hashlib.sha256(
                    int(extent).to_bytes(constructor_byte_length, "little")
                ).hexdigest()
                for atom, extent in atom_extents.items()
            }
            for constructor, atom_extents in constructor_extents.items()
        },
    }


@lru_cache(maxsize=None)
def _all_syntactic_candidates_cached(
    atom_tuple: tuple[str, ...],
) -> tuple[tuple[str, ...], ...]:
    literals = tuple(
        literal
        for atom in atom_tuple
        for literal in (atom, NEGATION_PREFIX + atom)
    )
    candidates: list[tuple[str, ...]] = []
    for width in (2, 3):
        for candidate in itertools.combinations(literals, width):
            if any(
                atom in candidate and NEGATION_PREFIX + atom in candidate
                for atom in atom_tuple
            ):
                continue
            candidates.append(tuple(candidate))
    return tuple(candidates)


def all_syntactic_candidates(
    atoms: Sequence[str] = PORTABLE_ATOMS,
) -> tuple[tuple[str, ...], ...]:
    """Enumerate non-tautological signed clauses of width two or three."""

    return _all_syntactic_candidates_cached(tuple(str(atom) for atom in atoms))


@lru_cache(maxsize=None)
def _inherited_exact_candidates_cached(
    extent_items: tuple[tuple[str, int], ...],
    atom_tuple: tuple[str, ...],
) -> tuple[tuple[str, ...], ...]:
    universe_mask = (1 << atlas.OPERATION_COUNT) - 1
    extents = dict(extent_items)
    return tuple(
        clause
        for clause in _all_syntactic_candidates_cached(atom_tuple)
        if _clause_is_literal_minimal_exact(clause, extents, universe_mask)
    )


def inherited_exact_candidates(
    three_extents: Mapping[str, int],
    atoms: Sequence[str] = PORTABLE_ATOMS,
) -> tuple[tuple[str, ...], ...]:
    """Return every source-exact, source-literal-minimal portable clause."""

    atom_tuple = tuple(str(atom) for atom in atoms)
    extent_items = tuple(
        (atom, int(three_extents[atom]))
        for atom in atom_tuple
    )
    return _inherited_exact_candidates_cached(extent_items, atom_tuple)


def _clause_shape(clause: Sequence[str]) -> tuple[int, int]:
    return (
        len(clause),
        sum(_literal_is_negative(str(literal)) for literal in clause),
    )


def _shape_profile(schedule: Sequence[Mapping[str, object]]) -> dict[str, int]:
    counts: dict[str, int] = {}
    for row in schedule:
        width, negative_count = _clause_shape(row["literals"])
        key = f"width_{width}_negative_{negative_count}"
        counts[key] = counts.get(key, 0) + 1
    return dict(sorted(counts.items()))


def _schedule_rows(
    clauses: Sequence[Sequence[str]],
    source: str,
    **metadata: object,
) -> tuple[dict[str, object], ...]:
    rows: list[dict[str, object]] = []
    for index, clause_values in enumerate(clauses):
        clause = tuple(str(value) for value in clause_values)
        row: dict[str, object] = {
            "query_index": index,
            "clause_id": gos._clause_id(clause),
            "literals": list(clause),
            "source": source,
        }
        row.update(metadata)
        rows.append(row)
    return tuple(rows)


def build_inherited_schedule(
    three_extents: Mapping[str, int],
    active_parent_basis: Sequence[Sequence[str]],
    budget: int,
    atoms: Sequence[str] = PORTABLE_ATOMS,
) -> tuple[dict[str, object], ...]:
    """Reproduce the v0.1.0 active-memory-plus-simplicity policy."""

    parent_basis = {
        tuple(str(value) for value in clause)
        for clause in active_parent_basis
    }
    candidates = inherited_exact_candidates(three_extents, atoms)
    ranked = sorted(
        candidates,
        key=lambda clause: (
            0 if clause in parent_basis else 1,
            len(clause),
            sum(_literal_is_negative(literal) for literal in clause),
            _stable_clause_hash(clause, "inherited-three-world-memory"),
        ),
    )
    return _schedule_rows(
        ranked[:budget],
        "active_memory_then_source_exact_simplicity",
    )


def build_shortest_source_exact_schedule(
    three_extents: Mapping[str, int],
    budget: int,
    atoms: Sequence[str] = PORTABLE_ATOMS,
) -> tuple[dict[str, object], ...]:
    """Rank source theorems by clause width and sign complexity only."""

    candidates = inherited_exact_candidates(three_extents, atoms)
    ranked = sorted(
        candidates,
        key=lambda clause: (
            len(clause),
            sum(_literal_is_negative(literal) for literal in clause),
            _stable_clause_hash(clause, "source-exact-shortest-first-v020"),
        ),
    )
    return _schedule_rows(ranked[:budget], "source_exact_shortest_first")


def _source_witness_margin(
    clause: Sequence[str],
    three_extents: Mapping[str, int],
) -> tuple[int, int]:
    universe_mask = (1 << atlas.OPERATION_COUNT) - 1
    witness_counts: list[int] = []
    values = tuple(str(value) for value in clause)
    for index in range(len(values)):
        reduced = values[:index] + values[index + 1 :]
        failures = universe_mask ^ _clause_extent(
            reduced,
            three_extents,
            universe_mask,
        )
        witness_counts.append(failures.bit_count())
    return min(witness_counts), sum(witness_counts)


def build_witness_margin_schedule(
    three_extents: Mapping[str, int],
    budget: int,
    atoms: Sequence[str] = PORTABLE_ATOMS,
) -> tuple[dict[str, object], ...]:
    """Rank source theorems by source-world literal-necessity support."""

    candidates = inherited_exact_candidates(three_extents, atoms)
    ranked = sorted(
        candidates,
        key=lambda clause: (
            -_source_witness_margin(clause, three_extents)[0],
            -_source_witness_margin(clause, three_extents)[1],
            len(clause),
            _stable_clause_hash(clause, "source-witness-margin-v020"),
        ),
    )
    return _schedule_rows(ranked[:budget], "source_exact_witness_margin")


def build_active_only_schedule(
    three_extents: Mapping[str, int],
    active_parent_basis: Sequence[Sequence[str]],
    budget: int,
    atoms: Sequence[str] = PORTABLE_ATOMS,
) -> tuple[dict[str, object], ...]:
    """Ablate simplicity while retaining active-memory priority."""

    parent_basis = {
        tuple(str(value) for value in clause)
        for clause in active_parent_basis
    }
    candidates = inherited_exact_candidates(three_extents, atoms)
    ranked = sorted(
        candidates,
        key=lambda clause: (
            0 if clause in parent_basis else 1,
            _stable_clause_hash(clause, "active-memory-only-v020"),
        ),
    )
    return _schedule_rows(ranked[:budget], "active_memory_only")


def build_cold_schedule(
    control_index: int,
    budget: int,
    atoms: Sequence[str] = PORTABLE_ATOMS,
) -> tuple[dict[str, object], ...]:
    """Retain the v0.1.0 unmatched syntax-only diagnostic control."""

    if not 0 <= control_index < LEGACY_COLD_CONTROL_COUNT:
        raise ValueError("cold-control index outside frozen range")
    salt = f"cold-{control_index:02d}"
    ranked = sorted(
        all_syntactic_candidates(atoms),
        key=lambda clause: _stable_clause_hash(clause, salt),
    )
    return _schedule_rows(
        ranked[:budget],
        "syntax_only_unmatched_hash_schedule",
        control_index=control_index,
    )


def build_shape_matched_cold_schedule(
    reference_schedule: Sequence[Mapping[str, object]],
    control_index: int,
    budget: int,
    atoms: Sequence[str] = PORTABLE_ATOMS,
) -> tuple[dict[str, object], ...]:
    """Match the inherited width/sign profile without source theorem labels."""

    if not 0 <= control_index < CALIBRATION_CONTROL_COUNT:
        raise ValueError("shape-matched control index outside frozen range")
    reference = tuple(reference_schedule[:budget])
    required: dict[tuple[int, int], int] = {}
    for row in reference:
        shape = _clause_shape(row["literals"])
        required[shape] = required.get(shape, 0) + 1

    grouped: dict[tuple[int, int], list[tuple[str, ...]]] = {
        shape: [] for shape in required
    }
    for clause in all_syntactic_candidates(atoms):
        shape = _clause_shape(clause)
        if shape in grouped:
            grouped[shape].append(clause)
    ranked_groups = {
        shape: heapq.nsmallest(
            required[shape],
            clauses,
            key=lambda clause, shape=shape: _stable_clause_hash(
                clause,
                f"shape-matched-{control_index:02d}-{shape[0]}-{shape[1]}",
            ),
        )
        for shape, clauses in grouped.items()
    }
    offsets = {shape: 0 for shape in ranked_groups}
    selected: list[tuple[str, ...]] = []
    for row in reference:
        shape = _clause_shape(row["literals"])
        offset = offsets[shape]
        candidates = ranked_groups[shape]
        if offset >= len(candidates):
            raise AssertionError("shape-matched candidate pool exhausted")
        selected.append(candidates[offset])
        offsets[shape] = offset + 1
    return _schedule_rows(
        selected,
        "syntax_only_shape_matched_hash_schedule",
        control_index=control_index,
    )


def build_source_exact_random_schedule(
    three_extents: Mapping[str, int],
    control_index: int,
    budget: int,
    atoms: Sequence[str] = PORTABLE_ATOMS,
) -> tuple[dict[str, object], ...]:
    """Randomize only the ordering of the same exact source-theorem pool."""

    if not 0 <= control_index < CALIBRATION_CONTROL_COUNT:
        raise ValueError("source-exact control index outside frozen range")
    candidates = inherited_exact_candidates(three_extents, atoms)
    ranked = sorted(
        candidates,
        key=lambda clause: _stable_clause_hash(
            clause,
            f"source-exact-random-{control_index:02d}",
        ),
    )
    return _schedule_rows(
        ranked[:budget],
        "source_exact_random_order",
        control_index=control_index,
    )


def build_source_exact_shape_matched_tie_schedule(
    source_exact_candidates: Sequence[Sequence[str]],
    reference_schedule: Sequence[Mapping[str, object]],
    control_index: int,
    budget: int,
) -> tuple[dict[str, object], ...]:
    """Vary only the deterministic tie-break within each source-theorem shape.

    Every selected clause is an exact, literal-minimal source theorem, and the
    width/negative-literal profile exactly matches the frozen shortest-first
    schedule. This isolates whether the final hash tie-break is privileged.
    """

    if not 0 <= control_index < CALIBRATION_CONTROL_COUNT:
        raise ValueError("source-exact tie-control index outside frozen range")
    reference = tuple(reference_schedule[:budget])
    required: dict[tuple[int, int], int] = {}
    for row in reference:
        shape = _clause_shape(row["literals"])
        required[shape] = required.get(shape, 0) + 1

    selected: list[tuple[str, ...]] = []
    candidates = tuple(
        tuple(str(value) for value in clause)
        for clause in source_exact_candidates
    )
    for shape, needed in sorted(required.items()):
        pool = [clause for clause in candidates if _clause_shape(clause) == shape]
        ranked = sorted(
            pool,
            key=lambda clause: _stable_clause_hash(
                clause,
                f"source-shape-tie-{control_index:02d}-{shape[0]}-{shape[1]}",
            ),
        )
        if len(ranked) < needed:
            raise AssertionError("source-exact shape pool exhausted")
        selected.extend(ranked[:needed])

    schedule = _schedule_rows(
        selected,
        "source_exact_shape_matched_tie",
        control_index=control_index,
    )
    if _shape_profile(schedule) != _shape_profile(reference):
        raise AssertionError("source-exact tie control changed the shape profile")
    return schedule


def _lowest_counterexample(
    clause: Sequence[str],
    extents: Mapping[str, int],
    universe_mask: int,
    records: Sequence[Mapping[str, object]],
) -> dict[str, object] | None:
    failures = universe_mask ^ _clause_extent(clause, extents, universe_mask)
    if failures == 0:
        return None
    low_bit = failures & -failures
    index = low_bit.bit_length() - 1
    record = records[index]
    return {
        "world_index": index,
        "constructor": record["constructor"],
        "base_code": record["base_code"],
        "table": list(record["table"]),
    }


def verify_schedule(
    schedule: Sequence[Mapping[str, object]],
    world: Mapping[str, object],
    include_ledger: bool,
) -> dict[str, object]:
    extents = world["extents"]
    records = world["records"]
    universe_mask = (1 << FOUR_WORLD_SIZE) - 1
    exact_clauses: list[tuple[str, ...]] = []
    strict_clauses: list[tuple[str, ...]] = []
    ledger: list[dict[str, object]] = []
    constructor_counts = {constructor: 0 for constructor in CONSTRUCTOR_NAMES}
    constructor_mask = (1 << BASE_OPERATION_COUNT) - 1
    for proposal in schedule:
        clause = tuple(str(value) for value in proposal["literals"])
        exact = _clause_is_exact(clause, extents, universe_mask)
        strict = exact and _clause_is_literal_minimal_exact(
            clause,
            extents,
            universe_mask,
        )
        if exact:
            exact_clauses.append(clause)
        if strict:
            strict_clauses.append(clause)
        for constructor in CONSTRUCTOR_NAMES:
            constructor_counts[constructor] += int(
                _clause_is_exact(
                    clause,
                    world["constructor_extents"][constructor],
                    constructor_mask,
                )
            )
        if include_ledger:
            row = dict(proposal)
            row.update(
                {
                    "exact_valid": exact,
                    "literal_minimal_exact": strict,
                    "counterexample": (
                        None
                        if exact
                        else _lowest_counterexample(
                            clause,
                            extents,
                            universe_mask,
                            records,
                        )
                    ),
                }
            )
            ledger.append(row)
    basis = gos.generalized_irredundant_clause_basis(strict_clauses)
    basis_ids = {gos._clause_id(clause) for clause in basis}
    if include_ledger:
        for row in ledger:
            row["promoted"] = bool(
                row["literal_minimal_exact"]
                and str(row["clause_id"]) in basis_ids
            )
            row["basis_member"] = row["promoted"]
    return {
        "query_count": len(schedule),
        "exact_clause_count": len(exact_clauses),
        "literal_minimal_exact_clause_count": len(strict_clauses),
        "irredundant_promoted_basis_count": len(basis),
        "exact_rate": len(exact_clauses) / len(schedule) if schedule else 0.0,
        "literal_minimal_exact_rate": (
            len(strict_clauses) / len(schedule) if schedule else 0.0
        ),
        "constructor_exact_clause_counts": constructor_counts,
        "promoted_basis": [list(clause) for clause in basis],
        "promoted_basis_ids": sorted(basis_ids),
        "verified_ledger": ledger if include_ledger else None,
    }


def _summary(values: Sequence[int]) -> dict[str, float | int]:
    return {
        "minimum": min(values),
        "maximum": max(values),
        "mean": statistics.fmean(values),
        "median": statistics.median(values),
        "population_standard_deviation": statistics.pstdev(values),
    }


def _distribution_summary(
    values: Sequence[int],
    reference: int,
) -> dict[str, float | int]:
    result = _summary(values)
    count_ge = sum(int(value >= reference) for value in values)
    count_gt = sum(int(value > reference) for value in values)
    result.update(
        {
            "reference": reference,
            "count_at_least_reference": count_ge,
            "fraction_at_least_reference": count_ge / len(values),
            "count_above_reference": count_gt,
            "fraction_above_reference": count_gt / len(values),
        }
    )
    return result


def _compact_verified_row(
    control_index: int,
    schedule: Sequence[Mapping[str, object]],
    verified: Mapping[str, object],
) -> dict[str, object]:
    return {
        "control_index": control_index,
        "schedule_sha256": canonical_json_sha256(schedule),
        "shape_profile": _shape_profile(schedule),
        "query_count": verified["query_count"],
        "exact_clause_count": verified["exact_clause_count"],
        "literal_minimal_exact_clause_count": verified[
            "literal_minimal_exact_clause_count"
        ],
        "irredundant_promoted_basis_count": verified[
            "irredundant_promoted_basis_count"
        ],
    }


def _control_block(
    rows: Sequence[Mapping[str, object]],
    reference: Mapping[str, object],
) -> dict[str, object]:
    exact_values = [int(row["exact_clause_count"]) for row in rows]
    strict_values = [
        int(row["literal_minimal_exact_clause_count"])
        for row in rows
    ]
    basis_values = [
        int(row["irredundant_promoted_basis_count"])
        for row in rows
    ]
    return {
        "control_count": len(rows),
        "controls": list(rows),
        "exact_clause_count_summary": _distribution_summary(
            exact_values,
            int(reference["exact_clause_count"]),
        ),
        "literal_minimal_exact_clause_count_summary": _distribution_summary(
            strict_values,
            int(reference["literal_minimal_exact_clause_count"]),
        ),
        "irredundant_basis_count_summary": _distribution_summary(
            basis_values,
            int(reference["irredundant_promoted_basis_count"]),
        ),
    }


def _load_exact_parent(
    source_dir: Path,
) -> tuple[dict[str, object], dict[str, object], dict[str, int]]:
    parent_path = source_dir / PARENT_RESULT_FILENAME
    if not parent_path.is_file():
        raise FileNotFoundError(parent_path)
    audit = stm.audit_frozen_syntax_mutation(source_dir, parent_path)
    if not audit["passed"]:
        raise ValueError("v3.10.0 fail-closed boundary rejected transfer input")
    parent = json.loads(parent_path.read_text(encoding="utf-8"))
    if parent.get("version") != "3.10.0" or not parent.get("audit", {}).get("passed"):
        raise ValueError("invalid v3.10.0 parent result")
    v390_context, v390_audit = stm._load_exact_v390(source_dir)
    if not v390_audit["passed"]:
        raise ValueError("v3.9.0 extent context failed its hash boundary")
    extents = {
        str(atom): int(value, 16)
        for atom, value in v390_context["extents_hex"].items()
    }
    if any(atom not in extents for atom in PORTABLE_ATOMS):
        raise ValueError("portable atom missing from three-world context")
    return parent, audit, extents


def _canonical_atom_key(atom: str) -> tuple[int, int, str]:
    preferred = {
        "associative": 0,
        "left_projection": 0,
        "nontrivial_congruence_count_ge_1": 0,
        "group": 0,
    }
    return (
        preferred.get(atom, 1),
        PORTABLE_ATOMS.index(atom),
        atom,
    )


def target_vocabulary_audit(world: Mapping[str, object]) -> dict[str, object]:
    """Expose target-degenerate predicates and exact extent aliases."""

    positive_counts = {
        atom: int(world["extents"][atom]).bit_count()
        for atom in PORTABLE_ATOMS
    }
    extent_groups: dict[int, list[str]] = {}
    for atom in PORTABLE_ATOMS:
        extent_groups.setdefault(int(world["extents"][atom]), []).append(atom)
    canonical_for_atom: dict[str, str] = {}
    alias_groups: list[dict[str, object]] = []
    for extent, atoms in sorted(
        extent_groups.items(),
        key=lambda item: (item[0].bit_count(), item[1]),
    ):
        canonical = min(atoms, key=_canonical_atom_key)
        for atom in atoms:
            canonical_for_atom[atom] = canonical
        if len(atoms) > 1:
            alias_groups.append(
                {
                    "atoms": sorted(atoms),
                    "canonical_atom": canonical,
                    "positive_count": extent.bit_count(),
                }
            )
    status = {
        atom: (
            "empty"
            if positive_counts[atom] == 0
            else "universal"
            if positive_counts[atom] == FOUR_WORLD_SIZE
            else "informative"
        )
        for atom in PORTABLE_ATOMS
    }
    canonical_informative_atoms = tuple(
        atom
        for atom in PORTABLE_ATOMS
        if status[atom] == "informative"
        and canonical_for_atom[atom] == atom
    )
    return {
        "positive_counts": positive_counts,
        "status": status,
        "empty_atoms": [atom for atom in PORTABLE_ATOMS if status[atom] == "empty"],
        "universal_atoms": [
            atom for atom in PORTABLE_ATOMS if status[atom] == "universal"
        ],
        "extent_alias_groups": alias_groups,
        "canonical_atom_for_atom": canonical_for_atom,
        "canonical_informative_atom_count": len(canonical_informative_atoms),
        "canonical_informative_atoms": list(canonical_informative_atoms),
        "rule": (
            "remove target-empty and target-universal predicates; within each exact "
            "target extent alias class retain one deterministic semantic representative"
        ),
    }


def _implementation_definitional_clause_sets() -> frozenset[frozenset[str]]:
    """Clauses following directly from Boolean definitions in four_table_profile."""

    clauses = (
        ("not:semigroup", "associative"),
        ("semigroup", "not:associative"),
        ("not:band", "associative"),
        ("not:band", "idempotent"),
        ("band", "not:associative", "not:idempotent"),
        ("not:semilattice", "associative"),
        ("not:semilattice", "idempotent"),
        ("not:semilattice", "commutative"),
        ("not:monoid", "associative"),
        ("not:group", "monoid"),
        ("simple", "nontrivial_congruence_count_ge_1"),
        ("not:simple", "not:nontrivial_congruence_count_ge_1"),
    )
    return frozenset(frozenset(clause) for clause in clauses)


def annotate_promoted_basis(
    promoted_basis: Sequence[Sequence[str]],
    vocabulary_audit: Mapping[str, object],
) -> dict[str, object]:
    status = vocabulary_audit["status"]
    canonical = vocabulary_audit["canonical_atom_for_atom"]
    definitional = _implementation_definitional_clause_sets()
    rows: list[dict[str, object]] = []
    for clause_values in promoted_basis:
        clause = tuple(str(value) for value in clause_values)
        atoms = tuple(_literal_atom(literal) for literal in clause)
        degenerate_atoms = sorted(
            atom for atom in atoms if status[atom] != "informative"
        )
        noncanonical_alias_atoms = sorted(
            atom
            for atom in atoms
            if canonical[atom] != atom
        )
        implementation_definitional = frozenset(clause) in definitional
        rows.append(
            {
                "literals": list(clause),
                "clause_id": gos._clause_id(clause),
                "degenerate_atoms": degenerate_atoms,
                "noncanonical_alias_atoms": noncanonical_alias_atoms,
                "implementation_definitional": implementation_definitional,
                "clean_empirical_candidate": (
                    not degenerate_atoms
                    and not noncanonical_alias_atoms
                    and not implementation_definitional
                ),
            }
        )
    return {
        "raw_basis_count": len(rows),
        "clauses_reliant_on_empty_or_universal_atoms": sum(
            bool(row["degenerate_atoms"]) for row in rows
        ),
        "clauses_using_noncanonical_extent_aliases": sum(
            bool(row["noncanonical_alias_atoms"]) for row in rows
        ),
        "implementation_definitional_clause_count": sum(
            bool(row["implementation_definitional"]) for row in rows
        ),
        "clean_empirical_candidate_count": sum(
            bool(row["clean_empirical_candidate"]) for row in rows
        ),
        "annotations": rows,
    }


def _policy_result(
    name: str,
    schedule: Sequence[Mapping[str, object]],
    world: Mapping[str, object],
    include_ledger: bool = False,
) -> dict[str, object]:
    verified = verify_schedule(schedule, world, include_ledger=include_ledger)
    return {
        "policy": name,
        "schedule_sha256": canonical_json_sha256(schedule),
        "shape_profile": _shape_profile(schedule),
        **verified,
    }


def _u32_table(code: int) -> tuple[int, ...]:
    """Decode a 32-bit integer as one four-element binary table."""

    if not 0 <= int(code) < 2**32:
        raise ValueError("four-table code outside uint32 range")
    return tuple((int(code) >> (2 * index)) & 3 for index in range(16))


def _four_table_code(table: Sequence[int]) -> int:
    if len(table) != 16:
        raise ValueError("four-element table must contain 16 entries")
    code = 0
    for index, value in enumerate(table):
        value = int(value)
        if not 0 <= value < 4:
            raise ValueError("four-element table entry outside carrier")
        code |= value << (2 * index)
    return code


def _hash_cycle_parameters(salt: str) -> tuple[int, int]:
    digest = hashlib.sha256(salt.encode("utf-8")).digest()
    multiplier = int.from_bytes(digest[:4], "little") | 1
    offset = int.from_bytes(digest[4:8], "little")
    return multiplier, offset


def _hash_cycle_codes(salt: str) -> Iterable[int]:
    """Traverse all uint32 table codes in a public affine permutation."""

    multiplier, offset = _hash_cycle_parameters(salt)
    index = 0
    while True:
        yield (multiplier * index + offset) & 0xFFFFFFFF
        index += 1


def _commutative_table_from_code(code: int) -> tuple[int, ...]:
    pairs = tuple(
        (left, right)
        for left in range(FOUR_ORDER)
        for right in range(left, FOUR_ORDER)
    )
    values = tuple((int(code) >> (2 * index)) & 3 for index in range(len(pairs)))
    lookup = dict(zip(pairs, values, strict=True))
    return tuple(
        lookup[(min(left, right), max(left, right))]
        for left in range(FOUR_ORDER)
        for right in range(FOUR_ORDER)
    )


def _idempotent_table_from_code(code: int) -> tuple[int, ...]:
    positions = tuple(
        (left, right)
        for left in range(FOUR_ORDER)
        for right in range(FOUR_ORDER)
        if left != right
    )
    values = tuple((int(code) >> (2 * index)) & 3 for index in range(len(positions)))
    lookup = dict(zip(positions, values, strict=True))
    return tuple(
        left if left == right else lookup[(left, right)]
        for left in range(FOUR_ORDER)
        for right in range(FOUR_ORDER)
    )


def _conservative_tables() -> Iterable[tuple[int, ...]]:
    for choice_bits in range(1 << 12):
        position = 0
        table: list[int] = []
        for left in range(FOUR_ORDER):
            for right in range(FOUR_ORDER):
                if left == right:
                    table.append(left)
                else:
                    table.append(
                        right if (choice_bits >> position) & 1 else left
                    )
                    position += 1
        yield tuple(table)


def _linear_maps_v4() -> tuple[tuple[int, int, int, int], ...]:
    return tuple(
        (
            (bits >> 0) & 1,
            (bits >> 1) & 1,
            (bits >> 2) & 1,
            (bits >> 3) & 1,
        )
        for bits in range(16)
    )


def _apply_linear_v4(matrix: Sequence[int], value: int) -> int:
    low = int(value) & 1
    high = (int(value) >> 1) & 1
    out_low = (int(matrix[0]) * low) ^ (int(matrix[1]) * high)
    out_high = (int(matrix[2]) * low) ^ (int(matrix[3]) * high)
    return (out_low & 1) | ((out_high & 1) << 1)


def _affine_v4_tables() -> Iterable[tuple[int, ...]]:
    matrices = _linear_maps_v4()
    for left_map in matrices:
        for right_map in matrices:
            for offset in range(FOUR_ORDER):
                yield tuple(
                    _apply_linear_v4(left_map, left)
                    ^ _apply_linear_v4(right_map, right)
                    ^ offset
                    for left in range(FOUR_ORDER)
                    for right in range(FOUR_ORDER)
                )


def _latin_square_tables() -> Iterable[tuple[int, ...]]:
    permutations = tuple(itertools.permutations(range(FOUR_ORDER)))

    def extend(rows: tuple[tuple[int, ...], ...]) -> Iterable[tuple[int, ...]]:
        if len(rows) == FOUR_ORDER:
            yield tuple(value for row in rows for value in row)
            return
        for row in permutations:
            if all(
                row[column] not in {prior[column] for prior in rows}
                for column in range(FOUR_ORDER)
            ):
                yield from extend(rows + (row,))

    yield from extend(())


def _unary_tables(side: str) -> Iterable[tuple[int, ...]]:
    if side not in {"left", "right"}:
        raise ValueError("unary side must be left or right")
    for values in itertools.product(range(FOUR_ORDER), repeat=FOUR_ORDER):
        if side == "left":
            yield tuple(
                values[left]
                for left in range(FOUR_ORDER)
                for _right in range(FOUR_ORDER)
            )
        else:
            yield tuple(
                values[right]
                for _left in range(FOUR_ORDER)
                for right in range(FOUR_ORDER)
            )


DIRECT_STRATIFIED_WORLD_SIZE = 16_384
DIRECT_STRATUM_ORDER = (
    "conservative_exhaustive",
    "commutative_hash",
    "idempotent_hash",
    "affine_v4_exhaustive",
    "quasigroup_exhaustive",
    "left_unary_exhaustive",
    "right_unary_exhaustive",
    "full_space_hash",
)
DIRECT_STRATUM_QUOTAS = {
    "conservative_exhaustive": 4_096,
    "commutative_hash": 2_048,
    "idempotent_hash": 2_048,
}
V020_IDENTITY_SHA256 = "57f9917dc614cf2365b2657b8e638ffc33a1fee7ce0d356f58b61df5215d0dab"
V020_SUCCESSOR_SCHEDULE_SHA256 = "d2b80b016058ca22b887b74bdc70a503bc4b866d1d1be9fbfca1de93296446d6"


def build_direct_stratified_four_world() -> dict[str, object]:
    """Build a direct, structurally diversified four-element benchmark.

    No three-element operation table participates in target construction.
    The benchmark is intentionally stratified rather than claimed to be a
    uniform sample from all 2^32 four-element binary tables.
    """

    records: list[dict[str, object]] = []
    seen: set[tuple[int, ...]] = set()
    generated_counts = {name: 0 for name in DIRECT_STRATUM_ORDER}
    duplicate_counts = {name: 0 for name in DIRECT_STRATUM_ORDER}

    def add(table_values: Sequence[int], stratum: str) -> bool:
        table = tuple(int(value) for value in table_values)
        generated_counts[stratum] += 1
        if table in seen:
            duplicate_counts[stratum] += 1
            return False
        seen.add(table)
        records.append({
            "index": len(records),
            "stratum": stratum,
            "table_code": _four_table_code(table),
            "table": table,
        })
        return True

    for table in _conservative_tables():
        add(table, "conservative_exhaustive")

    accepted = 0
    for code in _hash_cycle_codes("independent-commutative-v030"):
        if add(_commutative_table_from_code(code), "commutative_hash"):
            accepted += 1
        if accepted == DIRECT_STRATUM_QUOTAS["commutative_hash"]:
            break

    accepted = 0
    for code in _hash_cycle_codes("independent-idempotent-v030"):
        if add(_idempotent_table_from_code(code), "idempotent_hash"):
            accepted += 1
        if accepted == DIRECT_STRATUM_QUOTAS["idempotent_hash"]:
            break

    for table in _affine_v4_tables():
        add(table, "affine_v4_exhaustive")
    for table in _latin_square_tables():
        add(table, "quasigroup_exhaustive")
    for table in _unary_tables("left"):
        add(table, "left_unary_exhaustive")
    for table in _unary_tables("right"):
        add(table, "right_unary_exhaustive")

    for code in _hash_cycle_codes("independent-full-space-v030"):
        if len(records) == DIRECT_STRATIFIED_WORLD_SIZE:
            break
        add(_u32_table(code), "full_space_hash")

    if len(records) != DIRECT_STRATIFIED_WORLD_SIZE:
        raise AssertionError("direct stratified benchmark has unexpected size")
    if len(seen) != DIRECT_STRATIFIED_WORLD_SIZE:
        raise AssertionError("direct stratified benchmark contains duplicate tables")

    extents = {atom: 0 for atom in PORTABLE_ATOMS}
    stratum_extents: dict[str, dict[str, int]] = {
        name: {atom: 0 for atom in PORTABLE_ATOMS}
        for name in DIRECT_STRATUM_ORDER
    }
    stratum_counts = {name: 0 for name in DIRECT_STRATUM_ORDER}
    for record in records:
        stratum = str(record["stratum"])
        local_index = stratum_counts[stratum]
        stratum_counts[stratum] += 1
        profile = four_table_profile(record["table"])
        for atom, value in profile.items():
            if value:
                extents[atom] |= 1 << int(record["index"])
                stratum_extents[stratum][atom] |= 1 << local_index

    byte_length = (DIRECT_STRATIFIED_WORLD_SIZE + 7) // 8
    table_codes = tuple(int(record["table_code"]) for record in records)
    return {
        "records": tuple(records),
        "extents": extents,
        "stratum_extents": stratum_extents,
        "stratum_counts": stratum_counts,
        "generated_counts": generated_counts,
        "duplicate_counts": duplicate_counts,
        "table_codes": table_codes,
        "table_codes_sha256": canonical_json_sha256(table_codes),
        "extent_sha256": {
            atom: hashlib.sha256(
                int(extent).to_bytes(byte_length, "little")
            ).hexdigest()
            for atom, extent in extents.items()
        },
        "stratum_extent_sha256": {
            stratum: {
                atom: hashlib.sha256(
                    int(extent).to_bytes(
                        (stratum_counts[stratum] + 7) // 8,
                        "little",
                    )
                ).hexdigest()
                for atom, extent in atom_extents.items()
            }
            for stratum, atom_extents in stratum_extents.items()
        },
    }


def _direct_stratified_lowest_counterexample(
    clause: Sequence[str],
    world: Mapping[str, object],
) -> dict[str, object] | None:
    universe_mask = (1 << DIRECT_STRATIFIED_WORLD_SIZE) - 1
    failures = universe_mask ^ _clause_extent(
        clause,
        world["extents"],
        universe_mask,
    )
    if failures == 0:
        return None
    low_bit = failures & -failures
    index = low_bit.bit_length() - 1
    record = world["records"][index]
    return {
        "world_index": index,
        "stratum": record["stratum"],
        "table_code": record["table_code"],
        "table": list(record["table"]),
    }


def verify_direct_stratified_schedule(
    schedule: Sequence[Mapping[str, object]],
    world: Mapping[str, object],
    include_ledger: bool,
) -> dict[str, object]:
    universe_mask = (1 << DIRECT_STRATIFIED_WORLD_SIZE) - 1
    exact_clauses: list[tuple[str, ...]] = []
    strict_clauses: list[tuple[str, ...]] = []
    ledger: list[dict[str, object]] = []
    stratum_exact_counts = {
        stratum: 0 for stratum in DIRECT_STRATUM_ORDER
    }
    for proposal in schedule:
        clause = tuple(str(value) for value in proposal["literals"])
        exact = _clause_is_exact(clause, world["extents"], universe_mask)
        strict = exact and _clause_is_literal_minimal_exact(
            clause,
            world["extents"],
            universe_mask,
        )
        if exact:
            exact_clauses.append(clause)
        if strict:
            strict_clauses.append(clause)
        for stratum in DIRECT_STRATUM_ORDER:
            local_mask = (1 << int(world["stratum_counts"][stratum])) - 1
            stratum_exact_counts[stratum] += int(
                _clause_is_exact(
                    clause,
                    world["stratum_extents"][stratum],
                    local_mask,
                )
            )
        if include_ledger:
            row = dict(proposal)
            row.update({
                "exact_valid": exact,
                "literal_minimal_exact": strict,
                "counterexample": (
                    None
                    if exact
                    else _direct_stratified_lowest_counterexample(clause, world)
                ),
            })
            ledger.append(row)
    basis = gos.generalized_irredundant_clause_basis(strict_clauses)
    basis_ids = {gos._clause_id(clause) for clause in basis}
    if include_ledger:
        for row in ledger:
            row["promoted"] = bool(
                row["literal_minimal_exact"]
                and str(row["clause_id"]) in basis_ids
            )
            row["basis_member"] = row["promoted"]
    return {
        "query_count": len(schedule),
        "exact_clause_count": len(exact_clauses),
        "literal_minimal_exact_clause_count": len(strict_clauses),
        "irredundant_promoted_basis_count": len(basis),
        "exact_rate": len(exact_clauses) / len(schedule) if schedule else 0.0,
        "literal_minimal_exact_rate": (
            len(strict_clauses) / len(schedule) if schedule else 0.0
        ),
        "stratum_exact_clause_counts": stratum_exact_counts,
        "strict_clauses": tuple(strict_clauses),
        "promoted_basis": [list(clause) for clause in basis],
        "promoted_basis_ids": sorted(basis_ids),
        "verified_ledger": ledger if include_ledger else None,
    }


def _theory_recall(
    strict_clauses: Sequence[Sequence[str]],
    complete_strict_clauses: Sequence[Sequence[str]],
    complete_basis: Sequence[Sequence[str]],
) -> dict[str, object]:
    selected_basis = gos.generalized_irredundant_clause_basis(strict_clauses)
    basis_entailment_count = sum(
        gos._clause_entailed(clause, selected_basis)
        for clause in complete_basis
    )
    theorem_entailment_count = sum(
        gos._clause_entailed(clause, selected_basis)
        for clause in complete_strict_clauses
    )
    return {
        "complete_basis_clause_count": len(complete_basis),
        "complete_basis_entailment_count": basis_entailment_count,
        "complete_basis_recall": (
            basis_entailment_count / len(complete_basis)
            if complete_basis else 0.0
        ),
        "complete_literal_minimal_theorem_count": len(complete_strict_clauses),
        "complete_literal_minimal_theorem_entailment_count": theorem_entailment_count,
        "complete_literal_minimal_theorem_recall": (
            theorem_entailment_count / len(complete_strict_clauses)
            if complete_strict_clauses else 0.0
        ),
    }


def _prospective_policy_result(
    name: str,
    schedule: Sequence[Mapping[str, object]],
    world: Mapping[str, object],
    complete_strict_clauses: Sequence[Sequence[str]],
    complete_basis: Sequence[Sequence[str]],
    include_ledger: bool = False,
) -> dict[str, object]:
    verified = verify_direct_stratified_schedule(schedule, world, include_ledger)
    strict_clauses = verified.pop("strict_clauses")
    return {
        "policy": name,
        "schedule_sha256": canonical_json_sha256(schedule),
        "shape_profile": _shape_profile(schedule),
        **verified,
        "theory_recall": _theory_recall(
            strict_clauses,
            complete_strict_clauses,
            complete_basis,
        ),
    }


def _prospective_compact_row(
    control_index: int,
    schedule: Sequence[Mapping[str, object]],
    result: Mapping[str, object],
) -> dict[str, object]:
    return {
        "control_index": control_index,
        "schedule_sha256": canonical_json_sha256(schedule),
        "shape_profile": _shape_profile(schedule),
        "query_count": result["query_count"],
        "exact_clause_count": result["exact_clause_count"],
        "literal_minimal_exact_clause_count": result[
            "literal_minimal_exact_clause_count"
        ],
        "irredundant_promoted_basis_count": result[
            "irredundant_promoted_basis_count"
        ],
        "complete_basis_entailment_count": result["theory_recall"][
            "complete_basis_entailment_count"
        ],
        "complete_literal_minimal_theorem_entailment_count": result[
            "theory_recall"
        ]["complete_literal_minimal_theorem_entailment_count"],
    }


def _prospective_control_block(
    rows: Sequence[Mapping[str, object]],
    reference: Mapping[str, object],
) -> dict[str, object]:
    fields = (
        "exact_clause_count",
        "literal_minimal_exact_clause_count",
        "irredundant_promoted_basis_count",
        "complete_basis_entailment_count",
        "complete_literal_minimal_theorem_entailment_count",
    )
    result: dict[str, object] = {
        "control_count": len(rows),
        "controls": list(rows),
    }
    reference_values = {
        "exact_clause_count": int(reference["exact_clause_count"]),
        "literal_minimal_exact_clause_count": int(
            reference["literal_minimal_exact_clause_count"]
        ),
        "irredundant_promoted_basis_count": int(
            reference["irredundant_promoted_basis_count"]
        ),
        "complete_basis_entailment_count": int(
            reference["theory_recall"]["complete_basis_entailment_count"]
        ),
        "complete_literal_minimal_theorem_entailment_count": int(
            reference["theory_recall"][
                "complete_literal_minimal_theorem_entailment_count"
            ]
        ),
    }
    for field in fields:
        values = [int(row[field]) for row in rows]
        result[field + "_summary"] = _distribution_summary(
            values,
            reference_values[field],
        )
    return result


def audit_cross_world_result(result: Mapping[str, object]) -> dict[str, object]:
    checks: list[dict[str, object]] = []

    def check(name: str, passed: bool, detail: object = None) -> None:
        checks.append({"name": name, "passed": bool(passed), "detail": detail})

    world = result["direct_stratified_four_world_certificate"]
    primary = result["prospective_transfer"]
    shortest = primary["frozen_v020_shortest_first_policy"]
    shape = primary["shape_matched_syntax_controls"]
    tie_controls = primary["source_exact_shape_matched_tie_controls"]
    random_controls = primary["source_exact_random_order_controls"]
    vocabulary = result["target_vocabulary_audit"]
    check("public_version_is_0_3_0", result["version"] == "0.3.0")
    check("lineage_version_is_3_13_0", result["lineage_version"] == "3.13.0")
    check("parent_v310_audit_passed", bool(result["upstream_v310_audit"]["passed"]))
    check("v020_identity_is_bound", result["frozen_policy_parent"]["identity_sha256"] == V020_IDENTITY_SHA256)
    check("v020_schedule_hash_is_bound", shortest["schedule_sha256"] == V020_SUCCESSOR_SCHEDULE_SHA256)
    check("direct_stratified_world_size_is_16384", int(world["operation_count"]) == DIRECT_STRATIFIED_WORLD_SIZE)
    check("all_direct_stratified_tables_are_unique", int(world["unique_table_count"]) == DIRECT_STRATIFIED_WORLD_SIZE)
    check("three_world_tables_not_used_as_target_constructors", not bool(result["protocol"]["three_world_operation_tables_used_in_target_generation"]))
    check("all_eight_strata_are_present", tuple(world["stratum_order"]) == DIRECT_STRATUM_ORDER)
    check("all_portable_predicates_are_nonempty", len(vocabulary["empty_atoms"]) == 0)
    check("all_portable_predicates_are_nonuniversal", len(vocabulary["universal_atoms"]) == 0)
    check("primary_budget_is_256", int(primary["query_budget"]) == PRIMARY_QUERY_BUDGET)
    check("shape_control_count_is_64", int(shape["control_count"]) == CALIBRATION_CONTROL_COUNT)
    check("source_tie_control_count_is_64", int(tie_controls["control_count"]) == CALIBRATION_CONTROL_COUNT)
    check("source_random_control_count_is_64", int(random_controls["control_count"]) == CALIBRATION_CONTROL_COUNT)
    check("shape_profiles_are_exactly_matched", all(
        row["shape_profile"] == shortest["shape_profile"]
        for row in shape["controls"]
    ))
    check("source_tie_profiles_are_exactly_matched", all(
        row["shape_profile"] == shortest["shape_profile"]
        for row in tie_controls["controls"]
    ))
    check("source_tie_controls_disclose_nonprivileged_hash", (
        int(tie_controls["exact_clause_count_summary"]["count_above_reference"]) > 0
        and int(tie_controls["literal_minimal_exact_clause_count_summary"]["count_above_reference"]) > 0
        and int(tie_controls["complete_basis_entailment_count_summary"]["count_above_reference"]) > 0
        and int(tie_controls["complete_literal_minimal_theorem_entailment_count_summary"]["count_above_reference"]) > 0
    ))
    check("source_filter_beats_all_shape_controls_on_strict_theorems", int(shortest["literal_minimal_exact_clause_count"]) > int(shape["literal_minimal_exact_clause_count_summary"]["maximum"]))
    check("shortest_beats_all_random_orders_on_strict_theorems", int(shortest["literal_minimal_exact_clause_count"]) > int(random_controls["literal_minimal_exact_clause_count_summary"]["maximum"]))
    check("shortest_exceeds_random_mean_on_complete_theorem_recall", int(shortest["theory_recall"]["complete_literal_minimal_theorem_entailment_count"]) > float(random_controls["complete_literal_minimal_theorem_entailment_count_summary"]["mean"]))
    check("raw_basis_count_is_not_primary_metric", result["protocol"]["primary_metric"] != "raw irredundant basis size")
    check("schedule_is_frozen_before_target_verification", not bool(result["protocol"]["target_predicate_extents_used_during_schedule_construction"]))
    check("public_schedule_hides_verifier_fields", all(
        set(row).isdisjoint(VERIFIER_ONLY_FIELDS)
        for row in result["public_successor_schedule"]
    ))
    check("complete_pool_is_644_queries", int(result["complete_source_theorem_pool_transfer"]["query_count"]) == 644)
    check("complete_basis_is_nonempty", int(result["complete_source_theorem_pool_transfer"]["irredundant_promoted_basis_count"]) > 0)
    check("promoted_basis_is_bound_to_ledger", {
        row["clause_id"]
        for row in shortest["verified_ledger"]
        if row["promoted"]
    } == set(shortest["promoted_basis_ids"]))
    passed = all(bool(row["passed"]) for row in checks)
    return {"check_count": len(checks), "checks": checks, "passed": passed}


def build_cross_world_result(source_dir: Path) -> dict[str, object]:
    source_dir = source_dir.resolve()
    parent, upstream_audit, three_extents = _load_exact_parent(source_dir)
    active_parent_basis = tuple(
        tuple(str(value) for value in clause)
        for clause in parent["selected_mutation_trajectory"][
            "final_irredundant_clause_basis"
        ]
    )
    source_exact_candidates = inherited_exact_candidates(three_extents)
    shortest_schedule = build_shortest_source_exact_schedule(
        three_extents,
        PRIMARY_QUERY_BUDGET,
    )
    if canonical_json_sha256(shortest_schedule) != V020_SUCCESSOR_SCHEDULE_SHA256:
        raise ValueError("frozen v0.2.0 successor schedule hash mismatch")
    inherited_schedule = build_inherited_schedule(
        three_extents,
        active_parent_basis,
        PRIMARY_QUERY_BUDGET,
    )
    world = build_direct_stratified_four_world()

    complete_schedule = _schedule_rows(
        sorted(source_exact_candidates, key=gos._clause_sort_key),
        "complete_source_exact_portable_pool",
    )
    complete_verified = verify_direct_stratified_schedule(
        complete_schedule,
        world,
        include_ledger=False,
    )
    complete_strict_clauses = tuple(complete_verified.pop("strict_clauses"))
    complete_basis = tuple(
        tuple(str(value) for value in clause)
        for clause in complete_verified["promoted_basis"]
    )

    shortest_result = _prospective_policy_result(
        "frozen_v020_source_exact_shortest_first",
        shortest_schedule,
        world,
        complete_strict_clauses,
        complete_basis,
        include_ledger=True,
    )
    inherited_result = _prospective_policy_result(
        "historical_v010_active_memory_then_simplicity",
        inherited_schedule,
        world,
        complete_strict_clauses,
        complete_basis,
    )

    shape_rows: list[dict[str, object]] = []
    tie_rows: list[dict[str, object]] = []
    random_rows: list[dict[str, object]] = []
    for control_index in range(CALIBRATION_CONTROL_COUNT):
        shape_schedule = build_shape_matched_cold_schedule(
            shortest_schedule,
            control_index,
            PRIMARY_QUERY_BUDGET,
        )
        shape_result = _prospective_policy_result(
            "syntax_only_shape_matched_hash_schedule",
            shape_schedule,
            world,
            complete_strict_clauses,
            complete_basis,
        )
        shape_rows.append(
            _prospective_compact_row(control_index, shape_schedule, shape_result)
        )

        tie_schedule = build_source_exact_shape_matched_tie_schedule(
            source_exact_candidates,
            shortest_schedule,
            control_index,
            PRIMARY_QUERY_BUDGET,
        )
        tie_result = _prospective_policy_result(
            "source_exact_shape_matched_tie",
            tie_schedule,
            world,
            complete_strict_clauses,
            complete_basis,
        )
        tie_rows.append(
            _prospective_compact_row(control_index, tie_schedule, tie_result)
        )

        random_schedule = build_source_exact_random_schedule(
            three_extents,
            control_index,
            PRIMARY_QUERY_BUDGET,
        )
        random_result = _prospective_policy_result(
            "source_exact_random_order",
            random_schedule,
            world,
            complete_strict_clauses,
            complete_basis,
        )
        random_rows.append(
            _prospective_compact_row(control_index, random_schedule, random_result)
        )

    budget_results: list[dict[str, object]] = []
    for budget in ROBUSTNESS_BUDGETS:
        shortest_budget = _prospective_policy_result(
            "frozen_v020_source_exact_shortest_first",
            shortest_schedule[:budget],
            world,
            complete_strict_clauses,
            complete_basis,
        )
        inherited_budget = _prospective_policy_result(
            "historical_v010_active_memory_then_simplicity",
            inherited_schedule[:budget],
            world,
            complete_strict_clauses,
            complete_basis,
        )
        budget_results.append({
            "query_budget": budget,
            "frozen_v020_shortest_first": {
                "exact_clause_count": shortest_budget["exact_clause_count"],
                "literal_minimal_exact_clause_count": shortest_budget[
                    "literal_minimal_exact_clause_count"
                ],
                "irredundant_promoted_basis_count": shortest_budget[
                    "irredundant_promoted_basis_count"
                ],
                **shortest_budget["theory_recall"],
            },
            "historical_v010_active_memory": {
                "exact_clause_count": inherited_budget["exact_clause_count"],
                "literal_minimal_exact_clause_count": inherited_budget[
                    "literal_minimal_exact_clause_count"
                ],
                "irredundant_promoted_basis_count": inherited_budget[
                    "irredundant_promoted_basis_count"
                ],
                **inherited_budget["theory_recall"],
            },
        })

    vocabulary_audit = target_vocabulary_audit(world)
    positive_counts = vocabulary_audit["positive_counts"]
    result: dict[str, object] = {
        "version": PUBLIC_VERSION,
        "lineage_version": LINEAGE_VERSION,
        "schema_version": SCHEMA_VERSION,
        "title": "Prospective Source-Theorem Transfer to a Direct Stratified Four-State Operation Benchmark",
        "release_name": "youvan-ai-v0.3.0-direct-stratified-world-transfer",
        "supersedes": {
            "release": "youvan-ai-v0.2.0-calibrated-theorem-transfer",
            "identity_sha256": V020_IDENTITY_SHA256,
        },
        "frozen_policy_parent": {
            "version": "0.2.0",
            "identity_sha256": V020_IDENTITY_SHA256,
            "policy": "source_exact_shortest_first",
            "query_budget": PRIMARY_QUERY_BUDGET,
            "schedule_sha256": V020_SUCCESSOR_SCHEDULE_SHA256,
        },
        "protocol": {
            "prospective_dimension": (
                "the theorem schedule was frozen in v0.2.0 before evaluation on the direct "
                "four-state benchmark introduced in this release"
            ),
            "target_design_disclosure": (
                "the target generator was structurally stratified to avoid the severe predicate "
                "degeneracy of a purely uniform random sample; it is not an untouched external benchmark"
            ),
            "three_world_operation_tables_used_in_target_generation": False,
            "target_predicate_extents_used_during_schedule_construction": False,
            "query_budget": PRIMARY_QUERY_BUDGET,
            "primary_metric": (
                "recall of the benchmark-complete literal-minimal transferred theorem pool and its "
                "propositionally irredundant basis"
            ),
            "secondary_metrics": [
                "exact theorem count",
                "literal-minimal exact theorem count",
                "raw irredundant basis size, disclosed as nonmonotonic",
            ],
            "authority": (
                "only exhaustive evaluation over all 16,384 declared direct four-state "
                "operations may certify a target theorem"
            ),
        },
        "problem": {
            "three_world_operation_count": atlas.OPERATION_COUNT,
            "portable_atom_count": len(PORTABLE_ATOMS),
            "portable_atoms": list(PORTABLE_ATOMS),
            "source_exact_candidate_count": len(source_exact_candidates),
            "query_widths": [2, 3],
            "primary_query_budget": PRIMARY_QUERY_BUDGET,
        },
        "upstream_v310_audit": upstream_audit,
        "direct_stratified_four_world_certificate": {
            "carrier_order": FOUR_ORDER,
            "operation_count": DIRECT_STRATIFIED_WORLD_SIZE,
            "unique_table_count": len(set(world["table_codes"])),
            "fraction_of_all_four_tables": DIRECT_STRATIFIED_WORLD_SIZE / (4**16),
            "stratum_order": list(DIRECT_STRATUM_ORDER),
            "stratum_operation_counts": world["stratum_counts"],
            "stratum_generated_counts": world["generated_counts"],
            "stratum_duplicate_counts": world["duplicate_counts"],
            "table_codes_sha256": world["table_codes_sha256"],
            "extent_sha256": world["extent_sha256"],
            "stratum_extent_sha256": world["stratum_extent_sha256"],
            "selection_rule": (
                "direct four-state structural generators plus a public SHA-256-derived affine "
                "permutation of uint32 table codes; duplicates are removed in frozen stratum order"
            ),
            "complete_target_claim": (
                "complete over the declared 16,384-operation stratified direct benchmark, "
                "not over all 4,294,967,296 four-element binary operations"
            ),
        },
        "target_predicate_positive_counts": positive_counts,
        "target_vocabulary_audit": vocabulary_audit,
        "public_successor_schedule": list(shortest_schedule),
        "prospective_transfer": {
            "query_budget": PRIMARY_QUERY_BUDGET,
            "frozen_v020_shortest_first_policy": shortest_result,
            "historical_v010_active_memory_policy": inherited_result,
            "shape_matched_syntax_controls": _prospective_control_block(
                shape_rows,
                shortest_result,
            ),
            "source_exact_shape_matched_tie_controls": _prospective_control_block(
                tie_rows,
                shortest_result,
            ),
            "source_exact_random_order_controls": _prospective_control_block(
                random_rows,
                shortest_result,
            ),
        },
        "complete_source_theorem_pool_transfer": {
            "scope": "benchmark-complete over the declared 16,384-operation direct stratified target",
            "source_exact_candidate_count": len(source_exact_candidates),
            **complete_verified,
            "strict_clauses": [list(clause) for clause in complete_strict_clauses],
        },
        "budget_transfer": budget_results,
        "successor_basis_annotations": annotate_promoted_basis(
            shortest_result["promoted_basis"],
            vocabulary_audit,
        ),
        "findings": {
            "direct_stratified_world_transfer": (
                "the source-theorem filter remains strongly enriched on a direct four-state "
                "world not constructed from three-state operation tables"
            ),
            "frozen_shortest_first_policy": (
                "the shortest-first width/sign restriction transfers strongly; the frozen schedule "
                "exceeds unrestricted random orders on strict yield and exceeds their mean on theory recall"
            ),
            "within_shape_tie_break": (
                "the particular frozen hash tie-break is not privileged: shape-identical exact-source "
                "controls sometimes exceed it, so the robust result is the simplicity restriction rather than one tie ordering"
            ),
            "raw_basis_count": (
                "not a valid standalone ranking objective: a smaller coherent theory can have "
                "a smaller irredundant presentation while entailing more of the complete theory"
            ),
            "vocabulary": (
                "all 27 portable predicates occur nontrivially in the direct benchmark; exact "
                "extent aliases are still disclosed"
            ),
        },
        "claim_boundary": {
            "computed": (
                "Exact transfer of a frozen three-world theorem schedule is measured on a "
                "deterministic, structurally diversified, direct four-element benchmark with "
                "matched syntax controls, shape-identical exact-source tie controls, and "
                "identical-theorem-pool ranking controls."
            ),
            "not_claimed": (
                "uniform sampling from all four-element operations, coverage of all 2^32 tables, "
                "historically blind preregistration of the target generator, transfer to order five "
                "or a different signature, autonomous invention of the benchmark, natural-language "
                "mathematical understanding, or general mathematical intelligence."
            ),
        },
        "source_sha256": {
            name: file_sha256(source_dir / name)
            for name in (
                PARENT_RESULT_FILENAME,
                "atlas.py",
                "theory_memory.py",
                "grammar_operator_selection.py",
                "syntax_tree_mutation.py",
                "cross_world_transfer.py",
            )
        },
    }
    result["audit"] = audit_cross_world_result(result)
    if not result["audit"]["passed"]:
        failures = [
            row["name"]
            for row in result["audit"]["checks"]
            if not row["passed"]
        ]
        raise AssertionError(
            "prospective direct-stratified transfer audit failed: " + ", ".join(failures)
        )
    result["identity_sha256"] = canonical_json_sha256(result)
    return result


def write_cross_world_result(source_dir: Path, output_path: Path) -> dict[str, object]:
    result = build_cross_world_result(source_dir)
    write_json(output_path, result)
    return result


def audit_frozen_cross_world(
    source_dir: Path,
    result_path: Path,
) -> dict[str, object]:
    frozen = json.loads(result_path.read_text(encoding="utf-8"))
    rebuilt = build_cross_world_result(source_dir)
    identical = frozen == rebuilt
    return {
        "version": PUBLIC_VERSION,
        "lineage_version": LINEAGE_VERSION,
        "result": result_path.name,
        "frozen_audit_passed": bool(frozen.get("audit", {}).get("passed")),
        "rebuilt_audit_passed": bool(rebuilt.get("audit", {}).get("passed")),
        "semantic_document_identical": identical,
        "frozen_identity_sha256": frozen.get("identity_sha256"),
        "rebuilt_identity_sha256": rebuilt.get("identity_sha256"),
        "passed": (
            bool(frozen.get("audit", {}).get("passed"))
            and bool(rebuilt.get("audit", {}).get("passed"))
            and identical
        ),
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    subparsers = parser.add_subparsers(dest="command", required=True)
    build_parser = subparsers.add_parser(
        "cross-world-transfer",
        help="run the Youvan.ai v0.3.0 prospective direct-stratified-world stage",
    )
    build_parser.add_argument("--source-dir", type=Path, default=Path("."))
    build_parser.add_argument("--output", type=Path, default=Path(RESULT_FILENAME))
    audit_parser = subparsers.add_parser(
        "audit-cross-world-transfer",
        help="rebuild and compare the frozen prospective result",
    )
    audit_parser.add_argument("--source-dir", type=Path, default=Path("."))
    audit_parser.add_argument("--result", type=Path, default=Path(RESULT_FILENAME))
    args = parser.parse_args()
    if args.command == "cross-world-transfer":
        result = write_cross_world_result(args.source_dir, args.output)
        primary = result["prospective_transfer"]
        shortest = primary["frozen_v020_shortest_first_policy"]
        random_controls = primary["source_exact_random_order_controls"]
        print(json.dumps({
            "version": result["version"],
            "lineage_version": result["lineage_version"],
            "audit_passed": result["audit"]["passed"],
            "direct_stratified_world_operation_count": result[
                "direct_stratified_four_world_certificate"
            ]["operation_count"],
            "shortest_first_literal_minimal_theorems": shortest[
                "literal_minimal_exact_clause_count"
            ],
            "shortest_first_complete_theorem_recall": shortest[
                "theory_recall"
            ]["complete_literal_minimal_theorem_recall"],
            "random_control_theorem_recall_maximum": random_controls[
                "complete_literal_minimal_theorem_entailment_count_summary"
            ]["maximum"],
            "identity_sha256": result["identity_sha256"],
        }, sort_keys=True, indent=2))
        return 0
    audit = audit_frozen_cross_world(args.source_dir, args.result)
    print(json.dumps(audit, sort_keys=True, indent=2))
    return 0 if audit["passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
