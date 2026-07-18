"""Causal verifier-grounded curriculum over the three-state operation atlas.

Unlike the v2.5 replay curriculum, this module never loads exact labels for an
unselected training orbit.  The learner sees verifier-blind height-two
candidate descriptors, chooses an orbit, and only then asks the exact finite
verifier to execute all candidates for that orbit.  The resulting experience
is appended to a training ledger, theorem memory is updated, both learned
guides are retrained, and the process repeats.

Validation and sealed-test orbits are held by a separate evaluator.  Global
rule certification is an explicit final exact pass and is not used to guide
training.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
from collections import Counter, defaultdict
from dataclasses import dataclass, field
from pathlib import Path
from typing import Mapping, Sequence

import atlas
import curriculum as replay
import learned_guide as lg
import term_search as ts

__version__ = "3.2.1"
SCHEMA_VERSION = 1
DEFAULT_CYCLES = 5
BOOTSTRAP_ORBITS = 128
ORBIT_BUDGET_PER_CYCLE = 128
TARGETS = ts.TARGETS
RARE_TARGETS = replay.RARE_TARGETS
TARGET_ATOM = replay.TARGET_ATOM

FORBIDDEN_PROPOSAL_KEYS = frozenset({
    "labels", "utility", "result_function", "result_function_code",
    "result_canonical_code", "result_first_known_by_height_two",
})


def enforce_verifier_blind_proposal(proposal: Mapping[str, object]) -> None:
    """Reject any proposal containing sealed exact-verifier outputs.

    This is an explicit runtime boundary rather than an ``assert`` so it remains
    active under optimized Python execution (``python -O``).
    """
    leaked = sorted(FORBIDDEN_PROPOSAL_KEYS & proposal.keys())
    if leaked:
        raise ValueError(f"verifier-blind proposal contains forbidden keys: {leaked}")

_GLOBAL_PROPOSAL_CACHE: dict[int, tuple[dict[str, object], ...]] = {}
_GLOBAL_EXACT_EVENT_CACHE: dict[int, tuple[dict[str, object], ...]] = {}


def _decode_function_code(code: int, arity: int) -> list[int]:
    values = []
    for _ in range(atlas.ORDER ** arity):
        values.append(code % atlas.ORDER)
        code //= atlas.ORDER
    return values


def preload_exact_event_cache(trace_path: Path) -> dict[str, int]:
    """Load the complete exact height-two event atlas from a frozen trace.

    The trace contains exact verifier outputs for every operation orbit but
    omits redundant function arrays.  Those arrays are reconstructed from the
    base-three codes.  This is a performance cache only: the same event IDs,
    labels, utilities, and function codes remain authoritative.
    """
    if _GLOBAL_EXACT_EVENT_CACHE and _GLOBAL_PROPOSAL_CACHE:
        return {
            "operation_count": len(_GLOBAL_EXACT_EVENT_CACHE),
            "event_count": sum(len(rows) for rows in _GLOBAL_EXACT_EVENT_CACHE.values()),
        }
    grouped: dict[int, list[dict[str, object]]] = defaultdict(list)
    with ts.open_trace_text(trace_path, "rt") as handle:
        lines = tuple(handle)
    for line in lines:
        if not line.strip():
            continue
        row = json.loads(line)
        arity = int(row["arity"])
        operation = int(row["operation_representative"])
        row["left_function"] = _decode_function_code(int(row["left_function_code"]), arity)
        row["right_function"] = _decode_function_code(int(row["right_function_code"]), arity)
        row["result_function"] = _decode_function_code(int(row["result_function_code"]), arity)
        row["operation_table"] = atlas.compact_table(atlas.decode_table(operation))
        grouped[operation].append(row)
    proposal_keys = {
        "event_id", "version", "split", "orbit_index", "operation_representative",
        "operation_table", "arity", "source_height", "target_height", "candidate_term",
        "left_function_code", "right_function_code", "left_function", "right_function",
        "left_height", "right_height", "prior_closure_size",
    }
    for operation, rows in grouped.items():
        replay.prepare_tokens(rows)
        exact_rows = tuple(rows)
        proposals = []
        for row in rows:
            proposal = {key: row[key] for key in proposal_keys}
            proposal["_tokens"] = row["_tokens"]
            proposals.append(proposal)
        _GLOBAL_EXACT_EVENT_CACHE[operation] = exact_rows
        _GLOBAL_PROPOSAL_CACHE[operation] = tuple(proposals)
    return {
        "operation_count": len(grouped),
        "event_count": sum(len(rows) for rows in grouped.values()),
    }



def _hash_key(namespace: str, value: object) -> bytes:
    return hashlib.sha256(f"{namespace}:{value}".encode("utf-8")).digest()


def candidate_proposals_for_record(record: atlas.OrbitRecord) -> tuple[dict[str, object], ...]:
    """Return candidate descriptors without executing candidate results."""
    table = atlas.decode_table(record.representative)
    proposals: list[dict[str, object]] = []
    split = ts._split_name(record.representative)  # deterministic public protocol
    for arity in (1, 2):
        known, _ = atlas.closure_with_witness(table, arity, ts.TRAIN_SOURCE_HEIGHT)
        items = sorted(known.items(), key=ts._term_sort_key)
        for left_index, (left, (left_height, left_term)) in enumerate(items):
            for right_index, (right, (right_height, right_term)) in enumerate(items):
                proposal = {
                    "event_id": f"op{record.representative}:a{arity}:h{ts.TARGET_HEIGHT}:p{left_index}-{right_index}",
                    "version": __version__,
                    "split": split,
                    "orbit_index": record.orbit_index,
                    "operation_representative": record.representative,
                    "operation_table": record.profile["table"],
                    "arity": arity,
                    "source_height": ts.TRAIN_SOURCE_HEIGHT,
                    "target_height": ts.TARGET_HEIGHT,
                    "candidate_term": atlas.term_text((left_term, right_term)),
                    "left_function_code": ts.encode_function(left),
                    "right_function_code": ts.encode_function(right),
                    "left_function": list(left),
                    "right_function": list(right),
                    "left_height": left_height,
                    "right_height": right_height,
                    "prior_closure_size": len(known),
                }
                enforce_verifier_blind_proposal(proposal)
                proposals.append(proposal)
    replay.prepare_tokens(proposals)
    return tuple(proposals)


@dataclass
class ExactFiniteVerifier:
    records_by_operation: Mapping[int, atlas.OrbitRecord]
    proposal_cache: dict[int, tuple[dict[str, object], ...]] = field(default_factory=dict)
    exact_cache: dict[int, tuple[dict[str, object], ...]] = field(default_factory=dict)
    exact_evaluation_log: list[dict[str, object]] = field(default_factory=list)

    def proposals(self, operation: int) -> tuple[dict[str, object], ...]:
        if operation not in self.proposal_cache:
            if operation not in _GLOBAL_PROPOSAL_CACHE:
                _GLOBAL_PROPOSAL_CACHE[operation] = candidate_proposals_for_record(
                    self.records_by_operation[operation]
                )
            self.proposal_cache[operation] = _GLOBAL_PROPOSAL_CACHE[operation]
        return self.proposal_cache[operation]

    def evaluate(self, operation: int, *, purpose: str, cycle: int | None = None) -> tuple[dict[str, object], ...]:
        first = operation not in self.exact_cache
        if first:
            if operation not in _GLOBAL_EXACT_EVENT_CACHE:
                rows = [dict(row) for row in ts.candidate_events_for_record(self.records_by_operation[operation])]
                replay.prepare_tokens(rows)
                self._audit_exact_rows(operation, rows)
                _GLOBAL_EXACT_EVENT_CACHE[operation] = tuple(rows)
            self.exact_cache[operation] = _GLOBAL_EXACT_EVENT_CACHE[operation]
        self.exact_evaluation_log.append({
            "operation_representative": operation,
            "purpose": purpose,
            "cycle": cycle,
            "first_exact_evaluation": first,
            "event_count": len(self.exact_cache[operation]),
        })
        return self.exact_cache[operation]

    def evaluate_many(self, operations: Sequence[int], *, purpose: str, cycle: int | None = None) -> tuple[dict[str, object], ...]:
        return tuple(
            row
            for operation in operations
            for row in self.evaluate(operation, purpose=purpose, cycle=cycle)
        )

    @staticmethod
    def _audit_exact_rows(operation: int, rows: Sequence[Mapping[str, object]]) -> None:
        table = atlas.decode_table(operation)
        for row in rows:
            left = tuple(int(value) for value in row["left_function"])
            right = tuple(int(value) for value in row["right_function"])
            result = atlas.apply_table_pointwise(table, left, right)
            if ts.encode_function(result) != int(row["result_function_code"]):
                raise AssertionError(f"exact verifier mismatch for {row['event_id']}")


def split_operations(records: Sequence[atlas.OrbitRecord]) -> dict[str, tuple[int, ...]]:
    grouped: dict[str, list[int]] = defaultdict(list)
    for record in records:
        grouped[ts._split_name(record.representative)].append(record.representative)
    return {key: tuple(sorted(value)) for key, value in grouped.items()}


def base_predicates(record: atlas.OrbitRecord) -> dict[str, bool]:
    empty: dict[str, object] = {}
    return {
        atom[0]: replay._atom_holds(atom, record.profile, empty)
        for atom in replay.BASE_ATOMS
    }


def outcome_aggregate(events: Sequence[Mapping[str, object]]) -> dict[str, object]:
    return replay.aggregate_operations({int(events[0]["operation_representative"]): events})[
        int(events[0]["operation_representative"])
    ]


def predicates_for_operations(
    operations: Sequence[int],
    records_by_operation: Mapping[int, atlas.OrbitRecord],
    events_by_operation: Mapping[int, Sequence[Mapping[str, object]]],
) -> dict[int, dict[str, bool]]:
    result: dict[int, dict[str, bool]] = {}
    for operation in operations:
        aggregate = outcome_aggregate(events_by_operation[operation])
        record = records_by_operation[operation]
        result[operation] = {
            atom[0]: replay._atom_holds(atom, record.profile, aggregate)
            for atom in (*replay.BASE_ATOMS, *replay.CURRICULUM_ATOMS)
        }
    return result


def validate_rules_named(
    rules: Sequence[Mapping[str, object]],
    operations: Sequence[int],
    predicates: Mapping[int, Mapping[str, bool]],
    *,
    prefix: str,
) -> list[dict[str, object]]:
    output: list[dict[str, object]] = []
    for rule in rules:
        premises = tuple(str(value) for value in rule["premises"])
        target = str(rule["target_atom"])
        support = [op for op in operations if all(predicates[op][name] for name in premises)]
        violations = [op for op in support if not predicates[op][target]]
        output.append({
            **rule,
            f"{prefix}_support": len(support),
            f"{prefix}_violation_count": len(violations),
            f"{prefix}_minimal_counterexample": min(violations) if violations else None,
            f"{prefix}_valid": bool(support) and not violations,
        })
    return output


def target_from_atom(atom: str) -> str | None:
    for target, target_atom in TARGET_ATOM.items():
        if target_atom == atom:
            return target
    return None


def memory_credit(
    operation: int,
    objectives: Sequence[str],
    memory_rules: Sequence[Mapping[str, object]],
    base_rows: Mapping[int, Mapping[str, bool]],
    transfer_rules: Sequence[Mapping[str, object]] = (),
) -> dict[str, object]:
    """Allocate direct theorem credit and bounded transfer-market credit.

    Direct certified theorem bonuses are additive and protected.  Indirect
    transfer hypotheses may optionally declare a shared ``market_pool`` and
    ``market_cap``.  Matching hypotheses in the same pool compete for that
    finite cap, so correlated gates cannot manufacture score merely by being
    duplicated.  Unpooled transfer rules retain the v2.9 behavior.
    """
    direct_bonus = 0.0
    transfer_bonus = 0.0
    matched: list[str] = []
    row = base_rows[operation]
    for rule in memory_rules:
        target = target_from_atom(str(rule["target_atom"]))
        if target not in objectives:
            continue
        premises = tuple(str(value) for value in rule["premises"])
        if all(row.get(name, False) for name in premises):
            support = int(rule.get("validation_support", rule.get("support", 0)))
            direct_bonus += min(1.25, 0.10 * math.log1p(support))
            matched.append(str(rule["rule_id"]))

    pooled: dict[str, list[tuple[Mapping[str, object], float]]] = defaultdict(list)
    unpooled: list[tuple[Mapping[str, object], float]] = []
    for rule in transfer_rules:
        premises = tuple(str(value) for value in rule["premises"])
        if not all(row.get(name, False) for name in premises):
            continue
        objective_bonuses = rule.get("objective_bonuses", {})
        active = [float(objective_bonuses[target]) for target in objectives if target in objective_bonuses]
        if not active:
            continue
        bid = max(active)
        pool = str(rule.get("market_pool", ""))
        if pool:
            pooled[pool].append((rule, bid))
        else:
            unpooled.append((rule, bid))

    allocations: list[dict[str, object]] = []
    for rule, bid in unpooled:
        transfer_bonus += bid
        policy_id = str(rule["policy_id"])
        matched.append(policy_id)
        allocations.append({
            "market_pool": None,
            "policy_id": policy_id,
            "bid": bid,
            "allocated_credit": bid,
        })

    for pool in sorted(pooled):
        entries = pooled[pool]
        caps = [float(rule.get("market_cap", 0.0)) for rule, _ in entries]
        if not caps or any(cap <= 0.0 for cap in caps):
            raise ValueError(f"pooled transfer rules require positive market_cap: {pool}")
        cap = min(caps)
        total_bid = sum(bid for _, bid in entries)
        allocated_total = min(cap, total_bid)
        transfer_bonus += allocated_total
        for rule, bid in entries:
            policy_id = str(rule["policy_id"])
            matched.append(policy_id)
            share = 0.0 if total_bid == 0.0 else allocated_total * bid / total_bid
            allocations.append({
                "market_pool": pool,
                "policy_id": policy_id,
                "bid": bid,
                "allocated_credit": share,
                "pool_cap": cap,
                "pool_total_bid": total_bid,
                "pool_allocated_credit": allocated_total,
            })

    return {
        "total_bonus": direct_bonus + transfer_bonus,
        "direct_bonus": direct_bonus,
        "transfer_bonus": transfer_bonus,
        "matched_rule_ids": matched,
        "transfer_market_allocations": allocations,
    }


def memory_bonus(
    operation: int,
    objectives: Sequence[str],
    memory_rules: Sequence[Mapping[str, object]],
    base_rows: Mapping[int, Mapping[str, bool]],
    transfer_rules: Sequence[Mapping[str, object]] = (),
) -> tuple[float, list[str]]:
    """Backward-compatible two-field view of :func:`memory_credit`."""
    credit = memory_credit(operation, objectives, memory_rules, base_rows, transfer_rules)
    return float(credit["total_bonus"]), list(credit["matched_rule_ids"])


def objective_need(
    selected_events: Sequence[Mapping[str, object]],
    validation_metrics: Mapping[str, object],
    memory_rules: Sequence[Mapping[str, object]],
    objective_streaks: Mapping[str, int],
    recent_positive_gain: Mapping[str, int],
) -> dict[str, float]:
    incoming = Counter(str(rule["target_atom"]) for rule in memory_rules)
    output: dict[str, float] = {}
    for target in TARGETS:
        applicable = [row for row in selected_events if ts.target_applicable(row, target)]
        positives = sum(bool(row["labels"][target]) for row in applicable)
        positive_operations = len({
            int(row["operation_representative"])
            for row in applicable if bool(row["labels"][target])
        })
        prevalence = positives / max(1, len(applicable))
        metric = validation_metrics["target_metrics"][target]
        hit5 = float(metric["hit_rate_at_5"] or 0.0)
        ap = float(metric["average_precision"] or 0.0)
        explanation = incoming[TARGET_ATOM[target]]
        scarcity = 1.0 / math.sqrt(1.0 + positive_operations)
        rarity = 1.0 / math.sqrt(max(prevalence, 1e-6))
        ranking_gap = 1.0 + (1.0 - hit5) + 0.5 * (1.0 - ap)
        explanation_gap = 1.0 / math.sqrt(1.0 + explanation)
        recent_gain = int(recent_positive_gain.get(target, 0))
        saturation = 1.0 / math.sqrt(1.0 + recent_gain)
        cooldown = 0.45 ** int(objective_streaks.get(target, 0))
        output[target] = scarcity * rarity * ranking_gap * explanation_gap * saturation * cooldown
    return output


def choose_objectives(
    need: Mapping[str, float],
    *,
    policy: str = "rare_core",
) -> tuple[str, ...]:
    """Select objectives under an explicit, auditable curriculum policy."""
    rare_core = ("group", "quasigroup", "semilattice")
    if policy == "rare_core":
        return rare_core
    if policy == "core_frontier":
        frontier_pool = tuple(target for target in TARGETS if target not in rare_core)
        frontier = max(frontier_pool, key=lambda target: (float(need[target]), target))
        return (*rare_core, frontier)
    if policy == "balanced_roles":
        groups = (
            rare_core,
            ("two_state_retraction", "meet_bridge"),
            ("novel_function", "new_derived_isomorphism_type", "new_property_signature", "useful_structure"),
        )
        return tuple(max(group, key=lambda target: (float(need[target]), target)) for group in groups)
    raise ValueError(f"unknown objective policy: {policy}")

def scout_proposals(proposals: Sequence[Mapping[str, object]], limit: int = 8) -> tuple[Mapping[str, object], ...]:
    """Deterministic verifier-blind low-cost scout sample for orbit acquisition."""
    if len(proposals) <= limit:
        return tuple(proposals)
    ranked = sorted(proposals, key=lambda row: (_hash_key("proposal-scout", row["event_id"]), str(row["event_id"])))
    return tuple(ranked[:limit])

def cached_utility_predict(
    utility_guide: ts.SparseLinearTermUtilityGuide,
    event: Mapping[str, object],
    target_guide: ts.TargetLogOddsGuide,
) -> float:
    features = replay.cached_utility_features(event, target_guide)
    raw = sum(utility_guide.weights.get(name, 0.0) * value for name, value in features.items())
    return max(0.0, min(1.0, raw))

def operation_score(
    operation: int,
    proposals: Sequence[Mapping[str, object]],
    target_guide: ts.TargetLogOddsGuide,
    utility_guide: ts.SparseLinearTermUtilityGuide,
    objectives: Sequence[str],
    memory_rules: Sequence[Mapping[str, object]],
    base_rows: Mapping[int, Mapping[str, bool]],
    *,
    transfer_rules: Sequence[Mapping[str, object]] = (),
    use_utility: bool = True,
    use_memory: bool = True,
    scout_limit: int = 8,
) -> dict[str, object]:
    proposals = scout_proposals(proposals, scout_limit)
    target_maxima = {target: -20.0 for target in objectives}
    utility_shortlist: list[tuple[float, str, Mapping[str, object]]] = []
    for proposal in proposals:
        proposal_best = -20.0
        for target in objectives:
            if not ts.target_applicable(proposal, target):
                continue
            score = replay.cached_target_score(target_guide, proposal, target)
            if score > target_maxima[target]:
                target_maxima[target] = score
            if score > proposal_best:
                proposal_best = score
        utility_shortlist.append((proposal_best, str(proposal["event_id"]), proposal))
    clipped = [max(-20.0, min(20.0, value)) for value in target_maxima.values()]
    exploitation = max(clipped, default=-20.0)
    uncertainty = sum(abs(value) < 1.5 for value in clipped) / max(1, len(clipped))
    predicted_utility = 0.0
    if use_utility:
        top_candidates = sorted(utility_shortlist, key=lambda row: (-row[0], row[1]))[:2]
        predicted_utility = max(
            (cached_utility_predict(utility_guide, row[2], target_guide) for row in top_candidates),
            default=0.0,
        )
    credit = {
        "total_bonus": 0.0,
        "direct_bonus": 0.0,
        "transfer_bonus": 0.0,
        "matched_rule_ids": [],
        "transfer_market_allocations": [],
    }
    if use_memory:
        credit = memory_credit(
            operation, objectives, memory_rules, base_rows, transfer_rules
        )
    theorem_bonus = float(credit["total_bonus"])
    matched_rules = list(credit["matched_rule_ids"])
    combined = exploitation + 0.55 * predicted_utility + 0.25 * uncertainty + theorem_bonus
    return {
        "combined_score": combined,
        "target_max_scores": target_maxima,
        "predicted_utility": predicted_utility,
        "uncertainty": uncertainty,
        "memory_bonus": theorem_bonus,
        "direct_memory_bonus": float(credit["direct_bonus"]),
        "transfer_memory_bonus": float(credit["transfer_bonus"]),
        "matched_memory_rules": matched_rules,
        "matched_transfer_rules": [
            rule_id for rule_id in matched_rules if rule_id.startswith("transfer_")
        ],
        "transfer_market_allocations": list(credit["transfer_market_allocations"]),
    }

def select_from_score_details(
    unselected: Sequence[int],
    score_details: Mapping[int, Mapping[str, object]],
    records_by_operation: Mapping[int, atlas.OrbitRecord],
    count: int,
    cycle: int,
) -> tuple[int, ...]:
    """Apply the deterministic exploit/uncertainty/diversity scheduler.

    Keeping scheduling separate from score construction permits exact
    counterfactual interventions on theorem-memory contributions without
    re-running the learned candidate scorer.
    """
    scored = [
        (
            float(score_details[operation]["combined_score"]),
            _hash_key(f"causal-{cycle}", operation),
            operation,
            score_details[operation],
        )
        for operation in unselected
    ]
    scored.sort(key=lambda row: (-row[0], row[1], row[2]))

    exploit_count = count // 2
    uncertainty_count = count // 4
    chosen: list[int] = [row[2] for row in scored[:exploit_count]]

    uncertain = sorted(
        (row for row in scored if row[2] not in chosen),
        key=lambda row: (-float(row[3]["uncertainty"]), row[1], row[2]),
    )
    chosen.extend(row[2] for row in uncertain[:uncertainty_count])

    signature_counts: Counter[tuple[object, ...]] = Counter()
    diversity_rows = sorted(
        (row for row in scored if row[2] not in chosen),
        key=lambda row: (_hash_key(f"causal-diversity-{cycle}", row[2]), row[2]),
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
        chosen.extend(row[2] for row in scored if row[2] not in chosen)
        chosen = chosen[:count]
    return tuple(sorted(chosen))


def select_next_operations(
    unselected: Sequence[int],
    verifier: ExactFiniteVerifier,
    records_by_operation: Mapping[int, atlas.OrbitRecord],
    target_guide: ts.TargetLogOddsGuide,
    utility_guide: ts.SparseLinearTermUtilityGuide,
    objectives: Sequence[str],
    memory_rules: Sequence[Mapping[str, object]],
    base_rows: Mapping[int, Mapping[str, bool]],
    count: int,
    cycle: int,
    *,
    transfer_rules: Sequence[Mapping[str, object]] = (),
    use_utility: bool = True,
    use_memory: bool = True,
    scout_limit: int = 8,
) -> tuple[tuple[int, ...], list[dict[str, object]]]:
    score_details: dict[int, dict[str, object]] = {}
    for operation in unselected:
        score_details[operation] = operation_score(
            operation,
            verifier.proposals(operation),
            target_guide,
            utility_guide,
            objectives,
            memory_rules,
            base_rows,
            transfer_rules=transfer_rules,
            use_utility=use_utility,
            use_memory=use_memory,
            scout_limit=scout_limit,
        )
    chosen = select_from_score_details(
        unselected, score_details, records_by_operation, count, cycle
    )
    details = [{
        "cycle": cycle,
        "operation_representative": operation,
        "operation_table": records_by_operation[operation].profile["table"],
        "objectives": list(objectives),
        **score_details[operation],
    } for operation in chosen]
    return chosen, details


def baseline_schedule(train_operations: Sequence[int], bootstrap: Sequence[int], cycles: int, budget: int) -> tuple[int, ...]:
    chosen = list(bootstrap)
    remaining = sorted(set(train_operations) - set(chosen), key=lambda op: _hash_key("matched-baseline", op))
    chosen.extend(remaining[: cycles * budget])
    return tuple(sorted(chosen))


def _positive_operation_counts(events: Sequence[Mapping[str, object]]) -> dict[str, int]:
    return {
        target: len({
            int(row["operation_representative"])
            for row in events
            if ts.target_applicable(row, target) and bool(row["labels"][target])
        })
        for target in TARGETS
    }


def run_causal_curriculum(
    *,
    cycles: int = DEFAULT_CYCLES,
    bootstrap_count: int = BOOTSTRAP_ORBITS,
    cycle_budget: int = ORBIT_BUDGET_PER_CYCLE,
    use_utility: bool = True,
    use_memory: bool = True,
    global_predicates_path: Path | None = None,
    objective_policy: str = "rare_core",
    scout_limit: int = 8,
    memory_rule_ids: frozenset[str] | None = None,
    transfer_rules: Sequence[Mapping[str, object]] = (),
) -> dict[str, object]:
    records = atlas.enumerate_orbits()
    records_by_operation = {record.representative: record for record in records}
    splits = split_operations(records)
    verifier = ExactFiniteVerifier(records_by_operation)
    base_rows = {record.representative: base_predicates(record) for record in records}

    validation_events = verifier.evaluate_many(splits["validation"], purpose="validation")
    validation_by_operation = replay.group_events(validation_events)
    validation_predicates = predicates_for_operations(
        splits["validation"], records_by_operation, validation_by_operation
    )

    bootstrap = replay.bootstrap_operations(
        splits["train"], records_by_operation, bootstrap_count
    )
    selected: set[int] = set(bootstrap)
    training_events_by_operation: dict[int, tuple[dict[str, object], ...]] = {}
    memory: dict[str, dict[str, object]] = {}
    cycle_reports: list[dict[str, object]] = []
    selection_trace: list[dict[str, object]] = []
    objective_streaks: Counter[str] = Counter()
    previous_objectives: tuple[str, ...] = ()
    previous_positive_counts = {target: 0 for target in TARGETS}
    final_target: ts.TargetLogOddsGuide | None = None
    final_utility: ts.SparseLinearTermUtilityGuide | None = None

    for cycle in range(cycles + 1):
        newly_evaluated = []
        for operation in sorted(selected):
            if operation not in training_events_by_operation:
                rows = verifier.evaluate(operation, purpose="training_acquisition", cycle=cycle)
                training_events_by_operation[operation] = rows
                newly_evaluated.append(operation)
        selected_events = tuple(
            row for operation in sorted(selected)
            for row in training_events_by_operation[operation]
        )
        target_guide = replay.train_target_guide_cached(selected_events)
        utility_guide, utility_training = replay.train_utility_guide_cached(
            selected_events, target_guide, seed=260 + cycle, epochs=5, learning_rate=0.16
        )
        validation_metrics = replay.evaluate_guide(validation_events, target_guide)

        selected_predicates = predicates_for_operations(
            sorted(selected), records_by_operation, training_events_by_operation
        )
        mined = replay.mine_rules(sorted(selected), selected_predicates)
        validated = validate_rules_named(
            mined, splits["validation"], validation_predicates, prefix="validation"
        )
        promoted = [rule for rule in validated if rule["validation_valid"]]
        new_rules: list[dict[str, object]] = []
        for rule in promoted:
            rule_id = str(rule["rule_id"])
            if rule_id not in memory:
                stored = dict(rule)
                stored["first_discovery_cycle"] = cycle
                stored["first_validation_cycle"] = cycle
                memory[rule_id] = stored
                new_rules.append(stored)

        positive_counts = _positive_operation_counts(selected_events)
        recent_positive_gain = {
            target: positive_counts[target] - previous_positive_counts[target]
            for target in TARGETS
        }
        need = objective_need(
            selected_events,
            validation_metrics,
            list(memory.values()),
            objective_streaks,
            recent_positive_gain,
        )
        objectives = choose_objectives(need, policy=objective_policy)
        new_streaks: Counter[str] = Counter()
        for target in TARGETS:
            new_streaks[target] = objective_streaks[target] + 1 if target in objectives and target in previous_objectives else (1 if target in objectives else 0)
        objective_streaks = new_streaks

        cycle_reports.append({
            "cycle": cycle,
            "selected_operation_count": len(selected),
            "selected_operations": sorted(selected),
            "newly_exactly_evaluated_operations": newly_evaluated,
            "newly_exactly_evaluated_count": len(newly_evaluated),
            "selected_event_count": len(selected_events),
            "objectives": list(objectives),
            "objective_need": {key: need[key] for key in sorted(need)},
            "recent_positive_operation_gain": recent_positive_gain,
            "validation": validation_metrics,
            "discoveries": replay.discovery_summary(selected_events),
            "candidate_rule_count": len(mined),
            "validation_promoted_rule_count": len(promoted),
            "new_memory_rule_count": len(new_rules),
            "cumulative_memory_rule_count": len(memory),
            "utility_training_final_rmse": utility_training["history"][-1]["rmse"],
        })
        final_target, final_utility = target_guide, utility_guide
        previous_objectives = objectives
        previous_positive_counts = positive_counts
        if cycle == cycles:
            break

        unselected = sorted(set(splits["train"]) - selected)
        active_memory_rules = [
            rule for rule in memory.values()
            if memory_rule_ids is None or str(rule["rule_id"]) in memory_rule_ids
        ]
        additions, details = select_next_operations(
            unselected,
            verifier,
            records_by_operation,
            target_guide,
            utility_guide,
            objectives,
            active_memory_rules,
            base_rows,
            min(cycle_budget, len(unselected)),
            cycle + 1,
            transfer_rules=transfer_rules,
            use_utility=use_utility,
            use_memory=use_memory,
            scout_limit=scout_limit,
        )
        selection_trace.extend(details)
        selected.update(additions)

    assert final_target is not None and final_utility is not None
    test_events = verifier.evaluate_many(splits["test"], purpose="sealed_test_final")
    active_test = replay.evaluate_guide(test_events, final_target)

    baseline_ops = baseline_schedule(splits["train"], bootstrap, cycles, cycle_budget)
    baseline_events = verifier.evaluate_many(baseline_ops, purpose="matched_baseline_final")
    baseline_target = replay.train_target_guide_cached(baseline_events)
    baseline_test = replay.evaluate_guide(test_events, baseline_target)

    # Explicit final global certification; this pass cannot influence training.
    if global_predicates_path is not None:
        raw_global = json.loads(global_predicates_path.read_text(encoding="utf-8"))
        global_predicates = {
            int(operation): {str(name): bool(value) for name, value in row.items()}
            for operation, row in raw_global.items()
        }
        if set(global_predicates) != set(records_by_operation):
            raise ValueError("global predicate certificate does not cover the complete atlas")
        global_certificate_source = global_predicates_path.name
        global_certificate_sha256 = hashlib.sha256(global_predicates_path.read_bytes()).hexdigest()
    else:
        all_events = verifier.evaluate_many(tuple(sorted(records_by_operation)), purpose="global_certification_final")
        all_by_operation = replay.group_events(all_events)
        global_predicates = predicates_for_operations(
            tuple(sorted(records_by_operation)), records_by_operation, all_by_operation
        )
        global_certificate_source = "fresh exact full-atlas evaluation"
        global_certificate_sha256 = None
    global_validated = validate_rules_named(
        list(memory.values()), tuple(sorted(records_by_operation)), global_predicates, prefix="global"
    )
    globally_certified = [rule for rule in global_validated if rule["global_valid"]]
    globally_rejected = [rule for rule in global_validated if not rule["global_valid"]]

    active_discoveries = replay.discovery_summary(tuple(
        row for operation in sorted(selected) for row in training_events_by_operation[operation]
    ))
    baseline_discoveries = replay.discovery_summary(baseline_events)
    objective_sets = [tuple(row["objectives"]) for row in cycle_reports]
    memory_selected = [row for row in selection_trace if float(row["memory_bonus"]) > 0.0]

    result = {
        "summary": {
            "version": __version__,
            "protocol": "causal exact acquisition with verifier-blind proposals",
            "objective_policy": objective_policy,
            "scout_proposals_per_operation": scout_limit,
            "cycle_count": cycles,
            "bootstrap_operation_count": len(bootstrap),
            "orbit_budget_per_cycle": cycle_budget,
            "final_active_operation_count": len(selected),
            "final_active_event_count": active_discoveries["event_count"],
            "distinct_objective_sets": len(set(objective_sets)),
            "validation_promoted_memory_rules": len(memory),
            "globally_certified_new_rules": len(globally_certified),
            "globally_rejected_provisional_rules": len(globally_rejected),
            "selections_with_positive_memory_bonus": len(memory_selected),
            "utility_model_used_for_selection": use_utility,
            "theorem_memory_used_for_selection": use_memory,
            "memory_selection_filter_enabled": memory_rule_ids is not None,
            "memory_selection_filter_rule_count": None if memory_rule_ids is None else len(memory_rule_ids),
            "prior_episode_transfer_rule_count": len(transfer_rules),
            "selections_with_transfer_bonus": sum(
                bool(row.get("matched_transfer_rules")) for row in selection_trace
            ),
            "active_test_mean_roc_auc": active_test["mean_roc_auc"],
            "matched_baseline_test_mean_roc_auc": baseline_test["mean_roc_auc"],
            "active_minus_matched_baseline_mean_roc_auc": (
                float(active_test["mean_roc_auc"]) - float(baseline_test["mean_roc_auc"])
            ),
            "final_discoveries": active_discoveries,
            "matched_baseline_discoveries": baseline_discoveries,
            "rare_target_enrichment": {
                target: {
                    "active_positive_events": active_discoveries["target_positive_events"][target],
                    "baseline_positive_events": baseline_discoveries["target_positive_events"][target],
                    "event_enrichment_ratio": active_discoveries["target_positive_events"][target] / max(1, baseline_discoveries["target_positive_events"][target]),
                    "active_positive_operations": active_discoveries["target_positive_operations"][target],
                    "baseline_positive_operations": baseline_discoveries["target_positive_operations"][target],
                }
                for target in RARE_TARGETS
            },
            "global_certificate_source": global_certificate_source,
            "global_certificate_sha256": global_certificate_sha256,
            "authority": "candidate results and rule certification are exact finite computations; learned models only order acquisition",
        },
        "evaluation": {
            "version": __version__,
            "split_protocol": {key: len(value) for key, value in splits.items()},
            "active_curriculum": active_test,
            "matched_bootstrap_hash_baseline": baseline_test,
            "cycle_reports": cycle_reports,
            "claim_boundary": {
                "learned": "objective choice and acquisition order within the bounded three-state height-two search space",
                "verified": "every acquired candidate result and every globally certified implication by exact finite semantics",
                "not_claimed": "unbounded theorem discovery, transfer to larger carriers, or independence from the declared finite grammar",
            },
        },
        "memory": {
            "version": __version__,
            "validation_promoted_rules": list(sorted(memory.values(), key=lambda row: str(row["rule_id"]))),
            "global_certification": global_validated,
            "globally_certified_rule_count": len(globally_certified),
            "globally_rejected_rule_count": len(globally_rejected),
        },
        "selection_trace": selection_trace,
        "exact_evaluation_log": verifier.exact_evaluation_log,
        "target_model": final_target.as_dict(),
        "utility_model": final_utility.as_dict(),
        "selected_operations": tuple(sorted(selected)),
        "baseline_operations": baseline_ops,
        "bootstrap_operations": bootstrap,
        "splits": splits,
        "proposal_cache": verifier.proposal_cache,
        "training_events_by_operation": training_events_by_operation,
    }
    result["audit"] = audit_causal_curriculum(result)
    return result


def audit_causal_curriculum(result: Mapping[str, object]) -> dict[str, object]:
    checks: list[dict[str, object]] = []
    def check(name: str, passed: bool, detail: object = None) -> None:
        checks.append({"name": name, "passed": bool(passed), "detail": detail})

    summary = result["summary"]
    evaluation = result["evaluation"]
    cycles = evaluation["cycle_reports"]
    selected = tuple(result["selected_operations"])
    baseline = tuple(result["baseline_operations"])
    bootstrap = tuple(result["bootstrap_operations"])
    train_set = set(result["splits"]["train"])

    proposal_leakage = []
    for operation, proposals in result["proposal_cache"].items():
        for proposal in proposals:
            leaked = sorted(FORBIDDEN_PROPOSAL_KEYS & proposal.keys())
            if leaked:
                proposal_leakage.append((operation, proposal["event_id"], leaked))
                break
    check("verifier_blind_proposals", not proposal_leakage, proposal_leakage[:3])
    check("selected_only_from_train_split", set(selected) <= train_set, len(selected))
    chosen_ids = [int(row["operation_representative"]) for row in result["selection_trace"]]
    check("no_duplicate_active_selection", len(chosen_ids) == len(set(chosen_ids)), len(chosen_ids))
    check("bootstrap_shared_with_baseline", set(bootstrap) <= set(selected) and set(bootstrap) <= set(baseline), len(bootstrap))
    check("matched_sample_size", len(selected) == len(baseline), {"active": len(selected), "baseline": len(baseline)})

    selected_counts = [int(row["selected_operation_count"]) for row in cycles]
    expected_counts = [len(bootstrap) + index * int(summary["orbit_budget_per_cycle"]) for index in range(len(cycles))]
    check("exact_cycle_operation_accounting", selected_counts == expected_counts, {"actual": selected_counts, "expected": expected_counts})
    training_events_by_operation = result["training_events_by_operation"]
    exact_event_counts = [
        sum(len(training_events_by_operation[int(op)]) for op in row["selected_operations"])
        for row in cycles
    ]
    reported_event_counts = [int(row["selected_event_count"]) for row in cycles]
    check("exact_cycle_event_accounting", reported_event_counts == exact_event_counts, {"actual": reported_event_counts, "expected": exact_event_counts})
    expected_objective_sets = 1 if summary["objective_policy"] == "rare_core" else 2
    check("objective_policy_behavior", int(summary["distinct_objective_sets"]) >= expected_objective_sets, {"policy": summary["objective_policy"], "distinct_sets": summary["distinct_objective_sets"]})
    utility_values = [float(row["predicted_utility"]) for row in result["selection_trace"]]
    check("utility_policy_behavior", any(value > 0 for value in utility_values) if summary["utility_model_used_for_selection"] else all(value == 0 for value in utility_values), {"enabled": summary["utility_model_used_for_selection"], "positive_scores": sum(value > 0 for value in utility_values)})
    memory_values = [float(row["memory_bonus"]) for row in result["selection_trace"]]
    check("theorem_memory_policy_behavior", any(value > 0 for value in memory_values) if summary["theorem_memory_used_for_selection"] else all(value == 0 for value in memory_values), {"enabled": summary["theorem_memory_used_for_selection"], "positive_bonuses": sum(value > 0 for value in memory_values)})
    check("sealed_test_final_only", all(row["purpose"] == "sealed_test_final" for row in result["exact_evaluation_log"] if row["purpose"].startswith("sealed_test")))
    global_rules = result["memory"]["global_certification"]
    check("global_rules_named_fields", all("global_valid" in row and "global_violation_count" in row for row in global_rules), len(global_rules))
    check("globally_certified_zero_violations", all(int(row["global_violation_count"]) == 0 for row in global_rules if row["global_valid"]), sum(bool(row["global_valid"]) for row in global_rules))
    check("models_roundtrip", ts.TargetLogOddsGuide.from_dict(result["target_model"]).as_dict() == result["target_model"] and ts.SparseLinearTermUtilityGuide.from_dict(result["utility_model"]).as_dict() == result["utility_model"])
    check("nontrivial_discovery", int(summary["final_discoveries"]["unique_useful_result_types"]) > 0, summary["final_discoveries"]["unique_useful_result_types"])

    return {
        "version": __version__,
        "check_count": len(checks),
        "passed_count": sum(bool(row["passed"]) for row in checks),
        "passed": all(bool(row["passed"]) for row in checks),
        "checks": checks,
    }




def load_memory_rule_ids(path: Path) -> frozenset[str]:
    """Load a decision-basis JSON file containing rule objects or rule IDs."""
    value = json.loads(path.read_text(encoding="utf-8"))
    if isinstance(value, Mapping) and "rule_ids" in value:
        value = value["rule_ids"]
    if not isinstance(value, list):
        raise ValueError("memory basis must be a JSON list or an object containing rule_ids")
    rule_ids: set[str] = set()
    for row in value:
        if isinstance(row, str):
            rule_ids.add(row)
        elif isinstance(row, Mapping) and "rule_id" in row:
            rule_ids.add(str(row["rule_id"]))
        else:
            raise ValueError("each memory basis entry must be a rule ID or object with rule_id")
    return frozenset(rule_ids)

def load_transfer_rules(path: Path) -> tuple[dict[str, object], ...]:
    """Load and validate a prior-episode theorem-transfer policy."""
    value = json.loads(path.read_text(encoding="utf-8"))
    if isinstance(value, Mapping) and "transfer_rules" in value:
        value = value["transfer_rules"]
    if not isinstance(value, list):
        raise ValueError("transfer policy must be a JSON list or contain transfer_rules")
    output: list[dict[str, object]] = []
    seen: set[str] = set()
    for row in value:
        if not isinstance(row, Mapping):
            raise ValueError("each transfer rule must be an object")
        policy_id = str(row.get("policy_id", ""))
        premises = row.get("premises")
        objective_bonuses = row.get("objective_bonuses")
        if not policy_id.startswith("transfer_") or policy_id in seen:
            raise ValueError("transfer policy IDs must be unique and start with transfer_")
        if not isinstance(premises, list) or not premises or not all(isinstance(x, str) for x in premises):
            raise ValueError("transfer premises must be a nonempty string list")
        if not isinstance(objective_bonuses, Mapping) or not objective_bonuses:
            raise ValueError("transfer objective_bonuses must be a nonempty object")
        cleaned: dict[str, float] = {}
        for target, amount in objective_bonuses.items():
            if target not in TARGETS:
                raise ValueError(f"unknown transfer objective: {target}")
            amount = float(amount)
            if not 0.0 < amount <= 0.5:
                raise ValueError("transfer bonuses must lie in (0, 0.5]")
            cleaned[str(target)] = amount
        market_pool = str(row.get("market_pool", ""))
        market_cap = row.get("market_cap")
        if market_pool:
            if not market_pool.startswith("market_"):
                raise ValueError("market_pool must start with market_")
            if market_cap is None or not 0.0 < float(market_cap) <= 0.5:
                raise ValueError("pooled transfer rules require market_cap in (0, 0.5]")
        elif market_cap is not None:
            raise ValueError("market_cap requires market_pool")
        seen.add(policy_id)
        output.append({
            **dict(row),
            "policy_id": policy_id,
            "premises": list(premises),
            "objective_bonuses": cleaned,
            "market_pool": market_pool,
            **({"market_cap": float(market_cap)} if market_pool else {}),
        })
    return tuple(output)


def write_json(path: Path, value: object) -> None:
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def write_trace(path: Path, rows: Sequence[Mapping[str, object]]) -> None:
    with path.open("w", encoding="utf-8", newline="\n") as handle:
        for row in rows:
            handle.write(json.dumps(row, sort_keys=True, separators=(",", ":")) + "\n")


def build(output_dir: Path, *, cycles: int = DEFAULT_CYCLES, bootstrap_count: int = BOOTSTRAP_ORBITS, cycle_budget: int = ORBIT_BUDGET_PER_CYCLE, global_predicates_path: Path | None = None, objective_policy: str = "rare_core", scout_limit: int = 8, use_utility: bool = True, use_memory: bool = True, memory_rule_ids: frozenset[str] | None = None, transfer_rules: Sequence[Mapping[str, object]] = ()) -> dict[str, object]:
    output_dir.mkdir(parents=True, exist_ok=True)
    result = run_causal_curriculum(cycles=cycles, bootstrap_count=bootstrap_count, cycle_budget=cycle_budget, global_predicates_path=global_predicates_path, objective_policy=objective_policy, scout_limit=scout_limit, use_utility=use_utility, use_memory=use_memory, memory_rule_ids=memory_rule_ids, transfer_rules=transfer_rules)
    write_json(output_dir / "RESULT_CAUSAL_CURRICULUM_SUMMARY.json", result["summary"])
    write_json(output_dir / "RESULT_CAUSAL_CURRICULUM_EVALUATION.json", result["evaluation"])
    write_json(output_dir / "RESULT_CAUSAL_CURRICULUM_MEMORY.json", result["memory"])
    write_json(output_dir / "RESULT_CAUSAL_CURRICULUM_TARGET_MODEL.json", result["target_model"])
    write_json(output_dir / "RESULT_CAUSAL_CURRICULUM_UTILITY_MODEL.json", result["utility_model"])
    write_json(output_dir / "RESULT_CAUSAL_CURRICULUM_AUDIT.json", result["audit"])
    write_trace(output_dir / "RESULT_CAUSAL_CURRICULUM_SELECTION.jsonl", result["selection_trace"])
    write_trace(output_dir / "RESULT_CAUSAL_EXACT_EVALUATION_LOG.jsonl", result["exact_evaluation_log"])
    return result


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    build_parser = sub.add_parser("build")
    build_parser.add_argument("--output-dir", type=Path, default=Path("."))
    build_parser.add_argument("--cycles", type=int, default=DEFAULT_CYCLES)
    build_parser.add_argument("--bootstrap", type=int, default=BOOTSTRAP_ORBITS)
    build_parser.add_argument("--budget", type=int, default=ORBIT_BUDGET_PER_CYCLE)
    build_parser.add_argument("--global-predicates", type=Path)
    build_parser.add_argument("--objective-policy", choices=("rare_core", "core_frontier", "balanced_roles"), default="rare_core")
    build_parser.add_argument("--scout-limit", type=int, default=8)
    build_parser.add_argument("--no-utility", action="store_true")
    build_parser.add_argument("--no-memory", action="store_true")
    build_parser.add_argument("--memory-basis", type=Path, help="JSON list of rule IDs or rule objects allowed to control acquisition")
    build_parser.add_argument("--transfer-policy", type=Path, help="prior-episode theorem-transfer policy JSON")
    args = parser.parse_args()
    memory_rule_ids = load_memory_rule_ids(args.memory_basis) if args.memory_basis else None
    transfer_rules = load_transfer_rules(args.transfer_policy) if args.transfer_policy else ()
    result = build(args.output_dir, cycles=args.cycles, bootstrap_count=args.bootstrap, cycle_budget=args.budget, global_predicates_path=args.global_predicates, objective_policy=args.objective_policy, scout_limit=args.scout_limit, use_utility=not args.no_utility, use_memory=not args.no_memory, memory_rule_ids=memory_rule_ids, transfer_rules=transfer_rules)
    print(json.dumps({"output_dir": str(args.output_dir), "passed": result["audit"]["passed"]}, indent=2))
    return 0 if result["audit"]["passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
