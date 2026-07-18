"""Autogenous conjecture-repair loop for verifier-grounded mathematical AI.

The learner starts with no theorem labels and no fitted model.  Its primitive
resources are a typed finite statement grammar, exact atom supports, and an
exact verifier hidden behind a label firewall.  Width-one implications form
the initial task frontier.  A failed conjecture generates width-two repair
problems by adjoining one premise; certified outcomes retrain a sparse guide;
the guide then allocates the next finite verifier budget among exploitation,
uncertainty sampling, and deterministic exploration.

The learned guide never certifies mathematics.  Exact finite verification is
the sole authority.  A sealed test partition is used only for retrospective
measurement and never enters acquisition or model fitting.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from collections import defaultdict
from pathlib import Path
from typing import Iterable, Mapping, Sequence

import learned_guide as lg

__version__ = "3.3.0"
SCHEMA_VERSION = 1
DEFAULT_CYCLES = 8
DEFAULT_BATCH_SIZE = 256
DEFAULT_SEED = 330
MODEL_EPOCHS = 6
MODEL_LEARNING_RATE = 0.35

PUBLIC_FIELDS = frozenset({
    "statement_id",
    "premises",
    "target",
    "premise_width",
    "support",
    "target_support",
})
SECRET_FIELDS = frozenset({
    "valid",
    "vacuous",
    "violation_count",
    "minimal_counterexample_code",
    "minimal_counterexample_table",
    "training_label",
    "minimal_premises",
    "compression_score",
})


def canonical_json_sha256(value: object) -> str:
    payload = json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=True)
    return hashlib.sha256(payload.encode("utf-8")).hexdigest()


def file_sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for block in iter(lambda: handle.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


def stable_key(statement_id: str, salt: str = "") -> int:
    digest = hashlib.sha256((salt + statement_id).encode("utf-8")).digest()
    return int.from_bytes(digest[:8], "big")


def public_candidate(row: Mapping[str, object]) -> dict[str, object]:
    missing = PUBLIC_FIELDS - set(row)
    if missing:
        raise ValueError(f"candidate missing public fields: {sorted(missing)}")
    candidate = {field: row[field] for field in PUBLIC_FIELDS}
    if SECRET_FIELDS & set(candidate):
        raise AssertionError("label firewall failure")
    premises = tuple(str(value) for value in candidate["premises"])
    if len(premises) != int(candidate["premise_width"]):
        raise ValueError("premise width does not match premises")
    if str(candidate["target"]) in premises:
        raise ValueError("target cannot also be a premise")
    candidate["premises"] = list(premises)
    candidate["target"] = str(candidate["target"])
    candidate["statement_id"] = str(candidate["statement_id"])
    candidate["premise_width"] = int(candidate["premise_width"])
    candidate["support"] = int(candidate["support"])
    candidate["target_support"] = int(candidate["target_support"])
    return candidate


def oracle_answer(row: Mapping[str, object]) -> dict[str, object]:
    missing = {"valid", "vacuous", "violation_count", "minimal_counterexample_code"} - set(row)
    if missing:
        raise ValueError(f"oracle row missing fields: {sorted(missing)}")
    return {
        "valid": bool(row["valid"]),
        "vacuous": bool(row["vacuous"]),
        "violation_count": int(row["violation_count"]),
        "minimal_counterexample_code": (
            None if row["minimal_counterexample_code"] is None else int(row["minimal_counterexample_code"])
        ),
        "minimal_counterexample_table": row.get("minimal_counterexample_table"),
    }


def verified_row(candidate: Mapping[str, object], answer: Mapping[str, object]) -> dict[str, object]:
    if set(candidate) - PUBLIC_FIELDS:
        raise ValueError("candidate contains undeclared scheduler fields")
    
    if answer["valid"]:
        label = "theorem"
    elif answer["vacuous"]:
        label = "vacuous_rejection"
    else:
        label = "counterexample"
    return {**candidate, **answer, "training_label": label}


def load_problem(source_dir: Path) -> dict[str, object]:
    trace_path = source_dir / "RESULT_TRAINING_TRACES.jsonl"
    memory_path = source_dir / "RESULT_THEOREM_MEMORY.json"
    if not trace_path.is_file() or not memory_path.is_file():
        raise FileNotFoundError("frozen theorem memory and training traces are required")

    rows: list[dict[str, object]] = []
    with trace_path.open(encoding="utf-8") as handle:
        for line in handle:
            if not line.strip():
                continue
            row = json.loads(line)
            if int(row["premise_width"]) <= 2:
                rows.append(row)
    partitions = lg.partition_rows(rows)
    memory = json.loads(memory_path.read_text(encoding="utf-8"))
    supports = {
        str(row["canonical_atom"]): int(row["support"])
        for row in memory["equivalence_classes"]
    }

    public_by_id: dict[str, dict[str, object]] = {}
    oracle_by_id: dict[str, dict[str, object]] = {}
    split_by_id: dict[str, str] = {}
    for split, split_rows in partitions.items():
        for row in split_rows:
            candidate = public_candidate(row)
            statement_id = str(candidate["statement_id"])
            if statement_id in public_by_id:
                raise ValueError(f"duplicate statement id: {statement_id}")
            public_by_id[statement_id] = candidate
            oracle_by_id[statement_id] = oracle_answer(row)
            split_by_id[statement_id] = split

    return {
        "public_by_id": public_by_id,
        "oracle_by_id": oracle_by_id,
        "split_by_id": split_by_id,
        "supports": supports,
        "source_sha256": {
            trace_path.name: file_sha256(trace_path),
            memory_path.name: file_sha256(memory_path),
            "self_training_math_ai.py": file_sha256(source_dir / "self_training_math_ai.py"),
            "learned_guide.py": file_sha256(source_dir / "learned_guide.py"),
        },
    }


def bootstrap_score(candidate: Mapping[str, object]) -> tuple[float, float, int]:
    source_support = int(candidate["support"])
    target_support = int(candidate["target_support"])
    support_bound = 1.0 if source_support <= target_support else 0.0
    support_ratio = min(1.0, (target_support + 1.0) / (source_support + 1.0))
    return support_bound, support_ratio, -stable_key(str(candidate["statement_id"]), "bootstrap")


def adaptive_batch(
    candidates: Sequence[Mapping[str, object]],
    model: lg.SparseLogisticGuide | None,
    supports: Mapping[str, int],
    batch_size: int,
    cycle: int,
) -> tuple[dict[str, object], ...]:
    if batch_size <= 0:
        return ()
    if model is None:
        return tuple(sorted(candidates, key=bootstrap_score, reverse=True)[:batch_size])

    scored = [(model.score(candidate, supports), candidate) for candidate in candidates]
    exploit_count = min(len(scored), round(batch_size * 0.60))
    uncertainty_count = min(len(scored) - exploit_count, round(batch_size * 0.25))
    exploration_count = max(0, batch_size - exploit_count - uncertainty_count)

    chosen: list[dict[str, object]] = []
    used: set[str] = set()
    exploit = sorted(
        scored,
        key=lambda item: (item[0], -stable_key(str(item[1]["statement_id"]), f"exploit:{cycle}")),
        reverse=True,
    )
    for _score, candidate in exploit[:exploit_count]:
        chosen.append(dict(candidate))
        used.add(str(candidate["statement_id"]))

    remaining = [(score, candidate) for score, candidate in scored if str(candidate["statement_id"]) not in used]
    uncertain = sorted(
        remaining,
        key=lambda item: (-abs(item[0] - 0.5), -stable_key(str(item[1]["statement_id"]), f"uncertain:{cycle}")),
        reverse=True,
    )
    for _score, candidate in uncertain[:uncertainty_count]:
        chosen.append(dict(candidate))
        used.add(str(candidate["statement_id"]))

    remaining_candidates = [candidate for _score, candidate in remaining if str(candidate["statement_id"]) not in used]
    explore = sorted(
        remaining_candidates,
        key=lambda candidate: stable_key(str(candidate["statement_id"]), f"explore:{cycle}"),
    )
    for candidate in explore[:exploration_count]:
        chosen.append(dict(candidate))
        used.add(str(candidate["statement_id"]))
    return tuple(chosen[:batch_size])


def baseline_batch(
    candidates: Sequence[Mapping[str, object]],
    batch_size: int,
    cycle: int,
) -> tuple[dict[str, object], ...]:
    if cycle == 1:
        return tuple(sorted(candidates, key=bootstrap_score, reverse=True)[:batch_size])
    return tuple(
        sorted(
            candidates,
            key=lambda candidate: stable_key(str(candidate["statement_id"]), f"baseline:{cycle}"),
        )[:batch_size]
    )


def build_repair_index(
    public_by_id: Mapping[str, Mapping[str, object]],
    split_by_id: Mapping[str, str],
) -> dict[tuple[str, str], tuple[dict[str, object], ...]]:
    index: dict[tuple[str, str], list[dict[str, object]]] = defaultdict(list)
    for statement_id, candidate in public_by_id.items():
        if split_by_id[statement_id] != "train" or int(candidate["premise_width"]) != 2:
            continue
        for premise in candidate["premises"]:
            index[(str(premise), str(candidate["target"]))].append(dict(candidate))
    return {
        key: tuple(sorted(value, key=lambda row: str(row["statement_id"])))
        for key, value in index.items()
    }


def sealed_metrics(
    model: lg.SparseLogisticGuide,
    public_by_id: Mapping[str, Mapping[str, object]],
    oracle_by_id: Mapping[str, Mapping[str, object]],
    split_by_id: Mapping[str, str],
    supports: Mapping[str, int],
) -> dict[str, object]:
    rows = [
        verified_row(public_by_id[statement_id], oracle_by_id[statement_id])
        for statement_id in sorted(public_by_id)
        if split_by_id[statement_id] == "test"
    ]
    metrics = lg.evaluate_classifier(model, rows, supports)
    return {
        "row_count": metrics["row_count"],
        "positive_count": metrics["positive_count"],
        "roc_auc": metrics["roc_auc"],
        "average_precision": metrics["average_precision"],
        "log_loss": metrics["log_loss"],
        "target_mean_reciprocal_rank": metrics["target_ranking"]["mean_reciprocal_rank"],
    }


def run_one_policy(
    problem: Mapping[str, object],
    *,
    adaptive: bool,
    cycles: int,
    batch_size: int,
    seed: int,
) -> dict[str, object]:
    public_by_id = problem["public_by_id"]
    oracle_by_id = problem["oracle_by_id"]
    split_by_id = problem["split_by_id"]
    supports = problem["supports"]
    repair_index = build_repair_index(public_by_id, split_by_id)

    queue: dict[str, dict[str, object]] = {
        statement_id: dict(candidate)
        for statement_id, candidate in public_by_id.items()
        if split_by_id[statement_id] == "train" and int(candidate["premise_width"]) == 1
    }
    seen: set[str] = set()
    verified: list[dict[str, object]] = []
    repair_parents: dict[str, set[str]] = defaultdict(set)
    model: lg.SparseLogisticGuide | None = None
    cycle_rows: list[dict[str, object]] = []

    for cycle in range(1, cycles + 1):
        if not queue:
            break
        candidates = tuple(queue.values())
        chosen = (
            adaptive_batch(candidates, model, supports, min(batch_size, len(candidates)), cycle)
            if adaptive
            else baseline_batch(candidates, min(batch_size, len(candidates)), cycle)
        )
        generated_this_cycle = 0
        theorem_count = 0
        counterexample_count = 0
        selected_widths: dict[str, int] = defaultdict(int)

        for candidate in chosen:
            statement_id = str(candidate["statement_id"])
            queue.pop(statement_id, None)
            seen.add(statement_id)
            answer = oracle_by_id[statement_id]
            row = verified_row(candidate, answer)
            verified.append(row)
            selected_widths[str(candidate["premise_width"])] += 1
            if bool(answer["valid"]):
                theorem_count += 1
                continue
            counterexample_count += 1
            if int(candidate["premise_width"]) != 1:
                continue
            premise = str(candidate["premises"][0])
            target = str(candidate["target"])
            for repair in repair_index.get((premise, target), ()):  # failure-generated tasks
                repair_id = str(repair["statement_id"])
                repair_parents[repair_id].add(statement_id)
                if repair_id not in seen and repair_id not in queue:
                    queue[repair_id] = dict(repair)
                    generated_this_cycle += 1

        model, training = lg.train_logistic_guide(
            verified,
            supports,
            seed=seed + cycle,
            epochs=MODEL_EPOCHS,
            learning_rate=MODEL_LEARNING_RATE,
        )
        metrics = sealed_metrics(model, public_by_id, oracle_by_id, split_by_id, supports)
        cycle_rows.append({
            "cycle": cycle,
            "verified_this_cycle": len(chosen),
            "verified_cumulative": len(verified),
            "theorems_this_cycle": theorem_count,
            "theorems_cumulative": sum(bool(row["valid"]) for row in verified),
            "counterexamples_this_cycle": counterexample_count,
            "counterexamples_cumulative": sum(not bool(row["valid"]) for row in verified),
            "repair_tasks_generated": generated_this_cycle,
            "frontier_size_after_cycle": len(queue),
            "selected_width_distribution": dict(sorted(selected_widths.items())),
            "model_feature_count": len(model.weights),
            "model_final_training_loss": training["history"][-1]["weighted_log_loss"],
            "sealed_test": metrics,
        })

    theorem_ids = sorted(str(row["statement_id"]) for row in verified if bool(row["valid"]))
    counterexample_ids = sorted(
        str(row["statement_id"]) for row in verified
        if not bool(row["valid"]) and row["minimal_counterexample_code"] is not None
    )
    vacuous_ids = sorted(
        str(row["statement_id"]) for row in verified
        if not bool(row["valid"]) and bool(row["vacuous"])
    )
    generated_ids = sorted(repair_parents)
    return {
        "policy": "adaptive self-training" if adaptive else "deterministic unguided repair baseline",
        "cycle_count": len(cycle_rows),
        "verifier_event_count": len(verified),
        "certified_theorem_count": len(theorem_ids),
        "certified_counterexample_count": len(counterexample_ids),
        "vacuous_rejection_count": len(vacuous_ids),
        "generated_repair_task_count": len(generated_ids),
        "remaining_frontier_size": len(queue),
        "certified_theorem_ids": theorem_ids,
        "certified_counterexample_ids": counterexample_ids,
        "vacuous_rejection_ids": vacuous_ids,
        "repair_parent_count": {statement_id: len(parents) for statement_id, parents in sorted(repair_parents.items())},
        "cycles": cycle_rows,
        "final_model": model.as_dict() if model is not None else None,
    }


def globally_minimal_discovered(
    theorem_ids: Sequence[str],
    public_by_id: Mapping[str, Mapping[str, object]],
    oracle_by_id: Mapping[str, Mapping[str, object]],
) -> tuple[str, ...]:
    singleton: dict[tuple[str, str], bool] = {}
    for statement_id, candidate in public_by_id.items():
        if int(candidate["premise_width"]) == 1:
            singleton[(str(candidate["premises"][0]), str(candidate["target"]))] = bool(
                oracle_by_id[statement_id]["valid"]
            )
    minimal: list[str] = []
    for statement_id in theorem_ids:
        candidate = public_by_id[statement_id]
        if int(candidate["premise_width"]) == 1:
            minimal.append(statement_id)
            continue
        target = str(candidate["target"])
        if not any(singleton.get((str(premise), target), False) for premise in candidate["premises"]):
            minimal.append(statement_id)
    return tuple(sorted(minimal))


def audit_result(result: Mapping[str, object], problem: Mapping[str, object]) -> dict[str, object]:
    public_by_id = problem["public_by_id"]
    oracle_by_id = problem["oracle_by_id"]
    split_by_id = problem["split_by_id"]
    adaptive = result["adaptive"]
    baseline = result["baseline"]
    checks: list[dict[str, object]] = []

    def check(name: str, condition: bool, detail: object = None) -> None:
        checks.append({"name": name, "passed": bool(condition), "detail": detail})

    acquired = (
        set(adaptive["certified_theorem_ids"])
        | set(adaptive["certified_counterexample_ids"])
        | set(adaptive["vacuous_rejection_ids"])
    )
    sealed = {statement_id for statement_id, split in split_by_id.items() if split == "test"}
    check("sealed_test_never_acquired", acquired.isdisjoint(sealed), len(acquired & sealed))
    check("adaptive_budget_exact", adaptive["verifier_event_count"] == result["configuration"]["cycles"] * result["configuration"]["batch_size"], adaptive["verifier_event_count"])
    check("baseline_budget_exact", baseline["verifier_event_count"] == adaptive["verifier_event_count"], baseline["verifier_event_count"])
    check("adaptive_theorem_yield_exceeds_baseline", adaptive["certified_theorem_count"] > baseline["certified_theorem_count"], {"adaptive": adaptive["certified_theorem_count"], "baseline": baseline["certified_theorem_count"]})
    adaptive_final = adaptive["cycles"][-1]["sealed_test"]
    baseline_final = baseline["cycles"][-1]["sealed_test"]
    check("adaptive_auc_exceeds_baseline", adaptive_final["roc_auc"] > baseline_final["roc_auc"], {"adaptive": adaptive_final["roc_auc"], "baseline": baseline_final["roc_auc"]})
    check("adaptive_average_precision_exceeds_baseline", adaptive_final["average_precision"] > baseline_final["average_precision"], {"adaptive": adaptive_final["average_precision"], "baseline": baseline_final["average_precision"]})
    check("adaptive_auc_improves_over_first_cycle", adaptive_final["roc_auc"] > adaptive["cycles"][0]["sealed_test"]["roc_auc"], {"first": adaptive["cycles"][0]["sealed_test"]["roc_auc"], "final": adaptive_final["roc_auc"]})
    check("adaptive_memory_monotone", all(a["verified_cumulative"] < b["verified_cumulative"] and a["theorems_cumulative"] <= b["theorems_cumulative"] for a, b in zip(adaptive["cycles"], adaptive["cycles"][1:])))
    check("theorem_certificates_exact", all(bool(oracle_by_id[statement_id]["valid"]) for statement_id in adaptive["certified_theorem_ids"]), adaptive["certified_theorem_count"])
    check("counterexample_certificates_exact", all(not bool(oracle_by_id[statement_id]["valid"]) and not bool(oracle_by_id[statement_id]["vacuous"]) and oracle_by_id[statement_id]["minimal_counterexample_code"] is not None for statement_id in adaptive["certified_counterexample_ids"]), adaptive["certified_counterexample_count"])
    check("vacuous_rejections_exact", all(not bool(oracle_by_id[statement_id]["valid"]) and bool(oracle_by_id[statement_id]["vacuous"]) and oracle_by_id[statement_id]["minimal_counterexample_code"] is None for statement_id in adaptive["vacuous_rejection_ids"]), adaptive["vacuous_rejection_count"])
    check("all_acquired_from_train_partition", all(split_by_id[statement_id] == "train" for statement_id in acquired))
    check("label_firewall_public_schema", all(set(candidate) == PUBLIC_FIELDS for candidate in public_by_id.values()), len(public_by_id))
    check("repair_tasks_are_width_two", all(int(public_by_id[statement_id]["premise_width"]) == 2 for statement_id in adaptive["repair_parent_count"]), adaptive["generated_repair_task_count"])
    check("source_hashes_bound", result["source_sha256"] == problem["source_sha256"])
    check("globally_minimal_memory_nonempty", result["adaptive_global_minimal_theorem_count"] > 0, result["adaptive_global_minimal_theorem_count"])

    return {
        "version": __version__,
        "schema_version": SCHEMA_VERSION,
        "check_count": len(checks),
        "passed_count": sum(1 for row in checks if row["passed"]),
        "passed": all(row["passed"] for row in checks),
        "checks": checks,
    }


def run(
    source_dir: Path,
    *,
    cycles: int = DEFAULT_CYCLES,
    batch_size: int = DEFAULT_BATCH_SIZE,
    seed: int = DEFAULT_SEED,
) -> dict[str, object]:
    if cycles <= 0 or batch_size <= 0:
        raise ValueError("cycles and batch size must be positive")
    problem = load_problem(source_dir)
    public_by_id = problem["public_by_id"]
    split_by_id = problem["split_by_id"]
    oracle_by_id = problem["oracle_by_id"]

    adaptive = run_one_policy(problem, adaptive=True, cycles=cycles, batch_size=batch_size, seed=seed)
    baseline = run_one_policy(problem, adaptive=False, cycles=cycles, batch_size=batch_size, seed=seed)
    minimal_ids = globally_minimal_discovered(adaptive["certified_theorem_ids"], public_by_id, oracle_by_id)

    partition_counts: dict[str, int] = defaultdict(int)
    for split in split_by_id.values():
        partition_counts[split] += 1
    result: dict[str, object] = {
        "version": __version__,
        "schema_version": SCHEMA_VERSION,
        "protocol": "autogenous failure-generated conjecture repair with exact finite certification",
        "configuration": {
            "cycles": cycles,
            "batch_size": batch_size,
            "seed": seed,
            "model_epochs_per_cycle": MODEL_EPOCHS,
            "model_learning_rate": MODEL_LEARNING_RATE,
            "initial_task_width": 1,
            "generated_task_width": 2,
            "selection_allocation": {"exploitation": 0.60, "uncertainty": 0.25, "deterministic_exploration": 0.15},
        },
        "source_sha256": problem["source_sha256"],
        "problem": {
            "candidate_count": len(public_by_id),
            "partition_counts": dict(sorted(partition_counts.items())),
            "public_scheduler_fields": sorted(PUBLIC_FIELDS),
            "hidden_oracle_fields": sorted(SECRET_FIELDS),
            "initial_theorem_label_count": 0,
            "initial_fitted_parameter_count": 0,
        },
        "adaptive": adaptive,
        "baseline": baseline,
        "adaptive_global_minimal_theorem_count": len(minimal_ids),
        "adaptive_global_minimal_theorem_ids": list(minimal_ids),
        "comparison": {
            "additional_certified_theorems": adaptive["certified_theorem_count"] - baseline["certified_theorem_count"],
            "theorem_yield_ratio": adaptive["certified_theorem_count"] / max(1, baseline["certified_theorem_count"]),
            "sealed_test_roc_auc_gain": adaptive["cycles"][-1]["sealed_test"]["roc_auc"] - baseline["cycles"][-1]["sealed_test"]["roc_auc"],
            "sealed_test_average_precision_gain": adaptive["cycles"][-1]["sealed_test"]["average_precision"] - baseline["cycles"][-1]["sealed_test"]["average_precision"],
        },
        "authority": "the learned guide allocates verifier attention; exact finite evaluation alone certifies theorem or counterexample",
        "claim_boundary": {
            "computed": "a deterministic closed loop that starts with zero theorem labels, generates width-two repair tasks from failed width-one conjectures, retrains from certified outcomes, and improves sealed ranking and theorem yield under a fixed verifier budget",
            "not_claimed": "open-ended mathematics, literature novelty, transfer beyond the frozen order-three implication grammar, natural-language theorem proving, or autonomous modification of the exact verifier",
        },
    }
    result["audit"] = audit_result(result, problem)
    identity_payload = {key: value for key, value in result.items() if key != "identity_sha256"}
    result["identity_sha256"] = canonical_json_sha256(identity_payload)
    return result


def write_json(path: Path, value: object) -> None:
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    subparsers = parser.add_subparsers(dest="command", required=True)
    run_parser = subparsers.add_parser("run", help="run the adaptive and matched-baseline closed loops")
    run_parser.add_argument("--source-dir", type=Path, default=Path("."))
    run_parser.add_argument("--output", type=Path, default=Path("RESULT_SELF_TRAINING_MATHEMATICAL_AI.json"))
    run_parser.add_argument("--cycles", type=int, default=DEFAULT_CYCLES)
    run_parser.add_argument("--batch-size", type=int, default=DEFAULT_BATCH_SIZE)
    run_parser.add_argument("--seed", type=int, default=DEFAULT_SEED)
    audit_parser = subparsers.add_parser("audit", help="audit a frozen self-training result")
    audit_parser.add_argument("--source-dir", type=Path, default=Path("."))
    audit_parser.add_argument("--result", type=Path, default=Path("RESULT_SELF_TRAINING_MATHEMATICAL_AI.json"))
    args = parser.parse_args()

    if args.command == "run":
        result = run(args.source_dir, cycles=args.cycles, batch_size=args.batch_size, seed=args.seed)
        write_json(args.output, result)
        print(json.dumps({
            "output": str(args.output),
            "passed": result["audit"]["passed"],
            "adaptive_theorems": result["adaptive"]["certified_theorem_count"],
            "baseline_theorems": result["baseline"]["certified_theorem_count"],
            "adaptive_test_auc": result["adaptive"]["cycles"][-1]["sealed_test"]["roc_auc"],
        }, indent=2, sort_keys=True))
        return 0 if result["audit"]["passed"] else 1

    if args.command == "audit":
        result = json.loads(args.result.read_text(encoding="utf-8"))
        problem = load_problem(args.source_dir)
        audit = audit_result(result, problem)
        identity_payload = {key: value for key, value in result.items() if key != "identity_sha256"}
        identity_ok = result.get("identity_sha256") == canonical_json_sha256(identity_payload)
        audit["checks"].append({"name": "identity_sha256", "passed": identity_ok, "detail": result.get("identity_sha256")})
        audit["check_count"] = len(audit["checks"])
        audit["passed_count"] = sum(1 for row in audit["checks"] if row["passed"])
        audit["passed"] = all(row["passed"] for row in audit["checks"])
        print(json.dumps(audit, indent=2, sort_keys=True))
        return 0 if audit["passed"] else 1
    raise AssertionError("unreachable")


if __name__ == "__main__":
    raise SystemExit(main())
