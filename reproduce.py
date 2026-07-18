"""Stage-wise deterministic reproduction for frozen legacy, v3.2.3, v3.3.0, v3.4.2, and v3.5.0 reports.

Each heavy layer is intentionally run in a separate Python invocation so the
complete reproduction remains reliable under modest memory limits.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import subprocess
import sys
from pathlib import Path
from typing import Mapping


LEGACY_JSON_REPORTS = (
    "RESULT_SEED.json",
    "RESULT_FIRST_WORLD.json",
    "RESULT_NERVE.json",
    "RESULT_COVER.json",
    "RESULT_LOCAL_SYSTEMS.json",
    "RESULT_CYCLIC_COVERS.json",
    "RESULT_SPHERES.json",
    "RESULT_COMPLETION.json",
    "RESULT_TOWER.json",
    "RESULT_SUMMARY.json",
    "RESULT_AUDIT.json",
)
ATLAS_REPORTS = (
    "RESULT_ATLAS_SUMMARY.json",
    "RESULT_CONJECTURES.json",
    "RESULT_ATLAS_AUDIT.json",
    "RESULT_ORBITS.csv",
    "RESULT_OPERATIONS.csv",
)
MEMORY_REPORTS = (
    "RESULT_GRAMMAR.json",
    "RESULT_THEOREM_MEMORY.json",
    "RESULT_TRAINING_TRACES.jsonl",
    "RESULT_HARD_NEGATIVES.json",
    "RESULT_COUNTEREXAMPLE_INDEX.json",
    "RESULT_STRUCTURAL_LAWS.json",
    "RESULT_MEMORY_SUMMARY.json",
    "RESULT_MEMORY_AUDIT.json",
)
GUIDE_REPORTS = (
    "RESULT_GUIDE_MODEL.json",
    "RESULT_COUNTEREXAMPLE_GUIDE_MODEL.json",
    "RESULT_UTILITY_GUIDE_MODEL.json",
    "RESULT_GUIDE_EVALUATION.json",
    "RESULT_GUIDE_PREDICTIONS.json",
    "RESULT_GUIDE_AUDIT.json",
)
SEARCH_REPORTS = (
    "RESULT_TERM_TARGET_MODEL.json",
    "RESULT_TERM_UTILITY_MODEL.json",
    "RESULT_TERM_SEARCH_EVALUATION.json",
    "RESULT_TERM_SEARCH_PREDICTIONS.json",
    "RESULT_TERM_SEARCH_SUMMARY.json",
    "RESULT_TERM_SEARCH_AUDIT.json",
    "RESULT_TERM_SEARCH_TRACES.jsonl.gz",
)
CURRICULUM_REPORTS = (
    "RESULT_CURRICULUM_SUMMARY.json",
    "RESULT_CURRICULUM_EVALUATION.json",
    "RESULT_CURRICULUM_MEMORY.json",
    "RESULT_CURRICULUM_TARGET_MODEL.json",
    "RESULT_CURRICULUM_UTILITY_MODEL.json",
    "RESULT_CURRICULUM_AUDIT.json",
    "RESULT_CURRICULUM_TRACE.jsonl",
)
ALL_REPORTS = (*LEGACY_JSON_REPORTS, *ATLAS_REPORTS, *MEMORY_REPORTS, *GUIDE_REPORTS, *SEARCH_REPORTS, *CURRICULUM_REPORTS)
V323_REPORTS = (
    "POLICY_MODEL_DRIFT_BOND_ACTIVATION.json",
    "POLICY_MODEL_DRIFT_BOND_BROAD_STRESS.json",
    "RESULT_MODEL_DRIFT_TRANCHE_GRID.json",
    "RESULT_MODEL_DRIFT_BOND_LEDGER.json",
    "RESULT_MODEL_DRIFT_BOND_AUDIT.json",
    "RESULT_MODEL_DRIFT_BOND_SUMMARY.json",
    "RESULT_CAUSAL_CURRICULUM_AUDIT.json",
    "RESULT_CAUSAL_CURRICULUM_EVALUATION.json",
    "RESULT_CAUSAL_CURRICULUM_MEMORY.json",
    "RESULT_CAUSAL_CURRICULUM_SELECTION.jsonl",
    "RESULT_CAUSAL_CURRICULUM_SUMMARY.json",
    "RESULT_CAUSAL_CURRICULUM_TARGET_MODEL.json",
    "RESULT_CAUSAL_CURRICULUM_UTILITY_MODEL.json",
    "RESULT_CAUSAL_EXACT_EVALUATION_LOG.jsonl",
    "RESULT_CAUSAL_EPISODE_PROVENANCE.json",
)

CAUSAL_OUTPUT_REPORTS = (
    "RESULT_CAUSAL_CURRICULUM_AUDIT.json",
    "RESULT_CAUSAL_CURRICULUM_EVALUATION.json",
    "RESULT_CAUSAL_CURRICULUM_MEMORY.json",
    "RESULT_CAUSAL_CURRICULUM_SELECTION.jsonl",
    "RESULT_CAUSAL_CURRICULUM_SUMMARY.json",
    "RESULT_CAUSAL_CURRICULUM_TARGET_MODEL.json",
    "RESULT_CAUSAL_CURRICULUM_UTILITY_MODEL.json",
    "RESULT_CAUSAL_EXACT_EVALUATION_LOG.jsonl",
)
PROVENANCE_FILE = "RESULT_CAUSAL_EPISODE_PROVENANCE.json"


def compare_reports(output_dir: Path) -> dict[str, object]:
    root = Path(__file__).resolve().parent
    missing = [name for name in ALL_REPORTS if not (output_dir / name).exists()]
    compared = {
        name: (root / name).read_bytes() == (output_dir / name).read_bytes()
        for name in ALL_REPORTS
        if (root / name).exists() and (output_dir / name).exists()
    }
    source_missing = [name for name in ALL_REPORTS if not (root / name).exists()]
    audits: dict[str, bool] = {}
    for key, name in (
        ("legacy", "RESULT_AUDIT.json"),
        ("atlas", "RESULT_ATLAS_AUDIT.json"),
        ("memory", "RESULT_MEMORY_AUDIT.json"),
        ("guide", "RESULT_GUIDE_AUDIT.json"),
        ("search", "RESULT_TERM_SEARCH_AUDIT.json"),
        ("curriculum", "RESULT_CURRICULUM_AUDIT.json"),
    ):
        path = output_dir / name
        audits[key] = bool(json.loads(path.read_text(encoding="utf-8"))["passed"]) if path.exists() else False
    passed = not missing and not source_missing and all(compared.values()) and all(audits.values())
    return {
        "stage": "compare",
        "output_dir": str(output_dir),
        "expected_file_count": len(ALL_REPORTS),
        "compared_file_count": len(compared),
        "byte_identical_count": sum(compared.values()),
        "missing": missing,
        "source_missing": source_missing,
        "mismatches": sorted(name for name, identical in compared.items() if not identical),
        "audit_passed": audits,
        "passed": passed,
    }


GRID_REQUIRED_FIELDS = {
    "version",
    "schema_version",
    "protocol",
    "claim_boundary",
    "search_status",
    "search_tolerance",
    "canonical_initial_lower_fraction",
    "canonical_initial_upper_fraction",
    "local_path_breakpoint_lower_subcritical_fraction",
    "local_path_breakpoint_upper_funded_fraction",
    "local_path_breakpoint_bracket_width",
    "local_path_breakpoint_lower_allocated_credit",
    "local_path_breakpoint_upper_allocated_credit",
    "activation_fraction",
    "activation_fraction_above_upper_breakpoint",
    "activation_operation_sequence_sha256",
    "no_transfer_operation_sequence_sha256",
    "subcritical_transfer_operation_sequence_sha256",
    "full_funded_operation_sequence_sha256",
    "runtime",
    "causal_input_sha256",
    "causal_run_parameters",
    "rows",
}
GRID_ROW_FIELDS = {
    "fraction",
    "allocated_credit",
    "operation_sequence_sha256",
    "path_state",
    "event_count",
    "mean_roc_auc",
    "group_events",
    "quasigroup_events",
    "semilattice_events",
    "unique_useful_result_types",
    "unique_verified_result_types",
    "audit_passed",
}
RUNTIME_REQUIRED_FIELDS = {
    "python_version",
    "python_version_info",
    "python_implementation",
    "python_compiler",
    "platform_system",
    "platform_release",
    "platform_machine",
    "byteorder",
    "float_info",
    "python_hash_seed",
}
ALLOWED_PATH_STATES = {
    "no_transfer_path",
    "subcritical_transfer_path",
    "full_funded_path",
}


def _is_finite_number(value: object) -> bool:
    return isinstance(value, (int, float)) and not isinstance(value, bool) and math.isfinite(float(value))


def _is_sha256(value: object) -> bool:
    if not isinstance(value, str) or len(value) != 64:
        return False
    return all(character in "0123456789abcdef" for character in value)


def _validate_grid(document: Mapping[str, object]) -> list[str]:
    errors: list[str] = []
    missing = sorted(GRID_REQUIRED_FIELDS - set(document))
    if missing:
        return ["missing top-level fields: " + ", ".join(missing)]
    if not isinstance(document["version"], str) or not document["version"]:
        errors.append("invalid version")
    if not isinstance(document["schema_version"], int) or isinstance(document["schema_version"], bool):
        errors.append("invalid schema_version")
    for key in ("protocol", "claim_boundary", "search_status"):
        if not isinstance(document[key], str) or not document[key].strip():
            errors.append(f"invalid {key}")
    for key in (
        "search_tolerance",
        "canonical_initial_lower_fraction",
        "canonical_initial_upper_fraction",
        "local_path_breakpoint_lower_subcritical_fraction",
        "local_path_breakpoint_upper_funded_fraction",
        "local_path_breakpoint_bracket_width",
        "local_path_breakpoint_lower_allocated_credit",
        "local_path_breakpoint_upper_allocated_credit",
        "activation_fraction",
    ):
        if not _is_finite_number(document[key]):
            errors.append(f"invalid numeric field {key}")
    if errors:
        return errors

    tolerance = float(document["search_tolerance"])
    lower = float(document["local_path_breakpoint_lower_subcritical_fraction"])
    upper = float(document["local_path_breakpoint_upper_funded_fraction"])
    activation = float(document["activation_fraction"])
    if tolerance <= 0.0:
        errors.append("search_tolerance must be positive")
    if not (0.0 <= lower < upper <= 1.0):
        errors.append("invalid breakpoint ordering")
    if upper - lower > tolerance:
        errors.append("breakpoint exceeds declared tolerance")
    if float(document["local_path_breakpoint_bracket_width"]) != upper - lower:
        errors.append("bracket width is inconsistent")
    if bool(document["activation_fraction_above_upper_breakpoint"]) != (activation > upper):
        errors.append("activation-above-breakpoint flag is inconsistent")

    runtime = document["runtime"]
    if not isinstance(runtime, Mapping):
        errors.append("runtime is not a mapping")
    else:
        runtime_missing = sorted(RUNTIME_REQUIRED_FIELDS - set(runtime))
        if runtime_missing:
            errors.append("runtime contract missing: " + ", ".join(runtime_missing))

    hashes = document["causal_input_sha256"]
    if not isinstance(hashes, Mapping) or not hashes:
        errors.append("causal_input_sha256 is empty or invalid")
    elif any(not isinstance(name, str) or not _is_sha256(digest) for name, digest in hashes.items()):
        errors.append("invalid causal input hash")
    if not isinstance(document["causal_run_parameters"], Mapping):
        errors.append("causal_run_parameters is not a mapping")

    named_hashes = {
        "no_transfer_path": document["no_transfer_operation_sequence_sha256"],
        "subcritical_transfer_path": document["subcritical_transfer_operation_sequence_sha256"],
        "full_funded_path": document["full_funded_operation_sequence_sha256"],
    }
    if any(not _is_sha256(value) for value in named_hashes.values()):
        errors.append("invalid named operation-sequence hash")
    if not _is_sha256(document["activation_operation_sequence_sha256"]):
        errors.append("invalid activation operation-sequence hash")

    raw_rows = document["rows"]
    if not isinstance(raw_rows, list) or not raw_rows:
        errors.append("rows must be a nonempty list")
        return errors
    rows_by_fraction: dict[float, Mapping[str, object]] = {}
    previous_fraction = -math.inf
    for index, raw_row in enumerate(raw_rows):
        if not isinstance(raw_row, Mapping):
            errors.append(f"row {index} is not a mapping")
            continue
        if set(raw_row) != GRID_ROW_FIELDS:
            missing_row = sorted(GRID_ROW_FIELDS - set(raw_row))
            extra_row = sorted(set(raw_row) - GRID_ROW_FIELDS)
            errors.append(f"row {index} schema mismatch; missing={missing_row}, extra={extra_row}")
            continue
        fraction = raw_row["fraction"]
        allocated = raw_row["allocated_credit"]
        auc = raw_row["mean_roc_auc"]
        if not all(_is_finite_number(value) for value in (fraction, allocated, auc)):
            errors.append(f"row {index} has invalid floating-point values")
            continue
        fraction_value = float(fraction)
        if not (0.0 <= fraction_value <= 1.0):
            errors.append(f"row {index} fraction outside [0, 1]")
        if fraction_value <= previous_fraction:
            errors.append("row fractions are not strictly increasing")
        previous_fraction = fraction_value
        if fraction_value in rows_by_fraction:
            errors.append(f"duplicate row fraction {fraction_value}")
        rows_by_fraction[fraction_value] = raw_row
        state = raw_row["path_state"]
        if state not in ALLOWED_PATH_STATES:
            errors.append(f"row {index} has invalid path_state {state!r}")
        elif raw_row["operation_sequence_sha256"] != named_hashes[state]:
            errors.append(f"row {index} sequence hash does not match path_state")
        if not _is_sha256(raw_row["operation_sequence_sha256"]):
            errors.append(f"row {index} has invalid operation-sequence hash")
        if raw_row["audit_passed"] is not True:
            errors.append(f"row {index} audit did not pass")
        for key in (
            "event_count",
            "group_events",
            "quasigroup_events",
            "semilattice_events",
            "unique_useful_result_types",
            "unique_verified_result_types",
        ):
            value = raw_row[key]
            if not isinstance(value, int) or isinstance(value, bool) or value < 0:
                errors.append(f"row {index} has invalid {key}")

    for required_fraction in (0.0, lower, upper, activation, 1.0):
        if required_fraction not in rows_by_fraction:
            errors.append(f"required row fraction missing: {required_fraction}")
    if lower in rows_by_fraction and rows_by_fraction[lower]["path_state"] != "subcritical_transfer_path":
        errors.append("lower endpoint is not subcritical")
    if upper in rows_by_fraction and rows_by_fraction[upper]["path_state"] != "full_funded_path":
        errors.append("upper endpoint is not fully funded")
    if 0.0 in rows_by_fraction and rows_by_fraction[0.0]["path_state"] != "no_transfer_path":
        errors.append("zero fraction is not no-transfer")
    if 1.0 in rows_by_fraction and rows_by_fraction[1.0]["path_state"] != "full_funded_path":
        errors.append("unit fraction is not fully funded")
    if activation in rows_by_fraction:
        activation_row = rows_by_fraction[activation]
        if activation_row["path_state"] != "full_funded_path":
            errors.append("activation row is not fully funded")
        if activation_row["operation_sequence_sha256"] != document["activation_operation_sequence_sha256"]:
            errors.append("activation row hash is inconsistent")
    if document["activation_operation_sequence_sha256"] != document["full_funded_operation_sequence_sha256"]:
        errors.append("activation hash differs from full-funded hash")
    if lower in rows_by_fraction and float(document["local_path_breakpoint_lower_allocated_credit"]) != float(rows_by_fraction[lower]["allocated_credit"]):
        errors.append("lower endpoint allocated credit is inconsistent")
    if upper in rows_by_fraction and float(document["local_path_breakpoint_upper_allocated_credit"]) != float(rows_by_fraction[upper]["allocated_credit"]):
        errors.append("upper endpoint allocated credit is inconsistent")
    return errors


def _deep_differences(left: object, right: object, path: str = "$") -> list[str]:
    """Return fail-closed structural differences with a narrow AUC tolerance."""
    if isinstance(left, Mapping) and isinstance(right, Mapping):
        differences: list[str] = []
        left_keys = set(left)
        right_keys = set(right)
        if left_keys != right_keys:
            differences.append(
                f"{path}: key mismatch missing={sorted(left_keys - right_keys)} extra={sorted(right_keys - left_keys)}"
            )
        for key in sorted(left_keys & right_keys, key=str):
            differences.extend(_deep_differences(left[key], right[key], f"{path}.{key}"))
        return differences
    if isinstance(left, list) and isinstance(right, list):
        differences = []
        if len(left) != len(right):
            differences.append(f"{path}: length {len(left)} != {len(right)}")
        for index, (left_item, right_item) in enumerate(zip(left, right)):
            differences.extend(_deep_differences(left_item, right_item, f"{path}[{index}]"))
        return differences
    if isinstance(left, bool) or isinstance(right, bool):
        return [] if type(left) is type(right) and left == right else [f"{path}: {left!r} != {right!r}"]
    if isinstance(left, float) and isinstance(right, float) and path.endswith(".mean_roc_auc"):
        return [] if math.isclose(left, right, rel_tol=1.0e-12, abs_tol=1.0e-12) else [f"{path}: {left!r} != {right!r}"]
    if type(left) is not type(right) or left != right:
        return [f"{path}: {left!r} != {right!r}"]
    return []


def _grid_semantic_certificate(document: Mapping[str, object]) -> dict[str, object]:
    errors = _validate_grid(document)
    return {
        "valid": not errors,
        "validation_errors": errors,
        "version": document.get("version"),
        "schema_version": document.get("schema_version"),
        "runtime": document.get("runtime"),
        "search_tolerance": document.get("search_tolerance"),
        "row_count": len(document.get("rows", [])) if isinstance(document.get("rows"), list) else None,
    }


def _semantic_grid_equivalent(source: Mapping[str, object], candidate: Mapping[str, object]) -> tuple[bool, dict[str, object]]:
    left = _grid_semantic_certificate(source)
    right = _grid_semantic_certificate(candidate)
    differences = _deep_differences(source, candidate)
    equivalent = bool(left["valid"] and right["valid"] and not differences)
    return equivalent, {
        "source": left,
        "candidate": right,
        "difference_count": len(differences),
        "differences": differences[:50],
    }


def _semantic_summary_equivalent(source: Mapping[str, object], candidate: Mapping[str, object]) -> bool:
    return not _deep_differences(source, candidate)

def _sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _canonical_json_sha256(value: object) -> str:
    payload = json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=True)
    return hashlib.sha256(payload.encode("utf-8")).hexdigest()


def _validate_runtime_contract(runtime: object) -> list[str]:
    if not isinstance(runtime, Mapping):
        return ["runtime contract is not a mapping"]
    errors: list[str] = []
    keys = set(runtime)
    if keys != RUNTIME_REQUIRED_FIELDS:
        errors.append(
            "runtime contract key mismatch "
            f"missing={sorted(RUNTIME_REQUIRED_FIELDS - keys)} "
            f"extra={sorted(keys - RUNTIME_REQUIRED_FIELDS)}"
        )
    if runtime.get("python_hash_seed") != "0":
        errors.append("runtime contract does not bind PYTHONHASHSEED=0")
    version_info = runtime.get("python_version_info")
    expected_version_keys = {"major", "minor", "micro", "releaselevel", "serial"}
    if not isinstance(version_info, Mapping) or set(version_info) != expected_version_keys:
        errors.append("invalid python_version_info")
    float_info = runtime.get("float_info")
    expected_float_keys = {"radix", "mant_dig", "epsilon", "min_exp", "max_exp", "rounds"}
    if not isinstance(float_info, Mapping) or set(float_info) != expected_float_keys:
        errors.append("invalid float_info")
    elif not all(_is_finite_number(float_info[key]) for key in expected_float_keys):
        errors.append("non-finite float_info")
    for key in (
        "python_version", "python_implementation", "python_compiler",
        "platform_system", "platform_release", "platform_machine", "byteorder",
    ):
        if not isinstance(runtime.get(key), str) or not str(runtime.get(key)).strip():
            errors.append(f"invalid runtime field {key}")
    return errors


def _validate_episode_provenance(path: Path, artifact_dir: Path) -> dict[str, object]:
    errors: list[str] = []
    try:
        document = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, ValueError) as exc:
        return {"valid": False, "errors": [f"unreadable provenance: {exc}"]}
    required_top = {"identity", "identity_sha256", "output_sha256"}
    if not isinstance(document, Mapping):
        return {"valid": False, "errors": ["provenance is not a mapping"]}
    if set(document) != required_top:
        errors.append(
            "provenance key mismatch "
            f"missing={sorted(required_top - set(document))} extra={sorted(set(document) - required_top)}"
        )
    identity = document.get("identity")
    required_identity = {
        "version", "schema_version", "runtime_contract", "causal_input_sha256",
        "causal_run_parameters", "effective_transfer_policy_sha256",
    }
    if not isinstance(identity, Mapping):
        errors.append("identity is not a mapping")
    else:
        if set(identity) != required_identity:
            errors.append(
                "identity key mismatch "
                f"missing={sorted(required_identity - set(identity))} extra={sorted(set(identity) - required_identity)}"
            )
        if not isinstance(identity.get("version"), str) or not identity.get("version"):
            errors.append("invalid identity version")
        if not isinstance(identity.get("schema_version"), int) or isinstance(identity.get("schema_version"), bool):
            errors.append("invalid identity schema_version")
        errors.extend(_validate_runtime_contract(identity.get("runtime_contract")))
        input_hashes = identity.get("causal_input_sha256")
        if not isinstance(input_hashes, Mapping) or not input_hashes:
            errors.append("invalid causal_input_sha256")
        elif any(not isinstance(name, str) or not _is_sha256(digest) for name, digest in input_hashes.items()):
            errors.append("invalid causal input digest")
        if not isinstance(identity.get("causal_run_parameters"), Mapping):
            errors.append("invalid causal_run_parameters")
        if not _is_sha256(identity.get("effective_transfer_policy_sha256")):
            errors.append("invalid effective transfer policy hash")
        if document.get("identity_sha256") != _canonical_json_sha256(identity):
            errors.append("identity_sha256 mismatch")
    output_hashes = document.get("output_sha256")
    if not isinstance(output_hashes, Mapping):
        errors.append("output_sha256 is not a mapping")
    else:
        expected = set(CAUSAL_OUTPUT_REPORTS)
        if set(output_hashes) != expected:
            errors.append(
                "output hash key mismatch "
                f"missing={sorted(expected - set(output_hashes))} extra={sorted(set(output_hashes) - expected)}"
            )
        for name in sorted(expected & set(output_hashes)):
            artifact = artifact_dir / name
            digest = output_hashes[name]
            if not _is_sha256(digest):
                errors.append(f"invalid output digest for {name}")
            elif not artifact.is_file():
                errors.append(f"missing certified output {name}")
            elif digest != _sha256_file(artifact):
                errors.append(f"output digest mismatch for {name}")
    audit_path = artifact_dir / "RESULT_CAUSAL_CURRICULUM_AUDIT.json"
    try:
        audit = json.loads(audit_path.read_text(encoding="utf-8"))
        if not isinstance(audit, Mapping) or audit.get("passed") is not True:
            errors.append("certified causal audit did not pass")
    except (OSError, ValueError):
        errors.append("certified causal audit is unreadable")
    return {
        "valid": not errors,
        "errors": errors,
        "identity": identity if isinstance(identity, Mapping) else None,
        "output_sha256": dict(output_hashes) if isinstance(output_hashes, Mapping) else None,
    }


def _portable_differences(left: object, right: object, path: str = "$") -> list[str]:
    """Compare evidence across runtimes while retaining fail-closed structure."""
    if isinstance(left, Mapping) and isinstance(right, Mapping):
        ignored = {"runtime", "runtime_contract"}
        left_keys = set(left) - ignored
        right_keys = set(right) - ignored
        differences: list[str] = []
        if left_keys != right_keys:
            differences.append(
                f"{path}: key mismatch missing={sorted(left_keys - right_keys)} extra={sorted(right_keys - left_keys)}"
            )
        for key in sorted(left_keys & right_keys, key=str):
            differences.extend(_portable_differences(left[key], right[key], f"{path}.{key}"))
            if len(differences) >= 50:
                return differences[:50]
        return differences
    if isinstance(left, list) and isinstance(right, list):
        differences: list[str] = []
        if len(left) != len(right):
            differences.append(f"{path}: length {len(left)} != {len(right)}")
        for index, (left_item, right_item) in enumerate(zip(left, right)):
            differences.extend(_portable_differences(left_item, right_item, f"{path}[{index}]"))
            if len(differences) >= 50:
                return differences[:50]
        return differences
    if isinstance(left, bool) or isinstance(right, bool):
        return [] if type(left) is type(right) and left == right else [f"{path}: {left!r} != {right!r}"]
    if _is_finite_number(left) and _is_finite_number(right):
        return [] if math.isclose(float(left), float(right), rel_tol=1.0e-12, abs_tol=1.0e-12) else [f"{path}: {left!r} != {right!r}"]
    if type(left) is not type(right) or left != right:
        return [f"{path}: {left!r} != {right!r}"]
    return []


def _structured_file_differences(source_path: Path, candidate_path: Path) -> list[str]:
    if source_path.suffix == ".jsonl":
        source_lines = source_path.read_text(encoding="utf-8").splitlines()
        candidate_lines = candidate_path.read_text(encoding="utf-8").splitlines()
        differences: list[str] = []
        if len(source_lines) != len(candidate_lines):
            differences.append(f"$: line count {len(source_lines)} != {len(candidate_lines)}")
        for index, (left_line, right_line) in enumerate(zip(source_lines, candidate_lines)):
            try:
                left = json.loads(left_line)
                right = json.loads(right_line)
            except ValueError as exc:
                return [f"$[{index}]: invalid JSONL: {exc}"]
            differences.extend(_portable_differences(left, right, f"$[{index}]"))
            if len(differences) >= 50:
                return differences[:50]
        return differences
    try:
        left = json.loads(source_path.read_text(encoding="utf-8"))
        right = json.loads(candidate_path.read_text(encoding="utf-8"))
    except ValueError as exc:
        return [f"$: invalid JSON: {exc}"]
    return _portable_differences(left, right)


def compare_v323_exact(output_dir: Path) -> dict[str, object]:
    """Require byte-identical evidence under the packaged runtime contract."""
    root = Path(__file__).resolve().parent
    missing = [name for name in V323_REPORTS if not (output_dir / name).is_file()]
    source_missing = [name for name in V323_REPORTS if not (root / name).is_file()]
    compared = {
        name: (root / name).read_bytes() == (output_dir / name).read_bytes()
        for name in V323_REPORTS
        if (root / name).is_file() and (output_dir / name).is_file()
    }
    source_grid_errors: list[str] = []
    candidate_grid_errors: list[str] = []
    if (root / "RESULT_MODEL_DRIFT_TRANCHE_GRID.json").is_file():
        source_grid_errors = _validate_grid(json.loads((root / "RESULT_MODEL_DRIFT_TRANCHE_GRID.json").read_text(encoding="utf-8")))
    if (output_dir / "RESULT_MODEL_DRIFT_TRANCHE_GRID.json").is_file():
        candidate_grid_errors = _validate_grid(json.loads((output_dir / "RESULT_MODEL_DRIFT_TRANCHE_GRID.json").read_text(encoding="utf-8")))
    source_provenance = _validate_episode_provenance(root / PROVENANCE_FILE, root)
    candidate_provenance = _validate_episode_provenance(output_dir / PROVENANCE_FILE, output_dir)
    audit_path = output_dir / "RESULT_MODEL_DRIFT_BOND_AUDIT.json"
    audit_passed = False
    if audit_path.is_file():
        audit_passed = bool(json.loads(audit_path.read_text(encoding="utf-8")).get("passed"))
    passed = (
        not missing and not source_missing and all(compared.values())
        and not source_grid_errors and not candidate_grid_errors
        and bool(source_provenance["valid"]) and bool(candidate_provenance["valid"])
        and audit_passed
    )
    return {
        "stage": "v323-compare-exact",
        "mode": "same-runtime byte-exact reproduction",
        "output_dir": str(output_dir),
        "expected_file_count": len(V323_REPORTS),
        "compared_file_count": len(compared),
        "byte_identical_count": sum(compared.values()),
        "missing": missing,
        "source_missing": source_missing,
        "mismatches": sorted(name for name, identical in compared.items() if not identical),
        "source_grid_validation_errors": source_grid_errors,
        "candidate_grid_validation_errors": candidate_grid_errors,
        "source_provenance_valid": source_provenance["valid"],
        "candidate_provenance_valid": candidate_provenance["valid"],
        "candidate_provenance_errors": candidate_provenance["errors"],
        "audit_passed": audit_passed,
        "passed": passed,
    }


def verify_v323_portable(output_dir: Path) -> dict[str, object]:
    """Independently verify equivalent evidence while reporting runtime drift."""
    root = Path(__file__).resolve().parent
    missing = [name for name in V323_REPORTS if not (output_dir / name).is_file()]
    source_missing = [name for name in V323_REPORTS if not (root / name).is_file()]
    differences: dict[str, list[str]] = {}
    for name in V323_REPORTS:
        if name == PROVENANCE_FILE or not (root / name).is_file() or not (output_dir / name).is_file():
            continue
        if (root / name).read_bytes() == (output_dir / name).read_bytes():
            continue
        file_differences = _structured_file_differences(root / name, output_dir / name)
        if file_differences:
            differences[name] = file_differences[:50]
    source_grid_errors: list[str] = []
    candidate_grid_errors: list[str] = []
    if (root / "RESULT_MODEL_DRIFT_TRANCHE_GRID.json").is_file():
        source_grid_errors = _validate_grid(json.loads((root / "RESULT_MODEL_DRIFT_TRANCHE_GRID.json").read_text(encoding="utf-8")))
    if (output_dir / "RESULT_MODEL_DRIFT_TRANCHE_GRID.json").is_file():
        candidate_grid_errors = _validate_grid(json.loads((output_dir / "RESULT_MODEL_DRIFT_TRANCHE_GRID.json").read_text(encoding="utf-8")))
    source_provenance = _validate_episode_provenance(root / PROVENANCE_FILE, root)
    candidate_provenance = _validate_episode_provenance(output_dir / PROVENANCE_FILE, output_dir)
    provenance_differences: list[str] = []
    runtime_diverged = None
    if source_provenance.get("valid") and candidate_provenance.get("valid"):
        source_identity = dict(source_provenance["identity"])
        candidate_identity = dict(candidate_provenance["identity"])
        source_runtime = source_identity.pop("runtime_contract")
        candidate_runtime = candidate_identity.pop("runtime_contract")
        runtime_diverged = source_runtime != candidate_runtime
        provenance_differences = _portable_differences(source_identity, candidate_identity, "$.identity")
    audit_path = output_dir / "RESULT_MODEL_DRIFT_BOND_AUDIT.json"
    audit_passed = False
    if audit_path.is_file():
        audit_passed = bool(json.loads(audit_path.read_text(encoding="utf-8")).get("passed"))
    passed = (
        not missing and not source_missing and not differences
        and not source_grid_errors and not candidate_grid_errors
        and bool(source_provenance["valid"]) and bool(candidate_provenance["valid"])
        and not provenance_differences and audit_passed
    )
    return {
        "stage": "v323-verify-portable",
        "mode": "cross-runtime independent verification",
        "output_dir": str(output_dir),
        "expected_file_count": len(V323_REPORTS),
        "missing": missing,
        "source_missing": source_missing,
        "runtime_diverged": runtime_diverged,
        "numerical_tolerance": {"relative": 1.0e-12, "absolute": 1.0e-12},
        "semantic_mismatches": sorted(differences),
        "difference_samples": differences,
        "source_grid_validation_errors": source_grid_errors,
        "candidate_grid_validation_errors": candidate_grid_errors,
        "source_provenance_valid": source_provenance["valid"],
        "candidate_provenance_valid": candidate_provenance["valid"],
        "candidate_provenance_errors": candidate_provenance["errors"],
        "provenance_identity_differences": provenance_differences,
        "audit_passed": audit_passed,
        "passed": passed,
    }

def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--stage",
        choices=("legacy", "atlas", "memory", "guide", "search", "curriculum", "compare", "v323", "v323-compare-exact", "v323-verify-portable", "v330", "v340", "v342", "v350", "v360", "v370", "v380", "v390", "v310", "v030"),
        required=True,
    )
    parser.add_argument("--output-dir", type=Path, default=Path("reproduced"))
    parser.add_argument("--deep", action="store_true")
    parser.add_argument("--max-sphere-dimension", type=int, default=8)
    args = parser.parse_args()
    args.output_dir.mkdir(parents=True, exist_ok=True)

    if args.stage == "legacy":
        import legacy_reports

        result = legacy_reports.build(
            args.output_dir,
            deep_audit=args.deep,
            maximum_sphere_dimension=args.max_sphere_dimension,
        )
        report = {"stage": "legacy", "output_dir": str(args.output_dir), "passed": result["audit"]["passed"]}
    elif args.stage == "atlas":
        import atlas

        result = atlas.build(args.output_dir, deep_audit=args.deep)
        report = {"stage": "atlas", "output_dir": str(args.output_dir), "passed": result["audit"]["passed"]}
    elif args.stage == "memory":
        import theory_memory

        result = theory_memory.build(args.output_dir, deep_audit=args.deep)
        report = {"stage": "memory", "output_dir": str(args.output_dir), "passed": result["audit"]["passed"]}
    elif args.stage == "guide":
        import learned_guide

        result = learned_guide.build(args.output_dir, deep_audit=args.deep)
        report = {"stage": "guide", "output_dir": str(args.output_dir), "passed": result["audit"]["passed"]}
    elif args.stage == "search":
        command = [
            sys.executable,
            str(Path(__file__).resolve().with_name("term_search.py")),
            "build",
            "--output-dir",
            str(args.output_dir),
        ]
        if args.deep:
            command.append("--deep-audit")
        completed = subprocess.run(command, check=False, capture_output=True, text=True)
        audit_path = args.output_dir / "RESULT_TERM_SEARCH_AUDIT.json"
        passed = completed.returncode == 0 and audit_path.exists() and json.loads(audit_path.read_text(encoding="utf-8"))["passed"]
        report = {
            "stage": "search",
            "output_dir": str(args.output_dir),
            "returncode": completed.returncode,
            "stdout": completed.stdout.strip(),
            "stderr": completed.stderr.strip(),
            "passed": passed,
        }
    elif args.stage == "curriculum":
        import curriculum

        result = curriculum.build(args.output_dir, deep_audit=args.deep)
        report = {"stage": "curriculum", "output_dir": str(args.output_dir), "passed": result["audit"]["passed"]}
    elif args.stage == "v330":
        import self_training_math_ai as st

        result = st.run(Path(__file__).resolve().parent)
        output_path = args.output_dir / "RESULT_SELF_TRAINING_MATHEMATICAL_AI.json"
        st.write_json(output_path, result)
        report = {
            "stage": "v330",
            "output_dir": str(args.output_dir),
            "result": str(output_path),
            "adaptive_theorems": result["adaptive"]["certified_theorem_count"],
            "baseline_theorems": result["baseline"]["certified_theorem_count"],
            "passed": result["audit"]["passed"],
        }
    elif args.stage == "v350":
        import sparse_theorem_transfer as stt

        output_path = args.output_dir / stt.PROSPECTIVE_RESULT_FILENAME
        result = stt.write_prospective_result(Path(__file__).resolve().parent, output_path)
        report = {
            "stage": "v350",
            "output_dir": str(args.output_dir),
            "result": str(output_path),
            "concept_queries": result["aggregate"]["concept_policy"]["query_count"],
            "raw_baseline_queries": result["aggregate"]["raw_language_baseline"]["query_count"],
            "concept_valid_theorems": result["aggregate"]["concept_policy"]["valid_theorem_count"],
            "raw_baseline_valid_theorems": result["aggregate"]["raw_language_baseline"]["valid_theorem_count"],
            "concept_synergistic_theorems": result["aggregate"]["concept_policy"]["synergistic_theorem_count"],
            "raw_baseline_synergistic_theorems": result["aggregate"]["raw_language_baseline"]["synergistic_theorem_count"],
            "passed": result["audit"]["passed"],
        }
    elif args.stage == "v360":
        import sparse_theorem_transfer as stt

        output_path = args.output_dir / stt.RECURSIVE_RESULT_FILENAME
        result = stt.write_recursive_theory_growth(Path(__file__).resolve().parent, output_path)
        report = {
            "stage": "v360",
            "output_dir": str(args.output_dir),
            "result": str(output_path),
            "guided_queries": result["counterexample_guided_policy"]["metrics"]["query_count"],
            "static_queries": result["training_only_static_control"]["metrics"]["query_count"],
            "guided_repairs": result["counterexample_guided_policy"]["metrics"]["accepted_repair_count"],
            "static_repairs": result["training_only_static_control"]["metrics"]["accepted_repair_count"],
            "new_normalized_theorems": result["counterexample_guided_policy"]["metrics"]["new_normalized_theorem_count"],
            "passed": result["audit"]["passed"],
        }
    elif args.stage == "v370":
        import counterfactual_memory as cm

        output_path = args.output_dir / cm.BOOLEAN_GROWTH_RESULT_FILENAME
        result = cm.write_boolean_growth_result(Path(__file__).resolve().parent, output_path)
        report = {
            "stage": "v370",
            "output_dir": str(args.output_dir),
            "result": str(output_path),
            "semantic_replays_removed": result["semantic_replay_audit"]["v360_semantic_replay_count"],
            "guided_queries": result["counterexample_guided_policy"]["aggregate"]["query_count"],
            "static_queries": result["failure_status_only_static_control"]["aggregate"]["query_count"],
            "guided_promoted_rules": result["counterexample_guided_policy"]["aggregate"]["propositionally_novel_promoted_rule_count"],
            "static_promoted_rules": result["failure_status_only_static_control"]["aggregate"]["propositionally_novel_promoted_rule_count"],
            "final_basis_rules": result["counterexample_guided_policy"]["aggregate"]["final_basis_rule_count"],
            "fixed_point": result["counterexample_guided_policy"]["aggregate"]["fixed_point_reached"],
            "passed": result["audit"]["passed"],
        }
    elif args.stage == "v380":
        import grammar_operator_selection as gos

        output_path = args.output_dir / gos.GRAMMAR_OPERATOR_RESULT_FILENAME
        result = gos.write_grammar_operator_result(Path(__file__).resolve().parent, output_path)
        report = {
            "stage": "v380",
            "output_dir": str(args.output_dir),
            "result": str(output_path),
            "selected_operator": result["selected_operator"],
            "training_net_clause_growth": result["gain"]["selected_training_net_clause_basis_growth"],
            "sealed_incremental_clause_growth": result["gain"]["selected_sealed_incremental_clause_basis_growth"],
            "cumulative_clause_growth": result["gain"]["selected_cumulative_clause_basis_growth"],
            "final_clause_basis_count": result["gain"]["selected_final_clause_basis_count"],
            "passed": result["audit"]["passed"],
        }
    elif args.stage == "v390":
        import grammar_composition as gc

        output_path = args.output_dir / gc.GRAMMAR_COMPOSITION_RESULT_FILENAME
        result = gc.write_grammar_composition_result(Path(__file__).resolve().parent, output_path)
        report = {
            "stage": "v390",
            "output_dir": str(args.output_dir),
            "result": str(output_path),
            "selected_template": result["selected_template"],
            "training_clause_growth": result["gain"]["selected_training_clause_basis_growth"],
            "validation_clause_growth": result["gain"]["selected_validation_clause_basis_growth"],
            "sealed_clause_growth": result["gain"]["selected_sealed_clause_basis_growth"],
            "cumulative_clause_growth": result["gain"]["selected_cumulative_clause_basis_growth"],
            "final_clause_basis_count": result["gain"]["selected_final_clause_basis_count"],
            "passed": result["audit"]["passed"],
        }
    elif args.stage == "v310":
        import syntax_tree_mutation as stm

        output_path = args.output_dir / stm.SYNTAX_MUTATION_RESULT_FILENAME
        result = stm.write_syntax_mutation_result(Path(__file__).resolve().parent, output_path)
        report = {
            "stage": "v310",
            "output_dir": str(args.output_dir),
            "result": str(output_path),
            "parent_saturation_growth": result["gain"]["parent_saturation_clause_basis_growth"],
            "selected_mutation": result["selected_mutation"]["mutation_name"],
            "training_clause_growth": result["gain"]["selected_training_clause_basis_growth"],
            "validation_clause_growth": result["gain"]["selected_validation_clause_basis_growth"],
            "sealed_clause_growth": result["gain"]["selected_sealed_clause_basis_growth"],
            "grammar_promoted": result["grammar_activation_certificate"]["promoted"],
            "grammar_decision": result["grammar_activation_certificate"]["decision"],
            "final_clause_basis_count": result["gain"]["selected_final_clause_basis_count"],
            "passed": result["audit"]["passed"],
        }
    elif args.stage == "v030":
        import cross_world_transfer as cwt

        output_path = args.output_dir / cwt.RESULT_FILENAME
        result = cwt.write_cross_world_result(Path(__file__).resolve().parent, output_path)
        primary = result["prospective_transfer"]
        shortest = primary["frozen_v020_shortest_first_policy"]
        tie_controls = primary["source_exact_shape_matched_tie_controls"]
        random_controls = primary["source_exact_random_order_controls"]
        report = {
            "stage": "v030",
            "lineage_stage": "v3.13.0",
            "output_dir": str(args.output_dir),
            "result": str(output_path),
            "direct_stratified_world_operation_count": result["direct_stratified_four_world_certificate"]["operation_count"],
            "shortest_first_exact_clauses": shortest["exact_clause_count"],
            "shortest_first_literal_minimal_clauses": shortest["literal_minimal_exact_clause_count"],
            "shortest_first_complete_theorem_recall": shortest["theory_recall"]["complete_literal_minimal_theorem_recall"],
            "shape_identical_tie_theorem_recall_mean": tie_controls["complete_literal_minimal_theorem_entailment_count_summary"]["mean"],
            "shape_identical_tie_theorem_recall_maximum": tie_controls["complete_literal_minimal_theorem_entailment_count_summary"]["maximum"],
            "random_complete_theorem_recall_mean": random_controls["complete_literal_minimal_theorem_entailment_count_summary"]["mean"],
            "portable_predicate_count": result["problem"]["portable_atom_count"],
            "passed": result["audit"]["passed"],
        }
    elif args.stage in ("v340", "v342"):
        import vocabulary_birth as vb

        result, basis = vb.build_result(Path(__file__).resolve().parent)
        output_path = args.output_dir / "RESULT_CERTIFIED_VOCABULARY_BIRTH.json"
        basis_path = args.output_dir / vb.BASIS_FILENAME
        vb.write_json(output_path, result)
        vb.write_json(basis_path, basis)
        report = {
            "stage": "v342",
            "requested_stage": args.stage,
            "output_dir": str(args.output_dir),
            "result": str(output_path),
            "basis": str(basis_path),
            "premise_minimal_rules": basis["premise_minimal_rule_count"],
            "irredundant_basis_rules": basis["irredundant_basis_rule_count"],
            "selected_concepts": result["candidate_pool"]["selected_concept_count"],
            "basis_rules_rewritten": result["compression"]["basis_rules_rewritten_with_concepts"],
            "net_token_savings": result["compression"]["net_token_savings"],
            "passed": result["audit"]["passed"],
        }
    elif args.stage == "v323":
        work_dir = args.output_dir.with_name(args.output_dir.name + "_work")
        command = [
            sys.executable,
            str(Path(__file__).resolve().with_name("model_drift_bond.py")),
            "reproduce",
            "--source-dir", str(Path(__file__).resolve().parent),
            "--output-dir", str(args.output_dir),
            "--work-dir", str(work_dir),
        ]
        completed = subprocess.run(command, check=False, text=True, capture_output=True)
        audit_path = args.output_dir / "RESULT_MODEL_DRIFT_BOND_AUDIT.json"
        passed = completed.returncode == 0 and audit_path.exists() and bool(json.loads(audit_path.read_text(encoding="utf-8"))["passed"])
        report = {
            "stage": "v323",
            "output_dir": str(args.output_dir),
            "returncode": completed.returncode,
            "stdout": completed.stdout.strip(),
            "stderr": completed.stderr.strip(),
            "passed": passed,
        }
    elif args.stage == "v323-compare-exact":
        report = compare_v323_exact(args.output_dir)
    elif args.stage == "v323-verify-portable":
        report = verify_v323_portable(args.output_dir)
    else:
        report = compare_reports(args.output_dir)

    print(json.dumps(report, indent=2, sort_keys=True))
    return 0 if report["passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
