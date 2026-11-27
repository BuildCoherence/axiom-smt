#!/usr/bin/env python3
"""Read-only scoring of the frozen reference schedule and measured spent children."""

import argparse
from collections import Counter, defaultdict
import hashlib
import json
import locations
import math
import os
from pathlib import Path
import shlex
import sys
from types import SimpleNamespace

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import run
import reference_continuation3 as driver
import reference_job
import score


ARCHIVE_SHA256 = {
    "results": "1b3d9b4d397e5691e5a3623658c5e4cdb056193622f8803654c44ef83652c654",
    "results-continuation": "8a0328cf900ee4864f7db51e620b7c1a0b00e86538b1dd52abdc379c7142c220",
    "results-continuation-2": "339bb1ff0824859845decebd70fc02c99b7d8113f42320924714355c4b74a710",
    "results-continuation-3": "18995fbb1391345bbe3eb3b908ff752d91a63f4af98b3b2319b8be7052105cef",
}
GAP_ORDINALS = (6, 75, 116)
ARCHIVE_ENDS = (6, 75, 116, 272)
ARCHIVE_NAMES = tuple(ARCHIVE_SHA256)
FROZEN_SELECTION_SHA256 = reference_job.SELECTION_SHA256
EXPECTED_LIMITS = {"cores": [0, 1, 2, 3], "per_request_wall_seconds": score.WALL_LIMIT_SECONDS,
                   "per_request_cpu_seconds": 80, "per_request_memory_bytes": 30_000_000_000,
                   "repetitions": 2, "strictly_sequential": True, "no_retries": True}
ALLOWED_OBSERVER_FAILURES = ("driver_error:OSError:", "driver_error:FileNotFoundError:",
                             "driver_error:ProcessLookupError:")


def digest(path: Path) -> str:
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def archive_manifest_sha256(path: Path) -> str:
    entries = []
    for current, dirs, files in os.walk(path, followlinks=False):
        relative = Path(current).relative_to(path)
        for name in dirs:
            item = Path(current) / name
            if item.is_symlink() or not item.is_dir():
                raise ValueError(f"invalid archive directory: {item}")
            entries.append(f"D {relative / name}")
        for name in files:
            item = Path(current) / name
            if item.is_symlink() or not item.is_file():
                raise ValueError(f"invalid archive file: {item}")
            entries.append(f"F {relative / name} {item.stat().st_size} {digest(item)}")
    return hashlib.sha256(("\n".join(sorted(entries)) + "\n").encode()).hexdigest()


def _verify_implementation_pins(frozen: dict) -> None:
    implementation = frozen["implementation"]
    if (digest(HERE / "selection.py") != implementation["selection_py_sha256"] or
            digest(HERE / "score.py") != implementation["score_py_sha256"] or
            digest(HERE / "locations.py") != implementation["locations_py_sha256"] or
            hashlib.sha256((HERE.parent / "run.py").read_bytes() +
                           (HERE.parent / "exec_solver.py").read_bytes()).hexdigest() !=
            frozen["reference_job"]["adapter_sha256"]):
        raise ValueError("frozen scoring or adapter implementation differs")
    for pin in implementation["runner_files"]:
        reference_job.verify_pin(pin)


def verify_frozen(frozen: dict, root: Path) -> None:
    if digest(HERE / "selection.json") != FROZEN_SELECTION_SHA256:
        raise ValueError("frozen selection hash differs")
    _verify_implementation_pins(frozen)
    requests = frozen["reference_job"]["requests"]
    reference_job.check_schedule(frozen, frozen)
    if len(requests) != ARCHIVE_ENDS[-1] or frozen["reference_job"]["limits"] != {
            **EXPECTED_LIMITS, "batch_elapsed_seconds": 7200,
            "minimum_remaining_to_launch_seconds": 35}:
        raise ValueError("frozen schedule or limits differ")
    for name, expected in ARCHIVE_SHA256.items():
        if archive_manifest_sha256(root / name) != expected:
            raise ValueError(f"archive hash differs: {name}")
    job = frozen["reference_job"]
    for pin in (job["affinity_shim"], *reference_job.all_comparator_pins(job)):
        reference_job.verify_pin(pin)
    for case in frozen["cases"]:
        reference_job.verify_pin({"path": str(root / "payloads" / case["identity"]),
                                  "bytes": case["bytes"], "sha256": case["sha256"]})


def archive_for(ordinal: int) -> str:
    return ARCHIVE_NAMES[next(index for index, end in enumerate(ARCHIVE_ENDS) if ordinal <= end)]


def _load_json(path: Path) -> dict:
    return locations.resolve_paths(json.loads(path.read_text()))


def _archived_launcher(frozen: dict) -> list[str]:
    launchers = [pin for pin in frozen["implementation"]["runner_files"]
                 if Path(pin["path"]).name == "exec_solver.py"]
    if len(launchers) != 1:
        raise ValueError("archived adapter launcher is not unique")
    reference_job.verify_pin(launchers[0])
    python_pin = _load_json(driver.PACKET)["runtime_pins"]["python"]
    reference_job.verify_pin(python_pin)
    python = str(Path(python_pin["path"]).parent / "python3")
    if Path(python).resolve() != Path(python_pin["path"]).resolve():
        raise ValueError("archived Python launcher differs from runtime pin")
    return [python, launchers[0]["path"]]


def _reference_audit(frozen: dict) -> dict:
    python, adapter = _archived_launcher(frozen)
    drivers = (driver, driver.v1, driver.prior, driver.second)
    bindings = [(module.BENCH, module.sys) for module in drivers]
    try:
        for module in drivers:
            module.BENCH = Path(adapter).parent
            module.sys = SimpleNamespace(executable=python)
        packet, reconstructed = driver.packet_and_selection(reconstruct=True)
        if reconstructed != frozen:
            raise ValueError("frozen reference selection differs")
        return driver.joint_audit(packet, frozen)
    finally:
        for module, (bench, runtime) in zip(drivers, bindings):
            module.BENCH = bench
            module.sys = runtime


def _raw_child(runner: bytes, tool_output: bytes, launch_argv: list[str]) -> tuple[str, dict, dict]:
    fields = {}
    for line in runner.decode("utf-8").splitlines():
        match = run.FIELD.fullmatch(line)
        if not match or match[1] in fields:
            raise ValueError("malformed or duplicate child accounting field")
        fields[match[1]] = match[2]
    if (fields.get("returnvalue") != "0" or "exitsignal" in fields or
            "terminationreason" in fields):
        raise ValueError("child did not exit normally with zero status")
    errors = []
    metrics = {"wall": run.metric(fields, "walltime", "s", errors),
               "cpu": run.metric(fields, "cputime", "s", errors),
               "peak_memory": run.metric(fields, "memory", "B", errors)}
    if errors or any(not metric["available"] or not math.isfinite(metric["value"])
                     for metric in metrics.values()):
        raise ValueError("missing or invalid child measurement")
    prefix = shlex.join(launch_argv).encode() + run.OUTPUT_SEPARATOR
    if not tool_output.startswith(prefix):
        raise ValueError("child output header differs")
    body = tool_output[len(prefix):].decode("utf-8")
    answers = [line.strip() for line in body.splitlines() if line.strip()]
    if len(answers) != 1 or answers[0] not in score.SOLVED_STATUSES:
        raise ValueError("child output lacks one exact solved answer")
    return answers[0], metrics, fields


def supplemental_tool_measurement(row: dict, frozen: dict, root: Path,
                                  expected_status: str | None) -> dict:
    if expected_status not in score.SOLVED_STATUSES:
        raise ValueError("case lacks an independently validated expected status")
    ordinal = row["ordinal"]
    if ordinal not in GAP_ORDINALS:
        raise ValueError("identity is not an approved spent reservation")
    job = frozen["reference_job"]
    request = row["request"]
    run_id = request["run_id"]
    archive = root / archive_for(ordinal)
    if (digest(HERE / "selection.json") != FROZEN_SELECTION_SHA256 or
            frozen["reference_job"]["requests"][ordinal - 1] != row or
            archive_manifest_sha256(archive) != ARCHIVE_SHA256[archive.name]):
        raise ValueError("supplemental selection or archive hash differs")
    _verify_implementation_pins(frozen)
    folder = archive / run_id
    original = _load_json(archive / "requests" / f"{run_id}.original.json")
    effective = _load_json(archive / "requests" / f"{run_id}.effective.json")
    observation = _load_json(folder / "batch-observation.json")
    saved_request = _load_json(folder / "request.json")
    affinity = _load_json(folder / "comparator-affinity.json")
    tool_cgroup = _load_json(folder / "tool.cgroup")
    if original != request or observation.get("original_request") != request:
        raise ValueError("original request differs")
    marker = folder / "comparator-affinity.json"
    launcher = _archived_launcher(frozen)
    python = launcher[0]
    expected_effective = {**request, "output_dir": str(archive),
                          "argv": [python, job["affinity_shim"]["path"], str(marker),
                                   ",".join(map(str, EXPECTED_LIMITS["cores"])), *request["argv"]]}
    if (effective != expected_effective or saved_request != expected_effective or
            observation.get("effective_request") != expected_effective or
            request["env"].get("TMPDIR") != request["cwd"] or
            request["wall_seconds"] != EXPECTED_LIMITS["per_request_wall_seconds"] or
            request["cpu_seconds"] != EXPECTED_LIMITS["per_request_cpu_seconds"] or
            request["memory_bytes"] != EXPECTED_LIMITS["per_request_memory_bytes"] or
            request["physical_cores"] != EXPECTED_LIMITS["cores"] or
            request["supervisor_deadline_seconds"] != 30 or request["cleanup_seconds"] != 2):
        raise ValueError("effective command, environment, or limit differs")
    case = next(case for case in frozen["cases"] if case["case_id"] == row["case_id"])
    if request["argv"][-1] != str(root / "payloads" / case["identity"]):
        raise ValueError("selected input differs")
    reference_job.verify_pin({"path": request["argv"][-1], "bytes": case["bytes"],
                              "sha256": case["sha256"]})
    comparator = job["comparator_pins"][row["solver"]]
    binary = comparator["binary"]["path"]
    if binary not in request["argv"] and comparator.get("wrapper", {}).get("path") not in request["argv"]:
        raise ValueError("selected comparator differs")
    for pin in (job["affinity_shim"], *reference_job.comparator_pins(comparator)):
        reference_job.verify_pin(pin)
    scope = observation.get("owned_cgroup")
    cleanup = observation.get("cleanup", {})
    state = cleanup.get("cgroup_after_cleanup", {})
    failure = observation.get("outer_interruption")
    if (observation.get("run_id") != run_id or observation.get("ordinal") != ordinal or
            observation.get("valid_envelope") is not False or
            not isinstance(failure, str) or not failure.startswith(ALLOWED_OBSERVER_FAILURES) or
            observation.get("result_path") not in (None, str(folder / "result.json")) or
            not scope or observation.get("affinity_ok") is not True or
            not observation.get("affinity_samples") or
            any(sample.get("affinity") != EXPECTED_LIMITS["cores"]
                for sample in observation["affinity_samples"]) or
            affinity.get("expected_affinity") != EXPECTED_LIMITS["cores"] or
            affinity.get("observed_affinity") != EXPECTED_LIMITS["cores"] or
            affinity.get("comparator_argv") != request["argv"] or
            type(affinity.get("pid")) is not int or affinity["pid"] <= 0 or
            tool_cgroup != {"pid": affinity["pid"], "membership": affinity.get("cgroup")} or
            not any(sample.get("tid") == affinity["pid"] for sample in observation["affinity_samples"]) or
            run.scope_from_membership(affinity.get("cgroup", "")) != Path(scope) or
            cleanup.get("cleanup_failed") is not False or cleanup.get("cleanup_errors") != [] or
            cleanup.get("runexec_group_after_cleanup") is not False or
            cleanup.get("adapter_group_after_cleanup") is not False or
            state.get("path") != scope or state.get("populated") is not False or
            state.get("pids") != []):
        raise ValueError("outer observation, affinity, scope, or cleanup differs")
    launch_argv = [*launcher, str(folder / "request.json")]
    answer, metrics, fields = _raw_child((folder / "runner.stdout").read_bytes(),
                                         (folder / "tool.output").read_bytes(), launch_argv)
    if answer != expected_status or metrics["wall"]["value"] > request["wall_seconds"]:
        raise ValueError("child answer or measurement disagrees with independent case status")
    result_path = folder / "result.json"
    result = _load_json(result_path) if result_path.is_file() else None
    if result is not None:
        supervisor = result.get("supervisor", {})
        outcome = result.get("outcome", {})
        if (result.get("run_id") != run_id or result.get("adapter_revision_sha256") != job["adapter_sha256"] or
                result.get("solver_argv") != effective["argv"] or
                result.get("solver_env") != effective["env"] or
                supervisor.get("owned_cgroup") != scope or
                supervisor.get("cleanup_intervened") is not False or
                supervisor.get("supervisor_deadline_hit") is not False or
                supervisor.get("supervisor_error") is not None or
                supervisor.get("survivor_process_group") is not None or
                supervisor.get("cleanup_failed") is not False or
                supervisor.get("cleanup_errors") != [] or
                supervisor.get("cgroup_after_cleanup", {}).get("path") != scope or
                supervisor["cgroup_after_cleanup"].get("populated") is not False or
                supervisor["cgroup_after_cleanup"].get("pids") != [] or
                outcome.get("runner_fields") != fields or outcome.get("metrics") != metrics or
                outcome.get("logical_result") != answer or
                outcome.get("tool_returnvalue") != 0 or outcome.get("tool_exitsignal") is not None or
                outcome.get("termination_reason") is not None or
                outcome.get("accounting_valid") is not True or
                outcome.get("tool_output_header_valid") is not True):
            raise ValueError("canonical adapter record contradicts measured child")
    elif ordinal != GAP_ORDINALS[0]:
        raise ValueError("canonical adapter result unexpectedly absent")
    return {"kind": "supplemental_tool_measurement", "run_id": run_id, "ordinal": ordinal,
            "answer": answer, "expected_status": expected_status,
            "metrics": {key: value["value"] for key, value in metrics.items()},
            "canonical_failure": {"ledger_state": "reserved_unfinished", "valid_envelope": False,
                                  "outer_interruption": failure,
                                  "adapter_returncode": observation.get("adapter_returncode"),
                                  "adapter_execution_status": None if result is None else result["outcome"]["execution_status"],
                                  "result_sha256": None if result is None else digest(result_path)},
            "evidence_sha256": {name: digest(folder / name) for name in
                                ("batch-observation.json", "request.json", "comparator-affinity.json",
                                 "tool.cgroup", "runner.stdout", "tool.output")},
            "observer_ordering": "unproved"}


def _score_validated_measurement(measurement: dict, expected_status: str) -> dict:
    if measurement.get("kind") != "supplemental_tool_measurement" or measurement.get("answer") != expected_status or \
            measurement.get("expected_status") != expected_status or expected_status not in score.SOLVED_STATUSES or \
            measurement.get("ordinal") not in GAP_ORDINALS or \
            measurement.get("canonical_failure", {}).get("valid_envelope") is not False or \
            measurement["canonical_failure"].get("ledger_state") != "reserved_unfinished" or \
            measurement.get("observer_ordering") != "unproved":
        raise ValueError("invalid supplemental score input or expected status")
    metrics = measurement["metrics"]
    if any(type(metrics.get(key)) not in (int, float) or not math.isfinite(metrics[key]) or metrics[key] < 0
           for key in ("wall", "cpu", "peak_memory")):
        raise ValueError("invalid supplemental measurement")
    return {"solved": True, "par2_wall_seconds": metrics["wall"],
            "wall_seconds": metrics["wall"], "cpu_seconds": metrics["cpu"],
            "peak_memory_bytes": metrics["peak_memory"],
            "score_input_kind": "supplemental_tool_measurement"}


def score_supplemental(row: dict, frozen: dict, root: Path,
                       expected_status: str | None) -> tuple[dict, dict]:
    measurement = supplemental_tool_measurement(row, frozen, root, expected_status)
    return measurement, _score_validated_measurement(measurement, expected_status)


def _finished_partitions(audit: dict) -> tuple[list[str], ...]:
    return (audit["v1_finished"], audit["prior_finished"], audit["second_finished"],
            audit["continuation_finished"])


def reference_report() -> dict:
    frozen = _load_json(HERE / "selection.json")
    root = Path(frozen["reference_job"]["root"])
    verify_frozen(frozen, root)
    audit = _reference_audit(frozen)
    finished = {run_id: name for name, group in zip(ARCHIVE_NAMES, _finished_partitions(audit))
                for run_id in group}
    spent = set(audit["v1_reserved_unfinished"] + audit["prior_reserved_unfinished"] +
                audit["second_reserved_unfinished"] + audit["continuation_reserved_unfinished"])
    rows = frozen["reference_job"]["requests"]
    ids = [row["request"]["run_id"] for row in rows]
    if (len(ids) != len(set(ids)) or len(ids) != ARCHIVE_ENDS[-1] or
            {row["ordinal"] for row in rows if row["request"]["run_id"] in spent} != set(GAP_ORDINALS) or
            set(ids) != set(finished) | spent or set(finished) & spent or audit["unstarted"]):
        raise ValueError("reference identity partition differs")
    cases = {case["case_id"]: case for case in frozen["cases"]}
    answers = defaultdict(set)
    results = {}
    for row in rows:
        run_id = row["request"]["run_id"]
        if run_id not in finished:
            continue
        result = _load_json(root / finished[run_id] / run_id / "result.json")["outcome"]
        results[run_id] = result
        if result["execution_status"] == "completed" and result["valid_completed_run"]:
            answers[row["case_id"]].add(result["logical_result"])
    if any(len(values) != 1 or not values <= score.SOLVED_STATUSES for values in answers.values()):
        raise ValueError("contradictory finished reference answers")
    expected = {case_id: next(iter(values)) for case_id, values in answers.items()}
    if set(expected) != set(cases) - {"checkpoint-028"}:
        raise ValueError("reference case status support differs")
    totals = defaultdict(lambda: {"cases": 0, "solved": 0, "par2_wall_seconds": 0.0,
                                  "raw_wall_seconds": 0.0, "raw_cpu_seconds": 0.0,
                                  "peak_memory_bytes": 0, "sum_peak_memory_bytes": 0})
    entries = []
    for row in rows:
        run_id = row["request"]["run_id"]
        case_id = row["case_id"]
        if run_id in spent:
            measurement, scored = score_supplemental(row, frozen, root, expected.get(case_id))
            source = measurement
        else:
            result = results[run_id]
            if result["execution_status"] == "timeout" and case_id == "checkpoint-028":
                wall, cpu, peak = (score._metric(result, key) for key in ("wall", "cpu", "peak_memory"))
                scored = {"solved": False, "par2_wall_seconds": score.UNSOLVED_PAR2_SECONDS,
                          "wall_seconds": wall, "cpu_seconds": cpu, "peak_memory_bytes": peak,
                          "score_input_kind": "canonical_timeout"}
            else:
                scored = {**score.score_attempt(result, expected.get(case_id)),
                          "score_input_kind": "canonical_result"}
            source = {"kind": "canonical_result", "execution_status": result["execution_status"],
                      "logical_result": result["logical_result"], "archive": finished[run_id]}
        total = totals[(row["solver"], row["repetition"], cases[case_id]["cohort"])]
        total["cases"] += 1
        total["solved"] += int(scored["solved"])
        total["par2_wall_seconds"] += scored["par2_wall_seconds"]
        total["raw_wall_seconds"] += scored["wall_seconds"]
        total["raw_cpu_seconds"] += scored["cpu_seconds"]
        total["peak_memory_bytes"] = max(total["peak_memory_bytes"], scored["peak_memory_bytes"])
        total["sum_peak_memory_bytes"] += scored["peak_memory_bytes"]
        entries.append({"run_id": run_id, "ordinal": row["ordinal"], "case_id": case_id,
                        "solver": row["solver"], "repetition": row["repetition"],
                        "cohort": cases[case_id]["cohort"], "expected_status": expected.get(case_id),
                        "source": source, "score": scored})
    if Counter(entry["run_id"] for entry in entries) != Counter(ids):
        raise ValueError("missing or duplicated score identity")
    return {"kind": "reference_supplemental_score", "selection_sha256": FROZEN_SELECTION_SHA256,
            "archive_manifest_sha256": ARCHIVE_SHA256, "denominator": len(ids),
            "complete_for_numerical_exit": False,
            "unresolved_expected_status_cases": ["checkpoint-028"],
            "canonical_finished": len(finished), "canonical_spent": len(spent),
            "canonical_solved": sum(r["execution_status"] == "completed" for r in results.values()),
            "canonical_timeouts": sum(r["execution_status"] == "timeout" for r in results.values()),
            "supplemental_measured_children": len(spent), "expected_statuses": expected,
            "entries": entries,
            "groups": [{"solver": solver, "repetition": repetition, "cohort": cohort, **value}
                       for (solver, repetition, cohort), value in sorted(totals.items())],
            "observer_ordering": "unproved"}


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    report = json.dumps(reference_report(), indent=2, sort_keys=True) + "\n"
    if args.output:
        archive_root = Path(locations.resolve_paths(json.loads((HERE / "selection.json").read_text()))["reference_job"]["root"])
        if args.output.resolve().is_relative_to(archive_root.resolve()):
            raise ValueError("report output cannot modify the frozen reference archive")
        args.output.write_text(report)
    else:
        print(report, end="")


if __name__ == "__main__":
    main()
