#!/usr/bin/env python3
import argparse
from contextlib import redirect_stdout
import copy
import io
import json
import os
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile

import native_sidecar as sidecar

FIXTURES = Path(__file__).resolve().parents[2] / "crates/native-consumer/tests/fixtures"


def reject(action, label):
    try:
        action()
    except (ValueError, KeyError, TypeError, RuntimeError):
        return
    raise AssertionError(f"{label} accepted")


def case(root, name, cli, native, proof_mode):
    root.mkdir()
    source = FIXTURES / f"{name}.smt2"
    disabled = subprocess.run([str(cli), "--capture-cli", str(source)],
                              capture_output=True, check=True).stdout
    actual = (subprocess.run([str(cli), "--capture-cli", "--proofs", str(source)],
                             capture_output=True, check=True).stdout if proof_mode == "enabled" else disabled)
    disabled_path = root / "disabled.capture.tsv"
    capture_path = root / "actual.capture.tsv"
    trace_path = root / "trace.tsv"
    disabled_path.write_bytes(disabled)
    capture_path.write_bytes(actual)
    trace = subprocess.run([str(native), "compile", str(source), str(disabled_path)],
                           capture_output=True, check=True).stdout
    trace_path.write_bytes(trace)
    argv = ["--fixture-input", str(source), "--fixture-capture", str(capture_path),
            "--fixture-trace", str(trace_path), "--binary", str(native),
            "--output", str(root / "sidecar"), "--proof-mode", proof_mode]
    if proof_mode == "enabled":
        argv.extend(["--fixture-disabled-capture", str(disabled_path)])
    args = sidecar.parse_adapter_args(argv)
    sidecar.adapter(args)
    case_id = f"fixture-{sidecar.sha(source.read_bytes())[:16]}-{proof_mode}"
    path = root / "sidecar" / f"{case_id}.sidecar.json"
    record = sidecar.load_json(path.read_bytes())
    expected = "sat" if name == "sat_shape" else "unsat"
    assert sidecar.validate_fixture(record, source, capture_path, trace_path, native,
                                    proof_mode, disabled_path if proof_mode == "enabled" else None) == expected
    return record, source, capture_path, trace_path, native, disabled_path if proof_mode == "enabled" else None


def mutations(data):
    record, source, capture, trace, native, disabled = data
    def valid(changed):
        sidecar.validate_fixture(changed, source, capture, trace, native,
                                 record["proof_mode"], disabled)
    changed = copy.deepcopy(record)
    changed["original_sha256"] = "0" * 64
    reject(lambda: valid(changed), "changed original hash")
    changed = copy.deepcopy(record)
    changed["plain_trace_sha256"] = "0" * 64
    reject(lambda: valid(changed), "changed trace hash")
    changed = copy.deepcopy(record)
    changed["client_source_sha256"] = "0" * 64
    reject(lambda: valid(changed), "changed source hash")
    changed = copy.deepcopy(record)
    changed["binary_sha256"] = "0" * 64
    reject(lambda: valid(changed), "changed binary hash")
    changed = copy.deepcopy(record)
    changed["capture_sha256"] = "0" * 64
    reject(lambda: valid(changed), "changed capture hash")
    changed = copy.deepcopy(record)
    changed["typed_construction_ns"] = None
    reject(lambda: valid(changed), "missing phase")
    changed = copy.deepcopy(record)
    changed["check_artifacts_ns"] = True
    reject(lambda: valid(changed), "Boolean phase")
    changed = copy.deepcopy(record)
    changed["child_stdout_b64"] = "?"
    reject(lambda: valid(changed), "malformed base64")
    changed = copy.deepcopy(record)
    changed["child_stdout_bytes"] += 1
    reject(lambda: valid(changed), "wrong raw byte length")
    changed = copy.deepcopy(record)
    changed["statuses"] = ["status\t0\tSat" if record["statuses"][0].endswith("Unsat") else "status\t0\tUnsat"]
    reject(lambda: valid(changed), "wrong logical status")
    changed = copy.deepcopy(record)
    changed["extra"] = 1
    reject(lambda: valid(changed), "extra schema field")
    changed = copy.deepcopy(record)
    del changed["child_signal"]
    reject(lambda: valid(changed), "missing schema field")
    payload = json.dumps(record).encode().replace(b'"schema":', b'"schema": "other", "schema":', 1)
    reject(lambda: sidecar.load_json(payload), "duplicate JSON key")
    reject(lambda: sidecar.load_json(b'{"phase": NaN}'), "nonfinite JSON")


def audit_paths(root, data):
    record, source, capture, trace, native, disabled = data
    job = root / "job"
    job.mkdir()
    (job / "sidecar").mkdir()
    case_id = record["case_id"]
    path = job / "sidecar" / f"{case_id}.sidecar.json"
    path.write_text(json.dumps(record))
    argv = [str(Path(sidecar.__file__).resolve()), "adapter", "--fixture-input", str(source),
            "--fixture-capture", str(capture), "--fixture-trace", str(trace),
            "--binary", str(native), "--output", str(job / "sidecar"),
            "--proof-mode", record["proof_mode"]]
    if disabled:
        argv.extend(["--fixture-disabled-capture", str(disabled)])
    request_file = job / "request.json"
    request_file.write_text(json.dumps({"run_id": "fixture", "argv": argv}))
    launch = [sys.executable, str(sidecar.HERE / "exec_solver.py"), str(request_file)]
    (job / "runner.stdout").write_bytes(b"cputime=0.1s\nwalltime=0.2s\nmemory=1234B\nreturnvalue=0\n")
    (job / "runner.stderr").write_bytes(b"")
    (job / "tool.output").write_bytes(shlex.join(launch).encode() + sidecar.bench_run.OUTPUT_SEPARATOR + b"sat\n")
    completed = sidecar.bench_run.parse_result((job / "runner.stdout").read_bytes(), 0,
                                               (job / "tool.output").read_bytes(), launch)
    result = {"run_id": "fixture", "solver_argv": argv, "outcome": completed,
              "command": ["runexec", "--", *launch],
              "raw_artifacts": {"runner_stdout": "runner.stdout", "runner_stderr": "runner.stderr",
                                "tool_stdout_stderr_combined": "tool.output"},
              "adapter_revision_sha256": sidecar.sha((sidecar.HERE / "run.py").read_bytes()
                                                    + (sidecar.HERE / "exec_solver.py").read_bytes()),
              "supervisor": {"runner_returncode": 0, "cleanup_failed": False,
                             "cleanup_intervened": False, "supervisor_deadline_hit": False,
                             "interrupted": None, "supervisor_error": None}}
    result_file = job / "result.json"
    result_file.write_text(json.dumps(result))
    args = argparse.Namespace(job=job)
    def audited():
        output = io.StringIO()
        with redirect_stdout(output):
            code = sidecar.audit(args)
        return code, json.loads(output.getvalue())
    assert audited()[0] == 0
    result["run_id"] = "other"
    result_file.write_text(json.dumps(result))
    reject(audited, "runner run ID mismatch")
    result["run_id"] = "fixture"
    result["solver_argv"] = ["/bin/other"]
    result_file.write_text(json.dumps(result))
    reject(audited, "runner argv mismatch")
    result["solver_argv"] = argv
    result_file.write_text(json.dumps(result))
    result["outcome"]["metrics"]["cpu"]["available"] = False
    result_file.write_text(json.dumps(result))
    assert audited()[0] == 1
    result["outcome"] = sidecar.bench_run.parse_result((job / "runner.stdout").read_bytes(), 0,
                                                       (job / "tool.output").read_bytes(), launch)
    completed = result["outcome"]
    result_file.write_text(json.dumps(result))
    (job / "runner.stdout").unlink()
    assert audited()[0] == 1
    (job / "runner.stdout").write_bytes(b"cputime=0.1s\nwalltime=0.2s\nmemory=1234B\nreturnvalue=0\n")
    path.unlink()
    assert audited()[0] == 1
    external = root / "external.sidecar.json"
    external.write_text(json.dumps(record))
    path.symlink_to(external)
    assert audited()[0] == 1
    path.unlink()
    path.write_text(json.dumps(record))
    completed["execution_status"] = "timeout"
    completed["valid_completed_run"] = False
    completed["logical_result"] = None
    result_file.write_text(json.dumps(result))
    code, report = audited()
    assert code == 1 and report["execution_status"] == "timeout"
    assert report["logical_result"] is None and all(value is None for value in report["phases_ns"].values())
    completed["execution_status"] = "crash"
    result_file.write_text(json.dumps(result))
    code, report = audited()
    assert code == 1 and report["execution_status"] == "crash"
    assert report["logical_result"] is None and all(value is None for value in report["phases_ns"].values())


def supervised_enabled_unsat(root, data):
    record, source, capture, trace, native, disabled = data
    output = root / "supervised"
    job = output / "proof-enabled-unsat"
    argv = [str(Path(sidecar.__file__).resolve()), "adapter",
            "--fixture-input", str(source), "--fixture-capture", str(capture),
            "--fixture-disabled-capture", str(disabled), "--fixture-trace", str(trace),
            "--binary", str(native), "--output", str(job / "sidecar"),
            "--proof-mode", "enabled"]
    request = {"run_id": job.name, "argv": argv, "cwd": str(root),
               "output_dir": str(output), "env": {"PATH": os.environ["PATH"],
               "LANG": "C", "LC_ALL": "C"}, "physical_cores": [0, 1, 2, 3],
               "cpu_seconds": 8, "wall_seconds": 3, "memory_bytes": 256_000_000,
               "supervisor_deadline_seconds": 3, "cleanup_seconds": 2,
               "probe_label": "nominal"}
    result = sidecar.bench_run.run_job(request)
    assert result["outcome"]["valid_completed_run"] is True, result
    assert result["outcome"]["logical_result"] == "unsat"
    output_text = io.StringIO()
    with redirect_stdout(output_text):
        status = sidecar.audit(argparse.Namespace(job=job))
    report = json.loads(output_text.getvalue())
    assert status == 0 and report["valid_completed_run"] is True
    assert report["logical_result"] == "unsat" and report["sidecar_sha256"]
    assert record["proof_mode"] == "enabled" and record["statuses"] == ["status\t0\tUnsat"]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--cli", type=Path, required=True)
    parser.add_argument("--native", type=Path, required=True)
    parser.add_argument("--proof-cli", type=Path, required=True)
    parser.add_argument("--proof-native", type=Path, required=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="axiom-native-sidecar-test-") as directory:
        root = Path(directory)
        sat = case(root / "sat-disabled", "sat_shape", args.cli, args.native, "disabled")
        mutations(sat)
        audit_paths(root, sat)
        link = root / "symlink.smt2"
        link.symlink_to(sat[1])
        linked = sidecar.parse_adapter_args([
            "--fixture-input", str(link), "--fixture-capture", str(sat[2]),
            "--fixture-trace", str(sat[3]), "--binary", str(sat[4]),
            "--output", str(root / "symlink-sidecar"), "--proof-mode", "disabled"])
        reject(lambda: sidecar.fixture_files(linked), "symlinked input")
        case(root / "unsat-disabled", "unsat_shape", args.cli, args.native, "disabled")
        case(root / "sat-enabled", "sat_shape", args.proof_cli, args.proof_native, "enabled")
        unsat_enabled = case(root / "unsat-enabled", "unsat_shape", args.proof_cli,
                             args.proof_native, "enabled")
        supervised_enabled_unsat(root, unsat_enabled)
        stopped = root / "stopped"
        stopped.mkdir()
        (stopped / ".cleanup-failed").write_text("previous\n")
        request = {"run_id": "later", "argv": [str(Path(sidecar.__file__).resolve())],
                   "cwd": str(root), "output_dir": str(stopped), "env": {},
                   "physical_cores": [0], "cpu_seconds": 1, "wall_seconds": 1,
                   "memory_bytes": 1}
        reject(lambda: sidecar.bench_run.run_job(request), "subsequent request after cleanup failure")
        assert not (stopped / "later").exists()
    print("fixture statuses, closed v3 sidecar, malformed/missing/timeout/crash audit, cleanup stop: pass")


if __name__ == "__main__":
    main()
