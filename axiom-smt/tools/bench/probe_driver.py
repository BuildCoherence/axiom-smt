#!/usr/bin/env python3
"""Independently supervise one bounded synthetic bench-adapter invocation."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import time

import run


STARTUP_SECONDS = 6
EXECUTION_SECONDS = 3
CLEANUP_SECONDS = 2
M02_PROBE_IDS = ("nominal-1", "stdin-closed-2", "stdin-closed-3")
TREE_LABELS = ("affinity_tree", "root_exit_tree", "cpu_tree", "wall_tree",
               "memory_baseline", "memory_tree")


def direct_children(pid):
    try:
        return [int(value) for value in Path(f"/proc/{pid}/task/{pid}/children").read_text().split()]
    except FileNotFoundError:
        return []


def launched_runexec_child(pid):
    for child in direct_children(pid):
        try:
            command = Path(f"/proc/{child}/cmdline").read_bytes().split(b"\0", 1)[0]
        except FileNotFoundError:
            continue
        if Path(os.fsdecode(command)).name in ("taskset", "runexec"):
            return child
    return None


def discovered_scope(adapter_pid, marker):
    for child in direct_children(adapter_pid):
        scope, source = run.owned_scope(child, marker)
        if scope is not None:
            return scope, f"child {child}: {source}"
    return run.owned_scope(-1, marker)


def enforce_cleanup(process, scope, until):
    errors = []
    error = run.kill_owned_scope(scope)
    if error:
        errors.append(error)
    try:
        os.killpg(process.pid, signal.SIGTERM)
    except ProcessLookupError:
        pass
    while time.monotonic() < until:
        if process.poll() is not None and run.cgroup_state(scope)["populated"] is False:
            break
        time.sleep(0.02)
    if process.poll() is None:
        try:
            os.killpg(process.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        try:
            process.wait(timeout=max(0, until - time.monotonic()))
        except subprocess.TimeoutExpired:
            errors.append("adapter did not reap")
    state = run.cgroup_state(scope)
    failed = process.poll() is None or state["populated"] is not False or bool(state["pids"]) or bool(errors)
    return state, errors, failed


def validate_fixture(request, output_dir):
    argv = request["argv"]
    label = request["probe_label"]
    fixture = Path(__file__).with_name("synthetic_solver.py").resolve()
    if len(argv) < 3 or Path(argv[1]).resolve() != fixture or argv[2] != label:
        raise ValueError("probe label must match the bounded synthetic fixture")
    if label in TREE_LABELS:
        expected = output_dir / request["run_id"] / "fixture.jsonl"
        if len(argv) != 4 or Path(argv[3]) != expected:
            raise ValueError("tree fixture evidence path must belong to its job")
    elif len(argv) != 3:
        raise ValueError("unexpected fixture argument")
    if label == "memory_tree":
        baseline_job = output_dir / "m03-memory-baseline"
        result = json.loads((baseline_job / "result.json").read_text())
        outer = json.loads((baseline_job / "outer-supervisor.json").read_text())
        if not result["outcome"]["valid_completed_run"] or outer["cleanup_failed"]:
            raise RuntimeError("memory baseline did not complete cleanly")
        baseline_file = baseline_job / "fixture.jsonl"
        observations = [json.loads(line) for line in baseline_file.read_text().splitlines()]
        baselines = [event["memory_current"] for event in observations if event["kind"] == "baseline"]
        if len(baselines) != 1 or baselines[0] > 64000000:
            raise RuntimeError("three-process memory baseline missing or above 64 MB")
        if not baselines[0] < request["memory_bytes"] < baselines[0] + 2 * 32000000:
            raise RuntimeError("aggregate memory limit must lie between baseline and full fixed allocation")


def run_probe(request_file):
    request = json.loads(request_file.read_text())
    output_dir = run.validate_request(request)
    if request.get("probe_label") is None or request["supervisor_deadline_seconds"] != 3:
        raise ValueError("probe driver requires a three-second synthetic request")
    validate_fixture(request, output_dir)
    if not all((output_dir / identity / "probe-ledger.json").exists() for identity in M02_PROBE_IDS):
        raise RuntimeError("shared M02 probe ledger missing; do not reset the twelve-run allowance")
    if (output_dir / ".cleanup-failed").exists():
        raise RuntimeError("previous cleanup failed; new jobs prohibited")
    if len(run.synthetic_attempts(output_dir) | {request["run_id"]}) > run.MAX_SYNTHETIC_PROBES:
        raise RuntimeError("synthetic invocation cap reached")
    job_dir = output_dir / request["run_id"]
    if job_dir.exists():
        raise FileExistsError(job_dir)
    attempts = output_dir / ".probe-attempts"
    attempts.mkdir(mode=0o700, exist_ok=True)
    attempt_file = attempts / f'{request["run_id"]}.json'
    descriptor = os.open(attempt_file, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
    with os.fdopen(descriptor, "w") as output:
        json.dump({"run_id": request["run_id"], "probe_label": request["probe_label"]}, output)
    command = [sys.executable, str(Path(__file__).with_name("run.py")), str(request_file)]
    process = subprocess.Popen(command, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                               stderr=subprocess.PIPE, start_new_session=True)
    started = time.monotonic()
    scope = None
    scope_source = None
    launch = None
    reason = None
    try:
        while process.poll() is None:
            candidate, source = discovered_scope(process.pid, job_dir / "tool.cgroup")
            if candidate is not None:
                if scope is not None and candidate != scope:
                    raise RuntimeError("outer supervisor saw conflicting owned scopes")
                scope, scope_source = candidate, source
            identity = job_dir / "runner.identity"
            if identity.exists():
                observed = json.loads(identity.read_text())
                launch = observed["launched_monotonic"]
            elif launched_runexec_child(process.pid) and launch is None:
                launch = time.monotonic()
            now = time.monotonic()
            if launch is None and now - started >= STARTUP_SECONDS:
                reason = "adapter startup deadline"
                break
            if launch is not None and now - launch >= EXECUTION_SECONDS:
                reason = "outer execution deadline"
                break
            time.sleep(0.02)
    except (KeyboardInterrupt, Exception) as exc:
        reason = f"outer supervisor error: {exc}"
    if scope is None:
        scope, scope_source = discovered_scope(process.pid, job_dir / "tool.cgroup")
    state_before = run.cgroup_state(scope)
    cleanup_until = time.monotonic() + CLEANUP_SECONDS
    if reason or state_before["populated"]:
        state_after, errors, failed = enforce_cleanup(process, scope, cleanup_until)
    else:
        state_after, errors = state_before, []
        failed = scope is None and launch is not None
    try:
        capture_seconds = 0.5 if not reason and not state_before["populated"] else max(
            0, cleanup_until - time.monotonic())
        stdout, stderr = process.communicate(timeout=capture_seconds)
    except subprocess.TimeoutExpired:
        stdout, stderr = b"", b""
        failed = True
    job_dir.mkdir(exist_ok=True)
    (job_dir / "adapter.stdout").write_bytes(stdout)
    (job_dir / "adapter.stderr").write_bytes(stderr)
    record = {"adapter_pid": process.pid, "adapter_returncode": process.returncode,
              "probe_harness_sha256": hashlib.sha256(b"".join(
                  Path(__file__).with_name(name).read_bytes()
                  for name in ("run.py", "exec_solver.py", "probe_driver.py", "synthetic_solver.py"))).hexdigest(),
              "reason": reason, "owned_cgroup": str(scope) if scope else None,
              "cgroup_identity_source": scope_source, "cgroup_before_cleanup": state_before,
              "cgroup_after_cleanup": state_after, "cleanup_errors": errors,
              "cleanup_failed": failed}
    run.write_json(job_dir / "outer-supervisor.json", record)
    if failed:
        (output_dir / ".cleanup-failed").write_text(request["run_id"] + "\n")
    return record


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("request", type=Path)
    args = parser.parse_args()
    record = run_probe(args.request)
    print(json.dumps(record, sort_keys=True))
    return 1 if record["reason"] or record["cleanup_failed"] or record["adapter_returncode"] else 0


if __name__ == "__main__":
    sys.exit(main())
