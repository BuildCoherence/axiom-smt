#!/usr/bin/env python3
"""Preflight, execute, and audit the frozen QF_UF reference schedule."""

import argparse
from collections import Counter
import hashlib
import json
import locations
import os
from pathlib import Path
import shutil
import signal
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
BENCH = HERE.parent
sys.path.insert(0, str(BENCH))
import run
import selection

SELECTION_SHA256 = "5d36b3cfcd0cea0f080eddd4844ea0d886bface91136c14f62f930005aa613b2"
PACKET = HERE / "reference-execution.json"
CORES = [0, 1, 2, 3]
WALL_SECONDS = 20
CPU_SECONDS = 80
MEMORY_BYTES = 30_000_000_000
OUTER_SECONDS = 30
CLEANUP_SECONDS = 2
BATCH_SECONDS = 7200
MIN_START_SECONDS = 35
STARTUP_SECONDS = 6
POLL_SECONDS = 0.02
EXPECTED_REQUESTS = 272
PIDFD_SIGNAL_PROCESS_GROUP = 1 << 2


class BatchBudgetBeforeLaunch(Exception):
    pass


def digest(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as source:
        for block in iter(lambda: source.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def verify_pin(pin):
    path = Path(pin.get("resolved_path") or pin["path"])
    if not path.is_file() or path.stat().st_size != pin["bytes"] or digest(path) != pin["sha256"]:
        raise RuntimeError(f"pinned file drift: {path}")


def comparator_pins(comparator):
    for key in ("binary", "wrapper"):
        if key in comparator:
            yield comparator[key]
    yield from comparator.get("binary_dynamic_dependencies", [])
    yield from comparator.get("launcher_dynamic_dependencies", [])
    for command in comparator.get("launcher_commands", {}).values():
        yield {"resolved_path": command["resolved_path"], "bytes": command["bytes"],
               "sha256": command["sha256"]}


def all_comparator_pins(job):
    for comparator in job["comparator_pins"].values():
        yield from comparator_pins(comparator)


def check_schedule(frozen, reconstructed):
    if frozen != reconstructed:
        raise RuntimeError("frozen selection differs from source")
    if frozen["sample_size"] != 64 or frozen["sentinel_size"] != 4:
        raise RuntimeError("case cohort drift")
    cases = frozen["cases"]
    if (len(cases) != 68 or len({case["identity"] for case in cases}) != 68 or
            Counter(case["cohort"] for case in cases) != {"sample": 64, "sentinel": 4}):
        raise RuntimeError("case identity drift")
    rows = frozen["reference_job"]["requests"]
    if len(rows) != EXPECTED_REQUESTS or len({r["request"]["run_id"] for r in rows}) != EXPECTED_REQUESTS:
        raise RuntimeError("request identity drift")
    case_by_id = {case["case_id"]: case for case in cases}
    for ordinal, row in enumerate(rows, 1):
        req = row["request"]
        case = case_by_id[row["case_id"]]
        if (row["ordinal"] != ordinal or row["case_sha256"] != case["sha256"] or
                row["solver"] not in ("cvc5", "z3") or row["repetition"] not in (1, 2) or
                req["run_id"] != f'{case["case_id"]}-r{row["repetition"]}-{row["solver"]}' or
                req["physical_cores"] != CORES or req["wall_seconds"] != WALL_SECONDS or
                req["cpu_seconds"] != CPU_SECONDS or req["memory_bytes"] != MEMORY_BYTES or
                req["supervisor_deadline_seconds"] != OUTER_SECONDS or
                req["cleanup_seconds"] != CLEANUP_SECONDS):
            raise RuntimeError(f"request drift at ordinal {ordinal}")
    return rows


def packet_and_selection(reconstruct=True):
    if digest(selection.FROZEN) != SELECTION_SHA256:
        raise RuntimeError("selection hash drift")
    frozen = locations.resolve_paths(json.loads(selection.FROZEN.read_text()))
    if reconstruct:
        check_schedule(frozen, locations.resolve_paths(selection.build()))
    else:
        check_schedule(frozen, frozen)
    packet = locations.resolve_paths(json.loads(PACKET.read_text()))
    if (packet["selection_sha256"] != SELECTION_SHA256 or
            packet["driver_sha256"] != digest(__file__) or
            packet["affinity_shim_sha256"] != frozen["reference_job"]["affinity_shim"]["sha256"] or
            packet["adapter_sha256"] != frozen["reference_job"]["adapter_sha256"] or
            packet["limits"] != frozen["reference_job"]["limits"] or
            packet["outer_seconds"] != OUTER_SECONDS):
        raise RuntimeError("execution packet drift")
    return packet, frozen


def owned_directory(path, create=False):
    if create and not path.exists():
        path.mkdir(mode=0o700)
    if path.is_symlink() or not path.is_dir() or path.stat().st_uid != os.getuid():
        raise RuntimeError(f"unowned or linked directory: {path}")


def materialize_and_check(frozen):
    job = frozen["reference_job"]
    root = Path(job["root"])
    owned_directory(root.parent, create=True)
    owned_directory(root, create=True)
    payloads = root / "payloads"
    cases = frozen["cases"]
    if not payloads.exists():
        owned_directory(payloads, create=True)
        selection.selected_payloads({case["identity"] for case in cases}, payloads)
    owned_directory(payloads)
    if any(path.is_symlink() or path.stat().st_uid != os.getuid() for path in payloads.rglob("*")):
        raise RuntimeError("payload tree is linked or unowned")
    for case in cases:
        target = payloads / case["identity"]
        verify_pin({"path": str(target), "bytes": case["bytes"], "sha256": case["sha256"]})
    run_root = root / "runs"
    owned_directory(run_root, create=True)
    for row in job["requests"]:
        req = row["request"]
        cwd = Path(req["cwd"])
        if cwd.parent != run_root or req["env"].get("TMPDIR") != str(cwd):
            raise RuntimeError("working directory drift")
        owned_directory(cwd, create=True)
        if any(cwd.iterdir()):
            raise RuntimeError(f"working directory occupied: {cwd}")
        if req["argv"][-1] != str(payloads / next(c["identity"] for c in cases if c["case_id"] == row["case_id"])):
            raise RuntimeError("original argv payload path drift")
        run.validate_request(req)
    return root


def preflight():
    packet, frozen = packet_and_selection()
    job = frozen["reference_job"]
    for pin in frozen["source"].values():
        verify_pin(pin)
    for pin in (job["affinity_shim"], job["outer_supervisor"], *all_comparator_pins(job)):
        verify_pin(pin)
    for pin in frozen["implementation"]["runner_files"]:
        verify_pin(pin)
    verify_runtime_pins(packet)
    for name in ("selection", "score", "locations"):
        key = name + "_py_sha256"
        name += ".py"
        if digest(HERE / name) != frozen["implementation"][key]:
            raise RuntimeError(f"{name} drift")
    if hashlib.sha256((BENCH / "run.py").read_bytes() + (BENCH / "exec_solver.py").read_bytes()).hexdigest() != job["adapter_sha256"]:
        raise RuntimeError("adapter revision drift")
    root = materialize_and_check(frozen)
    if not shutil.which("runexec"):
        raise RuntimeError("runexec unavailable")
    env = {key: os.environ[key] for key in ("PATH", "HOME", "LANG", "LC_ALL", "TMPDIR",
                                           "XDG_RUNTIME_DIR", "DBUS_SESSION_BUS_ADDRESS") if key in os.environ}
    host = run.cgroup_preflight(CORES, env)
    version = subprocess.run(["runexec", "--version"], stdin=subprocess.DEVNULL,
                             capture_output=True, text=True, timeout=2, check=True).stdout.strip()
    if version != packet["runtime_pins"]["runexec_version"]:
        raise RuntimeError("BenchExec version drift")
    load = os.getloadavg()
    return {"packet": packet, "frozen": frozen, "root": root,
            "host": host, "runexec_version": version, "host_load": load,
            "effective_affinity": sorted(os.sched_getaffinity(0))}


def verify_runtime_pins(packet):
    runtime = packet["runtime_pins"]
    for key in ("python", "runexec", "taskset"):
        verify_pin(runtime[key])
    if (Path(sys.executable).resolve() != Path(runtime["python"]["path"]) or
            Path(shutil.which("runexec") or "").resolve() != Path(runtime["runexec"]["path"]) or
            Path(shutil.which("taskset") or "").resolve() != Path(runtime["taskset"]["path"])):
        raise RuntimeError("runtime executable path drift")
    if not hasattr(os, "pidfd_open") or not hasattr(signal, "pidfd_send_signal"):
        raise RuntimeError("pidfd ownership support unavailable")
    kernel = tuple(int(part) for part in os.uname().release.split(".")[:2])
    if kernel < (6, 9):
        raise RuntimeError("pidfd process-group signaling unavailable")


def verify_launch_pins(row, frozen, packet, packet_sha256):
    job = frozen["reference_job"]
    case = next(case for case in frozen["cases"] if case["case_id"] == row["case_id"])
    verify_pin({"path": row["request"]["argv"][-1], "bytes": case["bytes"],
                "sha256": case["sha256"]})
    for pin in comparator_pins(job["comparator_pins"][row["solver"]]):
        verify_pin(pin)
    verify_pin(job["affinity_shim"])
    for pin in frozen["implementation"]["runner_files"]:
        verify_pin(pin)
    verify_runtime_pins(packet)
    if (digest(__file__) != packet["driver_sha256"] or
            digest(selection.FROZEN) != SELECTION_SHA256 or digest(PACKET) != packet_sha256 or
            digest(HERE / "selection.py") != frozen["implementation"]["selection_py_sha256"] or
            hashlib.sha256((BENCH / "run.py").read_bytes() +
                            (BENCH / "exec_solver.py").read_bytes()).hexdigest() != job["adapter_sha256"]):
        raise RuntimeError("execution pin changed during batch")


def append_fsync(path, row):
    created = not path.exists()
    with path.open("a") as output:
        output.write(json.dumps(row, sort_keys=True) + "\n")
        output.flush()
        os.fsync(output.fileno())
    if created:
        fd = os.open(path.parent, os.O_RDONLY | os.O_DIRECTORY)
        try:
            os.fsync(fd)
        finally:
            os.close(fd)


def fsync_directory(path):
    fd = os.open(path, os.O_RDONLY | os.O_DIRECTORY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)


def durable_json(path, value):
    temporary = path.with_suffix(path.suffix + ".tmp")
    with temporary.open("x") as output:
        json.dump(value, output, indent=2, sort_keys=True)
        output.write("\n")
        output.flush()
        os.fsync(output.fileno())
    temporary.replace(path)
    fsync_directory(path.parent)


def sync_artifacts(job_dir, stdout_path, stderr_path):
    for path in (stdout_path, stderr_path, *job_dir.iterdir()):
        if path.is_file():
            with path.open("rb") as source:
                os.fsync(source.fileno())
    fsync_directory(job_dir)
    fsync_directory(stdout_path.parent)


def ledger_rows(path):
    if not path.exists():
        return []
    with path.open() as source:
        return [json.loads(line) for line in source if line.strip()]


def audit(frozen, root):
    rows = frozen["reference_job"]["requests"]
    ids = [row["request"]["run_id"] for row in rows]
    ledger = ledger_rows(root / "results" / "attempts.jsonl")
    start = root / "results" / "batch-start.json"
    if ledger and not start.is_file():
        raise RuntimeError("reservations without batch start")
    if start.is_file():
        header = locations.resolve_paths(json.loads(start.read_text()))
        if (header.get("selection_sha256") != SELECTION_SHA256 or
                header.get("packet_sha256") != digest(PACKET) or
                header.get("driver_sha256") != digest(__file__)):
            raise RuntimeError("batch pin contradiction")
    reserved = []
    finished = []
    for entry in ledger:
        if entry.get("state") == "reserved":
            if (len(finished) != len(reserved) or len(reserved) == len(ids) or
                    entry.get("run_id") != ids[len(reserved)] or
                    entry.get("ordinal") != len(reserved) + 1):
                raise RuntimeError("reservation order or identity contradiction")
            reserved.append(entry["run_id"])
        elif entry.get("state") == "finished":
            if (entry.get("run_id") not in reserved or entry["run_id"] in finished or
                    entry.get("ordinal") != len(finished) + 1):
                raise RuntimeError("finish without unique reservation")
            finished.append(entry["run_id"])
        else:
            raise RuntimeError("invalid ledger state")
    if finished != reserved[:len(finished)]:
        raise RuntimeError("finished entries not an ordered prefix")
    row_by_id = {row["request"]["run_id"]: row for row in rows}
    for run_id in finished:
        job_dir = root / "results" / run_id
        if (not (job_dir / "batch-observation.json").is_file() or
                any(not path.is_file() for path in artifact_paths(root, run_id).values())):
            raise RuntimeError(f"finished row missing artifacts: {run_id}")
        observation = locations.resolve_paths(json.loads((job_dir / "batch-observation.json").read_text()))
        result = locations.resolve_paths(json.loads((job_dir / "result.json").read_text()))
        affinity = locations.resolve_paths(json.loads((job_dir / "comparator-affinity.json").read_text()))
        if (not observation.get("valid_envelope") or not envelope_valid(
                row_by_id[run_id], root, frozen["reference_job"], observation, result, affinity) or
                observation.get("artifact_sha256") != artifact_hashes(root, run_id)):
            raise RuntimeError(f"finished row contradicts observation: {run_id}")
    for row in rows[:len(reserved)]:
        run_id = row["request"]["run_id"]
        request = root / "results" / "requests" / f"{run_id}.original.json"
        effective = root / "results" / "requests" / f"{run_id}.effective.json"
        if not request.is_file() or locations.resolve_paths(json.loads(request.read_text())) != row["request"]:
            raise RuntimeError(f"reserved original request contradiction: {run_id}")
        if not effective.is_file() or locations.resolve_paths(json.loads(effective.read_text())) != effective_request(
                row["request"], root, frozen["reference_job"]):
            raise RuntimeError(f"reserved effective request contradiction: {run_id}")
    for run_id in ids[len(reserved):]:
        if (root / "results" / run_id).exists():
            raise RuntimeError(f"unreserved output exists: {run_id}")
    return {"scheduled": ids, "finished": finished,
            "reserved_unfinished": reserved[len(finished):], "unstarted": ids[len(reserved):]}


def direct_children(pid):
    try:
        return [int(value) for value in Path(f"/proc/{pid}/task/{pid}/children").read_text().split()]
    except FileNotFoundError:
        return []


def scope_for(pid, marker):
    for child in direct_children(pid):
        scope, _ = run.owned_scope(child, marker)
        if scope is not None:
            return scope
    scope, _ = run.owned_scope(-1, marker)
    return scope


def owned_threads(scope):
    if scope is None or not scope.exists():
        return []
    return sorted({int(tid) for path in scope.rglob("cgroup.threads")
                   for tid in path.read_text().splitlines()})


def proc_identity(pid):
    try:
        raw = Path(f"/proc/{pid}/stat").read_text()
        fields = raw[raw.rfind(") ") + 2:].split()
        if int(raw.split(" (", 1)[0]) != pid or len(fields) < 20:
            return None
        return {"pid": pid, "parent_pid": int(fields[1]), "pgid": int(fields[2]),
                "session_id": int(fields[3]), "start_ticks": int(fields[19])}
    except (OSError, ValueError, IndexError):
        return None


def matching_runexec_child(pid, job_dir):
    try:
        argv = [os.fsdecode(value) for value in Path(f"/proc/{pid}/cmdline").read_bytes().split(b"\0") if value]
    except OSError:
        return False
    return ("--no-container" in argv and "--output" in argv and
            argv.index("--output") + 1 < len(argv) and
            argv[argv.index("--output") + 1] == str(job_dir / "tool.output"))


def capture_runexec(process, job_dir, current):
    if current is not None:
        return current
    marker = job_dir / "runner.identity"
    try:
        marked_pid = locations.resolve_paths(json.loads(marker.read_text()))["pid"]
    except (FileNotFoundError, ValueError, KeyError, TypeError):
        marked_pid = None
    for pid in direct_children(process.pid):
        if pid != marked_pid and not matching_runexec_child(pid, job_dir):
            continue
        before = proc_identity(pid)
        if (before is None or before["parent_pid"] != process.pid or
                before["pgid"] != pid or before["session_id"] != pid):
            continue
        try:
            pidfd = os.pidfd_open(pid)
        except ProcessLookupError:
            continue
        after = proc_identity(pid)
        if after != before or pid not in direct_children(process.pid):
            os.close(pidfd)
            continue
        return {**before, "pidfd": pidfd}
    return None


def capture_adapter(process):
    before = proc_identity(process.pid)
    if (before is None or before["parent_pid"] != os.getpid() or
            before["pgid"] != process.pid or before["session_id"] != process.pid):
        return None
    try:
        pidfd = os.pidfd_open(process.pid)
    except ProcessLookupError:
        return None
    if proc_identity(process.pid) != before:
        os.close(pidfd)
        return None
    return {**before, "pidfd": pidfd}


def owned_group_alive(identity):
    if identity is None:
        return None
    try:
        signal.pidfd_send_signal(identity["pidfd"], 0, None, PIDFD_SIGNAL_PROCESS_GROUP)
        return True
    except ProcessLookupError:
        return False


def signal_owned_group(identity, signum, errors):
    if identity is None:
        return
    try:
        signal.pidfd_send_signal(identity["pidfd"], signum, None, PIDFD_SIGNAL_PROCESS_GROUP)
    except ProcessLookupError:
        pass
    except OSError as exc:
        errors.append(f"owned group signal failed: {exc}")


def stop_owned(process, scope, runexec_identity=None, adapter_identity=None):
    started = time.monotonic()
    until = started + CLEANUP_SECONDS
    errors = []
    try:
        error = run.kill_owned_scope(scope)
    except OSError as exc:
        error = f"cgroup kill failed: {exc}"
    if error:
        errors.append(error)
    for sig in (signal.SIGTERM, signal.SIGKILL):
        if owned_group_alive(runexec_identity):
            signal_owned_group(runexec_identity, sig, errors)
        if owned_group_alive(adapter_identity):
            signal_owned_group(adapter_identity, sig, errors)
        if sig == signal.SIGTERM:
            grace = min(until, time.monotonic() + 0.25)
            while time.monotonic() < grace:
                if (process.poll() is not None and not owned_group_alive(adapter_identity) and
                        not owned_group_alive(runexec_identity)):
                    break
                time.sleep(min(POLL_SECONDS, max(0, grace - time.monotonic())))
    try:
        process.wait(timeout=max(0, until - time.monotonic()))
    except subprocess.TimeoutExpired:
        errors.append("adapter not reaped")
    state = run.cgroup_state(scope)
    child_group_alive = owned_group_alive(runexec_identity)
    adapter_group_alive = owned_group_alive(adapter_identity)
    failed = (process.poll() is None or adapter_group_alive is True or child_group_alive is True or
              (scope is None and runexec_identity is None) or state["populated"] is not False or
              bool(state["pids"]) or bool(errors) or scope is None or
              time.monotonic() > until)
    return {"cgroup_after_cleanup": state, "cleanup_errors": errors,
            "runexec_group_after_cleanup": child_group_alive,
            "adapter_group_after_cleanup": adapter_group_alive,
            "cleanup_elapsed_seconds": time.monotonic() - started, "cleanup_failed": failed}


def classify(result, observation):
    if observation["outer_interruption"] or observation["cleanup"]["cleanup_failed"]:
        return "stop"
    supervisor = result.get("supervisor", {})
    outcome = result.get("outcome", {})
    metrics = outcome.get("metrics", {})
    if (result.get("error") or supervisor.get("supervisor_error") or
            supervisor.get("cleanup_failed") or supervisor.get("supervisor_deadline_hit") or
            supervisor.get("interrupted") or supervisor.get("cleanup_intervened") or
            not outcome.get("accounting_valid") or not outcome.get("tool_output_header_valid") or
            not all(metrics.get(key, {}).get("available") for key in ("cpu", "wall", "peak_memory")) or
            outcome.get("execution_status") not in ("completed", "protocol_error", "timeout", "memout", "crash")):
        return "stop"
    if outcome["execution_status"] == "completed" and not outcome.get("valid_completed_run"):
        return "stop"
    return "continue"


def effective_request(req, root, job):
    marker = root / "results" / req["run_id"] / "comparator-affinity.json"
    return {**req, "argv": [sys.executable, job["affinity_shim"]["path"],
                             str(marker), ",".join(map(str, CORES)), *req["argv"]]}


def artifact_paths(root, run_id):
    job_dir = root / "results" / run_id
    return {
        "request": job_dir / "request.json",
        "runner_stdout": job_dir / "runner.stdout",
        "runner_stderr": job_dir / "runner.stderr",
        "tool_output": job_dir / "tool.output",
        "result": job_dir / "result.json",
        "affinity": job_dir / "comparator-affinity.json",
        "adapter_stdout": root / "results" / "adapter-stdout" / f"{run_id}.stdout",
        "adapter_stderr": root / "results" / "adapter-stdout" / f"{run_id}.stderr",
    }


def artifact_hashes(root, run_id):
    return {key: digest(path) for key, path in artifact_paths(root, run_id).items()}


def envelope_valid(row, root, job, observation, result, affinity):
    req = row["request"]
    run_id = req["run_id"]
    job_dir = root / "results" / run_id
    effective = effective_request(req, root, job)
    supervisor = result.get("supervisor", {})
    outcome = result.get("outcome", {})
    scope = observation.get("owned_cgroup")
    cleanup = observation.get("cleanup", {})
    if (observation.get("run_id") != run_id or observation.get("ordinal") != row["ordinal"] or
            observation.get("original_request") != req or
            observation.get("effective_request") != effective or
            observation.get("result_path") != str(job_dir / "result.json") or
            observation.get("outer_interruption") is not None or
            observation.get("adapter_returncode") != (0 if outcome.get("valid_completed_run") else 1) or
            not scope or cleanup.get("cleanup_failed") is not False or cleanup.get("cleanup_errors") or
            cleanup.get("cgroup_after_cleanup", {}).get("populated") is not False or
            cleanup["cgroup_after_cleanup"].get("pids") or
            cleanup["cgroup_after_cleanup"].get("path") != scope or
            cleanup.get("runexec_group_after_cleanup") is True or
            cleanup.get("adapter_group_after_cleanup") is True or
            not observation.get("affinity_ok") or
            result.get("run_id") != run_id or
            result.get("adapter_revision_sha256") != job["adapter_sha256"] or
            result.get("solver_argv") != effective["argv"] or result.get("solver_env") != effective["env"] or
            supervisor.get("owned_cgroup") != scope or
            supervisor.get("cgroup_identity_source") not in ("runexec", "solver shim") or
            supervisor.get("survivor_process_group") is not None or supervisor.get("cleanup_errors") or
            supervisor.get("cgroup_after_cleanup", {}).get("populated") is not False or
            supervisor["cgroup_after_cleanup"].get("pids") or
            supervisor["cgroup_after_cleanup"].get("path") != scope or
            affinity.get("expected_affinity") != CORES or affinity.get("observed_affinity") != CORES or
            affinity.get("comparator_argv") != req["argv"] or
            run.scope_from_membership(affinity.get("cgroup", "")) != Path(scope) or
            any(sample.get("affinity") != CORES for sample in observation.get("affinity_samples", [])) or
            classify(result, observation) != "continue"):
        return False
    try:
        if locations.resolve_paths(json.loads((job_dir / "request.json").read_text())) != effective:
            return False
        launch_argv = [sys.executable, str(BENCH / "exec_solver.py"), str(job_dir / "request.json")]
        parsed = run.parse_result((job_dir / "runner.stdout").read_bytes(),
                                  supervisor["runner_returncode"],
                                  (job_dir / "tool.output").read_bytes(), launch_argv)
        return parsed == outcome
    except (OSError, ValueError, KeyError, TypeError):
        return False


def execute_one(row, root, deadline, job, adapter_path=None):
    req = row["request"]
    run_id = req["run_id"]
    result_root = root / "results"
    job_dir = result_root / run_id
    if job_dir.exists() or any(entry.get("run_id") == run_id for entry in ledger_rows(result_root / "attempts.jsonl")):
        raise RuntimeError(f"spent run ID: {run_id}")
    marker = job_dir / "comparator-affinity.json"
    effective = effective_request(req, root, job)
    requests_dir = result_root / "requests"
    durable_json(requests_dir / f"{run_id}.original.json", req)
    durable_json(requests_dir / f"{run_id}.effective.json", effective)
    append_fsync(result_root / "attempts.jsonl", {"state": "reserved", "run_id": run_id,
                                              "ordinal": row["ordinal"], "monotonic": time.monotonic()})
    stdout_path = result_root / "adapter-stdout" / f"{run_id}.stdout"
    stderr_path = result_root / "adapter-stdout" / f"{run_id}.stderr"
    scope = None
    process = None
    interruption = None
    affinity_samples = []
    cleanup = None
    state = None
    runexec_identity = None
    adapter_identity = None
    started = None
    try:
        with stdout_path.open("wb") as stdout, stderr_path.open("wb") as stderr:
            started = time.monotonic()
            if deadline - started < MIN_START_SECONDS:
                raise BatchBudgetBeforeLaunch
            process = subprocess.Popen([sys.executable, str(adapter_path or BENCH / "run.py"),
                                        str(requests_dir / f"{run_id}.effective.json")],
                                       stdin=subprocess.DEVNULL, stdout=stdout, stderr=stderr,
                                       start_new_session=True)
            adapter_identity = capture_adapter(process)
            launch = None
            while process.poll() is None:
                runexec_identity = capture_runexec(process, job_dir, runexec_identity)
                candidate = scope_for(process.pid, job_dir / "tool.cgroup")
                if candidate is not None:
                    if scope is not None and candidate != scope:
                        interruption = "scope_changed"
                        break
                    scope = candidate
                    for tid in owned_threads(scope):
                        try:
                            affinity = sorted(os.sched_getaffinity(tid))
                            if affinity != CORES:
                                interruption = "invalid_affinity"
                                break
                            if len(affinity_samples) < 32:
                                affinity_samples.append({"tid": tid, "affinity": affinity})
                        except ProcessLookupError:
                            pass
                if interruption:
                    break
                identity = job_dir / "runner.identity"
                if launch is None and identity.exists():
                    launch = locations.resolve_paths(json.loads(identity.read_text()))["launched_monotonic"]
                now = time.monotonic()
                if now >= deadline - CLEANUP_SECONDS:
                    interruption = "batch_deadline"
                elif launch is None and now - started >= STARTUP_SECONDS:
                    interruption = "startup_deadline"
                elif now - started >= OUTER_SECONDS:
                    interruption = "outer_deadline"
                if interruption:
                    break
                time.sleep(POLL_SECONDS)
            runexec_identity = capture_runexec(process, job_dir, runexec_identity)
            if scope is None:
                scope = scope_for(process.pid, job_dir / "tool.cgroup")
            if not interruption and time.monotonic() - started >= OUTER_SECONDS:
                interruption = "outer_deadline"
            state = run.cgroup_state(scope)
            if (interruption or process.poll() is None or state["populated"] is not False or
                    owned_group_alive(runexec_identity) or owned_group_alive(adapter_identity)):
                cleanup = stop_owned(process, scope, runexec_identity, adapter_identity)
            else:
                cleanup = {"cgroup_after_cleanup": state, "cleanup_errors": [],
                           "runexec_group_after_cleanup": owned_group_alive(runexec_identity),
                           "adapter_group_after_cleanup": owned_group_alive(adapter_identity),
                           "cleanup_elapsed_seconds": 0.0, "cleanup_failed": scope is None}
    except BatchBudgetBeforeLaunch:
        interruption = "batch_budget_before_launch"
    except BaseException as exc:
        interruption = f"driver_error:{type(exc).__name__}:{exc}"
        if process is not None and cleanup is None:
            capture_error = None
            try:
                runexec_identity = capture_runexec(process, job_dir, runexec_identity)
            except BaseException as capture_exc:
                capture_error = f"identity capture failed: {type(capture_exc).__name__}: {capture_exc}"
            try:
                cleanup = stop_owned(process, scope, runexec_identity, adapter_identity)
            except BaseException as cleanup_exc:
                cleanup = {"cgroup_after_cleanup": run.cgroup_state(scope),
                           "cleanup_errors": [f"{type(cleanup_exc).__name__}: {cleanup_exc}"],
                           "runexec_group_after_cleanup": owned_group_alive(runexec_identity),
                           "adapter_group_after_cleanup": owned_group_alive(adapter_identity),
                           "cleanup_elapsed_seconds": None, "cleanup_failed": True}
            if capture_error:
                cleanup["cleanup_errors"].append(capture_error)
                cleanup["cleanup_failed"] = True
    if cleanup is None:
        cleanup = {"cgroup_after_cleanup": run.cgroup_state(scope), "cleanup_errors": ["no process"],
                   "runexec_group_after_cleanup": owned_group_alive(runexec_identity),
                   "adapter_group_after_cleanup": owned_group_alive(adapter_identity),
                   "cleanup_elapsed_seconds": 0.0, "cleanup_failed": True}
    result_path = job_dir / "result.json"
    result = locations.resolve_paths(json.loads(result_path.read_text())) if result_path.is_file() else {}
    affinity_path = marker
    affinity = locations.resolve_paths(json.loads(affinity_path.read_text())) if affinity_path.is_file() else None
    affinity_ok = (affinity is not None and affinity.get("expected_affinity") == CORES and
                   affinity.get("observed_affinity") == CORES and
                   affinity.get("comparator_argv") == req["argv"] and
                   run.scope_from_membership(affinity.get("cgroup", "")) == scope)
    observation = {"run_id": run_id, "ordinal": row["ordinal"],
                   "original_request": req, "effective_request": effective,
                   "adapter_returncode": process.returncode if process else None,
                   "outer_interruption": interruption, "owned_cgroup": str(scope) if scope else None,
                   "runexec_identity": ({key: value for key, value in runexec_identity.items()
                                         if key != "pidfd"} if runexec_identity else None),
                   "cleanup": cleanup, "affinity_ok": affinity_ok,
                   "affinity_samples": affinity_samples,
                   "cgroup_pre_cleanup": state if process else None,
                   "result_path": str(result_path) if result else None}
    try:
        observation["valid_envelope"] = envelope_valid(row, root, job, observation, result, affinity or {})
    except (OSError, ValueError, KeyError, TypeError):
        observation["valid_envelope"] = False
    if observation["valid_envelope"]:
        observation["artifact_sha256"] = artifact_hashes(root, run_id)
    job_dir.mkdir(mode=0o700, exist_ok=True)
    durable_json(job_dir / "batch-observation.json", observation)
    sync_artifacts(job_dir, stdout_path, stderr_path)
    if observation["valid_envelope"]:
        append_fsync(result_root / "attempts.jsonl", {"state": "finished", "run_id": run_id,
                                                  "ordinal": row["ordinal"], "monotonic": time.monotonic()})
    if runexec_identity is not None:
        os.close(runexec_identity["pidfd"])
    if adapter_identity is not None:
        os.close(adapter_identity["pidfd"])
    return observation


def execute(preflight_result):
    frozen = preflight_result["frozen"]
    root = preflight_result["root"]
    result_root = root / "results"
    if result_root.exists():
        raise RuntimeError("existing results or spent reservations; audit before any continuation")
    result_root.mkdir(mode=0o700)
    for name in ("requests", "adapter-stdout"):
        (result_root / name).mkdir(mode=0o700)
    durable_json(result_root / "batch-start.json", {
        "selection_sha256": SELECTION_SHA256, "packet_sha256": digest(PACKET),
        "driver_sha256": digest(__file__), "host": preflight_result["host"],
        "host_load": preflight_result["host_load"],
        "effective_affinity": preflight_result["effective_affinity"],
        "runexec_version": preflight_result["runexec_version"], "started_at": run.utc_now()})
    deadline = time.monotonic() + BATCH_SECONDS
    reason = "complete"
    try:
        for row in frozen["reference_job"]["requests"]:
            if deadline - time.monotonic() < MIN_START_SECONDS:
                reason = "batch_budget"
                break
            verify_launch_pins(row, frozen, preflight_result["packet"],
                               locations.resolve_paths(json.loads((result_root / "batch-start.json").read_text()))["packet_sha256"])
            if deadline - time.monotonic() < MIN_START_SECONDS:
                reason = "batch_budget"
                break
            observation = execute_one(row, root, deadline, frozen["reference_job"])
            if not observation["valid_envelope"]:
                reason = ("batch_budget" if observation["outer_interruption"] == "batch_budget_before_launch"
                          else "invalid_or_unfinished")
                break
    except BaseException as exc:
        reason = f"driver_exception:{type(exc).__name__}:{exc}"
    summary = audit(frozen, root)
    summary["reason"] = reason
    summary["elapsed_seconds"] = time.monotonic() - (deadline - BATCH_SECONDS)
    if summary["elapsed_seconds"] > BATCH_SECONDS:
        summary["reason"] = "batch_budget_exceeded"
    durable_json(result_root / "batch-summary.json", summary)
    return summary


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("action", choices=("preflight", "execute", "audit"))
    args = parser.parse_args()
    if args.action == "audit":
        _, frozen = packet_and_selection(reconstruct=False)
        result = audit(frozen, Path(frozen["reference_job"]["root"]))
    else:
        ready = preflight()
        result = ({"state": "preflight_passed_no_launch", "requests": EXPECTED_REQUESTS,
                   "host": ready["host"]} if args.action == "preflight" else execute(ready))
    print(json.dumps(result, sort_keys=True))
    return 1 if args.action == "execute" and result["reason"] not in ("complete", "batch_budget") else 0


if __name__ == "__main__":
    sys.exit(main())
