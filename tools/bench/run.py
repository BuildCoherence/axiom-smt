#!/usr/bin/env python3
"""Execute one solver command through BenchExec runexec."""

import argparse
from functools import lru_cache
import hashlib
import json
import os
from pathlib import Path
import re
import shlex
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time
from datetime import datetime, timezone
from decimal import Decimal, InvalidOperation


RUN_ID = re.compile(r"[A-Za-z0-9][A-Za-z0-9._-]*\Z")
FIELD = re.compile(r"([a-z][a-z0-9-]*)=(.*)\Z")
NUMBER = re.compile(r"(?:0|[1-9][0-9]*)(?:\.[0-9]+)?\Z")
SMT_ERROR = re.compile(r'\(error "(?:[^"]|"")*"\)\Z')
LOGICAL_STATUSES = {"sat", "unsat", "unknown"}
OUTPUT_SEPARATOR = b"\n\n\n" + b"-" * 80 + b"\n\n\n"
DEFAULT_SUPERVISOR_MARGIN_SECONDS = 5
DEFAULT_CLEANUP_SECONDS = 2
MAX_SYNTHETIC_PROBES = 12
CGROUP_ROOT = Path("/sys/fs/cgroup")
BENCH_SCOPE = re.compile(r"benchexec_[A-Za-z0-9_-]+\.scope\Z")
CGROUP_SAMPLE_SECONDS = 0.02
MIN_TARGET_MEMORY_BYTES = 30000000000
LAUNCHES = ("shim", "direct")
RUNEXEC_SESSION_KEYS = ("XDG_RUNTIME_DIR", "DBUS_SESSION_BUS_ADDRESS")
LOGIC_HEADER_BYTES = 1 << 20
LOGIC_PROBE_SECONDS = 2
UNSUPPORTED_LOGIC = re.compile(r"UnsupportedLogic|unsupported[ -]logic", re.I)


class SupervisorInterrupted(Exception):
    def __init__(self, signum):
        self.signum = signum


def utc_now():
    return datetime.now(timezone.utc).isoformat()


def write_json(path, value):
    temporary = path.with_suffix(path.suffix + ".tmp")
    temporary.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")
    temporary.replace(path)


def synthetic_attempts(output_dir):
    identities = {child.name for child in output_dir.iterdir()
                  if child.is_dir() and (child / "probe-ledger.json").exists()}
    reservation_dir = output_dir / ".probe-attempts"
    if reservation_dir.exists():
        identities.update(path.stem for path in reservation_dir.glob("*.json"))
    return identities


def metric(fields, name, unit, errors):
    raw = fields.get(name)
    result = {"value": None, "unit": unit, "available": False, "raw": raw}
    if raw is None:
        errors.append(f"missing {name}")
        return result
    if not raw.endswith(unit) or not NUMBER.fullmatch(raw[: -len(unit)]) or (unit == "B" and "." in raw):
        errors.append(f"invalid {name}")
        return result
    try:
        value = Decimal(raw[: -len(unit)])
    except InvalidOperation:
        errors.append(f"invalid {name}")
        return result
    result["value"] = int(value) if unit == "B" else float(value)
    result["available"] = True
    return result


def parse_result(runner_stdout, runner_returncode, tool_output, argv):
    errors = []
    accounting_errors = []
    fields = {}
    for line in runner_stdout.decode("utf-8", "replace").splitlines():
        match = FIELD.fullmatch(line)
        if match:
            key, value = match.groups()
            if key in fields:
                accounting_errors.append(f"duplicate {key}")
            fields[key] = value
        elif line.strip():
            accounting_errors.append("malformed runner output")

    metrics = {
        "cpu": metric(fields, "cputime", "s", accounting_errors),
        "wall": metric(fields, "walltime", "s", accounting_errors),
        "peak_memory": metric(fields, "memory", "B", accounting_errors),
    }
    returnvalue = fields.get("returnvalue")
    exitsignal = fields.get("exitsignal")
    if returnvalue is not None and not re.fullmatch(r"[0-9]+", returnvalue):
        accounting_errors.append("invalid returnvalue")
    if exitsignal is not None and not re.fullmatch(r"[1-9][0-9]*", exitsignal):
        accounting_errors.append("invalid exitsignal")
    if returnvalue is not None and exitsignal is not None:
        accounting_errors.append("both returnvalue and exitsignal")
    if returnvalue is None and exitsignal is None:
        accounting_errors.append("missing tool exit status")
    errors.extend(accounting_errors)

    prefix = shlex.join(argv).encode() + OUTPUT_SEPARATOR
    header_valid = tool_output is not None and tool_output.startswith(prefix)
    response_kind = None
    if not header_valid:
        errors.append("missing or invalid tool output header")
        logical = None
    else:
        body = tool_output[len(prefix) :].decode("utf-8", "replace")
        lines = [line.strip() for line in body.splitlines() if line.strip()]
        logical = lines[0] if len(lines) == 1 and lines[0] in LOGICAL_STATUSES else None
        if logical is not None:
            response_kind = "status"
        elif lines and all(line in LOGICAL_STATUSES or line == "unsupported" or
                           SMT_ERROR.fullmatch(line) for line in lines):
            if all(line == "unsupported" for line in lines):
                response_kind = "unsupported"
            elif all(SMT_ERROR.fullmatch(line) for line in lines):
                response_kind = "error"
            else:
                response_kind = "mixed"
        else:
            response_kind = "malformed"
        if logical is None and response_kind != "unsupported":
            errors.append("malformed or contradictory solver answer")

    reason = fields.get("terminationreason")
    if reason in ("walltime", "cputime", "softtimelimit"):
        execution = "timeout"
    elif reason == "memory":
        execution = "memout"
    elif reason is not None:
        execution = "crash"
    elif runner_returncode != 0 or exitsignal is not None:
        execution = "crash"
    elif (response_kind == "unsupported" and not accounting_errors and returnvalue in ("0", "1")):
        execution = "unsupported"
    elif response_kind in ("unsupported", "error", "mixed") and not accounting_errors:
        execution = "protocol_error"
    elif returnvalue is not None and returnvalue != "0":
        execution = "crash"
    elif errors:
        execution = "protocol_error"
    else:
        execution = "completed"
    if runner_returncode != 0 and execution == "completed":
        execution = "crash"
    valid = execution == "completed" and logical is not None and not errors
    if execution == "completed" and not valid:
        execution = "protocol_error"
    return {
        "execution_status": execution,
        "logical_result": logical,
        "valid_completed_run": valid,
        "termination_reason": reason,
        "tool_returnvalue": int(returnvalue) if returnvalue and returnvalue.isdigit() else None,
        "tool_exitsignal": int(exitsignal) if exitsignal and exitsignal.isdigit() else None,
        "runner_returncode": runner_returncode,
        "metrics": metrics,
        "runner_fields": fields,
        "accounting_valid": not accounting_errors,
        "tool_output_header_valid": header_valid,
        "solver_response_kind": response_kind,
        "parse_errors": errors,
    }


@lru_cache(maxsize=64)
def _binary_digest(path, identity):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


@lru_cache(maxsize=256)
def _logic_probe(binary, binary_sha256, logic):
    payload = f"(set-logic {logic})(check-sat)(exit)\n"
    with tempfile.TemporaryDirectory(prefix="axiom-logic-probe-") as directory:
        env = {"PATH": os.environ.get("PATH", ""), "LANG": "C", "LC_ALL": "C",
               "HOME": directory, "TMPDIR": directory}
        started = time.monotonic()
        try:
            child = subprocess.run([binary], input=payload, capture_output=True, text=True,
                                   cwd=directory, env=env, timeout=LOGIC_PROBE_SECONDS)
        except (OSError, subprocess.SubprocessError) as error:
            return {"binary_sha256": binary_sha256, "logic": logic, "confirmed": False,
                    "error": str(error)}
    return {"binary_sha256": binary_sha256, "logic": logic, "argv": [binary], "stdin": payload,
            "stdout": child.stdout, "stderr": child.stderr, "returncode": child.returncode,
            "wall_seconds": time.monotonic() - started,
            "confirmed": child.returncode in (0, 1)
            and bool(UNSUPPORTED_LOGIC.search(child.stdout + child.stderr))}


def classify_refusal(request, outcome):
    """Confirm an ambiguous clean SMT error using a bounded native logic probe outside timed accounting."""
    if (outcome.get("execution_status") != "protocol_error" or outcome.get("solver_response_kind") != "error"
            or outcome.get("runner_returncode") != 0 or outcome.get("tool_returnvalue") not in (0, 1)
            or outcome.get("tool_exitsignal") is not None or outcome.get("termination_reason") is not None
            or not outcome.get("accounting_valid") or not outcome.get("tool_output_header_valid")):
        return outcome
    try:
        import admission_source

        source = Path(request["argv"][-1])
        with source.open("rb") as stream:
            header = stream.read(LOGIC_HEADER_BYTES)
        scan = admission_source.scan_source(header, LOGIC_HEADER_BYTES)
        values = admission_source.declared_value(scan, b"set-logic")
        if len(values) != 1 or re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", values[0]) is None:
            return outcome
        binary = request["argv"][0]
        stat = Path(binary).stat()
        identity = (stat.st_dev, stat.st_ino, stat.st_size, stat.st_mtime_ns)
        probe = _logic_probe(binary, _binary_digest(binary, identity), values[0])
    except (OSError, ValueError, KeyError):
        return outcome
    result = {**outcome, "unsupported_logic_probe": probe}
    if probe["confirmed"]:
        result["execution_status"] = "unsupported"
    return result


def cgroup_preflight(physical_cores, runner_env):
    location = Path("/proc/self/cgroup").read_text().splitlines()
    entries = [line.split("::", 1)[1] for line in location if line.startswith("0::")]
    if len(entries) != 1:
        raise RuntimeError("cgroup v2 membership unavailable")
    path = CGROUP_ROOT / entries[0].lstrip("/")
    controllers = set((path / "cgroup.controllers").read_text().split())
    if not {"cpu", "memory"} <= controllers:
        raise RuntimeError("CPU/memory cgroup controllers unavailable")
    subtree = set((path / "cgroup.subtree_control").read_text().split())
    if not runner_env.get("XDG_RUNTIME_DIR") or not runner_env.get("DBUS_SESSION_BUS_ADDRESS"):
        raise RuntimeError("CPU/memory delegation requires a reachable user systemd bus")
    systemctl = shutil.which("systemctl")
    if not systemctl:
        raise RuntimeError("systemctl unavailable for user bus preflight")
    probe = subprocess.run([systemctl, "--user", "show", "--property=ControlGroup", "--value"],
                           env=runner_env, stdin=subprocess.DEVNULL, capture_output=True, timeout=2)
    if probe.returncode != 0 or not probe.stdout.strip():
        raise RuntimeError("user systemd bus unavailable for BenchExec cgroup scope")
    effective_affinity = os.sched_getaffinity(0)
    sibling_groups = check_physical_cores(physical_cores, effective_affinity)
    host_memory = os.sysconf("SC_PHYS_PAGES") * os.sysconf("SC_PAGE_SIZE")
    if host_memory < MIN_TARGET_MEMORY_BYTES:
        raise RuntimeError("host physical memory below 30 GB")
    if "cpuset" in controllers:
        effective = parse_cpu_list((path / "cpuset.cpus.effective").read_text().strip())
        if not set(physical_cores) <= effective:
            raise RuntimeError("requested CPUs outside delegated cpuset")
        affinity = "requested via BenchExec cpuset; enforcement unverified"
    else:
        affinity = "requested via inherited sched_setaffinity; enforcement unverified"
    parent_limits = []
    ancestor = path
    while ancestor == CGROUP_ROOT or CGROUP_ROOT in ancestor.parents:
        memory_file = ancestor / "memory.max"
        cpu_file = ancestor / "cpu.max"
        memory_max = memory_file.read_text().strip() if ancestor != CGROUP_ROOT else "max"
        cpu_max = cpu_file.read_text().strip() if ancestor != CGROUP_ROOT else "max 100000"
        if memory_max != "max" and int(memory_max) < MIN_TARGET_MEMORY_BYTES:
            raise RuntimeError(f"parent memory.max below 30 GB: {ancestor}")
        quota, period = cpu_max.split()
        if quota != "max" and int(quota) < len(physical_cores) * int(period):
            raise RuntimeError(f"parent cpu.max below requested physical-core count: {ancestor}")
        parent_limits.append({"path": str(ancestor), "memory_max": memory_max, "cpu_max": cpu_max})
        if ancestor == CGROUP_ROOT:
            break
        ancestor = ancestor.parent
    return {"cgroup_path": str(path), "controllers": sorted(controllers),
            "subtree_controllers": sorted(subtree), "delegation": "BenchExec user systemd scope",
            "physical_cores_requested": physical_cores,
            "thread_siblings": [sorted(group) for group in sibling_groups],
            "effective_affinity": sorted(effective_affinity), "host_memory_bytes": host_memory,
            "parent_limits": parent_limits, "affinity": affinity}


def check_physical_cores(physical_cores, allowed):
    sibling_groups = []
    for core in physical_cores:
        if core not in allowed:
            raise RuntimeError(f"CPU {core} is outside effective affinity")
        sibling_file = Path(f"/sys/devices/system/cpu/cpu{core}/topology/thread_siblings_list")
        siblings = parse_cpu_list(sibling_file.read_text().strip())
        if any(core in group for group in sibling_groups):
            raise RuntimeError("requested logical CPUs include siblings of one physical core")
        sibling_groups.append(siblings)
    return sibling_groups


def parse_cpu_list(value):
    result = set()
    for part in value.split(","):
        if not part:
            continue
        bounds = part.split("-")
        if len(bounds) == 1:
            result.add(int(bounds[0]))
        elif len(bounds) == 2:
            result.update(range(int(bounds[0]), int(bounds[1]) + 1))
        else:
            raise ValueError("invalid CPU list")
    return result


def validate_request(request):
    run_id = request.get("run_id")
    if not isinstance(run_id, str) or not RUN_ID.fullmatch(run_id) or run_id in (".", ".."):
        raise ValueError("run_id must be a safe opaque path component")
    argv = request.get("argv")
    if not isinstance(argv, list) or not argv or any(not isinstance(v, str) or not v or "\x00" in v for v in argv):
        raise ValueError("argv must be a nonempty string array")
    if not Path(argv[0]).is_absolute():
        raise ValueError("argv[0] must be an absolute executable path")
    cwd = Path(request.get("cwd", ""))
    if not cwd.is_absolute() or not cwd.is_dir():
        raise ValueError("cwd must be an existing absolute directory")
    output_dir = Path(request.get("output_dir", ""))
    if not output_dir.is_absolute():
        raise ValueError("output_dir must be absolute")
    env = request.get("env")
    if not isinstance(env, dict) or any(not isinstance(k, str) or not k or "=" in k or "\x00" in k
                                        or not isinstance(v, str) or "\x00" in v for k, v in env.items()):
        raise ValueError("env must be a string map")
    cores = request.get("physical_cores")
    if not isinstance(cores, list) or not cores or any(type(c) is not int or c < 0 for c in cores) or len(set(cores)) != len(cores):
        raise ValueError("physical_cores must be a unique nonempty CPU ID array")
    for key in ("cpu_seconds", "wall_seconds", "memory_bytes"):
        value = request.get(key)
        if type(value) is not int or value <= 0:
            raise ValueError(f"{key} must be a positive integer")
    for key in ("supervisor_deadline_seconds", "cleanup_seconds"):
        if key in request and (type(request[key]) is not int or request[key] <= 0):
            raise ValueError(f"{key} must be a positive integer")
    if request.get("cleanup_seconds", DEFAULT_CLEANUP_SECONDS) > DEFAULT_CLEANUP_SECONDS:
        raise ValueError("cleanup_seconds exceeds the two-second cleanup envelope")
    if request.get("launch", "shim") not in LAUNCHES:
        raise ValueError("launch must be shim or direct")
    if request.get("probe_label") is not None and request["probe_label"] not in (
            "nominal", "stdin_closed", "affinity_tree", "root_exit_tree", "cpu_tree",
            "wall_tree", "memory_baseline", "memory_tree", "crash", "malformed"):
        raise ValueError("unknown probe_label")
    return output_dir


def group_alive(pgid):
    try:
        os.killpg(pgid, 0)
        return True
    except ProcessLookupError:
        return False


def scope_from_membership(membership):
    entries = [line.split("::", 1)[1] for line in membership.splitlines() if line.startswith("0::")]
    if len(entries) != 1:
        return None
    member = Path(entries[0])
    if not member.is_absolute() or ".." in member.parts:
        return None
    scopes = [part for part in member.parts if BENCH_SCOPE.fullmatch(part)]
    if len(scopes) != 1 or f"user-{os.getuid()}.slice" not in member.parts:
        return None
    scope_index = member.parts.index(scopes[0])
    scope = CGROUP_ROOT.joinpath(*member.parts[1:scope_index + 1])
    return scope


def owned_scope(process_pid, marker):
    try:
        membership = Path(f"/proc/{process_pid}/cgroup").read_text()
        scope = scope_from_membership(membership)
        if scope is not None:
            return scope, "runexec"
    except FileNotFoundError:
        pass
    try:
        marker_value = json.loads(marker.read_text())
        if type(marker_value.get("pid")) is not int:
            return None, None
        scope = scope_from_membership(marker_value["membership"])
        if scope is not None:
            return scope, "solver shim"
    except (FileNotFoundError, ValueError, KeyError, TypeError):
        pass
    return None, None


def cgroup_state(scope):
    if scope is None:
        return {"path": None, "present": None, "populated": None, "pids": []}

    def presence():
        try:
            scope.stat()
        except (FileNotFoundError, NotADirectoryError):
            return False
        except OSError:
            return None
        return True

    def population():
        lines = [line.split() for line in (scope / "cgroup.events").read_text().splitlines()]
        if any(len(line) != 2 for line in lines):
            raise ValueError("malformed cgroup.events")
        events = dict(lines)
        if len(events) != len(lines) or events.get("populated") not in ("0", "1"):
            raise ValueError("missing or malformed cgroup.events populated value")
        return events["populated"] == "1"

    path = str(scope)
    try:
        populated = population()
    except (OSError, ValueError) as exc:
        present = presence()
        if present is False:
            return {"path": path, "present": False, "populated": False, "pids": []}
        return {"path": path, "present": present, "populated": None, "pids": [], "error": str(exc)}
    if not populated:
        return {"path": path, "present": True, "populated": False, "pids": []}
    try:
        pids = sorted({int(pid) for tasks in scope.rglob("cgroup.procs")
                       for pid in tasks.read_text().splitlines()})
        return {"path": path, "present": True, "populated": True, "pids": pids}
    except (OSError, ValueError) as exc:
        present = presence()
        if present is False:
            return {"path": path, "present": False, "populated": False, "pids": []}
        if present:
            try:
                if population() is False:
                    return {"path": path, "present": True, "populated": False, "pids": []}
            except (OSError, ValueError):
                pass
        return {"path": path, "present": present, "populated": None, "pids": [], "error": str(exc)}


def kill_owned_scope(scope):
    if scope is None:
        return "owned cgroup not identified"
    try:
        (scope / "cgroup.kill").write_text("1\n")
        return None
    except FileNotFoundError:
        return None if not scope.exists() else "cgroup.kill unavailable"
    except OSError as exc:
        return f"cgroup.kill failed: {exc}"


def supervise(command, env, deadline, cleanup_seconds, job_dir):
    started = utc_now()
    previous_handlers = {}
    phase = "launch"
    received_signal = None

    def on_interrupt(signum, _frame):
        nonlocal received_signal
        received_signal = signum
        if phase == "run":
            raise SupervisorInterrupted(signum)

    if threading.current_thread() is threading.main_thread():
        for signum in (signal.SIGINT, signal.SIGTERM, signal.SIGQUIT):
            previous_handlers[signum] = signal.signal(signum, on_interrupt)

    timed_out = False
    interrupted = None
    cleanup_intervened = False
    cleanup_errors = []
    supervisor_error = None
    stdout = b""
    stderr = b""
    scope = None
    scope_source = None
    process = None
    marker = job_dir / "tool.cgroup"
    try:
        process = subprocess.Popen(command, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                                   stderr=subprocess.PIPE, env=env, start_new_session=True)
        pgid = process.pid
        phase = "run"
        try:
            write_json(job_dir / "runner.identity", {"pid": pgid, "launched_monotonic": time.monotonic()})
            if received_signal is not None:
                raise SupervisorInterrupted(received_signal)
            run_until = time.monotonic() + deadline
            while True:
                discovered, source = owned_scope(process.pid, marker)
                if discovered is not None:
                    if scope is not None and discovered != scope:
                        raise RuntimeError("runexec and solver shim report different owned scopes")
                    scope, scope_source = discovered, source
                remaining = run_until - time.monotonic()
                if remaining <= 0:
                    raise subprocess.TimeoutExpired(command, deadline)
                try:
                    stdout, stderr = process.communicate(timeout=min(CGROUP_SAMPLE_SECONDS, remaining))
                    break
                except subprocess.TimeoutExpired as partial:
                    stdout = partial.stdout or stdout
                    stderr = partial.stderr or stderr
        except (KeyboardInterrupt, Exception) as execution_error:
            phase = "cleanup"
            timed_out = isinstance(execution_error, subprocess.TimeoutExpired)
            if isinstance(execution_error, SupervisorInterrupted):
                interrupted = signal.Signals(execution_error.signum).name
            elif isinstance(execution_error, KeyboardInterrupt):
                interrupted = "KeyboardInterrupt"
            elif not timed_out:
                supervisor_error = f"{type(execution_error).__name__}: {execution_error}"
            stdout = getattr(execution_error, "stdout", None) or stdout
            stderr = getattr(execution_error, "stderr", None) or stderr
        phase = "cleanup"
        try:
            discovered, source = owned_scope(process.pid, marker)
            if discovered is not None:
                if scope is not None and discovered != scope:
                    supervisor_error = "runexec and solver shim report different owned scopes"
                else:
                    scope, scope_source = discovered, source
        except Exception as exc:
            supervisor_error = f"cgroup identity error: {exc}"
        state_before = cgroup_state(scope)
        cleanup_intervened = (bool(state_before["populated"]) or group_alive(pgid)) and not (
            timed_out or interrupted or received_signal or supervisor_error)
        cleanup_until = time.monotonic() + cleanup_seconds
        if timed_out or interrupted or supervisor_error or cleanup_intervened:
            error = kill_owned_scope(scope)
            if error:
                cleanup_errors.append(error)
            try:
                os.killpg(pgid, signal.SIGTERM)
            except OSError as exc:
                if not isinstance(exc, ProcessLookupError):
                    cleanup_errors.append(f"SIGTERM failed: {exc}")
            try:
                stdout, stderr = process.communicate(timeout=max(0, min(0.25, cleanup_until - time.monotonic())))
            except subprocess.TimeoutExpired as term_error:
                stdout = term_error.stdout or stdout
                stderr = term_error.stderr or stderr
                try:
                    os.killpg(pgid, signal.SIGKILL)
                except OSError as exc:
                    if not isinstance(exc, ProcessLookupError):
                        cleanup_errors.append(f"SIGKILL failed: {exc}")
                try:
                    stdout, stderr = process.communicate(timeout=max(0, cleanup_until - time.monotonic()))
                except subprocess.TimeoutExpired as kill_error:
                    stdout = kill_error.stdout or stdout
                    stderr = (kill_error.stderr or stderr) + b"\nsupervisor could not reap runexec\n"
                except Exception as exc:
                    cleanup_errors.append(f"reap after SIGKILL failed: {exc}")
            except Exception as exc:
                cleanup_errors.append(f"reap failed: {exc}")
            while time.monotonic() < cleanup_until:
                if not group_alive(pgid) and cgroup_state(scope)["populated"] is False:
                    break
                time.sleep(min(0.02, max(0, cleanup_until - time.monotonic())))
        state_after = cgroup_state(scope)
        # A scope that systemd is removing can still stat as present while its files fail with ENODEV.
        # Re-read within the cleanup envelope; a state still unknown when it ends remains a failed cleanup.
        while scope is not None and state_after["populated"] is None and time.monotonic() < cleanup_until:
            time.sleep(min(CGROUP_SAMPLE_SECONDS, max(0, cleanup_until - time.monotonic())))
            state_after = cgroup_state(scope)
        group_survived = group_alive(pgid)
        cleanup_failed = (group_survived or process.poll() is None or
                          state_after["populated"] is not False or bool(state_after["pids"]) or
                          bool(cleanup_errors) or scope is None)
        (job_dir / "runner.stdout").write_bytes(stdout)
        (job_dir / "runner.stderr").write_bytes(stderr)
        return {"started_at": started, "ended_at": utc_now(), "runexec_pid": process.pid,
                "process_group_id": pgid, "supervisor_deadline_hit": timed_out,
                "interrupted": interrupted or (signal.Signals(received_signal).name if received_signal else None),
                "cleanup_intervened": cleanup_intervened,
                "cleanup_failed": cleanup_failed,
                "survivor_process_group": pgid if group_survived else None,
                "runner_returncode": process.returncode, "owned_cgroup": str(scope) if scope else None,
                "cgroup_identity_source": scope_source, "cgroup_before_cleanup": state_before,
                "cgroup_after_cleanup": state_after, "cleanup_errors": cleanup_errors,
                "supervisor_error": supervisor_error}
    finally:
        for signum, handler in previous_handlers.items():
            signal.signal(signum, handler)


def run_job(request):
    output_dir = validate_request(request)
    output_dir.mkdir(parents=True, exist_ok=True)
    if (output_dir / ".cleanup-failed").exists():
        raise RuntimeError("previous cleanup failed; new jobs prohibited")
    if request.get("probe_label"):
        if len(synthetic_attempts(output_dir) | {request["run_id"]}) > MAX_SYNTHETIC_PROBES:
            raise RuntimeError("synthetic invocation cap reached")
        if (request["wall_seconds"] > 3 or request["memory_bytes"] > 256000000
                or request.get("supervisor_deadline_seconds") != 3):
            raise ValueError("synthetic probe exceeds bounds")
    job_dir = output_dir / request["run_id"]
    job_dir.mkdir(mode=0o700)
    write_json(job_dir / "request.json", request)
    shim = Path(__file__).with_name("exec_solver.py")
    revision = hashlib.sha256(Path(__file__).read_bytes() + shim.read_bytes()).hexdigest()
    record = {"run_id": request["run_id"], "adapter_revision_sha256": revision,
              "created_at": utc_now(), "probe_label": request.get("probe_label")}
    record["raw_artifacts"] = {"runner_stdout": "runner.stdout", "runner_stderr": "runner.stderr",
                               "tool_stdout_stderr_combined": "tool.output"}
    if request.get("probe_label"):
        write_json(job_dir / "probe-ledger.json", {"label": request["probe_label"],
                   "limits": {key: request[key] for key in ("cpu_seconds", "wall_seconds", "memory_bytes")},
                   "adapter_revision_sha256": revision, "state": "reserved"})
    try:
        runner_env = {key: os.environ[key] for key in ("PATH", "HOME", "LANG", "LC_ALL", "TMPDIR",
                                                      "XDG_RUNTIME_DIR", "DBUS_SESSION_BUS_ADDRESS") if key in os.environ}
        direct = request.get("launch", "shim") == "direct"
        record["launch"] = "direct" if direct else "shim"
        record["runner_env"] = runner_env
        record["solver_env"] = request["env"]
        record["solver_env_policy"] = ("request env plus runexec's session keys; BenchExec sets HOME and TMPDIR"
                                       if direct else "replace inherited environment")
        preflight = cgroup_preflight(request["physical_cores"], runner_env)
        record["preflight"] = preflight
        runexec = shutil.which("runexec")
        if not runexec:
            raise RuntimeError("runexec missing from PATH")
        version = subprocess.run([runexec, "--version"], stdin=subprocess.DEVNULL,
                                 capture_output=True, text=True, timeout=2, check=True).stdout.strip()
        record["tool_versions"] = {"benchexec": version,
                                   "solver": request.get("tool_version"),
                                   "solver_source": "caller" if request.get("tool_version") else "unavailable"}
        command = [runexec, "--no-container", "--input", "/dev/null",
                   "--memlimit", f'{request["memory_bytes"]}B',
                   "--timelimit", f'{request["cpu_seconds"]}s',
                   "--walltimelimit", f'{request["wall_seconds"]}s',
                   "--dir", request["cwd"], "--output", str(job_dir / "tool.output")]
        if "BenchExec cpuset" in preflight["affinity"]:
            command += ["--cores", ",".join(map(str, request["physical_cores"]))]
        else:
            taskset = shutil.which("taskset")
            if not taskset:
                raise RuntimeError("taskset unavailable for inherited CPU affinity")
            command = [taskset, "--cpu-list", ",".join(map(str, request["physical_cores"])), *command]
        # A shim's interpreter start runs inside runexec's accounting; direct launch measures the solver alone.
        launch_argv = list(request["argv"]) if direct else [sys.executable, str(shim), str(job_dir / "request.json")]
        launch_env = ({**{key: runner_env[key] for key in RUNEXEC_SESSION_KEYS if key in runner_env}, **request["env"]}
                      if direct else runner_env)
        command += ["--", *launch_argv]
        record["command"] = command
        record["solver_argv"] = request["argv"]
        deadline = request.get("supervisor_deadline_seconds", request["wall_seconds"] + DEFAULT_SUPERVISOR_MARGIN_SECONDS)
        cleanup = request.get("cleanup_seconds", DEFAULT_CLEANUP_SECONDS)
        record["supervisor"] = supervise(command, launch_env, deadline, cleanup, job_dir)
        tool_file = job_dir / "tool.output"
        output = tool_file.read_bytes() if tool_file.exists() else None
        record["outcome"] = parse_result((job_dir / "runner.stdout").read_bytes(),
                                          record["supervisor"]["runner_returncode"], output, launch_argv)
        if (record["supervisor"]["supervisor_deadline_hit"] or record["supervisor"]["interrupted"]
                or record["supervisor"]["cleanup_intervened"]):
            record["outcome"]["execution_status"] = "crash"
            record["outcome"]["valid_completed_run"] = False
        if record["supervisor"]["cleanup_failed"]:
            (output_dir / ".cleanup-failed").write_text(request["run_id"] + "\n")
            record["outcome"]["execution_status"] = "crash"
            record["outcome"]["valid_completed_run"] = False
        record["outcome"] = classify_refusal(request, record["outcome"])
    except (OSError, RuntimeError, subprocess.SubprocessError) as exc:
        record["error"] = str(exc)
        record["outcome"] = {"execution_status": "crash", "logical_result": None,
                             "valid_completed_run": False}
    record["ended_at"] = utc_now()
    write_json(job_dir / "result.json", record)
    if request.get("probe_label"):
        write_json(job_dir / "probe-ledger.json", {"label": request["probe_label"],
                   "limits": {key: request[key] for key in ("cpu_seconds", "wall_seconds", "memory_bytes")},
                   "adapter_revision_sha256": revision, "state": "finished",
                   "outcome": record["outcome"]["execution_status"],
                   "cleanup_failed": record.get("supervisor", {}).get("cleanup_failed")})
    return record


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("request", type=Path, help="JSON request with one opaque run ID")
    args = parser.parse_args()
    request = json.loads(args.request.read_text())
    result = run_job(request)
    print(json.dumps({"run_id": result["run_id"], "job_dir": str(Path(request["output_dir"]) / result["run_id"]),
                      "outcome": result["outcome"]}, sort_keys=True))
    return 0 if result["outcome"]["valid_completed_run"] else 1


if __name__ == "__main__":
    sys.exit(main())
