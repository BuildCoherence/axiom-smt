#!/usr/bin/env python3
"""Measure a CI workload with the kernel's aggregate cgroup peak."""

import argparse
import ctypes
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import select
import shutil
import signal
import socket
import subprocess
import sys
import tempfile
import time
import uuid


CGROUP = Path("/sys/fs/cgroup")
SAMPLE_SECONDS = 0.1
CLEANUP_SECONDS = 3
PRESERVE = ("HOME", "PATH", "NIX_REMOTE", "CARGO_BUILD_JOBS", "CARGO_PROFILE_TEST_OPT_LEVEL",
            "CARGO_PROFILE_TEST_INCREMENTAL", "CARGO_PROFILE_TEST_DEBUG", "CARGO_PROFILE_TEST_LTO",
            "AXIOM_SMT_DATA", "AXIOM_SMT_STATE",
            "DENY_TERMS", "GITHUB_EVENT_NAME", "GITHUB_EVENT_PATH", "NEEDS_JSON", "CI", "GITHUB_ACTIONS")


class ResourceError(ValueError):
    def __init__(self, path: Path | str, message: str, cause: Exception | None = None):
        super().__init__(message)
        self.path = str(path)
        self.kind = type(cause).__name__ if cause is not None else "ValueError"
        self.os_error = isinstance(cause, OSError)


def read_resource(path: Path) -> str:
    try:
        return path.read_text()
    except OSError as error:
        raise ResourceError(path, error.strerror or "resource read failed", error) from error
    except UnicodeError as error:
        raise ResourceError(path, "resource is not valid UTF-8 text", error) from error


def counter(value: str, path: Path) -> int:
    if not value or not value.isascii() or not value.isdecimal():
        raise ResourceError(path, "expected a nonnegative integer counter")
    try:
        return int(value)
    except ValueError as error:
        raise ResourceError(path, "integer counter exceeds the supported size", error) from error


def memory_total(path=Path("/proc/meminfo")):
    for line in read_resource(path).splitlines():
        if line.startswith("MemTotal:"):
            fields = line.split()
            if len(fields) != 3 or fields[2] != "kB":
                raise ResourceError(path, "invalid MemTotal field (expected kB)")
            value = counter(fields[1], path) * 1024
            if value > 0:
                return value
    raise ResourceError(path, "physical RAM MemTotal is unavailable")


def cgroup_peak(proc=Path("/proc/self/cgroup"), mount=CGROUP):
    for line in read_resource(proc).splitlines():
        if line.startswith("0::"):
            relative = Path(line[3:].lstrip("/"))
            if ".." in relative.parts:
                raise ResourceError(proc, "invalid cgroup path")
            path = mount / relative / "memory.peak"
            if path.is_file():
                return path
            raise ResourceError(path, "cgroup v2 memory.peak is unavailable")
    raise ResourceError(proc, "unified cgroup v2 entry is unavailable")


def peak(path):
    return counter(read_resource(path).strip(), path)


def error_details(error: Exception) -> dict:
    if isinstance(error, ResourceError):
        return {"class": error.kind, "message": str(error), "path": error.path}
    return {"class": type(error).__name__, "message": "resource measurement failed", "path": None}


def record_error(record: dict, error: Exception, prefix: str = "measurement_error") -> None:
    details = error_details(error)
    record[prefix] = details["class"]
    record[prefix + "_message"] = details["message"]
    record[prefix + "_path"] = details["path"]
    record["measurement_complete"] = False
    record["workload_tree_peak_bytes"] = None
    record["job_peak_upper_bound_bytes"] = None


def utc():
    return datetime.now(timezone.utc).isoformat().replace("+00:00", "Z")


def combined(record, setup_peak):
    record["setup_cgroup_peak_bytes"] = setup_peak
    workload = record.get("workload_tree_peak_bytes")
    record["job_peak_upper_bound_bytes"] = (
        setup_peak + workload if setup_peak is not None and workload is not None else None)
    record["coverage"] = "disjoint-cgroup-upper-bound" if setup_peak is not None else "workload-only"
    return record


def save(record, output, announce=True):
    output.parent.mkdir(parents=True, exist_ok=True)
    descriptor, temporary = tempfile.mkstemp(prefix=".resources-", dir=output.parent)
    try:
        with os.fdopen(descriptor, "w") as stream:
            json.dump(record, stream, indent=2)
            stream.write("\n")
            stream.flush()
            os.fsync(stream.fileno())
        os.replace(temporary, output)
        directory = os.open(output.parent, os.O_RDONLY | os.O_DIRECTORY)
        try:
            os.fsync(directory)
        finally:
            os.close(directory)
    finally:
        Path(temporary).unlink(missing_ok=True)
    if announce:
        print("resources: " + json.dumps(record, sort_keys=True), flush=True)
    bound = record.get("job_peak_upper_bound_bytes")
    return (record.get("measurement_complete") is True and record.get("status") == "success"
            and isinstance(bound, int) and 0 <= bound < record["runner_ram_bytes"])


class UnitReference:
    def __init__(self, system: bool):
        candidates = ["libsystemd.so.0"]
        for name in ("systemd-run", "systemctl"):
            executable = shutil.which(name)
            if executable:
                candidates.append(str(Path(executable).resolve().parent.parent / "lib/libsystemd.so.0"))
        self.library = None
        for candidate in candidates:
            try:
                self.library = ctypes.CDLL(candidate)
                break
            except OSError:
                pass
        if self.library is None:
            raise ResourceError("systemd:client-library", "systemd client library is unavailable")
        self.bus = ctypes.c_void_p()
        self.library.sd_bus_call_method.argtypes = [ctypes.c_void_p, ctypes.c_char_p, ctypes.c_char_p,
                                                   ctypes.c_char_p, ctypes.c_char_p, ctypes.c_void_p,
                                                   ctypes.c_void_p, ctypes.c_char_p]
        self.library.sd_bus_flush_close_unref.argtypes = [ctypes.c_void_p]
        opener = self.library.sd_bus_open_system if system else self.library.sd_bus_open_user
        if opener(ctypes.byref(self.bus)) < 0:
            raise ResourceError("systemd:bus", "systemd observation connection is unavailable")

    def retain(self, unit: str) -> None:
        result = self.library.sd_bus_call_method(
            self.bus, b"org.freedesktop.systemd1", b"/org/freedesktop/systemd1",
            b"org.freedesktop.systemd1.Manager", b"RefUnit", None, None, b"s",
            ctypes.c_char_p(unit.encode()))
        if result < 0:
            raise ResourceError("systemd:" + unit + ":RefUnit", "systemd unit reference is unavailable")

    def close(self) -> None:
        if self.bus:
            self.library.sd_bus_flush_close_unref(self.bus)
            self.bus = ctypes.c_void_p()


class SystemUnitReference:
    def __init__(self):
        self.process = None

    def retain(self, unit: str) -> None:
        self.process = subprocess.Popen(
            ["sudo", "-n", sys.executable, str(Path(__file__).resolve()), "--reference-unit", unit],
            stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, env={"PATH": os.environ["PATH"]})
        if self.process.stdout.readline() != "retained\n":
            raise ResourceError("systemd:" + unit + ":RefUnit", "privileged systemd unit reference is unavailable")

    def close(self) -> None:
        if self.process is not None:
            try:
                self.process.stdin.close()
            except BrokenPipeError:
                pass
            self.process.stdout.close()
            try:
                self.process.wait(timeout=CLEANUP_SECONDS)
            except subprocess.TimeoutExpired:
                self.process.kill()
                self.process.wait(timeout=CLEANUP_SECONDS)


def control(args, *command):
    prefix = ["systemctl"] if args.system_scope else ["systemctl", "--user"]
    if args.system_scope and command[0] in ("kill", "stop"):
        prefix = ["sudo", "-n", *prefix]
    return subprocess.run([*prefix, *command], capture_output=True, text=True, timeout=CLEANUP_SECONDS)


def shutdown(args, unit, process):
    try:
        control(args, "kill", "--kill-whom=all", "--signal=KILL", unit)
        try:
            process.wait(timeout=CLEANUP_SECONDS)
        except subprocess.TimeoutExpired:
            process.kill()
            process.wait(timeout=CLEANUP_SECONDS)
        until = time.monotonic() + CLEANUP_SECONDS
        while True:
            state = control(args, "show", unit, "--property=ActiveState")
            if state.returncode == 0 and state.stdout.strip() in ("ActiveState=inactive", "ActiveState=failed"):
                return True
            if time.monotonic() >= until:
                return False
            time.sleep(SAMPLE_SECONDS)
    except (OSError, subprocess.TimeoutExpired):
        if process.poll() is None:
            process.kill()
        return False


def unit_status(args, unit):
    source = "systemd:" + unit + ":Result,ActiveState"
    try:
        result = control(args, "show", unit, "--property=Result", "--property=ActiveState")
    except (OSError, subprocess.TimeoutExpired) as error:
        raise ResourceError(source, "final systemd status query failed", error) from error
    if result.returncode:
        raise ResourceError(source, "final systemd status is unavailable")
    values = dict(line.split("=", 1) for line in result.stdout.splitlines() if "=" in line)
    if not values.get("Result") or values.get("ActiveState") not in (
            "active", "activating", "deactivating", "inactive", "failed"):
        raise ResourceError(source, "missing or invalid Result/ActiveState")
    return values["Result"], values["ActiveState"]


def stop_slice(args, unit: str) -> None:
    source = "systemd:" + unit + ":stop"
    try:
        result = control(args, "stop", unit)
    except (OSError, subprocess.TimeoutExpired) as error:
        raise ResourceError(source, "owned slice cleanup failed", error) from error
    if result.returncode:
        raise ResourceError(source, "owned slice cleanup failed")


def sample(record, path, required=False):
    try:
        value = peak(path)
        events_path = path.with_name("memory.events")
        events = {}
        for line in read_resource(events_path).splitlines():
            fields = line.split()
            if len(fields) != 2 or fields[0] in events:
                raise ResourceError(events_path, "invalid memory.events entry")
            events[fields[0]] = counter(fields[1], events_path)
        if not {"oom", "oom_kill"}.issubset(events):
            raise ResourceError(events_path, "memory.events lacks required oom/oom_kill counters")
        record["observed_workload_peak_bytes"] = value
        record["memory_events"] = events
        record["memory_events_observed"] = utc()
        return True
    except ResourceError as error:
        if not required and error.os_error:
            return False
        raise


def inside(args):
    with socket.socket(socket.AF_UNIX) as connection:
        connection.connect(str(args.socket))
        connection.sendall(os.fsencode(cgroup_peak()) + b"\n")
        if connection.recv(1) != b"G":
            raise ValueError("resource observer disconnected before workload start")
    os.execvp(args.command[0], args.command)


class ObserverInterrupted(BaseException):
    def __init__(self, number):
        self.number = number


def interrupt(number, frame):
    raise ObserverInterrupted(number)


def observe(args):
    args.out = args.out.resolve()
    identifier = uuid.uuid4().hex
    unit = "axiom-ci-" + identifier + ".scope"
    owned_slice = "axiomci" + identifier + ".slice"
    record = {"schema": "axiom-ci-resources/2", "started": utc(), "status": "starting",
              "measurement_complete": False, "unit": unit, "slice": owned_slice,
              "workload_tree_peak_bytes": None, "runner_ram_bytes": None, "exit_code": None, "termination_signal": None,
              "memory_events": None, "memory_events_final": False}
    save(combined(record, None), args.out, announce=False)
    reference = None
    process = None
    measured = None
    parent_peak = None
    interrupted = None
    before = time.monotonic()
    previous = {}
    try:
        record["runner_ram_bytes"] = memory_total()
        parent_peak = cgroup_peak()
        reference = SystemUnitReference() if args.system_scope else UnitReference(False)
        with tempfile.TemporaryDirectory(prefix="axiom-resources-") as temporary:
            address = Path(temporary) / "observer"
            with socket.socket(socket.AF_UNIX) as listener:
                listener.bind(str(address))
                listener.listen(1)
                child = [sys.executable, str(Path(__file__).resolve()), "--inside", "--out", str(args.out),
                         "--socket", str(address), "--", *args.command]
                scope = ["systemd-run", "--quiet", "--scope", "--expand-environment=no",
                         "--description=Axiom CI workload", "--unit=" + unit, "--slice=" + owned_slice,
                         "--property=MemoryAccounting=yes"]
                if args.system_scope:
                    preserved = ",".join(name for name in PRESERVE if name in os.environ)
                    scope = ["sudo", "-n", "--preserve-env=" + preserved, *scope,
                             "--uid=" + str(os.getuid()), "--gid=" + str(os.getgid())]
                else:
                    scope += ["--user"]
                for number in (signal.SIGINT, signal.SIGTERM):
                    previous[number] = signal.getsignal(number)
                    signal.signal(number, interrupt)
                process = subprocess.Popen([*scope, *child])
                while process.poll() is None:
                    if select.select([listener], [], [], SAMPLE_SECONDS)[0]:
                        with listener.accept()[0] as connection:
                            raw = connection.makefile("rb").readline(4096)
                            child_peak = Path(os.fsdecode(raw.rstrip(b"\n")))
                            if (not child_peak.is_relative_to(CGROUP) or ".." in child_peak.parts
                                    or child_peak.name != "memory.peak" or child_peak.parent.name != unit
                                    or child_peak.parent.parent.name != owned_slice):
                                raise ResourceError("observer:cgroup", "observed cgroup does not belong to the owned scope/slice")
                            measured = child_peak.parent.parent / "memory.peak"
                            reference.retain(unit)
                            sample(record, measured, required=True)
                            record["status"] = "running"
                            record["workload_started"] = utc()
                            before = time.monotonic()
                            save(combined(record, peak(parent_peak)), args.out, announce=False)
                            connection.sendall(b"G")
                        break
                while process.poll() is None:
                    sample(record, measured)
                    record["workload_wall_seconds"] = time.monotonic() - before
                    save(combined(record, peak(parent_peak)), args.out, announce=False)
                    time.sleep(SAMPLE_SECONDS)
                record["exit_code"] = process.wait()
                if measured is None:
                    raise ResourceError("observer:socket", "workload did not establish resource observation")
                while True:
                    result, state = unit_status(args, unit)
                    if state not in ("active", "activating", "deactivating"):
                        break
                    sample(record, measured)
                    save(combined(record, peak(parent_peak)), args.out, announce=False)
                    time.sleep(SAMPLE_SECONDS)
                record["memory_events_final"] = sample(record, measured, required=True)
                record["workload_tree_peak_bytes"] = record["observed_workload_peak_bytes"]
                record["systemd_result"] = result
                code = record["exit_code"]
                record["termination_signal"] = -code if code < 0 else None
                record["status"] = ("oom-kill" if record["systemd_result"] == "oom-kill" else
                                    "signaled" if code < 0 else "success"
                                    if code == 0 and record["systemd_result"] == "success" else "failed")
                combined(record, peak(parent_peak))
                record["measurement_complete"] = True
    except ObserverInterrupted as error:
        interrupted = error.number
        record["measurement_complete"] = False
        record["observer_signal"] = interrupted
    except (OSError, ValueError, KeyError, subprocess.TimeoutExpired) as error:
        record_error(record, error)
    finally:
        if process is not None and not record["measurement_complete"]:
            record["cleanup_complete"] = shutdown(args, unit, process)
            record["exit_code"] = process.poll()
            if process.returncode is not None:
                record["termination_signal"] = -process.returncode if process.returncode < 0 else None
            if measured is not None and "measurement_error" not in record:
                try:
                    record["memory_events_final"] = sample(record, measured, required=True)
                    result, _ = unit_status(args, unit)
                    record["workload_tree_peak_bytes"] = record["observed_workload_peak_bytes"]
                    record["systemd_result"] = result
                    combined(record, peak(parent_peak))
                except (OSError, ValueError, KeyError, subprocess.TimeoutExpired) as error:
                    record_error(record, error)
        if process is not None:
            try:
                stop_slice(args, owned_slice)
                record["slice_cleanup_complete"] = True
            except (OSError, ValueError, subprocess.TimeoutExpired) as error:
                record["slice_cleanup_complete"] = False
                record_error(record, error, "cleanup_error" if "measurement_error" in record else "measurement_error")
        for number, handler in previous.items():
            signal.signal(number, handler)
        if reference is not None:
            reference.close()
        record["finished"] = utc()
        record["workload_wall_seconds"] = time.monotonic() - before
        if not record["measurement_complete"]:
            record["status"] = "incomplete"
        accepted = save(record, args.out)
    if interrupted is not None:
        return 128 + interrupted
    code = record["exit_code"]
    if code:
        return code if code > 0 else 128 - code
    return 0 if accepted else 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path)
    parser.add_argument("--reference-unit")
    parser.add_argument("--system-scope", action="store_true")
    parser.add_argument("--inside", action="store_true")
    parser.add_argument("--socket", type=Path)
    parser.add_argument("--finish", action="store_true")
    parser.add_argument("command", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    if args.reference_unit:
        reference = UnitReference(True)
        try:
            reference.retain(args.reference_unit)
            print("retained", flush=True)
            sys.stdin.buffer.read()
        finally:
            reference.close()
        return 0
    if args.out is None:
        parser.error("--out is required")
    if args.finish:
        try:
            record = json.loads(read_resource(args.out))
        except json.JSONDecodeError as error:
            raise ResourceError(args.out, "invalid resource record JSON", error) from error
        if not record.get("measurement_complete"):
            record["status"] = "incomplete"
        try:
            setup_peak = peak(cgroup_peak())
        except (OSError, ValueError) as error:
            setup_peak = None
            record_error(record, error)
            record["status"] = "incomplete"
        record["setup_finished"] = utc()
        return not save(combined(record, setup_peak), args.out)
    if args.command[:1] == ["--"]:
        args.command.pop(0)
    if not args.command:
        parser.error("a command is required")
    if args.inside:
        return inside(args)
    return observe(args)


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (OSError, ValueError, KeyError, subprocess.TimeoutExpired) as error:
        print("resource measurement is unavailable: " + json.dumps(error_details(error), sort_keys=True), file=sys.stderr)
        raise SystemExit(1)
