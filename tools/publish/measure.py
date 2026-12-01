#!/usr/bin/env python3
"""Measure a CI workload with the kernel's aggregate cgroup peak."""

import argparse
import ctypes
from dataclasses import dataclass
from datetime import datetime, timezone
import json
import os
import re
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
PR_SET_CHILD_SUBREAPER = 36
PR_GET_CHILD_SUBREAPER = 37
PRESERVE = ("HOME", "PATH", "NIX_REMOTE", "CARGO_BUILD_JOBS", "CARGO_PROFILE_TEST_OPT_LEVEL",
            "CARGO_PROFILE_TEST_INCREMENTAL", "CARGO_PROFILE_TEST_DEBUG", "CARGO_PROFILE_TEST_LTO",
            "AXIOM_SMT_DATA", "AXIOM_SMT_STATE",
            "DENY_TERMS", "GITHUB_EVENT_NAME", "GITHUB_EVENT_PATH", "NEEDS_JSON", "CI", "GITHUB_ACTIONS",
            "GH_TOKEN", "GITHUB_REPOSITORY", "GITHUB_SHA", "GITHUB_REF_NAME", "GITHUB_OUTPUT",
            "GITHUB_STEP_SUMMARY", "CI_MODE", "CI_REUSED_SHA", "CI_SHELL", "CI_FEATURE",
            "BV_PRODUCT_TEST", "AXIOM_BV_PRODUCT_OUT", "TMPDIR")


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


@dataclass(frozen=True)
class CgroupLocation:
    path: Path
    mount: Path
    root: Path
    membership: str
    local_events: bool = False


def membership(proc: Path) -> str:
    entries = [line[3:] for line in read_resource(proc).splitlines() if line.startswith("0::")]
    if len(entries) != 1:
        raise ResourceError(proc, "exactly one unified cgroup v2 entry is required")
    value = entries[0]
    if not value.startswith("/") or ".." in Path(value).parts or "\x00" in value:
        raise ResourceError(proc, "invalid or inaccessible cgroup namespace path")
    return value


def mount_path(value: str, source: Path) -> Path:
    decoded = re.sub(r"\\([0-7]{3})", lambda match: chr(int(match[1], 8)), value)
    if not decoded.startswith("/") or ".." in Path(decoded).parts or "\x00" in decoded:
        raise ResourceError(source, "invalid cgroup2 mount root or mount point")
    return Path(decoded)


def cgroup_location(proc=Path("/proc/self/cgroup"), mountinfo=Path("/proc/self/mountinfo")):
    current = membership(proc)
    relative = Path(current)
    found = []
    missing = None
    entries = []
    for line in read_resource(mountinfo).splitlines():
        left, separator, right = line.partition(" - ")
        fields, filesystem = left.split(), right.split()
        if separator and len(fields) >= 6 and len(filesystem) >= 3:
            entries.append((fields, filesystem))
        elif filesystem and filesystem[0] == "cgroup2":
            raise ResourceError(mountinfo, "invalid cgroup2 mountinfo entry")
    mounts = {fields[0]: fields for fields, _ in entries}
    hidden = {fields[1] for fields, _ in entries
              if fields[0] != fields[1] and fields[1] in mounts and mounts[fields[1]][4] == fields[4]}
    for fields, filesystem in entries:
        if filesystem[0] != "cgroup2" or fields[0] in hidden:
            continue
        mount = mount_path(fields[4], mountinfo)
        try:
            root = mount_path(fields[3], mountinfo)
        except ResourceError as error:
            missing = missing or error
            continue
        candidates = []
        if relative.is_relative_to(root):
            candidates.append(mount / relative.relative_to(root))
        candidates.append(mount / current.lstrip("/"))
        matches = []
        for candidate in dict.fromkeys(candidates):
            procs = candidate / "cgroup.procs"
            try:
                pids = [counter(value, procs) for value in read_resource(procs).split()]
            except ResourceError as error:
                missing = missing or error
                continue
            if os.getpid() in pids:
                matches.append(candidate)
        if len(matches) > 1:
            raise ResourceError(mountinfo, "ambiguous cgroup2 membership mapping")
        if matches:
            local_events = "memory_localevents" in (*fields[5].split(","), *filesystem[2].split(","))
            found.append(CgroupLocation(matches[0], mount, root, current, local_events))
    if not found:
        if missing is not None:
            raise missing
        raise ResourceError(mountinfo, "no visible cgroup2 mount contains the current process")
    return min(found, key=lambda location: len(location.root.parts))


def cgroup_peak(proc=Path("/proc/self/cgroup"), mount=None):
    if mount is None:
        directory = cgroup_location(proc).path
    else:
        directory = mount / membership(proc).lstrip("/")
    path = directory / "memory.peak"
    try:
        path.stat()
    except OSError as error:
        raise ResourceError(path, error.strerror or "cgroup v2 memory.peak is unavailable", error) from error
    return path


def runner_memory(location: CgroupLocation, meminfo=Path("/proc/meminfo")) -> int:
    total = memory_total(meminfo)
    directory = location.path
    if not directory.is_relative_to(location.mount):
        raise ResourceError("/proc/self/mountinfo", "current cgroup is outside its visible mount")
    while True:
        limit = directory / "memory.max"
        try:
            value = read_resource(limit).strip()
        except ResourceError as error:
            if error.kind != "FileNotFoundError" or directory != location.mount or location.root != Path("/"):
                raise
            root_peak = directory / "memory.peak"
            try:
                root_peak.stat()
            except FileNotFoundError:
                pass
            except OSError as cause:
                raise ResourceError(root_peak, cause.strerror or "root cgroup identity unavailable", cause) from cause
            else:
                raise error
        else:
            if value != "max":
                maximum = counter(value, limit)
                if maximum == 0:
                    raise ResourceError(limit, "cgroup memory limit is zero")
                total = min(total, maximum)
        if directory == location.mount:
            return total
        directory = directory.parent


def peak(path):
    return counter(read_resource(path).strip(), path)


def require_hierarchical_events(location):
    if location.local_events:
        raise ResourceError("/proc/self/mountinfo", "memory_localevents prevents hierarchical cgroup OOM observation")


def memory_limits(directory=None):
    location = cgroup_location()
    require_hierarchical_events(location)
    directory = directory or location.path
    if not directory.is_relative_to(location.mount):
        raise ResourceError(directory, "workload cgroup is outside its visible mount")
    result = {"memory.max": None, "memory.swap.max": None}
    while True:
        for name in result:
            path = directory / name
            try:
                value = read_resource(path).strip()
            except ResourceError as error:
                if (error.kind == "FileNotFoundError" and directory == location.mount
                        and location.root == Path("/") and not (directory / "memory.peak").exists()):
                    continue
                raise
            if value != "max":
                maximum = counter(value, path)
                if maximum == 0 and name == "memory.max":
                    raise ResourceError(path, "workload memory ceiling is zero")
                result[name] = maximum if result[name] is None else min(result[name], maximum)
        if directory == location.mount:
            return result
        directory = directory.parent


def memory_bounded(maximum, directory=None, *, require=False, check_oom=False):
    if type(maximum) is not int or maximum <= 0:
        raise ValueError("memory ceiling must be a positive byte count")
    directory = directory or cgroup_location().path
    limits = memory_limits(directory)
    memory = limits["memory.max"]
    bounded = memory is not None and 0 < memory <= maximum and limits["memory.swap.max"] == 0
    if require and not bounded:
        raise ResourceError(directory / "memory.max", "workload memory ceiling or disabled swap is not enforced")
    if check_oom:
        events = memory_events(directory / "memory.events")
        if any(events.get(name, 0) for name in ("oom", "oom_kill", "oom_group_kill")):
            raise ResourceError(directory / "memory.events", "bounded workload recorded an OOM event")
    return bounded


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


def memory_events(path):
    events = {}
    for line in read_resource(path).splitlines():
        fields = line.split()
        if len(fields) != 2 or fields[0] in events:
            raise ResourceError(path, "invalid memory.events entry")
        events[fields[0]] = counter(fields[1], path)
    if not {"oom", "oom_kill"}.issubset(events):
        raise ResourceError(path, "memory.events lacks required oom/oom_kill counters")
    return events


def sample(record, path, required=False):
    try:
        value = peak(path)
        events = memory_events(path.with_name("memory.events"))
        record["observed_workload_peak_bytes"] = value
        record["memory_events"] = events
        record["memory_events_observed"] = utc()
        return True
    except ResourceError as error:
        if not required and error.os_error:
            return False
        raise


class DescendantSupervisor:
    def __init__(self):
        self.leader_fd = None
        self.leader_pid = None
        self.exit_codes = []
        self.library = ctypes.CDLL(None, use_errno=True)
        self.previous = ctypes.c_int()
        if not hasattr(os, "pidfd_open") or not hasattr(signal, "pidfd_send_signal"):
            raise ResourceError("pidfd:process", "PID-safe descendant supervision is unavailable")
        if signal.getsignal(signal.SIGCHLD) != signal.SIG_DFL:
            raise ResourceError("signal:SIGCHLD", "descendant supervision requires the default child signal handler")
        self.baseline = self.children()
        if self.library.prctl(ctypes.c_int(PR_GET_CHILD_SUBREAPER), ctypes.byref(self.previous),
                              ctypes.c_ulong(0), ctypes.c_ulong(0), ctypes.c_ulong(0)) < 0:
            self.failed("PR_GET_CHILD_SUBREAPER")
        self.set_subreaper(1)

    def failed(self, operation):
        number = ctypes.get_errno()
        error = OSError(number, os.strerror(number))
        raise ResourceError("prctl:" + operation, error.strerror, error)

    def set_subreaper(self, value):
        if self.library.prctl(ctypes.c_int(PR_SET_CHILD_SUBREAPER), ctypes.c_ulong(value),
                              ctypes.c_ulong(0), ctypes.c_ulong(0), ctypes.c_ulong(0)) < 0:
            self.failed("PR_SET_CHILD_SUBREAPER")

    def children(self):
        path = Path(f"/proc/self/task/{os.getpid()}/children")
        return {counter(value, path) for value in read_resource(path).split()}

    def retain(self, process):
        self.leader_pid = process.pid
        try:
            self.leader_fd = os.pidfd_open(process.pid)
            signal.pidfd_send_signal(self.leader_fd, 0)
        except OSError as error:
            raise ResourceError("pidfd:workload", error.strerror or "workload PID reference unavailable", error) from error

    def reap(self):
        pending = []
        for pid in self.children() - self.baseline - {self.leader_pid}:
            try:
                reaped, status = os.waitpid(pid, os.WNOHANG)
            except OSError as error:
                raise ResourceError(f"/proc/{pid}", error.strerror or "owned descendant wait failed", error) from error
            if reaped:
                self.exit_codes.append(os.waitstatus_to_exitcode(status))
            else:
                pending.append(pid)
        return pending

    def wait(self):
        until = time.monotonic() + CLEANUP_SECONDS
        while self.reap() or self.children() - self.baseline:
            if time.monotonic() >= until:
                return False
            time.sleep(SAMPLE_SECONDS)
        return True

    def stop(self, process):
        if self.leader_fd is not None:
            try:
                signal.pidfd_send_signal(self.leader_fd, signal.SIGKILL)
            except ProcessLookupError:
                pass
        elif process.poll() is None:
            process.kill()
        try:
            process.wait(timeout=CLEANUP_SECONDS)
        except subprocess.TimeoutExpired:
            return False
        until = time.monotonic() + CLEANUP_SECONDS
        while self.reap() or self.children() - self.baseline:
            for pid in self.children() - self.baseline:
                descriptor = None
                try:
                    descriptor = os.pidfd_open(pid)
                    signal.pidfd_send_signal(descriptor, signal.SIGKILL)
                except ProcessLookupError:
                    pass
                except OSError as error:
                    raise ResourceError(f"/proc/{pid}", error.strerror or "owned descendant cleanup failed", error) from error
                finally:
                    if descriptor is not None:
                        os.close(descriptor)
            if time.monotonic() >= until:
                return False
            time.sleep(SAMPLE_SECONDS)
        return True

    def close(self):
        if self.leader_fd is not None:
            os.close(self.leader_fd)
            self.leader_fd = None
        self.set_subreaper(self.previous.value)


def job_identity(location):
    require_hierarchical_events(location)
    try:
        directory = location.mount.stat()
        observer = location.path.stat()
    except OSError as error:
        raise ResourceError(error.filename or location.mount, error.strerror or "cgroup identity unavailable", error) from error
    return {"job_cgroup_path": str(location.mount), "job_cgroup_device": directory.st_dev,
            "job_cgroup_inode": directory.st_ino, "observer_cgroup_path": str(location.path),
            "observer_cgroup_device": observer.st_dev, "observer_cgroup_inode": observer.st_ino,
            "cgroup_mount_root": str(location.root), "observer_membership": location.membership}


def sample_job(record, location, final=False):
    if final:
        record["memory_events_final"] = False
    identity = job_identity(location)
    if any(record.get(key) != value for key, value in identity.items()):
        raise ResourceError(Path("/proc/self/cgroup"), "runner cgroup identity or membership changed")
    path = location.mount / "memory.peak"
    value = peak(path)
    previous = record.get("job_cgroup_peak_bytes")
    if previous is not None and value < previous:
        raise ResourceError(path, "cgroup peak counter decreased")
    record.update(job_cgroup_peak_bytes=value, job_cgroup_peak_observed=utc())
    events_path = path.with_name("memory.events")
    events = memory_events(events_path)
    baseline = record.setdefault("memory_events_before", events)
    if set(events) != set(baseline) or any(events[key] < baseline[key] for key in baseline):
        raise ResourceError(events_path, "cgroup event counters changed shape or decreased")
    record.update(job_cgroup_peak_bytes=value, memory_events=events, memory_events_observed=utc(),
                  memory_events_delta={key: events[key] - baseline[key] for key in events},
                  job_peak_upper_bound_bytes=value)
    if final:
        record["memory_events_final"] = True
    if any(events[key] > baseline[key] for key in ("oom", "oom_kill")):
        raise ResourceError(events_path, "cgroup OOM counter increased during the measured job")
    if type(record.get("runner_ram_bytes")) is not int:
        raise ResourceError("/proc/meminfo", "effective runner RAM remains unavailable")
    if value >= record["runner_ram_bytes"]:
        raise ResourceError(path, "inclusive cgroup peak reached the effective runner RAM budget")


def observe_job(args):
    args.out = args.out.resolve()
    record = {"schema": "axiom-ci-resources/3", "started": utc(), "status": "starting",
              "measurement_complete": False, "coverage": "job-cgroup-inclusive",
              "workload_tree_peak_bytes": None, "setup_cgroup_peak_bytes": None,
              "job_cgroup_peak_bytes": None, "job_peak_upper_bound_bytes": None,
              "runner_ram_bytes": None, "exit_code": None, "termination_signal": None,
              "memory_events": None, "memory_events_final": False}
    save(record, args.out, announce=False)
    process = None
    supervisor = None
    interrupted = None
    previous = {}
    before = time.monotonic()
    try:
        location = cgroup_location()
        record.update(job_identity(location))
        record["runner_ram_bytes"] = runner_memory(location)
        sample_job(record, location)
        supervisor = DescendantSupervisor()
        for number in (signal.SIGINT, signal.SIGTERM):
            previous[number] = signal.getsignal(number)
            signal.signal(number, interrupt)
        blocked = signal.pthread_sigmask(signal.SIG_BLOCK, previous)
        try:
            try:
                mask = ",".join(str(int(number)) for number in blocked)
                child = [sys.executable, str(Path(__file__).resolve()), "--inside", "--out", str(args.out),
                         "--signal-mask=" + mask, "--", *args.command]
                process = subprocess.Popen(child, start_new_session=True)
            except OSError as error:
                raise ResourceError("workload:exec", error.strerror or "workload launch failed", error) from error
            supervisor.retain(process)
        finally:
            signal.pthread_sigmask(signal.SIG_SETMASK, blocked)
        record.update(status="running", workload_started=utc())
        while process.poll() is None:
            supervisor.reap()
            sample_job(record, cgroup_location())
            record["workload_wall_seconds"] = time.monotonic() - before
            save(record, args.out, announce=False)
            time.sleep(SAMPLE_SECONDS)
        record["exit_code"] = process.wait()
        if not supervisor.wait():
            raise ResourceError("process-tree:" + str(process.pid), "workload descendants outlived the launcher")
        sample_job(record, cgroup_location(), final=True)
        code = record["exit_code"]
        record.update(measurement_complete=True, memory_events_final=True, cleanup_complete=True,
                      descendant_exit_codes=supervisor.exit_codes,
                      termination_signal=-code if code < 0 else None,
                      status="signaled" if code < 0 else "success" if code == 0 else "failed")
    except ObserverInterrupted as error:
        interrupted = error.number
        record["observer_signal"] = interrupted
    except (OSError, ValueError, KeyError, subprocess.TimeoutExpired) as error:
        record_error(record, error)
    finally:
        for number in previous:
            signal.signal(number, signal.SIG_IGN)
        if process is not None and not record["measurement_complete"]:
            try:
                record["cleanup_complete"] = supervisor.stop(process)
                record["exit_code"] = process.poll()
                if process.returncode is not None:
                    record["termination_signal"] = -process.returncode if process.returncode < 0 else None
            except (OSError, ValueError, subprocess.TimeoutExpired) as error:
                record["cleanup_complete"] = False
                record_error(record, error, "cleanup_error" if "measurement_error" in record else "measurement_error")
        if record.get("job_cgroup_path") is not None and not record["measurement_complete"]:
            try:
                sample_job(record, cgroup_location(), final=True)
                if record.get("cleanup_complete") is False:
                    record["memory_events_final"] = False
            except (OSError, ValueError, KeyError) as error:
                record_error(record, error,
                             "final_measurement_error" if "measurement_error" in record else "measurement_error")
        if supervisor is not None:
            record["descendant_exit_codes"] = supervisor.exit_codes
            try:
                supervisor.close()
            except (OSError, ValueError) as error:
                record_error(record, error, "cleanup_error" if "measurement_error" in record else "measurement_error")
        for number, handler in previous.items():
            signal.signal(number, handler)
        record.update(finished=utc(), workload_wall_seconds=time.monotonic() - before)
        if not record["measurement_complete"]:
            record["status"] = "incomplete"
            record["job_peak_upper_bound_bytes"] = None
        accepted = save(record, args.out)
    if interrupted is not None:
        return 128 + interrupted
    code = record["exit_code"]
    return code if code and code > 0 else 128 - code if code else 0 if accepted else 1


def finish_job(record, output):
    record["memory_events_final"] = False
    try:
        location = cgroup_location()
        record["runner_ram_bytes"] = runner_memory(location)
        sample_job(record, location, final=True)
    except (OSError, ValueError, KeyError) as error:
        record_error(record, error)
    if not record.get("measurement_complete"):
        record["status"] = "incomplete"
        record["job_peak_upper_bound_bytes"] = None
    record["setup_finished"] = utc()
    return not save(record, output)


def inside(args):
    if args.memory_max is not None:
        memory_bounded(args.memory_max, require=True)
    if args.signal_mask is not None:
        mask = [int(number) for number in args.signal_mask.split(",") if number]
        signal.pthread_sigmask(signal.SIG_SETMASK, mask)
        os.execvp(args.command[0], args.command)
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
        maximum = getattr(args, "memory_max", None)
        if maximum is not None and (type(maximum) is not int or maximum <= 0):
            raise ValueError("memory ceiling must be a positive byte count")
        if maximum is not None:
            require_hierarchical_events(cgroup_location())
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
                if maximum is not None:
                    child[2:2] = ["--memory-max", str(maximum)]
                    record["requested_memory_max_bytes"] = maximum
                scope = ["systemd-run", "--quiet", "--scope", "--expand-environment=no",
                         "--description=Axiom CI workload", "--unit=" + unit, "--slice=" + owned_slice,
                         "--property=MemoryAccounting=yes"]
                if maximum is not None:
                    scope += ["--property=MemoryMax=" + str(maximum), "--property=MemorySwapMax=0"]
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
                            if maximum is not None:
                                memory_bounded(maximum, child_peak.parent, require=True)
                                limits = memory_limits(child_peak.parent)
                                record.update(workload_memory_max_bytes=limits["memory.max"],
                                              workload_memory_swap_max_bytes=limits["memory.swap.max"],
                                              workload_memory_limit_verified=True)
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
                if maximum is not None and any(record["memory_events"].get(name, 0)
                        for name in ("oom", "oom_kill", "oom_group_kill")):
                    record["status"] = "failed"
                    record["memory_limit_exceeded"] = True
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
            record["job_peak_upper_bound_bytes"] = None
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
    backend = parser.add_mutually_exclusive_group()
    backend.add_argument("--system-scope", action="store_true")
    backend.add_argument("--job-cgroup", action="store_true")
    parser.add_argument("--inside", action="store_true")
    parser.add_argument("--signal-mask", help=argparse.SUPPRESS)
    parser.add_argument("--socket", type=Path)
    parser.add_argument("--finish", action="store_true")
    parser.add_argument("--memory-max", type=int, help="positive byte ceiling for an owned scope, with swap disabled")
    parser.add_argument("command", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    if args.memory_max is not None and (args.memory_max <= 0 or args.job_cgroup or args.finish or args.reference_unit):
        parser.error("--memory-max requires a positive byte count and an owned scope command")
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
        if record.get("coverage") == "job-cgroup-inclusive":
            return finish_job(record, args.out)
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
    return observe_job(args) if args.job_cgroup else observe(args)


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (OSError, ValueError, KeyError, subprocess.TimeoutExpired) as error:
        print("resource measurement is unavailable: " + json.dumps(error_details(error), sort_keys=True), file=sys.stderr)
        raise SystemExit(1)
