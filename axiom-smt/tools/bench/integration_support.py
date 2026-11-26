"""Capability prerequisites for live benchmark integration tests."""

import ctypes
from dataclasses import replace
import errno
from functools import wraps
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch
from typing import Any, Callable, Sequence

import core_lease
import run

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "gate"))
from landing.runtime import lease_environment


_CAPABILITY_PROBE_SECONDS = 3
_MS_REC = 16384
_MS_PRIVATE = 262144
_UNAVAILABLE_FILESYSTEM_ERRNOS = frozenset({errno.ENOENT, errno.ENOTDIR, errno.EACCES, errno.EPERM})


_CAPABILITY_REFUSALS = (
    "cgroup v2 membership unavailable",
    "CPU/memory cgroup controllers unavailable",
    "CPU/memory delegation requires a reachable user systemd bus",
    "systemctl unavailable for user bus preflight",
    "user systemd bus unavailable for BenchExec cgroup scope",
    "host physical memory below 30 GB",
    "requested CPUs outside delegated cpuset",
    "parent memory.max below 30 GB",
    "parent cpu.max below requested physical-core count",
)


def distinct_allowed_cores(count: int) -> tuple[int, ...]:
    allowed = os.sched_getaffinity(0)
    selected = [min(allowed.intersection(core["cpus"]))
                for core in core_lease.read_topology().values()
                if allowed.intersection(core["cpus"])]
    if len(selected) < count:
        raise unittest.SkipTest(f"integration requires {count} distinct allowed physical cores")
    return tuple(selected[:count])


def _require_user_bus(environment: dict[str, str]) -> None:
    busctl = shutil.which("busctl")
    if busctl is None:
        raise unittest.SkipTest("user cgroup integration unavailable: busctl probe")
    try:
        probe = subprocess.run(
            [busctl, "--address=" + environment["DBUS_SESSION_BUS_ADDRESS"],
             "--auto-start=no", "--timeout=2", "call", "org.freedesktop.systemd1",
             "/org/freedesktop/systemd1", "org.freedesktop.DBus.Peer", "Ping"],
            env=environment, stdin=subprocess.DEVNULL, capture_output=True, timeout=_CAPABILITY_PROBE_SECONDS)
    except subprocess.TimeoutExpired as error:
        raise unittest.SkipTest("user cgroup integration unavailable: user bus response") from error
    if probe.returncode != 0:
        raise unittest.SkipTest("user cgroup integration unavailable: selected user bus unreachable")


def _capability_environment(cores: Sequence[int]) -> dict[str, str]:
    try:
        environment = lease_environment()
    except ValueError as error:
        if str(error).startswith("user bus unavailable:"):
            raise unittest.SkipTest("user cgroup integration unavailable: owned user runtime/bus") from error
        raise
    _require_user_bus(environment)
    try:
        run.cgroup_preflight(list(cores), environment)
    except RuntimeError as error:
        message = str(error)
        for reason in _CAPABILITY_REFUSALS:
            if message == reason or message.startswith(reason + ":"):
                raise unittest.SkipTest("user cgroup integration unavailable: " + reason) from error
        if re.fullmatch(r"CPU [0-9]+ is outside effective affinity", message):
            raise unittest.SkipTest("user cgroup integration unavailable: required CPU affinity") from error
        raise
    except OSError as error:
        path = Path(error.filename or "")
        if error.errno in _UNAVAILABLE_FILESYSTEM_ERRNOS and (
                path == Path("/proc/self/cgroup") or any(root == path or root in path.parents
                for root in (Path("/sys/fs/cgroup"), Path("/sys/devices/system/cpu")))):
            raise unittest.SkipTest("user cgroup integration unavailable: cgroup/topology filesystem") from error
        raise
    except subprocess.TimeoutExpired as error:
        raise unittest.SkipTest("user cgroup integration unavailable: user manager response") from error
    return environment


def requires_user_cgroups(method: Callable[..., Any]) -> Callable[..., Any]:
    @wraps(method)
    def guarded(self: unittest.TestCase, *args: Any, **kwargs: Any) -> Any:
        limits = getattr(self, "limits", None)
        cores = (limits.physical_cores if limits is not None else
                 getattr(self, "CORES", None) or distinct_allowed_cores(1))
        environment = _capability_environment(cores)
        with patch.dict(os.environ, {key: environment[key] for key in
                        ("XDG_RUNTIME_DIR", "DBUS_SESSION_BUS_ADDRESS")}):
            return method(self, *args, **kwargs)
    return guarded


def requires_proof_cgroups(method: Callable[..., Any]) -> Callable[..., Any]:
    cgroup_guarded = requires_user_cgroups(method)

    @wraps(method)
    def guarded(self: unittest.TestCase, *args: Any, **kwargs: Any) -> Any:
        if not hasattr(os, "pidfd_open") or not hasattr(signal, "pidfd_send_signal"):
            raise unittest.SkipTest("proof integration unavailable: pidfd group cleanup")
        kernel = tuple(int(part) for part in os.uname().release.split(".")[:2])
        if kernel < (6, 9):
            raise unittest.SkipTest("proof integration unavailable: kernel 6.9 pidfd group cleanup")
        limits = getattr(self, "limits", None)
        if limits is not None:
            cores = distinct_allowed_cores(len(limits.physical_cores))
            self.limits = replace(limits, physical_cores=cores)
        try:
            return cgroup_guarded(self, *args, **kwargs)
        finally:
            if limits is not None:
                self.limits = limits
    return guarded


def _private_mount_probe(directory: Path) -> dict[str, Any]:
    libc = ctypes.CDLL(None, use_errno=True)
    libc.mount.argtypes = [ctypes.c_char_p, ctypes.c_char_p, ctypes.c_char_p,
                          ctypes.c_ulong, ctypes.c_char_p]
    libc.mount.restype = ctypes.c_int
    libc.umount2.argtypes = [ctypes.c_char_p, ctypes.c_int]
    libc.umount2.restype = ctypes.c_int
    uid, gid = os.getuid(), os.getgid()
    stage = "unshare"
    try:
        os.unshare(os.CLONE_NEWUSER | os.CLONE_NEWNS)
        stage = "user-map"
        (Path("/proc/self/uid_map")).write_text(f"0 {uid} 1\n")
        stage = "group-map"
        groups = Path("/proc/self/setgroups")
        if groups.exists():
            groups.write_text("deny\n")
        (Path("/proc/self/gid_map")).write_text(f"0 {gid} 1\n")
        stage = "private-propagation"
        if libc.mount(None, b"/", None, _MS_REC | _MS_PRIVATE, None):
            raise OSError(ctypes.get_errno(), "private mount propagation")
        stage = "tmpfs-mount"
        target = os.fsencode(directory)
        if libc.mount(b"tmpfs", target, b"tmpfs", 0,
                      b"size=1048576,nr_inodes=128,mode=0700"):
            raise OSError(ctypes.get_errno(), "private tmpfs mount")
        stage = "tmpfs-unmount"
        if libc.umount2(target, 0):
            raise OSError(ctypes.get_errno(), "private tmpfs unmount")
    except OSError as error:
        return {"available": False, "stage": stage, "errno": error.errno}
    return {"available": True}


def _require_private_mounts() -> None:
    if sys.platform != "linux":
        raise unittest.SkipTest("private mount integration unavailable: Linux namespaces")
    code = ("import json,sys; from pathlib import Path; "
            "from integration_support import _private_mount_probe; "
            "print(json.dumps(_private_mount_probe(Path(sys.argv[1]))))")
    with tempfile.TemporaryDirectory(prefix="integration-private-mount-") as directory:
        result = subprocess.run([sys.executable, "-c", code, directory],
                                cwd=Path(__file__).resolve().parent,
                                stdin=subprocess.DEVNULL, capture_output=True, text=True,
                                timeout=_CAPABILITY_PROBE_SECONDS)
    if result.returncode:
        raise RuntimeError("private mount capability probe failed to execute")
    try:
        record = json.loads(result.stdout)
    except ValueError as error:
        raise RuntimeError("private mount capability probe returned invalid evidence") from error
    if type(record) is dict and set(record) == {"available"} and record["available"] is True:
        return
    if (type(record) is not dict or set(record) != {"available", "stage", "errno"} or
            record["available"] is not False or type(record["stage"]) is not str or
            type(record["errno"]) is not int):
        raise RuntimeError("private mount capability probe returned invalid evidence")
    stage, number = record["stage"], record["errno"]
    if (stage in {"unshare", "user-map", "group-map", "private-propagation", "tmpfs-mount"}
            and number in {errno.EPERM, errno.EACCES}):
        raise unittest.SkipTest("private mount integration unavailable: " + stage + " permission denied")
    if stage == "unshare" and number in {errno.EINVAL, errno.ENOSYS}:
        raise unittest.SkipTest("private mount integration unavailable: kernel namespace support")
    if stage == "tmpfs-mount" and number == errno.ENODEV:
        raise unittest.SkipTest("private mount integration unavailable: tmpfs filesystem")
    raise OSError(number, "private mount capability probe failed at " + stage)


def requires_private_mounts(method: Callable[..., Any]) -> Callable[..., Any]:
    @wraps(method)
    def guarded(self: unittest.TestCase, *args: Any, **kwargs: Any) -> Any:
        _require_private_mounts()
        return method(self, *args, **kwargs)
    return guarded
