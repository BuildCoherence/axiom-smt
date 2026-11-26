"""Capability prerequisites for live benchmark integration tests."""

from functools import wraps
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import unittest
from unittest.mock import patch
from typing import Any, Callable, Sequence

import core_lease
import run

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "gate"))
from landing.runtime import lease_environment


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
            env=environment, stdin=subprocess.DEVNULL, capture_output=True, timeout=3)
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
        if path == Path("/proc/self/cgroup") or any(root == path or root in path.parents
                for root in (Path("/sys/fs/cgroup"), Path("/sys/devices/system/cpu"))):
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
        return cgroup_guarded(self, *args, **kwargs)
    return guarded
