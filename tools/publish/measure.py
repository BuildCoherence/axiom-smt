#!/usr/bin/env python3
"""Measure a CI workload with the kernel's aggregate cgroup peak."""

import argparse
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import subprocess
import sys
import time
import uuid


CGROUP = Path("/sys/fs/cgroup")
PRESERVE = ("HOME", "PATH", "NIX_REMOTE", "CARGO_BUILD_JOBS", "CARGO_PROFILE_TEST_OPT_LEVEL",
            "CARGO_PROFILE_TEST_INCREMENTAL", "CARGO_PROFILE_TEST_DEBUG", "AXIOM_SMT_DATA", "AXIOM_SMT_STATE",
            "DENY_TERMS", "GITHUB_EVENT_NAME", "GITHUB_EVENT_PATH", "NEEDS_JSON", "CI", "GITHUB_ACTIONS")


def memory_total(path=Path("/proc/meminfo")):
    for line in path.read_text().splitlines():
        if line.startswith("MemTotal:"):
            return int(line.split()[1]) * 1024
    raise ValueError("physical RAM is unavailable")


def cgroup_peak(proc=Path("/proc/self/cgroup"), mount=CGROUP):
    for line in proc.read_text().splitlines():
        if line.startswith("0::"):
            relative = Path(line[3:].lstrip("/"))
            if ".." in relative.parts:
                raise ValueError("invalid cgroup path")
            path = mount / relative / "memory.peak"
            if path.is_file():
                return path
    raise ValueError("cgroup v2 memory.peak is unavailable")


def peak(path):
    value = int(path.read_text().strip())
    if value < 0:
        raise ValueError("invalid cgroup peak")
    return value


def utc():
    return datetime.now(timezone.utc).isoformat().replace("+00:00", "Z")


def combined(record, setup_peak):
    record["setup_cgroup_peak_bytes"] = setup_peak
    record["job_peak_upper_bound_bytes"] = (
        setup_peak + record["workload_tree_peak_bytes"] if setup_peak is not None else None)
    record["coverage"] = "disjoint-cgroup-upper-bound" if setup_peak is not None else "workload-only"
    return record


def save(record, output):
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(record, indent=2) + "\n")
    print("resources: " + json.dumps(record, sort_keys=True), flush=True)
    bound = record["job_peak_upper_bound_bytes"] or record["workload_tree_peak_bytes"]
    return bound < record["runner_ram_bytes"]


def inside(args):
    measured = cgroup_peak()
    peak(measured)
    started = utc()
    before = time.monotonic()
    code = subprocess.run(args.command).returncode
    wall = time.monotonic() - before
    workload_peak = peak(measured)
    job_peak = peak(args.job_peak) if args.job_peak and args.job_peak.is_file() else None
    total = memory_total()
    record = {"schema": "axiom-ci-resources/1", "started": started, "finished": utc(),
              "workload_wall_seconds": wall, "workload_tree_peak_bytes": workload_peak,
              "runner_ram_bytes": total, "exit_code": code}
    if not save(combined(record, job_peak), args.out):
        return 1
    return code if code >= 0 else 128 - code


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--system-scope", action="store_true")
    parser.add_argument("--inside", action="store_true")
    parser.add_argument("--finish", action="store_true")
    parser.add_argument("--job-peak", type=Path)
    parser.add_argument("command", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    if args.finish:
        record = json.loads(args.out.read_text())
        try:
            setup_peak = peak(cgroup_peak())
        except ValueError:
            setup_peak = None
        record["setup_finished"] = utc()
        return not save(combined(record, setup_peak), args.out)
    if args.command[:1] == ["--"]:
        args.command.pop(0)
    if not args.command:
        parser.error("a command is required")
    if args.inside:
        return inside(args)
    args.out = args.out.resolve()
    try:
        parent_peak = cgroup_peak()
    except ValueError:
        parent_peak = None
    child = [sys.executable, str(Path(__file__).resolve()), "--inside", "--out", str(args.out)]
    if parent_peak:
        child += ["--job-peak", str(parent_peak)]
    child += ["--", *args.command]
    scope = ["systemd-run", "--quiet", "--scope", "--expand-environment=no",
             "--unit=axiom-ci-" + uuid.uuid4().hex, "--property=MemoryAccounting=yes"]
    if args.system_scope:
        preserved = ",".join(name for name in PRESERVE if name in os.environ)
        scope = ["sudo", "-n", "--preserve-env=" + preserved, *scope,
                 "--uid=" + str(os.getuid()), "--gid=" + str(os.getgid())]
    else:
        scope += ["--user"]
    return subprocess.run([*scope, *child]).returncode


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (OSError, ValueError) as error:
        print(f"resource measurement: {error}", file=sys.stderr)
        raise SystemExit(1)
