#!/usr/bin/env python3
"""Fixed-process, bounded fixtures for the bench adapter's containment checks."""

import json
import os
from pathlib import Path
import subprocess
import sys
import time


BUFFER_BYTES = 32000000
HELPER_SECONDS = 5


def event(path, kind):
    value = {"kind": kind, "pid": os.getpid(), "affinity": sorted(os.sched_getaffinity(0)),
             "cgroup": Path("/proc/self/cgroup").read_text().strip()}
    with os.fdopen(os.open(path, os.O_WRONLY | os.O_CREAT | os.O_APPEND, 0o600), "a") as output:
        output.write(json.dumps(value, sort_keys=True) + "\n")


def helper(mode, evidence):
    event(evidence, "child")
    if mode in ("affinity_tree", "root_exit_tree", "cpu_tree", "wall_tree"):
        descendant = subprocess.Popen([sys.executable, __file__, "grandchild", mode, evidence],
                                      stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL,
                                      stderr=subprocess.DEVNULL, start_new_session=True)
        if mode == "root_exit_tree":
            time.sleep(HELPER_SECONDS)
        else:
            descendant.wait()
    elif mode == "memory_tree":
        allocation = bytearray(BUFFER_BYTES)
        for offset in range(0, len(allocation), 4096):
            allocation[offset] = 1
        event(evidence, "allocated")
        time.sleep(HELPER_SECONDS)
    else:
        time.sleep(1)


def grandchild(mode, evidence):
    event(evidence, "grandchild")
    if mode == "cpu_tree":
        until = time.monotonic() + HELPER_SECONDS
        while time.monotonic() < until:
            pass
    elif mode in ("root_exit_tree", "wall_tree"):
        time.sleep(HELPER_SECONDS)


def memory_current():
    membership = Path("/proc/self/cgroup").read_text().strip().split("::", 1)[1]
    return int((Path("/sys/fs/cgroup") / membership.lstrip("/") / "memory.current").read_text())


def wait_for_events(evidence, kinds, seconds):
    until = time.monotonic() + seconds
    while time.monotonic() < until:
        observed = {json.loads(line)["kind"] for line in Path(evidence).read_text().splitlines()}
        if set(kinds) <= observed:
            return True
        time.sleep(0.01)
    return False


def main():
    mode = sys.argv[1]
    if mode == "nominal":
        print("sat")
    elif mode == "stdin_closed":
        print("unknown" if os.read(0, 1) == b"" else "error")
    elif mode == "crash":
        print("sat")
        return 7
    elif mode == "malformed":
        print("sat\nunsat")
    elif mode in ("affinity_tree", "root_exit_tree", "cpu_tree", "wall_tree"):
        evidence = sys.argv[2]
        event(evidence, "root")
        child = subprocess.Popen([sys.executable, __file__, "child", mode, evidence],
                                 stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL,
                                 stderr=subprocess.DEVNULL, start_new_session=True)
        if mode == "root_exit_tree":
            if not wait_for_events(evidence, ("child", "grandchild"), 0.5):
                return 3
            print("sat")
        else:
            child.wait()
            print("sat")
    elif mode in ("memory_baseline", "memory_tree"):
        evidence = sys.argv[2]
        event(evidence, "root")
        children = [subprocess.Popen([sys.executable, __file__, "child", mode, evidence],
                                     stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL,
                                     stderr=subprocess.DEVNULL)
                    for _ in range(2)]
        if mode == "memory_baseline":
            until = time.monotonic() + 1
            while time.monotonic() < until:
                if sum(json.loads(line)["kind"] == "child" for line in Path(evidence).read_text().splitlines()) == 2:
                    break
                time.sleep(0.01)
            with Path(evidence).open("a") as output:
                output.write(json.dumps({"kind": "baseline", "memory_current": memory_current()}) + "\n")
        for child in children:
            child.wait()
        print("sat")
    elif mode == "child":
        helper(sys.argv[2], sys.argv[3])
    elif mode == "grandchild":
        grandchild(sys.argv[2], sys.argv[3])
    else:
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main())
