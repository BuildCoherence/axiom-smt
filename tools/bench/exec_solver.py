#!/usr/bin/env python3
"""Replace BenchExec's inherited environment before executing the solver."""

import json
import os
from pathlib import Path
import sys


def exec_request(request_path):
    request = json.loads(Path(request_path).read_text())
    marker = Path(request_path).with_name("tool.cgroup")
    descriptor = os.open(marker, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
    with os.fdopen(descriptor, "w") as output:
        json.dump({"pid": os.getpid(), "membership": Path("/proc/self/cgroup").read_text()}, output)
    os.execve(request["argv"][0], request["argv"], request["env"])


if __name__ == "__main__":
    exec_request(sys.argv[1])
