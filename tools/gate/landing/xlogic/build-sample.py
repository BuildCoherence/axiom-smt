#!/usr/bin/env python3
"""Build a deterministic cross-logic answer sample from selection inputs."""
import collections
import concurrent.futures as cf
import hashlib
import json
import pathlib
import random
import re
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import runtime

ROOT = runtime.load().cross_logic
BINARY = sys.argv[1]
PER_LOGIC, CANDIDATES = 24, 60
CORES = sys.argv[2].split(",")
STATUS = re.compile(rb"\(set-info :status (sat|unsat)\)")


def candidates(logic_dir):
    families = collections.defaultdict(list)
    for f in sorted(logic_dir.rglob("*.smt2")):
        families[f.relative_to(logic_dir).parts[0]].append(f)
    rng = random.Random(f"xlogic-{logic_dir.name}")
    for files in families.values():
        rng.shuffle(files)
    order, queues = [], list(families.values())
    while queues and len(order) < CANDIDATES * 4:
        for q in queues:
            if q:
                order.append(q.pop())
        queues = [q for q in queues if q]
    picked = []
    for f in order:
        if f.stat().st_size > 2_000_000:
            continue
        m = STATUS.search(f.read_bytes()[:20000])
        picked.append((f, m.group(1).decode() if m else None))
        if len(picked) == CANDIDATES:
            break
    return picked


def run(job):
    index, (path, status) = job
    proc = subprocess.run(["timeout", "-s", "9", "10", "taskset", "-c", CORES[index % len(CORES)], BINARY, "--competition", str(path)],
                          capture_output=True, text=True, env=runtime.solver_env())
    answer = proc.stdout.strip().split("\n")[0] if proc.stdout.strip() else ""
    return str(path), status, answer


jobs = []
for logic_dir in sorted(p for p in ROOT.iterdir() if p.is_dir()):
    jobs += [(logic_dir.name, c) for c in candidates(logic_dir)]
kept = collections.defaultdict(list)
wrong = []
with cf.ThreadPoolExecutor(4) as pool:
    for (logic, _), (path, status, answer) in zip(jobs, pool.map(run, enumerate(c for _, c in jobs))):
        if answer in ("sat", "unsat") and status and answer != status:
            wrong.append(dict(path=str(pathlib.Path(path).relative_to(ROOT)), status=status, answer=answer))
        elif answer in ("sat", "unsat") and status in (answer, None) and len(kept[logic]) < PER_LOGIC:
            kept[logic].append(dict(path=str(pathlib.Path(path).relative_to(ROOT)), status=status,
                                    sha256=hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()))
sample = [dict(logic=l, **r) for l, rows in sorted(kept.items()) for r in rows]
json.dump(dict(root="AXIOM_SMT_DATA/selection-2026/non-incremental", files=sample,
               head_wrong=wrong), open(HERE / "sample.json", "w"), indent=1)
print(json.dumps(dict(logics=len(kept), files=len(sample), candidates=len(jobs), head_wrong=len(wrong))))
