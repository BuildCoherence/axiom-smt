#!/usr/bin/env python3
"""Compare QF_UF user instructions, answers and search counters."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

import runtime


KEYS = ("decisions", "propagations", "conflicts", "restarts", "reductions", "mode-switches",
        "rephases", "learned-clauses", "theory-conflicts", "theory-propagations")
TIMEOUT_SECONDS = 200


def compare(base: Path, cand: Path, variant: str, set_file: Path, cpus: list[str]) -> int:
    locations = runtime.load()
    root = locations.instructions(variant)
    perf = shutil.which("perf")
    if not perf:
        raise ValueError("perf is unavailable in the bench shell")
    instances = [line.strip() for line in set_file.read_text().splitlines()
                 if line.strip() and not line.startswith("#")]
    if not instances or not cpus:
        raise ValueError("instruction set and CPU list must be nonempty")
    for name in instances:
        if Path(name).is_absolute() or ".." in Path(name).parts or not (root / name).is_file():
            raise ValueError(f"instruction input missing or invalid: {name}")
    environment = runtime.solver_env()
    scratch = locations.state / "landing-checks"
    scratch.mkdir(parents=True, exist_ok=True)

    def instructions(binary, path, cpu):
        with tempfile.TemporaryDirectory(prefix="instructions-", dir=scratch) as temporary:
            output = Path(temporary) / "perf.csv"
            result = subprocess.run(
                ["taskset", "-c", cpu, perf, "stat", "-x", ";", "-e", "instructions:u", "-o",
                 str(output), "--", str(binary), "--competition", str(path)],
                stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, timeout=TIMEOUT_SECONDS, env=environment)
            answer = result.stdout.strip().split()[-1].decode() if result.stdout.strip() else "?"
            count = None
            if output.is_file():
                for line in output.read_text().splitlines():
                    fields = line.split(";")
                    if len(fields) > 2 and fields[2].startswith("instructions"):
                        value = re.sub(r"[^0-9]", "", fields[0])
                        count = int(value) if value else None
            return answer, count

    def counters(binary, path, cpu):
        result = subprocess.run(["taskset", "-c", cpu, str(binary), "--stats", str(path)],
                                capture_output=True, timeout=TIMEOUT_SECONDS, env=environment)
        return {key: int(float(value)) for key, value in re.findall(
            r":([a-z-]+) ([0-9.]+)", result.stderr.decode("utf-8", "replace")) if key in KEYS}

    def run(job):
        index, name = job
        cpu = cpus[index % len(cpus)]
        path = root / name
        b_ans, b_instr = instructions(base, path, cpu)
        c_ans, c_instr = instructions(cand, path, cpu)
        return name, b_ans, c_ans, b_instr, c_instr, counters(base, path, cpu), counters(cand, path, cpu)

    queues = [list(enumerate(instances))[index::len(cpus)] for index in range(len(cpus))]
    def worker(queue):
        return [run(job) for job in queue]
    with ThreadPoolExecutor(len(cpus)) as pool:
        results = [row for batch in pool.map(worker, queues) for row in batch]
    counter_diff, ans_diff, over, missing = [], [], [], []
    base_total = cand_total = 0
    for name, b_ans, c_ans, b_instr, c_instr, b_cnt, c_cnt in results:
        if b_instr is None or c_instr is None:
            missing.append(name)
            continue
        base_total += b_instr
        cand_total += c_instr
        if (b_ans, c_ans) not in (("sat", "sat"), ("unsat", "unsat"), ("incomplete", "incomplete")):
            ans_diff.append((name, b_ans, c_ans))
        if b_cnt != c_cnt:
            counter_diff.append((name, b_cnt, c_cnt))
        if c_instr > b_instr * 1.002:
            over.append((c_instr - b_instr, name, b_instr, c_instr))
    delta = f"{(cand_total / base_total - 1) * 100:+.4f}%" if base_total else "unavailable"
    print(f"variant {variant}: instances {len(instances)} missing {len(missing)}")
    print(f"  base instructions {base_total:,}  cand instructions {cand_total:,}  delta {delta}  (cand-base {cand_total - base_total:+,})")
    print(f"  answers differ: {len(ans_diff)}")
    for name, before, after in ans_diff[:10]:
        print(f"    {name}: base {before} cand {after}")
    print(f"  counters differ: {len(counter_diff)}")
    for name, before, after in counter_diff[:10]:
        diff = {key: (before.get(key), after.get(key)) for key in set(before) | set(after) if before.get(key) != after.get(key)}
        print(f"    {name}: {diff}")
    print(f"  candidate instructions more than 0.2% higher: {len(over)}")
    for difference, name, before, after in sorted(over, reverse=True)[:20]:
        print(f"    {name}: base {before:,} cand {after:,} +{difference:,} ({(after / before - 1) * 100:+.3f}%)")
    if not base_total:
        print("instruction gate: FAILED no usable user-instruction counts", file=sys.stderr)
        return 1
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("variant")
    parser.add_argument("set_file", type=Path)
    parser.add_argument("cpus")
    args = parser.parse_args()
    try:
        return compare(args.base.resolve(), args.candidate.resolve(), args.variant, args.set_file, args.cpus.split(","))
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        print(f"instruction gate: FAILED {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
