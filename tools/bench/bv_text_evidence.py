#!/usr/bin/env python3
"""Reference evidence and resumable whole-file census for dormant BV preparation."""

import argparse
import concurrent.futures
import json
import os
import random
import shutil
import subprocess
import threading
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
FIXTURES = HERE.parent.parent / "crates/axiom-smt/tests/fixtures/bv-text"
UNARY = ["bvnot", "bvneg", "bvnego"]
BINARY = "bvand bvor bvxor bvnand bvnor bvxnor bvadd bvsub bvmul bvudiv bvurem bvsdiv bvsrem bvsmod bvshl bvlshr bvashr bvcomp bvult bvule bvugt bvuge bvslt bvsle bvsgt bvsge bvuaddo bvsaddo bvusubo bvssubo bvumulo bvsmulo bvsdivo".split()
PREDICATES = set("bvnego bvult bvule bvugt bvuge bvslt bvsle bvsgt bvsge bvsgt bvsge bvuaddo bvsaddo bvusubo bvssubo bvumulo bvsmulo bvsdivo".split())
CORE = ["not", "and", "or", "xor", "=>", "=", "distinct", "ite"]
INDEXED = ["extract", "repeat", "zero_extend", "sign_extend", "rotate_left", "rotate_right"]
ASSOCIATIVE = ["concat", "bvand", "bvor", "bvxor", "bvadd", "bvmul"]
SEED = 0x6B76
MEMORY_KB = 16000000
SOLVER_SECONDS = 120
FILE_SECONDS = 300
TEST_PREFIX = "elaboration::bv_syntax::driver::"


def bounded(argv, seconds):
    return ["bash", "-c", f'ulimit -v {MEMORY_KB}; exec "$@"', "bounded",
            "timeout", "-s", "KILL", str(seconds)] + list(map(str, argv))


def solver(path, name, script, output):
    flags = ["--lang", "smt2", "--incremental"] if name == "cvc5" else ["-in"]
    script_path = output.with_suffix(".smt2")
    script_path.write_text(script)
    with output.open("w") as log, script_path.open() as source:
        result = subprocess.run(bounded([path] + flags, SOLVER_SECONDS),
                                stdin=source, stdout=log, stderr=subprocess.STDOUT)
    text = output.read_text()
    answers = [line.strip() for line in text.splitlines()
               if line.strip() in {"sat", "unsat", "unknown"}]
    return {"exit": result.returncode, "answers": answers,
            "error": "(error" in text or "Parse Error" in text}


def generate(count=1500, mode="terms"):
    if mode == "wide":
        from bv_wide_problems import generate_problems
        return generate_problems(count)
    if mode == "problems":
        from bv_lower_problems import generate_problems
        return generate_problems(count)
    if mode != "terms":
        raise ValueError("unknown generation mode")
    rng = random.Random(SEED)
    vocabulary = CORE + UNARY + BINARY + ["concat"] + INDEXED
    rows = []
    for index in range(count):
        op = vocabulary[index % len(vocabulary)]
        width = rng.choice(list(range(1, 13)) + [33, 64, 65, 100])
        literal = lambda: f"(_ bv{rng.getrandbits(width)} {width})"
        a, b, c = literal(), literal(), literal()
        prefix = ""
        if index % 7 == 0:
            a = f"(let ((x {a}) (y {b})) (let ((x y) (y x)) (bvsub x y)))"
        if index % 11 == 0:
            b = f"(let ((x {b})) (let ((x {c})) x))"
        if index % 13 == 0:
            prefix = f"(define-fun f ((p (_ BitVec {width}))) (_ BitVec {width}) (bvsub p p))"
            a = f"(let ((d (f {a}))) (bvadd d d))"
        if op in CORE:
            args = {"not": "true", "and": "true false true",
                    "or": "false true false", "xor": "true false true",
                    "=>": "false true false", "=": f"{a} {b} {c}",
                    "distinct": f"{a} {b} {c}", "ite": f"true {a} {b}"}[op]
            original = f"({op} {args})"
            boolean = op != "ite"
        elif op in UNARY:
            original = f"({op} {a})"
            boolean = op in PREDICATES
        elif op in BINARY:
            original = f"({op} {a} {b}" + (f" {c}" if op in ASSOCIATIVE and index % 3 == 0 else "") + ")"
            boolean = op in PREDICATES
        elif op == "concat":
            original = f"(concat {a} {b} {c})"
            boolean = False
        else:
            indices = f"{width-1} 0" if op == "extract" else str(rng.randrange(1, 4) if op == "repeat" else rng.randrange(0, 8))
            original = f"((_ {op} {indices}) {a})"
            boolean = False
        rows.append({"prefix": prefix, "original": original, "boolean": boolean,
                     "operator": op, "width": width})
    return rows


def print_terms(binary, rows, directory):
    source, output = directory / "terms.tsv", directory / "printed.tsv"
    source.write_text("".join(r["prefix"] + "\t" + r["original"] + "\n" for r in rows))
    env = os.environ.copy()
    env.update(BV_TEXT_TERMS=str(source), BV_TEXT_PRINTED=str(output))
    with (directory / "printer.log").open("w") as log:
        result = subprocess.run(bounded([binary, TEST_PREFIX + "print_sample",
                                         "--exact", "--ignored"], FILE_SECONDS),
                                env=env, stdout=log, stderr=subprocess.STDOUT)
    if result.returncode:
        raise RuntimeError("printer failed; see " + str(directory / "printer.log"))
    printed = output.read_text().splitlines()
    if len(printed) != len(rows):
        raise RuntimeError("printer row count mismatch")
    for row, line in zip(rows, printed):
        f = line.split("\t", 2)
        if f[0] != "OK":
            raise RuntimeError(line)
        row["printed"] = f[2]


def confirm(args):
    directory = Path(args.output).resolve()
    directory.mkdir(parents=True, exist_ok=True)
    rows = generate(args.count)
    print_terms(args.binary, rows, directory)
    for name in ["cvc5", "z3"]:
        path = getattr(args, name) or os.environ.get("AXIOM_BENCH_" + name.upper())
        if not path:
            raise RuntimeError("pass --" + name + " or set AXIOM_BENCH_" + name.upper())
        for start in range(0, len(rows), 50):
            batch = rows[start:start+50]
            commands = ["(set-logic QF_BV)"]
            for row in batch:
                relation = "xor" if row["boolean"] else "distinct"
                commands += ["(push 1)", row["prefix"],
                             "(assert (" + relation + " " + row["original"] + " " + row["printed"] + "))",
                             "(check-sat)", "(pop 1)"]
            result = solver(path, name, "\n".join(commands), directory / f"{name}-{start}.log")
            if result["error"] or len(result["answers"]) != len(batch):
                raise RuntimeError(f"{name} batch {start}: {result}")
            for row, answer in zip(batch, result["answers"]):
                row[name] = answer
        print(name, sum(r[name] == "unsat" for r in rows), "of", len(rows), flush=True)
    (directory / "generated.json").write_text(json.dumps({"seed": SEED, "rows": rows}, separators=(",", ":")))
    if args.fixture:
        fields = ["prefix", "original", "printed", "cvc5", "z3"]
        Path(args.fixture).write_text("".join("\t".join(str(r[f]) for f in fields) + "\n" for r in rows))


def malformed(args):
    directory = Path(args.output).resolve()
    directory.mkdir(parents=True, exist_ok=True)
    rows = []
    for index, line in enumerate((FIXTURES / "malformed.tsv").read_text().splitlines()):
        script, kind, start, end = line.split("\t")
        row = {"index": index, "script": script, "kind": kind, "start": int(start), "end": int(end)}
        for name in ["cvc5", "z3"]:
            path = getattr(args, name) or os.environ.get("AXIOM_BENCH_" + name.upper())
            if not path:
                raise RuntimeError("missing solver " + name)
            row[name] = solver(path, name, script + "\n", directory / f"{name}-{index}.log")
        rows.append(row)
    (directory / "malformed.json").write_text(json.dumps(rows, indent=2))
    print("both error", sum(r["cvc5"]["error"] and r["z3"]["error"] for r in rows),
          "of", len(rows), flush=True)


def library(args):
    directory = Path(args.output).resolve()
    directory.mkdir(parents=True, exist_ok=True)
    done_path = directory / "library.tsv"
    paths = Path(args.paths).read_text().splitlines()
    done = {line.split("\t", 1)[0] for line in done_path.read_text().splitlines()} if done_path.exists() else set()
    pending = [(index, path) for index, path in enumerate(paths) if path not in done]
    lock = threading.Lock()
    start_all = time.monotonic()
    active = set()
    finished = threading.Event()
    meter = {"aggregate_peak_kb": 0, "sample_interval_seconds": 0.02,
             "start_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())}
    def resident(pid):
        pending, seen, total = [pid], set(), 0
        while pending:
            child = pending.pop()
            if child in seen:
                continue
            seen.add(child)
            try:
                proc = Path("/proc") / str(child)
                for line in (proc / "status").read_text().splitlines():
                    if line.startswith("VmRSS:"):
                        total += int(line.split()[1])
                pending.extend(map(int, (proc / "task" / str(child) / "children").read_text().split()))
            except (FileNotFoundError, ProcessLookupError):
                pass
        return total
    def sample():
        while not finished.wait(meter["sample_interval_seconds"]):
            with lock:
                pids = list(active)
            total = resident(os.getpid()) if not pids else sum(resident(pid) for pid in pids)
            if pids:
                try:
                    for line in Path("/proc/self/status").read_text().splitlines():
                        if line.startswith("VmRSS:"):
                            total += int(line.split()[1])
                except FileNotFoundError:
                    pass
            meter["aggregate_peak_kb"] = max(meter["aggregate_peak_kb"], total)
    monitor = threading.Thread(target=sample)
    monitor.start()
    def run(item):
        index, path = item
        stem = directory / f"file-{index}"
        source, output = stem.with_suffix(".paths"), stem.with_suffix(".tsv")
        source.write_text(path + "\n")
        if output.exists():
            output.unlink()
        env = os.environ.copy()
        env.update(BV_TEXT_PATHS=str(source), BV_TEXT_OUTPUT=str(output))
        clock = stem.with_suffix(".time")
        time_binary = shutil.which("time")
        if not time_binary:
            raise RuntimeError("GNU time is required")
        command = bounded([time_binary, "-f", "%e\t%M\t%x", "-o", clock,
                           args.binary, TEST_PREFIX + "whole_file_sample",
                           "--exact", "--ignored"], FILE_SECONDS)
        begin = time.monotonic()
        with stem.with_suffix(".log").open("w") as log:
            result = subprocess.Popen(command, env=env, stdout=log, stderr=subprocess.STDOUT)
            with lock:
                active.add(result.pid)
            try:
                result.wait()
            finally:
                with lock:
                    active.discard(result.pid)
        seconds = time.monotonic() - begin
        metric_lines = clock.read_text().splitlines() if clock.exists() else []
        metric = metric_lines[-1].split("\t") if metric_lines and "\t" in metric_lines[-1] else []
        peak = int(metric[1]) if metric else 0
        if output.exists() and output.stat().st_size:
            row = output.read_text().rstrip("\n")
        else:
            text = stem.with_suffix(".log").read_text()
            if seconds >= FILE_SECONDS - 1:
                reason = "time"
            elif "memory allocation" in text or "out of memory" in text:
                reason = "memory"
            else:
                reason = "process exit " + str(result.returncode)
            row = f"{path}\tSTOPPED\t0\t0\t0\t\t{reason}"
        with lock, done_path.open("a") as out:
            out.write(row + f"\t{seconds:.6f}\t{peak}\n")
            out.flush()
    try:
        with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
            for index, _ in enumerate(pool.map(run, pending), 1):
                if index % 500 == 0:
                    print(index + len(done), "of", len(paths), "seconds",
                          round(time.monotonic() - start_all), flush=True)
    finally:
        finished.set()
        monitor.join()
        meter["wall_seconds"] = time.monotonic() - start_all
        meter["end_utc"] = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
        (directory / "resources.json").write_text(json.dumps(meter, indent=2))
    print("finished", len(paths), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["confirm", "malformed", "library"])
    parser.add_argument("--binary")
    parser.add_argument("--output", required=True)
    parser.add_argument("--paths")
    parser.add_argument("--count", type=int, default=1500)
    parser.add_argument("--fixture")
    parser.add_argument("--cvc5")
    parser.add_argument("--z3")
    args = parser.parse_args()
    {"confirm": confirm, "malformed": malformed, "library": library}[args.mode](args)


if __name__ == "__main__":
    main()
