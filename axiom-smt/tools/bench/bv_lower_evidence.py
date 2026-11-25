#!/usr/bin/env python3
"""Whole-file decisions, reference models, and a resumable dormant-pipe census."""

import argparse
import concurrent.futures
import hashlib
import json
import os
import re
import subprocess
import threading
import time
from collections import Counter
from pathlib import Path

import bv_text_evidence as text

TEST = "elaboration::bv_syntax::lowering::pipe::whole_files"
MEMORY_KB = 16000000
SOLVER_SECONDS = 120
FILE_SECONDS = 120
DECIDE_SECONDS = 60
CONFIRM_BATCH = 20
MODEL_QUERY = re.compile(r';[^\n]*|"(?:[^"]|"")*"|\|[^|]*\||\(\s*check-sat\s*\)')


def bounded(argv, seconds):
    return ["bash", "-c", f'ulimit -v {MEMORY_KB}; exec "$@"', "bounded",
            "timeout", "-s", "9", str(seconds)] + list(map(str, argv))


def reference(binary, name, script, stem, seconds=SOLVER_SECONDS, core=None, milliseconds=None):
    source = stem.with_suffix(".smt2")
    source.write_text(script)
    flags = ["--lang", "smt2", "--incremental"] if name == "cvc5" else ["-in"]
    if milliseconds is not None:
        flags.append(f"--tlimit={milliseconds}" if name == "cvc5" else f"-t:{milliseconds}")
    output = stem.with_suffix(".log")
    with source.open() as stdin, output.open("w") as stdout:
        command = [binary] + flags
        if core is not None:
            command = ["taskset", "-c", str(core)] + command
        result = subprocess.run(bounded(command, seconds),
                                stdin=stdin, stdout=stdout, stderr=subprocess.STDOUT)
    contents = output.read_text()
    answers = [line.strip() for line in contents.splitlines()
               if line.strip() in {"sat", "unsat", "unknown"}]
    error = "(error" in contents or "Parse Error" in contents or "Exception" in contents
    return {"exit": result.returncode, "answers": answers, "error": error,
            "answer": answers[0] if len(answers) == 1 and not error and result.returncode == 0 else None,
            "log": str(output), "milliseconds": milliseconds}


def invoke(binary, paths, output, decide, seconds, log):
    env = os.environ.copy()
    env.update(BV_LOWER_PATHS=str(paths), BV_LOWER_OUTPUT=str(output),
               BV_LOWER_DECIDE="1" if decide else "0", BV_LOWER_SECONDS=str(seconds))
    with log.open("w") as stdout:
        result = subprocess.run(bounded([binary, TEST, "--exact", "--ignored"], SOLVER_SECONDS),
                                env=env, stdout=stdout, stderr=subprocess.STDOUT)
    return result.returncode


def pipe_row(line):
    path, status, causes, model, reason = line.rstrip("\n").split("\t")
    model = model.replace("\\t", "\t").replace("\\n", "\n").replace("\\r", "\r")
    row = {"path": path, "pipe": status, "causes": causes.split(";") if causes else [],
           "model": model, "reason": reason}
    if reason.startswith("metrics="):
        row["metrics"] = json.loads(reason[len("metrics="):])
    return row

_RESOURCE_MARKERS = ("Exhausted", "Timeout", "TimedOut", "Incomplete",
                     "NodeBudget", "BudgetExceeded")


def row_kind(row):
    """One bucket per fate: the census counts defect apart from resource and refusal."""
    pipe = row["pipe"]
    if pipe in {"sat", "unsat"}:
        return "decided"
    if pipe == "DEFECT":
        return "defect"
    reason = row.get("reason", "")
    if pipe == "STOPPED":
        if (row.get("exit") in {124, 137, -9}
                or reason == "incomplete"
                or any(marker in reason for marker in _RESOURCE_MARKERS)):
            return "resource"
        return "stopped"
    if pipe in {"NOT_ADMITTED_TODAY", "REFUSED_BY_LOWERING"}:
        return "refusal"
    return "stopped"


def undecided_classification(pipe):
    """Defect rows stay a census bucket apart from the not-admitted rows."""
    if pipe == "DEFECT":
        return "defect"
    return "not admitted"


def solvers(args):
    cvc5 = args.cvc5 or os.environ.get("AXIOM_BENCH_CVC5")
    z3 = args.z3 or os.environ.get("AXIOM_BENCH_Z3")
    if not cvc5 or not z3:
        raise ValueError("supply both reference solvers through flags or the environment")
    return cvc5, z3


def bind_model(script, model):
    queries = [match for match in MODEL_QUERY.finditer(script) if match.group().startswith("(")]
    if len(queries) != 1:
        raise ValueError("model confirmation requires one live check-sat command")
    query = queries[0]
    return script[:query.start()] + model + "\n(check-sat)" + script[query.end():]


def confirm(args):
    directory = Path(args.output).resolve()
    directory.mkdir(parents=True, exist_ok=True)
    rows = text.generate(args.count, mode=args.generation_mode)
    paths = []
    for index, row in enumerate(rows):
        path = directory / f"problem-{index}.smt2"
        path.write_text(row["script"])
        paths.append(path)
    path_list = directory / "problems.paths"
    path_list.write_text("".join(str(path) + "\n" for path in paths))
    output = directory / "pipe.tsv"
    for start in range(0, len(paths), CONFIRM_BATCH):
        batch = directory / f"batch-{start}.paths"
        batch.write_text("".join(str(path) + "\n" for path in paths[start:start + CONFIRM_BATCH]))
        result = invoke(args.binary, batch, output, True, DECIDE_SECONDS,
                        directory / f"batch-{start}.log")
        if result:
            raise RuntimeError(f"an abnormal end of the pipe batch at {start}: {result}")
    answered = {row["path"]: row for row in map(pipe_row, output.read_text().splitlines())}
    cvc5, z3 = solvers(args)
    stop = threading.Event()
    lock = threading.Lock()
    results = []

    def check(item):
        index, generated = item
        if stop.is_set():
            return None
        row = answered[str(paths[index])]
        script = generated["script"]
        row.update(index=index, sha256=hashlib.sha256(script.encode()).hexdigest(),
                   width=generated["width"], assertions=generated["assertions"], operators=generated["operators"])
        if "signature" in generated:
            row["signature"] = generated["signature"]
        if "expected_hint" in generated:
            row["expected_hint"] = generated["expected_hint"]
        first = reference(cvc5, "cvc5", script, directory / f"problem-{index}-cvc5")
        second = reference(z3, "z3", script, directory / f"problem-{index}-z3")
        row.update(cvc5=first, z3=second)
        if row["pipe"] == "sat":
            try:
                bound = bind_model(script, row["model"])
            except ValueError as error:
                row.update(classification="model not confirmed",
                           model_cvc5={"answer": None, "reason": str(error)},
                           model_z3={"answer": None, "reason": str(error)})
                return row
            a = reference(cvc5, "cvc5", bound, directory / f"problem-{index}-model-cvc5")
            b = reference(z3, "z3", bound, directory / f"problem-{index}-model-z3")
            row.update(model_cvc5=a, model_z3=b)
            if a["answer"] != "sat" or b["answer"] != "sat":
                row["classification"] = "WRONG MODEL"
                stop.set()
                with lock:
                    (directory / "STOP.json").write_text(json.dumps(row, indent=2))
                return row
        if first["answer"] != second["answer"] or first["answer"] not in {"sat", "unsat"}:
            row["classification"] = "kept apart"
            return row
        if row["pipe"] not in {"sat", "unsat"}:
            row["classification"] = undecided_classification(row["pipe"])
            return row
        if row["pipe"] != first["answer"]:
            row["classification"] = "WRONG ANSWER"
            stop.set()
        elif row["pipe"] == "sat":
            row["classification"] = "agreed"
        else:
            row["classification"] = "agreed"
        if stop.is_set():
            with lock:
                (directory / "STOP.json").write_text(json.dumps(row, indent=2))
        return row

    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
        for row in pool.map(check, enumerate(rows)):
            if row is not None:
                results.append(row)
                with (directory / "results.jsonl").open("a") as output:
                    output.write(json.dumps(row) + "\n")
    classifications = Counter(row["classification"] for row in results)
    summary = {
        "requested": len(rows), "checked": len(results), "classifications": dict(classifications),
        "pipe_answers": dict(Counter(row["pipe"] for row in results)),
        "reference_answers": dict(Counter(row["cvc5"]["answer"] for row in results)),
        "models_cvc5": sum(row.get("model_cvc5", {}).get("answer") == "sat" for row in results),
        "models_z3": sum(row.get("model_z3", {}).get("answer") == "sat" for row in results),
        "operators": sorted({op for row in results for op in row["operators"]}),
        "signatures": sorted({row["signature"] for row in results if "signature" in row}),
        "expected_equal": sum(row.get("expected_hint") == row["pipe"] for row in results),
        "widths": sorted({row["width"] for row in results}),
        "assertions": sorted({row["assertions"] for row in results}),
        "width_statuses": dict(Counter(f'{row["width"]}:{row["pipe"]}' for row in results)),
        "operations_above_four": sum(row.get("metrics", {}).get("operations_above_four", 0) for row in results),
        "compare_accepted": sum(row.get("metrics", {}).get("compare_accepted", 0) for row in results),
        "unsat_compare_counts_equal": all(row["metrics"]["operations_above_four"] == row["metrics"]["compare_accepted"] for row in results if row["pipe"] == "unsat"),
    }
    (directory / "summary.json").write_text(json.dumps(summary, indent=2))
    if stop.is_set():
        raise RuntimeError("a wrong answer or model stopped confirmation")
    if args.fixture:
        fixture = Path(args.fixture)
        fixture.write_text("".join(f'{row["index"]}\t{row["sha256"]}\t{row["pipe"]}\t{row["cvc5"]["answer"]}\t{row["z3"]["answer"]}\t{row.get("model_cvc5", {}).get("answer", "-")}\t{row.get("model_z3", {}).get("answer", "-")}\n' for row in results))
    print(json.dumps(summary), flush=True)


def declared_status(path):
    for line in Path(path).read_text().splitlines():
        if ":status" in line:
            value = line.split(":status", 1)[1].strip().rstrip(")").strip()
            if value in {"sat", "unsat", "unknown"}:
                return value
    return None


def library(args):
    directory = Path(args.output).resolve()
    directory.mkdir(parents=True, exist_ok=True)
    paths = Path(args.paths).read_text().splitlines()
    done_path = directory / "library.jsonl"
    previous = [json.loads(line) for line in done_path.read_text().splitlines()] if done_path.exists() else []
    done = {row["path"] for row in previous}
    pending = [(index, path) for index, path in enumerate(paths) if path not in done]
    lock = threading.Lock()
    stop = threading.Event()
    begin = time.monotonic()
    cvc5, z3 = solvers(args) if args.mode == "decide" else (None, None)

    def run(item):
        index, path = item
        if stop.is_set():
            return
        stem = directory / f"file-{index}"
        source, output = stem.with_suffix(".paths"), stem.with_suffix(".tsv")
        source.write_text(path + "\n")
        seconds = DECIDE_SECONDS if args.mode == "decide" else FILE_SECONDS
        start = time.monotonic()
        result = invoke(args.binary, source, output, args.mode == "decide", seconds, stem.with_suffix(".log"))
        if result == 0 and output.exists() and output.stat().st_size:
            row = pipe_row(output.read_text().splitlines()[-1])
        else:
            row = {"path": path, "pipe": "STOPPED", "causes": [], "model": "",
                   "reason": f"an abnormal end: exit {result}"}
        row.update(seconds=time.monotonic() - start, exit=result)
        if args.mode == "decide" and row["pipe"] in {"sat", "unsat"}:
            row["declared"] = declared_status(path)
            script = Path(path).read_text()
            first = reference(cvc5, "cvc5", script, directory / f"file-{index}-cvc5")
            second = reference(z3, "z3", script, directory / f"file-{index}-z3")
            row.update(cvc5=first, z3=second)
            if first["answer"] != second["answer"] or first["answer"] not in {"sat", "unsat"}:
                row["classification"] = "kept apart"
            elif row["pipe"] != first["answer"]:
                row["classification"] = "WRONG ANSWER"
                stop.set()
            else:
                row["classification"] = "agreed"
        with lock, done_path.open("a") as output:
            output.write(json.dumps(row) + "\n")
            output.flush()
    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
        for index, _ in enumerate(pool.map(run, pending), 1):
            if index % 500 == 0:
                print(index + len(done), "of", len(paths), "seconds", round(time.monotonic() - begin), flush=True)
    rows = [json.loads(line) for line in done_path.read_text().splitlines()]
    summary = {"rows": len(rows), "paths": len(paths), "statuses": dict(Counter(row["pipe"] for row in rows)),
               "causes": dict(Counter(";".join(row["causes"]) for row in rows)),
               "row_kinds": dict(Counter(row_kind(row) for row in rows)),
               "primary_reasons": dict(Counter(row["reason"] for row in rows)),
               "wall_seconds": time.monotonic() - begin,
               "declared_agreed": sum(row.get("declared") == row["pipe"] for row in rows),
               "reference_agreed": sum(row.get("classification") == "agreed" for row in rows)}
    (directory / "summary.json").write_text(json.dumps(summary, indent=2))
    if stop.is_set():
        raise RuntimeError("a wrong answer stopped the library")
    print(json.dumps({key: value for key, value in summary.items() if key != "primary_reasons"}), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["confirm", "library", "decide"])
    parser.add_argument("--binary", required=True)
    parser.add_argument("--output", required=True)
    parser.add_argument("--paths")
    parser.add_argument("--count", type=int, default=3000)
    parser.add_argument("--generation-mode", choices=["problems", "wide"], default="problems")
    parser.add_argument("--fixture")
    parser.add_argument("--cvc5")
    parser.add_argument("--z3")
    args = parser.parse_args()
    if args.mode == "confirm": confirm(args)
    else: library(args)


if __name__ == "__main__":
    main()
