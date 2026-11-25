#!/usr/bin/env python3
"""Resumable file decisions with checked models and explicit per-file limits."""

import argparse
import concurrent.futures
import hashlib
import json
import os
import shutil
import subprocess
import threading
import time
from collections import Counter
from pathlib import Path

import bv_lower_evidence as evidence

FILE_MILLISECONDS = 100
REFERENCE_MILLISECONDS = 100
CHECKPOINT_ROWS = 500


def read_rows(path, repair=True):
    if not path.exists():
        return []
    contents = path.read_text()
    if contents and not contents.endswith("\n"):
        complete = contents.rfind("\n") + 1
        contents = contents[:complete]
        if repair:
            path.write_text(contents)
    return [json.loads(line) for line in contents.splitlines()]


def refusal_reason(row):
    reason = row["reason"]
    if "EvaluatorUnsupported" in reason:
        return "model not checkable: " + reason.rsplit("BitVector(", 1)[-1].split(")", 1)[0]
    if "Compare(" in reason and "BudgetExceeded" in reason:
        return "resource: compare work budget"
    if "ModelNodeBudget" in reason or "ModelIncomplete" in reason:
        return "resource: model node budget"
    if "NodeBudget" in reason:
        return "resource: node budget"
    if "ResourceExhausted(" in reason:
        kind = reason.split("ResourceExhausted(", 1)[1].split(")", 1)[0]
        return "resource: " + kind.lower() + " limit"
    if "Exhausted" in reason:
        if "kind: Vars" in reason: return "resource: circuit node budget"
        if "kind: Clauses" in reason: return "resource: clause budget"
        return "resource: circuit work budget"
    if "Timeout" in reason or "TimedOut" in reason:
        return "resource: caller time limit"
    if "Incomplete { bound:" in reason:
        phase = reason.split(":", 1)[0]
        return f"resource: {phase} node budget"
    if reason == "incomplete":
        return "resource: solver incomplete"
    if row["pipe"] == "STOPPED":
        if row.get("exit") in {124, 137, -9}:
            return "resource: process time or memory limit"
        return "stopped: an abnormal end" if "an abnormal end" in reason else "stopped"
    return reason


row_kind = evidence.row_kind


def decided_classification(row, answers):
    """A sat model is agreed only when both solvers confirm it."""
    if row["pipe"] == "sat" and any(
        row[f"model_{name}"]["answer"] != "sat" for name in ["cvc5", "z3"]
    ):
        return "unconfirmed"
    return "agreed" if answers == [row["pipe"], row["pipe"]] else "kept apart"


def resource(path):
    for line in path.read_text().splitlines():
        if "Maximum resident set size (kbytes):" in line:
            return int(line.rsplit(":", 1)[1])
    return None


def summarize(paths, rows, args, started):
    decided = [row for row in rows if row["pipe"] in {"sat", "unsat"}]
    phases = {name: sum(row.get("metrics", {}).get(name + "_ns", 0) for row in decided)
              for name in ["compile", "compare", "search", "model"]}
    total = sum(phases.values())
    return {
        "files": len(paths), "rows": len(rows), "pending": len(paths) - len(rows),
        "decided": len(decided),
        "declared_equal": sum(row["pipe"] == row.get("declared") for row in decided),
        "declared_statuses": dict(Counter(row.get("declared") for row in decided)),
        "row_kinds": dict(Counter(row_kind(row) for row in rows)),
        "both_equal": sum(all(row.get(name, {}).get("answer") == row["pipe"]
                              for name in ["cvc5", "z3"]) for row in decided),
        "reference_answered": {name: sum(row.get(name, {}).get("answer") in {"sat", "unsat"}
                                        for row in decided) for name in ["cvc5", "z3"]},
        "reference_equal": {name: sum(row.get(name, {}).get("answer") == row["pipe"]
                                      for row in decided) for name in ["cvc5", "z3"]},
        "reference_statuses": {name: dict(Counter(row.get(name, {}).get("answer")
                                                  for row in decided)) for name in ["cvc5", "z3"]},
        "models_both_sat": sum(all(row.get("model_" + name, {}).get("answer") == "sat"
                                  for name in ["cvc5", "z3"])
                               for row in decided if row["pipe"] == "sat"),
        "models_unconfirmed": sum(any(row.get("model_" + name, {}).get("answer") != "sat"
                                       for name in ["cvc5", "z3"])
                                    for row in decided if row["pipe"] == "sat"),
        "model_input_reasons": dict(Counter(row["model_cvc5"]["reason"] for row in decided
                                            if "reason" in row.get("model_cvc5", {}))),
        "statuses": dict(Counter(row["pipe"] for row in rows)),
        "not_decided_reasons": dict(Counter(refusal_reason(row) for row in rows
                                            if row["pipe"] not in {"sat", "unsat"})),
        "classifications": dict(Counter(row.get("classification", "not decided") for row in rows)),
        "phase_ns": phases,
        "phase_shares": {key: value / total if total else 0 for key, value in phases.items()},
        "largest_gates": max((row.get("metrics", {}).get("gates", 0) for row in decided), default=0),
        "peak_kb": max((row.get("peak_kb") or 0 for row in rows), default=0),
        "peak_kb_decided": max((row.get("peak_kb") or 0 for row in decided), default=0),
        "file_milliseconds": args.file_milliseconds,
        "reference_milliseconds": args.reference_milliseconds,
        "outer_seconds": evidence.SOLVER_SECONDS,
        "wall_seconds": time.monotonic() - started,
        "slowest": [{key: row.get(key) for key in ["path", "pipe", "seconds", "metrics", "peak_kb"]}
                    for row in sorted(decided, key=lambda row: row["seconds"], reverse=True)[:10]],
    }


def run(args):
    directory = Path(args.output).resolve()
    directory.mkdir(parents=True, exist_ok=True)
    paths = Path(args.paths).read_text().splitlines()
    if len(paths) != len(set(paths)):
        raise ValueError("the input path list contains duplicates")
    destination = directory / "results.jsonl"
    identity = {"binary_sha256": hashlib.sha256(Path(args.binary).read_bytes()).hexdigest(),
                "paths_sha256": hashlib.sha256(Path(args.paths).read_bytes()).hexdigest(),
                "file_milliseconds": args.file_milliseconds,
                "reference_milliseconds": args.reference_milliseconds}
    identity_path = directory / "inputs.json"
    if destination.exists() and destination.stat().st_size and not identity_path.exists():
        raise ValueError("existing results have no pinned binary, input list, and caller limits")
    if identity_path.exists() and json.loads(identity_path.read_text()) != identity:
        raise ValueError("resuming requires the identical binary, input list, and caller limits")
    identity_path.write_text(json.dumps(identity, indent=2))
    done = {row["path"]: row for row in read_rows(destination)}
    if set(done) - set(paths):
        raise ValueError("results contain files outside the input list")
    cached = {}
    if args.references:
        for row in read_rows(Path(args.references), repair=False):
            cached[row["path"]] = row
    cvc5, z3 = evidence.solvers(args)
    stop = threading.Event()
    local = threading.local()
    lock = threading.Lock()
    cores = [int(core) for core in args.cores.split(",")]
    assignments = iter(cores)
    timer = shutil.which("time")
    if timer is None:
        raise ValueError("put GNU time on PATH for child peak-memory measurements")
    started = time.monotonic()

    def initialize():
        with lock:
            local.core = next(assignments)

    def reference(binary, name, script, stem):
        return evidence.reference(binary, name, script, stem,
                                  seconds=evidence.SOLVER_SECONDS, core=local.core,
                                  milliseconds=args.reference_milliseconds)

    def check(item):
        index, path = item
        if stop.is_set():
            return None
        stem = directory / f"file-{index}"
        source = stem.with_suffix(".paths")
        source.write_text(path + "\n")
        output = stem.with_suffix(".tsv")
        usage = stem.with_suffix(".resource")
        env = os.environ.copy()
        env.update(BV_LOWER_PATHS=str(source), BV_LOWER_OUTPUT=str(output),
                   BV_LOWER_DECIDE="1", BV_LOWER_MILLISECONDS=str(args.file_milliseconds))
        began = time.monotonic()
        command = [timer, "-v", "-o", str(usage)] + evidence.bounded(
            ["taskset", "-c", str(local.core), args.binary, evidence.TEST, "--exact", "--ignored"],
            evidence.SOLVER_SECONDS)
        with stem.with_suffix(".log").open("w") as stdout:
            child = subprocess.run(command, env=env, stdout=stdout, stderr=subprocess.STDOUT)
        if child.returncode == 0 and output.exists() and output.read_text().endswith("\n"):
            row = evidence.pipe_row(output.read_text().splitlines()[-1])
            if row["path"] != path:
                raise ValueError(f"native file row does not match its request: {path}")
        else:
            row = {"path": path, "pipe": "STOPPED", "causes": [], "model": "",
                   "reason": f"an abnormal end: exit {child.returncode}"}
        row.update(seconds=time.monotonic() - began, exit=child.returncode,
                   peak_kb=resource(usage), core=local.core, declared=evidence.declared_status(path),
                   file_milliseconds=args.file_milliseconds)
        if row["pipe"] not in {"sat", "unsat"}:
            return row
        script = Path(path).read_text()
        row["sha256"] = hashlib.sha256(script.encode()).hexdigest()
        previous = cached.get(path, {})
        if (previous.get("sha256") == row["sha256"]
                and all(previous.get(name, {}).get("answer") in {"sat", "unsat"}
                        for name in ["cvc5", "z3"])):
            row.update(cvc5=previous["cvc5"], z3=previous["z3"], reference_reused=True)
        else:
            row["cvc5"] = reference(cvc5, "cvc5", script, directory / f"reference-{index}-cvc5")
            row["z3"] = reference(z3, "z3", script, directory / f"reference-{index}-z3")
        if row["pipe"] == "sat":
            try:
                bound = evidence.bind_model(script, row["model"])
            except ValueError as error:
                for name in ["cvc5", "z3"]:
                    row["model_" + name] = {"answer": None, "reason": str(error)}
            else:
                row["model_cvc5"] = reference(cvc5, "cvc5", bound, directory / f"model-{index}-cvc5")
                row["model_z3"] = reference(z3, "z3", bound, directory / f"model-{index}-z3")
            if any(row[f"model_{name}"]["answer"] == "unsat" for name in ["cvc5", "z3"]):
                row["classification"] = "WRONG MODEL"
        answers = [row[name]["answer"] for name in ["cvc5", "z3"]]
        if row["declared"] in {"sat", "unsat"} and row["declared"] != row["pipe"]:
            row["classification"] = "WRONG ANSWER"
        if any(answer in {"sat", "unsat"} and answer != row["pipe"] for answer in answers):
            row["classification"] = "WRONG ANSWER"
        if row.get("classification") in {"WRONG ANSWER", "WRONG MODEL"}:
            stop.set()
            with lock:
                (directory / "STOP.json").write_text(json.dumps(row, indent=2))
        else:
            row["classification"] = decided_classification(row, answers)
        return row

    results = list(done.values())
    pending = [(index, path) for index, path in enumerate(paths) if path not in done]
    with concurrent.futures.ThreadPoolExecutor(max_workers=len(cores), initializer=initialize) as pool:
        futures = [pool.submit(check, item) for item in pending]
        with destination.open("a") as output:
            for future in concurrent.futures.as_completed(futures):
                row = future.result()
                if row is None:
                    continue
                results.append(row)
                output.write(json.dumps(row) + "\n")
                output.flush()
                if len(results) % CHECKPOINT_ROWS == 0:
                    summary = summarize(paths, results, args, started)
                    (directory / "summary.json").write_text(json.dumps(summary, indent=2))
                    print(json.dumps({key: summary[key] for key in ["rows", "files", "decided", "wall_seconds"]}),
                          flush=True)
    summary = summarize(paths, results, args, started)
    (directory / "summary.json").write_text(json.dumps(summary, indent=2))
    print(json.dumps({key: value for key, value in summary.items()
                      if key not in {"not_decided_reasons", "slowest"}}), flush=True)
    if stop.is_set():
        raise RuntimeError("a wrong answer or model stopped the library run")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ["binary", "paths", "output"]:
        parser.add_argument("--" + name, required=True)
    parser.add_argument("--references")
    parser.add_argument("--cores", default="4,5,6,7")
    parser.add_argument("--file-milliseconds", type=int, default=FILE_MILLISECONDS)
    parser.add_argument("--reference-milliseconds", type=int, default=REFERENCE_MILLISECONDS)
    parser.add_argument("--cvc5")
    parser.add_argument("--z3")
    args = parser.parse_args()
    if args.file_milliseconds <= 0 or args.reference_milliseconds <= 0:
        parser.error("per-file caller limits must be positive")
    run(args)


if __name__ == "__main__":
    main()
