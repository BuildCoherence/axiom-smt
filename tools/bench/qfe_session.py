"""Time solvers on QF_Equality in one session under BenchExec accounting, then export the session as a data point."""

from __future__ import annotations

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import queue
import random
import resource
import sys
import threading
import time

import bench_cache
import capture_score as capture
import headline_metrics as metrics
import run


LIMITS = {"cpu_seconds": 25, "wall_seconds": 25, "memory_bytes": 8 * 2 ** 30, "cleanup_seconds": 2}
SOLVER_ENV = {"LANG": "C", "LC_ALL": "C"}
END_BY_EXECUTION = {"completed": "done", "timeout": "timeout", "memout": "memout"}
RESULTS = "results.jsonl"


def load_configs(path: Path) -> list[dict]:
    configs = json.loads(path.read_text())["configs"]
    names = [c["name"] for c in configs]
    if len(set(names)) != len(names):
        raise ValueError("duplicate configuration name")
    for config in configs:
        if config.get("launch", "direct") not in run.LAUNCHES or "{input}" not in config["arguments"]:
            raise ValueError(f"invalid configuration: {config['name']}")
        env = config.get("env", {})
        if not isinstance(env, dict) or any(not isinstance(k, str) or not isinstance(v, str) for k, v in env.items()):
            raise ValueError(f"env must be a string map: {config['name']}")
        if not Path(config["binary"]).is_absolute():
            raise ValueError(f"binary must be absolute: {config['name']}")
    return configs


def plan(listed: dict[str, dict], logics: set[str], configs: list[dict], reps: int, seed: int) -> list[dict]:
    """Return every (configuration, file, repetition) job in one seeded random order."""
    files = sorted(path for path, item in listed.items() if item["logic"] in logics)
    jobs = [{"config": c["name"], "path": path, "rep": rep} for c in configs for path in files
            for rep in range(1, reps + 1)]
    random.Random(seed).shuffle(jobs)
    for index, job in enumerate(jobs):
        job["run_id"] = f"r{index:06d}"
    return jobs


def request_for(job: dict, config: dict, inputs: Path, out: Path, core: int) -> dict:
    argv = [config["binary"], *(str(inputs / job["path"]) if a == "{input}" else a for a in config["arguments"])]
    return {"run_id": job["run_id"], "argv": argv, "cwd": str(out / "work"), "output_dir": str(out / "runs"),
            "env": {**SOLVER_ENV, **config.get("env", {})}, "physical_cores": [core],
            "launch": config.get("launch", "direct"), **LIMITS}


def row_for(job: dict, config: dict, record: dict, out: Path) -> dict:
    outcome = record["outcome"]
    job_dir = out / "runs" / job["run_id"]
    measured = outcome.get("metrics", {})
    return {**job, "solver": config["solver"], "launch": record.get("launch"),
            "status": outcome["execution_status"], "answer": outcome.get("logical_result"),
            "cpu_s": measured.get("cpu", {}).get("value"), "wall_s": measured.get("wall", {}).get("value"),
            "peak_mem_bytes": measured.get("peak_memory", {}).get("value"),
            "artifacts": {name: capture.digest(job_dir / name) for name in ("result.json", "tool.output")
                          if (job_dir / name).is_file()}}


def run_session(args: argparse.Namespace) -> dict:
    configs = {c["name"]: {**c, "binary_sha256": capture.digest(Path(c["binary"]))}
               for c in load_configs(args.configs)}
    listed = {path: item for path, item in capture.read_list(args.list, {"list_sha256": capture.digest(args.list)})
              .items()}
    jobs = plan(listed, set(args.logics.split(",")), list(configs.values()), args.reps, args.seed)
    args.out.mkdir(parents=True, exist_ok=False)
    (args.out / "work").mkdir()
    (args.out / "plan.json").write_text(json.dumps({"configs": list(configs.values()), "jobs": jobs,
                                                    "list_sha256": capture.digest(args.list), "seed": args.seed,
                                                    "limits": LIMITS, "env": SOLVER_ENV,
                                                    "runner_sha256": capture.digest(Path(run.__file__))}, indent=1))
    started = datetime.now(timezone.utc).isoformat()
    load_start = round(os.getloadavg()[0], 2)
    lock = threading.Lock()
    pending = queue.Queue()
    for job in jobs:
        pending.put(job)
    with bench_cache.whole_core_block(args.worker, args.workers) as cpus:
        cores = bench_cache.held_cpus(cpus, args.worker, None)
        os.sched_setaffinity(0, set(cores))
        with (args.out / RESULTS).open("a") as results:
            def work(core: int) -> None:
                while True:
                    try:
                        job = pending.get_nowait()
                    except queue.Empty:
                        return
                    config = configs[job["config"]]
                    record = run.run_job(request_for(job, config, args.inputs, args.out, core))
                    row = row_for(job, config, record, args.out)
                    with lock:
                        results.write(json.dumps(row, sort_keys=True) + "\n")
                        results.flush()
            with ThreadPoolExecutor(len(cores)) as pool:
                list(pool.map(work, cores))
    usage = resource.getrusage(resource.RUSAGE_SELF)
    summary = {"jobs": len(jobs), "started": started, "ended": datetime.now(timezone.utc).isoformat(),
               "cores": cores, "load_start": load_start, "load_end": round(os.getloadavg()[0], 2),
               "peak_rss_bytes": usage.ru_maxrss * 1024}
    (args.out / "session.json").write_text(json.dumps(summary, indent=1))
    return summary


def verified_rows(out: Path) -> tuple[dict, list[dict]]:
    """Return the session plan and one row per planned job, refusing a partial or altered session."""
    session = json.loads((out / "plan.json").read_text())
    rows = [json.loads(line) for line in (out / RESULTS).read_text().splitlines() if line.strip()]
    by_id = {}
    for row in rows:
        if row["run_id"] in by_id:
            raise capture.CaptureRefused(f"repeated job {row['run_id']}")
        by_id[row["run_id"]] = row
    planned = {job["run_id"]: job for job in session["jobs"]}
    if set(by_id) != set(planned):
        raise capture.CaptureRefused(f"partial session: {len(by_id)} of {len(planned)} jobs recorded")
    for run_id, row in by_id.items():
        if {k: row[k] for k in ("config", "path", "rep")} != {k: planned[run_id][k] for k in ("config", "path", "rep")}:
            raise capture.CaptureRefused(f"job binding differs: {run_id}")
        if row["cpu_s"] is None or row["wall_s"] is None or row["peak_mem_bytes"] is None:
            raise capture.CaptureRefused(f"harness fault without accounting: {run_id}")
        if set(row["artifacts"]) != {"result.json", "tool.output"}:
            raise capture.CaptureRefused(f"raw artifacts missing: {run_id}")
        for name, expected in row["artifacts"].items():
            if capture.digest(out / "runs" / run_id / name) != expected:
                raise capture.CaptureRefused(f"artifact hash differs: {run_id}/{name}")
        result = json.loads((out / "runs" / run_id / "result.json").read_text())
        if result["outcome"]["execution_status"] != row["status"] or result.get("launch") != row["launch"]:
            raise capture.CaptureRefused(f"result binding differs: {run_id}")
    return session, [by_id[run_id] for run_id in sorted(by_id)]


def summarize(out: Path) -> list[dict]:
    """Per configuration, logic and repetition: files, decided within 24 s, CPU and wall totals."""
    _, rows = verified_rows(out)
    totals: dict[tuple, Counter] = {}
    for row in rows:
        logic = row["path"].split("/")[1]
        key = (row["config"], logic, row["rep"])
        item = totals.setdefault(key, Counter())
        item["files"] += 1
        item["decided"] += row["answer"] in ("sat", "unsat") and row["wall_s"] <= metrics.SCORED_WALL_SECONDS
        item["cpu_s"] += row["cpu_s"]
        item["wall_s"] += row["wall_s"]
    return [{"config": c, "logic": l, "rep": r, **{k: round(v, 3) for k, v in t.items()}}
            for (c, l, r), t in sorted(totals.items())]


def export(args: argparse.Namespace) -> dict:
    """Write the axiom-smt and same-session compared rows of the named configurations as one data point."""
    session, rows = verified_rows(args.out)
    runner = capture.digest(Path(run.__file__))
    if session.get("runner_sha256", runner) != runner:
        raise capture.CaptureRefused("run.py changed since the session ran")
    configs = {c["name"]: c for c in session["configs"]}
    selected = {args.axiom_config, *args.compared_configs.split(",")}
    if not selected <= set(configs) or configs[args.axiom_config]["solver"] != metrics.AXIOM:
        raise capture.CaptureRefused("export names unknown configurations or no axiom-smt configuration")
    launches = {configs[c].get("launch", "direct") for c in selected}
    if len(launches) != 1:
        raise capture.CaptureRefused("exported configurations must share one launch")
    listed = capture.read_list(args.list, {"list_sha256": session["list_sha256"]})
    compared_answers: dict[str, set] = {}
    for row in rows:
        if row["config"] in selected and configs[row["config"]]["solver"] != metrics.AXIOM and \
                row["answer"] in ("sat", "unsat") and row["status"] == "completed":
            compared_answers.setdefault(row["path"], set()).add(row["answer"])
    out_rows = []
    for row in rows:
        if row["config"] not in selected:
            continue
        item = listed[row["path"]]
        expected = item["expected"] if item["expected"] in ("sat", "unsat") else "unknown"
        answer = row["answer"] if row["status"] == "completed" and row["answer"] else "none"
        if answer not in ("sat", "unsat"):
            verdict = "undecided"
        elif expected != "unknown":
            verdict = "correct" if answer == expected else "wrong"
        elif configs[row["config"]]["solver"] == metrics.AXIOM and \
                ("unsat" if answer == "sat" else "sat") in compared_answers.get(row["path"], set()):
            verdict = "disputed"
        else:
            verdict = "unconfirmed"
        out_rows.append({"division": item["division"], "logic": item["logic"], "path": row["path"],
                         "input_sha256": item["input_sha256"], "solver": configs[row["config"]]["solver"],
                         "rep": row["rep"], "answer": answer,
                         "end": END_BY_EXECUTION.get(row["status"], "crash"), "expected": expected,
                         "verdict": verdict, "model": "unchecked" if answer == "sat" else "-",
                         "cpu_s": row["cpu_s"], "wall_s": row["wall_s"], "peak_mem_bytes": row["peak_mem_bytes"],
                         "_phase": ""})
    out_rows.sort(key=lambda r: (r["division"], r["logic"], r["path"], r["solver"], r["rep"]))
    data = capture.rows_tsv(out_rows)
    summary = json.loads((args.out / "session.json").read_text())
    axiom = configs[args.axiom_config]
    point_id = f"{datetime.fromisoformat(summary['started']).strftime('%Y%m%dT%H%M%SZ')}-sq2026-24s-" \
               f"{args.commit[:12]}-qfe"
    point = {"schema": metrics.POINT_SCHEMA, "id": point_id, "kind": "axiom", "scope": "QF_Equality",
             "solver": {"name": metrics.AXIOM, "commit": args.commit, "features": args.features.split(","),
                        "binary_sha256": axiom["binary_sha256"],
                        "arguments": axiom["arguments"]},
             "spec": json.loads(args.spec_ref),
             "machine": {**json.loads(args.machine_ref), "slots_held": len(summary["cores"]),
                         **{key: summary[key] for key in ("load_start", "load_end")}},
             "harness": {"launch": launches.pop(), "benchexec": "3.27", "runner_sha256": runner},
             "started": datetime.fromisoformat(summary["started"]).strftime("%Y-%m-%dT%H:%M:%SZ"),
             "ended": datetime.fromisoformat(summary["ended"]).strftime("%Y-%m-%dT%H:%M:%SZ"),
             "resumes": 0, "compared_with": json.loads(args.compared_with),
             "same_session": sorted({configs[c]["solver"] for c in selected} - {metrics.AXIOM}),
             "flags": ["models-unchecked"], "capture": {"jobs": len(out_rows)},
             "rows": {"path": f"{point_id}.rows.tsv", "sha256": metrics.sha256_bytes(data), "count": len(out_rows)}}
    capture.reject_private(point)
    capture.reject_private([[r[f] for f in metrics.ROW_FIELDS if isinstance(r[f], str)] for r in out_rows], "rows")
    directory = args.repo / "bench" / "points" / "2026"
    for path, content in ((directory / f"{point_id}.rows.tsv", data),
                          (directory / f"{point_id}.json", (json.dumps(point, indent=2, sort_keys=True) + "\n")
                           .encode())):
        if path.exists() and path.read_bytes() != content:
            raise capture.CaptureRefused(f"data points are add-only: {path.name} exists with other bytes")
        path.write_bytes(content)
    return {"id": point_id, "rows": len(out_rows)}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    session = sub.add_parser("run")
    session.add_argument("--list", type=Path, required=True)
    session.add_argument("--inputs", type=Path, required=True, help="root of the scrambled list inputs (read only)")
    session.add_argument("--logics", default="QF_UF,QF_AX")
    session.add_argument("--configs", type=Path, required=True)
    session.add_argument("--reps", type=int, default=3)
    session.add_argument("--workers", type=int, default=4, help="whole physical cores to hold, one run each")
    session.add_argument("--seed", type=int, default=22731074)
    session.add_argument("--worker", default="qfe-session")
    session.add_argument("--out", type=Path, required=True)
    report = sub.add_parser("summary")
    report.add_argument("--out", type=Path, required=True)
    point = sub.add_parser("export")
    point.add_argument("--out", type=Path, required=True)
    point.add_argument("--list", type=Path, required=True)
    point.add_argument("--axiom-config", required=True)
    point.add_argument("--compared-configs", required=True)
    point.add_argument("--commit", required=True)
    point.add_argument("--features", default="certify")
    point.add_argument("--spec-ref", required=True, help="JSON spec reference of the data point")
    point.add_argument("--machine-ref", required=True, help="JSON machine reference of the data point")
    point.add_argument("--compared-with", default="[]")
    point.add_argument("--repo", type=Path, default=Path(__file__).resolve().parents[2])
    args = parser.parse_args()
    started = time.monotonic()
    try:
        if args.command == "run":
            result = run_session(args)
        elif args.command == "summary":
            result = summarize(args.out)
        else:
            result = export(args)
    except capture.CaptureRefused as error:
        print(f"refused: {error}", file=sys.stderr)
        raise SystemExit(2)
    print(json.dumps({"result": result, "seconds": round(time.monotonic() - started, 1)}, indent=1))


if __name__ == "__main__":
    main()
