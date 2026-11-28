"""Verify a sealed headline capture, then export its data points and the official 2026 bridge."""

from __future__ import annotations

import argparse
from collections import defaultdict
import csv
from datetime import datetime
import gzip
import hashlib
import io
import json
from pathlib import Path
import re
import resource
import sys
import time

import best_overall_score as scorer
import headline_metrics as metrics
import verify_best_overall_2026 as official


CAPTURE_SCHEMA = "axiom-smt-tonight-capture/1"
ARTIFACTS = frozenset({"qualification.json", "request.json", "result.json", "runner.identity",
                       "runner.stderr", "runner.stdout", "tool.cgroup", "tool.output"})
INTERRUPTED = "interrupted before durable completion; cleanup verified"
END_BY_STATUS = {"completed": "done", "timeout": "timeout", "memout": "memout", "crash": "crash",
                 "malformed": "error"}
SPEC_ID = "sq2026-24s"
MACHINE_ID = "tr9970x-1"
SESSION_PHASE = "axiom-and-yices-same-session"
REFERENCE_PHASE = "yices-reference"
DRIFT_BAND = (0.85, 1.15)
LIST_FIELDS = ("division", "logic", "path", "input_sha256", "expected")
LOGIC_FIELDS = ("division", "logic", "solver", "family", "files", "decided_24s")
BRIDGE_FIELDS = ("division", "solver", "family", "competitive", "points_24s", "decided_24s", "errors_24s",
                 "wall_s_24s", "cpu_s_24s", "points_20min", "points_24s_on_sample")


class CaptureRefused(RuntimeError):
    """The capture is partial, unverified or inconsistent and must not be scored."""


def digest(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def _tool_answers(path: Path) -> list[str]:
    with path.open(errors="replace") as stream:
        return sorted({line.strip() for line in stream if line.strip() in scorer.ANSWERED})


def read_jobs(path: Path, config: dict) -> list[dict]:
    if digest(path) != config["job_sha256"]:
        raise CaptureRefused("job file sha256 differs from the frozen configuration")
    jobs = [json.loads(line) for line in path.read_text().splitlines() if line.strip()]
    if len({job["job_key"] for job in jobs}) != len(jobs):
        raise CaptureRefused("duplicate job key in the frozen job file")
    return jobs


def read_list(path: Path, config: dict) -> dict[str, dict]:
    if digest(path) != config["list_sha256"]:
        raise CaptureRefused("list sha256 differs from the frozen configuration")
    with path.open(newline="") as stream:
        reader = csv.DictReader(stream, delimiter="\t")
        if tuple(reader.fieldnames or ()) != LIST_FIELDS:
            raise CaptureRefused("list columns differ")
        return {row["path"]: row for row in reader}


def verify_capture(run_dir: Path, config: dict, jobs: list[dict],
                   listed: dict[str, dict]) -> tuple[list[dict], int]:
    """Return one verified result per frozen job and the artifact hash count, or raise CaptureRefused."""
    if config.get("schema") != CAPTURE_SCHEMA or config.get("run_kind") != "full":
        raise CaptureRefused("not a full capture configuration")
    by_key = {job["job_key"]: job for job in jobs}
    for job in jobs:
        item = listed.get(job["path"])
        source = config["inputs"].get(job["path"])
        if item is None or source is None or (item["division"], item["logic"]) != (job["division"], job["logic"]):
            raise CaptureRefused(f"job outside the list: {job['path']}")
        if item["input_sha256"] != source["sha256"]:
            raise CaptureRefused(f"list input hash differs from the configuration: {job['path']}")
    pending: dict[str, dict] = {}
    done: dict[str, dict] = {}
    hashes = 0
    journal = run_dir / "attempts.jsonl"
    if not journal.is_file():
        raise CaptureRefused("capture journal missing")
    for number, line in enumerate(journal.read_text().splitlines(), 1):
        event = json.loads(line)
        key = event.get("job_key")
        job = by_key.get(key)
        if job is None or key in done:
            raise CaptureRefused(f"journal line {number}: unknown or repeated job")
        name = f"j{key[:24]}-a{event['attempt']}--{job['solver']}"
        if event.get("directory") != name:
            raise CaptureRefused(f"journal line {number}: attempt directory differs")
        if event["event"] == "pending":
            if key in pending:
                raise CaptureRefused(f"journal line {number}: second reservation without completion")
            pending[key] = event
            continue
        if event["event"] not in {"done", "fault"} or pending.get(key, {}).get("attempt") != event["attempt"]:
            raise CaptureRefused(f"journal line {number}: completion without its reservation")
        reservation = pending.pop(key)
        directory = run_dir / name
        recorded = event.get("artifacts") or {}
        entries = list(directory.iterdir()) if directory.is_dir() else []
        if any(path.is_symlink() for path in entries):
            raise CaptureRefused(f"linked artifact in {name}")
        present = {path.name for path in entries if path.is_file()}
        if set(recorded) != present:
            raise CaptureRefused(f"artifact set differs from the journal: {name}")
        for artifact, expected in sorted(recorded.items()):
            if digest(directory / artifact) != expected:
                raise CaptureRefused(f"artifact hash differs: {name}/{artifact}")
            hashes += 1
        if event["event"] == "fault":
            if event.get("reason") != INTERRUPTED:
                raise CaptureRefused(f"harness fault in {name}")
            continue
        if present != ARTIFACTS:
            raise CaptureRefused(f"completed attempt lacks raw artifacts: {name}")
        result = json.loads((directory / "qualification.json").read_text())
        request = result.get("request", {})
        argv = json.loads((directory / "request.json").read_text()).get("argv")
        if argv != request.get("argv") or not argv or not argv[-1].endswith("/" + job["path"]):
            raise CaptureRefused(f"request command differs from its job: {name}")
        bound = result.get("capture", {})
        if (bound.get("job_key"), bound.get("solver"), bound.get("rep"), bound.get("phase"),
                bound.get("division"), bound.get("logic")) != (key, job["solver"], job["rep"], job["phase"],
                                                                job["division"], job["logic"]):
            raise CaptureRefused(f"qualification binding differs: {name}")
        if result.get("status") != event.get("status") or result["status"] not in END_BY_STATUS:
            raise CaptureRefused(f"completion status differs: {name}")
        if request.get("input_sha256") != config["inputs"][job["path"]]["sha256"]:
            raise CaptureRefused(f"request input hash differs: {name}")
        if request.get("binary_sha256") != config["solvers"][job["solver"]]["binary_sha256"]:
            raise CaptureRefused(f"request binary hash differs: {name}")
        raw = _tool_answers(directory / "tool.output")
        if raw != result.get("raw_logical_answers") or len(raw) > 1:
            raise CaptureRefused(f"raw answer binding differs or is ambiguous: {name}")
        logical = result.get("logical")
        if logical not in {None, "unknown", *scorer.ANSWERED} or \
                raw != ([logical] if logical in scorer.ANSWERED else []):
            raise CaptureRefused(f"scored answer differs from the raw output: {name}")
        for field in ("cpu_seconds", "wall_seconds", "peak_memory_bytes"):
            value = result.get(field)
            if type(value) not in (int, float) or value < 0:
                raise CaptureRefused(f"invalid accounting in {name}")
        done[key] = {**job, "status": result["status"], "logical": logical,
                     "cpu_s": float(result["cpu_seconds"]), "wall_s": float(result["wall_seconds"]),
                     "peak_mem_bytes": int(result["peak_memory_bytes"]),
                     "started_at": reservation["started_at"], "ended_at": event["ended_at"]}
    if pending or len(done) != len(jobs):
        raise CaptureRefused(f"partial capture: {len(done)} of {len(jobs)} jobs completed, "
                             f"{len(pending)} reserved without completion")
    return [done[job["job_key"]] for job in jobs], hashes


def _opposite(answer: str) -> str:
    return "unsat" if answer == "sat" else "sat"


def build_rows(results: list[dict], config: dict) -> list[dict]:
    """Turn verified results into allowlisted rows with D14 verdicts."""
    compared = defaultdict(set)
    for item in results:
        if item["solver"] != metrics.AXIOM and item["logical"] in scorer.ANSWERED:
            compared[item["path"]].add(item["logical"])
    rows = []
    for item in results:
        truth = config["inputs"][item["path"]]["expected"]
        answer = item["logical"] if item["status"] == "completed" and item["logical"] else "none"
        if answer not in scorer.ANSWERED:
            verdict = "undecided"
        elif truth in scorer.ANSWERED:
            verdict = "correct" if answer == truth else "wrong"
        elif item["solver"] == metrics.AXIOM and _opposite(answer) in compared[item["path"]]:
            verdict = "disputed"
        else:
            verdict = "unconfirmed"
        rows.append({"division": item["division"], "logic": item["logic"], "path": item["path"],
                     "input_sha256": config["inputs"][item["path"]]["sha256"], "solver": item["solver"],
                     "rep": item["rep"], "answer": answer, "end": END_BY_STATUS[item["status"]],
                     "expected": truth if truth in scorer.ANSWERED else "unknown", "verdict": verdict,
                     "model": "unchecked" if answer == "sat" else "-",
                     "cpu_s": item["cpu_s"], "wall_s": item["wall_s"], "peak_mem_bytes": item["peak_mem_bytes"],
                     "_phase": item["phase"]})
    return sorted(rows, key=lambda r: (r["division"], r["logic"], r["path"], r["solver"], r["rep"], r["_phase"]))


def rows_tsv(rows: list[dict]) -> bytes:
    out = io.StringIO()
    writer = csv.writer(out, delimiter="\t", lineterminator="\n")
    writer.writerow(metrics.ROW_FIELDS)
    for row in rows:
        writer.writerow([f"{row[f]:.6f}" if f in {"cpu_s", "wall_s"} else row[f] for f in metrics.ROW_FIELDS])
    return out.getvalue().encode()


def reject_private(value, where: str = "data point") -> None:
    """Refuse any committed string that is an absolute or home-relative path."""
    if isinstance(value, dict):
        for key, item in value.items():
            reject_private(key, where)
            reject_private(item, where)
    elif isinstance(value, list):
        for item in value:
            reject_private(item, where)
    elif isinstance(value, str) and (value.startswith("/") or value.startswith("~")):
        raise CaptureRefused(f"private path in {where}: {value[:40]}")


def _division_names(defs: Path) -> dict[str, str]:
    names, inside = {}, False
    for line in defs.read_text().splitlines():
        if line.startswith("class Division("):
            inside = True
            continue
        if inside:
            item = re.fullmatch(r"    (\w+) = \"([^\"]+)\"", line)
            if item:
                names[item[1]] = item[2]
            elif line.strip() and not line.startswith("    "):
                break
    return names


def official_bridge(root: Path, listed: dict[str, dict]) -> dict:
    """Reproduce the published 2026 standings, then return the 24-second bridge rows and logic sizes."""
    verified = official.verify(root)
    metadata = json.load(gzip.open(root / "benchmarks-2026.json.gz", "rt"))
    submissions = [json.loads(path.read_text()) for path in sorted((root / "submissions").glob("*.json"))]
    data = official._input_for("SingleQuery", root, metadata, official._division_map(root / "defs.py"), submissions)
    standing = scorer.score(data)["standings"]["SingleQuery"]
    names = _division_names(root / "defs.py")
    benchmarks, entrants, outcomes = scorer.validate_input(data)
    removed, truth = scorer.status_resolution(benchmarks, entrants, outcomes)
    sizes = defaultdict(lambda: defaultdict(int))
    path_of = {}
    scored = {}
    for identity, benchmark in benchmarks.items():
        file = json.loads(benchmark["id"])
        path_of[identity] = "/".join(["non-incremental", file["logic"], *file["family"], file["name"]])
        if identity not in removed:
            sizes[names[benchmark["division"]]][benchmark["logic"]] += 1
            scored[path_of[identity]] = (names[benchmark["division"]], benchmark["logic"])
    sample_rows = []
    for (track, identity, solver), outcome in outcomes.items():
        path = path_of[(track, identity)]
        if path in listed and (track, identity) not in removed:
            expected = truth[(track, identity)]
            answer = outcome["answer"] if outcome["answer"] in scorer.ANSWERED else "unknown"
            sample_rows.append({"division": names[benchmarks[(track, identity)]["division"]],
                                "logic": benchmarks[(track, identity)]["logic"], "path": path, "solver": solver,
                                "rep": 1, "answer": answer, "end": "done", "expected": expected,
                                "verdict": "wrong" if expected in scorer.ANSWERED and answer in scorer.ANSWERED
                                and answer != expected else "correct",
                                "wall_s": float(outcome["wall_seconds"]), "cpu_s": float(outcome["cpu_seconds"])})
    for path, item in listed.items():
        if scored.get(path) != (item["division"], item["logic"]):
            raise CaptureRefused(f"listed file outside the official scored selection: {path}")
    sample_by_solver = defaultdict(list)
    for row in sample_rows:
        sample_by_solver[row["solver"]].append(row)
    sequential = {(r["division"], r["solver"]): r for r in standing["sequential"]["divisions"]}
    bridge = []
    for row in standing[metrics.VIEW]["divisions"]:
        division = names[row["division"]]
        on_sample = metrics.division_scores(sample_by_solver[row["solver"]], row["solver"], sizes).get(division)
        bridge.append({"division": division, "solver": row["solver"], "family": metrics.family(row["solver"]),
                       "competitive": str(row["competitive"]).lower(),
                       "points_24s": f"{row['points']:.6f}", "decided_24s": row["correct"],
                       "errors_24s": row["errors"], "wall_s_24s": f"{row['wall_seconds']:.2f}",
                       "cpu_s_24s": f"{row['cpu_seconds']:.2f}",
                       "points_20min": f"{sequential[(row['division'], row['solver'])]['points']:.6f}",
                       "points_24s_on_sample": f"{on_sample['points']:.6f}" if on_sample else "0.000000"})
    bridge.sort(key=lambda r: (r["division"], -float(r["points_24s"]), r["solver"]))
    logics = []
    for solver, solver_rows in sorted(sample_by_solver.items()):
        for (division, logic), counts in sorted(metrics.logic_outcomes(solver_rows, solver).items()):
            logics.append({"division": division, "logic": logic, "solver": solver,
                           "family": metrics.family(solver), "files": counts["files"],
                           "decided_24s": counts["sat"] + counts["unsat"]})
    logics.sort(key=lambda r: (r["division"], r["logic"], r["solver"]))
    return {"verified_rows": verified, "bridge": bridge, "logics": logics,
            "sizes": {d: dict(sorted(l.items())) for d, l in sorted(sizes.items())},
            "sources": {name: digest(root / name) for name in sorted(
                ["benchmarks-2026.json.gz", "defs.py", "results-sq-2026.json.gz"])},
            "submissions": {s["name"]: s for s in submissions}}


def _tsv(rows: list[dict], fields: tuple[str, ...]) -> bytes:
    out = io.StringIO()
    writer = csv.DictWriter(out, fields, delimiter="\t", lineterminator="\n", extrasaction="raise")
    writer.writeheader()
    writer.writerows(rows)
    return out.getvalue().encode()


def _compact(timestamp: str) -> str:
    return datetime.fromisoformat(timestamp).strftime("%Y%m%dT%H%M%SZ")


def _second(timestamp: str) -> str:
    return datetime.fromisoformat(timestamp).strftime("%Y-%m-%dT%H:%M:%SZ")


def _loads(observations: Path | None) -> tuple[float | None, float | None]:
    if observations is None:
        return None, None
    loads = [json.loads(line)["load"][0] for line in observations.read_text().splitlines()
             if line.strip() and json.loads(line).get("load")]
    return (round(loads[0], 2), round(loads[-1], 2)) if loads else (None, None)


def _spec_toml(list_sha: str, config: dict) -> str:
    limits = config["limits"]
    return "\n".join([
        'schema = "axiom-smt-spec/1"', f'id = "{SPEC_ID}"',
        'selection = "SMT-COMP 2026 Single Query selection (SMT-LIB 2025), official revision cd15cbe"',
        'track = "SingleQuery"', 'view = "24"', 'list = "sq2026-24s.tsv"', f'list_sha256 = "{list_sha}"',
        'sample = "All QF_Equality and QF_Datatypes files; every other division a seeded sample of 600 '
        'stratified by logic, at least min(10, logic size) per logic, the rest proportional to the official '
        'scored logic sizes"',
        'seed = 22731074', 'scrambler_revision = "2f2dbcd"',
        'scrambler_arguments = ["-term_annot", "pattern", "-seed", "22731074"]',
        f'scored_wall_seconds = {limits["scored_wall_seconds"]}',
        f'kill_wall_seconds = {limits["runexec_wall_seconds"]}',
        f'cpu_seconds_per_core = {limits["cpu_seconds_per_core"]}',
        f'memory_bytes = {limits["memory_bytes"]}', 'cores_per_run = 1',
        'scoring = "Best Overall Scorer, 2026 rules, 24-second view; stratified decided share over logics; '
        'log10 weight from the official scored division size; scored figures read repetition 1"', ""])


def _machine_toml(facts: dict, slots: int) -> str:
    return "\n".join([
        'schema = "axiom-smt-machine/1"', f'id = "{MACHINE_ID}"', f'cpu_model = "{facts["cpu_model"]}"',
        f'physical_cores = {facts["physical_cores"]}', f'logical_cpus = {facts["logical_cpus"]}',
        f'ram_bytes = {facts["memory"]["MemTotal_bytes"]}', f'governor = "{facts["governors"][0]}"',
        f'slots = {slots}',
        'isolation = "Shared machine; each run holds both hardware threads of one physical core and uses one; '
        'other users\' processes are not excluded; load is recorded per data point"', ""])


def export(args: argparse.Namespace) -> dict:
    """Verify the capture and write the data points, spec, machine and official bridge into the repo."""
    started = time.monotonic()
    config = json.loads(args.config.read_text())
    jobs = read_jobs(args.jobs, config)
    listed = read_list(args.list, config)
    results, hashes = verify_capture(args.run, config, jobs, listed)
    verified_at = time.monotonic()
    facts = json.loads(args.machine_facts.read_text())
    bridge = official_bridge(args.official, listed)
    bridged_at = time.monotonic()
    rows = build_rows(results, config)
    bench = args.repo / "bench"
    files: dict[Path, bytes] = {}
    files[bench / "specs" / f"{SPEC_ID}.tsv"] = args.list.read_bytes()
    files[bench / "specs" / f"{SPEC_ID}.toml"] = _spec_toml(config["list_sha256"], config).encode()
    files[bench / "machines" / f"{MACHINE_ID}.toml"] = _machine_toml(facts, config["slots"]).encode()
    official_dir = bench / "official" / "2026"
    files[official_dir / "sq-24s-divisions.tsv"] = _tsv(bridge["bridge"], BRIDGE_FIELDS)
    files[official_dir / "sq-24s-logics-on-sample.tsv"] = _tsv(bridge["logics"], LOGIC_FIELDS)
    files[official_dir / "sq-logic-sizes.tsv"] = _tsv(
        [{"division": d, "logic": l, "scored_files": n} for d, logics in bridge["sizes"].items()
         for l, n in logics.items()], ("division", "logic", "scored_files"))
    files[official_dir / "SOURCE.toml"] = "\n".join(
        ['schema = "axiom-smt-official/1"', 'source = "SMT-COMP 2026 published per-file results"',
         'source_revision = "cd15cbedd4ef312d615448100797a80e922cf575"',
         f'reproduced_published_rows = {bridge["verified_rows"]}',
         f'label = "{metrics.OFFICIAL}"', "[sha256]",
         *[f'"{name}" = "{value}"' for name, value in bridge["sources"].items()], ""]).encode()
    for path, data in list(files.items()):
        if path.suffix == ".tsv":
            reject_private([line for line in data.decode().splitlines()], path.name)
    spec_sha = metrics.sha256_bytes(files[bench / "specs" / f"{SPEC_ID}.toml"])
    machine_sha = metrics.sha256_bytes(files[bench / "machines" / f"{MACHINE_ID}.toml"])
    runner = next(p["sha256"] for p in config["pins"] if p["path"].endswith("/tools/bench/run.py"))
    load_start, load_end = _loads(args.observations)
    phases = {phase: [r for r in results if r["phase"] == phase] for phase in (SESSION_PHASE, REFERENCE_PHASE)}
    if any(not items for items in phases.values()) or len(results) != sum(map(len, phases.values())):
        raise CaptureRefused("capture phases differ from the same-session and reference layout")
    yices = config["solvers"]["Yices2"]
    yices_archive = bridge["submissions"]["Yices2"]["archive"]["h"]["sha256"]
    ids = {}
    for phase, items in phases.items():
        start = min(r["started_at"] for r in items)
        suffix = config["measured_commit"][:12] if phase == SESSION_PHASE else f"yices2-{yices['binary_sha256'][:12]}"
        ids[phase] = f"{_compact(start)}-{SPEC_ID}-{suffix}"
    session_rows = [r for r in rows if r["_phase"] == SESSION_PHASE]
    reference_rows = [r for r in rows if r["_phase"] == REFERENCE_PHASE]
    reference_decides_qf_uf = metrics.qf_uf_totals(reference_rows, "Yices2").get(1, {}).get("decided") == \
        bridge["sizes"]["QF_Equality"]["QF_UF"]
    ratio = metrics.drift_ratio(session_rows, reference_rows, "Yices2")
    flags = ["official-bridge", "models-unchecked"]
    if ratio is None or not DRIFT_BAND[0] <= ratio <= DRIFT_BAND[1]:
        flags.append("drift")
    if not reference_decides_qf_uf:
        flags.append("comparison-void")
    common = {"spec": {"id": SPEC_ID, "sha256": spec_sha, "list_sha256": config["list_sha256"]},
              "machine": {"id": MACHINE_ID, "sha256": machine_sha, "kernel": facts["kernel"],
                          "cpu_model": facts["cpu_model"], "load_start": load_start, "load_end": load_end,
                          "slots_held": config["slots"]},
              "harness": {"commit": config["harness_commit"], "benchexec": "3.27", "runner_sha256": runner},
              "resumes": len(list(args.run.glob("resume-*.json"))),
              "capture": {"jobs": len(results), "artifact_hashes_verified": hashes}}
    points = {
        SESSION_PHASE: {"kind": "axiom", "solver": {
            "name": metrics.AXIOM, "commit": config["measured_commit"], "source_tree": config["source_tree"],
            "features": config["features"], "rustc": config["rustc"].splitlines()[0],
            "binary_sha256": config["solvers"][metrics.AXIOM]["binary_sha256"],
            "arguments": config["solvers"][metrics.AXIOM]["arguments"]},
            "compared_with": [ids[REFERENCE_PHASE]], "same_session": ["Yices2"],
            "drift_cpu_ratio": round(ratio, 4) if ratio is not None else None, "flags": sorted(flags)},
        REFERENCE_PHASE: {"kind": "reference", "solver": {
            "name": "Yices2", "entry": "Yices2", "source": "SMT-COMP 2026 submission",
            "archive_sha256": yices_archive, "binary_sha256": yices["binary_sha256"],
            "arguments": yices["arguments"], "arguments_by_logic": yices["arguments_by_logic"]},
            "compared_with": [], "flags": []},
    }
    points_dir = bench / "points" / "2026"
    summary = {}
    for phase, body in points.items():
        selected = session_rows if phase == SESSION_PHASE else reference_rows
        data = rows_tsv(selected)
        point = {"schema": metrics.POINT_SCHEMA, "id": ids[phase], **body, **common,
                 "started": _second(min(r["started_at"] for r in phases[phase])),
                 "ended": _second(max(r["ended_at"] for r in phases[phase])),
                 "rows": {"path": f"{ids[phase]}.rows.tsv", "sha256": metrics.sha256_bytes(data),
                          "count": len(selected)}}
        reject_private(point)
        reject_private([[r[f] for f in metrics.ROW_FIELDS if isinstance(r[f], str)] for r in selected], "rows")
        files[points_dir / f"{ids[phase]}.rows.tsv"] = data
        files[points_dir / f"{ids[phase]}.json"] = (json.dumps(point, indent=2, sort_keys=True) + "\n").encode()
        summary[ids[phase]] = {"kind": body["kind"], "rows": len(selected), "flags": body["flags"]}
    for path, data in files.items():
        if path.exists() and path.parent.name == "2026" and path.parent.parent.name == "points" \
                and path.read_bytes() != data:
            raise CaptureRefused(f"data points are add-only: {path.name} exists with other bytes")
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
    usage = resource.getrusage(resource.RUSAGE_SELF)
    return {"points": summary, "drift_cpu_ratio": ratio, "verified_jobs": len(results),
            "artifact_hashes_verified": hashes,
            "official_rows_reproduced": bridge["verified_rows"],
            "seconds": {"verify_capture": round(verified_at - started, 1),
                        "official_bridge": round(bridged_at - verified_at, 1),
                        "total": round(time.monotonic() - started, 1)},
            "peak_rss_bytes": usage.ru_maxrss * 1024}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    for name in ("verify", "export"):
        command = sub.add_parser(name)
        command.add_argument("--run", type=Path, required=True, help="capture run directory (read only)")
        command.add_argument("--config", type=Path, required=True, help="frozen capture configuration")
        command.add_argument("--jobs", type=Path, required=True, help="frozen job file")
        command.add_argument("--list", type=Path, required=True, help="Measurement Spec list TSV")
        if name == "export":
            command.add_argument("--official", type=Path, required=True,
                                 help="official SMT-COMP 2026 results directory")
            command.add_argument("--machine-facts", type=Path, required=True)
            command.add_argument("--observations", type=Path)
            command.add_argument("--repo", type=Path, default=Path(__file__).resolve().parents[2])
    args = parser.parse_args()
    try:
        if args.command == "verify":
            config = json.loads(args.config.read_text())
            results, hashes = verify_capture(args.run, config, read_jobs(args.jobs, config),
                                             read_list(args.list, config))
            report = {"verified_jobs": len(results), "artifact_hashes_verified": hashes}
        else:
            report = export(args)
    except CaptureRefused as error:
        print(f"refused: {error}", file=sys.stderr)
        raise SystemExit(2)
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
