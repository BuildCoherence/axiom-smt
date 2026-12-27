"""Verify a sealed headline capture, then export its data points and the official 2026 bridge."""

from __future__ import annotations

import argparse
from collections import defaultdict
import csv
from dataclasses import dataclass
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
import run as bench_run
import verify_best_overall_2026 as official


CAPTURE_SCHEMA = "axiom-smt-tonight-capture/1"
ARTIFACTS = frozenset({"qualification.json", "request.json", "result.json", "runner.identity",
                       "runner.stderr", "runner.stdout", "tool.cgroup", "tool.output"})
INTERRUPTED = "interrupted before durable completion; cleanup verified"
OFFICIAL_SKIPPED = re.compile(r"^\s*(success|;.*)?\s*$")
END_BY_STATUS = {"completed": "done", "timeout": "timeout", "memout": "memout", "crash": "crash",
                 "malformed": "error", "unsupported": "unsupported"}
SPEC_ID = "sq2026-24s"
MACHINE_ID = "tr9970x-1"
SESSION_PHASE = "axiom-and-yices-same-session"
REFERENCE_PHASE = "yices-reference"
DRIFT_BAND = (0.85, 1.15)
WINNER_CPU_RANGE = (0.5, 20.0)
LIST_FIELDS = ("division", "logic", "path", "input_sha256", "expected")
LOGIC_FIELDS = ("division", "logic", "solver", "family", "files", "decided_24s")
BRIDGE_FIELDS = ("division", "solver", "family", "competitive", "points_24s", "decided_24s", "errors_24s",
                 "wall_s_24s", "cpu_s_24s", "points_20min", "points_24s_on_sample")
WINNER_SCHEMA = "axiom-smt-winner-capture/2"
MERGE_SCHEMA = "winner-supplement-protocol/1"
MERGED_KEYS = ("solvers", "inputs", "limits", "answer_policy", "held_cpus", "slots", "protocol_sha256",
               "list_sha256", "spec_sha256", "machine_sha256", "harness_commit")
FALLBACK_SHARE = 0.01
WINNERS_FIELDS = ("division", "winner")


@dataclass(frozen=True)
class WinnerRun:
    """One winner campaign run: its run directory, frozen configuration and frozen job file."""
    run: Path
    config: Path
    jobs: Path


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


def official_answer(path: Path) -> str | None:
    """Read the answer the way SMT-COMP 2026 does (smtcomp/tool.py at the pinned source revision): over the merged
    solver output, skip blank, `success` and `;` lines; the first remaining line decides and the rest is ignored."""
    raw = path.read_bytes()
    if bench_run.OUTPUT_SEPARATOR not in raw:
        raise CaptureRefused(f"tool output lacks its header separator: {path.parent.name}")
    for line in raw.split(bench_run.OUTPUT_SEPARATOR, 1)[1].decode("utf-8", "replace").splitlines():
        if not OFFICIAL_SKIPPED.match(line):
            return line.strip() if line.strip() in scorer.ANSWERED else None
    return None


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


def _effective_input(config: dict, job: dict) -> str:
    override = config["solvers"][job["solver"]].get("input_overrides", {}).get(job["path"])
    return override["path"] if override else config["inputs"][job["path"]]["path"]


def verify_capture(run_dir: Path, config: dict, jobs: list[dict], listed: dict[str, dict], *,
                   schema: str = CAPTURE_SCHEMA, non_counting: dict[str, str] | None = None,
                   completed_elsewhere: frozenset[str] = frozenset()) -> tuple[list[dict], int]:
    """Return one verified result per job completed here and the artifact hash count, or raise CaptureRefused.

    `non_counting` maps the attempt directories a merge record admits to "fault" (a harness fault) or "pending"
    (reserved when the run stopped); `completed_elsewhere` holds the job keys a supplement run completes.
    """
    non_counting = non_counting or {}
    admitted = set()
    if config.get("schema") != schema or config.get("run_kind") != "full":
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
            if event.get("reason") == INTERRUPTED:
                continue
            if non_counting.get(name) != "fault":
                raise CaptureRefused(f"harness fault in {name}")
            admitted.add(name)
            continue
        requested = json.loads((directory / "request.json").read_text())
        if present != ARTIFACTS | ({"solver.stderr"} if requested.get("stderr_file") else set()):
            raise CaptureRefused(f"completed attempt lacks raw artifacts: {name}")
        result = json.loads((directory / "qualification.json").read_text())
        request = result.get("request", {})
        argv = requested.get("argv")
        if schema == CAPTURE_SCHEMA:
            bound = bool(argv) and argv[-1].endswith("/" + job["path"])
        else:
            bound = (request.get("official_input_name") == job["path"]
                     and request.get("input_path") == _effective_input(config, job) and request["input_path"] in argv)
        if argv != request.get("argv") or not argv or not bound:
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
        rejected_output = result["status"] == "malformed" and logical is None
        adapter = json.loads((directory / "result.json").read_text())
        outcome = adapter.get("outcome", {})
        failed_output = (logical is None and result["status"] in {"timeout", "memout", "crash"}
                         and outcome.get("execution_status") == result["status"]
                         and outcome.get("accounting_valid") is True)
        if logical not in {None, "unknown", *scorer.ANSWERED} or \
                (raw != ([logical] if logical in scorer.ANSWERED else [])
                 and not (rejected_output or failed_output)):
            raise CaptureRefused(f"scored answer differs from the raw output: {name}")
        for field in ("cpu_seconds", "wall_seconds", "peak_memory_bytes"):
            value = result.get(field)
            if type(value) not in (int, float) or value < 0:
                raise CaptureRefused(f"invalid accounting in {name}")
        status = result["status"]
        if status in {"crash", "malformed"} and adapter.get("outcome", {}).get("execution_status") == "unsupported":
            status = "unsupported"
        done[key] = {**job, "status": status, "logical": logical, "raw_logical_answers": raw,
                     "launch": adapter.get("launch", "shim"),
                     "_argv": argv, "_cores": requested.get("physical_cores"),
                     "_qualified_cores": request.get("limits", {}).get("cores"),
                     "malformed_answer": raw[0] if rejected_output and raw else None,
                     "official_answer": official_answer(directory / "tool.output"),
                     "cpu_s": float(result["cpu_seconds"]), "wall_s": float(result["wall_seconds"]),
                     "peak_mem_bytes": int(result["peak_memory_bytes"]),
                     "started_at": reservation["started_at"], "ended_at": event["ended_at"]}
    unadmitted = [event for event in pending.values() if non_counting.get(event["directory"]) != "pending"]
    admitted.update(event["directory"] for event in pending.values())
    expected = {job["job_key"] for job in jobs} - completed_elsewhere
    if unadmitted or set(done) != expected:
        raise CaptureRefused(f"partial capture: {len(done)} of {len(expected)} jobs completed, "
                             f"{len(unadmitted)} reserved without completion")
    if admitted != set(non_counting):
        raise CaptureRefused("non-counting attempts differ from the merge record")
    return [done[job["job_key"]] for job in jobs if job["job_key"] in done], hashes


def _opposite(answer: str) -> str:
    return "unsat" if answer == "sat" else "sat"


def apply_official_answers(results: list[dict]) -> tuple[list[dict], dict[str, list[dict]]]:
    """Score a run the harness rejected as malformed by the official first-line answer; report every other run where
    the official reading and the harness differ, leaving those runs as the harness recorded them."""
    adjusted, differences = [], {"rescored_malformed": [], "completed_differs": [], "crash_with_answer": []}
    for item in results:
        harness = item["logical"] if item["status"] == "completed" and item["logical"] in scorer.ANSWERED else None
        official_said = item["official_answer"]
        note = {"solver": item["solver"], "division": item["division"], "path": item["path"], "rep": item["rep"],
                "harness": item["status"] if harness is None else harness, "official": official_said or "none"}
        if item["status"] == "malformed" and official_said:
            item = {**item, "status": "completed", "logical": official_said}
            differences["rescored_malformed"].append(note)
        elif item["status"] == "completed" and harness != official_said:
            differences["completed_differs"].append(note)
        elif item["status"] == "crash" and official_said:
            differences["crash_with_answer"].append(note)
        adjusted.append(item)
    return adjusted, differences


def build_rows(results: list[dict], config: dict, references: list[dict] = ()) -> list[dict]:
    """Turn verified results into allowlisted rows with D14 verdicts."""
    rows = []
    for item in results:
        truth = config["inputs"][item["path"]]["expected"]
        answer = item["logical"] if item["status"] == "completed" and item["logical"] else "none"
        if answer not in scorer.ANSWERED:
            verdict = "undecided"
        elif truth in scorer.ANSWERED:
            verdict = "correct" if answer == truth else "wrong"
        else:
            verdict = "unconfirmed"
        rows.append({"division": item["division"], "logic": item["logic"], "path": item["path"],
                     "input_sha256": config["inputs"][item["path"]]["sha256"], "solver": item["solver"],
                     "rep": item["rep"], "answer": answer, "end": END_BY_STATUS[item["status"]],
                     "expected": truth if truth in scorer.ANSWERED else "unknown", "verdict": verdict,
                     "model": "unchecked" if answer == "sat" else "-",
                     "cpu_s": item["cpu_s"], "wall_s": item["wall_s"], "peak_mem_bytes": item["peak_mem_bytes"],
                     "_phase": item["phase"]})
    rows = metrics.reconcile_references(rows, references)
    diagnostics = []
    for row, item in zip(rows, results):
        raw = item.get("raw_logical_answers", [])
        if row["solver"] != metrics.AXIOM or item["status"] == "completed" or not raw:
            continue
        verdict = "wrong" if row["expected"] in scorer.ANSWERED and raw[0] != row["expected"] else "unconfirmed"
        # Reconcile raw answers without granting a failed execution scoring eligibility.
        diagnostics.append((row, {**row, "answer": raw[0], "end": "done", "verdict": verdict}))
    reconciled = metrics.reconcile_references([probe for _, probe in diagnostics], [*references, *rows])
    for (row, _), diagnostic in zip(diagnostics, reconciled):
        if diagnostic["verdict"] in metrics.COUNTED_AGAINST:
            row.update(answer=diagnostic["answer"], verdict=diagnostic["verdict"],
                       model="unchecked" if diagnostic["answer"] == "sat" else "-")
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
    winners: dict[str, str] = {}
    for row in standing[metrics.VIEW]["divisions"]:
        if row["eligible"]:
            winners.setdefault(names[row["division"]], row["solver"])
    return {"verified_rows": verified, "bridge": bridge, "logics": logics, "winners": winners,
            "sample_rows": sample_by_solver,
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


def winner_check(repo: Path, selector: str, config: dict, results: list[dict], listed: dict[str, dict],
                 spec_sha: str, machine_id: str) -> tuple[dict, list[dict]]:
    """Bind one same-session winner rerun to its live reference, retaining all rows as evidence."""
    entry, separator, division = selector.partition(":")
    if not separator or not entry or not division:
        raise CaptureRefused("winner check must name ENTRY:DIVISION")
    bench = repo / "bench"
    corrections = metrics.load_toml(bench / "corrections.toml") if (bench / "corrections.toml").exists() else {}
    corrected = {c["id"] for c in corrections.get("correction", [])}
    anchors = [(p, r) for p, r in metrics.load_points(bench / "points" / "2026")
               if p["kind"] == "reference" and p.get("role") == metrics.WINNER_ROLE
               and p["solver"]["entry"] == entry and p["id"] not in corrected]
    if len(anchors) != 1 or division not in anchors[0][0].get("official_24s_winner", []):
        raise CaptureRefused(f"{entry}: expected its only live division-winner anchor for {division}")
    anchor, reference = anchors[0]
    if anchor["spec"]["sha256"] != spec_sha or anchor["machine"]["id"] != machine_id:
        raise CaptureRefused("winner check spec or machine differs from the anchor")
    candidates = [(name, item) for name, item in config["solvers"].items()
                  if name == entry or item.get("official_name") == entry]
    if len(candidates) != 1:
        raise CaptureRefused(f"{entry}: winner configuration entry missing or ambiguous")
    name, item = candidates[0]
    for field in ("official_name", "package_root", "source_archive_sha256", "cores", "arguments", "binary_sha256",
                  "binary"):
        if field not in item or item[field] is None:
            raise CaptureRefused(f"{entry}: winner configuration lacks {field}")
    solver = anchor["solver"]
    if (item["official_name"], item["binary_sha256"], item["source_archive_sha256"],
        _package_relative(item["arguments"], item["package_root"]), item["cores"]) != (
            entry, solver["binary_sha256"], solver["archive_sha256"], solver["arguments"], solver["cores_per_run"]):
        raise CaptureRefused(f"{entry}: winner binary, archive, arguments or cores differ from the anchor")
    mine = [r for r in results if r["solver"] == name]
    if not mine or any(r["phase"] != SESSION_PHASE for r in mine):
        raise CaptureRefused(f"{entry}: winner jobs must use the same-session phase")
    for result in mine:
        argv = [item["binary"], *[arg.replace("{input}", _effective_input(config, result))
                                  for arg in item["arguments"]]]
        cores = result.get("_cores")
        if (result.get("_argv") != argv or not isinstance(cores, list) or len(cores) != item["cores"]
                or len(set(cores)) != len(cores) or result.get("_qualified_cores") != cores):
            raise CaptureRefused(f"{entry}: executed winner arguments or cores differ from the configuration")
    paths = {path for path, row in listed.items() if row["division"] == division}
    reference = [r for r in reference if r["division"] == division and r["solver"] == entry]
    if not paths or sorted(r["path"] for r in reference) != sorted(paths):
        raise CaptureRefused(f"{entry}: anchor file set differs from the listed division")
    reps = {r["rep"] for r in results if r["solver"] == metrics.AXIOM and r["phase"] == SESSION_PHASE}
    expected = {(path, rep) for path in paths for rep in reps}
    if (not reps or reps != set(range(1, max(reps) + 1)) or len(mine) != len(expected)
            or {(r["path"], r["rep"]) for r in mine} != expected
            or any(r["division"] != division for r in mine)):
        raise CaptureRefused(f"{entry}: winner file set or repetitions differ from the session")
    launches = {r["launch"] for r in mine}
    if len(launches) != 1:
        raise CaptureRefused(f"{entry}: winner launch differs between jobs")
    normalized = [{**r, "solver": entry} if r["solver"] == name else r for r in results]
    rows = build_rows(normalized, config)
    selected = {r["path"] for r in reference if r["verdict"] == "correct"
                and r["answer"] in scorer.ANSWERED and r["end"] == "done"
                and r["wall_s"] <= metrics.SCORED_WALL_SECONDS
                and WINNER_CPU_RANGE[0] <= r["cpu_s"] <= WINNER_CPU_RANGE[1]}
    ratio = metrics.drift_ratio([r for r in rows if r["path"] in selected], reference, entry, division)
    if ratio is None:
        raise CaptureRefused(f"{entry}: no correctly decided anchor files in the winner CPU range")
    return ({"entry": entry, "division": division, "reference": anchor["id"], "launch": launches.pop(),
             "files": len(selected), "cpu_ratio": ratio,
             "cpu_ratio_all_files": metrics.drift_ratio(rows, reference, entry, division),
             "band": list(DRIFT_BAND)}, normalized)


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
    check = None
    if getattr(args, "winner_check", None):
        check, results = winner_check(args.repo, args.winner_check, config, results, listed, spec_sha, MACHINE_ID)
    references = metrics.reference_rows(metrics.load_points(bench / "points" / "2026"))
    rows = build_rows(results, config, references)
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
    if check is not None:
        points[SESSION_PHASE]["winner_check"] = check
        if not DRIFT_BAND[0] <= check["cpu_ratio"] <= DRIFT_BAND[1]:
            points[SESSION_PHASE]["flags"] = sorted([*flags, "winner-drift"])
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


def _winner_session(run: WinnerRun, config: dict, summary: dict) -> dict:
    start = json.loads((run.run / "start.json").read_text())
    observed = start.get("machine_observation", {})
    return {"campaign": config["campaign_id"],
            "runner_sha256": next(p["sha256"] for p in config["pins"] if p["path"].endswith("/helpers/run.py")),
            "started": _second(start["started_at"]), "ended": _second(summary["ended_at"]),
            "kernel": observed.get("kernel"),
            "load_start": round(observed["load"][0], 2) if observed.get("load") else None,
            "load_end": round(summary["machine_observation_end"]["load"][0], 2),
            "resumes": len(list(run.run.glob("resume-*.json")))}


def verify_winners(base: WinnerRun, supplement: WinnerRun, merge_path: Path, listed: dict[str, dict],
                   truth: dict) -> tuple[list[dict], int, dict]:
    """Verify a stopped winner run and its supplement as one capture under their merge record, or refuse.

    `truth` is the first capture's configuration: both runs must score against its resolved expected statuses.
    """
    merge = json.loads(merge_path.read_text())
    if merge.get("schema") != MERGE_SCHEMA:
        raise CaptureRefused("unknown merge record schema")
    sides = {"base_run": base, "supplement_run": supplement}
    configs, summaries = {}, {}
    for side, run in sides.items():
        record = merge[side]
        summary_path = run.run / record["summary"]["path"]
        for path, expected in ((run.config, record["config_file_sha256"]), (summary_path, record["summary"]["sha256"]),
                               (run.run / "attempts.jsonl", record["attempts_sha256"])):
            if digest(path) != expected:
                raise CaptureRefused(f"merge record hash differs: {side} {path.name}")
        configs[side] = json.loads(run.config.read_text())
        summaries[side] = json.loads(summary_path.read_text())
        if configs[side].get("campaign_id") != record["campaign_id"]:
            raise CaptureRefused(f"merge record names another campaign: {side}")
    base_cfg, supp_cfg = configs["base_run"], configs["supplement_run"]
    if digest(supplement.jobs) != merge["supplement_run"]["job_list_sha256"]:
        raise CaptureRefused("merge record hash differs: supplement job list")
    for key in MERGED_KEYS:
        if base_cfg.get(key) != supp_cfg.get(key):
            raise CaptureRefused(f"supplement configuration differs from its base: {key}")
    for path, item in base_cfg["inputs"].items():
        first = truth["inputs"].get(path)
        if first is None or (first["sha256"], first.get("expected")) != (item["sha256"], item.get("expected")):
            raise CaptureRefused(f"resolved expected status differs from the first capture: {path}")
    base_jobs = read_jobs(base.jobs, base_cfg)
    supp_jobs = read_jobs(supplement.jobs, supp_cfg)
    base_lines = set(base.jobs.read_text().splitlines())
    if any(line not in base_lines for line in supplement.jobs.read_text().splitlines() if line.strip()):
        raise CaptureRefused("supplement job differs from its base job")
    non_counting = {item["directory"]: "fault" if item["event"] == "fault" else "pending"
                    for item in merge["base_run"]["non_counting_attempts"]}
    base_results, base_hashes = verify_capture(
        base.run, base_cfg, base_jobs, listed, schema=WINNER_SCHEMA, non_counting=non_counting,
        completed_elsewhere=frozenset(job["job_key"] for job in supp_jobs))
    supp_results, supp_hashes = verify_capture(supplement.run, supp_cfg, supp_jobs, listed, schema=WINNER_SCHEMA)
    if (summaries["base_run"].get("finished_jobs") != len(base_results)
            or summaries["supplement_run"].get("complete") is not True
            or summaries["supplement_run"].get("finished_jobs") != len(supp_results)):
        raise CaptureRefused("run summaries differ from the verified journals")
    merged = len(base_results) + len(supp_results)
    if merged != len(base_jobs) or merge["merged_totals"]["merged_finished"] != merged:
        raise CaptureRefused("merged coverage differs from the frozen job list")
    results, differences = apply_official_answers(
        [{**r, "_session": "base_run"} for r in base_results] +
        [{**r, "_session": "supplement_run"} for r in supp_results])
    answers = defaultdict(set)
    for r in results:
        if r["status"] == "completed" and r["logical"] in scorer.ANSWERED and \
                base_cfg["inputs"][r["path"]].get("expected") not in scorer.ANSWERED:
            answers[r["path"]].add(r["logical"])
    split = sorted(path for path, found in answers.items() if len(found) > 1)
    if split or merge["checks"]["cross_run_record_answers"]["conflicts"] != 0:
        raise CaptureRefused(f"cross-run answer contradiction on {len(split)} files: {split[:3]}")
    sessions = {side: _winner_session(run, configs[side], summaries[side]) for side, run in sides.items()}
    return results, base_hashes + supp_hashes, {"merge_sha256": digest(merge_path), "sessions": sessions,
                                                "config": base_cfg, "official_reading": differences}


def sanity_counts(rows: list[dict], official_rows: list[dict]) -> dict[str, dict]:
    """Per division, count the files the entrant decided officially within 24 s and those of them that end here in
    crash, error or the opposite answer; over 1% fails the master plan's per-division sanity check."""
    official_by_path = {r["path"]: r for r in official_rows}
    counts: dict[str, dict] = {}
    for row in rows:
        item = counts.setdefault(row["division"], {"officially_decided": 0, "failed_here": 0})
        ref = official_by_path.get(row["path"])
        if (row["rep"] != 1 or ref is None or ref["answer"] not in scorer.ANSWERED or ref["verdict"] == "wrong"
                or ref["wall_s"] > metrics.SCORED_WALL_SECONDS):
            continue
        item["officially_decided"] += 1
        item["failed_here"] += row["end"] in {"crash", "error"} or \
            (row["answer"] in scorer.ANSWERED and row["answer"] != ref["answer"])
    return counts


def fallback_divisions(counts: dict[str, dict]) -> list[str]:
    return sorted(d for d, c in counts.items() if c["failed_here"] > FALLBACK_SHARE * c["officially_decided"])


def _slug(name: str) -> str:
    return re.sub(r"[^a-z0-9]+", "-", name.lower()).strip("-")


def _package_relative(arguments: list[str], package_root: str) -> list[str]:
    prefix = package_root.rstrip("/") + "/"
    return [arg.replace(prefix, "{package}/") for arg in arguments]


def export_winners(args: argparse.Namespace) -> dict:
    """Verify the merged winner capture, then write one reference data point per winning entry and the
    official 24-second division winners."""
    started = time.monotonic()
    base = WinnerRun(args.base_run, args.base_config, args.base_jobs)
    supplement = WinnerRun(args.supplement_run, args.supplement_config, args.supplement_jobs)
    listed = read_list(args.list, json.loads(base.config.read_text()))
    results, hashes, provenance = verify_winners(base, supplement, args.merge, listed,
                                                 json.loads(args.truth_config.read_text()))
    verified_at = time.monotonic()
    bridge = official_bridge(args.official, listed)
    bridged_at = time.monotonic()
    config = provenance["config"]
    entries = {solver: item.get("official_name", solver) for solver, item in config["solvers"].items()}
    rows = build_rows([{**r, "solver": entries[r["solver"]]} for r in results], config)
    bench = args.repo / "bench"
    spec_path, machine_path = bench / "specs" / f"{SPEC_ID}.toml", bench / "machines" / f"{MACHINE_ID}.toml"
    spec, machine = metrics.load_toml(spec_path), metrics.load_toml(machine_path)
    limits = config["limits"]
    if ((spec["scored_wall_seconds"], spec["kill_wall_seconds"], spec["cpu_seconds_per_core"], spec["memory_bytes"],
         spec["list_sha256"]) != (limits["scored_wall_seconds"], limits["runexec_wall_seconds"],
                                  limits["cpu_seconds_per_core"], limits["memory_bytes"], config["list_sha256"])):
        raise CaptureRefused("winner limits or list differ from the committed spec")
    sessions = provenance["sessions"]
    points_dir = bench / "points" / "2026"
    files: dict[Path, bytes] = {}
    summary = {}
    for solver, item in sorted(config["solvers"].items()):
        entry = entries[solver]
        selected = [r for r in rows if r["solver"] == entry]
        mine = [r for r in results if r["solver"] == solver]
        if not selected:
            continue
        official_archive = (bridge["submissions"].get(entry, {}).get("archive") or {}).get("h", {}).get("sha256")
        if official_archive and official_archive != item["source_archive_sha256"]:
            raise CaptureRefused(f"{entry}: package archive differs from the official submission")
        divisions = sorted({r["division"] for r in selected})
        for division in divisions:
            if sorted(r["path"] for r in selected if r["division"] == division) != \
                    sorted(p for p, i in listed.items() if i["division"] == division):
                raise CaptureRefused(f"{entry}: {division} rows differ from the listed files")
        sanity = sanity_counts(selected, bridge["sample_rows"].get(entry, []))
        flags = [f"fallback:{d}" for d in fallback_divisions(sanity)]
        rescored = [n for n in provenance["official_reading"]["rescored_malformed"] if n["solver"] == solver]
        if item["cores"] != 1:
            flags.append(f"cores-{item['cores']}")
        used = [{**sessions[side], "jobs": sum(r["_session"] == side for r in mine)}
                for side in sessions if any(r["_session"] == side for r in mine)]
        start = min(r["started_at"] for r in mine)
        point_id = f"{_compact(start)}-{SPEC_ID}-{_slug(entry)}-{item['binary_sha256'][:12]}"
        point = {"schema": metrics.POINT_SCHEMA, "id": point_id, "kind": "reference", "role": metrics.WINNER_ROLE,
                 "solver": {"name": entry, "entry": entry, "source": "SMT-COMP 2026 submission",
                            "archive_sha256": item["source_archive_sha256"], "binary_sha256": item["binary_sha256"],
                            "arguments": _package_relative(item["arguments"], item["package_root"]),
                            "cores_per_run": item["cores"]},
                 "divisions": divisions,
                 "official_24s_winner": sorted(d for d in divisions if bridge["winners"].get(d) == entry),
                 "compared_with": [], "flags": sorted(flags), "sanity_check": sanity,
                 "answer_reading": {"rule": "official first line (smtcomp/tool.py)",
                                    "rescored_malformed": len(rescored)},
                 "spec": {"id": SPEC_ID, "sha256": digest(spec_path), "list_sha256": config["list_sha256"]},
                 "machine": {"id": MACHINE_ID, "sha256": digest(machine_path), "kernel": used[0]["kernel"],
                             "cpu_model": machine["cpu_model"], "load_start": used[0]["load_start"],
                             "load_end": used[-1]["load_end"], "slots_held": config["slots"]},
                 "harness": {"commit": config["harness_commit"], "benchexec": "3.27",
                             "runner_sha256": used[0]["runner_sha256"]},
                 "sessions": used, "merge_record_sha256": provenance["merge_sha256"],
                 "resumes": sum(s["resumes"] for s in used),
                 "capture": {"jobs": len(results), "artifact_hashes_verified": hashes},
                 "started": _second(start), "ended": _second(max(r["ended_at"] for r in mine))}
        data = rows_tsv(selected)
        point["rows"] = {"path": f"{point_id}.rows.tsv", "sha256": metrics.sha256_bytes(data), "count": len(selected)}
        reject_private(point)
        reject_private([[r[f] for f in metrics.ROW_FIELDS if isinstance(r[f], str)] for r in selected], "rows")
        files[points_dir / f"{point_id}.rows.tsv"] = data
        files[points_dir / f"{point_id}.json"] = (json.dumps(point, indent=2, sort_keys=True) + "\n").encode()
        summary[point_id] = {"rows": len(selected), "divisions": divisions, "flags": point["flags"],
                             "official_24s_winner": point["official_24s_winner"]}
    measured = {(r["division"], r["solver"]) for r in rows}
    uncovered = sorted(d for d, w in bridge["winners"].items() if (d, w) not in measured)
    files[bench / "official" / "2026" / "sq-24s-winners.tsv"] = _tsv(
        [{"division": d, "winner": w} for d, w in sorted(bridge["winners"].items())], WINNERS_FIELDS)
    for path, data in files.items():
        if path.exists() and path.read_bytes() != data:
            raise CaptureRefused(f"committed files are add-only: {path.name} exists with other bytes")
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
    usage = resource.getrusage(resource.RUSAGE_SELF)
    return {"points": summary, "verified_jobs": len(results), "artifact_hashes_verified": hashes,
            "official_rows_reproduced": bridge["verified_rows"],
            "official_winners_not_in_this_capture": uncovered,
            "seconds": {"verify_capture": round(verified_at - started, 1),
                        "official_bridge": round(bridged_at - verified_at, 1),
                        "total": round(time.monotonic() - started, 1)},
            "peak_rss_bytes": usage.ru_maxrss * 1024}


def _winner_arguments(command: argparse.ArgumentParser) -> None:
    for side in ("base", "supplement"):
        command.add_argument(f"--{side}-run", type=Path, required=True, help=f"{side} run directory (read only)")
        command.add_argument(f"--{side}-config", type=Path, required=True)
        command.add_argument(f"--{side}-jobs", type=Path, required=True)
    command.add_argument("--merge", type=Path, required=True, help="the supplement's merge record")
    command.add_argument("--truth-config", type=Path, required=True,
                         help="first capture configuration holding the resolved expected statuses")
    command.add_argument("--list", type=Path, required=True, help="Measurement Spec list TSV")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    for name in ("verify-winners", "export-winners"):
        command = sub.add_parser(name)
        _winner_arguments(command)
        if name == "export-winners":
            command.add_argument("--official", type=Path, required=True,
                                 help="official SMT-COMP 2026 results directory")
            command.add_argument("--repo", type=Path, default=Path(__file__).resolve().parents[2])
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
            command.add_argument("--winner-check", metavar="ENTRY:DIVISION",
                                 help="check one same-session winner rerun against its live division-winner point")
            command.add_argument("--repo", type=Path, default=Path(__file__).resolve().parents[2])
    args = parser.parse_args()
    try:
        if args.command == "verify":
            config = json.loads(args.config.read_text())
            results, hashes = verify_capture(args.run, config, read_jobs(args.jobs, config),
                                             read_list(args.list, config))
            report = {"verified_jobs": len(results), "artifact_hashes_verified": hashes,
                      "official_reading": apply_official_answers(results)[1]}
        elif args.command == "verify-winners":
            base = WinnerRun(args.base_run, args.base_config, args.base_jobs)
            results, hashes, provenance = verify_winners(
                base, WinnerRun(args.supplement_run, args.supplement_config, args.supplement_jobs), args.merge,
                read_list(args.list, json.loads(base.config.read_text())), json.loads(args.truth_config.read_text()))
            report = {"verified_jobs": len(results), "artifact_hashes_verified": hashes,
                      "sessions": provenance["sessions"], "official_reading": provenance["official_reading"]}
        elif args.command == "export-winners":
            report = export_winners(args)
        else:
            report = export(args)
    except CaptureRefused as error:
        print(f"refused: {error}", file=sys.stderr)
        raise SystemExit(2)
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
