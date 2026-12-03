#!/usr/bin/env python3

import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import sys
from collections import Counter, defaultdict

import run
from materialize_2026_selection import DIVISIONS, DIVISIONS_SHA256, identity
from smtcomp_2026_selection_sources import (OFFICIAL_COMMIT, SOURCE_SHA256,
                                            SOURCE_URL_PREFIX, TRACK_FILES)


SHA256 = re.compile(r"[0-9a-f]{64}\Z")
IDENTITY = re.compile(r"[A-Za-z0-9][A-Za-z0-9._-]*\Z")
TRACKS = tuple(TRACK_FILES)
ROLE_NAMES = {"breadth", "arithmetic_specialist", "x1_sat_engine"}
SMT_ANSWERS = {"sat", "unsat", "unknown"}
SAT_ANSWERS = {"s SATISFIABLE": ("sat", 10), "s UNSATISFIABLE": ("unsat", 20),
               "s UNKNOWN": ("unknown", 0)}
BENCH_EXEC_VERSION = "runexec 3.27"
X11_LIMITS = (60, 1200)
PUBLISHED_STANDINGS = Path(__file__).with_name("fixtures") / "best-overall-2026-published.json"


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode()


def digest_bytes(value):
    return hashlib.sha256(value).hexdigest()


def digest_file(path):
    sha = hashlib.sha256()
    with Path(path).open("rb") as source:
        for block in iter(lambda: source.read(1024 * 1024), b""):
            sha.update(block)
    return sha.hexdigest()


def pinned_file(path, expected):
    path = Path(path)
    if not path.is_absolute() or path.is_symlink() or not path.is_file():
        return "unavailable"
    if digest_file(path) != expected:
        return "pin_drift"
    return None


def _require(condition, message):
    if not condition:
        raise ValueError(message)


def validate_job(job):
    _require(type(job) is dict and set(job) == {"fleet", "bindings", "cases", "limits"},
             "job fields differ")
    fleet, bindings, cases, limits = (job[key] for key in ("fleet", "bindings", "cases", "limits"))
    _require(type(fleet) is dict and fleet and type(bindings) is dict and set(bindings) == set(fleet),
             "fleet bindings differ")
    _require(type(cases) is list and cases, "case list is empty")
    for name, solver in fleet.items():
        _require(type(name) is str and IDENTITY.fullmatch(name) and type(solver) is dict and
                 {"format", "binary_sha256", "arguments", "source"} <= set(solver) and
                 set(solver) <= {"format", "binary_sha256", "arguments", "source", "role",
                                 "local_tracks", "published_solvers"},
                 "solver entry differs")
        _require(solver["format"] in ("smt2", "cnf") and type(solver["binary_sha256"]) is str and
                 SHA256.fullmatch(solver["binary_sha256"]) and type(solver["source"]) is str and
                 solver["source"], "solver identity differs")
        args = solver["arguments"]
        _require(type(args) is list and all(type(arg) is str and arg for arg in args) and
                 sum(arg.count("{input}") for arg in args) == 1 and
                 all("{" not in arg.replace("{input}", "") and
                     "}" not in arg.replace("{input}", "") for arg in args),
                 "solver arguments differ")
        _require(type(bindings[name]) is str and Path(bindings[name]).is_absolute(),
                 "binary binding is not absolute")
        metadata = {"role", "local_tracks", "published_solvers"} & set(solver)
        _require(not metadata or metadata == {"role", "local_tracks", "published_solvers"},
                 "solver coverage metadata is incomplete")
        if metadata:
            _require(solver["role"] in ROLE_NAMES and type(solver["local_tracks"]) is list and
                     solver["local_tracks"] and len(solver["local_tracks"]) ==
                     len(set(solver["local_tracks"])) and
                     all(track in (*TRACKS, "X1") for track in solver["local_tracks"]) and
                     type(solver["published_solvers"]) is dict and
                     all(track in TRACKS and type(submission) is str and submission
                         for track, submission in solver["published_solvers"].items()),
                     "solver coverage metadata differs")
    ids = set()
    for case in cases:
        _require(type(case) is dict and {"id", "path", "sha256", "format"} <= set(case) and
                 set(case) <= {"id", "path", "sha256", "format", "official_id"},
                 "case fields differ")
        _require(type(case["id"]) is str and IDENTITY.fullmatch(case["id"]) and
                 case["id"] not in ids and type(case["path"]) is str and
                 Path(case["path"]).is_absolute() and type(case["sha256"]) is str and
                 SHA256.fullmatch(case["sha256"]) and case["format"] in ("smt2", "cnf"),
                 "case identity differs")
        ids.add(case["id"])
        if "official_id" in case:
            _require(type(case["official_id"]) is str and case["official_id"],
                     "official case identity differs")
    run_ids = [f"{case['id']}--{name}" for case in cases
               for name, solver in fleet.items() if case["format"] == solver["format"]]
    _require(run_ids and len(run_ids) == len(set(run_ids)),
             "matched schedule is empty or has a duplicate run ID")
    _require(type(limits) is dict and set(limits) ==
             {"wall_seconds", "cpu_seconds", "memory_bytes", "cores"}, "limits differ")
    for name in ("wall_seconds", "cpu_seconds", "memory_bytes"):
        _require(type(limits[name]) is int and limits[name] > 0, f"invalid {name}")
    cores = limits["cores"]
    _require(type(cores) is list and 1 <= len(cores) <= 4 and
             all(type(core) is int and core >= 0 for core in cores) and
             len(set(cores)) == len(cores), "invalid cores")


def published_evidence(job, manifest_path, source_dir):
    manifest_path, source_dir = Path(manifest_path), Path(source_dir)
    manifest = json.loads(manifest_path.read_text())
    _require(manifest.get("schema") == "axiom-smtcomp-2026-selection-v1" and
             manifest.get("official_commit") == OFFICIAL_COMMIT and
             manifest.get("official_sources") ==
             {name: {"url": SOURCE_URL_PREFIX + name, "sha256": sha}
              for name, sha in SOURCE_SHA256.items()}, "selection source identity differs")
    _require(digest_file(DIVISIONS) == DIVISIONS_SHA256, "division map drift")
    divisions = json.loads(DIVISIONS.read_text())
    lookup = {track: {logic: division for division, logics in groups.items()
                      for logic in logics} for track, groups in divisions.items()}
    selected = {row["id"]: row for row in manifest["benchmarks"]}
    _require(len(selected) == len(manifest["benchmarks"]) and
             digest_bytes(canonical(manifest["benchmarks"])) == manifest.get("selection_sha256"),
             "selection manifest benchmark identity differs")
    wanted = {}
    for case in job["cases"]:
        _require(case["format"] != "smt2" or "official_id" in case,
                 "SMT case lacks official_id for published comparison")
        if "official_id" not in case:
            continue
        key = case["official_id"]
        _require(key in selected and selected[key]["input"]["sha256"] == case["sha256"] and
                 case["format"] == "smt2", "case differs from selected official input")
        wanted[case["id"]] = selected[key]
    _require(wanted, "no selected official SMT cases")
    wanted_by_id = {row["id"]: row for row in wanted.values()}
    _require(len(wanted_by_id) == len(wanted), "duplicate selected official case")
    coverage = {track: {division: {"published_entrants": set(),
                                   "local_references": [], "published_references": [],
                                   "track_gaps": [], "unrepresented_entrants": []}
                        for division in divisions[track]} for track in TRACKS}
    rows = {}
    seen = set()
    selected_tracks = set()
    wanted_ids = {row["id"] for row in wanted.values()}
    for track, source_name in TRACK_FILES.items():
        path = source_dir / source_name
        _require(path.is_file() and not path.is_symlink() and
                 digest_file(path) == SOURCE_SHA256[source_name],
                 f"published source missing or drifted: {source_name}")
        with gzip.open(path, "rt") as source:
            for row in json.load(source)["results"]:
                _require(row["track"] == track, f"published track differs: {source_name}")
                division = lookup[track].get(row["file"]["logic"])
                _require(division is not None, f"unmapped published logic: {track}")
                coverage[track][division]["published_entrants"].add(row["solver"])
                key = identity(row["file"])
                if key not in wanted_ids or track not in wanted_by_id[key]["tracks"]:
                    continue
                _require(wanted_by_id[key]["tracks"][track]["division"] == division,
                         f"selected division differs: {track}/{key}")
                selected_tracks.add((track, key))
                pair = (track, key, row["solver"])
                _require(pair not in seen, f"duplicate published result: {pair}")
                seen.add(pair)
                rows[pair] = {"source": {"url": SOURCE_URL_PREFIX + source_name,
                                         "sha256": SOURCE_SHA256[source_name],
                                         "commit": OFFICIAL_COMMIT,
                                         "row_sha256": digest_bytes(canonical(row))},
                              "result": row["result"], "cpu_seconds": row["cpu_time"],
                              "wall_seconds": row["wallclock_time"],
                              "memory_bytes": row["memory_usage"],
                              "nb_answers": row.get("nb_answers")}
    _require(selected_tracks == {(track, key) for key, benchmark in wanted_by_id.items()
                                 for track in benchmark["tracks"]},
             "selected official track has no published result")
    for track, groups in coverage.items():
        for division, group in groups.items():
            for solver_id, solver in job["fleet"].items():
                if "role" not in solver:
                    continue
                published_name = solver["published_solvers"].get(track)
                if track in solver["local_tracks"] and published_name in group["published_entrants"]:
                    group["local_references"].append(solver_id)
                elif solver["role"] != "x1_sat_engine" and published_name in group["published_entrants"]:
                    group["track_gaps"].append(solver_id)
                if published_name in group["published_entrants"]:
                    group["published_references"].append(solver_id)
            known = {job["fleet"][name]["published_solvers"].get(track)
                     for name in group["published_references"]}
            group["unrepresented_entrants"] = sorted(group["published_entrants"] - known)
            group["published_entrants"] = sorted(group["published_entrants"])
    return ({"schema": "axiom-reference-published-2026-v1",
             "selection_manifest_sha256": digest_file(manifest_path),
             "official_commit": OFFICIAL_COMMIT,
             "source_sha256": {name: SOURCE_SHA256[name] for name in TRACK_FILES.values()},
             "coverage": coverage}, wanted, rows)


def publish_comparison(evidence, selected, published_rows, job, records):
    by_run = {(row["request"]["case"], row["request"]["solver"]): row for row in records}
    comparisons = []
    rankings = {}
    for case in job["cases"]:
        if case["id"] not in selected:
            continue
        benchmark = selected[case["id"]]
        for track, track_data in benchmark["tracks"].items():
            ranking = rankings.setdefault((track, track_data["division"]),
                                          {"track": track, "division": track_data["division"],
                                           "verification": "unverified_bounded_sample",
                                           "pending_references": []})
            mapped = False
            for solver_id, solver in job["fleet"].items():
                submission = solver.get("published_solvers", {}).get(track)
                if submission is None:
                    continue
                mapped = True
                local = by_run.get((case["id"], solver_id))
                published = published_rows.get((track, benchmark["id"], submission))
                status = local["status"] if local else "not_scheduled"
                qualified = (track == "SingleQuery" and track in
                             solver.get("local_tracks", ()) and status == "completed" and
                             published is not None)
                if not qualified:
                    ranking["verification"] = "unverified_pending_matched_run"
                    ranking["pending_references"].append({"case": case["id"],
                                                          "solver": solver_id,
                                                          "local_status": status})
                comparisons.append({"case": case["id"], "official_id": benchmark["id"],
                                    "track": track, "division": track_data["division"],
                                    "solver": solver_id, "published_solver": submission,
                                    "published": published,
                                    "local_qualification": (f"{case['id']}--{solver_id}/qualification.json"
                                                            if local else None),
                                    "local_status": status,
                                    "local_evidence": ("matched_sample" if qualified else
                                                       "pending_matched_run")})
            if not mapped:
                ranking["verification"] = "unverified_pending_matched_run"
                ranking["pending_references"].append({"case": case["id"], "solver": None,
                                                      "local_status": "no_reference"})
    evidence["comparisons"] = comparisons
    evidence["rankings"] = sorted(rankings.values(), key=lambda row: (row["track"], row["division"]))
    return evidence


def _published_stratum(division, solver, row):
    wall = row["wall_seconds"]
    band = "under_60" if wall <= 60 else "between_60_and_1200" if wall <= 1200 else "over_1200"
    return (division, solver, row["result"], band)


def _x11_sample(job, selected, published_rows, max_cases):
    _require(type(max_cases) is int and 1 <= max_cases <= 16,
             "X11 max_cases must be between 1 and 16")
    strata = {}
    divisions = {}
    for case in job["cases"]:
        _require(case["format"] == "smt2" and case["id"] in selected and
                 "SingleQuery" in selected[case["id"]]["tracks"],
                 "X11 requires selected Single Query SMT cases")
        benchmark = selected[case["id"]]
        division = benchmark["tracks"]["SingleQuery"]["division"]
        entries = set()
        for solver_id, solver in job["fleet"].items():
            submission = solver.get("published_solvers", {}).get("SingleQuery")
            row = published_rows.get(("SingleQuery", benchmark["id"], submission))
            if solver["format"] == "smt2" and row is not None:
                entries.add(_published_stratum(division, solver_id, row))
        _require(entries, f"X11 case has no published fleet row: {case['id']}")
        strata[case["id"]] = entries
        divisions[case["id"]] = division
    chosen = []
    covered = set()
    remaining = {case["id"] for case in job["cases"]}
    order = {case["id"]: case for case in job["cases"]}
    for division in sorted(set(divisions.values())):
        candidates = [case_id for case_id in remaining if divisions[case_id] == division]
        if not candidates or len(chosen) == max_cases:
            break
        case_id = min(candidates, key=lambda key: (-len(strata[key] - covered),
                                                    digest_bytes(key.encode())))
        chosen.append(case_id)
        covered.update(strata[case_id])
        remaining.remove(case_id)
    while remaining and len(chosen) < max_cases:
        case_id = min(remaining, key=lambda key: (-len(strata[key] - covered),
                                                 digest_bytes(key.encode())))
        if not strata[case_id] - covered:
            break
        chosen.append(case_id)
        covered.update(strata[case_id])
        remaining.remove(case_id)
    sample = {**job, "cases": [order[case_id] for case_id in chosen]}
    return sample, {"candidate_cases": len(job["cases"]), "max_cases": max_cases,
                    "selected_cases": chosen,
                    "frame_strata": len(set().union(*strata.values())),
                    "sample_strata": len(covered),
                    "strata": [list(item) for item in sorted(covered)]}


def published_leaders(divisions):
    fixture = json.loads(PUBLISHED_STANDINGS.read_text())
    _require(fixture["source_revision"] == OFFICIAL_COMMIT and
             all(fixture["source_sha256"].get(name) == sha
                 for name, sha in SOURCE_SHA256.items()),
             "published standings source identity differs")
    result = {}
    fixture_names = {division.replace("+", "_"): division for division in divisions}
    for view in ("parallel", "sequential"):
        grouped = defaultdict(list)
        for row in fixture["published"]["SingleQuery"][view]["rows"]:
            if row[0] in fixture_names:
                grouped[fixture_names[row[0]]].append(row)
        for division in divisions:
            if grouped[division]:
                index = 6 if view == "parallel" else 5
                result[(division, view)] = min(grouped[division],
                                               key=lambda row: (-row[2], row[index], row[1]))[1]
    _require(set(result) == {(division, view) for division in divisions
                             for view in ("parallel", "sequential")},
             "published standings lack a sampled division")
    return result


def _x11_observation(root, case_id, solver_id):
    path = root / f"{case_id}--{solver_id}" / "qualification.json"
    if not path.is_file():
        return {"qualification": None, "status": "not_attempted", "logical": None,
                "cpu_seconds": None, "wall_seconds": None, "peak_memory_bytes": None,
                "request": None}
    row = json.loads(path.read_text())
    return {"qualification": str(path), "status": row["status"],
            "logical": row["logical"], "cpu_seconds": row["cpu_seconds"],
            "wall_seconds": row["wall_seconds"],
            "peak_memory_bytes": row["peak_memory_bytes"], "request": row["request"]}


def _x11_order(entries, limit):
    totals = defaultdict(lambda: {"correct": 0, "wrong": 0, "wall_seconds": 0.0,
                                  "complete": True})
    for row in entries:
        result = totals[row["solver"]]
        local = row[f"local_{limit}"]
        truth = row["selected_status"]
        result["complete"] &= local["status"] != "not_attempted"
        if local["status"] == "completed" and local["logical"] in ("sat", "unsat"):
            if truth in ("sat", "unsat"):
                result["wrong"] += int(local["logical"] != truth)
                result["correct"] += int(local["logical"] == truth)
                if local["logical"] == truth:
                    result["wall_seconds"] += local["wall_seconds"]
            else:
                result["complete"] = False
    order = sorted(totals, key=lambda solver: (totals[solver]["wrong"],
                                               -totals[solver]["correct"],
                                               totals[solver]["wall_seconds"], solver))
    return order, dict(totals)


def _x11_divergence(local_60, local_1200, paired):
    if not paired:
        return "unmatched_pair"
    first = local_60["logical"] if local_60["status"] == "completed" else None
    second = local_1200["logical"] if local_1200["status"] == "completed" else None
    first_known, second_known = first in ("sat", "unsat"), second in ("sat", "unsat")
    if first_known and second_known and first != second:
        return "logical_conflict"
    if not first_known and second_known:
        return "answer_gained"
    if first_known and not second_known:
        return "answer_lost"
    if local_60["status"] != local_1200["status"]:
        return "status_changed"
    return "same_outcome"


def _x11_inversions(first_order, second_order):
    second_positions = {solver: index for index, solver in enumerate(second_order)}
    return [[first, second] for index, first in enumerate(first_order)
            for second in first_order[index + 1:]
            if second_positions[first] > second_positions[second]]


def _x11_report(sample, sampling, selected, published_rows, evidence, leaders, output_root):
    observations = []
    by_division = defaultdict(list)
    for case in sample["cases"]:
        benchmark = selected[case["id"]]
        division = benchmark["tracks"]["SingleQuery"]["division"]
        for solver_id, solver in sample["fleet"].items():
            if solver["format"] != "smt2":
                continue
            submission = solver.get("published_solvers", {}).get("SingleQuery")
            published = published_rows.get(("SingleQuery", benchmark["id"], submission))
            local_60 = _x11_observation(output_root / "limit-60", case["id"], solver_id)
            local_1200 = _x11_observation(output_root / "limit-1200", case["id"], solver_id)
            requests = (local_60["request"], local_1200["request"])
            paired = (all(request is not None for request in requests) and
                      all(request["input_sha256"] == case["sha256"] and
                          request["binary_sha256"] == solver["binary_sha256"] for request in requests) and
                      all(requests[0][key] == requests[1][key] for key in
                          ("binary_sha256", "config_sha256", "input_sha256", "argv", "runtime")) and
                      all(request["limits"]["memory_bytes"] == sample["limits"]["memory_bytes"] and
                          request["limits"]["cores"] == sample["limits"]["cores"] and
                          request["limits"]["wall_seconds"] == limit and
                          request["limits"]["cpu_seconds"] == limit
                          for request, limit in zip(requests, X11_LIMITS)))
            if published is None:
                relation = "no_published_reference"
            elif local_1200["status"] != "completed":
                relation = "no_local_answer"
            elif published["result"] in ("sat", "unsat"):
                relation = ("agrees" if local_1200["logical"] == published["result"]
                            else "disagrees" if local_1200["logical"] in ("sat", "unsat")
                            else "no_local_answer")
            else:
                relation = "published_unresolved"
            row = {"case": case["id"], "official_id": benchmark["id"],
                   "division": division, "solver": solver_id,
                   "published_solver": submission, "selected_status": benchmark.get("status"),
                   "input_sha256": case["sha256"],
                   "stratum": list(_published_stratum(division, solver_id, published))
                   if published is not None else None,
                   "published": published, "local_60": local_60,
                   "local_1200": local_1200, "paired_identity": paired,
                   "limit_divergence": _x11_divergence(local_60, local_1200, paired),
                   "published_answer_relation": relation}
            if (relation == "agrees" and local_1200["wall_seconds"] is not None and
                    published["wall_seconds"] > 0):
                row["wall_ratio_local_to_published"] = (local_1200["wall_seconds"] /
                                                        published["wall_seconds"])
            observations.append(row)
            by_division[division].append(row)
    divisions = []
    for division, entries in sorted(by_division.items()):
        order_60, scores_60 = _x11_order(entries, 60)
        order_1200, scores_1200 = _x11_order(entries, 1200)
        inversions = _x11_inversions(order_60, order_1200)
        mapped = {solver.get("published_solvers", {}).get("SingleQuery"): solver_id
                  for solver_id, solver in sample["fleet"].items()}
        missing_leaders = {view: name for (name_division, view), name in leaders.items()
                           if name_division == division and name not in mapped}
        division_cases = {row["case"]: row["official_id"] for row in entries}
        leader_outcomes = {
            view: [{"case": case_id, "official_id": official_id,
                    "published": published_rows.get(("SingleQuery", official_id, name))}
                   for case_id, official_id in division_cases.items()]
            for (name_division, view), name in leaders.items() if name_division == division
        }
        incomplete = (len(order_60) < 2 or any(not row["paired_identity"] or
                     (row["published_solver"] is not None and row["published"] is None) or
                     row["local_60"]["status"] not in ("completed", "timeout", "memout") or
                     row["local_1200"]["status"] not in ("completed", "timeout", "memout") or
                     row["published_answer_relation"] == "disagrees" or
                     row["selected_status"] not in ("sat", "unsat") for row in entries) or
                     any(not value["complete"] or value["wrong"]
                         for value in (*scores_60.values(), *scores_1200.values())))
        verification = ("unverified_missing_published_leader" if missing_leaders else
                        "unverified_incomplete_sample" if incomplete else
                        "bounded_sample_only")
        divisions.append({"division": division, "rank_60": order_60,
                          "rank_1200": order_1200, "scores_60": scores_60,
                          "scores_1200": scores_1200, "inversions": inversions,
                          "limit_divergences": dict(sorted(Counter(
                              row["limit_divergence"] for row in entries).items())),
                          "published_top_rows": {view: name for (name_division, view), name in leaders.items()
                                                 if name_division == division},
                          "published_top_outcomes": leader_outcomes,
                          "missing_leaders": missing_leaders, "verification": verification})
    return {"schema": "axiom-reference-x11-2026-v1", "sampling": sampling,
            "source": {"official_commit": OFFICIAL_COMMIT,
                       "selection_manifest_sha256": evidence["selection_manifest_sha256"],
                       "source_sha256": evidence["source_sha256"],
                       "published_standings_sha256": digest_file(PUBLISHED_STANDINGS)},
            "limits": list(X11_LIMITS), "comparison": observations,
            "divisions": divisions,
            "uncertainty": "Selected original inputs and bounded local hardware runs do not establish population or scrambled-competition rankings."}


def run_x11(job, output_root, *, manifest_path, published_source_dir, max_cases=4):
    validate_job(job)
    output_root = Path(output_root)
    _require(output_root.is_absolute() and not output_root.exists(),
             "output must be an unused absolute path")
    evidence, selected, published_rows = published_evidence(job, manifest_path,
                                                            published_source_dir)
    sample, sampling = _x11_sample(job, selected, published_rows, max_cases)
    sample_divisions = {selected[case["id"]]["tracks"]["SingleQuery"]["division"]
                        for case in sample["cases"]}
    leaders = published_leaders(sample_divisions)
    standings_sha = digest_file(PUBLISHED_STANDINGS)
    output_root.mkdir(mode=0o700)
    summaries = {}
    for limit in X11_LIMITS:
        paired_job = {**sample, "limits": {**sample["limits"],
                                            "wall_seconds": limit, "cpu_seconds": limit}}
        summaries[str(limit)] = run_job(paired_job, output_root / f"limit-{limit}",
                                        manifest_path=manifest_path,
                                        published_source_dir=published_source_dir)
    _require(digest_file(PUBLISHED_STANDINGS) == standings_sha,
             "published standings changed during X11 runs")
    report = _x11_report(sample, sampling, selected, published_rows, evidence, leaders,
                         output_root)
    report["runs"] = {limit: {"summary": f"limit-{limit}/summary.json",
                              "job_sha256": summary["job_sha256"],
                              "scheduled": summary["scheduled"],
                              "attempted": summary["attempted"]}
                      for limit, summary in summaries.items()}
    (output_root / "x11-calibration.json").write_bytes(canonical(report) + b"\n")
    return report


def classify_output(protocol, output, fields):
    reason = fields.get("terminationreason")
    if reason in ("walltime", "cputime", "softtimelimit"):
        return "timeout", None
    if reason == "memory":
        return "memout", None
    if reason is not None or "exitsignal" in fields:
        return "crash", None
    code = int(fields["returnvalue"])
    lines = [line.strip() for line in output.decode("utf-8", "replace").splitlines()
             if line.strip()]
    if protocol == "smt2":
        if code in (0, 1) and lines and all(line == "unsupported" for line in lines):
            return "unsupported", None
        if code != 0:
            return "crash", None
        if len(lines) == 1 and lines[0] in SMT_ANSWERS:
            return "completed", lines[0]
        return "malformed", None
    statuses = [line for line in lines if line.startswith("s ")]
    if len(statuses) == 1 and statuses[0] in SAT_ANSWERS:
        logical, expected_code = SAT_ANSWERS[statuses[0]]
        if code != expected_code:
            return "crash", None
        if all(line.startswith(("c ", "v ", "s ")) or line == "c" for line in lines):
            return "completed", logical
    return ("crash" if code not in (0, 10, 20) else "malformed"), None


def run_one(solver_id, solver, binary, case, limits, run_root, runtime):
    argv = [binary, *(arg.replace("{input}", case["path"]) for arg in solver["arguments"])]
    work_root = run_root.parent / "work" / run_root.name
    env = {"LC_ALL": "C", "LANG": "C", "PATH": os.environ.get("PATH", ""),
           "TMPDIR": str(work_root)}
    request = {"solver": solver_id, "case": case["id"], "binary": binary,
               "binary_sha256": solver["binary_sha256"],
               "config_sha256": digest_bytes(canonical(solver)),
               "command_sha256": digest_bytes(canonical({"argv": argv, "env": env})),
               "input_sha256": case["sha256"],
               "resources_sha256": digest_bytes(canonical(limits)),
               "runtime": runtime, "argv": argv, "env": env, "limits": limits}
    result = {"request": request, "status": None, "logical": None,
              "wall_seconds": None, "cpu_seconds": None, "peak_memory_bytes": None,
              "runner_returncode": None, "tool_returnvalue": None,
              "termination_reason": None, "output_sha256": None}
    fault = pinned_file(binary, solver["binary_sha256"])
    if fault is None:
        fault = pinned_file(case["path"], case["sha256"])
        if fault is not None:
            fault = "input_" + fault
    if fault is not None:
        run_root.mkdir(mode=0o700)
        result["status"] = fault
        return result
    work_root.mkdir(parents=True, mode=0o700)
    adapter_request = {"run_id": f"{case['id']}--{solver_id}", "argv": argv, "env": env,
                       "cwd": str(work_root), "output_dir": str(run_root.parent),
                       "physical_cores": limits["cores"], "wall_seconds": limits["wall_seconds"],
                       "cpu_seconds": limits["cpu_seconds"],
                       "memory_bytes": limits["memory_bytes"]}
    adapter = run.run_job(adapter_request)
    command = adapter.get("command", [])
    request["runner_argv_sha256"] = digest_bytes(canonical(command))
    request["adapter_revision_sha256"] = adapter["adapter_revision_sha256"]
    supervisor = adapter.get("supervisor", {})
    outcome = adapter.get("outcome", {})
    result["runner_returncode"] = supervisor.get("runner_returncode")
    post_fault = pinned_file(binary, solver["binary_sha256"])
    if post_fault is None:
        post_fault = pinned_file(case["path"], case["sha256"])
        if post_fault is not None:
            post_fault = "input_" + post_fault
    output_path = run_root / "tool.output"
    if output_path.is_file():
        output = output_path.read_bytes()
        result["output_sha256"] = digest_bytes(output)
    else:
        output = b""
    cleanup = supervisor.get("cgroup_after_cleanup", {})
    metrics = outcome.get("metrics", {})
    if (adapter.get("error") or
            adapter["adapter_revision_sha256"] != runtime["adapter_revision_sha256"] or
            supervisor.get("supervisor_deadline_hit") or
            supervisor.get("interrupted") or supervisor.get("cleanup_intervened") or
            supervisor.get("cleanup_failed") or supervisor.get("supervisor_error") or
            supervisor.get("runner_returncode") != 0 or
            cleanup.get("populated") is not False or cleanup.get("pids") or
            outcome.get("accounting_valid") is not True or
            outcome.get("tool_output_header_valid") is not True or
            any(metrics.get(name, {}).get("available") is not True for name in
                ("wall", "cpu", "peak_memory"))):
        result["status"] = "harness_error"
        return result
    if post_fault is not None:
        result["status"] = post_fault
        return result
    result.update({"wall_seconds": metrics["wall"]["value"],
                   "cpu_seconds": metrics["cpu"]["value"],
                   "peak_memory_bytes": metrics["peak_memory"]["value"],
                   "tool_returnvalue": outcome.get("tool_returnvalue"),
                   "termination_reason": outcome.get("termination_reason")})
    try:
        launch_argv = command[command.index("--") + 1:]
    except ValueError:
        result["status"] = "harness_error"
        return result
    prefix = shlex.join(launch_argv).encode() + run.OUTPUT_SEPARATOR
    if not output_path.is_file() or not output.startswith(prefix):
        result["status"] = "harness_error"
    else:
        result["status"], result["logical"] = classify_output(solver["format"],
                                                                output[len(prefix):],
                                                                outcome["runner_fields"])
        if solver["format"] == "smt2" and outcome.get("execution_status") == "unsupported":
            result["status"], result["logical"] = "unsupported", None
    return result


def run_job(job, output_root, *, manifest_path=None, published_source_dir=None):
    validate_job(job)
    _require((manifest_path is None) == (published_source_dir is None),
             "selection manifest and published sources must be supplied together")
    output_root = Path(output_root)
    _require(output_root.is_absolute() and not output_root.exists(),
             "output must be an unused absolute path")
    publication = (published_evidence(job, manifest_path, published_source_dir)
                   if manifest_path is not None else None)
    runexec, taskset = shutil.which("runexec"), shutil.which("taskset")
    if not runexec or not taskset:
        raise RuntimeError("runexec and taskset must be in the dev shell")
    shim = Path(run.__file__).with_name("exec_solver.py")
    runtime = {name: {"path": str(path), "sha256": digest_file(path)}
               for name, path in (("runexec", runexec), ("taskset", taskset),
                                  ("python", sys.executable), ("adapter", run.__file__),
                                  ("shim", shim))}
    runtime["adapter_revision_sha256"] = digest_bytes(Path(run.__file__).read_bytes() +
                                                      shim.read_bytes())
    version = subprocess.run([runexec, "--version"], check=True, capture_output=True,
                             text=True, timeout=5).stdout.strip()
    if version != BENCH_EXEC_VERSION:
        raise RuntimeError("unqualified BenchExec version")
    runtime["version"] = version
    if not set(job["limits"]["cores"]) <= os.sched_getaffinity(0):
        raise RuntimeError("requested CPUs unavailable")
    output_root.mkdir(mode=0o700)
    (output_root / "job.json").write_bytes(canonical(job) + b"\n")
    records = []
    for case in job["cases"]:
        for solver_id, solver in job["fleet"].items():
            if solver["format"] != case["format"]:
                continue
            run_root = output_root / f"{case['id']}--{solver_id}"
            record = run_one(solver_id, solver, job["bindings"][solver_id], case,
                             job["limits"], run_root, runtime)
            (run_root / "qualification.json").write_bytes(canonical(record) + b"\n")
            records.append(record)
            if record["status"] in ("harness_error", "harness_timeout"):
                break
        if records and records[-1]["status"] in ("harness_error", "harness_timeout"):
            break
    counts = Counter(record["status"] for record in records)
    summary = {"job_sha256": digest_bytes(canonical(job)), "runtime": runtime,
               "scheduled": sum(case["format"] == solver["format"]
                                for case in job["cases"] for solver in job["fleet"].values()),
               "attempted": len(records), "status_counts": dict(sorted(counts.items())),
               "records": [str((output_root /
                   f"{record['request']['case']}--{record['request']['solver']}" /
                   "qualification.json").relative_to(output_root)) for record in records]}
    summary["admitted"] = (summary["scheduled"] == summary["attempted"] and
                           not any(counts[status] for status in ("unavailable", "pin_drift",
                           "input_unavailable", "input_pin_drift", "harness_error")))
    if publication is not None:
        evidence = publish_comparison(*publication, job, records)
        (output_root / "published-reference.json").write_bytes(canonical(evidence) + b"\n")
        summary["published_reference"] = "published-reference.json"
    (output_root / "summary.json").write_bytes(canonical(summary) + b"\n")
    return summary


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--job", required=True, type=Path)
    parser.add_argument("--fleet", type=Path, default=Path(__file__).parent /
                        "fixtures/reference-fleet-2026.json")
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--selection-manifest", type=Path)
    parser.add_argument("--published-source-dir", type=Path)
    parser.add_argument("--x11", action="store_true")
    parser.add_argument("--max-cases", type=int, default=4)
    args = parser.parse_args()
    job = json.loads(args.job.read_text())
    _require("fleet" not in job, "job must load fleet from a pinned fleet file")
    job["fleet"] = json.loads(args.fleet.read_text())
    if args.x11:
        _require(args.selection_manifest is not None and args.published_source_dir is not None,
                 "X11 requires selected inputs and published sources")
        report = run_x11(job, args.output, manifest_path=args.selection_manifest,
                         published_source_dir=args.published_source_dir,
                         max_cases=args.max_cases)
        print(json.dumps({"selected_cases": report["sampling"]["selected_cases"],
                          "divisions": [{"division": row["division"],
                                         "verification": row["verification"],
                                         "inversions": row["inversions"]}
                                        for row in report["divisions"]]}, sort_keys=True))
        return 0
    _require(args.max_cases == 4, "--max-cases requires --x11")
    summary = run_job(job, args.output, manifest_path=args.selection_manifest,
                      published_source_dir=args.published_source_dir)
    print(json.dumps({"scheduled": summary["scheduled"], "attempted": summary["attempted"],
                      "admitted": summary["admitted"],
                      "status_counts": summary["status_counts"],
                      "job_sha256": summary["job_sha256"]}, sort_keys=True))
    return 0 if summary["admitted"] else 1


if __name__ == "__main__":
    sys.exit(main())
