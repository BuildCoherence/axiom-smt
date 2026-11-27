"""Replay the pinned SMT-COMP 2026 archives against published standings."""

from __future__ import annotations

import argparse
from collections import defaultdict
import gzip
import hashlib
import json
from pathlib import Path
import re

from best_overall_score import SCHEMA, score


ARCHIVES = {
    "SingleQuery": "sq",
    "Incremental": "inc",
    "ModelValidation": "mv",
    "UnsatCore": "uc",
    "Parallel": "parallel",
}


def _file_id(file: dict) -> str:
    return json.dumps(file, sort_keys=True, separators=(",", ":"))


def _division_map(source: Path) -> dict:
    result = {}
    track = None
    division = None
    for line in source.read_text().splitlines():
        item = re.fullmatch(r"    Track\.(\w+): \{", line)
        if item:
            track = item[1]
            result[track] = {}
            division = None
            continue
        item = re.fullmatch(r"        Division\.(\w+): \{", line)
        if item and track:
            division = item[1]
            continue
        item = re.fullmatch(r"            Logic\.(\w+),", line)
        if item and division:
            result[track][item[1]] = division
        if line == "    },":
            track = None
            division = None
    return result


def _sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _input_for(track: str, root: Path, metadata: dict, division_map: dict,
               submissions: list[dict]) -> dict:
    short = ARCHIVES[track]
    rows = json.load(gzip.open(root / f"results-{short}-2026.json.gz", "rt"))["results"]
    files = {_file_id(item["file"]): item["file"] for item in rows}
    kind = "incremental" if track == "Incremental" else "non_incremental"
    selected = set(files)
    meta = {_file_id(item["file"]): item for item in metadata[kind]
            if _file_id(item["file"]) in selected}
    if set(meta) != selected:
        raise ValueError(f"missing benchmark metadata for {track}")
    benchmarks = []
    for identity, file in files.items():
        logic = file["logic"]
        division = division_map[track].get(logic)
        if division is None:
            raise ValueError(f"unmapped official logic: {track}/{logic}")
        benchmark = {"track": track, "division": division, "logic": logic, "id": identity}
        if track == "Incremental":
            benchmark["check_sats"] = meta[identity]["check_sats"]
        else:
            benchmark["status"] = meta[identity]["status"]
            if track == "UnsatCore":
                benchmark["asserts"] = meta[identity]["asserts"]
        benchmarks.append(benchmark)
    by_id = {item["id"]: item for item in benchmarks}
    outcomes = []
    participation = set()
    for row in rows:
        identity = _file_id(row["file"])
        division = by_id[identity]["division"]
        participation.add((division, row["solver"]))
        outcome = {"track": track, "id": identity, "solver": row["solver"],
                   "answer": row["result"], "wall_seconds": row["wallclock_time"],
                   "cpu_seconds": row["cpu_time"]}
        if track in {"Incremental", "UnsatCore"}:
            outcome["nb_answers"] = row["nb_answers"]
        outcomes.append(outcome)
    selected_logics = defaultdict(set)
    for benchmark in benchmarks:
        selected_logics[benchmark["division"]].add(benchmark["logic"])
    for submission in submissions:
        for request in submission["participations"]:
            if track not in request["tracks"]:
                continue
            for division, logics in selected_logics.items():
                if "divisions" in request and division in request["divisions"]:
                    participation.add((division, submission["name"]))
                elif "logics" in request:
                    requested = request["logics"]
                    if any((re.fullmatch(requested, logic) if isinstance(requested, str)
                            else logic in requested) for logic in logics):
                        participation.add((division, submission["name"]))
    names = {name for _, name in participation}
    submitted = {item["name"]: item for item in submissions}
    entrants = [{"track": track, "division": division, "solver": name,
                 "team": name, "competitive": submitted.get(name, {}).get("competitive", True),
                 "base_solver": name + "-base" if name + "-base" in names else None}
                for division, name in participation]
    return {"schema": SCHEMA, "benchmarks": benchmarks, "entrants": entrants,
            "outcomes": outcomes,
            "limits": {track: {"wall_seconds": 1200,
                               "cores": 128 if track == "Parallel" else 4}}}


def verify(root: Path) -> int:
    fixture = json.loads(Path(__file__).with_name("fixtures").joinpath(
        "best-overall-2026-published.json").read_text())
    for name, expected in fixture["source_sha256"].items():
        if _sha256(root / name) != expected:
            raise ValueError(f"official source hash differs: {name}")
    expected_submissions = fixture["submissions_sha256"]
    observed_submissions = sorted((path.name, _sha256(path))
                                  for path in (root / "submissions").glob("*.json"))
    if observed_submissions != [tuple(item) for item in expected_submissions]:
        raise ValueError("official submissions differ")
    submissions = [json.loads(path.read_text())
                   for path in (root / "submissions").glob("*.json")]
    metadata = json.load(gzip.open(root / "benchmarks-2026.json.gz", "rt"))
    division_map = _division_map(root / "defs.py")
    verified = 0
    for track in ARCHIVES:
        result = score(_input_for(track, root, metadata, division_map, submissions))
        for view, published in fixture["published"][track].items():
            if view not in result["standings"][track]:
                raise AssertionError(f"published view missing: {track}/{view}")
            computed = result["standings"][track][view]
            actual_rows = {(row["division"], row["solver"]): row
                           for row in computed["divisions"]}
            expected_rows = {(row[0], row[1]): row for row in published["rows"]}
            if set(actual_rows) != set(expected_rows):
                raise AssertionError(f"division rows differ: {track}/{view}")
            for key, expected in expected_rows.items():
                actual = actual_rows[key]
                for field, value, tolerance in (("points", expected[2], 1e-6),
                                                ("errors", expected[3], 0),
                                                ("correct", expected[4], 0),
                                                ("cpu_seconds", expected[5], .011),
                                                ("wall_seconds", expected[6], .011)):
                    if abs(actual[field] - value) > tolerance:
                        raise AssertionError(f"published mismatch: {track}/{view}/{key}/{field}")
                verified += 1
            published_totals = defaultdict(float)
            for row in published["rows"]:
                published_totals[row[1]] += row[2]
            computed_totals = {row["solver"]: row["points"] for row in computed["ranking"]}
            if set(computed_totals) != set(published_totals):
                raise AssertionError(f"ranking entries differ: {track}/{view}")
            for solver, total in published_totals.items():
                if abs(computed_totals[solver] - total) > len(published["rows"]) * 1e-6:
                    raise AssertionError(f"ranking total differs: {track}/{view}/{solver}")
            winner = published["winner"]
            if computed["winner"] != winner[0]:
                raise AssertionError(f"winner differs: {track}/{view}")
            if abs(computed_totals[winner[0]] - winner[1]) > 1e-6:
                raise AssertionError(f"winner total differs: {track}/{view}")
        print(f"{track}: published division rows, errors, scores and winners verified")
    return verified


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("official_data_dir", type=Path)
    args = parser.parse_args()
    print(f"Verified {verify(args.official_data_dir)} published rows")


if __name__ == "__main__":
    main()
