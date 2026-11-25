"""Compute SMT-COMP Best Overall standings from selected per-instance outcomes."""

from __future__ import annotations

import argparse
from collections import defaultdict
import json
import math
from pathlib import Path
from typing import Any


SCHEMA = "axiom-smtcomp-best-overall-input-v1"
TRACK_VIEWS = {
    "SingleQuery": ("sequential", "parallel", "sat", "unsat", "24"),
    "Incremental": ("parallel", "24"),
    "ModelValidation": ("sequential", "parallel", "sat", "24"),
    "UnsatCore": ("sequential", "parallel", "unsat", "24"),
    "Parallel": ("parallel", "sat", "unsat", "24"),
}
PRINCIPAL_VIEWS = {
    "SingleQuery": ("sequential", "parallel"),
    "Incremental": ("parallel",),
    "ModelValidation": ("sequential", "parallel"),
    "UnsatCore": ("sequential", "parallel"),
    "Parallel": ("parallel",),
}
VALIDATIONS = {"valid", "malformed", "invalid", "unvalidated"}
ANSWERED = {"sat", "unsat"}


def selection_cap(population: int) -> int:
    """Return the 2026 maximum selected instances for one eligible logic."""
    if type(population) is not int or population < 0:
        raise ValueError("invalid eligible logic population")
    if population <= 1000:
        quota = population // 2
    else:
        quota = 500 + (population - 1000) // 10
    return min(population, max(300, quota))


def _number(value: Any, label: str) -> float:
    if type(value) not in (int, float) or not math.isfinite(value) or value < 0:
        raise ValueError(f"invalid {label}: {value!r}")
    return float(value)


def _identity(record: dict[str, Any]) -> tuple[str, str]:
    return record["track"], record["id"]


def _key(record: dict[str, Any]) -> tuple[str, str, str]:
    return record["track"], record["id"], record["solver"]


def _index(records: list[dict[str, Any]], key, label: str) -> dict:
    indexed = {}
    for record in records:
        identity = key(record)
        if identity in indexed:
            raise ValueError(f"duplicate {label}: {identity}")
        indexed[identity] = record
    return indexed


def validate_input(data: dict[str, Any]) -> tuple[dict, dict, dict]:
    """Validate one input record and return benchmark, entrant and outcome indexes."""
    if data.get("schema") != SCHEMA:
        raise ValueError("unknown scorer input schema")
    benchmarks = _index(data["benchmarks"], _identity, "benchmark")
    divisions = {(b["track"], b["division"]) for b in benchmarks.values()}
    entrants = _index(data["entrants"],
                      lambda x: (x["track"], x["division"], x["solver"]), "entrant")
    outcomes = _index(data["outcomes"], _key, "outcome")
    for (track, _), benchmark in benchmarks.items():
        if track not in TRACK_VIEWS or not benchmark.get("division") or not benchmark.get("logic"):
            raise ValueError("invalid benchmark track/division/logic")
        if track == "Incremental":
            if type(benchmark.get("check_sats")) is not int or benchmark["check_sats"] <= 0:
                raise ValueError("invalid incremental check-sat count")
        elif track == "UnsatCore":
            if type(benchmark.get("asserts")) is not int or benchmark["asserts"] <= 0:
                raise ValueError("invalid core assertion count")
        elif benchmark.get("status") not in {"sat", "unsat", "unknown"}:
            raise ValueError("invalid benchmark status")
    for (track, division, _), entrant in entrants.items():
        if (track not in TRACK_VIEWS or not division or not entrant.get("team") or
                type(entrant.get("competitive")) is not bool or
                (track, division) not in divisions):
            raise ValueError("invalid entrant")
    for key, outcome in outcomes.items():
        benchmark = benchmarks.get(key[:2])
        if benchmark is None or (key[0], benchmark["division"], key[2]) not in entrants:
            raise ValueError(f"outcome outside selected entrant scope: {key}")
        if not isinstance(outcome.get("answer"), str):
            raise ValueError("missing outcome answer")
        _number(outcome.get("wall_seconds"), "wall time")
        _number(outcome.get("cpu_seconds"), "CPU time")
        if key[0] in {"Incremental", "UnsatCore"}:
            count = outcome.get("nb_answers")
            if type(count) is not int or count < 0:
                raise ValueError("invalid answer count")
            limit = benchmark["check_sats" if key[0] == "Incremental" else "asserts"]
            if count > limit:
                raise ValueError("answer count exceeds benchmark")
        validation = outcome.get("artifact_validation")
        if validation is not None and (key[0] not in {"ModelValidation", "UnsatCore"} or
                                       validation not in VALIDATIONS):
            raise ValueError("invalid artifact validation")
        if outcome.get("source") == "splice" and key[0] in {"ModelValidation", "UnsatCore"} and validation is None:
            raise ValueError("splice artifact has no validated class")
        if "error_probability" in outcome:
            p = _number(outcome["error_probability"], "error probability")
            if p > 1:
                raise ValueError("error probability exceeds one")
    for track in TRACK_VIEWS:
        if any(t == track for t, _ in divisions):
            limit = data.get("limits", {}).get(track)
            if not isinstance(limit, dict) or _number(limit.get("wall_seconds"), "wall limit") <= 0:
                raise ValueError(f"missing wall limit: {track}")
            if type(limit.get("cores")) is not int or limit["cores"] <= 0:
                raise ValueError(f"missing core count: {track}")
    return benchmarks, entrants, outcomes


def status_resolution(benchmarks: dict, entrants: dict, outcomes: dict) -> tuple[set, dict]:
    """Return removed identities and retained scoring truth from validated input indexes."""
    removed = set()
    truth = {}
    by_division = defaultdict(list)
    for benchmark in benchmarks.values():
        by_division[(benchmark["track"], benchmark["division"])].append(benchmark)
    for (track, division), members in by_division.items():
        if track not in {"SingleQuery", "Parallel"}:
            track_truth = "sat" if track == "ModelValidation" else "unsat" if track == "UnsatCore" else "unknown"
            truth.update({(track, b["id"]): track_truth for b in members})
            continue
        solvers = {e["solver"] for e in entrants.values()
                   if e["track"] == track and e["division"] == division}
        sound = set(solvers)
        for benchmark in members:
            if benchmark["status"] == "unknown":
                continue
            for solver in tuple(sound):
                answer = outcomes.get((track, benchmark["id"], solver), {}).get("answer")
                if answer in ANSWERED and answer != benchmark["status"]:
                    sound.remove(solver)
        for benchmark in members:
            if benchmark["status"] != "unknown":
                truth[(track, benchmark["id"])] = benchmark["status"]
                continue
            answers = {outcomes.get((track, benchmark["id"], solver), {}).get("answer")
                       for solver in sound}
            if ANSWERED <= answers:
                removed.add((track, benchmark["id"]))
                continue
            truth[(track, benchmark["id"])] = next(
                (answer for answer in ("sat", "unsat") if answer in answers), "unknown")
    return removed, truth


def _result(track: str, answer: str, validation: str | None,
            count: int, benchmark: dict, truth: str) -> tuple[int, int]:
    if track in {"SingleQuery", "Parallel"}:
        if answer not in ANSWERED:
            return 0, 0
        return (1, 0) if truth in ANSWERED and answer != truth else (0, 1)
    if track == "Incremental":
        return (1, 0) if answer == "IncrementalError" else (0, count)
    if track == "ModelValidation":
        if validation == "invalid" or answer in {"ModelUnsat", "unsat"}:
            return 1, 0
        if validation in {"malformed", "unvalidated"}:
            return 0, 0
        return (0, 1) if answer == "sat" and validation in {None, "valid"} else (0, 0)
    if validation in {"malformed", "unvalidated"}:
        return 0, 0
    if validation == "invalid" or answer in {"UnsatCoreInvalidated", "UnsatCoreNotValidated", "sat"}:
        return 1, 0
    return (0, benchmark["asserts"] - count) if answer == "unsat" and validation in {None, "valid"} else (0, 0)


def view_contribution(track: str, view: str, benchmark: dict, outcome: dict | None,
                      truth: str, limit: float) -> dict[str, Any]:
    """Return one validated instance's view contribution without entrant eligibility filtering."""
    empty = {"errors": 0, "correct": 0, "wall_seconds": 0.0, "cpu_seconds": 0.0,
             "par2_seconds": 2 * limit, "risk_probability": None, "solved": False}
    if outcome is None:
        return empty
    wall = float(outcome["wall_seconds"])
    cpu = float(outcome["cpu_seconds"])
    if (view == "sat" and truth != "sat") or (view == "unsat" and truth != "unsat"):
        return empty
    if view == "24" and wall > 24:
        return empty
    if view == "sequential" and cpu > limit:
        return empty
    if wall > limit and track != "Incremental":
        return empty
    errors, correct = _result(track, outcome["answer"], outcome.get("artifact_validation"),
                              outcome.get("nb_answers", 0), benchmark, truth)
    solved = errors == 0 and (correct > 0 or
                              (track == "UnsatCore" and outcome["answer"] == "unsat" and
                               outcome.get("artifact_validation") in {None, "valid"}))
    timed = track == "Incremental" or outcome["answer"] in ANSWERED
    return {"errors": errors, "correct": correct,
            "wall_seconds": wall if timed else 0.0,
            "cpu_seconds": cpu if timed else 0.0,
            "par2_seconds": wall if solved else 2 * limit,
            "risk_probability": outcome.get("error_probability") if solved else None,
            "solved": solved}


def diagnostic_points(correct: float, errors: int, denominator: int) -> float:
    """Return points without entrant eligibility filtering, or zero for an empty denominator."""
    if denominator == 0:
        return 0.0
    return ((correct / denominator) ** 2 if errors == 0 else -2) * math.log10(denominator)


def _denominator(track: str, members: list[dict]) -> int:
    if track == "Incremental":
        return sum(b["check_sats"] for b in members)
    if track == "UnsatCore":
        return sum(b["asserts"] for b in members)
    return len(members)


def score(data: dict[str, Any]) -> dict[str, Any]:
    benchmarks, entrants, outcomes = validate_input(data)
    removed, truth = status_resolution(benchmarks, entrants, outcomes)
    retained = defaultdict(list)
    for identity, benchmark in benchmarks.items():
        if identity not in removed:
            retained[(benchmark["track"], benchmark["division"])].append(benchmark)
    standings = {}
    for track, views in TRACK_VIEWS.items():
        if not any(key[0] == track for key in retained):
            continue
        track_entrants = [e for e in entrants.values() if e["track"] == track]
        solvers_with_outcomes = {solver for outcome_track, _, solver in outcomes if outcome_track == track}
        competitive_divisions = {
            division for (t, division), members in retained.items() if t == track and members and
            len({e["team"] for e in track_entrants
                 if e["division"] == division and e["competitive"]}) >= 2
        }
        parallel_par2 = defaultdict(dict)
        for division in competitive_divisions:
            members = retained[(track, division)]
            for entrant in (e for e in track_entrants if e["division"] == division):
                parallel_par2[division][entrant["solver"]] = sum(
                    view_contribution(track, "parallel", benchmark,
                                      outcomes.get((track, benchmark["id"], entrant["solver"])),
                                      truth[(track, benchmark["id"])],
                                      data["limits"][track]["wall_seconds"])["par2_seconds"]
                    for benchmark in members)
        derived_eligible = {}
        for solver in {e["solver"] for e in track_entrants}:
            participations = [e for e in track_entrants if e["solver"] == solver]
            base = next((e.get("base_solver") for e in participations if e.get("base_solver")), None)
            if base is None:
                derived_eligible[solver] = True
            else:
                derived_eligible[solver] = any(
                    solver in parallel_par2[e["division"]] and
                    base in parallel_par2[e["division"]] and
                    parallel_par2[e["division"]][solver] <=
                    .9 * parallel_par2[e["division"]][base]
                    for e in participations)
        output_views = {}
        for view in views:
            division_scores = []
            overall = defaultdict(lambda: {"points": 0.0, "tie_seconds": 0.0,
                                           "risk_adjusted_points": 0.0,
                                           "risk_estimated": True, "eligible": False})
            for division in sorted(competitive_divisions):
                full_members = retained[(track, division)]
                members = full_members
                if view in {"sat", "unsat"}:
                    members = [b for b in members if truth[(track, b["id"])] == view]
                denominator = _denominator(track, full_members)
                if denominator <= 0:
                    continue
                scores = []
                for entrant in (e for e in track_entrants if e["division"] == division):
                    visible = [outcomes[(track, b["id"], entrant["solver"])] for b in members
                               if (track, b["id"], entrant["solver"]) in outcomes]
                    if view == "24":
                        visible = [item for item in visible if item["wall_seconds"] <= 24]
                    if view in {"24", "sat", "unsat"} and not visible and entrant["solver"] in solvers_with_outcomes:
                        continue
                    totals = {"errors": 0, "correct": 0, "wall_seconds": 0.0,
                              "cpu_seconds": 0.0, "par2_seconds": 0.0}
                    probabilities = []
                    missing_probability = False
                    for benchmark in members:
                        outcome = outcomes.get((track, benchmark["id"], entrant["solver"]))
                        item = view_contribution(track, view, benchmark, outcome,
                                                 truth[(track, benchmark["id"])],
                                                 data["limits"][track]["wall_seconds"])
                        for field in totals:
                            totals[field] += item[field]
                        if outcome is not None and outcome.get("source") == "splice" and item["solved"]:
                            if item["risk_probability"] is None:
                                missing_probability = True
                            else:
                                probabilities.append(item["risk_probability"])
                    points = diagnostic_points(totals["correct"], totals["errors"], denominator)
                    risk_points = None
                    if not missing_probability:
                        p_sound = math.prod(1 - p for p in probabilities)
                        risk_points = (p_sound * points + (1 - p_sound) * -2 * math.log10(denominator))
                    row = {"track": track, "view": view, "division": division,
                           "solver": entrant["solver"], "denominator": denominator,
                           **totals, "points": points, "risk_adjusted_points": risk_points,
                           "competitive": entrant["competitive"],
                           "base_solver": entrant.get("base_solver"),
                           "risk_probabilities": probabilities,
                           "risk_estimated": not missing_probability}
                    scores.append(row)
                if len(scores) > 1:
                    division_scores.extend(scores)
            for row in division_scores:
                result = overall[row["solver"]]
                result["points"] += row["points"]
                result["tie_seconds"] += row["cpu_seconds" if view == "sequential" else "wall_seconds"]
                result["eligible"] |= row["competitive"] and derived_eligible[row["solver"]]
                if row["risk_adjusted_points"] is None:
                    result["risk_estimated"] = False
                else:
                    result["risk_adjusted_points"] += row["risk_adjusted_points"]
                row["eligible"] = row["competitive"] and derived_eligible[row["solver"]]
            ranking = [{"solver": solver, **values} for solver, values in overall.items()]
            for row in ranking:
                if not row["risk_estimated"]:
                    row["risk_adjusted_points"] = None
            ranking.sort(key=lambda row: (-row["points"], row["tie_seconds"], row["solver"]))
            tie_field = "cpu_seconds" if view == "sequential" else "wall_seconds"
            output_views[view] = {"divisions": sorted(division_scores, key=lambda row: (row["division"], -row["points"], row[tie_field], row["solver"])),
                                  "ranking": ranking,
                                  "winner": next((row["solver"] for row in ranking if row["eligible"]), None)}
        standings[track] = output_views
    return {"schema": "axiom-smtcomp-best-overall-score-v1", "principal_views": PRINCIPAL_VIEWS,
            "removed_disagreements": sorted([{"track": t, "id": i} for t, i in removed],
                                            key=lambda item: (item["track"], item["id"])),
            "standings": standings}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("--splice", type=Path)
    args = parser.parse_args()
    data = json.loads(args.input.read_text())
    if args.splice:
        replacements = json.loads(args.splice.read_text())
        if not isinstance(replacements, list):
            raise ValueError("splice must be an outcome list")
        original = _index(data["outcomes"], _key, "outcome")
        for row in replacements:
            if row["track"] in {"ModelValidation", "UnsatCore"} and row.get("artifact_validation") not in VALIDATIONS:
                raise ValueError("splice artifact has no validated class")
            original[_key(row)] = {**row, "source": "splice"}
        data["outcomes"] = list(original.values())
    print(json.dumps(score(data), sort_keys=True))


if __name__ == "__main__":
    main()
