"""Compute headline metrics from committed data points under the SMT-COMP 2026 Best Overall rules."""

from __future__ import annotations

import csv
from collections import defaultdict
from dataclasses import dataclass
import hashlib
import json
import math
from pathlib import Path
import tomllib
from typing import Iterable

import best_overall_score as scorer


POINT_SCHEMA = "axiom-smt-point/1"
ROW_FIELDS = ("division", "logic", "path", "input_sha256", "solver", "rep", "answer", "end",
              "expected", "verdict", "model", "cpu_s", "wall_s", "peak_mem_bytes")
ANSWERS = {"sat", "unsat", "unknown", "none"}
ENDS = {"done", "timeout", "memout", "crash", "error", "unsupported"}
VERDICTS = {"correct", "wrong", "disputed", "unconfirmed", "undecided"}
COUNTED_AGAINST = {"wrong", "disputed"}
AXIOM = "axiom-smt"
VIEW = "24"
SCORED_WALL_SECONDS = 24.0
LOCAL = "measured here"
OFFICIAL = "official result, other hardware, indicative"
WRONG_LABEL = "wrong answer (official rules applied)"
WINNER_ROLE = "division-winner"
Z95 = 1.959963984540054


@dataclass(frozen=True)
class Entry:
    """One compared entrant's division score with its source label."""
    family: str
    entry: str
    points: float
    wall_s: float
    cpu_s: float
    source: str
    errors: int = 0


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def read_rows(path: Path) -> list[dict]:
    with path.open(newline="") as stream:
        reader = csv.DictReader(stream, delimiter="\t")
        if tuple(reader.fieldnames or ()) != ROW_FIELDS:
            raise ValueError(f"row columns differ: {path.name}")
        rows = []
        for row in reader:
            if (row["answer"] not in ANSWERS or row["end"] not in ENDS
                    or row["verdict"] not in VERDICTS or row["expected"] not in {"sat", "unsat", "unknown"}):
                raise ValueError(f"invalid row value: {path.name}:{row['path']}")
            row["rep"] = int(row["rep"])
            for field in ("cpu_s", "wall_s"):
                row[field] = float(row[field])
            row["peak_mem_bytes"] = int(row["peak_mem_bytes"])
            rows.append(row)
    return rows


def load_point(path: Path) -> tuple[dict, list[dict]]:
    """Load one data point and its rows, failing closed on schema, hash or count mismatch."""
    point = json.loads(path.read_text())
    if point.get("schema") != POINT_SCHEMA:
        raise ValueError(f"unknown data point schema: {path.name}")
    rows_path = path.parent / point["rows"]["path"]
    data = rows_path.read_bytes()
    if sha256_bytes(data) != point["rows"]["sha256"]:
        raise ValueError(f"rows sha256 differs: {rows_path.name}")
    rows = read_rows(rows_path)
    if len(rows) != point["rows"]["count"]:
        raise ValueError(f"rows count differs: {rows_path.name}")
    return point, rows


def load_points(directory: Path) -> list[tuple[dict, list[dict]]]:
    return [load_point(path) for path in sorted(directory.glob("*.json"))]


def reference_rows(points: Iterable[tuple[dict, list[dict]]]) -> list[dict]:
    """Return every committed local reference outcome, including same-session reference rows."""
    return [row for _, rows in points for row in rows if row["solver"] != AXIOM]


def reconcile_references(rows: Iterable[dict], references: Iterable[dict] = ()) -> list[dict]:
    """Reconcile unknown-status Axiom answers against completed references bound to identical input bytes."""
    rows = list(rows)
    answers: dict[tuple[str, str], set[str]] = defaultdict(set)
    for row in [*references, *rows]:
        if row["solver"] != AXIOM and row["end"] == "done" and row["answer"] in scorer.ANSWERED:
            answers[(row["path"], row["input_sha256"])].add(row["answer"])
    result = []
    for source in rows:
        row = dict(source)
        if row["solver"] == AXIOM and row["end"] == "done" and row["answer"] in scorer.ANSWERED:
            compared = answers[(row["path"], row["input_sha256"])]
            row["_corroborated"] = row["expected"] in scorer.ANSWERED or row["answer"] in compared
            if row["expected"] == "unknown" and (scorer.ANSWERED - {row["answer"]}) & compared:
                row["verdict"] = "disputed"
        result.append(row)
    return result


def score_interval(share: float, variance: float | None, weight: float) -> list[float] | None:
    """Transform an approximate 95% finite-population mean interval into division points."""
    if variance is None:
        return None
    margin = Z95 * math.sqrt(max(0.0, variance))
    return [weight * max(0.0, share - margin) ** 2, weight * min(1.0, share + margin) ** 2]


def total_interval(scores: Iterable[dict]) -> list[float] | None:
    """Combine independent division score variances into an approximate 95% total interval."""
    scores = list(scores)
    if any(score["points_variance"] is None for score in scores):
        return None
    total = sum(score["points"] for score in scores)
    margin = Z95 * math.sqrt(max(0.0, sum(score["points_variance"] for score in scores)))
    return [total - margin, total + margin]


def read_tsv(path: Path) -> list[dict]:
    with path.open(newline="") as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


def logic_sizes(path: Path) -> dict[str, dict[str, int]]:
    """Return official scored file counts as {division: {logic: count}}."""
    sizes: dict[str, dict[str, int]] = defaultdict(dict)
    for row in read_tsv(path):
        sizes[row["division"]][row["logic"]] = int(row["scored_files"])
    return dict(sizes)


def load_toml(path: Path) -> dict:
    return tomllib.loads(path.read_text())


def scoring_truth(row: dict) -> str:
    """Return the answer a row is scored against: its expected status, or the answer a dispute contradicts."""
    if row["expected"] in scorer.ANSWERED:
        return row["expected"]
    if row["verdict"] == "disputed":
        return "unsat" if row["answer"] == "sat" else "sat"
    return "unknown"


def _contribution(row: dict) -> dict:
    outcome = {"answer": row["answer"], "wall_seconds": row["wall_s"], "cpu_seconds": row["cpu_s"]}
    return scorer.view_contribution("SingleQuery", VIEW, {"status": row["expected"]}, outcome,
                                    scoring_truth(row), SCORED_WALL_SECONDS)


def division_scores(rows: Iterable[dict], solver: str, sizes: dict[str, dict[str, int]],
                    rep: int = 1) -> dict[str, dict]:
    """Score one solver per division: a stratified estimate over logics weighted by official logic sizes.

    Repetition `rep` supplies the scored outcome; a wrong or disputed verdict for axiom-smt in any
    repetition scores that file as an error (D14).
    """
    by_file: dict[tuple[str, str], dict[int, dict]] = defaultdict(dict)
    for row in rows:
        if row["solver"] == solver:
            if row["rep"] in by_file[(row["division"], row["path"])]:
                raise ValueError(f"duplicate row: {solver} {row['path']} rep {row['rep']}")
            by_file[(row["division"], row["path"])][row["rep"]] = row
    logic_totals: dict[str, dict[str, dict]] = defaultdict(
        lambda: defaultdict(lambda: {"files": 0, "correct": 0, "errors": 0, "wall_s": 0.0, "cpu_s": 0.0}))
    for (division, _), reps in sorted(by_file.items()):
        if rep not in reps:
            continue
        row = reps[rep]
        item = _contribution(row)
        errors = item["errors"]
        if solver == AXIOM and any(r["verdict"] in COUNTED_AGAINST for r in reps.values()):
            errors = max(errors, 1)
        totals = logic_totals[division][row["logic"]]
        totals["files"] += 1
        totals["correct"] += item["correct"] if errors == 0 else 0
        totals["errors"] += errors
        totals["wall_s"] += item["wall_seconds"]
        totals["cpu_s"] += item["cpu_seconds"]
    result = {}
    for division, logics in sorted(logic_totals.items()):
        official = sizes.get(division)
        if not official or set(logics) - set(official):
            raise ValueError(f"rows hold a logic without an official size: {division}")
        denominator = sum(official.values())
        estimate = sum(official[logic] * t["correct"] / t["files"] for logic, t in logics.items())
        files = sum(t["files"] for t in logics.values())
        exact = all(t["files"] == official[logic] for logic, t in logics.items()) and set(logics) == set(official)
        errors = sum(t["errors"] for t in logics.values())
        variance = 0.0
        for logic, totals in logics.items():
            n, population = totals["files"], official[logic]
            if n > population:
                raise ValueError(f"sample exceeds its logic population: {division}/{logic}")
            if n == population:
                continue
            if n < 2:
                variance = None
                break
            share = totals["correct"] / n
            variance += (population / denominator) ** 2 * (1 - n / population) * share * (1 - share) / (n - 1)
        weight, share = math.log10(denominator), estimate / denominator
        points = scorer.diagnostic_points(estimate, errors, denominator)
        result[division] = {
            "points": points,
            "points_ci95": [points, points] if errors else score_interval(share, variance, weight),
            "points_variance": 0.0 if errors else None if variance is None else 4 * weight ** 2 * share ** 2 * variance,
            "decided_estimate": estimate, "decided_in_sample": sum(t["correct"] for t in logics.values()),
            "errors": errors, "files_run": files, "official_files": denominator, "exact": exact,
            "wall_s": sum(t["wall_s"] for t in logics.values()),
            "cpu_s": sum(t["cpu_s"] for t in logics.values()),
        }
    return result


def paired_score_gain(rows: list[dict], references: list[dict], sizes: dict[str, int],
                      reference_logics: set[str]) -> dict:
    """Estimate a paired score gain using corroborated Axiom decisions and stratified finite populations."""
    ours = {(r["path"], r["input_sha256"]): r for r in rows if r["rep"] == 1}
    other = {(r["path"], r["input_sha256"]): r for r in references if r["rep"] == 1}
    result = {"gain": None, "ci95": None, "uncorroborated": 0, "eligible": False,
              "share_gain_ci95": None}
    if any(r["verdict"] in COUNTED_AGAINST for r in [*rows, *references]):
        return result
    groups: dict[str, list[tuple[int, int]]] = defaultdict(list)
    for key, row in ours.items():
        logic = row["logic"]
        matched = other.get(key)
        if logic in reference_logics and matched is None:
            return result
        a = int(row["end"] == "done" and bool(_contribution(row)["correct"]))
        corroborated = row["expected"] in scorer.ANSWERED or row.get("_corroborated", False)
        if a and not corroborated:
            result["uncorroborated"] += 1
            a = 0
        b = int(logic in reference_logics and matched is not None and matched["end"] == "done"
                and bool(_contribution(matched)["correct"]))
        groups[logic].append((a, b))
    total = sum(sizes.values())
    if not groups or set(groups) != set(sizes) or total <= 0:
        return result
    p = [sum(sizes[logic] / total * sum(pair[i] for pair in pairs) / len(pairs)
             for logic, pairs in groups.items()) for i in (0, 1)]
    weight = math.log10(total)
    gain = weight * (p[0] ** 2 - p[1] ** 2)
    result["gain"] = gain
    variance = 0.0
    bounded_proxy = 0.0
    for logic, pairs in groups.items():
        n, population = len(pairs), sizes[logic]
        if n > population:
            raise ValueError(f"paired sample exceeds its logic population: {logic}")
        if n == population:
            continue
        if n < 2:
            return result
        values = [2 * weight * (p[0] * a - p[1] * b) for a, b in pairs]
        mean = sum(values) / n
        sample_variance = sum((value - mean) ** 2 for value in values) / (n - 1)
        variance += (population / total) ** 2 * (1 - n / population) * sample_variance / n
        # Hoeffding's bound also holds without replacement, including constant samples.
        bounded_proxy += 4 * (population / total) ** 2 / n
    margin = Z95 * math.sqrt(max(0.0, variance))
    share_margin = math.sqrt(bounded_proxy * math.log(40) / 2)
    share_interval = [max(-1.0, p[0] - p[1] - share_margin), min(1.0, p[0] - p[1] + share_margin)]
    result.update(ci95=[gain - margin, gain + margin],
                  share_gain_ci95=share_interval,
                  eligible=gain > 0 and gain - margin > 0 and share_interval[0] > 0)
    return result


def logic_outcomes(rows: Iterable[dict], solver: str, rep: int = 1) -> dict[tuple[str, str], dict]:
    """Count one solver's per-logic outcomes in repetition `rep` for the support table."""
    counts: dict[tuple[str, str], dict] = defaultdict(lambda: {"files": 0, "sat": 0, "unsat": 0, "not_decided": 0,
                                                               "unknown": 0, "timeout": 0, "memout": 0,
                                                               "crash_or_error": 0, "counted_against": 0})
    for row in rows:
        if row["solver"] != solver or row["rep"] != rep:
            continue
        item = counts[(row["division"], row["logic"])]
        item["files"] += 1
        decided = _contribution(row)
        if row["verdict"] in COUNTED_AGAINST:
            item["counted_against"] += 1
        elif decided["correct"]:
            item[row["answer"]] += 1
        else:
            item["not_decided"] += 1
            key = {"timeout": "timeout", "memout": "memout"}.get(row["end"], "crash_or_error")
            if row["end"] == "done":
                key = "unknown"
            item[key] += 1
    return dict(counts)


def family(entry: str) -> str:
    """Return the solver family of a 2026 entry name (master plan, Compared solvers)."""
    name = entry
    for suffix in ("-base", "-debug"):
        if name.endswith(suffix):
            name = name[: -len(suffix)]
    if name == "cvc5-cvc5-xyz":
        return "cvc5"
    if name == "OpenSMT-SMTS-seq":
        return "OpenSMT"
    if name.startswith("Bitwuzla-"):
        return "Bitwuzla"
    return name


def representatives(bridge_rows: Iterable[dict]) -> dict[str, str]:
    """Return {family: entry}: each family enters with its highest official 24-second total (master plan)."""
    totals: dict[str, float] = defaultdict(float)
    for row in bridge_rows:
        totals[row["solver"]] += float(row["points_24s"])
    best: dict[str, str] = {}
    for entry, total in sorted(totals.items()):
        current = best.get(family(entry))
        if current is None or total > totals[current]:
            best[family(entry)] = entry
    return best


def official_entries(bridge_rows: list[dict]) -> dict[str, dict[str, Entry]]:
    """Return {division: {family: representative entry}} from the committed official 24-second rows."""
    chosen = set(representatives(bridge_rows).values())
    result: dict[str, dict[str, Entry]] = defaultdict(dict)
    for row in bridge_rows:
        if row["solver"] in chosen:
            result[row["division"]][family(row["solver"])] = Entry(
                family(row["solver"]), row["solver"], float(row["points_24s"]), float(row["wall_s_24s"]),
                float(row["cpu_s_24s"]), OFFICIAL, int(row["errors_24s"]))
    return dict(result)


def ordinal(n: int) -> str:
    words = ("first", "second", "third", "fourth", "fifth", "sixth", "seventh", "eighth", "ninth", "tenth",
             "eleventh", "twelfth", "thirteenth", "fourteenth", "fifteenth", "sixteenth", "seventeenth",
             "eighteenth", "nineteenth", "twentieth")
    if not 1 <= n <= len(words):
        raise ValueError(f"no ordinal word for {n}")
    return words[n - 1]


def rank(axiom: Entry, compared: Iterable[Entry]) -> tuple[int, int, bool]:
    """Return (position, field size, tie broken across sources) under points then 24-second wall time."""
    field = [axiom, *compared]
    ordered = sorted(field, key=lambda e: (-e.points, e.wall_s, e.entry))
    position = ordered.index(axiom) + 1
    cross_source_tie = any(e is not axiom and e.source != axiom.source and abs(e.points - axiom.points) < 1e-9
                           for e in field)
    return position, len(field), cross_source_tie


def qf_uf_totals(rows: Iterable[dict], solver: str) -> dict[int, dict]:
    """Return per-repetition QF_UF decided count and CPU and wall totals for one solver."""
    totals: dict[int, dict] = defaultdict(lambda: {"files": 0, "decided": 0, "cpu_s": 0.0, "wall_s": 0.0,
                                                   "counted_against": 0})
    for row in rows:
        if row["solver"] == solver and row["logic"] == "QF_UF":
            item = totals[row["rep"]]
            item["files"] += 1
            item["decided"] += _contribution(row)["correct"]
            item["cpu_s"] += row["cpu_s"]
            item["wall_s"] += row["wall_s"]
            item["counted_against"] += row["verdict"] in COUNTED_AGAINST
    return dict(totals)


def drift_ratio(session_rows: Iterable[dict], reference_rows: Iterable[dict], solver: str,
                division: str = "QF_Equality") -> float | None:
    """Return the rerun entrant's mean per-repetition CPU total over its reference CPU total on the same files."""
    session = [r for r in session_rows if r["solver"] == solver and r["division"] == division]
    paths = {r["path"] for r in session}
    reference = sum(r["cpu_s"] for r in reference_rows
                    if r["solver"] == solver and r["division"] == division and r["path"] in paths)
    reps = sorted({r["rep"] for r in session})
    if not reps or reference <= 0:
        return None
    mean = sum(sum(r["cpu_s"] for r in session if r["rep"] == rep) for rep in reps) / len(reps)
    return mean / reference


def claim_holds(point: dict, rows: list[dict], rerun: str, official_qf_uf_files: int) -> bool:
    """Apply the claim rule for the QF_UF sentence against one same-session rerun entrant."""
    if {"drift", "comparison-void"} & set(point.get("flags", [])):
        return False
    if any(r["solver"] == AXIOM and r["division"] == "QF_Equality" and r["verdict"] in COUNTED_AGAINST
           for r in rows):
        return False
    ours = qf_uf_totals(rows, AXIOM)
    theirs = qf_uf_totals(rows, rerun)
    if not ours or set(ours) != set(theirs):
        return False
    for rep, item in ours.items():
        if item["files"] != official_qf_uf_files or item["decided"] != official_qf_uf_files:
            return False
        if not (item["cpu_s"] < theirs[rep]["cpu_s"] and item["wall_s"] < theirs[rep]["wall_s"]):
            return False
    return True
