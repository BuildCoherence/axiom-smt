"""Render the README's generated Status regions and SVG charts from committed data points."""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import html
import math
from pathlib import Path
import re
import sys

import headline_metrics as metrics


ROOT = Path(__file__).resolve().parents[2]
REGION = re.compile(r"(<!-- generated:(\w+) -->)(\n?)(.*?)(<!-- end:\2 -->)", re.S)
HOLLOW_FLAGS = {"drift", "comparison-void"}
PROBE = Path("tools") / "submission" / "participations-evidence.tsv"
PROBE_TRACKS = (("ModelValidation", "Models"), ("UnsatCore", "Unsat cores"), ("Incremental", "Push/pop"))
FULL_BASELINE_ROLE = "full-baseline"
BASELINE_SHORT_NAMES = {"z3-BooledASS-base": "Z3", "cvc5": "cvc5"}

THEORY_FAMILIES: tuple[tuple[str, str, frozenset[str], str], ...] = (
    ("eq_dt", "Equality & Datatypes",
     frozenset({"QF_Equality", "QF_Datatypes", "Equality"}),
     "QF_Equality, QF_Datatypes, Equality"),
    ("strings", "Strings",
     frozenset({"QF_Strings"}),
     "QF_Strings"),
    ("bv_fp", "Bitvec & FP",
     frozenset({"QF_Bitvec", "QF_Equality+Bitvec", "Bitvec", "QF_FPArith", "FPArith"}),
     "QF_Bitvec, Bitvec, QF_Equality+Bitvec, QF_FPArith, FPArith"),
    ("lin_arith", "Linear Arith",
     frozenset({"QF_Equality+LinearArith", "QF_LinearRealArith", "QF_LinearIntArith"}),
     "QF_LinearRealArith, QF_LinearIntArith, QF_Equality+LinearArith"),
    ("nl_quant", "Nonlinear & Quantified",
     frozenset({"QF_NonLinearRealArith", "QF_NonLinearIntArith", "QF_Equality+NonLinearArith",
                "Arith", "Equality+LinearArith", "Equality+NonLinearArith", "Equality+MachineArith"}),
     "QF_NonLinear{Real,Int}Arith, QF_Equality+NonLinearArith, Arith, Equality+*"),
)

THEMES = {
    "light": {
        "bg": "#ffffff",
        "zebra": "#f6f8fa",
        "track": "#eaeef2",
        "grid": "#d8dee4",
        "ref100": "#6e7781",
        "text": "#24292f",
        "muted": "#57606a",
        "par": "#1a7f37",
        "par_soft": "#a7e3b7",
        "partial": "#0969da",
        "partial_soft": "#9ecbff",
        "gain": "#1a7f37",
        "loss": "#cf222e",
        "first": "#1f6feb",
        "all": "#bf3989",
        "eq_dt": "#1a7f37",
        "strings": "#0e7490",
        "bv_fp": "#0969da",
        "lin_arith": "#bc4c00",
        "nl_quant": "#8250df",
        "other": "#57606a",
        "baseline_0": "#9a6700",
        "baseline_1": "#57606a",
    },
    "dark": {
        "bg": "#0d1117",
        "zebra": "#161b22",
        "track": "#21262d",
        "grid": "#30363d",
        "ref100": "#8b949e",
        "text": "#e6edf3",
        "muted": "#8b949e",
        "par": "#3fb950",
        "par_soft": "#1f5a2d",
        "partial": "#58a6ff",
        "partial_soft": "#1c426e",
        "gain": "#3fb950",
        "loss": "#f85149",
        "first": "#58a6ff",
        "all": "#f778ba",
        "eq_dt": "#3fb950",
        "strings": "#39c5cf",
        "bv_fp": "#58a6ff",
        "lin_arith": "#f0883e",
        "nl_quant": "#bc8cff",
        "other": "#8b949e",
        "baseline_0": "#d29922",
        "baseline_1": "#8b949e",
    },
}


CENSUS_KIND = "census"
CENSUS_VERBS = {"beats": "beats the 2026 winner in", "ties": "ties the 2026 winner in",
                "leads without an established claim": "scores above the 2026 winner, without an established claim, in",
                "trails": "trails the 2026 winner in"}


class RenderRefused(RuntimeError):
    """Committed inputs cannot be rendered under the publication rules."""


@dataclass
class Inputs:
    headline: dict
    points: list[tuple[dict, list[dict]]]
    bridge: list[dict]
    sizes: dict[str, dict[str, int]]
    corrections: dict[str, dict]
    wrong_answers: list[dict]
    logic_bridge: list[dict]
    pins: dict[str, dict]
    probe: dict[tuple[str, str], dict]
    specs: dict[str, dict]
    winners: dict[str, str]


def load_inputs(root: Path) -> Inputs:
    bench = root / "bench"
    points_dir = bench / "points" / "2026"
    official_dir = bench / "official" / "2026"
    corrections = metrics.load_toml(bench / "corrections.toml") if (bench / "corrections.toml").exists() else {}
    wrong = metrics.load_toml(bench / "wrong-answers.toml") if (bench / "wrong-answers.toml").exists() else {}
    points = metrics.load_points(points_dir) if points_dir.is_dir() else []
    references = metrics.reference_rows(points)
    points = [(point, metrics.reconcile_references(rows, references)) for point, rows in points]
    return Inputs(
        headline=metrics.load_toml(bench / "headline.toml"),
        points=points,
        bridge=metrics.read_tsv(official_dir / "sq-24s-divisions.tsv") if official_dir.is_dir() else [],
        sizes=metrics.logic_sizes(official_dir / "sq-logic-sizes.tsv") if official_dir.is_dir() else {},
        corrections={c["id"]: c for c in corrections.get("correction", [])},
        wrong_answers=wrong.get("entry", []),
        logic_bridge=metrics.read_tsv(official_dir / "sq-24s-logics-on-sample.tsv")
        if (official_dir / "sq-24s-logics-on-sample.tsv").exists() else [],
        pins={s["binary_sha256"]: s for s in metrics.load_toml(bench / "solvers.toml").get("solver", [])}
        if (bench / "solvers.toml").exists() else {},
        probe={(r["track"], r["logic"]): r for r in metrics.read_tsv(root / PROBE)}
        if (root / PROBE).exists() else {},
        specs={path.stem: metrics.load_toml(path) for path in sorted((bench / "specs").glob("*.toml"))},
        winners={r["division"]: r["winner"] for r in metrics.read_tsv(official_dir / "sq-24s-winners.tsv")}
        if (official_dir / "sq-24s-winners.tsv").exists() else {})


def check_wrong_answers(point: dict, rows: list[dict], entries: list[dict]) -> None:
    """Refuse an axiom-smt wrong or disputed verdict that has no wrong-answers.toml entry naming a bead."""
    known = {(e["input_sha256"], e["answer"]) for e in entries if e.get("bead")}
    missing = sorted({(r["path"], r["answer"]) for r in rows if r["solver"] == metrics.AXIOM
                      and r["verdict"] in metrics.COUNTED_AGAINST and (r["input_sha256"], r["answer"]) not in known})
    if missing:
        raise RenderRefused(f"{point['id']}: wrong or disputed axiom-smt answers lack a wrong-answers.toml bead: "
                            + ", ".join(f"{path} ({answer})" for path, answer in missing))


def live_full_axioms(inputs: Inputs) -> list[tuple[dict, list[dict]]]:
    live = [(p, r) for p, r in inputs.points
            if p["kind"] == "axiom" and not p.get("scope") and p["id"] not in inputs.corrections]
    return sorted(live, key=lambda item: (item[0]["started"], item[0]["id"]))


def latest_axiom(inputs: Inputs) -> tuple[dict, list[dict]] | None:
    live = live_full_axioms(inputs)
    return live[-1] if live else None


def previous_axiom(inputs: Inputs, current: dict) -> tuple[dict, list[dict]] | None:
    earlier = [(p, r) for p, r in live_full_axioms(inputs)
               if (p["started"], p["id"]) < (current["started"], current["id"])]
    return earlier[-1] if earlier else None


def checked_winner(inputs: Inputs, point: dict) -> tuple[dict | None, bool]:
    """Read a full point's own check and flags only while its winner reference remains live."""
    own = next((p for p, _ in inputs.points if p["id"] == point["id"]), None)
    if own is None or own["kind"] != "axiom" or own.get("scope") or not own.get("winner_check"):
        return None, False
    check = own["winner_check"]
    live = any(p["id"] == check["reference"] and p["kind"] == "reference"
               and p.get("role") == metrics.WINNER_ROLE and p["id"] not in inputs.corrections
               for p, _ in inputs.points)
    return (check, "winner-drift" in own["flags"]) if live else (None, False)


def compose(inputs: Inputs, base: dict, rows: list[dict]) -> tuple[dict, list[dict], list[dict]]:
    """Replace the full data point's rows of a division with a later live data point scoped to that division."""
    scoped: dict[str, tuple[dict, list[dict]]] = {}
    for point, point_rows in inputs.points:
        if (point["kind"] == "axiom" and point.get("scope") and point["id"] not in inputs.corrections
                and point["started"] > base["started"]):
            current = scoped.get(point["scope"])
            if current is None or (point["started"], point["id"]) > (current[0]["started"], current[0]["id"]):
                scoped[point["scope"]] = (point, point_rows)
    if not scoped:
        return base, rows, []
    view = [r for r in rows if r["division"] not in scoped] + [r for _, rs in scoped.values() for r in rs]
    flags = set(base["flags"]).union(*(set(p["flags"]) for p, _ in scoped.values()))
    same_session = set(base.get("same_session", [])).union(
        *(set(p.get("same_session", [])) for p, _ in scoped.values()))
    return ({**base, "flags": sorted(flags), "same_session": sorted(same_session)}, view,
            [p for p, _ in sorted(scoped.values(), key=lambda item: item[0]["scope"])])


def references_for(inputs: Inputs, point: dict) -> list[dict]:
    by_id = {p["id"]: rows for p, rows in inputs.points}
    missing = [ref for ref in point["compared_with"] if ref not in by_id]
    if missing:
        raise RenderRefused(f"{point['id']}: compared_with names missing data points {missing}")
    return [row for ref in point["compared_with"] for row in by_id[ref]]


def fmt(value: float, places: int = 2) -> str:
    return f"{value:,.{places}f}".replace("-", "−")


def pct(value: float | None) -> str:
    if value is None:
        return ""
    return f"{value:.0%}".replace("-", "−")


def delta_pp(current: float | None, previous: float | None) -> str:
    if current is None or previous is None:
        return ""
    delta = round((current - previous) * 100)
    if delta == 0:
        return "0 pp"
    return f"+{delta} pp" if delta > 0 else f"−{abs(delta)} pp"


def seconds(value: float) -> str:
    return f"{value:,.1f} s"


def division_table(inputs: Inputs, point: dict, rows: list[dict]) -> dict:
    """Compute every division's row: axiom-smt, the measured compared solver, the official bridge, rank."""
    session = [r for r in rows if r["solver"] != metrics.AXIOM]
    reference = references_for(inputs, point)
    rerun = set(point.get("same_session", []))
    ours = metrics.division_scores(rows, metrics.AXIOM, inputs.sizes)
    official = metrics.official_entries(inputs.bridge)
    measured = {}
    for solver in sorted({r["solver"] for r in reference} | rerun):
        local = [r for r in reference if r["solver"] == solver and r["division"] != "QF_Equality"]
        local += [r for r in session if r["solver"] == solver and r["division"] == "QF_Equality"] \
            if solver in rerun else [r for r in reference if r["solver"] == solver and r["division"] == "QF_Equality"]
        measured[solver] = metrics.division_scores(local, solver, inputs.sizes)
    table = []
    for division, score in ours.items():
        compared = dict(official.get(division, {}))
        local_entries = {}
        for solver, scores in measured.items():
            fam = metrics.family(solver)
            if fam in compared and division in scores:
                s = scores[division]
                local_entries[fam] = metrics.Entry(fam, solver, s["points"], s["wall_s"], s["cpu_s"],
                                                   metrics.LOCAL, s["errors"])
                compared[fam] = local_entries[fam]
        axiom = metrics.Entry("axiom-smt", metrics.AXIOM, score["points"], score["wall_s"], score["cpu_s"],
                              metrics.LOCAL, score["errors"])
        position, field, cross_tie = metrics.rank(axiom, compared.values())
        best = max(compared.values(), key=lambda e: (e.points, -e.wall_s), default=None)
        ties = [e for e in compared.values() if abs(e.points - axiom.points) < 1e-9]
        table.append({"division": division, "score": score, "axiom": axiom, "best": best,
                      "share": axiom.points / best.points if best and best.points > 0 else None,
                      "rank": position, "field": field, "cross_source_tie": cross_tie, "ties": ties,
                      "measured": local_entries, "compared": compared})
    table.sort(key=lambda r: (r["division"] != "QF_Equality", -(r["share"] or 0), r["division"]))
    families = {}
    for row in table:
        for fam, entry in row["compared"].items():
            families.setdefault(fam, []).append(entry)
    best_single = max(((entries[0].entry, sum(e.points for e in entries), {e.source for e in entries})
                       for entries in families.values()), key=lambda item: (item[1], item[0]), default=None)
    return {"rows": table, "total": sum(r["axiom"].points for r in table), "best_single": best_single,
            "ci95": metrics.total_interval(ours.values()),
            "per_division_best": sum(r["best"].points for r in table if r["best"]),
            "per_division_sources": {r["best"].source for r in table if r["best"]},
            "measured_solvers": sorted(measured)}


def full_censuses(inputs: Inputs, commit: str, entered: set[tuple[str, str, str]]) -> dict[str, dict]:
    """Compare `commit` with each 2026 winner over whole divisions, from live same-session census points.

    axiom-smt scores here count corroborated answers only, so an exact lead is a lead under the claim rule.
    """
    censuses: dict[str, dict] = {}
    for point, rows in sorted(inputs.points, key=lambda item: (item[0]["started"], item[0]["id"])):
        if (point["kind"] != CENSUS_KIND or point["id"] in inputs.corrections
                or point["solver"]["commit"] != commit):
            continue
        division, winner = point["scope"], point["winner"]["entry"]
        if winner != inputs.winners.get(division) or {r["division"] for r in rows} != {division}:
            raise RenderRefused(f"{point['id']}: not a census of {division} against its 2026 winner")
        ours = [r for r in rows if r["solver"] == metrics.AXIOM]
        theirs = [r for r in rows if r["solver"] == winner and (winner, division, r["logic"]) in entered]
        logics = {logic for entry, div, logic in entered if (entry, div) == (winner, division)}
        score = metrics.division_scores(ours, metrics.AXIOM, inputs.sizes)[division]
        winner_score = metrics.division_scores(theirs, winner, inputs.sizes)[division]
        expected = sum(inputs.sizes[division][logic] for logic in logics)
        if not score["exact"] or winner_score["files_run"] != expected:
            raise RenderRefused(f"{point['id']}: census does not cover all of {division}")
        claim = metrics.paired_score_gain(ours, theirs, inputs.sizes[division], logics)
        uncorroborated = sum(r["end"] == "done" and r["verdict"] == "unconfirmed" and not r["_corroborated"]
                             and r["wall_s"] <= metrics.SCORED_WALL_SECONDS for r in ours)
        corroborated = score["decided_in_sample"] - uncorroborated
        files = score["official_files"]
        points = score["points"] if score["errors"] else math.log10(files) * (corroborated / files) ** 2
        gain = points - winner_score["points"]
        censuses[division] = {
            "point": point, "winner": winner, "cores": point["winner"]["cores_per_run"], "files": files,
            "solves": corroborated, "winner_solves": winner_score["decided_in_sample"],
            "uncorroborated": uncorroborated, "points": points, "winner_points": winner_score["points"],
            "winner_errors": winner_score["errors"], "errors": score["errors"],
            "outcome": "beats" if claim["eligible"] else "ties" if abs(gain) < 1e-9 else
                       "trails" if gain < 0 else "leads without an established claim"}
    return censuses


def same_machine(inputs: Inputs, point: dict, rows: list[dict], table: dict) -> dict | None:
    """Compare axiom-smt with each division's SMT-COMP 2026 24-second winner as measured on this machine.

    Measured entries are the committed division-winner reference points plus the data point's own compared
    references; no official row enters. Returns None until every division's winner has measured rows.
    """
    winner_points = [(p, r) for p, r in inputs.points if p["kind"] == "reference"
                     and p.get("role") == metrics.WINNER_ROLE and p["id"] not in inputs.corrections]
    if not inputs.winners or not any(p.get("role") == metrics.WINNER_ROLE for p, _ in inputs.points):
        return None
    entered = {(r["solver"], r["division"], r["logic"]) for r in inputs.logic_bridge}

    def scored(entry: str, entry_rows: list[dict]) -> dict[str, dict]:
        # Official rules: an entrant scores only in the logics it entered; the division size stays the denominator.
        return metrics.division_scores([r for r in entry_rows if (entry, r["division"], r["logic"]) in entered],
                                       entry, inputs.sizes)
    measured: dict[str, dict[str, dict]] = {}
    raw: dict[str, list[dict]] = {}
    cores: dict[str, int] = {}
    for p, point_rows in winner_points:
        entry = p["solver"]["entry"]
        if entry in measured:
            raise RenderRefused(f"{p['id']}: a second live division-winner data point for {entry}")
        raw[entry] = point_rows
        cores[entry] = p["solver"]["cores_per_run"]
    for solver in table["measured_solvers"]:
        if solver in raw:
            raise RenderRefused(f"{solver} is both a compared reference and a division-winner data point")
        raw[solver] = measured_rows(inputs, point, rows, solver)
        cores[solver] = inputs.specs[point["spec"]["id"]]["cores_per_run"]
    measured = {solver: scored(solver, solver_rows) for solver, solver_rows in raw.items()}
    censuses = full_censuses(inputs, point["solver"]["commit"], entered)
    result = []
    for row in table["rows"]:
        division, axiom = row["division"], row["axiom"]
        entries = [metrics.Entry(metrics.family(s), s, d[division]["points"], d[division]["wall_s"],
                                 d[division]["cpu_s"], metrics.LOCAL, d[division]["errors"])
                   for s, d in sorted(measured.items()) if division in d]
        winner = next((e for e in entries if e.entry == inputs.winners.get(division)), None)
        if winner is None:
            raise RenderRefused(f"{division}: its 2026 winner {inputs.winners.get(division)} has no measured rows")
        best = max(entries, key=lambda e: (e.points, -e.wall_s, e.entry))
        if abs(axiom.points - winner.points) < 1e-9:
            outcome = "ties" if abs(axiom.wall_s - winner.wall_s) < 1e-9 else \
                "ties on points, ahead on wall time" if axiom.wall_s < winner.wall_s else \
                "ties on points, behind on wall time"
        else:
            outcome = "beats" if axiom.points > winner.points else "trails"
        claim = metrics.paired_score_gain(
            [r for r in rows if r["solver"] == metrics.AXIOM and r["division"] == division],
            [r for r in raw[winner.entry] if r["division"] == division], inputs.sizes[division],
            {logic for entry, div, logic in entered if entry == winner.entry and div == division})
        result.append({"division": division, "axiom": axiom, "winner": winner, "best": best, "entries": entries,
                       "claim": claim, "winner_score": measured[winner.entry][division],
                       "share": axiom.points / winner.points if winner.points > 0 else None,
                       "outcome": outcome, "cores": cores[winner.entry], "census": censuses.get(division)})
    winning = {r["winner"].entry for r in result}
    result.sort(key=lambda r: (-(r["share"] or 0), r["division"]))
    paths = {p["solver"]["entry"]: p["rows"]["path"] for p, _ in winner_points}
    paths.update({p["solver"]["entry"]: p["rows"]["path"] for p, _ in inputs.points if p["id"] in point["compared_with"]})
    return {"rows": result, "total": table["total"], "winners_total": sum(r["winner"].points for r in result),
            "ci95": table["ci95"],
            "winners_ci95": metrics.total_interval(r["winner_score"] for r in result),
            "rows_paths": paths,
            "best_total": sum(r["best"].points for r in result), "cores": cores, "measured_rows": raw,
            "entered": entered, "extras": sorted(set(raw) - winning),
            "winner_points": sorted((p for p, _ in winner_points), key=lambda p: p["solver"]["entry"].lower())}


def _multi_core(sm: dict) -> str:
    wide = sorted({r["winner"].entry for r in sm["rows"] if r["cores"] != 1}, key=str.lower)
    if not wide:
        return ""
    widths = {sm["cores"][e] for e in wide}
    width = f"{widths.pop()} cores" if len(widths) == 1 else "more than one core"
    return f"{_join(wide)} ran with {width} per run; every other solver, including axiom-smt, ran on 1 core"


def _winner_cell(sm: dict, row: dict) -> str:
    winner = row["winner"]
    details = fmt(winner.points)
    if not row["winner_score"]["exact"]:
        details += interval_note(row["winner_score"]["points_ci95"])
    details += f", {row['cores']} cores" if row["cores"] != 1 else ""
    cell = f"{winner.entry} ({details})"
    if winner.errors:
        cell += f", [{metrics.WRONG_LABEL}](bench/points/2026/{sm['rows_paths'][winner.entry]})"
    return cell


def interval_note(interval: list[float] | None) -> str:
    """Format an approximate 95% score interval."""
    return " [unavailable]" if interval is None else f" [{fmt(interval[0])}, {fmt(interval[1])}]"


def _source_word(sources: set[str]) -> str:
    if sources == {metrics.LOCAL}:
        return metrics.LOCAL
    if sources == {metrics.OFFICIAL}:
        return metrics.OFFICIAL
    return "mixed: measured here where noted, otherwise " + metrics.OFFICIAL


def full_baselines(inputs: Inputs, sm: dict | None) -> list[dict]:
    """Return latest live same-machine full-suite single-solver baselines (role == 'full-baseline')."""
    if not sm:
        return []
    divisions = {r["division"] for r in sm["rows"]}
    latest_by_entry: dict[str, tuple[dict, list[dict]]] = {}
    for point, rows in inputs.points:
        if (point["kind"] != "reference" or point.get("role") != FULL_BASELINE_ROLE
                or point["id"] in inputs.corrections):
            continue
        entry = point["solver"]["entry"]
        prev = latest_by_entry.get(entry)
        if prev is None or (point["started"], point["id"]) > (prev[0]["started"], prev[0]["id"]):
            latest_by_entry[entry] = (point, rows)
    baselines = []
    for entry, (point, rows) in latest_by_entry.items():
        scores = metrics.division_scores(rows, entry, inputs.sizes)
        if not divisions.issubset(scores):
            continue
        selected = {d: scores[d] for d in divisions}
        total = sum(s["points"] for s in selected.values())
        ci95 = metrics.total_interval(selected.values())
        solved = sum(s["decided_in_sample"] for s in selected.values())
        files_run = sum(s["files_run"] for s in selected.values())
        errors = sum(s["errors"] for s in selected.values())
        pin = inputs.pins.get(point["solver"].get("binary_sha256"), {})
        version = point["solver"].get("version") or pin.get("version") or ""
        label = BASELINE_SHORT_NAMES.get(entry, entry)
        eq_ma_errors = sum(
            1 for r in rows if r["division"] == "Equality+MachineArith" and r["end"] == "error"
        )
        baselines.append({
            "point": point,
            "entry": entry,
            "label": label,
            "version": version,
            "scores": selected,
            "total": total,
            "ci95": ci95,
            "solved": solved,
            "files_run": files_run,
            "errors": errors,
            "share": total / sm["winners_total"] if sm["winners_total"] > 0 else 0.0,
            "eq_ma_errors": eq_ma_errors,
            "rows": rows,
        })
    baselines.sort(key=lambda b: (-b["total"], b["entry"]))
    return baselines


def _qf_uf_sentence(inputs: Inputs, point: dict, rows: list[dict]) -> str | None:
    qf_uf_files = inputs.sizes["QF_Equality"]["QF_UF"]
    rerun = [s for s in point.get("same_session", []) if metrics.qf_uf_totals(rows, s).get(1, {}).get("decided")
             == qf_uf_files]
    if not rerun:
        return None
    fastest = min(rerun, key=lambda s: metrics.qf_uf_totals(rows, s)[1]["cpu_s"])
    if not metrics.claim_holds(point, rows, fastest, qf_uf_files):
        return None
    ours = metrics.qf_uf_totals(rows, metrics.AXIOM)[1]
    theirs = metrics.qf_uf_totals(rows, fastest)[1]
    return (f"On QF_UF it decides all {qf_uf_files:,} files using {seconds(ours['cpu_s'])} of CPU time; {fastest}, "
            f"the compared solver run in the same session on the same machine, also decides all {qf_uf_files:,} and "
            f"uses {seconds(theirs['cpu_s'])}.")


def _sampling_clause(table: dict) -> str:
    exact = [r["division"] for r in table["rows"] if r["score"]["exact"]]
    sampled = [r for r in table["rows"] if not r["score"]["exact"]]
    if not sampled:
        return "all divisions were run in full"
    sizes = {r["score"]["files_run"] for r in sampled}
    sample_desc = f"fixed {next(iter(sizes)):,}-file samples" if len(sizes) == 1 else "fixed samples"
    if not exact:
        return f"all divisions use {sample_desc}"
    exact_noun = "is a full division" if len(exact) == 1 else "are full divisions"
    other_noun = "the other division uses" if len(sampled) == 1 else f"the other {len(sampled)} divisions use"
    return f"{_join(exact)} {exact_noun}; {other_noun} {sample_desc}"


def _census_sentence(sm: dict) -> str:
    """Summarize the full-division comparisons with the 2026 winners, grouped by outcome."""
    groups: dict[str, list[str]] = {outcome: [] for outcome in CENSUS_VERBS}
    for r in sm["rows"]:
        if c := r["census"]:
            groups[c["outcome"]].append(f"{r['division']} ({c['solves']:,} vs. {c['winner_solves']:,} of "
                                        f"{c['files']:,} files, {c['winner']})")
    clauses = [f"{CENSUS_VERBS[outcome]} {_join(items)}" for outcome, items in groups.items() if items]
    return f"With every file of the division run, axiom-smt {'; it '.join(clauses)}." if clauses else ""


def render_headline_same_machine(
    inputs: Inputs,
    point: dict,
    rows: list[dict],
    sm: dict,
    table: dict,
    prev_point: dict | None = None,
    prev_sm: dict | None = None,
    baselines: list[dict] | None = None,
) -> str:
    """Crisp 3-bullet Status summary from the same-machine view only: no official row feeds it."""
    qfe = next(r for r in sm["rows"] if r["division"] == "QF_Equality")
    qfe_where = metrics.LOCAL + (", same session" if qfe["winner"].entry in point.get("same_session", []) else "")
    qf_uf = _qf_uf_sentence(inputs, point, rows)
    _, winner_drift = checked_winner(inputs, point)
    spec = inputs.specs.get(point["spec"]["id"])
    if spec is None:
        raise RenderRefused(f"{point['id']}: spec {point['spec']['id']} is not committed under bench/specs")

    if winner_drift:
        tie_tail = {
            "ties": "",
            "ties on points, ahead on wall time": ", ahead on wall time",
            "ties on points, behind on wall time": ", behind on wall time",
        }.get(qfe["outcome"], "")
        if qfe["outcome"] == "beats" and qfe["claim"]["eligible"]:
            qfe_clause = (f"beats the QF_Equality winner, {qfe['winner'].entry} "
                          f"({fmt(qfe['axiom'].points)} vs. {fmt(qfe['winner'].points)}, {qfe_where})")
        elif qfe["outcome"] in {"trails", "beats"}:
            qfe_clause = (f"reaches {pct(qfe['share'])} of the QF_Equality winner, {qfe['winner'].entry} "
                          f"({fmt(qfe['axiom'].points)} vs. {fmt(qfe['winner'].points)}, {qfe_where})")
        else:
            qfe_clause = (f"ties the QF_Equality winner, {qfe['winner'].entry}, on points "
                          f"({fmt(qfe['axiom'].points)} vs. {fmt(qfe['winner'].points)}{tie_tail}, {qfe_where})")
        bullets = [
            f"- **Overall score:** an estimated {fmt(sm['total'])} points across all {len(sm['rows'])} divisions "
            f"({metrics.LOCAL}; cross-division winner comparison withheld due to winner-check drift); "
            "axiom-smt did not enter SMT-COMP 2026.",
            f"- **QF_Equality:** {qfe_clause}." + (f" {qf_uf}" if qf_uf else ""),
        ]
        return "\n".join(bullets) + "\n"

    # Bullet 1: Overall score + progress from previous full point.
    overall_share = sm["total"] / sm["winners_total"] if sm["winners_total"] > 0 else 0.0
    prev_clause = ""
    if prev_point is not None and prev_sm is not None and prev_sm["winners_total"] > 0:
        _, prev_drift = checked_winner(inputs, prev_point)
        if not prev_drift:
            prev_share = prev_sm["total"] / prev_sm["winners_total"]
            prev_clause = f", up from {fmt(prev_sm['total'])} (**{pct(prev_share)}**) on {prev_point['started'][:10]}" \
                if prev_sm["total"] <= sm["total"] else \
                f", down from {fmt(prev_sm['total'])} (**{pct(prev_share)}**) on {prev_point['started'][:10]}"
    div_word = "division winner" if len(sm["rows"]) == 1 else f"{len(sm['rows'])} division winners"
    bullet1 = (f"- **Overall score:** {fmt(sm['total'])} / {fmt(sm['winners_total'])} points "
               f"(axiom-smt 95% CI{interval_note(sm['ci95'])}) "
               f"(**{pct(overall_share)}** of the {div_word} summed) under the SMT-COMP 2026 Best Overall "
               f"(Single Query, {spec['scored_wall_seconds']}-second view) formula{prev_clause}; "
               "axiom-smt did not enter SMT-COMP 2026.")

    # Bullet 2: Division highlights.
    on_par = inputs.headline["support"]["on_par"]
    sampled = [r for r in sm["rows"] if not r["census"]]
    beats = [r for r in sampled if r["outcome"] == "beats" and r["claim"]["eligible"]]
    estimates = [r for r in sampled if r["outcome"] == "beats" and not r["claim"]["eligible"]]
    ties = [r for r in sampled if r["outcome"].startswith("ties")]
    near_par = [r for r in sampled if r["outcome"] == "trails" and r["share"] is not None and r["share"] >= on_par]
    trails_rest = [r for r in sampled if r["outcome"] == "trails" and r not in near_par]
    highlights = []
    for r in beats:
        highlights.append(f"beats the 2026 winner in {r['division']} "
                          f"({fmt(r['axiom'].points)} vs. {fmt(r['winner'].points)}, {r['winner'].entry})")
    for r in estimates:
        highlights.append(f"has a higher sampled estimate in {r['division']} "
                          f"({fmt(r['axiom'].points)} vs. {fmt(r['winner'].points)}, {r['winner'].entry}; "
                          "corroborated advantage not established)")
    for r in ties:
        tail = {"ties": "", "ties on points, ahead on wall time": ", ahead on wall time",
                "ties on points, behind on wall time": ", behind on wall time"}[r["outcome"]]
        highlights.append(f"ties {r['winner'].entry} on points in {r['division']} "
                          f"({fmt(r['axiom'].points)} vs. {fmt(r['winner'].points)}{tail})")
    for r in near_par:
        highlights.append(f"sits at {pct(r['share'])} of {r['winner'].entry} in {r['division']} "
                          f"({fmt(r['axiom'].points)} vs. {fmt(r['winner'].points)})")
    if trails_rest:
        if len(trails_rest) == 1:
            trail_clause = "trails in the other division" if highlights else "trails in 1 division"
        else:
            trail_clause = f"trails in {'the other ' if highlights else ''}{len(trails_rest)} divisions"
        summary_body = f"{_join(highlights)}; {trail_clause}" if highlights else trail_clause
    else:
        summary_body = _join(highlights)
    full = _census_sentence(sm)
    if full:
        summary_body = f"{full} On the main file list, axiom-smt {summary_body}"
    bullet2 = f"- **Division highlights:** {summary_body}." + (f" {qf_uf}" if qf_uf else "")

    # Bullet 3: Fair measurement basis stated cleanly once.
    mem_gib = f"{spec['memory_bytes'] / 2 ** 30:g}"
    wide = _multi_core(sm)
    core_note = f"{wide}; " if wide else f"all solvers ran on {spec['cores_per_run']} core per run; "
    bullet3 = (f"- **Measurement basis:** every 2026 division winner below ran on the same "
               f"{point['machine']['cpu_model']} under identical {spec['scored_wall_seconds']}-second / "
               f"{mem_gib} GiB limits ({metrics.LOCAL}; {core_note}{_sampling_clause(table)}).")
    bullets = [bullet1]
    if baselines:
        ax_solved = sum(r["score"]["decided_in_sample"] for r in table["rows"])
        ax_files = sum(r["score"]["files_run"] for r in table["rows"])
        ax_wrong = sum(r["score"]["errors"] for r in table["rows"])
        parts = []
        for b in baselines:
            ver = f" {b['version']}" if b["version"] else ""
            stats = f"**{fmt(b['total'])}**{interval_note(b['ci95'])}, {b['solved']:,} / {b['files_run']:,} solved, {b['errors']} wrong"
            if b["label"] != b["entry"]:
                parts.append(f"SMT-COMP 2026 {b['label']} (`{b['entry']}`{ver}: {stats})")
            elif b["version"]:
                parts.append(f"SMT-COMP 2026 {b['label']} ({b['version']}: {stats})")
            else:
                parts.append(f"SMT-COMP 2026 {b['label']} ({stats})")
        all_ahead = all(sm["total"] > b["total"] for b in baselines)
        verb = "leads" if all_ahead else "compares against"
        bullets.append(
            f"- **Same-machine single-solver baselines:** on the exact same machine, file list, and "
            f"{spec['scored_wall_seconds']}-second / {mem_gib} GiB / {spec['cores_per_run']}-core limits, "
            f"axiom-smt (**{fmt(sm['total'])}**{interval_note(sm['ci95'])}, "
            f"{ax_solved:,} / {ax_files:,} solved, {ax_wrong} wrong) {verb} "
            + _join(parts) + "."
        )
    bullets.extend([bullet2, bullet3])
    return "\n".join(bullets) + "\n"


def render_headline(inputs: Inputs, point: dict, rows: list[dict], table: dict) -> str:
    qfe = next(r for r in table["rows"] if r["division"] == "QF_Equality")
    others = sorted({e.source for e in qfe["compared"].values()})
    measured_names = sorted(e.entry for e in qfe["compared"].values() if e.source == metrics.LOCAL)
    official_count = sum(e.source == metrics.OFFICIAL for e in qfe["compared"].values())
    parts = [
        "In our runs, scored the way SMT-COMP 2026 scores Best Overall (Single Query, 24-second view) on the "
        "SMT-COMP 2026 Single Query benchmarks, axiom-smt ranks "
        f"{metrics.ordinal(qfe['rank'])} of the {qfe['field']} solvers in our QF_Equality comparison; "
        "it did not enter SMT-COMP 2026."]
    faster = [e for e in qfe["ties"] if e.source == metrics.LOCAL and e.wall_s < qfe["axiom"].wall_s]
    if faster:
        parts.append(f"It ties {_join(sorted(e.entry for e in faster))} on points there and ranks behind on wall "
                     "time (measured here, same session).")
    if metrics.OFFICIAL in others:
        parts.append(f"{_join(measured_names)} ran on our machine in the same session; the other "
                     f"{official_count} are placed by their official results ({metrics.OFFICIAL}).")
    qf_uf = _qf_uf_sentence(inputs, point, rows)
    if qf_uf:
        parts.append(qf_uf)
    best = table["best_single"]
    outside = any(r["solver"] == best[0] and r["competitive"] == "false" for r in inputs.bridge)
    parts.append(f"Across all {len(table['rows'])} divisions, sampled outside QF_Equality and QF_Datatypes, it "
                 f"scores an estimated {fmt(table['total'])} points ({metrics.LOCAL}); {best[0]}, the best single "
                 + ("entry we compare with, which SMT-COMP 2026 ran outside its ranking, " if outside
                    else "solver we compare with, ")
                 + f"scores {fmt(best[1])} ({_source_word(best[2])}).")
    return " ".join(parts) + "\n"


def render_chart(
    inputs: Inputs,
    point: dict,
    table: dict,
    sm: dict | None = None,
    prev_point: dict | None = None,
    baselines: list[dict] | None = None,
) -> str:
    first = min(p["started"] for p, _ in inputs.points if p["kind"] == "axiom")[:10]
    latest_date = point["started"][:10]
    divs_pic = (
        "<picture>\n"
        '  <source media="(prefers-color-scheme: dark)" srcset="bench/chart/divisions-dark.svg">\n'
        '  <img alt="axiom-smt score per division as percentage of SMT-COMP 2026 winner" '
        'src="bench/chart/divisions-light.svg">\n'
        "</picture>\n"
    )
    share_pic = (
        "<picture>\n"
        '  <source media="(prefers-color-scheme: dark)" srcset="bench/chart/share-dark.svg">\n'
        '  <img alt="Progress over measured commits by theory family and overall" '
        'src="bench/chart/share-light.svg">\n'
        "</picture>\n"
    )
    if sm:
        vs_note = (f" Solid bars show {latest_date}; hollow markers show the previous full run "
                   f"({prev_point['started'][:10]})." if prev_point is not None else "")
        div_caption = (f"Every division sorted by % of its SMT-COMP 2026 winner ({metrics.LOCAL}).{vs_note} "
                       "Bars above 100% are capped at the right edge with their exact percentage labeled.")
        if any(r["census"] for r in sm["rows"]):
            div_caption += (" Bars and percentages use the main file list; labels that mention all files give the result "
                            "of the full-division comparison below.")
        base_note = (" Dashed horizontal lines mark full-suite single-solver baselines measured on the same machine ("
                     + ", ".join(f"{b['label']} {fmt(b['total'])}" for b in baselines) + ")."
                     if baselines else "")
        share_caption = (f"One mark per measured full commit beginning on {first}. Bold line: total across all "
                         f"{len(sm['rows'])} divisions over the summed 2026 winners ({metrics.LOCAL}). "
                         f"Thinner lines group the divisions into five theory families.{base_note}")
        return f"{divs_pic}\n{div_caption}\n\n{share_pic}\n{share_caption}\n"
    qfe = next(r for r in table["rows"] if r["division"] == "QF_Equality")
    best = table["best_single"]
    return (
        f"{share_pic}\n"
        f"One mark per measured commit; measurements begin on {first}. "
        f"QF_Equality: axiom-smt's points over the best compared solver's ({qfe['best'].entry}, "
        f"{_source_word({qfe['best'].source})}). All divisions: axiom-smt's total ({metrics.LOCAL}) over the "
        f"best single compared solver's ({best[0]}, {_source_word(best[2])}).\n"
    )


def _tie_lines(table: dict) -> list[str]:
    lines = []
    for row in table["rows"]:
        for entry in sorted((e for e in row["ties"] if e.source == metrics.LOCAL), key=lambda e: e.entry):
            ahead = entry.wall_s < row["axiom"].wall_s
            lines.append(f"{row['division']}: tied on points with {entry.entry} ({metrics.LOCAL}, same session); "
                         f"{entry.entry if ahead else 'axiom-smt'} ranks ahead on wall time: {entry.entry} "
                         f"{seconds(entry.wall_s)} wall and {seconds(entry.cpu_s)} CPU, axiom-smt "
                         f"{seconds(row['axiom'].wall_s)} wall and {seconds(row['axiom'].cpu_s)} CPU, over the "
                         "files decided within 24 seconds.")
    return lines


def _census_lines(sm: dict) -> list[str]:
    """Tabulate the full-division same-session comparisons behind the sampled rows, if any are committed."""
    censuses = [(r["division"], r["census"]) for r in sm["rows"] if r["census"]]
    if not censuses:
        return []
    lines = ["", "Full-division comparisons: axiom-smt and the 2026 winner on every file of the division, run as "
             "randomized interleaved pairs on the same cores.", "",
             "| Division | Files | axiom-smt solves | 2026 winner solves | axiom-smt points | Winner points | Result |",
             "| --- | ---: | ---: | --- | ---: | ---: | --- |"]
    for division, c in censuses:
        cores = f", {c['cores']} cores" if c["cores"] != 1 else ""
        link = f"bench/points/2026/{c['point']['rows']['path']}"
        ours, theirs = fmt(c["points"], 3), fmt(c["winner_points"], 3)
        ours += f", [{metrics.WRONG_LABEL}]({link})" if c["errors"] else ""
        theirs += f", [{metrics.WRONG_LABEL}]({link})" if c["winner_errors"] else ""
        lines.append(f"| [{division}]({link}) | {c['files']:,} | {c['solves']:,} | "
                     f"{c['winner_solves']:,} ({c['winner']}{cores}) | {ours} | {theirs} | {c['outcome']} |")
    excluded = [f"{c['uncorroborated']} in {division}" for division, c in censuses if c["uncorroborated"]]
    lines += ["", "In this table, axiom-smt solves and points count only answers confirmed by a known status or by a "
              "compared solver on the same input"
              + (f" (not counted: {_join(excluded)})" if excluded else "")
              + "; every solve of the winner counts. The main table and total keep the fixed samples, so results stay "
                "comparable between commits."]
    return lines


def _measured_cell(row: dict, solver: str, link: str) -> str:
    entry = row["measured"].get(metrics.family(solver))
    if entry is None:
        return "not in its 2026 entry"
    if entry.errors:
        return f"{fmt(entry.points)}, [{metrics.WRONG_LABEL}]({link})"
    return fmt(entry.points)


def _format_measured_references(inputs: Inputs, point: dict) -> str:
    references = [p for p, _ in inputs.points if p["id"] in point["compared_with"]]

    def named(p: dict) -> str:
        pin = inputs.pins.get(p["solver"].get("binary_sha256"))
        version = f" {pin['version']} (build of {pin['build_date']})" if pin else ""
        return f"{p['solver']['entry']}{version}"

    grouped: dict[tuple[str, str], list[str]] = {}
    for p in references:
        key = (p["solver"]["entry"], named(p))
        grouped.setdefault(key, []).append(p["started"][:10])

    parts = []
    for (entry, label), dates in grouped.items():
        date_text = _join(sorted(set(dates)))
        rerun_note = " with QF_Equality rerun in the same session" if entry in point.get("same_session", []) else ""
        parts.append(f"{label}, the SMT-COMP 2026 submission, measured here on {date_text}{rerun_note}")
    return ", ".join(parts)


def render_divisions(
    inputs: Inputs,
    point: dict,
    table: dict,
    scoped: list[dict],
    sm: dict | None = None,
    prev_point: dict | None = None,
    prev_sm: dict | None = None,
    baselines: list[dict] | None = None,
) -> tuple[str, str]:
    """Return the division table with its notes, then the collapsed comparison and measurement basis."""
    measured = table["measured_solvers"]
    reference_rows = next((p["rows"]["path"] for p, _ in inputs.points if p["id"] in point["compared_with"]), "")
    link = f"bench/points/2026/{reference_rows}"
    by_division = {r["division"]: r for r in table["rows"]}

    if sm:
        prev_by_div = {r["division"]: r for r in prev_sm["rows"]} if prev_sm else {}
        has_change = bool(prev_by_div and prev_point is not None)
        base_list = baselines or []
        head = (["Division", "Files", "axiom-smt"] + [b["label"] for b in base_list]
                + ["2026 Winner", "% of Winner"] + (["Change"] if has_change else []))
        align = (["---", "---:", "---:"] + ["---:"] * len(base_list)
                 + ["---", "---:"] + (["---:"] if has_change else []))
        lines = ["| " + " | ".join(head) + " |", "| " + " | ".join(align) + " |"]
        for local in sm["rows"]:
            division = local["division"]
            row = by_division[division]
            score = row["score"]
            ours = fmt(score["points"]) + ("" if score["exact"] else "\\*")
            if not score["exact"]:
                ours += interval_note(score["points_ci95"])
            if score["errors"]:
                ours += f", [{metrics.WRONG_LABEL}](bench/wrong-answers.toml)"
            base_cells = []
            for b in base_list:
                bs = b["scores"][division]
                btxt = fmt(bs["points"]) + ("" if bs["exact"] else "\\*")
                if bs["errors"]:
                    btxt += " (wrong)"
                base_cells.append(btxt)
            cells = [
                division,
                f"{score['files_run']:,} / {score['official_files']:,}",
                ours,
                *base_cells,
                _winner_cell(sm, local),
                pct(local["share"]),
            ]
            if has_change:
                prev_row = prev_by_div.get(division)
                cells.append(delta_pp(local["share"], prev_row["share"] if prev_row else None))
            lines.append("| " + " | ".join(cells) + " |")
        total_run = sum(r["score"]["files_run"] for r in table["rows"])
        total_official = sum(r["score"]["official_files"] for r in table["rows"])
        total_share = sm["total"] / sm["winners_total"] if sm["winners_total"] > 0 else None
        prev_total_share = (prev_sm["total"] / prev_sm["winners_total"]
                            if prev_sm and prev_sm["winners_total"] > 0 else None)
        any_sampled = any(not r["score"]["exact"] for r in table["rows"])
        base_totals = [
            f"**{fmt(b['total'])}**" + (r"\*" if any_sampled else "") + interval_note(b["ci95"])
            for b in base_list
        ]
        total_cells = [
            "**Total**",
            f"**{total_run:,} / {total_official:,}**",
            f"**{fmt(sm['total'])}**" + (r"\*" if any_sampled else "") + interval_note(sm["ci95"]),
            *base_totals,
            f"**{fmt(sm['winners_total'])}**" + interval_note(sm["winners_ci95"]) + f" ({len(sm['rows'])} winners)",
            f"**{pct(total_share)}**",
        ]
        if has_change:
            total_cells.append(f"**{delta_pp(total_share, prev_total_share)}**")
        lines.append("| " + " | ".join(total_cells) + " |")

        footnote_parts = []
        if any_sampled:
            footnote_parts.append(r"\*Estimated from the fixed sample; unmarked rows are exact full-division scores.")
        footnote_parts.append("Brackets show approximate 95% finite-population intervals for file sampling only.")
        if has_change:
            footnote_parts.append(f"Change is the percentage-point shift in % of winner since {prev_point['started'][:10]}.")
        if base_list:
            ax_solved = sum(r["score"]["decided_in_sample"] for r in table["rows"])
            b_descs = []
            for b in base_list:
                ver = f" {b['version']}" if b["version"] else ""
                b_descs.append(f"{b['label']} (`{b['entry']}`{ver}, {b['solved']:,} sample solves)")
            footnote_parts.append(
                f"Single-solver baselines ({_join(b_descs)}) ran on the exact same machine, file list, and 1-core / "
                f"24-second / 8 GiB limits with zero wrong answers (axiom-smt decided {ax_solved:,} sample files; "
                "SMT-COMP Best Overall weights each division by (decided share)² × log10(division size))."
            )
            z3_base = next((b for b in base_list if b["entry"] == "z3-BooledASS-base" and b["eq_ma_errors"] > 0), None)
            if z3_base is not None:
                cred_rows = []
                for r in z3_base["rows"]:
                    if r["division"] == "Equality+MachineArith" and r["end"] == "error" and r["wall_s"] <= metrics.SCORED_WALL_SECONDS:
                        ans = r["expected"] if r["expected"] in ("sat", "unsat") else "unsat"
                        cred_rows.append({**r, "answer": ans, "end": "done", "verdict": "correct" if r["expected"] in ("sat", "unsat") else "unconfirmed"})
                    else:
                        cred_rows.append(r)
                cred_total = sum(s["points"] for s in metrics.division_scores(cred_rows, z3_base["entry"], inputs.sizes).values())
                footnote_parts.append(
                    f"Under the official SMT-COMP 2026 first-line parser (smtcomp/tool.py), {z3_base['eq_ma_errors']} "
                    f"Equality+MachineArith files where Z3 emitted WARNING lines before unsat count as undecided "
                    f"({fmt(z3_base['total'])} points); crediting all {z3_base['eq_ma_errors']} gives Z3 "
                    f"{fmt(cred_total)} points, still below axiom-smt ({fmt(sm['total'])})."
                )
        footnote_parts.append(
            "2026 Winner: the division's first eligible entry in the official SMT-COMP 2026 24-second standings, "
            "run here on the same files as axiom-smt and scored only in the logics it entered in 2026."
        )
        lines += ["", " ".join(footnote_parts)]
        for r in sm["rows"]:
            if r["best"].entry != r["winner"].entry and r["best"].points > r["winner"].points:
                lines.append(f"\n{r['division']}: {r['best'].entry} ({metrics.LOCAL}) scores {fmt(r['best'].points)}, "
                             f"above the winner's {fmt(r['winner'].points)}.")
        for line in _tie_lines(table):
            lines.append(f"\n{line}")
        lines += _census_lines(sm)

        # Collapsed legacy "first score" indicative-rank comparison.
        legacy_head = ["Division", "axiom-smt", *[f"{s} (measured here)" for s in measured],
                       "Best compared solver (first score)", "Source of best", "Share of best", "Rank"]
        legacy_align = ["---", "---:", *["---:"] * len(measured), "---", "---", "---:", "---"]
        details = [
            "<details>",
            "<summary>Full comparison including official SMT-COMP 2026 ranks (other hardware, indicative)</summary>",
            "",
            "| " + " | ".join(legacy_head) + " |",
            "| " + " | ".join(legacy_align) + " |",
        ]
        for local in sm["rows"]:
            row = by_division[local["division"]]
            score = row["score"]
            best = row["best"]
            ours = fmt(score["points"]) + ("" if score["exact"] else " (estimate)")
            if score["errors"]:
                ours += f", [{metrics.WRONG_LABEL}](bench/wrong-answers.toml)"
            details.append("| " + " | ".join([
                row["division"],
                ours,
                *[_measured_cell(row, s, link) for s in measured],
                f"{best.entry} {fmt(best.points)}" if best else "none",
                best.source if best else "",
                pct(row["share"]),
                f"{metrics.ordinal(row['rank'])} of {row['field']}"
                + (" (tied on points with an official result; order by wall time across hardware)"
                   if row["cross_source_tie"] else ""),
            ]) + " |")
        best = table["best_single"]
        details += [
            "",
            f"Ranks place axiom-smt ({metrics.LOCAL}) among one entry per compared solver family; except "
            f"{_join(measured)}, those entries are placed by {metrics.OFFICIAL}. An entry named `-base` is the "
            "base solver that SMT-COMP 2026 ran beside a derived entry, outside its competitive ranking. "
            f'"Not in its 2026 entry" means {_join(measured)} did not enter that division in SMT-COMP 2026.',
            "",
            f"**First-score totals:** best single compared solver, {best[0]}: {fmt(best[1])} "
            f"({_source_word(best[2])}). Best compared solver in each division, summed: "
            f"{fmt(table['per_division_best'])} ({_source_word(table['per_division_sources'])}).",
            "",
            "</details>",
            "",
        ]
    else:
        base_list = []
        head = ["Division", "Files run", "axiom-smt points", *[f"{s} (measured here)" for s in measured],
                "Best compared solver", "Source of best", "Share of best", "Rank"]
        lines = ["| " + " | ".join(head) + " |",
                 "| " + " | ".join(["---", "---:", "---:", *["---:"] * len(measured), "---", "---", "---:", "---"]) + " |"]
        for division, row in by_division.items():
            score = row["score"]
            best = row["best"]
            ours = fmt(score["points"]) + ("" if score["exact"] else " (estimate)")
            if score["errors"]:
                ours += f", [{metrics.WRONG_LABEL}](bench/wrong-answers.toml)"
            lines.append("| " + " | ".join([
                row["division"], f"{score['files_run']:,} of {score['official_files']:,}", ours,
                *[_measured_cell(row, s, link) for s in measured],
                f"{best.entry} {fmt(best.points)}" if best else "none",
                best.source if best else "",
                fmt(row["share"]) if row["share"] is not None else "",
                f"{metrics.ordinal(row['rank'])} of {row['field']}"
                + (" (tied on points with an official result; order by wall time across hardware)"
                   if row["cross_source_tie"] else "")]) + " |")
        best = table["best_single"]
        lines += ["", "Points marked (estimate) come from the sample; the others are exact. "
                  f"Ranks place axiom-smt ({metrics.LOCAL}) among one entry per compared solver family; except "
                  f"{_join(measured)}, those entries are placed by {metrics.OFFICIAL}. An entry named -base is the "
                  "base solver that SMT-COMP 2026 ran beside a derived entry, outside its competitive ranking. "
                  f"\"Not in its 2026 entry\" means {_join(measured)} did not enter that division in SMT-COMP 2026.",
                  *[f"\n{line}" for line in _tie_lines(table)],
                  "", f"**Total:** axiom-smt {fmt(table['total'])} (estimate, measured here). Best single compared "
                  f"solver, {best[0]}: {fmt(best[1])} ({_source_word(best[2])}). Best compared solver in each "
                  f"division, summed: {fmt(table['per_division_best'])} "
                  f"({_source_word(table['per_division_sources'])})."]
        details = []

    solver = point["solver"]
    spec = inputs.specs.get(point["spec"]["id"])
    if spec is None:
        raise RenderRefused(f"{point['id']}: spec {point['spec']['id']} is not committed under bench/specs")
    limits = (f"{spec['scored_wall_seconds']} s scored (killed at {spec['kill_wall_seconds']} s), "
              f"{spec['memory_bytes'] / 2 ** 30:g} GiB, {spec['cores_per_run']} core per run")
    measured_on = _format_measured_references(inputs, point)
    check, winner_drift = checked_winner(inputs, point)
    check_clause = ""
    if check is not None:
        anchor = next(p for p, _ in inputs.points if p["id"] == check["reference"])
        check_clause = (f"; {check['entry']} reran alongside axiom-smt on {point['started'][:10]} "
                        f"on its {check['division']} files at {check['cpu_ratio']:.2f} of its "
                        f"{anchor['started'][:10]} CPU"
                        + (f", outside the {check['band'][0]:.2f}–{check['band'][1]:.2f} band"
                           if winner_drift else ""))
    details.append(
        f"**Measured on:** SMT-COMP 2026 Single Query selection (SMT-LIB 2025), spec `{point['spec']['id']}`, "
        f"{sum(r['score']['files_run'] for r in table['rows']):,} files; {limits}; "
        f"{point['machine']['cpu_model']}, a shared machine running "
        f"{point['machine']['slots_held']} runs at once. axiom-smt commit `{solver['commit'][:12]}`, "
        f"`{'`, `'.join(solver['features'])}` build, run as "
        f"`axiom-smt {' '.join(solver.get('arguments', ['{input}'])).replace('{input}', 'FILE')}`. "
        f"Compared: {measured_on}; "
        + ("the division winners " + _join([p["solver"]["entry"] for p in sm["winner_points"]
                                             if p["solver"]["entry"] not in sm["extras"]])
           + (f", plus {_join(sm['extras'])}" if sm["extras"] else "") + ", each the "
           "SMT-COMP 2026 submission, measured here on "
           f"{_join(sorted({p['started'][:10] for p in sm['winner_points']}))} in a separate session, "
           f"{_join(sorted({str(p['machine']['slots_held']) for p in sm['winner_points']}))} runs at once, "
           "with the same files, wall-time, and memory limits" + check_clause
           + "; in the collapsed indicative-rank table, " if sm else "")
        + "every other solver from the "
        "official SMT-COMP 2026 results on the competition's hardware and limits (indicative: their times "
        "are not comparable with ours)."
        + (" `sat` models were not checked by Dolmen in this run." if "models-unchecked" in point["flags"]
           else "")
        + " Data point of "
        f"{point['started'][:10]}" + (f", flagged {', '.join(sorted(HOLLOW_FLAGS & set(point['flags'])))}"
                                      if HOLLOW_FLAGS & set(point["flags"]) else "") + "."
        + "".join(f" {p['scope']} comes from the later data point of {p['started'][:10]}: commit "
                  f"`{p['solver']['commit'][:12]}`, `{'`, `'.join(p['solver']['features'])}` build, run as "
                  f"`axiom-smt {' '.join(p['solver']['arguments']).replace('{input}', 'FILE')}`, with "
                  f"{_join(p.get('same_session', []))} in the same session, {p['machine']['slots_held']} runs "
                  "at once, each solver binary started by BenchExec with no wrapper inside the measured "
                  "time." for p in scoped)
    )
    return "\n".join(lines) + "\n", "\n".join(details) + "\n"


def _resolve_label_ys(anchors: list[float], min_gap: float, y_min: float, y_max: float) -> list[float]:
    """Spread vertical label positions deterministically to avoid overlap while staying close to anchors."""
    n = len(anchors)
    if n == 0:
        return []
    if n == 1:
        return [max(y_min, min(y_max, anchors[0]))]
    gap = min(min_gap, (y_max - y_min) / (n - 1))
    ys = [max(y_min, min(y_max, a)) for a in anchors]
    for _ in range(80):
        changed = False
        for i in range(1, n):
            if ys[i] - ys[i - 1] < gap - 1e-6:
                mid = (ys[i] + ys[i - 1]) / 2.0
                ys[i - 1] = mid - gap / 2.0
                ys[i] = mid + gap / 2.0
                changed = True
        if ys[0] < y_min:
            ys[0] = y_min
            for i in range(1, n):
                if ys[i] - ys[i - 1] < gap:
                    ys[i] = ys[i - 1] + gap
            changed = True
        if ys[-1] > y_max:
            ys[-1] = y_max
            for i in range(n - 2, -1, -1):
                if ys[i + 1] - ys[i] < gap:
                    ys[i] = ys[i + 1] - gap
            changed = True
        if not changed:
            break
    return ys


def _divisions_svg(
    theme: str,
    point: dict,
    table: dict,
    sm: dict | None,
    prev_point: dict | None = None,
    prev_sm: dict | None = None,
    prev_table: dict | None = None,
) -> str:
    """Horizontal bar + previous-commit marker chart of every division sorted by % of 2026 winner."""
    colors = THEMES[theme]
    rows = sm["rows"] if sm else sorted(table["rows"], key=lambda r: (-(r["share"] or 0), r["division"]))
    prev_rows = (prev_sm["rows"] if prev_sm else prev_table["rows"]) if prev_point is not None else []
    prev_by_div = {r["division"]: r["share"] for r in prev_rows}
    has_prev = bool(prev_by_div and prev_point is not None)
    latest_date = point["started"][:10]
    prev_date = prev_point["started"][:10] if has_prev else None

    width = 820
    left = 208
    plot_w = 376  # 0% to 100% -> x in [208, 584]
    overflow_x = left + plot_w + 22  # x = 606 for >100% capped bar end
    label_x = overflow_x + 12  # x = 618..810 (192px for right-side labels)
    top = 64
    row_h = 26
    bar_h = 12
    plot_h = len(rows) * row_h
    bottom = 68
    height = top + plot_h + bottom

    def x_for(share: float) -> float:
        clamped = max(0.0, min(share, 1.0))
        return left + plot_w * clamped

    title = "axiom-smt vs. SMT-COMP 2026 Division Winners" if sm else "axiom-smt Share of Best per Division"
    subtitle = (f"Single Query 24 s view, measured on the same machine · {latest_date}"
                + (f" vs. {prev_date}" if prev_date else ""))
    out = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {width} {height}" width="{width}" '
        f'height="{height}" font-family="DejaVu Sans, Arial, Helvetica, sans-serif" font-size="11.5" '
        'role="img" aria-labelledby="t">',
        f'<title id="t">{html.escape(title)}</title>',
        f'<rect width="{width}" height="{height}" fill="{colors["bg"]}" rx="6"/>',
        f'<text x="20" y="27" fill="{colors["text"]}" font-size="15" font-weight="bold">{html.escape(title)}</text>',
        f'<text x="20" y="45" fill="{colors["muted"]}" font-size="11.5">{html.escape(subtitle)}</text>',
    ]

    # Alternating subtle row backgrounds for easy horizontal scanning.
    for idx in range(len(rows)):
        ry = top + idx * row_h
        if idx % 2 == 1:
            out.append(f'<rect x="12" y="{ry:.1f}" width="{width - 24}" height="{row_h}" '
                       f'fill="{colors["zebra"]}" rx="3"/>')

    # Vertical gridlines (0%, 25%, 50%, 75%, 100%).
    for tick in (0, 25, 50, 75, 100):
        tx = x_for(tick / 100.0)
        is_100 = tick == 100
        stroke = colors["ref100"] if is_100 else colors["grid"]
        dash = ' stroke-dasharray="4,3"' if is_100 else ""
        sw = "1.4" if is_100 else "1"
        out.append(f'<line x1="{tx:.1f}" y1="{top - 4}" x2="{tx:.1f}" y2="{top + plot_h + 4}" '
                   f'stroke="{stroke}" stroke-width="{sw}"{dash}/>')
        tick_label = "100% (winner)" if is_100 and sm else f"{tick}%"
        anchor = "middle"
        out.append(f'<text x="{tx:.1f}" y="{top + plot_h + 20}" text-anchor="{anchor}" '
                   f'fill="{colors["text"] if is_100 else colors["muted"]}" '
                   f'font-weight="{"bold" if is_100 else "normal"}" font-size="11">{tick_label}</text>')

    on_par = 0.95
    for idx, row in enumerate(rows):
        ry = top + idx * row_h
        cy = ry + row_h / 2.0
        by = cy - bar_h / 2.0
        share = row["share"] if row["share"] is not None else 0.0
        prev_share = prev_by_div.get(row["division"])
        is_par = share >= on_par
        solid = colors["par"] if is_par else colors["partial"]
        soft = colors["par_soft"] if is_par else colors["partial_soft"]

        # Division name on the left.
        out.append(f'<text x="{left - 12}" y="{cy + 4:.1f}" text-anchor="end" '
                   f'fill="{colors["text"]}" font-size="11.5">{html.escape(row["division"])}</text>')

        # Subtle background track from 0% to 100%.
        out.append(f'<rect x="{left:.1f}" y="{by:.1f}" width="{plot_w:.1f}" height="{bar_h}" '
                   f'fill="{colors["track"]}" rx="3"/>')

        # Main bar (with overflow cap + diagonal break if share > 1.0).
        if share > 1.0:
            bar_end = overflow_x
            # Pointed chevron bar extending past 100%.
            pts = (f"{left:.1f},{by:.1f} {bar_end - 6:.1f},{by:.1f} {bar_end:.1f},{cy:.1f} "
                   f"{bar_end - 6:.1f},{by + bar_h:.1f} {left:.1f},{by + bar_h:.1f}")
            out.append(f'<polygon points="{pts}" fill="{solid}"/>')
            # Diagonal break lines near the overflow boundary to denote axis cap.
            bx = left + plot_w + 6
            out.append(f'<line x1="{bx - 2:.1f}" y1="{by + bar_h + 1:.1f}" x2="{bx + 3:.1f}" y2="{by - 1:.1f}" '
                       f'stroke="{colors["bg"]}" stroke-width="2.4"/>')
            out.append(f'<line x1="{bx + 3:.1f}" y1="{by + bar_h + 1:.1f}" x2="{bx + 8:.1f}" y2="{by - 1:.1f}" '
                       f'stroke="{colors["bg"]}" stroke-width="2.4"/>')
        elif share > 0.0:
            curr_x = x_for(share)
            if has_prev and prev_share is not None and not (is_par and round((share - prev_share) * 100) <= 0):
                # Consistent grammar: soft tint = previous baseline, vivid solid = new gain.
                base_share = min(share, max(0.0, prev_share))
                base_x = x_for(base_share)
                if share > prev_share:
                    out.append(f'<rect x="{left:.1f}" y="{by:.1f}" width="{max(1.5, curr_x - left):.1f}" '
                               f'height="{bar_h}" fill="{solid}" rx="3"/>')
                    if base_x - left > 2.0:
                        out.append(f'<rect x="{left:.1f}" y="{by:.1f}" width="{base_x - left:.1f}" '
                                   f'height="{bar_h}" fill="{soft}" rx="3"/>')
                        if base_x - left > 5.0:
                            out.append(f'<rect x="{base_x - 3:.1f}" y="{by:.1f}" width="3" height="{bar_h}" '
                                       f'fill="{soft}"/>')
                else:
                    out.append(f'<rect x="{left:.1f}" y="{by:.1f}" width="{max(1.5, curr_x - left):.1f}" '
                               f'height="{bar_h}" fill="{soft}" rx="3"/>')
            else:
                out.append(f'<rect x="{left:.1f}" y="{by:.1f}" width="{max(1.5, curr_x - left):.1f}" '
                           f'height="{bar_h}" fill="{solid}" rx="3"/>')

        # Previous-commit hollow marker dot (skip on >100% capped bar when previous was also >100%).
        if has_prev and prev_share is not None and not (share > 1.0 and prev_share > 1.0):
            px = x_for(prev_share)
            if prev_share > share and share <= 1.0:
                out.append(f'<line x1="{x_for(share):.1f}" y1="{cy:.1f}" x2="{px:.1f}" y2="{cy:.1f}" '
                           f'stroke="{colors["loss"]}" stroke-width="1.5"/>')
            out.append(f'<circle cx="{px:.1f}" cy="{cy:.1f}" r="3.6" fill="{colors["bg"]}" '
                       f'stroke="{colors["text"]}" stroke-width="1.6"/>')

        # Right-side numeric + delta/status label.
        pct_str = pct(share)
        if share > 1.0:
            census = row.get("census")
            if census:
                extra = {"beats": " (beats winner, all files)", "ties": " (ties on all files)",
                         "trails": " (trails on all files)"}.get(census["outcome"], " (higher, unconfirmed)")
            else:
                extra = " (beats winner)" if sm and row["claim"]["eligible"] else " (higher estimate)"
            out.append(f'<text x="{label_x:.1f}" y="{cy + 4:.1f}" fill="{solid}" font-weight="bold" '
                       f'font-size="11.5">{html.escape(pct_str + extra)}</text>')
        else:
            delta_str = ""
            delta_color = colors["muted"]
            if has_prev and prev_share is not None:
                d_int = round((share - prev_share) * 100)
                if d_int > 0:
                    delta_str = f" (+{d_int} pp)"
                    delta_color = colors["gain"]
                elif d_int < 0:
                    delta_str = f" (−{abs(d_int)} pp)"
                    delta_color = colors["loss"]
                elif sm and row.get("outcome", "").startswith("ties"):
                    delta_str = " (tied pts)"
            elif sm and row.get("outcome", "").startswith("ties"):
                delta_str = " (tied pts)"
            out.append(
                f'<text x="{label_x:.1f}" y="{cy + 4:.1f}" font-size="11.5">'
                f'<tspan fill="{colors["text"]}" font-weight="bold">{html.escape(pct_str)}</tspan>'
                + (f'<tspan dx="3" fill="{delta_color}">{html.escape(delta_str.lstrip())}</tspan>' if delta_str else "")
                + "</text>"
            )

    # Bottom legend.
    ly = height - 18
    lx = 20
    out.append(f'<rect x="{lx}" y="{ly - 9}" width="12" height="9" fill="{colors["par"]}" rx="2"/>')
    out.append(f'<text x="{lx + 17}" y="{ly}" fill="{colors["muted"]}" font-size="11">≥ 95% of winner</text>')
    lx += 136
    out.append(f'<rect x="{lx}" y="{ly - 9}" width="12" height="9" fill="{colors["partial"]}" rx="2"/>')
    out.append(f'<text x="{lx + 17}" y="{ly}" fill="{colors["muted"]}" font-size="11">&lt; 95% of winner</text>')
    if has_prev:
        lx += 136
        out.append(f'<circle cx="{lx + 4}" cy="{ly - 4}" r="3.6" fill="{colors["bg"]}" '
                   f'stroke="{colors["text"]}" stroke-width="1.6"/>')
        out.append(f'<text x="{lx + 14}" y="{ly}" fill="{colors["muted"]}" font-size="11">'
                   f'Previous run ({prev_date})</text>')
        lx += 186
        out.append(f'<rect x="{lx}" y="{ly - 9}" width="10" height="9" fill="{colors["partial_soft"]}" rx="1"/>')
        out.append(f'<rect x="{lx + 10}" y="{ly - 9}" width="12" height="9" fill="{colors["partial"]}" rx="1"/>')
        out.append(f'<text x="{lx + 27}" y="{ly}" fill="{colors["muted"]}" font-size="11">'
                   f'Baseline → gain ({latest_date})</text>')
    out.append("</svg>")
    return "\n".join(out) + "\n"


def _share_svg(theme: str, marks: list[dict], baselines: list[dict] | None = None) -> str:
    """Hill-climb time-series chart: bold All divisions curve + 5 theory-family curves."""
    colors = THEMES[theme]
    same = any(m.get("same_machine") for m in marks)
    base_list = baselines if (same and baselines) else []
    width = 860 if base_list else 820
    left = 56
    right = 286 if base_list else 248  # Plenty of room for collision-free right-edge labels
    top = 62
    bottom = 120 if same else 78
    height = 410 if same else 330
    plot_w = width - left - right
    plot_h = height - top - bottom
    dates = sorted({m["date"] for m in marks})

    max_share = max((m["share"] for m in marks), default=1.0)
    y_max = max(1.0, math.ceil(max_share * 4.0) / 4.0)
    tick_pcts = list(range(0, round(y_max * 100) + 1, 25))

    pad_left = 36.0 if len(dates) <= 3 else 18.0
    pad_right = 14.0

    def x(date: str) -> float:
        if len(dates) == 1:
            return left + plot_w / 2.0
        span = plot_w - pad_left - pad_right
        return left + pad_left + span * dates.index(date) / (len(dates) - 1)

    def y(share: float) -> float:
        clamped = max(0.0, min(share, y_max))
        return top + plot_h * (1.0 - clamped / y_max)

    title = "Progress Over Measured Commits"
    subtitle = ("Share of SMT-COMP 2026 division winners' points summed (measured on the same machine)"
                if same else "Share of best compared solver per measured commit")
    out = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {width} {height}" width="{width}" '
        f'height="{height}" font-family="DejaVu Sans, Arial, Helvetica, sans-serif" font-size="11.5" '
        'role="img" aria-labelledby="t">',
        f'<title id="t">{html.escape(title)}</title>',
        f'<rect width="{width}" height="{height}" fill="{colors["bg"]}" rx="6"/>',
        f'<text x="20" y="27" fill="{colors["text"]}" font-size="15" font-weight="bold">{html.escape(title)}</text>',
        f'<text x="20" y="45" fill="{colors["muted"]}" font-size="11.5">{html.escape(subtitle)}</text>',
    ]

    # Horizontal gridlines + 100% dashed reference line.
    for tick in tick_pcts:
        ty = y(tick / 100.0)
        is_100 = tick == 100
        stroke = colors["ref100"] if is_100 else colors["grid"]
        dash = ' stroke-dasharray="5,4"' if is_100 else ""
        sw = "1.3" if is_100 else "1"
        out.append(f'<line x1="{left}" y1="{ty:.1f}" x2="{left + plot_w}" y2="{ty:.1f}" '
                   f'stroke="{stroke}" stroke-width="{sw}"{dash}/>')
        out.append(f'<text x="{left - 8}" y="{ty + 4:.1f}" text-anchor="end" '
                   f'fill="{colors["text"] if is_100 else colors["muted"]}" '
                   f'font-weight="{"bold" if is_100 else "normal"}" font-size="11">{tick}%</text>')

    # Vertical date guides + x-axis date ticks.
    for date in dates:
        dx = x(date)
        out.append(f'<line x1="{dx:.1f}" y1="{top}" x2="{dx:.1f}" y2="{top + plot_h}" '
                   f'stroke="{colors["grid"]}" stroke-opacity="0.5" stroke-width="1"/>')
        out.append(f'<text x="{dx:.1f}" y="{top + plot_h + 20}" text-anchor="middle" '
                   f'fill="{colors["muted"]}" font-size="11">{date}</text>')

    # Determine active series order (draw secondary families first, bold All divisions last on top).
    present = {m["series"] for m in marks}
    if same:
        series_defs: list[tuple[str, str, bool]] = [
            (key, label, False) for key, label, _, _ in THEORY_FAMILIES if key in present
        ]
        if "other" in present:
            series_defs.append(("other", "Other", False))
        if "all" in present:
            series_defs.append(("all", "All divisions", True))
    else:
        series_defs = [("first", "QF_Equality", False), ("all", "All divisions", True)]
        series_defs = [item for item in series_defs if item[0] in present]

    # Collect right-edge endpoints for collision-free labeling.
    right_labels = []
    for b_idx, b in enumerate(base_list):
        by = y(b["share"])
        b_color = colors.get(f"baseline_{b_idx}", colors["muted"])
        out.append(
            f'<line x1="{left}" y1="{by:.1f}" x2="{left + plot_w}" y2="{by:.1f}" '
            f'stroke="{b_color}" stroke-width="1.35" stroke-dasharray="4,3" stroke-opacity="0.85"/>'
        )
        right_labels.append({
            "series": f"baseline_{b_idx}",
            "raw_y": by,
            "end_x": left + plot_w,
            "text": f"{b['label']} (here) {pct(b['share'])} ({fmt(b['total'])})",
            "color": b_color,
            "is_primary": False,
        })
    for series, label, is_primary in series_defs:
        pts = [m for m in marks if m["series"] == series]
        if not pts:
            continue
        color = colors.get(series, colors["muted"])
        sw = "3.2" if is_primary else "1.9"
        radius = "5.2" if is_primary else "3.8"
        opacity = "1" if is_primary else "0.9"
        if len(pts) > 1:
            path = " ".join(f"{x(m['date']):.1f},{y(m['share']):.1f}" for m in pts)
            out.append(f'<polyline points="{path}" fill="none" stroke="{color}" '
                       f'stroke-width="{sw}" stroke-opacity="{opacity}" stroke-linejoin="round" '
                       'stroke-linecap="round"/>')
        for idx, m in enumerate(pts):
            cx, cy = x(m["date"]), y(m["share"])
            fill = colors["bg"] if m["hollow"] else color
            out.append(f'<circle cx="{cx:.1f}" cy="{cy:.1f}" r="{radius}" fill="{fill}" '
                       f'stroke="{color}" stroke-width="2"/>')
            # Direct value labels on earlier All divisions points (latest point is labeled boldly at right edge).
            if is_primary and len(pts) > 1 and idx < len(pts) - 1 and (len(pts) <= 6 or idx == 0):
                pts_val = m.get("points")
                badge = f"{pct(m['share'])} ({fmt(pts_val)})" if pts_val is not None else pct(m["share"])
                if idx == 0:
                    # Place cleanly to the right-below of the starting dot in open space.
                    lx_badge, ly_badge, anchor_badge = cx + 10.0, cy + 25.0, "start"
                elif base_list:
                    # Place cleanly below the All divisions curve in open space.
                    lx_badge, ly_badge, anchor_badge = cx, cy + 23.0, "middle"
                else:
                    lx_badge, ly_badge, anchor_badge = cx, cy - 12.0, "middle"
                out.append(
                    f'<text x="{lx_badge:.1f}" y="{ly_badge:.1f}" text-anchor="{anchor_badge}" '
                    f'fill="{color}" font-weight="bold" font-size="11" '
                    f'stroke="{colors["bg"]}" stroke-width="3.5" paint-order="stroke">'
                    f'{html.escape(badge)}</text>'
                )
        last = pts[-1]
        last_share = pct(last["share"])
        if is_primary and last.get("points") is not None:
            right_text = f"{label} {last_share} ({fmt(last['points'])})"
        else:
            right_text = f"{label} {last_share}"
        right_labels.append({
            "series": series,
            "raw_y": y(last["share"]),
            "end_x": x(last["date"]),
            "text": right_text,
            "color": color,
            "is_primary": is_primary,
        })

    # Place right-edge labels with deterministic vertical collision avoidance.
    right_labels.sort(key=lambda item: (item["raw_y"], not item["is_primary"], item["series"]))
    placed_ys = _resolve_label_ys(
        [item["raw_y"] for item in right_labels],
        min_gap=16.5 if base_list else 18.0,
        y_min=top + 6.0,
        y_max=top + plot_h - 2.0,
    )
    label_x = left + plot_w + 16
    for item, py in zip(right_labels, placed_ys):
        if abs(py - item["raw_y"]) > 1.5 or item["end_x"] < left + plot_w - 2.0:
            mid_x = left + plot_w + 5
            out.append(
                f'<polyline points="{item["end_x"] + 6:.1f},{item["raw_y"]:.1f} '
                f'{mid_x:.1f},{item["raw_y"]:.1f} {label_x - 4:.1f},{py:.1f}" '
                f'fill="none" stroke="{item["color"]}" stroke-opacity="0.45" stroke-width="1"/>'
            )
        weight = "bold" if item["is_primary"] else "normal"
        out.append(
            f'<text x="{label_x:.1f}" y="{py + 4:.1f}" fill="{item["color"]}" '
            f'font-weight="{weight}" font-size="11.5">{html.escape(item["text"])}</text>'
        )

    # Bottom legend explaining the series cleanly with zero clipping.
    if same:
        desc_by_key = {key: f"{label}: {desc}" for key, label, _, desc in THEORY_FAMILIES}
        legend_lines: list[list[tuple[int, str, str]]] = []
        row1 = [(20, "all", "All divisions (bold): total over 2026 division winners (measured here)")]
        if "eq_dt" in present:
            row1.append((435, "eq_dt", desc_by_key["eq_dt"]))
        legend_lines.append(row1)
        row2 = []
        if "strings" in present:
            row2.append((20, "strings", desc_by_key["strings"]))
        if "bv_fp" in present:
            row2.append((205 if row2 else 20, "bv_fp", desc_by_key["bv_fp"]))
        if row2:
            legend_lines.append(row2)
        if "lin_arith" in present:
            legend_lines.append([(20, "lin_arith", desc_by_key["lin_arith"])])
        if "nl_quant" in present:
            legend_lines.append([(20, "nl_quant",
                                  "Nonlinear & Quantified: QF_NonLinear{Real,Int}Arith, QF_Equality+NonLinearArith, "
                                  "Arith, Equality+{Linear,NonLinear,Machine}Arith")])
        base_y = top + plot_h + 44
        for row_idx, items in enumerate(legend_lines):
            ly = base_y + row_idx * 17
            for lx, key, desc in items:
                color = colors.get(key, colors["muted"])
                if key == "all":
                    out.append(f'<line x1="{lx}" y1="{ly - 4}" x2="{lx + 14}" y2="{ly - 4}" '
                               f'stroke="{color}" stroke-width="3.2" stroke-linecap="round"/>')
                else:
                    out.append(f'<circle cx="{lx + 7}" cy="{ly - 4}" r="3.6" fill="{color}"/>')
                out.append(f'<text x="{lx + 20}" y="{ly}" fill="{colors["muted"]}" font-size="10.2">'
                           f'{html.escape(desc)}</text>')
    else:
        legend = [
            ("first", "QF_Equality, against the best compared solver"),
            ("all", "All divisions, against the best single solver (indicative)"),
        ]
        for row_idx, (series, desc) in enumerate(legend):
            ly = top + plot_h + 44 + 18 * row_idx
            color = colors[series]
            out.append(f'<circle cx="{left + 5}" cy="{ly - 4}" r="4.5" fill="{color}"/>')
            out.append(f'<text x="{left + 16}" y="{ly}" fill="{colors["text"]}" font-size="11">'
                       f'{html.escape(desc)}</text>')

    out.append("</svg>")
    return "\n".join(out) + "\n"


def chart_marks(inputs: Inputs) -> list[dict]:
    marks = []
    known_divisions = {d for _, _, divs, _ in THEORY_FAMILIES for d in divs}
    for point, rows in sorted(inputs.points, key=lambda item: item[0]["started"]):
        if point["kind"] != "axiom" or point.get("scope"):
            continue
        table = division_table(inputs, point, rows)
        sm = same_machine(inputs, point, rows, table)
        hollow = point["id"] in inputs.corrections or bool(HOLLOW_FLAGS & set(point["flags"]))
        _, winner_drift = checked_winner(inputs, point)
        date = point["started"][:10]
        if sm:
            by_div = {r["division"]: r for r in sm["rows"]}
            same_session = set(point.get("same_session", []))
            for key, _, divs, _ in THEORY_FAMILIES:
                present_divs = [by_div[d] for d in divs if d in by_div]
                if not present_divs:
                    continue
                winners_sum = sum(r["winner"].points for r in present_divs)
                if winners_sum <= 0:
                    continue
                ours_sum = sum(r["axiom"].points for r in present_divs)
                pure_same_session = all(r["division"] == "QF_Equality" and r["winner"].entry in same_session
                                        for r in present_divs)
                marks.append({
                    "date": date,
                    "series": key,
                    "share": ours_sum / winners_sum,
                    "points": ours_sum,
                    "hollow": hollow or (winner_drift and not pure_same_session),
                    "same_machine": True,
                })
            other_divs = [r for d, r in by_div.items() if d not in known_divisions]
            if other_divs:
                winners_sum = sum(r["winner"].points for r in other_divs)
                if winners_sum > 0:
                    ours_sum = sum(r["axiom"].points for r in other_divs)
                    marks.append({
                        "date": date,
                        "series": "other",
                        "share": ours_sum / winners_sum,
                        "points": ours_sum,
                        "hollow": hollow or winner_drift,
                        "same_machine": True,
                    })
            share = sm["total"] / sm["winners_total"] if sm["winners_total"] > 0 else 0.0
            marks.append({
                "date": date,
                "series": "all",
                "share": share,
                "points": sm["total"],
                "hollow": hollow or winner_drift,
                "same_machine": True,
            })
        else:
            qfe = next(r for r in table["rows"] if r["division"] == "QF_Equality")
            marks.append({"date": date, "series": "first", "share": qfe["share"] or 0.0,
                          "points": qfe["axiom"].points, "hollow": hollow, "same_machine": False})
            best = table["best_single"]
            share = table["total"] / best[1] if best and best[1] > 0 else 0.0
            marks.append({"date": date, "series": "all", "share": share,
                          "points": table["total"], "hollow": hollow or winner_drift, "same_machine": False})
    return marks


def measured_rows(inputs: Inputs, point: dict, rows: list[dict], solver: str) -> list[dict]:
    """Return a compared solver's scored rows: same-session rows in QF_Equality, reference rows elsewhere."""
    reference = [r for r in references_for(inputs, point) if r["solver"] == solver]
    if solver not in point.get("same_session", []):
        return reference
    return [r for r in reference if r["division"] != "QF_Equality"] + \
        [r for r in rows if r["solver"] == solver and r["division"] == "QF_Equality"]


def support(inputs: Inputs, point: dict, rows: list[dict], table: dict, sm: dict | None = None) -> dict:
    """Return per-logic support rows grouped by division, with status words from the Headline Set.

    With the same-machine view, the best compared solver of a logic is the measured entrant that entered it in 2026
    and decides the most files (the division winner on a tie); no official row enters."""
    on_par = inputs.headline["support"]["on_par"]
    ours = metrics.logic_outcomes(rows, metrics.AXIOM)
    best: dict[tuple[str, str], tuple[int, str, str]] = {}
    if sm:
        for solver, solver_rows in sorted(sm["measured_rows"].items()):
            for key, counts in metrics.logic_outcomes(solver_rows, solver).items():
                decided = counts["sat"] + counts["unsat"]
                if (solver, *key) in sm["entered"] and (key not in best or decided > best[key][0] or (
                        decided == best[key][0] and inputs.winners.get(key[0]) == solver)):
                    best[key] = (decided, solver, metrics.LOCAL)
    chosen = set(metrics.representatives(inputs.bridge).values())
    measured_families = {metrics.family(s) for s in table["measured_solvers"]}
    official_logics = {(r["division"], r["logic"], metrics.family(r["solver"])) for r in inputs.logic_bridge}
    for r in inputs.logic_bridge if not sm else []:
        if r["solver"] not in chosen or metrics.family(r["solver"]) in measured_families:
            continue
        key = (r["division"], r["logic"])
        if key not in best or int(r["decided_24s"]) > best[key][0]:
            best[key] = (int(r["decided_24s"]), r["solver"], metrics.OFFICIAL)
    for solver in table["measured_solvers"] if not sm else []:
        for key, counts in metrics.logic_outcomes(measured_rows(inputs, point, rows, solver), solver).items():
            if (*key, metrics.family(solver)) in official_logics:
                decided = counts["sat"] + counts["unsat"]
                if key not in best or decided >= best[key][0]:
                    best[key] = (decided, solver, metrics.LOCAL)
    groups: dict[str, list[dict]] = {}
    for division, logics in sorted(inputs.sizes.items()):
        for logic in sorted(logics):
            counts = ours.get((division, logic))
            if counts is None:
                continue
            decided = counts["sat"] + counts["unsat"]
            top = best.get((division, logic))
            ends = {r["end"] for r in rows if r["solver"] == metrics.AXIOM and r["logic"] == logic and r["rep"] == 1}
            if ends == {"unsupported"}:
                status = "refused"
            elif decided == 0:
                status = "none yet"
            elif top is None or decided >= on_par * top[0]:
                status = "on par"
            else:
                status = "partial"
            groups.setdefault(division, []).append({
                "logic": logic, "counts": counts, "decided": decided, "best": top, "status": status,
                "full": counts["files"] == logics[logic] and decided == logics[logic]
                and not counts["counted_against"]})
    division_status = {}
    for row in sm["rows"] if sm else table["rows"]:
        logics = groups.get(row["division"], [])
        if all(item["status"] == "none yet" for item in logics):
            division_status[row["division"]] = "none yet"
        elif row["share"] is not None and row["share"] >= on_par:
            division_status[row["division"]] = "on par"
        else:
            division_status[row["division"]] = "partial"
    return {"groups": groups, "division_status": division_status}


def _join(items: list[str]) -> str:
    if len(items) <= 1:
        return items[0] if items else ""
    if len(items) == 2:
        return f"{items[0]} and {items[1]}"
    return ", ".join(items[:-1]) + ", and " + items[-1]


def _logics(n: int, more: bool = False) -> str:
    return f"{n}{' more' if more else ''} logic{'' if n == 1 else 's'}"


def _compared_words(table: dict, sm: dict | None) -> str:
    if sm:
        extras = f", plus {_join(sm['extras'])}" if sm["extras"] else ""
        return f"the best SMT-COMP 2026 entrant {metrics.LOCAL} (each division's winner{extras})"
    return (f"the best compared solver ({_join(table['measured_solvers'])} {metrics.LOCAL}, the others "
            f"{metrics.OFFICIAL})")


def render_intro(data: dict, table: dict, sm: dict | None = None) -> tuple[str, str]:
    """Return the intro's `full_logics` clause (empty when no logic is decided in full) and `scope` clause."""
    logics = [item for items in data["groups"].values() for item in items]
    full = sorted(item["logic"] for item in logics if item["full"])
    rest = [item for item in logics if not item["full"]]

    def count(word: str) -> int:
        return sum(item["status"] == word for item in rest)
    clause = f"it decides every {_join(full)} file; " if full else ""
    scope = (f"against {_compared_words(table, sm)} it is on par in {_logics(count('on par'), bool(full))} and "
             f"partial in {_logics(count('partial'))}, and it decides no file yet in {_logics(count('none yet'))}")
    if count("refused"):
        scope += f"; it refuses {_logics(count('refused'))}"
    return clause, scope


def _probe_cell(inputs: Inputs, track: str, logic: str) -> str:
    row = inputs.probe.get((track, logic))
    if row is None:
        return "-"
    if row["entered"] != "yes":
        return "no"
    evidence = {"ModelValidation": "models_valid", "UnsatCore": "cores_valid"}.get(track, "decided")
    return "yes" if int(row[evidence]) > 0 else "untested"


def render_support(inputs: Inputs, point: dict, data: dict, table: dict, sm: dict | None = None) -> str:
    on_par = inputs.headline["support"]["on_par"]
    if sm:
        best_words = (f"the SMT-COMP 2026 entrant {metrics.LOCAL} that decides the most files in that logic among "
                      "those that entered it in 2026: each division's winner"
                      + (f", plus {_join(sm['extras'])}" if sm["extras"] else ""))
    else:
        best_words = (f"{_join(table['measured_solvers'])} ({metrics.LOCAL}) or an official entry "
                      f"({metrics.OFFICIAL})")
    lines = [
        "Columns: files run; answers decided by axiom-smt (sat / unsat) and by the best compared solver on the same "
        "files within 24 seconds; files axiom-smt did not decide (unknown, timeout, memout, crash, or error; the data "
        f"point rows give each cause); and a status. `on par`: at least {on_par:.0%} of the best compared solver's "
        "decided files; `partial`: some files decided, below that; `none yet`: no file decided; `refused`: axiom-smt "
        f"declares the logic unsupported. A division is on par when its share of "
        f"{'winner' if sm else 'best'} is at least {on_par:.0%}. The "
        f"best compared solver is {best_words}. Models, unsat cores, and push/pop come from the SMT-COMP 2026 entry "
        "check in "
        f"`{PROBE.as_posix()}`: `yes`, it validated at least one model, unsat core, or incremental answer in that "
        "logic; `untested`, the logic is accepted but nothing was validated; `no`, not supported; `-`, that track "
        "has no such logic. `yes` does not mean every file is decided.", ""]
    for division in (row["division"] for row in (sm["rows"] if sm else table["rows"])):
        items = data["groups"].get(division, [])
        opened = " open" if division == "QF_Equality" else ""
        lines += [f"<details{opened}>",
                  f"<summary><b>{division}</b> ({_logics(len(items))}): {data['division_status'][division]}</summary>",
                  "", "| Logic | Files run | axiom-smt sat / unsat | Best compared | Not decided | "
                  + " | ".join(label for _, label in PROBE_TRACKS) + " | Status |",
                  "| --- | ---: | ---: | --- | ---: | " + "--- | " * len(PROBE_TRACKS) + "--- |"]
        for item in items:
            counts, top = item["counts"], item["best"]
            source = metrics.LOCAL if top and top[2] == metrics.LOCAL else "official, indicative"
            best_cell = f"{top[0]:,} ({top[1]}, {source})" if top else "none entered"
            status = item["status"]
            if counts["counted_against"]:
                status += f" ([{metrics.WRONG_LABEL}](bench/wrong-answers.toml))"
            lines.append(f"| {item['logic']} | {counts['files']:,} | {counts['sat']:,} / {counts['unsat']:,} | "
                         f"{best_cell} | {counts['not_decided']:,} | "
                         + " | ".join(_probe_cell(inputs, track, item["logic"]) for track, _ in PROBE_TRACKS)
                         + f" | {status} |")
        lines += ["", "</details>"]
    return "\n".join(lines) + "\n"


def render_inventory(inputs: Inputs) -> str:
    """Render every committed point with stable Markdown table alignment."""
    cells = [["Data point", "Kind / scope", "Rows", "Flags / correction"]]
    for point, _ in sorted(inputs.points, key=lambda item: (item[0].get("started", ""), item[0]["id"])):
        identity = point["id"]
        scope = point.get("scope") or ", ".join(point.get("divisions", [])) or "full selection"
        flags = list(point["flags"])
        if identity in inputs.corrections:
            flags.append("correction recorded")
        cells.append([f"[{identity}](../bench/points/2026/{identity}.json)",
                      f"{point['kind']}: {scope}",
                      f"[{point['rows']['count']}](../bench/points/2026/{point['rows']['path']})",
                      ", ".join(flags) or "none"])
    cells = [[cell.replace("|", r"\|") for cell in row] for row in cells]
    widths = [max(3, *(len(row[i]) for row in cells)) for i in range(4)]
    def line(row):
        return "| " + " | ".join(cell.rjust(widths[i]) if i == 2 else cell.ljust(widths[i])
                                  for i, cell in enumerate(row)) + " |"
    divider = ["-" * width for width in widths]
    divider[2] = divider[2][:-1] + ":"
    return "\n" + "\n".join([line(cells[0]), line(divider), *[line(row) for row in cells[1:]]]) + "\n\n"


def render(root: Path) -> dict[Path, str]:
    """Return every generated file's full text, README included, from committed inputs only."""
    inputs = load_inputs(root)
    readme = (root / "README.md").read_text()
    latest = latest_axiom(inputs)
    if latest is None:
        regions = {name: "No data point yet.\n" for name in ("headline", "chart", "divisions", "support")}
        regions.update({"division_details": "", "full_logics": "", "scope": "no data point yet"})
        outputs = {}
    else:
        if not inputs.logic_bridge:
            raise RenderRefused("bench/official/2026/sq-24s-logics-on-sample.tsv is missing")
        for p, r in inputs.points:
            check_wrong_answers(p, r, inputs.wrong_answers)
        point, rows, scoped = compose(inputs, *latest)
        table = division_table(inputs, point, rows)
        sm = same_machine(inputs, point, rows, table)
        baselines = full_baselines(inputs, sm)
        prev = previous_axiom(inputs, latest[0])
        prev_point = prev[0] if prev else None
        prev_table = division_table(inputs, prev[0], prev[1]) if prev else None
        prev_sm = same_machine(inputs, prev[0], prev[1], prev_table) if prev and prev_table else None
        divisions, division_details = render_divisions(inputs, point, table, scoped, sm, prev_point, prev_sm, baselines)
        data = support(inputs, point, rows, table, sm)
        full_logics, scope = render_intro(data, table, sm)
        regions = {
            "headline": render_headline_same_machine(inputs, point, rows, sm, table, prev_point, prev_sm, baselines)
            if sm else render_headline(inputs, point, rows, table),
            "chart": render_chart(inputs, point, table, sm, prev_point, baselines),
            "divisions": divisions,
            "division_details": division_details,
            "support": render_support(inputs, point, data, table, sm),
            "full_logics": full_logics,
            "scope": scope,
        }
        marks = chart_marks(inputs)
        outputs = {root / "bench" / "chart" / f"share-{theme}.svg": _share_svg(theme, marks, baselines) for theme in THEMES}
        outputs.update({
            root / "bench" / "chart" / f"divisions-{theme}.svg":
                _divisions_svg(theme, point, table, sm, prev_point, prev_sm, prev_table)
            for theme in THEMES
        })
    found = set()

    def replace(match: re.Match) -> str:
        found.add(match[2])
        return match[1] + match[3] + regions[match[2]] + match[5] if match[2] in regions else match[0]
    text = REGION.sub(replace, readme)
    if set(regions) - found:
        raise RenderRefused(f"README lacks generated regions: {sorted(set(regions) - found)}")
    outputs[root / "README.md"] = text
    methods = root / "docs" / "benchmarks.md"
    if not methods.is_file():
        raise RenderRefused("docs/benchmarks.md is missing")
    found_inventory = False
    def inventory(match: re.Match) -> str:
        nonlocal found_inventory
        if match[2] != "data_points":
            return match[0]
        found_inventory = True
        return match[1] + match[3] + render_inventory(inputs) + match[5]
    outputs[methods] = REGION.sub(inventory, methods.read_text())
    if not found_inventory:
        raise RenderRefused("docs/benchmarks.md lacks generated:data_points")
    return outputs


def status_section(readme: str) -> str:
    start = readme.index("## Status")
    end = readme.index("\n## ", start + 1)
    return readme[start:end].strip() + "\n"


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=ROOT)
    parser.add_argument("--check", action="store_true", help="exit nonzero if any generated file differs")
    parser.add_argument("--preview", type=Path, help="also write the Status section and charts to this directory")
    args = parser.parse_args()
    try:
        outputs = render(args.root)
    except RenderRefused as error:
        print(f"refused: {error}", file=sys.stderr)
        raise SystemExit(2)
    stale = [path for path, text in outputs.items() if not path.exists() or path.read_text() != text]
    if args.check:
        for path in stale:
            print(f"stale: {path.relative_to(args.root)}", file=sys.stderr)
        raise SystemExit(1 if stale else 0)
    for path in stale:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(outputs[path])
    if args.preview:
        args.preview.mkdir(parents=True, exist_ok=True)
        section = status_section(outputs[args.root / "README.md"])
        (args.preview / "README-status.md").write_text(section.replace("bench/chart/", ""))
        for path, text in outputs.items():
            if path.suffix == ".svg":
                (args.preview / path.name).write_text(text)
    print(f"rendered {len(stale)} changed file(s)")


if __name__ == "__main__":
    main()
