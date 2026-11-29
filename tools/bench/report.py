"""Render the README's generated Status regions and the share-of-best chart from committed data points."""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import html
from pathlib import Path
import re
import sys

import headline_metrics as metrics


ROOT = Path(__file__).resolve().parents[2]
REGION = re.compile(r"(<!-- generated:(\w+) -->)(\n?)(.*?)(<!-- end:\2 -->)", re.S)
HOLLOW_FLAGS = {"drift", "comparison-void"}
PROBE = Path("tools") / "submission" / "participations-evidence.tsv"
PROBE_TRACKS = (("ModelValidation", "Models"), ("UnsatCore", "Unsat cores"), ("Incremental", "Push/pop"))
THEMES = {
    "light": {"bg": "#ffffff", "grid": "#e4e3df", "text": "#24292f", "muted": "#57606a",
              "first": "#1f6feb", "all": "#bf3989"},
    "dark": {"bg": "#0d1117", "grid": "#30363d", "text": "#e6edf3", "muted": "#8b949e",
             "first": "#58a6ff", "all": "#f778ba"},
}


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
    return Inputs(
        headline=metrics.load_toml(bench / "headline.toml"),
        points=metrics.load_points(points_dir) if points_dir.is_dir() else [],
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


def latest_axiom(inputs: Inputs) -> tuple[dict, list[dict]] | None:
    live = [(p, r) for p, r in inputs.points
            if p["kind"] == "axiom" and not p.get("scope") and p["id"] not in inputs.corrections]
    return max(live, key=lambda item: (item[0]["started"], item[0]["id"])) if live else None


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
            "per_division_best": sum(r["best"].points for r in table if r["best"]),
            "per_division_sources": {r["best"].source for r in table if r["best"]},
            "measured_solvers": sorted(measured)}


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
        result.append({"division": division, "axiom": axiom, "winner": winner, "best": best, "entries": entries,
                       "share": axiom.points / winner.points if winner.points > 0 else None,
                       "outcome": outcome, "cores": cores[winner.entry]})
    winning = {r["winner"].entry for r in result}
    result.sort(key=lambda r: (r["division"] != "QF_Equality", -(r["share"] or 0), r["division"]))
    paths = {p["solver"]["entry"]: p["rows"]["path"] for p, _ in winner_points}
    paths.update({p["solver"]["entry"]: p["rows"]["path"] for p, _ in inputs.points if p["id"] in point["compared_with"]})
    return {"rows": result, "total": table["total"], "winners_total": sum(r["winner"].points for r in result),
            "rows_paths": paths,
            "best_total": sum(r["best"].points for r in result), "cores": cores, "measured_rows": raw,
            "entered": entered, "extras": sorted(set(raw) - winning),
            "winner_points": sorted((p for p, _ in winner_points), key=lambda p: p["solver"]["entry"].lower())}


def _versus(row: dict, where: str) -> str:
    winner, division = row["winner"], row["division"]
    if row["outcome"] == "beats":
        return (f"scores above the {division} winner, {winner.entry}, with {fmt(row['axiom'].points)} points to "
                f"{fmt(winner.points)} ({where})")
    if row["outcome"] == "trails":
        return f"reaches {row['share']:.0%} of the {division} winner's points ({winner.entry}, {where})"
    tail = {"ties": "", "ties on points, ahead on wall time": " and ranks ahead of it on wall time",
            "ties on points, behind on wall time": " and ranks behind it on wall time"}[row["outcome"]]
    return f"ties the {division} winner, {winner.entry}, on points{tail} ({where})"


def _multi_core(sm: dict) -> str:
    wide = sorted({r["winner"].entry for r in sm["rows"] if r["cores"] != 1}, key=str.lower)
    if not wide:
        return ""
    widths = {sm["cores"][e] for e in wide}
    width = f"{widths.pop()} cores" if len(widths) == 1 else "more than one core"
    return f"{_join(wide)} ran with {width} per run; every other solver, axiom-smt included, ran on one"


def _winner_cell(sm: dict, row: dict) -> str:
    winner = row["winner"]
    cell = f"{winner.entry} {fmt(winner.points)}" + (f" ({row['cores']} cores)" if row["cores"] != 1 else "")
    if winner.errors:
        cell += f", [{metrics.WRONG_LABEL}](bench/points/2026/{sm['rows_paths'][winner.entry]})"
    return cell


def _source_word(sources: set[str]) -> str:
    if sources == {metrics.LOCAL}:
        return metrics.LOCAL
    if sources == {metrics.OFFICIAL}:
        return metrics.OFFICIAL
    return "mixed: measured here where noted, otherwise " + metrics.OFFICIAL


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


def render_headline_same_machine(inputs: Inputs, point: dict, rows: list[dict], sm: dict) -> str:
    """Headline from the same-machine view only: no official row feeds it."""
    qfe = next(r for r in sm["rows"] if r["division"] == "QF_Equality")
    where = metrics.LOCAL + (", same session" if qfe["winner"].entry in point.get("same_session", []) else "")
    parts = ["In our runs, scored the way SMT-COMP 2026 scores Best Overall (Single Query, 24-second view) on the "
             "SMT-COMP 2026 Single Query benchmarks, with each division's SMT-COMP 2026 winner run on our machine on "
             f"the same files and wall-time limit, axiom-smt {_versus(qfe, where)}; it did not enter SMT-COMP 2026."]
    qf_uf = _qf_uf_sentence(inputs, point, rows)
    if qf_uf:
        parts.append(qf_uf)
    _, winner_drift = checked_winner(inputs, point)
    if winner_drift:
        parts.append(f"Across all {len(sm['rows'])} divisions, sampled outside QF_Equality and QF_Datatypes, it "
                     f"scores an estimated {fmt(sm['total'])} points ({metrics.LOCAL}).")
        return " ".join(parts) + "\n"
    others = [r for r in sm["rows"] if r["division"] != "QF_Equality"]
    above = [f"{r['division']} ({r['winner'].entry})" for r in others if r["outcome"] == "beats"]
    level = [f"{r['division']} ({r['winner'].entry})" for r in others if r["outcome"].startswith("ties")]
    below = [r for r in others if r["outcome"] == "trails"]
    clauses = []
    if above:
        clauses.append(f"scores above the winner in {_join(above)}")
    if level:
        clauses.append(f"ties it on points in {_join(level)}")
    if below:
        clauses.append(f"trails it in {'the other ' if clauses else ''}{len(below)}")
    parts.append(("Of the other division" if len(others) == 1 else f"Of the other {len(others)} divisions")
                 + f", it {_join(clauses)} ({metrics.LOCAL}).")
    wide = _multi_core(sm)
    parts.append(f"Across all {len(sm['rows'])} divisions, sampled outside QF_Equality and QF_Datatypes, it scores an "
                 f"estimated {fmt(sm['total'])} points; the division winners score {fmt(sm['winners_total'])} together "
                 f"({metrics.LOCAL})." + (f" {wide[0].upper()}{wide[1:]}." if wide else ""))
    return " ".join(parts) + "\n"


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


def render_chart(inputs: Inputs, point: dict, table: dict, sm: dict | None = None) -> str:
    first = min(p["started"] for p, _ in inputs.points if p["kind"] == "axiom")[:10]
    qfe = next(r for r in table["rows"] if r["division"] == "QF_Equality")
    best = table["best_single"]
    head = ("<picture>\n"
            '  <source media="(prefers-color-scheme: dark)" srcset="bench/chart/share-dark.svg">\n'
            '  <img alt="Share of best per measured commit" src="bench/chart/share-light.svg">\n'
            "</picture>\n\n"
            f"One mark per measured commit; measurements begin on {first}. ")
    if sm:
        winner = next(r for r in sm["rows"] if r["division"] == "QF_Equality")["winner"]
        return head + (f"QF_Equality: axiom-smt's points over its 2026 winner's ({winner.entry}, {metrics.LOCAL}). "
                       f"All divisions: axiom-smt's total over the {len(sm['rows'])} division winners' points summed "
                       f"({metrics.LOCAL}).\n")
    return head + (f"QF_Equality: axiom-smt's points over the best compared solver's ({qfe['best'].entry}, "
                   f"{_source_word({qfe['best'].source})}). All divisions: axiom-smt's total ({metrics.LOCAL}) over the "
                   f"best single compared solver's ({best[0]}, {_source_word(best[2])}).\n")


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


def _measured_cell(row: dict, solver: str, link: str) -> str:
    entry = row["measured"].get(metrics.family(solver))
    if entry is None:
        return "not in its 2026 entry"
    if entry.errors:
        return f"{fmt(entry.points)}, [{metrics.WRONG_LABEL}]({link})"
    return fmt(entry.points)


def render_divisions(inputs: Inputs, point: dict, table: dict, scoped: list[dict], sm: dict | None = None) -> str:
    measured = table["measured_solvers"]
    reference_rows = next((p["rows"]["path"] for p, _ in inputs.points if p["id"] in point["compared_with"]), "")
    link = f"bench/points/2026/{reference_rows}"
    same = ["2026 winner (measured here)", "Share of winner", "Against the winner"] if sm else []
    head = ["Division", "Files run", "axiom-smt points", *same, *[f"{s} (measured here)" for s in measured],
            "Best compared solver" + (" (first score)" if sm else ""), "Source of best", "Share of best", "Rank"]
    lines = ["| " + " | ".join(head) + " |",
             "| " + " | ".join(["---", "---:", "---:", *(["---", "---:", "---"] if sm else []),
                                *["---:"] * len(measured), "---", "---", "---:", "---"]) + " |"]
    by_division = {r["division"]: r for r in table["rows"]}
    for division in (r["division"] for r in sm["rows"]) if sm else by_division:
        row = by_division[division]
        score = row["score"]
        best = row["best"]
        ours = fmt(score["points"]) + ("" if score["exact"] else " (estimate)")
        if score["errors"]:
            ours += f", [{metrics.WRONG_LABEL}](bench/wrong-answers.toml)"
        local = next(r for r in sm["rows"] if r["division"] == division) if sm else None
        lines.append("| " + " | ".join([
            row["division"], f"{score['files_run']:,} of {score['official_files']:,}", ours,
            *([_winner_cell(sm, local), fmt(local["share"]) if local["share"] is not None else "",
               local["outcome"]] if sm else []),
            *[_measured_cell(row, s, link) for s in measured],
            f"{best.entry} {fmt(best.points)}" if best else "none",
            best.source if best else "",
            fmt(row["share"]) if row["share"] is not None else "",
            f"{metrics.ordinal(row['rank'])} of {row['field']}"
            + (" (tied on points with an official result; order by wall time across hardware)"
               if row["cross_source_tie"] else "")]) + " |")
    lines += ["", "Points marked (estimate) come from the sample; the others are exact."
              + (" 2026 winner: the division's first eligible entry in the official SMT-COMP 2026 24-second "
                 "standings, run here on the same files as axiom-smt and scored only in the logics it entered in "
                 "2026. Share of winner is axiom-smt's points over the winner's; against the winner compares points, "
                 "then wall time. " + (f"{_multi_core(sm)}. " if _multi_core(sm) else "")
                 + "The first score's columns follow: ranks place" if sm else
                 " Ranks place")
              + f" axiom-smt ({metrics.LOCAL}) among one entry per compared solver family; except "
              f"{_join(measured)}, those entries are placed by {metrics.OFFICIAL}. An entry named -base is the "
              "base solver that SMT-COMP 2026 ran beside a derived entry, outside its competitive ranking. "
              f"\"Not in its 2026 entry\" means {_join(measured)} did not enter that division in SMT-COMP 2026.",
              *[f"\n{r['division']}: {r['best'].entry} ({metrics.LOCAL}) scores {fmt(r['best'].points)}, above the "
                f"winner's {fmt(r['winner'].points)}." for r in (sm["rows"] if sm else [])
                if r["best"].entry != r["winner"].entry and r["best"].points > r["winner"].points],
              *[f"\n{line}" for line in _tie_lines(table)]]
    solver = point["solver"]
    best = table["best_single"]
    spec = inputs.specs.get(point["spec"]["id"])
    if spec is None:
        raise RenderRefused(f"{point['id']}: spec {point['spec']['id']} is not committed under bench/specs")
    limits = (f"{spec['scored_wall_seconds']} s scored (killed at {spec['kill_wall_seconds']} s), "
              f"{spec['memory_bytes'] / 2 ** 30:g} GiB, {spec['cores_per_run']} core per run")
    references = [p for p, _ in inputs.points if p["id"] in point["compared_with"]]
    def named(p: dict) -> str:
        pin = inputs.pins.get(p["solver"].get("binary_sha256"))
        version = f" {pin['version']} (build of {pin['build_date']})" if pin else ""
        return f"{p['solver']['entry']}{version}"
    measured_on = ", ".join(f"{named(p)}, the SMT-COMP 2026 submission, measured here on "
                            f"{p['started'][:10]}" + (" with QF_Equality rerun in the same session"
                                                     if p["solver"]["entry"] in point.get("same_session", [])
                                                     else "") for p in references)
    check, winner_drift = checked_winner(inputs, point)
    check_clause = ""
    if check is not None:
        anchor = next(p for p, _ in inputs.points if p["id"] == check["reference"])
        check_clause = (f"; {check['entry']} reran alongside axiom-smt on {point['started'][:10]} "
                        f"on its {check['division']} files at {check['cpu_ratio']:.2f} of its "
                        f"{anchor['started'][:10]} CPU"
                        + (f", outside the {check['band'][0]:.2f}–{check['band'][1]:.2f} band"
                           if winner_drift else ""))
    lines += ["", f"**Total:** axiom-smt {fmt(table['total'])} (estimate, measured here). "
                  + (f"Each division's 2026 winner, summed: {fmt(sm['winners_total'])} ({metrics.LOCAL}). First "
                     "score: best" if sm else "Best") + f" single compared "
                  f"solver, {best[0]}: {fmt(best[1])} ({_source_word(best[2])}). Best compared solver in each "
                  f"division, summed: {fmt(table['per_division_best'])} "
                  f"({_source_word(table['per_division_sources'])}).",
              "",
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
                 "with the same files, wall-time and memory limits" + check_clause
                 + "; in the first score's columns, " if sm else "")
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
                        "time." for p in scoped)]
    return "\n".join(lines) + "\n"


def _svg(theme: str, marks: list[dict]) -> str:
    colors = THEMES[theme]
    width, height, left, right, top, bottom = 680, 300, 56, 150, 16, 76
    plot_w, plot_h = width - left - right, height - top - bottom
    dates = sorted({m["date"] for m in marks})

    def x(date: str) -> float:
        return left + (plot_w / 2 if len(dates) == 1 else plot_w * dates.index(date) / (len(dates) - 1))

    def y(share: float) -> float:
        return top + plot_h * (1 - max(0.0, min(share, 1.0)))

    out = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {width} {height}" width="{width}" '
           f'height="{height}" font-family="DejaVu Sans, Arial, sans-serif" font-size="12" role="img" '
           'aria-labelledby="t">',
           '<title id="t">axiom-smt share of best per measured commit</title>',
           f'<rect width="{width}" height="{height}" fill="{colors["bg"]}"/>']
    for tick in (0, 25, 50, 75, 100):
        ty = y(tick / 100)
        out.append(f'<line x1="{left}" y1="{ty:.1f}" x2="{left + plot_w}" y2="{ty:.1f}" stroke="{colors["grid"]}"/>')
        out.append(f'<text x="{left - 8}" y="{ty + 4:.1f}" text-anchor="end" fill="{colors["muted"]}">{tick}%</text>')
    for date in dates:
        out.append(f'<text x="{x(date):.1f}" y="{top + plot_h + 18}" text-anchor="middle" '
                   f'fill="{colors["muted"]}">{date}</text>')
    if any(m.get("same_machine") for m in marks):
        legend = {"first": ("QF_Equality", "QF_Equality, against its 2026 winner (measured here)"),
                  "all": ("All divisions", "All divisions, against the 2026 division winners (measured here)")}
    else:
        legend = {"first": ("QF_Equality", "QF_Equality, against the best compared solver"),
                  "all": ("All divisions", "All divisions, against the best single solver (indicative)")}
    for row, (series, (short, long)) in enumerate(legend.items()):
        points = [m for m in marks if m["series"] == series]
        color = colors[series]
        if len(points) > 1:
            path = " ".join(f"{x(m['date']):.1f},{y(m['share']):.1f}" for m in points)
            out.append(f'<polyline points="{path}" fill="none" stroke="{color}" stroke-width="2"/>')
        for m in points:
            fill = colors["bg"] if m["hollow"] else color
            out.append(f'<circle cx="{x(m["date"]):.1f}" cy="{y(m["share"]):.1f}" r="5" fill="{fill}" '
                       f'stroke="{color}" stroke-width="2"/>')
        if points:
            last = points[-1]
            out.append(f'<text x="{left + plot_w + 12}" y="{y(last["share"]) + 4:.1f}" fill="{color}" '
                       f'font-weight="bold">{html.escape(short)} {last["share"] * 100:.0f}%</text>')
        legend_y = height - 30 + 18 * row
        out.append(f'<circle cx="{left + 5}" cy="{legend_y - 4}" r="5" fill="{color}"/>')
        out.append(f'<text x="{left + 16}" y="{legend_y}" fill="{colors["text"]}">{html.escape(long)}</text>')
    out.append("</svg>")
    return "\n".join(out) + "\n"


def chart_marks(inputs: Inputs) -> list[dict]:
    marks = []
    for point, rows in sorted(inputs.points, key=lambda item: item[0]["started"]):
        if point["kind"] != "axiom" or point.get("scope"):
            continue
        table = division_table(inputs, point, rows)
        sm = same_machine(inputs, point, rows, table)
        hollow = point["id"] in inputs.corrections or bool(HOLLOW_FLAGS & set(point["flags"]))
        _, winner_drift = checked_winner(inputs, point)
        qfe = next(r for r in (sm or table)["rows"] if r["division"] == "QF_Equality")
        marks.append({"date": point["started"][:10], "series": "first", "share": qfe["share"] or 0.0,
                      "hollow": hollow, "same_machine": bool(sm)})
        if sm:
            share = sm["total"] / sm["winners_total"] if sm["winners_total"] > 0 else 0.0
        else:
            best = table["best_single"]
            share = table["total"] / best[1] if best and best[1] > 0 else 0.0
        marks.append({"date": point["started"][:10], "series": "all", "share": share,
                      "hollow": hollow or winner_drift,
                      "same_machine": bool(sm)})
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
    return items[0] if len(items) == 1 else ", ".join(items[:-1]) + " and " + items[-1]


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
        "files within 24 seconds; files axiom-smt did not decide (unknown, timeout, memout, crash or error; the data "
        f"point rows give each cause); and a status. `on par`: at least {on_par:.0%} of the best compared solver's "
        "decided files; `partial`: some files decided, below that; `none yet`: no file decided; `refused`: axiom-smt "
        f"declares the logic unsupported. A division is on par when its share of "
        f"{'winner' if sm else 'best'} is at least {on_par:.0%}. The "
        f"best compared solver is {best_words}. Models, unsat cores and push/pop come from the SMT-COMP 2026 entry "
        "check in "
        f"`{PROBE.as_posix()}`: `yes`, it validated at least one model, unsat core or incremental answer in that "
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


def render(root: Path) -> dict[Path, str]:
    """Return every generated file's full text, README included, from committed inputs only."""
    inputs = load_inputs(root)
    readme = (root / "README.md").read_text()
    latest = latest_axiom(inputs)
    if latest is None:
        regions = {name: "No data point yet.\n" for name in ("headline", "chart", "divisions", "support")}
        regions.update({"full_logics": "", "scope": "no data point yet"})
        outputs = {}
    else:
        if not inputs.logic_bridge:
            raise RenderRefused("bench/official/2026/sq-24s-logics-on-sample.tsv is missing")
        for p, r in inputs.points:
            check_wrong_answers(p, r, inputs.wrong_answers)
        point, rows, scoped = compose(inputs, *latest)
        table = division_table(inputs, point, rows)
        sm = same_machine(inputs, point, rows, table)
        data = support(inputs, point, rows, table, sm)
        full_logics, scope = render_intro(data, table, sm)
        regions = {"headline": render_headline_same_machine(inputs, point, rows, sm) if sm
                   else render_headline(inputs, point, rows, table),
                   "chart": render_chart(inputs, point, table, sm),
                   "divisions": render_divisions(inputs, point, table, scoped, sm),
                   "support": render_support(inputs, point, data, table, sm),
                   "full_logics": full_logics, "scope": scope}
        marks = chart_marks(inputs)
        outputs = {root / "bench" / "chart" / f"share-{theme}.svg": _svg(theme, marks) for theme in THEMES}
    found = set()

    def replace(match: re.Match) -> str:
        found.add(match[2])
        return match[1] + match[3] + regions[match[2]] + match[5] if match[2] in regions else match[0]
    text = REGION.sub(replace, readme)
    if set(regions) - found:
        raise RenderRefused(f"README lacks generated regions: {sorted(set(regions) - found)}")
    outputs[root / "README.md"] = text
    return outputs


def status_section(readme: str) -> str:
    start = readme.index("## Status")
    end = readme.index("\n## ", start + 1)
    return readme[start:end].strip() + "\n"


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=ROOT)
    parser.add_argument("--check", action="store_true", help="exit nonzero if any generated file differs")
    parser.add_argument("--preview", type=Path, help="also write the Status section and chart to this directory")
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
