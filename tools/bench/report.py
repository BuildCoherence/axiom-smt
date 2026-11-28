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
REGION = re.compile(r"(<!-- generated:(\w+) -->\n)(.*?)(<!-- end:\2 -->)", re.S)
HOLLOW_FLAGS = {"drift", "comparison-void"}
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
        wrong_answers=wrong.get("entry", []))


def check_wrong_answers(point: dict, rows: list[dict], entries: list[dict]) -> None:
    """Refuse an axiom-smt wrong or disputed verdict that has no wrong-answers.toml entry naming a bead."""
    known = {(e["input_sha256"], e["answer"]) for e in entries if e.get("bead")}
    missing = sorted({(r["path"], r["answer"]) for r in rows if r["solver"] == metrics.AXIOM
                      and r["verdict"] in metrics.COUNTED_AGAINST and (r["input_sha256"], r["answer"]) not in known})
    if missing:
        raise RenderRefused(f"{point['id']}: wrong or disputed axiom-smt answers lack a wrong-answers.toml bead: "
                            + ", ".join(f"{path} ({answer})" for path, answer in missing))


def latest_axiom(inputs: Inputs) -> tuple[dict, list[dict]] | None:
    live = [(p, r) for p, r in inputs.points if p["kind"] == "axiom" and p["id"] not in inputs.corrections]
    return max(live, key=lambda item: (item[0]["started"], item[0]["id"])) if live else None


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
    best_single = max(((fam, sum(e.points for e in entries), {e.source for e in entries})
                       for fam, entries in families.items()), key=lambda item: (item[1], item[0]), default=None)
    return {"rows": table, "total": sum(r["axiom"].points for r in table), "best_single": best_single,
            "per_division_best": sum(r["best"].points for r in table if r["best"]),
            "per_division_sources": {r["best"].source for r in table if r["best"]},
            "measured_solvers": sorted(measured)}


def _source_word(sources: set[str]) -> str:
    if sources == {metrics.LOCAL}:
        return metrics.LOCAL
    if sources == {metrics.OFFICIAL}:
        return metrics.OFFICIAL
    return "mixed: measured here where noted, otherwise " + metrics.OFFICIAL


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
    if metrics.OFFICIAL in others:
        parts.append(f"{' and '.join(measured_names)} ran on our machine in the same session; the other "
                     f"{official_count} are placed by their official SMT-COMP 2026 results on other hardware, "
                     "which we treat as indicative.")
    qf_uf_files = inputs.sizes["QF_Equality"]["QF_UF"]
    rerun = [s for s in point.get("same_session", []) if metrics.qf_uf_totals(rows, s).get(1, {}).get("decided")
             == qf_uf_files]
    if rerun:
        fastest = min(rerun, key=lambda s: metrics.qf_uf_totals(rows, s)[1]["cpu_s"])
        if metrics.claim_holds(point, rows, fastest, qf_uf_files):
            ours = metrics.qf_uf_totals(rows, metrics.AXIOM)[1]
            theirs = metrics.qf_uf_totals(rows, fastest)[1]
            parts.append(f"On QF_UF it decides all {qf_uf_files:,} files using {seconds(ours['cpu_s'])} of CPU "
                         f"time; {fastest}, the fastest compared solver that also decides all {qf_uf_files:,}, "
                         f"uses {seconds(theirs['cpu_s'])}, measured in the same session on the same machine.")
    best = table["best_single"]
    parts.append(f"Across all {len(table['rows'])} divisions, sampled outside QF_Equality and QF_Datatypes, it "
                 f"scores an estimated {fmt(table['total'])} points; {best[0]}, the best single solver we compare "
                 f"with, scores {fmt(best[1])} ({_source_word(best[2])}).")
    return " ".join(parts) + "\n"


def render_chart(inputs: Inputs, point: dict) -> str:
    first = min(p["started"] for p, _ in inputs.points if p["kind"] == "axiom")[:10]
    return ("<picture>\n"
            '  <source media="(prefers-color-scheme: dark)" srcset="bench/chart/share-dark.svg">\n'
            '  <img alt="Share of best per measured commit" src="bench/chart/share-light.svg">\n'
            "</picture>\n\n"
            "Share of best for QF_Equality and for all divisions together, one mark per measured commit; "
            f"measurements begin on {first}. The all-divisions mark compares with official SMT-COMP 2026 "
            "results on other hardware and is indicative.\n")


def _tie_cell(row: dict) -> str:
    ties = [e for e in row["ties"] if e.source == metrics.LOCAL]
    if not ties:
        return ""
    fastest = min(ties, key=lambda e: e.wall_s)
    return (f"wall {seconds(row['axiom'].wall_s)} vs {seconds(fastest.wall_s)}, CPU {seconds(row['axiom'].cpu_s)} "
            f"vs {seconds(fastest.cpu_s)} ({fastest.entry})")


def _measured_cell(row: dict, solver: str, link: str) -> str:
    entry = row["measured"].get(metrics.family(solver))
    if entry is None:
        return "not entered"
    if entry.errors:
        return f"{fmt(entry.points)}, [{metrics.WRONG_LABEL}]({link})"
    return fmt(entry.points)


def render_divisions(inputs: Inputs, point: dict, table: dict) -> str:
    measured = table["measured_solvers"]
    reference_rows = next((p["rows"]["path"] for p, _ in inputs.points if p["id"] in point["compared_with"]), "")
    link = f"bench/points/2026/{reference_rows}"
    head = ["Division", "Files run", "axiom-smt points", *[f"{s} (measured here)" for s in measured],
            "Best compared solver", "Source of best", "Share of best", "Rank", "Tie: wall and CPU time"]
    lines = ["| " + " | ".join(head) + " |",
             "| " + " | ".join(["---", "---:", "---:", *["---:"] * len(measured), "---", "---", "---:", "---",
                                "---"]) + " |"]
    for row in table["rows"]:
        score = row["score"]
        best = row["best"]
        source = "measured here" if best and best.source == metrics.LOCAL else "official, other hardware"
        lines.append("| " + " | ".join([
            row["division"], f"{score['files_run']:,} of {score['official_files']:,}",
            fmt(score["points"]) + ("" if score["exact"] else " (estimate)"),
            *[_measured_cell(row, s, link) for s in measured],
            f"{best.entry} {fmt(best.points)}" if best else "none",
            source if best else "",
            fmt(row["share"]) if row["share"] is not None else "",
            f"{metrics.ordinal(row['rank'])} of {row['field']}"
            + (" (tied on points with an official result; order by wall time across hardware)"
               if row["cross_source_tie"] else ""),
            _tie_cell(row)]) + " |")
    solver = point["solver"]
    best = table["best_single"]
    references = [p for p, _ in inputs.points if p["id"] in point["compared_with"]]
    measured_on = ", ".join(f"{p['solver']['entry']} (SMT-COMP 2026 submission, measured here on "
                            f"{p['started'][:10]}" + (", QF_Equality rerun in the same session)"
                                                     if p["solver"]["entry"] in point.get("same_session", [])
                                                     else ")") for p in references)
    lines += ["", f"**Total:** axiom-smt {fmt(table['total'])} (estimate, measured here). Best single compared "
                  f"solver, {best[0]}: {fmt(best[1])} ({_source_word(best[2])}). Best compared solver in each "
                  f"division, summed: {fmt(table['per_division_best'])} "
                  f"({_source_word(table['per_division_sources'])}).",
              "",
              f"**Measured on:** SMT-COMP 2026 Single Query selection (SMT-LIB 2025), spec `{point['spec']['id']}`, "
              f"{sum(r['score']['files_run'] for r in table['rows']):,} files; 24 s scored (killed at 25 s), 8 GiB, "
              f"one core per run; {point['machine']['cpu_model']}, a shared machine running "
              f"{point['machine']['slots_held']} runs at once. axiom-smt commit `{solver['commit'][:12]}`, "
              f"`{'`, `'.join(solver['features'])}` build. Compared: {measured_on}; every other solver from the "
              "official SMT-COMP 2026 results on the competition's hardware and limits (indicative: their times "
              "are not comparable with ours). Data point of "
              f"{point['started'][:10]}" + (f", flagged {', '.join(sorted(HOLLOW_FLAGS & set(point['flags'])))}"
                                            if HOLLOW_FLAGS & set(point["flags"]) else "") + "."]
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
        if point["kind"] != "axiom":
            continue
        table = division_table(inputs, point, rows)
        hollow = point["id"] in inputs.corrections or bool(HOLLOW_FLAGS & set(point["flags"]))
        qfe = next(r for r in table["rows"] if r["division"] == "QF_Equality")
        marks.append({"date": point["started"][:10], "series": "first", "share": qfe["share"] or 0.0,
                      "hollow": hollow})
        best = table["best_single"]
        marks.append({"date": point["started"][:10], "series": "all",
                      "share": table["total"] / best[1] if best and best[1] > 0 else 0.0, "hollow": hollow})
    return marks


def render(root: Path) -> dict[Path, str]:
    """Return every generated file's full text, README included, from committed inputs only."""
    inputs = load_inputs(root)
    readme = (root / "README.md").read_text()
    latest = latest_axiom(inputs)
    regions = {}
    if latest is None:
        regions = {name: "No data point yet.\n" for name in ("headline", "chart", "divisions")}
        outputs = {}
    else:
        point, rows = latest
        for p, r in inputs.points:
            check_wrong_answers(p, r, inputs.wrong_answers)
        table = division_table(inputs, point, rows)
        regions = {"headline": render_headline(inputs, point, rows, table),
                   "chart": render_chart(inputs, point),
                   "divisions": render_divisions(inputs, point, table)}
        marks = chart_marks(inputs)
        outputs = {root / "bench" / "chart" / f"share-{theme}.svg": _svg(theme, marks) for theme in THEMES}
    found = set()
    def replace(match: re.Match) -> str:
        found.add(match[2])
        if match[2] not in regions:
            return match[0]
        return match[1] + regions[match[2]] + match[4]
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
