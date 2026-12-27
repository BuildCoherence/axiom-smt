import json
import math
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).parent))

import capture_score as capture  # noqa: E402
import headline_metrics as metrics  # noqa: E402
import report  # noqa: E402


README = """# axiom-smt

In the run, <!-- generated:full_logics --><!-- end:full_logics --><!-- generated:scope --><!-- end:scope -->.

## Status

<!-- generated:headline -->
<!-- end:headline -->

<!-- generated:chart -->
<!-- end:chart -->

<!-- generated:divisions -->
<!-- end:divisions -->

Hand-written division note.

<!-- generated:division_details -->
<!-- end:division_details -->

## How answers are checked

<!-- generated:support -->
<!-- end:support -->
"""
FILES = [("QF_Equality", "QF_UF", f"non-incremental/QF_UF/{n}.smt2", "sat") for n in "ab"] + \
        [("QF_Bitvec", "QF_BV", f"non-incremental/QF_BV/{n}.smt2", "unsat") for n in "cd"]
BRIDGE = [("QF_Equality", "Yices2", 0.30103, 1.0), ("QF_Equality", "cvc5", 0.0752, 1.0),
          ("QF_Equality", "OpenSMT", 0.0, 0.0), ("QF_Bitvec", "Bitwuzla", 0.6, 3.0),
          ("QF_Bitvec", "Yices2", 0.1, 3.0)]


def row(file, solver, rep=1, answer=None, cpu=1.0, verdict=None):
    division, logic, path, expected = file
    answer = answer or expected
    return {"division": division, "logic": logic, "path": path, "input_sha256": "0" * 64, "solver": solver,
            "rep": rep, "answer": answer, "end": "done" if answer != "none" else "timeout", "expected": expected,
            "verdict": verdict or ("correct" if answer == expected else "undecided" if answer == "none" else "wrong"),
            "model": "-", "cpu_s": cpu, "wall_s": cpu, "peak_mem_bytes": 1}


def write_point(directory: Path, point_id: str, kind: str, rows: list[dict], **fields) -> None:
    data = capture.rows_tsv(rows)
    (directory / f"{point_id}.rows.tsv").write_bytes(data)
    body = {"schema": metrics.POINT_SCHEMA, "id": point_id, "kind": kind, "started": "2026-11-28T03:00:00Z",
            "rows": {"path": f"{point_id}.rows.tsv", "sha256": metrics.sha256_bytes(data), "count": len(rows)},
            "spec": {"id": "sq2026-24s"}, "machine": {"cpu_model": "Test CPU", "slots_held": 2},
            "solver": {"name": "axiom-smt", "entry": "Yices2", "commit": "c" * 40, "features": ["certify"]},
            "compared_with": [], "flags": [], **fields}
    (directory / f"{point_id}.json").write_text(json.dumps(body))


class RendererTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)
        (self.root / "README.md").write_text(README)
        (self.root / "docs").mkdir()
        (self.root / "docs" / "benchmarks.md").write_text(
            "# History\n\n<!-- generated:data_points -->\n<!-- end:data_points -->\n")
        bench = self.root / "bench"
        (bench / "points" / "2026").mkdir(parents=True)
        (bench / "official" / "2026").mkdir(parents=True)
        shutil.copy(Path(__file__).resolve().parents[2] / "bench" / "headline.toml", bench / "headline.toml")
        (bench / "official" / "2026" / "sq-logic-sizes.tsv").write_text(
            "division\tlogic\tscored_files\nQF_Bitvec\tQF_BV\t4\nQF_Equality\tQF_UF\t2\n")
        lines = ["\t".join(capture.BRIDGE_FIELDS)]
        for division, solver, points, wall in BRIDGE:
            lines.append("\t".join([division, solver, metrics.family(solver), "true", str(points), "1", "0",
                                    str(wall), str(wall), str(points), str(points)]))
        (bench / "official" / "2026" / "sq-24s-divisions.tsv").write_text("\n".join(lines) + "\n")
        (bench / "official" / "2026" / "sq-24s-logics-on-sample.tsv").write_text(
            "division\tlogic\tsolver\tfamily\tfiles\tdecided_24s\n"
            "QF_Bitvec\tQF_BV\tBitwuzla\tBitwuzla\t2\t2\nQF_Bitvec\tQF_BV\tYices2\tYices2\t2\t2\n"
            "QF_Equality\tQF_UF\tYices2\tYices2\t2\t2\nQF_Equality\tQF_UF\tcvc5\tcvc5\t2\t1\n")
        (bench / "specs").mkdir()
        shutil.copy(Path(__file__).resolve().parents[2] / "bench" / "specs" / "sq2026-24s.toml", bench / "specs")
        self.points = bench / "points" / "2026"
        write_point(self.points, "ref", "reference", [row(f, "Yices2", cpu=0.5) for f in FILES])

    def tearDown(self):
        self.tmp.cleanup()

    def axiom(self, ours=None, session=None, flags=()):
        ours = ours if ours is not None else [row(f, metrics.AXIOM, rep, cpu=0.2) for rep in (1, 2, 3)
                                              for f in FILES if rep == 1 or f[0] == "QF_Equality"]
        session = session if session is not None else [row(f, "Yices2", rep, cpu=0.5) for rep in (1, 2, 3)
                                                       for f in FILES if f[0] == "QF_Equality"]
        write_point(self.points, "pt", "axiom", ours + session, compared_with=["ref"], same_session=["Yices2"],
                    flags=list(flags))

    def readme(self):
        return report.render(self.root)[self.root / "README.md"]

    def test_unrelated_committed_reference_is_checked_without_mutating_the_point(self):
        ours = [row(f, metrics.AXIOM) for f in FILES]
        ours[2].update(expected="unknown", answer="sat", verdict="unconfirmed")
        self.axiom(ours=ours)
        reference = [row(f, "Yices2") for f in FILES]
        reference[2].update(expected="unknown", answer="unknown", verdict="undecided")
        write_point(self.points, "ref", "reference", reference)
        foreign = {**ours[2], "solver": "cvc5", "answer": "unsat", "wall_s": 300.0,
                   "input_sha256": "f" * 64}
        write_point(self.points, "unrelated", "reference", [foreign])
        report.render(self.root)
        foreign["input_sha256"] = ours[2]["input_sha256"]
        write_point(self.points, "unrelated", "reference", [foreign])
        with self.assertRaisesRegex(report.RenderRefused, "wrong or disputed"):
            report.render(self.root)
        _, stored = metrics.load_point(self.points / "pt.json")
        self.assertEqual(next(r for r in stored if r["path"] == ours[2]["path"])["verdict"], "unconfirmed")

    def test_cli_check_detects_new_point_missing_from_generated_inventory(self):
        self.axiom()
        methods = self.root / "docs" / "benchmarks.md"
        def regenerate():
            for path, content in report.render(self.root).items():
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(content)
        def check():
            return subprocess.run([sys.executable, report.__file__, "--root", str(self.root), "--check"],
                                  capture_output=True, text=True)
        regenerate()
        self.assertEqual(check().returncode, 0)
        write_point(self.points, "20261203-new-reference", "reference", [row(FILES[0], "cvc5")])
        result = check()
        self.assertEqual(result.returncode, 1)
        self.assertIn("stale: docs/benchmarks.md", result.stderr)
        regenerate()
        self.assertEqual(check().returncode, 0)
        methods.unlink()
        result = check()
        self.assertEqual(result.returncode, 2)
        self.assertIn("docs/benchmarks.md is missing", result.stderr)
        methods.write_text("# Missing inventory\n")
        result = check()
        self.assertEqual(result.returncode, 2)
        self.assertIn("lacks generated:data_points", result.stderr)

    def test_sampled_headline_does_not_claim_uncorroborated_or_inconclusive_win(self):
        self.with_winners()
        ours = [row(f, metrics.AXIOM) for f in FILES]
        other = [row(f, "Bitwuzla", answer="none" if f[2].endswith("d.smt2") else None) for f in FILES]
        write_point(self.points, "win-bitwuzla", "reference", other, role=metrics.WINNER_ROLE,
                    solver={"name": "Bitwuzla", "entry": "Bitwuzla", "cores_per_run": 1})
        sizes = self.root / "bench/official/2026/sq-logic-sizes.tsv"
        sizes.write_text("division\tlogic\tscored_files\nQF_Bitvec\tQF_BV\t200\nQF_Equality\tQF_UF\t2\n")
        self.axiom(ours=ours)
        headline = self.region(self.readme(), "headline")
        self.assertNotIn("beats the 2026 winner in QF_Bitvec", headline)
        self.assertIn("higher sampled estimate in QF_Bitvec", headline)
        sizes.write_text("division\tlogic\tscored_files\nQF_Bitvec\tQF_BV\t2\nQF_Equality\tQF_UF\t2\n")
        self.assertIn("beats the 2026 winner in QF_Bitvec", self.region(self.readme(), "headline"))
        sizes.write_text("division\tlogic\tscored_files\nQF_Bitvec\tQF_BV\t200\nQF_Equality\tQF_UF\t2\n")
        ours[3].update(expected="unknown", verdict="unconfirmed")
        reference = [row(f, "Yices2") for f in FILES]
        reference[3].update(answer="unknown", verdict="undecided")
        write_point(self.points, "ref", "reference", reference)
        self.axiom(ours=ours)
        inputs = report.load_inputs(self.root)
        point, measured = report.latest_axiom(inputs)
        sm = report.same_machine(inputs, point, measured, report.division_table(inputs, point, measured))
        claim = next(r["claim"] for r in sm["rows"] if r["division"] == "QF_Bitvec")
        self.assertEqual(claim["uncorroborated"], 1)
        self.assertFalse(claim["eligible"])

    def test_render_is_byte_identical_and_check_catches_hand_edits(self):
        self.axiom()
        first, second = report.render(self.root), report.render(self.root)
        self.assertEqual(first, second)
        for path, text in first.items():
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
        self.assertEqual({p: p.read_text() for p in first}, report.render(self.root))
        svg = self.root / "bench" / "chart" / "share-light.svg"
        svg.write_text(svg.read_text().replace("100%", "99%"))
        self.assertNotEqual(report.render(self.root)[svg], svg.read_text())
        divs_svg = self.root / "bench" / "chart" / "divisions-light.svg"
        divs_svg.write_text(divs_svg.read_text().replace("100%", "99%"))
        self.assertNotEqual(report.render(self.root)[divs_svg], divs_svg.read_text())
        readme = self.root / "README.md"
        readme.write_text(readme.read_text().replace("first of", "second of"))
        self.assertNotEqual(report.render(self.root)[readme], readme.read_text())

    def test_rank_is_an_ordinal_and_qf_uf_sentence_needs_the_claim_rule(self):
        self.axiom()
        text = self.readme()
        self.assertIn("ranks first of the 4 solvers in our QF_Equality comparison", text)
        self.assertIn("| QF_Equality | 2 of 2 |", text)
        self.assertIn("| first of 4 |", text)
        self.assertIn("On QF_UF it decides all 2 files", text)
        self.assertIn(f"placed by their official results ({metrics.OFFICIAL})", text)
        self.assertIn("summed: 0.90 (measured here)", text)

    def test_qf_uf_sentence_disappears_when_the_claim_rule_fails(self):
        slower_rep2 = [row(f, metrics.AXIOM, rep, cpu=0.9 if rep == 2 else 0.2) for rep in (1, 2, 3)
                       for f in FILES if rep == 1 or f[0] == "QF_Equality"]
        cases = {"drift": dict(flags=["drift"]), "void": dict(flags=["comparison-void"]),
                 "slower in one repetition": dict(ours=slower_rep2)}
        for name, kwargs in cases.items():
            with self.subTest(name):
                self.axiom(**kwargs)
                self.assertNotIn("On QF_UF", self.readme())

    def test_unregistered_axiom_wrong_answer_refuses_and_registered_one_renders(self):
        ours = [row(f, metrics.AXIOM, cpu=0.2) for f in FILES]
        ours[0] = row(FILES[0], metrics.AXIOM, answer="unsat", cpu=0.2)
        self.axiom(ours=ours, session=[row(f, "Yices2", cpu=0.5) for f in FILES if f[0] == "QF_Equality"])
        with self.assertRaisesRegex(report.RenderRefused, "wrong-answers.toml"):
            self.readme()
        (self.root / "bench" / "wrong-answers.toml").write_text(
            '[[entry]]\ninput_sha256 = "' + "0" * 64 + '"\nanswer = "unsat"\nbead = "axs-1"\n')
        text = self.readme()
        self.assertIn(f"| QF_Equality | 2 of 2 | {report.fmt(-2 * math.log10(2))}, [{metrics.WRONG_LABEL}]", text)
        self.assertIn("| QF_UF | 2 | 1 / 0 | 2 (Yices2, measured here) | 0 | - | - | - | "
                      f"partial ([{metrics.WRONG_LABEL}]", text)
        self.assertNotIn("On QF_UF", text)

    def test_compared_wrong_answer_is_labelled_not_counted_for_axiom(self):
        reference = [row(f, "Yices2", cpu=0.5) for f in FILES]
        reference[2] = row(FILES[2], "Yices2", answer="sat", cpu=0.5)
        write_point(self.points, "ref", "reference", reference)
        self.axiom()
        text = self.readme()
        self.assertIn(metrics.WRONG_LABEL, text)
        self.assertIn("bench/points/2026/ref.rows.tsv", text)

    def with_support(self, ours):
        self.axiom(ours=ours)
        return self.readme()

    def test_support_lists_every_logic_and_keeps_sampled_logics_out_of_full_logics(self):
        text = self.with_support(None)
        self.assertIn("<!-- generated:full_logics -->it decides every QF_UF file; <!-- end:full_logics -->", text)
        self.assertIn("| QF_UF | 2 | 2 / 0 | 2 (Yices2, measured here) | 0 |", text)
        self.assertIn("| QF_BV | 2 | 0 / 2 | 2 (Yices2, measured here) | 0 |", text)
        self.assertIn("it is on par in 1 more logic and partial in 0 logics", text)

    def test_without_a_fully_decided_logic_the_intro_renders_scope_alone(self):
        ours = [row(f, metrics.AXIOM, rep, cpu=0.2, answer="none" if f[2].endswith("a.smt2") else None)
                for rep in (1, 2, 3) for f in FILES if rep == 1 or f[0] == "QF_Equality"]
        text = self.with_support(ours)
        self.assertIn("In the run, <!-- generated:full_logics --><!-- end:full_logics --><!-- generated:scope -->"
                      "against the best compared solver", text)

    def test_logic_with_nothing_decided_stays_listed_as_none_yet(self):
        ours = [row(f, metrics.AXIOM, rep, cpu=0.2, answer=None if f[0] == "QF_Equality" else "none")
                for rep in (1, 2, 3) for f in FILES if rep == 1 or f[0] == "QF_Equality"]
        text = self.with_support(ours)
        self.assertRegex(text, r"\| QF_BV \| 2 \| 0 / 0 \| .* \| 2 \| .* \| none yet \|")

    def test_declared_unsupported_response_renders_refused(self):
        ours = [row(f, metrics.AXIOM, rep, cpu=0.2) for rep in (1, 2, 3)
                for f in FILES if rep == 1 or f[0] == "QF_Equality"]
        for item in ours:
            if item["logic"] == "QF_BV":
                item.update(answer="none", end="unsupported", verdict="undecided")
        text = self.with_support(ours)
        self.assertRegex(text, r"\| QF_BV \| 2 \| 0 / 0 \| .* \| refused \|")

    def test_each_family_enters_with_its_highest_total_entry_in_every_division(self):
        bridge = [{"division": d, "solver": s, "points_24s": str(p), "wall_s_24s": "1", "cpu_s_24s": "1",
                   "errors_24s": "0"}
                  for d, s, p in (("A", "z3-BooledASS", 2.0), ("B", "z3-BooledASS", 0.1),
                                  ("A", "z3-BooledASS-base", 1.0), ("B", "z3-BooledASS-base", 1.5))]
        entries = metrics.official_entries(bridge)
        self.assertEqual({d: e["z3-BooledASS"].entry for d, e in entries.items()},
                         {"A": "z3-BooledASS-base", "B": "z3-BooledASS-base"})
        self.assertEqual(entries["A"]["z3-BooledASS"].points, 1.0)

    def test_later_division_scoped_point_replaces_only_that_division(self):
        self.axiom()
        slower = [row(f, metrics.AXIOM, rep, cpu=0.9) for rep in (1, 2, 3) for f in FILES if f[0] == "QF_Equality"]
        session = [row(f, "Yices2", rep, cpu=0.5) for rep in (1, 2, 3) for f in FILES if f[0] == "QF_Equality"]
        write_point(self.points, "qfe", "axiom", slower + session, scope="QF_Equality", started="2026-11-29T00:00:00Z",
                    same_session=["Yices2"], solver={"name": "axiom-smt", "commit": "d" * 40,
                                                     "features": ["certify"], "arguments": ["{input}"]})
        text = self.readme()
        self.assertIn("ranks second of the 4 solvers in our QF_Equality comparison", text)
        self.assertIn("| QF_Bitvec | 2 of 4 | 0.60 (estimate) |", text)
        self.assertIn("QF_Equality comes from the later data point of 2026-11-29", text)
        self.assertIn("axiom-smt 1.8 s wall and 1.8 s CPU", text)

    def with_winners(self, winners: str = "QF_Equality\tYices2\nQF_Bitvec\tBitwuzla\n"):
        (self.root / "bench" / "official" / "2026" / "sq-24s-winners.tsv").write_text("division\twinner\n" + winners)
        # Bitwuzla also ran the QF_UF files, a logic it did not enter in 2026: those rows must not score.
        write_point(self.points, "win-bitwuzla", "reference", [row(f, "Bitwuzla", cpu=0.1) for f in FILES],
                    role=metrics.WINNER_ROLE, started="2026-11-29T02:30:41Z",
                    solver={"name": "Bitwuzla", "entry": "Bitwuzla", "cores_per_run": 4},
                    machine={"cpu_model": "Test CPU", "slots_held": 18})
        ours = [row(f, metrics.AXIOM, rep, cpu=0.2, answer="none" if f[2].endswith("d.smt2") else None)
                for rep in (1, 2, 3) for f in FILES if rep == 1 or f[0] == "QF_Equality"]
        self.axiom(ours=ours)

    def region(self, text: str, name: str) -> str:
        return text.split(f"<!-- generated:{name} -->", 1)[1].split(f"<!-- end:{name} -->", 1)[0]

    def test_same_machine_view_leads_and_no_official_row_feeds_the_headline(self):
        self.with_winners()
        outputs = report.render(self.root)
        text = outputs[self.root / "README.md"]
        headline = self.region(text, "headline")
        self.assertIn("- **Overall score:** 0.45 / 0.90 points", headline)
        self.assertIn("axiom-smt 95% CI [0.03, 0.87]", headline)
        self.assertIn("(**50%** of the 2 division winners summed)", headline)
        self.assertIn("- **Division highlights:** ties Yices2 on points in QF_Equality "
                      "(0.30 vs. 0.30, ahead on wall time); trails in the other division.", headline)
        self.assertIn("- **Measurement basis:** every 2026 division winner below ran on the same Test CPU", headline)
        self.assertIn("Bitwuzla ran with 4 cores per run; every other solver, including axiom-smt, ran on 1 core",
                      headline)
        self.assertNotIn(metrics.OFFICIAL, headline)
        self.assertNotIn(metrics.OFFICIAL, self.region(text, "scope"))
        self.assertIn("| Division | Files | axiom-smt | 2026 Winner | % of Winner |", text)
        self.assertIn("| QF_Bitvec | 2 / 4 | 0.15\\* [0.00, 0.60] | "
                      "Bitwuzla (0.60 [0.60, 0.60], 4 cores) | 25% |", text)
        self.assertIn("| **Total** | **4 / 6** | **0.45**\\* [0.03, 0.87] | "
                      "**0.90** [0.90, 0.90] (2 winners) | **50%** |", text)
        self.assertIn("<summary>Full comparison including official SMT-COMP 2026 ranks "
                      "(other hardware, indicative)</summary>", self.region(text, "division_details"))
        self.assertLess(text.index("| **Total** |"), text.index("Hand-written division note."))
        self.assertLess(text.index("Hand-written division note."), text.index("<summary>Full comparison"))
        self.assertIn("| 0.60 | Yices2 0.60 | measured here | 25% | third of 3 |", text)
        self.assertNotIn("above the winner", text)
        self.assertIn("| QF_UF | 2 | 2 / 0 | 2 (Yices2, measured here) | 0 |", text)
        self.assertIn("| QF_BV | 2 | 0 / 1 | 2 (Bitwuzla, measured here) | 1 |", text)
        share_svg = outputs[self.root / "bench" / "chart" / "share-light.svg"]
        self.assertIn("All divisions (bold): total over 2026 division winners (measured here)", share_svg)
        self.assertIn("All divisions 50% (0.45)", share_svg)
        divs_svg = outputs[self.root / "bench" / "chart" / "divisions-light.svg"]
        self.assertIn("axiom-smt vs. SMT-COMP 2026 Division Winners", divs_svg)
        self.assertIn("100% (winner)", divs_svg)
        self.assertIn("QF_Equality", divs_svg)
        self.assertIn("QF_Bitvec", divs_svg)

    def add_winner_check(self, point_id="pt", drift=False):
        path = self.points / f"{point_id}.json"
        point = json.loads(path.read_text())
        point["winner_check"] = {"entry": "Bitwuzla", "division": "QF_Bitvec", "reference": "win-bitwuzla",
                                 "launch": "shim", "files": 2, "cpu_ratio": 1.2 if drift else 1.0,
                                 "cpu_ratio_all_files": 1.1 if drift else 1.0, "band": [0.85, 1.15]}
        if drift:
            point["flags"].append("winner-drift")
        path.write_text(json.dumps(point))

    def test_winner_check_clause_keeps_separate_session_and_stays_outside_the_official_clause(self):
        self.with_winners()
        self.add_winner_check()
        text = self.readme()
        self.assertIn("in a separate session", text)
        self.assertIn("with the same files, wall-time, and memory limits; Bitwuzla reran alongside axiom-smt "
                      "on 2026-11-28 on its QF_Bitvec files at 1.00 of its 2026-11-29 CPU; "
                      "in the collapsed indicative-rank table", text)
        self.assertIn("- **Division highlights:**", self.region(text, "headline"))
        self.assertIn("0.45 / 0.90 points", self.region(text, "headline"))
        self.assertNotIn("outside the 0.85–1.15 band", text)
        self.assertFalse(any(m["hollow"] for m in report.chart_marks(report.load_inputs(self.root))))

    def test_winner_drift_only_drops_winner_headline_claims_and_hollows_the_all_divisions_mark(self):
        self.with_winners()
        before = self.readme()
        self.add_winner_check(drift=True)
        outputs = report.render(self.root)
        text = outputs[self.root / "README.md"]
        headline = self.region(text, "headline")
        self.assertIn("CPU, outside the 0.85–1.15 band; in the collapsed indicative-rank table", text)
        self.assertNotIn("- **Division highlights:**", headline)
        self.assertNotIn("0.45 / 0.90 points", headline)
        self.assertNotIn("ran with 4 cores", headline)
        self.assertIn("an estimated 0.45 points across all 2 divisions", headline)
        self.assertIn("ties the QF_Equality winner, Yices2", headline)
        self.assertIn("On QF_UF it decides all 2 files", headline)
        self.assertEqual(self.region(text, "support"), self.region(before, "support"))
        self.assertEqual(self.region(text, "divisions"), self.region(before, "divisions"))
        self.assertEqual(self.region(text, "division_details").split("**Measured on:**")[0],
                         self.region(before, "division_details").split("**Measured on:**")[0])
        marks = report.chart_marks(report.load_inputs(self.root))
        self.assertEqual({m["series"]: m["hollow"] for m in marks}, {"eq_dt": False, "bv_fp": True, "all": True})
        svg = outputs[self.root / "bench" / "chart" / "share-light.svg"]
        self.assertRegex(svg, 'fill="#ffffff" stroke="#bf3989" stroke-width="2"')
        self.assertRegex(svg, 'fill="#1a7f37" stroke="#1a7f37" stroke-width="2"')

    def test_scoped_check_and_drift_flag_do_not_anchor_the_full_point(self):
        for checked_base in (False, True):
            with self.subTest(checked_base=checked_base):
                self.with_winners()
                if checked_base:
                    self.add_winner_check()
                original = json.loads((self.points / "pt.json").read_text())
                _, rows = metrics.load_point(self.points / "pt.json")
                write_point(self.points, "scoped", "axiom", [r for r in rows if r["division"] == "QF_Equality"],
                            scope="QF_Equality", started="2026-11-30T00:00:00Z", same_session=["Yices2"],
                            solver={**original["solver"], "arguments": ["{input}"]})
                self.add_winner_check("scoped", drift=True)
                text = self.readme()
                headline = self.region(text, "headline")
                self.assertIn("- **Division highlights:**", headline)
                self.assertIn("0.45 / 0.90 points", headline)
                self.assertNotIn("outside the 0.85–1.15 band", text)
                self.assertEqual(text.count("reran alongside axiom-smt"), int(checked_base))
                self.assertFalse(any(m["hollow"] for m in report.chart_marks(report.load_inputs(self.root))))
                inputs = report.load_inputs(self.root)
                base, rows = report.latest_axiom(inputs)
                view, _, _ = report.compose(inputs, base, rows)
                self.assertIn("winner-drift", view["flags"])

    def test_later_full_point_without_check_restores_plain_label_and_keeps_each_points_own_marks(self):
        self.with_winners()
        self.add_winner_check(drift=True)
        point, rows = metrics.load_point(self.points / "pt.json")
        write_point(self.points, "later", "axiom", rows, started="2026-11-30T00:00:00Z",
                    same_session=["Yices2"], compared_with=["ref"])
        text = self.readme()
        self.assertIn("in a separate session", text)
        self.assertNotIn("reran alongside", text)
        self.assertIn("- **Division highlights:**", self.region(text, "headline"))
        self.assertIn("0.45 / 0.90 points", self.region(text, "headline"))
        marks = report.chart_marks(report.load_inputs(self.root))
        self.assertEqual([(m["date"], m["series"]) for m in marks if m["hollow"]],
                         [("2026-11-28", "bv_fp"), ("2026-11-28", "all")])

    def test_corrected_anchor_with_replacement_ignores_the_old_check(self):
        self.with_winners()
        self.add_winner_check(drift=True)
        (self.root / "bench" / "corrections.toml").write_text('[[correction]]\nid = "win-bitwuzla"\n')
        old, rows = metrics.load_point(self.points / "win-bitwuzla.json")
        write_point(self.points, "replacement", "reference", rows, role=metrics.WINNER_ROLE,
                    solver=old["solver"], started="2026-11-30T00:00:00Z")
        text = self.readme()
        self.assertNotIn("reran alongside", text)
        self.assertIn("- **Division highlights:**", self.region(text, "headline"))
        self.assertIn("0.45 / 0.90 points", self.region(text, "headline"))
        self.assertFalse(any(m["hollow"] for m in report.chart_marks(report.load_inputs(self.root))))
        (self.points / "replacement.json").unlink()
        with self.assertRaisesRegex(report.RenderRefused, "has no measured rows"):
            self.readme()

    def test_progress_delta_and_overflow_bar_and_deduplicated_references(self):
        self.with_winners()
        # Make Bitwuzla only decide 1 of 2 QF_BV files so axiom-smt (2 of 2) beats the winner (400%).
        write_point(self.points, "win-bitwuzla", "reference",
                    [row(f, "Bitwuzla", cpu=0.1, answer="none" if f[2].endswith("d.smt2") else None) for f in FILES],
                    role=metrics.WINNER_ROLE, started="2026-11-29T02:30:41Z",
                    solver={"name": "Bitwuzla", "entry": "Bitwuzla", "cores_per_run": 1},
                    machine={"cpu_model": "Test CPU", "slots_held": 18})
        # Add a second Yices2 reference on a later date to test Measured on deduplication.
        write_point(self.points, "ref2", "reference",
                    [row(f, "Yices2", cpu=0.5) for f in FILES if f[0] == "QF_Equality"],
                    started="2026-12-01T00:16:30Z")
        # Later point decides both sampled QF_BV files (400% estimate, insufficient evidence for a win).
        later_ours = [row(f, metrics.AXIOM, rep, cpu=0.2) for rep in (1, 2, 3)
                      for f in FILES if rep == 1 or f[0] == "QF_Equality"]
        later_session = [row(f, "Yices2", rep, cpu=0.5) for rep in (1, 2, 3)
                         for f in FILES if f[0] == "QF_Equality"]
        write_point(self.points, "pt2", "axiom", later_ours + later_session,
                    started="2026-12-01T01:00:00Z", compared_with=["ref", "ref2"], same_session=["Yices2"])
        outputs = report.render(self.root)
        text = outputs[self.root / "README.md"]
        self.assertIn("up from 0.45 (**100%**) on 2026-11-28", self.region(text, "headline"))
        self.assertIn("higher sampled estimate in QF_Bitvec", self.region(text, "headline"))
        self.assertIn("| Division | Files | axiom-smt | 2026 Winner | % of Winner | Change |", text)
        self.assertIn("| QF_Bitvec | 2 / 4 | 0.60\\* [0.60, 0.60] | Bitwuzla (0.15 [0.00, 0.60]) | 400% | +300 pp |", text)
        self.assertIn("measured here on 2026-11-28 and 2026-12-01 with QF_Equality rerun in the same session", text)
        self.assertEqual(text.count("Yices2, the SMT-COMP 2026 submission"), 1)
        for theme in ("light", "dark"):
            divs_svg = outputs[self.root / "bench" / "chart" / f"divisions-{theme}.svg"]
            self.assertIn("400% (higher estimate)", divs_svg)
            self.assertIn("<polygon ", divs_svg)
            self.assertIn("Previous run (2026-11-28)", divs_svg)
            share_svg = outputs[self.root / "bench" / "chart" / f"share-{theme}.svg"]
            self.assertIn("All divisions 200% (0.90)", share_svg)

    def test_census_of_the_shown_commit_decides_the_division_claim_without_moving_the_sampled_scores(self):
        self.with_winners()
        full = [("QF_Bitvec", "QF_BV", f"non-incremental/QF_BV/{n}.smt2", "unsat") for n in "cdef"]

        def census(ours, commit="c" * 40, files=full, theirs=("unsat", "unsat", "unsat", "none")):
            rows = [row(f, metrics.AXIOM, answer=a) for f, a in zip(files, ours)]
            rows += [row(f, "Bitwuzla", answer=a) for f, a in zip(files, theirs)]
            for r in rows:
                if r["path"].endswith("f.smt2"):
                    r["expected"] = "unknown"
                    r["verdict"] = "undecided" if r["answer"] == "none" else "unconfirmed"
            write_point(self.points, "census", report.CENSUS_KIND, rows, scope="QF_Bitvec",
                        winner={"entry": "Bitwuzla", "cores_per_run": 4}, started="2026-12-01T00:00:00Z",
                        solver={"name": "axiom-smt", "commit": commit, "features": ["certify"]})
            return self.readme()
        before = self.readme()
        score_row = "| QF_Bitvec | 2 / 4 |"
        sampled = next(line for line in before.splitlines() if line.startswith(score_row))
        won = census(["unsat"] * 4, theirs=("unsat", "unsat", "none", "none"))
        self.assertIn("beats the 2026 winner in QF_Bitvec (3 vs. 2 of 4 files, Bitwuzla)",
                      self.region(won, "headline"))
        self.assertIn("not counted: 1 in QF_Bitvec", won)
        self.assertIn("labels that mention all files", self.region(won, "chart"))
        self.assertNotIn("labels that mention all files", before)
        self.assertIn(sampled, won)
        tied = census(["unsat"] * 4)
        self.assertIn("ties the 2026 winner in QF_Bitvec (3 vs. 3 of 4 files", tied)
        self.assertIn("trails the 2026 winner in QF_Bitvec", census(["unsat"] * 2 + ["none"] * 2))
        self.assertNotIn("With every file of the division run", census(["unsat"] * 4, commit="d" * 40))
        with self.assertRaisesRegex(report.RenderRefused, "does not cover all"):
            census(["unsat"] * 3, files=full[:3])

    def test_label_collision_avoidance_separates_crowded_anchors_within_bounds(self):
        placed = report._resolve_label_ys([100.0, 102.0, 104.0, 106.0], min_gap=18.0, y_min=60.0, y_max=280.0)
        self.assertEqual(len(placed), 4)
        for prev_y, curr_y in zip(placed, placed[1:]):
            self.assertGreaterEqual(curr_y - prev_y, 17.99)
        self.assertGreaterEqual(placed[0], 60.0)
        self.assertLessEqual(placed[-1], 280.0)
        # Deterministic across repeated calls.
        self.assertEqual(placed, report._resolve_label_ys([100.0, 102.0, 104.0, 106.0], 18.0, 60.0, 280.0))

    def test_winner_rerun_rows_never_replace_reference_scores(self):
        self.with_winners()
        before = self.readme()
        point, rows = metrics.load_point(self.points / "pt.json")
        rows += [row(f, "Bitwuzla", rep, answer="none", cpu=25) for rep in (1, 2, 3) for f in FILES
                 if f[0] == "QF_Bitvec"]
        write_point(self.points, "pt", "axiom", rows, compared_with=["ref"], same_session=["Yices2"])
        self.assertEqual(self.readme(), before)

    def test_named_winner_without_measured_rows_refuses(self):
        self.with_winners("QF_Equality\tYices2\nQF_Bitvec\tBitwuzla-MachBV\n")
        with self.assertRaisesRegex(report.RenderRefused, "Bitwuzla-MachBV has no measured rows"):
            self.readme()

    def test_full_baseline_renders_same_machine_baselines_in_headline_table_and_chart(self):
        self.with_winners()
        ax_pt = json.loads((self.points / "pt.json").read_text())
        ax_rows = metrics.read_rows(self.points / ax_pt["rows"]["path"])
        ref_rows = [
            {**r, "solver": "z3-BooledASS-base", "rep": 1}
            for r in ax_rows if r["solver"] == "axiom-smt" and r["rep"] == 1
        ]
        for i, r in enumerate(ref_rows):
            if r["division"] == "QF_Equality":
                ref_rows[i] = {**r, "answer": "none", "end": "timeout", "verdict": "undecided"}
                break
        write_point(
            self.points, "base-z3", "reference", ref_rows,
            role="full-baseline",
            solver={"entry": "z3-BooledASS-base", "name": "z3-BooledASS-base", "version": "4.17.0",
                    "binary_sha256": "4" * 64, "cores_per_run": 1, "source": "SMT-COMP 2026 submission"},
            compared_with=[], started="2026-12-08T15:54:05Z", ended="2026-12-08T17:25:43Z",
        )
        outputs = report.render(self.root)
        text = outputs[self.root / "README.md"]
        self.assertIn("Same-machine single-solver baselines:", self.region(text, "headline"))
        self.assertIn("z3-BooledASS-base", self.region(text, "headline"))
        self.assertIn("| Division | Files | axiom-smt | Z3 | 2026 Winner | % of Winner |", text)
        share_svg = outputs[self.root / "bench" / "chart" / "share-light.svg"]
        self.assertIn("Z3 (here)", share_svg)

    def test_no_data_point_renders_the_skeleton(self):
        for path in self.points.iterdir():
            path.unlink()
        self.assertIn("<!-- generated:headline -->\nNo data point yet.\n<!-- end:headline -->", self.readme())


if __name__ == "__main__":
    unittest.main()
