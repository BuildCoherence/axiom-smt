import json
import math
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).parent))

import capture_score as capture  # noqa: E402
import headline_metrics as metrics  # noqa: E402
import report  # noqa: E402


README = """# axiom-smt

## Status

<!-- generated:headline -->
<!-- end:headline -->

<!-- generated:chart -->
<!-- end:chart -->

<!-- generated:divisions -->
<!-- end:divisions -->

## How answers are checked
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
        self.assertIn("placed by their official SMT-COMP 2026 results on other hardware", text)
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
        self.assertIn(f"| QF_Equality | 2 of 2 | {report.fmt(-2 * math.log10(2))} |", text)
        self.assertNotIn("On QF_UF", text)

    def test_compared_wrong_answer_is_labelled_not_counted_for_axiom(self):
        reference = [row(f, "Yices2", cpu=0.5) for f in FILES]
        reference[2] = row(FILES[2], "Yices2", answer="sat", cpu=0.5)
        write_point(self.points, "ref", "reference", reference)
        self.axiom()
        text = self.readme()
        self.assertIn(metrics.WRONG_LABEL, text)
        self.assertIn("bench/points/2026/ref.rows.tsv", text)

    def test_no_data_point_renders_the_skeleton(self):
        for path in self.points.iterdir():
            path.unlink()
        self.assertIn("<!-- generated:headline -->\nNo data point yet.\n<!-- end:headline -->", self.readme())


if __name__ == "__main__":
    unittest.main()
