import importlib.util
import tempfile
import unittest
from pathlib import Path

MODULE = Path(__file__).with_name("bv_shape_vectors.py")
spec = importlib.util.spec_from_file_location("bv_shape_vectors", MODULE)
shp = importlib.util.module_from_spec(spec)
spec.loader.exec_module(shp)

META = {"cvc5_sha256": "0" * 64, "z3_sha256": "1" * 64}

# Hand-derived evaluator cases. Width-1 truth tables for the bitwise family
# (not a xor b; nand = not and; nor = not or; xnor = not xor); bvcomp is
# exactly equality; concat puts the second argument in the low part
# (2, 1) -> 1001; extract returns bits j..i of 1011; repeat n copies the word
# n times; zext fills zero, sext copies the top bit (10 -> 110); rotations
# are by n modulo the width, so n = 0 and n = w are the identity.
HAND_CASES = [
    ("bvnot", 1, (), (0,), 1, 1),
    ("bvnot", 1, (), (1,), 0, 1),
    ("bvand", 1, (), (0, 1), 0, 1),
    ("bvor", 1, (), (0, 1), 1, 1),
    ("bvxor", 1, (), (0, 1), 1, 1),
    ("bvnand", 1, (), (1, 1), 0, 1),
    ("bvnor", 1, (), (0, 0), 1, 1),
    ("bvxnor", 1, (), (0, 1), 0, 1),
    ("bvcomp", 1, (), (0, 0), 1, 1),
    ("bvcomp", 2, (), (5, 3), 0, 1),
    ("concat", 2, (1,), (2, 1), 5, 3),
    ("concat", 1, (1,), (0, 1), 1, 2),
    ("extract", 4, (2, 1), (11,), 1, 2),
    ("extract", 4, (0, 0), (11,), 1, 1),
    ("extract", 4, (3, 0), (11,), 11, 4),
    ("repeat", 1, (3,), (1,), 7, 3),
    ("repeat", 2, (2,), (3,), 15, 4),
    ("repeat", 3, (2,), (0,), 0, 6),
    ("zext", 3, (2,), (5,), 5, 5),
    ("sext", 2, (2,), (3,), 15, 4),
    ("sext", 2, (1,), (1,), 1, 3),
    ("sext", 2, (1,), (2,), 6, 3),
    ("rotl", 4, (1,), (3,), 6, 4),
    ("rotl", 4, (0,), (3,), 3, 4),
    ("rotl", 4, (4,), (3,), 3, 4),
    ("rotr", 4, (1,), (6,), 3, 4),
    ("rotr", 4, (1,), (1,), 8, 4),
]
# (op, width, params, operands, expected value, result width)


def expected(op, w, params, ops):
    value, width = shp.evaluate(op, w, params, ops)
    return str(value), width


class EvaluatorTests(unittest.TestCase):
    def test_handwritten_cases(self):
        for op, w, params, ops, want, rwidth in HAND_CASES:
            with self.subTest(op=op, w=w, params=params, ops=ops):
                got, got_width = expected(op, w, params, ops)
                self.assertEqual(got, str(want))
                self.assertEqual(got_width, rwidth)


class EnumerationTests(unittest.TestCase):
    def test_total_row_count(self):
        self.assertEqual(sum(1 for _ in shp.all_rows()), 4638)

    def test_small_width_enumeration_is_exhaustive(self):
        rows = list(shp.all_rows())
        for w in shp.WIDTHS_SMALL:
            bvnot = [r for r in rows if r[0] == "bvnot" and r[1] == w]
            self.assertEqual(len(bvnot), 2 ** w)
            self.assertEqual(
                {(r[3][0]) for r in bvnot}, set(range(1 << w)))
            for op in shp.BINARY_OPS:
                sub = [r for r in rows if r[0] == op and r[1] == w]
                self.assertEqual(len(sub), 4 ** w)
                self.assertEqual(
                    {(r[3][0], r[3][1]) for r in sub},
                    {(a, b) for a in range(1 << w)
                     for b in range(1 << w)})
            for op in ("zext", "sext", "rotl", "rotr"):
                sub = [r for r in rows if r[0] == op and r[1] == w]
                self.assertEqual(
                    {r[2][0] for r in sub}, set(range(w + 2)))
            sub = [r for r in rows if r[0] == "repeat" and r[1] == w]
            self.assertEqual({r[2][0] for r in sub}, set(range(1, w + 2)))
            sub = [r for r in rows if r[0] == "extract" and r[1] == w]
            self.assertEqual(
                {(r[2][0], r[2][1]) for r in sub},
                {(i, j) for i in range(w) for j in range(i + 1)})

    def test_concat_pairs_cover_every_small_width_pair(self):
        rows = list(shp.all_rows())
        pairs = {(r[2][0]) for r in rows if r[0] == "concat" and r[1] <= 4
                 and r[2][0] <= 4}
        self.assertEqual(pairs, set(shp.WIDTHS_SMALL))
        for (m, n) in [(m, n) for m in shp.WIDTHS_SMALL
                       for n in shp.WIDTHS_SMALL]:
            sub = [r for r in rows if r[0] == "concat" and r[1] == m
                   and r[2] == (n,)]
            self.assertEqual(len(sub), (1 << m) * (1 << n))

    def test_wide_rows_present_at_every_edge_width(self):
        rows = list(shp.all_rows())
        for w in shp.WIDTHS_WIDE:
            for op in (shp.UNARY_OPS + shp.BINARY_OPS +
                       ("concat", "extract")):
                self.assertTrue(any(r[0] == op and r[1] == w for r in rows),
                                (op, w))
            for op in ("repeat", "zext", "sext", "rotl", "rotr"):
                self.assertTrue(any(r[0] == op and r[1] == w for r in rows),
                                (op, w))

    def test_operand_ranges(self):
        for op, w, params, ops in shp.all_rows():
            self.assertEqual(len(ops), len(shp._operand_widths(op, w, params)))
            for value, ow in zip(ops, shp._operand_widths(op, w, params)):
                self.assertTrue(0 <= value < (1 << ow))


class FixtureLifecycleTests(unittest.TestCase):
    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory()
        self.tmp = Path(self._tmp.name)
        self.fixture = self.tmp / "fixture.tsv"

    def tearDown(self):
        self._tmp.cleanup()

    def test_generate_twice_byte_identical(self):
        first = self.tmp / "first.tsv"
        second = self.tmp / "second.tsv"
        shp.generate(first, META)
        shp.generate(second, META)
        self.assertEqual(first.read_bytes(), second.read_bytes())

    def test_check_passes_on_generated(self):
        shp.generate(self.fixture, META)
        self.assertEqual(shp.check(self.fixture), [])

    def test_header_records_tool_and_solver_digests(self):
        shp.generate(self.fixture, META)
        header, _rows = shp.parse_fixture(self.fixture.read_text())
        self.assertEqual(header["tool_sha256"], shp.tool_sha256())
        self.assertEqual(header["rows"], "4638")
        self.assertEqual(header["cvc5_sha256"], "0" * 64)
        self.assertEqual(header["z3_sha256"], "1" * 64)
        self.assertNotIn("cvc5_binary", header)
        self.assertNotIn("z3_binary", header)
        for value in header.values():
            self.assertNotIn(str(self.tmp), value)

    def test_check_fails_on_changed_value(self):
        shp.generate(self.fixture, META)
        lines = self.fixture.read_text().splitlines()
        data = [l for l in lines if l.startswith("bvand\t1\t")]
        target = next(l for l in data if l.split("\t")[3] == "0,1")
        fields = target.split("\t")
        fields[4] = "1"
        lines[lines.index(target)] = "\t".join(fields)
        self.fixture.write_text("\n".join(lines) + "\n")
        problems = shp.check(self.fixture)
        self.assertEqual(len(problems), 1)
        self.assertIn("bvand w=1", problems[0])

    def test_check_fails_on_missing_row(self):
        shp.generate(self.fixture, META)
        lines = self.fixture.read_text().splitlines()
        self.fixture.write_text("\n".join(lines[:-1]) + "\n")
        with self.assertRaises(shp.FixtureError) as ctx:
            shp.check(self.fixture)
        self.assertIn("missing row", str(ctx.exception))

    def test_check_fails_on_duplicated_row(self):
        shp.generate(self.fixture, META)
        lines = self.fixture.read_text().splitlines()
        lines[-1] = lines[-2]
        self.fixture.write_text("\n".join(lines) + "\n")
        with self.assertRaises(shp.FixtureError) as ctx:
            shp.check(self.fixture)
        self.assertIn("duplicated row", str(ctx.exception))

    def test_check_fails_on_reordered_rows(self):
        shp.generate(self.fixture, META)
        lines = self.fixture.read_text().splitlines()
        lines[-1], lines[-2] = lines[-2], lines[-1]
        self.fixture.write_text("\n".join(lines) + "\n")
        with self.assertRaises(shp.FixtureError) as ctx:
            shp.check(self.fixture)
        self.assertIn("deterministic order", str(ctx.exception))

    def test_malformed_rows_refused(self):
        shp.generate(self.fixture, META)
        lines = self.fixture.read_text().splitlines()
        data_start = lines.index("\t".join(shp.COLUMNS)) + 1
        good = lines[data_start]
        cases = {
            "wrong field count": good + "\textra",
            "unknown operator": "bvdiv\t" + good[6:],
            "width zero": good.replace("\t1\t", "\t0\t", 1),
            "width five": good.replace("\t1\t", "\t5\t", 1),
            "non-canonical operand": good.replace("\t0\t", "\t01\t", 1),
            "operand out of range": "bvnot\t2\t\t4\t3\t\t",
            "bad solver column": good[:-1] + "sat\t",
            "blank line": "",
        }
        for label, bad in cases.items():
            with self.subTest(label=label):
                mutated = lines[:data_start] + [bad] + lines[data_start + 1:]
                self.fixture.write_text("\n".join(mutated) + "\n")
                with self.assertRaises(shp.FixtureError):
                    shp.parse_fixture(self.fixture.read_text())

    def test_check_refuses_unpinned_tool(self):
        shp.generate(self.fixture, META)
        lines = self.fixture.read_text().splitlines()
        for i, line in enumerate(lines):
            if line.startswith("# tool_sha256:"):
                lines[i] = "# tool_sha256: " + "f" * 64
        self.fixture.write_text("\n".join(lines) + "\n")
        problems = shp.check(self.fixture)
        self.assertTrue(any("tool_sha256" in p for p in problems))

    def test_confirm_solver_missing_binary_marks_unverified(self):
        shp.generate(self.fixture, META)
        text = self.fixture.read_text()
        rows = shp.parse_fixture(text)[1]
        new_text, stats, disagree, reasons = shp.confirm_solver(
            "cvc5", rows, text, {}, self.tmp / "logs", None)
        self.assertEqual(stats["unverified"], len(rows))
        self.assertEqual(disagree, [])
        self.assertEqual(reasons, {"absent": len(rows)})
        new_lines = new_text.splitlines()
        col = new_lines.index("\t".join(shp.COLUMNS))
        for line in new_lines[col + 1:]:
            self.assertEqual(line.split("\t")[5], "unverified")


class ScriptTests(unittest.TestCase):
    def test_terms_match_the_theory(self):
        self.assertEqual(
            shp.term("bvnot", 2, (), (3,)),
            "(bvnot (_ bv3 2))")
        self.assertEqual(
            shp.term("bvcomp", 3, (), (7, 7)),
            "(bvcomp (_ bv7 3) (_ bv7 3))")
        self.assertEqual(
            shp.term("concat", 2, (1,), (2, 1)),
            "(concat (_ bv2 2) (_ bv1 1))")
        self.assertEqual(
            shp.term("extract", 4, (2, 1), (11,)),
            "((_ extract 2 1) (_ bv11 4))")
        self.assertEqual(
            shp.term("repeat", 1, (3,), (1,)),
            "((_ repeat 3) (_ bv1 1))")
        self.assertEqual(
            shp.term("zext", 3, (2,), (5,)),
            "((_ zero_extend 2) (_ bv5 3))")
        self.assertEqual(
            shp.term("sext", 2, (2,), (3,)),
            "((_ sign_extend 2) (_ bv3 2))")
        self.assertEqual(
            shp.term("rotl", 4, (5,), (3,)),
            "((_ rotate_left 5) (_ bv3 4))")
        self.assertEqual(
            shp.term("rotr", 4, (1,), (1,)),
            "((_ rotate_right 1) (_ bv1 4))")
        self.assertEqual(
            shp.term("bvand", 2, (), (3, 1)),
            "(bvand (_ bv3 2) (_ bv1 2))")

    def test_assertions_name_the_result_width(self):
        self.assertEqual(
            shp.assertion("concat", 2, (1,), (2, 1)),
            "(= (concat (_ bv2 2) (_ bv1 1)) (_ bv5 3))")
        self.assertEqual(
            shp.assertion("bvcomp", 2, (), (5, 3)),
            "(= (bvcomp (_ bv5 2) (_ bv3 2)) (_ bv0 1))")
        self.assertEqual(
            shp.assertion("extract", 4, (2, 1), (11,)),
            "(= ((_ extract 2 1) (_ bv11 4)) (_ bv1 2))")

    def test_script_pushes_pops_per_row(self):
        rows = [((1,), (3,)), ((1,), (2,))]
        text = shp.script_for("rotl", 2, rows)
        lines = text.splitlines()
        self.assertEqual(lines[0], "(set-logic QF_BV)")
        self.assertEqual(lines[-1], "(exit)")
        self.assertEqual(lines.count("(push 1)"), 2)
        self.assertEqual(lines.count("(pop 1)"), 2)
        self.assertEqual(lines.count("(check-sat)"), 2)
        self.assertIn("(assert (= ((_ rotate_left 1) (_ bv3 2)) (_ bv3 2)))",
                      lines)
        self.assertIn("(assert (= ((_ rotate_left 1) (_ bv2 2)) (_ bv1 2)))",
                      lines)


if __name__ == "__main__":
    unittest.main()
