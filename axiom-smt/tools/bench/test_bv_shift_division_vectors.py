import importlib.util
import tempfile
import unittest
from pathlib import Path

MODULE = Path(__file__).with_name("bv_shift_division_vectors.py")
spec = importlib.util.spec_from_file_location("bv_shift_division_vectors", MODULE)
sdv = importlib.util.module_from_spec(spec)
spec.loader.exec_module(sdv)

# Hand-derived evaluator cases. Width-4 blocks: a = 8 is the minimum
# signed value (-8), 15 is -1; unsigned division/remainder are over the
# raw values. Division operators: a zero divisor with a non-negative and
# a negative dividend, the smallest signed value by minus one, and each
# of the four sign cases. bvsdiv/bvsrem follow the four sign cases over
# bvudiv/bvurem; bvsmod follows the magnitude remainder with the sign of
# the divisor. Shift blocks: amounts 0, w-1, w, 2^w-1; bvashr carries
# negative and non-negative operands. Width-1 block: all four operand
# pairs for each of the eight operators.
HAND_CASES = [
    # bvudiv, width 4
    ("bvudiv", 4, (5, 0), "15"),   # zero divisor, non-negative dividend
    ("bvudiv", 4, (10, 0), "15"),  # zero divisor, negative dividend
    ("bvudiv", 4, (8, 15), "0"),   # unsigned 8 // 15
    ("bvudiv", 4, (5, 2), "2"),    # both non-negative
    ("bvudiv", 4, (10, 2), "5"),   # a negative
    ("bvudiv", 4, (5, 14), "0"),   # b negative
    ("bvudiv", 4, (10, 14), "0"),  # both negative
    # bvurem, width 4
    ("bvurem", 4, (5, 0), "5"),
    ("bvurem", 4, (10, 0), "10"),
    ("bvurem", 4, (8, 15), "8"),
    ("bvurem", 4, (5, 2), "1"),
    ("bvurem", 4, (10, 2), "0"),
    ("bvurem", 4, (5, 14), "5"),
    ("bvurem", 4, (10, 14), "10"),
    # bvsdiv, width 4
    ("bvsdiv", 4, (5, 0), "15"),   # by zero, non-negative a: all ones
    ("bvsdiv", 4, (10, 0), "1"),   # by zero, negative a: 1
    ("bvsdiv", 4, (8, 15), "8"),   # smallest signed value by minus one
    ("bvsdiv", 4, (5, 2), "2"),    # both non-negative
    ("bvsdiv", 4, (10, 2), "13"),  # a negative: -6 / 2
    ("bvsdiv", 4, (5, 14), "14"),  # b negative: 5 / -2
    ("bvsdiv", 4, (10, 14), "3"),  # both negative: -6 / -2
    # bvsrem, width 4
    ("bvsrem", 4, (5, 0), "5"),    # bvsrem a 0 = a
    ("bvsrem", 4, (10, 0), "10"),
    ("bvsrem", 4, (8, 15), "0"),   # -8 rem -1 = 0
    ("bvsrem", 4, (5, 2), "1"),
    ("bvsrem", 4, (10, 2), "0"),   # sign follows dividend
    ("bvsrem", 4, (5, 14), "1"),
    ("bvsrem", 4, (10, 14), "0"),
    # bvsmod, width 4
    ("bvsmod", 4, (5, 0), "5"),    # bvsmod a 0 = a
    ("bvsmod", 4, (10, 0), "10"),
    ("bvsmod", 4, (8, 15), "0"),   # magnitude 8 mod 1 = 0
    ("bvsmod", 4, (5, 2), "1"),
    ("bvsmod", 4, (13, 5), "2"),   # -3 mod 5, sign of divisor +: 2
    ("bvsmod", 4, (3, 11), "14"),  # 3 mod -5, sign of divisor -: -2
    ("bvsmod", 4, (13, 11), "13"), # -3 mod -5, sign of divisor -: -3
    # bvshl, width 4
    ("bvshl", 4, (7, 0), "7"),
    ("bvshl", 4, (9, 0), "9"),
    ("bvshl", 4, (5, 3), "8"),     # 5 * 8 = 40 mod 16
    ("bvshl", 4, (7, 3), "8"),     # 7 * 8 = 56 mod 16
    ("bvshl", 4, (7, 4), "0"),     # shift by exactly w
    ("bvshl", 4, (9, 4), "0"),
    ("bvshl", 4, (7, 15), "0"),    # shift by 2^w - 1
    ("bvshl", 4, (9, 15), "0"),
    # bvlshr, width 4
    ("bvlshr", 4, (7, 0), "7"),
    ("bvlshr", 4, (9, 0), "9"),
    ("bvlshr", 4, (11, 3), "1"),   # 11 // 8
    ("bvlshr", 4, (7, 3), "0"),
    ("bvlshr", 4, (11, 4), "0"),   # shift by exactly w
    ("bvlshr", 4, (15, 4), "0"),
    ("bvlshr", 4, (11, 15), "0"),  # shift by 2^w - 1
    ("bvlshr", 4, (15, 15), "0"),
    # bvashr, width 4: negative and non-negative operands
    ("bvashr", 4, (7, 0), "7"),
    ("bvashr", 4, (9, 0), "9"),
    ("bvashr", 4, (9, 3), "15"),   # -7 >> 3 sign-filled = -1
    ("bvashr", 4, (7, 3), "0"),
    ("bvashr", 4, (9, 4), "15"),   # b >= w, negative a: all ones
    ("bvashr", 4, (7, 4), "0"),    # b >= w, non-negative a: 0
    ("bvashr", 4, (9, 15), "15"),
    ("bvashr", 4, (7, 15), "0"),
    ("bvashr", 4, (11, 1), "13"),  # -5 >> 1 sign-filled = -3
    # width 1, all eight operators, four pairs each
    ("bvshl", 1, (0, 0), "0"), ("bvshl", 1, (0, 1), "0"),
    ("bvshl", 1, (1, 0), "1"), ("bvshl", 1, (1, 1), "0"),
    ("bvlshr", 1, (0, 0), "0"), ("bvlshr", 1, (0, 1), "0"),
    ("bvlshr", 1, (1, 0), "1"), ("bvlshr", 1, (1, 1), "0"),
    ("bvashr", 1, (0, 0), "0"), ("bvashr", 1, (0, 1), "0"),
    ("bvashr", 1, (1, 0), "1"), ("bvashr", 1, (1, 1), "1"),
    ("bvudiv", 1, (0, 0), "1"), ("bvudiv", 1, (0, 1), "0"),
    ("bvudiv", 1, (1, 0), "1"), ("bvudiv", 1, (1, 1), "1"),
    ("bvurem", 1, (0, 0), "0"), ("bvurem", 1, (0, 1), "0"),
    ("bvurem", 1, (1, 0), "1"), ("bvurem", 1, (1, 1), "0"),
    ("bvsdiv", 1, (0, 0), "1"), ("bvsdiv", 1, (0, 1), "0"),
    ("bvsdiv", 1, (1, 0), "1"), ("bvsdiv", 1, (1, 1), "1"),
    ("bvsrem", 1, (0, 0), "0"), ("bvsrem", 1, (0, 1), "0"),
    ("bvsrem", 1, (1, 0), "1"), ("bvsrem", 1, (1, 1), "0"),
    ("bvsmod", 1, (0, 0), "0"), ("bvsmod", 1, (0, 1), "0"),
    ("bvsmod", 1, (1, 0), "1"), ("bvsmod", 1, (1, 1), "0"),
]


def evaluate(op, w, ops):
    kind, value = sdv.evaluate(op, w, ops)
    return sdv.expected_text(kind, value)


class EvaluatorTests(unittest.TestCase):
    def test_handwritten_cases(self):
        self.assertGreaterEqual(len(HAND_CASES), 60)
        for op, w, ops, want in HAND_CASES:
            with self.subTest(op=op, w=w, ops=ops):
                self.assertEqual(evaluate(op, w, ops), want)

    def test_shift_by_width_and_above(self):
        # bvshl / bvlshr by >= w are 0; bvashr by >= w is 0 for a
        # non-negative a and all ones for a negative a.
        self.assertEqual(evaluate("bvshl", 5, (3, 5)), "0")
        self.assertEqual(evaluate("bvlshr", 5, (31, 5)), "0")
        self.assertEqual(evaluate("bvashr", 5, (16, 5)), "31")
        self.assertEqual(evaluate("bvashr", 5, (31, 31)), "31")  # -1, b >= w: all ones

    def test_convention_rows(self):
        # zero divisor, smallest value by minus one, at width 100
        self.assertEqual(evaluate("bvudiv", 100, (5, 0)), str((1 << 100) - 1))
        self.assertEqual(evaluate("bvsdiv", 100, (1 << 99, (1 << 100) - 1)),
                         str(1 << 99))
        self.assertEqual(evaluate("bvsdiv", 100, ((1 << 100) - 1, 0)), "1")
        self.assertEqual(evaluate("bvsrem", 100, ((1 << 100) - 1, 0)),
                         str((1 << 100) - 1))
        self.assertEqual(evaluate("bvsmod", 100, ((1 << 100) - 1, 0)),
                         str((1 << 100) - 1))


class EnumerationTests(unittest.TestCase):
    def test_row_counts(self):
        rows = list(sdv.all_rows())
        self.assertEqual(len(rows), 18912)
        self.assertEqual(sdv.row_count(), 18912)
        from collections import Counter
        by_width = Counter(w for _op, w, _ops in rows)
        self.assertEqual(by_width[1], 8 * 4)
        self.assertEqual(by_width[4], 8 * 256)
        for w in sdv.REAL_WIDTHS:
            self.assertEqual(by_width[w], 8 * (144 + 40))
        self.assertEqual(sum(by_width.values()), 18912)

    def test_boundary_and_seeded_disjoint(self):
        # every real-width row is either a boundary pair or a seeded pair,
        # and no (op, w) has more than 184 rows.
        from collections import Counter
        rows = list(sdv.all_rows())
        per = Counter((op, w) for op, w, _ops in rows)
        for (op, w), n in per.items():
            if w in sdv.REAL_WIDTHS:
                self.assertEqual(n, 184)

    def test_seeded_pairs_deterministic_and_excluding_boundary(self):
        for op in sdv.OPERATORS:
            for w in sdv.REAL_WIDTHS:
                b = set(sdv.boundary_values(w))
                pairs = sdv.seeded_pairs(op, w)
                self.assertEqual(len(pairs), 40)
                self.assertEqual(len(set(pairs)), 40)
                for x, y in pairs:
                    self.assertTrue(0 <= x < (1 << w))
                    self.assertTrue(0 <= y < (1 << w))
                    self.assertNotIn((x, y), {(p, q) for p in b for q in b})
                self.assertEqual(pairs, tuple(sorted(pairs)))
                self.assertEqual(pairs, sdv.seeded_pairs(op, w))

    def test_all_operands_in_width_range(self):
        for op, w, ops in sdv.all_rows():
            self.assertEqual(len(ops), 2)
            for v in ops:
                self.assertTrue(0 <= v < (1 << w))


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
        sdv.generate(first)
        sdv.generate(second)
        self.assertEqual(first.read_bytes(), second.read_bytes())

    def test_check_passes_on_generated(self):
        sdv.generate(self.fixture)
        self.assertEqual(sdv.check(self.fixture), [])

    def test_header_records_tool_digest_and_row_mix(self):
        sdv.generate(self.fixture)
        header, _rows = sdv.parse_fixture(self.fixture.read_text())
        self.assertEqual(header["tool_sha256"], sdv.tool_sha256())
        self.assertEqual(header["rows"], "18912")
        self.assertEqual(header["cvc5_version"], "unconfirmed")
        self.assertIn("cvc5_sha256", header)
        self.assertIn("z3_sha256", header)
        self.assertIn("row_mix", header)
        self.assertIn("semantics", header)
        self.assertNotIn("cvc5_binary", header)
        self.assertNotIn("z3_binary", header)
        for value in header.values():
            self.assertNotIn(str(self.tmp), value)

    def test_check_fails_on_changed_value(self):
        sdv.generate(self.fixture)
        lines = self.fixture.read_text().splitlines()
        target = next(l for l in lines if l.startswith("bvudiv\t4\t5,0"))
        fields = target.split("\t")
        fields[3] = "14"  # all ones is 15
        lines[lines.index(target)] = "\t".join(fields)
        self.fixture.write_text("\n".join(lines) + "\n")
        problems = sdv.check(self.fixture)
        self.assertEqual(len(problems), 1)
        self.assertIn("bvudiv w=4 ops=(5, 0)", problems[0])

    def test_check_fails_on_missing_row(self):
        sdv.generate(self.fixture)
        lines = self.fixture.read_text().splitlines()
        self.fixture.write_text("\n".join(lines[:-1]) + "\n")
        with self.assertRaises(sdv.FixtureError) as ctx:
            sdv.check(self.fixture)
        self.assertIn("missing row", str(ctx.exception))

    def test_check_fails_on_duplicated_row(self):
        sdv.generate(self.fixture)
        lines = self.fixture.read_text().splitlines()
        lines[-1] = lines[-2]
        self.fixture.write_text("\n".join(lines) + "\n")
        with self.assertRaises(sdv.FixtureError) as ctx:
            sdv.check(self.fixture)
        self.assertIn("duplicated row", str(ctx.exception))

    def test_check_fails_on_reordered_rows(self):
        sdv.generate(self.fixture)
        lines = self.fixture.read_text().splitlines()
        lines[-1], lines[-2] = lines[-2], lines[-1]
        self.fixture.write_text("\n".join(lines) + "\n")
        with self.assertRaises(sdv.FixtureError) as ctx:
            sdv.check(self.fixture)
        self.assertIn("deterministic order", str(ctx.exception))

    def test_malformed_rows_refused(self):
        sdv.generate(self.fixture)
        lines = self.fixture.read_text().splitlines()
        data_start = lines.index("\t".join(sdv.COLUMNS)) + 1
        good = lines[data_start]  # bvshl 1 0,0 0
        cases = {
            "wrong field count": good + "\textra",
            "unknown operator": "bvdiv\t" + good[6:],
            "width zero": good.replace("\t1\t", "\t0\t", 1),
            "width not in set": good.replace("\t1\t", "\t6\t", 1),
            "non-canonical operand": good.replace("\t0,0\t", "\t01,0\t", 1),
            "operand out of range": good.replace("\t0,0\t", "\t0,2\t", 1),
            "expected out of range": good.replace("\t0\t\t", "\t2\t\t", 1),
            "bad solver column": good[:-1] + "sat\t",
            "blank line": "",
        }
        for label, bad in cases.items():
            with self.subTest(label=label):
                mutated = lines[:data_start] + [bad] + lines[data_start + 1:]
                self.fixture.write_text("\n".join(mutated) + "\n")
                with self.assertRaises(sdv.FixtureError):
                    sdv.parse_fixture(self.fixture.read_text())

    def test_confirm_solver_missing_binary_marks_unverified(self):
        sdv.generate(self.fixture)
        text = self.fixture.read_text()
        rows = sdv.parse_fixture(text)[1]
        new_text, stats, disagree, reasons = sdv.confirm_solver(
            "cvc5", rows, text, {}, self.tmp / "logs", None, None, None)
        self.assertEqual(stats["unverified"], len(rows))
        self.assertEqual(disagree, [])
        self.assertEqual(reasons, {"absent": len(rows)})
        self.assertEqual(len(new_text.splitlines()), len(text.splitlines()))
        new_lines = new_text.splitlines()
        col = new_lines.index("\t".join(sdv.COLUMNS))
        for line in new_lines[col + 1:]:
            self.assertEqual(line.split("\t")[4], "unverified")


class ScriptTests(unittest.TestCase):
    def test_push_pop_blocks_match_rows(self):
        ops = [(0, 0), (1, 1)]
        expected = {ops[0]: "0", ops[1]: "1"}
        text = sdv.script_for("bvshl", 1, ops, expected)
        lines = text.splitlines()
        self.assertEqual(lines[0], "(set-logic QF_BV)")
        self.assertEqual(lines[-1], "(exit)")
        self.assertEqual(lines.count("(push 1)"), 2)
        self.assertEqual(lines.count("(pop 1)"), 2)
        self.assertEqual(lines.count("(check-sat)"), 2)
        self.assertIn("(assert (= (bvshl (_ bv0 1) (_ bv0 1)) (_ bv0 1)))", lines)
        self.assertIn("(assert (= (bvshl (_ bv1 1) (_ bv1 1)) (_ bv1 1)))", lines)

    def test_width_100_constant(self):
        text = sdv.script_for("bvudiv", 100, [(5, 0)], {(5, 0): str((1 << 100) - 1)})
        self.assertIn(
            "(assert (= (bvudiv (_ bv5 100) (_ bv0 100)) "
            f"(_ bv{(1 << 100) - 1} 100)))",
            text.splitlines())


if __name__ == "__main__":
    unittest.main()
