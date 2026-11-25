import importlib.util
import tempfile
import unittest
from pathlib import Path

MODULE = Path(__file__).with_name("bv_reference_vectors.py")
spec = importlib.util.spec_from_file_location("bv_reference_vectors", MODULE)
bvref = importlib.util.module_from_spec(spec)
spec.loader.exec_module(bvref)

# Hand-derived evaluator cases. Width-1 block is the specification's width-1
# overflow-and-comparison table for bits a, b: ult = not a and b,
# slt = a and not b, ule = not a or b, sle = a or not b, add = a xor b,
# uaddo = saddo = a and b, nego = a, usubo = ssubo = not a and b,
# umulo = false, smulo = a and b, sdivo = a and b (x = min and y = -1, the
# only width-1 case; division by zero is false per SMT-LIB and both
# reference solvers). Width-2/3 blocks spot-check carries and signed
# boundaries; width-4 block covers minimum (8) and maximum (7) signed,
# zero and all ones.
HAND_CASES = [
    # width 1, four pairs (a, b)
    ("bvadd", 1, (0, 0), "0"), ("bvadd", 1, (0, 1), "1"),
    ("bvadd", 1, (1, 0), "1"), ("bvadd", 1, (1, 1), "0"),
    ("bvult", 1, (0, 0), "false"), ("bvult", 1, (0, 1), "true"),
    ("bvult", 1, (1, 0), "false"), ("bvult", 1, (1, 1), "false"),
    ("bvule", 1, (0, 0), "true"), ("bvule", 1, (0, 1), "true"),
    ("bvule", 1, (1, 0), "false"), ("bvule", 1, (1, 1), "true"),
    ("bvugt", 1, (0, 0), "false"), ("bvugt", 1, (0, 1), "false"),
    ("bvugt", 1, (1, 0), "true"), ("bvugt", 1, (1, 1), "false"),
    ("bvuge", 1, (0, 0), "true"), ("bvuge", 1, (0, 1), "false"),
    ("bvuge", 1, (1, 0), "true"), ("bvuge", 1, (1, 1), "true"),
    ("bvslt", 1, (0, 0), "false"), ("bvslt", 1, (0, 1), "false"),
    ("bvslt", 1, (1, 0), "true"), ("bvslt", 1, (1, 1), "false"),
    ("bvsle", 1, (0, 0), "true"), ("bvsle", 1, (0, 1), "false"),
    ("bvsle", 1, (1, 0), "true"), ("bvsle", 1, (1, 1), "true"),
    ("bvsgt", 1, (0, 0), "false"), ("bvsgt", 1, (0, 1), "true"),
    ("bvsgt", 1, (1, 0), "false"), ("bvsgt", 1, (1, 1), "false"),
    ("bvsge", 1, (0, 0), "true"), ("bvsge", 1, (0, 1), "true"),
    ("bvsge", 1, (1, 0), "false"), ("bvsge", 1, (1, 1), "true"),
    ("bvuaddo", 1, (0, 0), "false"), ("bvuaddo", 1, (0, 1), "false"),
    ("bvuaddo", 1, (1, 0), "false"), ("bvuaddo", 1, (1, 1), "true"),
    ("bvsaddo", 1, (0, 0), "false"), ("bvsaddo", 1, (0, 1), "false"),
    ("bvsaddo", 1, (1, 0), "false"), ("bvsaddo", 1, (1, 1), "true"),
    ("bvusubo", 1, (0, 0), "false"), ("bvusubo", 1, (0, 1), "true"),
    ("bvusubo", 1, (1, 0), "false"), ("bvusubo", 1, (1, 1), "false"),
    ("bvssubo", 1, (0, 0), "false"), ("bvssubo", 1, (0, 1), "true"),
    ("bvssubo", 1, (1, 0), "false"), ("bvssubo", 1, (1, 1), "false"),
    ("bvumulo", 1, (0, 0), "false"), ("bvumulo", 1, (0, 1), "false"),
    ("bvumulo", 1, (1, 0), "false"), ("bvumulo", 1, (1, 1), "false"),
    ("bvsmulo", 1, (0, 0), "false"), ("bvsmulo", 1, (0, 1), "false"),
    ("bvsmulo", 1, (1, 0), "false"), ("bvsmulo", 1, (1, 1), "true"),
    ("bvsdivo", 1, (0, 0), "false"), ("bvsdivo", 1, (0, 1), "false"),
    ("bvsdivo", 1, (1, 0), "false"), ("bvsdivo", 1, (1, 1), "true"),
    ("bvequal", 1, (0, 0), "true"), ("bvequal", 1, (0, 1), "false"),
    ("bvequal", 1, (1, 0), "false"), ("bvequal", 1, (1, 1), "true"),
    ("bvdistinct", 1, (0, 0), "false"), ("bvdistinct", 1, (0, 1), "true"),
    ("bvdistinct", 1, (1, 0), "true"), ("bvdistinct", 1, (1, 1), "false"),
    ("bvneg", 1, (0,), "0"), ("bvneg", 1, (1,), "1"),
    ("bvnego", 1, (0,), "false"), ("bvnego", 1, (1,), "true"),
    # width 2
    ("bvneg", 2, (3,), "1"), ("bvneg", 2, (2,), "2"),
    ("bvnego", 2, (2,), "true"), ("bvnego", 2, (3,), "false"),
    ("bvsaddo", 2, (1, 1), "true"), ("bvsaddo", 2, (3, 1), "false"),
    ("bvsaddo", 2, (2, 3), "true"),  # -2 + -1 = -3 < -2
    ("bvuaddo", 2, (3, 1), "true"), ("bvuaddo", 2, (1, 1), "false"),
    ("bvusubo", 2, (1, 2), "true"), ("bvusubo", 2, (2, 1), "false"),
    ("bvssubo", 2, (1, 3), "true"),  # 1 - (-1) = 2 > 1
    ("bvssubo", 2, (3, 1), "false"),  # -1 - 1 = -2 fits
    ("bvmul", 2, (3, 3), "1"),
    ("bvumulo", 2, (3, 3), "true"), ("bvsmulo", 2, (3, 3), "false"),
    ("bvslt", 2, (2, 1), "true"),  # -2 < 1
    ("bvult", 2, (2, 3), "true"),
    # width 3
    ("bvsaddo", 3, (4, 4), "true"),  # -4 + -4 = -8 < -4
    ("bvsaddo", 3, (4, 3), "false"),  # -4 + 3 = -1
    ("bvsmulo", 3, (3, 5), "true"),  # 3 * -3 = -9 < -4
    ("bvmul", 3, (3, 5), "7"),
    ("bvssubo", 3, (4, 2), "true"),  # -4 - 2 = -6 < -4
    ("bvneg", 3, (4,), "4"), ("bvnego", 3, (4,), "true"),
    # width 4 boundaries: min signed 8, max signed 7, zero, all ones
    ("bvneg", 4, (8,), "8"), ("bvneg", 4, (15,), "1"),
    ("bvneg", 4, (0,), "0"), ("bvneg", 4, (1,), "15"),
    ("bvneg", 4, (7,), "9"),
    ("bvnego", 4, (8,), "true"), ("bvnego", 4, (7,), "false"),
    ("bvnego", 4, (0,), "false"), ("bvnego", 4, (15,), "false"),
    ("bvadd", 4, (7, 1), "8"), ("bvsaddo", 4, (7, 1), "true"),
    ("bvuaddo", 4, (7, 1), "false"),
    ("bvuaddo", 4, (15, 1), "true"), ("bvsaddo", 4, (15, 1), "false"),
    ("bvsaddo", 4, (8, 15), "true"),  # min + (-1)
    ("bvsaddo", 4, (7, 7), "true"),  # 14 > 7
    ("bvsaddo", 4, (0, 0), "false"),
    ("bvsub", 4, (0, 1), "15"), ("bvusubo", 4, (0, 1), "true"),
    ("bvusubo", 4, (1, 0), "false"), ("bvssubo", 4, (0, 1), "false"),
    ("bvssubo", 4, (7, 8), "true"),  # 7 - (-8) = 15
    ("bvssubo", 4, (8, 7), "true"),  # -8 - 7 = -15
    ("bvssubo", 4, (0, 15), "false"),  # 0 - (-1) = 1 fits
    ("bvmul", 4, (7, 7), "1"), ("bvsmulo", 4, (7, 7), "true"),
    ("bvmul", 4, (8, 2), "0"), ("bvsmulo", 4, (8, 2), "true"),
    ("bvumulo", 4, (8, 2), "true"), ("bvumulo", 4, (7, 7), "true"),
    ("bvmul", 4, (15, 3), "13"), ("bvsmulo", 4, (15, 3), "false"),
    ("bvslt", 4, (15, 0), "true"), ("bvult", 4, (15, 0), "false"),
    ("bvslt", 4, (8, 7), "true"), ("bvult", 4, (8, 7), "false"),
    ("bvsge", 4, (7, 8), "true"), ("bvuge", 4, (7, 8), "false"),
    ("bvule", 4, (8, 7), "false"), ("bvsgt", 4, (8, 7), "false"),
    ("bvsle", 4, (8, 15), "true"), ("bvsle", 4, (15, 8), "false"),
    ("bvequal", 4, (8, 8), "true"), ("bvdistinct", 4, (8, 8), "false"),
    ("bvdistinct", 4, (7, 8), "true"), ("bvslt", 4, (0, 0), "false"),
    ("bvuge", 4, (15, 0), "true"),
    ("bvsdivo", 4, (8, 15), "true"),  # min / -1
    ("bvsdivo", 4, (8, 1), "false"),
    ("bvsdivo", 4, (0, 0), "false"),  # division by zero is false
    ("bvsdivo", 4, (7, 0), "false"), ("bvsdivo", 4, (3, 0), "false"),
    ("bvsdivo", 4, (7, 15), "false"), ("bvsdivo", 4, (15, 1), "false"),
    ("bvuaddo", 4, (0, 15), "false"),
]


def evaluate(op, w, ops):
    kind, value = bvref.evaluate(op, w, ops)
    return bvref.expected_text(kind, value)


class EvaluatorTests(unittest.TestCase):
    def test_handwritten_cases(self):
        self.assertGreaterEqual(len(HAND_CASES), 40)
        for op, w, ops, want in HAND_CASES:
            with self.subTest(op=op, w=w, ops=ops):
                self.assertEqual(evaluate(op, w, ops), want)

    def test_unsigned_and_signed_split(self):
        # 8 > 7 unsigned, -8 < -7 signed, at width 4.
        self.assertEqual(evaluate("bvugt", 4, (8, 7)), "true")
        self.assertEqual(evaluate("bvslt", 4, (8, 7)), "true")


class EnumerationTests(unittest.TestCase):
    def test_row_counts(self):
        rows = list(bvref.all_rows())
        self.assertEqual(len(rows), 6860)
        by_width = {w: 0 for w in bvref.WIDTHS}
        by_op = {}
        for op, w, ops in rows:
            by_width[w] += 1
            by_op[op] = by_op.get(op, 0) + 1
        self.assertEqual(by_width, {1: 84, 2: 328, 3: 1296, 4: 5152})
        for op in bvref.UNARY_OPS:
            self.assertEqual(by_op[op], 2 + 4 + 8 + 16)
        for op in bvref.BINARY_OPS:
            self.assertEqual(by_op[op], 4 + 16 + 64 + 256)

    def test_fixture_rows_are_full_width_range(self):
        for op, w, ops in bvref.all_rows():
            arity = 1 if op in bvref.UNARY_OPS else 2
            self.assertEqual(len(ops), arity)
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
        bvref.generate(first)
        bvref.generate(second)
        self.assertEqual(first.read_bytes(), second.read_bytes())

    def test_check_passes_on_generated(self):
        bvref.generate(self.fixture)
        self.assertEqual(bvref.check(self.fixture), [])

    def test_header_records_tool_digest(self):
        bvref.generate(self.fixture)
        header, _rows = bvref.parse_fixture(self.fixture.read_text())
        self.assertEqual(header["tool_sha256"], bvref.tool_sha256())
        self.assertEqual(header["rows"], "6860")
        self.assertEqual(header["cvc5_version"], "unconfirmed")
        self.assertIn("cvc5_sha256", header)
        self.assertIn("z3_sha256", header)
        self.assertNotIn("cvc5_binary", header)
        self.assertNotIn("z3_binary", header)
        self.assertTrue(header["expansions"].startswith("none"))
        for value in header.values():
            self.assertNotIn(str(self.tmp), value)

    def test_check_fails_on_changed_value(self):
        bvref.generate(self.fixture)
        lines = self.fixture.read_text().splitlines()
        # first bvadd width-1 row: (0, 1) -> 1
        data = [l for l in lines if l.startswith("bvadd\t1\t")]
        target = next(l for l in data if l.split("\t")[2] == "0,1")
        fields = target.split("\t")
        fields[3] = "0"
        lines[lines.index(target)] = "\t".join(fields)
        self.fixture.write_text("\n".join(lines) + "\n")
        problems = bvref.check(self.fixture)
        self.assertEqual(len(problems), 1)
        self.assertIn("bvadd w=1 ops=(0, 1)", problems[0])

    def test_check_fails_on_missing_row(self):
        bvref.generate(self.fixture)
        lines = self.fixture.read_text().splitlines()
        self.fixture.write_text("\n".join(lines[:-1]) + "\n")
        with self.assertRaises(bvref.FixtureError) as ctx:
            bvref.check(self.fixture)
        self.assertIn("missing row", str(ctx.exception))

    def test_check_fails_on_duplicated_row(self):
        bvref.generate(self.fixture)
        lines = self.fixture.read_text().splitlines()
        lines[-1] = lines[-2]  # replace last row with its predecessor
        self.fixture.write_text("\n".join(lines) + "\n")
        with self.assertRaises(bvref.FixtureError) as ctx:
            bvref.check(self.fixture)
        self.assertIn("duplicated row", str(ctx.exception))

    def test_check_fails_on_reordered_rows(self):
        bvref.generate(self.fixture)
        lines = self.fixture.read_text().splitlines()
        lines[-1], lines[-2] = lines[-2], lines[-1]
        self.fixture.write_text("\n".join(lines) + "\n")
        with self.assertRaises(bvref.FixtureError) as ctx:
            bvref.check(self.fixture)
        self.assertIn("deterministic order", str(ctx.exception))

    def test_malformed_rows_refused(self):
        bvref.generate(self.fixture)
        lines = self.fixture.read_text().splitlines()
        data_start = lines.index("\t".join(bvref.COLUMNS)) + 1
        good = lines[data_start]
        cases = {
            "wrong field count": good + "\textra",
            "unknown operator": "bvdiv\t" + good[6:],
            "width zero": good.replace("\t1\t", "\t0\t", 1),
            "width five": good.replace("\t1\t", "\t5\t", 1),
            "non-canonical operand": good.replace("\t0\t", "\t01\t", 1),
            "expected out of range": good.replace("\t0\t\t", "\t2\t\t", 1),
            "boolean casing": self._boolean_row().replace("true", "True"),
            "bad solver column": good[:-1] + "sat\t",
            "blank line": "",
        }
        for label, bad in cases.items():
            with self.subTest(label=label):
                mutated = lines[:data_start] + [bad] + lines[data_start + 1:]
                self.fixture.write_text("\n".join(mutated) + "\n")
                with self.assertRaises(bvref.FixtureError):
                    bvref.parse_fixture(self.fixture.read_text())

    def test_confirm_solver_missing_binary_marks_unverified(self):
        bvref.generate(self.fixture)
        text = self.fixture.read_text()
        rows = bvref.parse_fixture(text)[1]
        new_text, stats, disagree, reasons = bvref.confirm_solver(
            "cvc5", rows, text, {}, self.tmp / "logs", None)
        self.assertEqual(stats["unverified"], len(rows))
        self.assertEqual(disagree, [])
        self.assertEqual(reasons, {"absent": len(rows)})
        self.assertEqual(len(new_text.splitlines()), len(text.splitlines()))
        new_lines = new_text.splitlines()
        col = new_lines.index("\t".join(bvref.COLUMNS))
        for line in new_lines[col + 1:]:
            self.assertEqual(line.split("\t")[4], "unverified")

    def _boolean_row(self):
        for line in self.fixture.read_text().splitlines():
            if line.startswith("bvult\t1\t0,1\ttrue"):
                return line
        raise AssertionError("bvult width-1 row not found")


class ScriptTests(unittest.TestCase):
    def test_push_pop_blocks_match_rows(self):
        ops = [(a,) for a in range(2)]
        expected = {ops[0]: "0", ops[1]: "1"}
        text = bvref.script_for("bvneg", 1, ops, expected)
        lines = text.splitlines()
        self.assertEqual(lines[0], "(set-logic QF_BV)")
        self.assertEqual(lines[-1], "(exit)")
        self.assertEqual(lines.count("(push 1)"), 2)
        self.assertEqual(lines.count("(pop 1)"), 2)
        self.assertEqual(lines.count("(check-sat)"), 2)
        self.assertIn("(assert (= (bvneg (_ bv1 1)) (_ bv1 1)))", lines)

    def test_boolean_assertion_negated_when_false(self):
        text = bvref.script_for("bvnego", 4, [(7,)], {(7,): "false"})
        self.assertIn("(assert (not (bvnego (_ bv7 4))))", text.splitlines())

    def test_equality_uses_standard_syntax(self):
        text = bvref.script_for("bvequal", 2, [(1, 2)], {(1, 2): "false"})
        self.assertIn("(assert (not (= (_ bv1 2) (_ bv2 2))))", text.splitlines())
        text = bvref.script_for("bvdistinct", 2, [(1, 2)], {(1, 2): "true"})
        self.assertIn("(assert (distinct (_ bv1 2) (_ bv2 2)))", text.splitlines())



if __name__ == "__main__":
    unittest.main()
