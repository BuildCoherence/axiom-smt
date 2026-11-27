import importlib.util
import os
import stat
import tempfile
import unittest
from pathlib import Path

MODULE = Path(__file__).with_name("bv_wide_reference_vectors.py")
_spec = importlib.util.spec_from_file_location("bv_wide_reference_vectors", MODULE)
bvref = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(bvref)


def ev(base, indices, widths, ops):
    kind, value = bvref.expected(base, indices, widths, ops)
    return bvref.expected_text(kind, value)


# Hand-derived evaluator cases (plain two's-complement arithmetic, computed by
# hand, not from the evaluator).  Big values are written as the semantic
# expression that produced them (e.g. 2**137 - 2**99 for the signed wrap of
# the width-100 minimum).  Every overflow predicate gets one row just inside
# and one just outside the range at widths 8 and 65; every shape operator gets
# a case at a width above 64.
H64 = 2 ** 64
H65 = 2 ** 65
H99 = 2 ** 99
H100 = 2 ** 100

HAND_CASES = [
    # ---- overflow, width 8 (mask 255, signed -128..127) ----
    # bvuaddo: a + b >= 256
    ("bvuaddo", None, (8,), (128, 128), "true"),    # 256, overflow
    ("bvuaddo", None, (8,), (127, 127), "false"),   # 255, fits
    # bvsaddo: signed sum outside -128..127
    ("bvsaddo", None, (8,), (127, 127), "true"),    # 254 > 127
    ("bvsaddo", None, (8,), (127, 0), "false"),     # 127 fits
    ("bvsaddo", None, (8,), (128, 128), "true"),    # -128 + -128 = -256
    # bvusubo: a < b
    ("bvusubo", None, (8,), (0, 1), "true"),
    ("bvusubo", None, (8,), (1, 0), "false"),
    # bvssubo: signed difference outside -128..127
    ("bvssubo", None, (8,), (127, 128), "true"),    # 127 - (-128) = 255
    ("bvssubo", None, (8,), (127, 0), "false"),     # 127 fits
    ("bvssubo", None, (8,), (128, 127), "true"),    # -128 - 127 = -255
    # bvumulo: a * b >= 256
    ("bvumulo", None, (8,), (16, 16), "true"),      # 256
    ("bvumulo", None, (8,), (15, 15), "false"),     # 225
    # bvsmulo: signed product outside -128..127
    ("bvsmulo", None, (8,), (127, 2), "true"),      # 254 > 127
    ("bvsmulo", None, (8,), (127, 1), "false"),     # 127 fits
    # bvsdivo: a is min signed and b is all ones
    ("bvsdivo", None, (8,), (128, 255), "true"),
    ("bvsdivo", None, (8,), (128, 254), "false"),
    # bvnego: a is min signed
    ("bvnego", None, (8,), (128,), "true"),
    ("bvnego", None, (8,), (127,), "false"),
    # ---- overflow, width 65 (min signed 2^64, max 2^64-1) ----
    ("bvuaddo", None, (65,), (H64, H64), "true"),          # 2^65
    ("bvuaddo", None, (65,), (H64 - 1, 1), "false"),       # 2^64
    ("bvsaddo", None, (65,), (H64, H64), "true"),          # -2^65
    ("bvsaddo", None, (65,), (H64 - 1, 0), "false"),
    ("bvusubo", None, (65,), (0, 1), "true"),
    ("bvusubo", None, (65,), (1, 0), "false"),
    ("bvssubo", None, (65,), (H64 - 1, H64), "true"),      # 2^65 - 1
    ("bvssubo", None, (65,), (H64 - 1, 0), "false"),
    ("bvumulo", None, (65,), (H64, 2), "true"),           # 2^65
    ("bvumulo", None, (65,), (H64, 1), "false"),          # 2^64
    ("bvsmulo", None, (65,), (H64 - 1, 2), "true"),       # 2^65 - 2
    ("bvsmulo", None, (65,), (H64 - 1, 1), "false"),
    ("bvsdivo", None, (65,), (H64, H65 - 1), "true"),
    ("bvsdivo", None, (65,), (H64, H65 - 2), "false"),
    ("bvnego", None, (65,), (H64,), "true"),
    ("bvnego", None, (65,), (H64 - 1,), "false"),
    # ---- shape operators at a width above 64 ----
    ("concat", None, (64, 36), (H64 // 2, 0), "633825300114114700748351602688"),  # 2^63 * 2^36 = 2^99
    ("concat", None, (100, 1), (H99, 1), "1267650600228229401496703205377"),      # 2^99 * 2 + 1 = 2^100 + 1
    ("extract", (63, 0), (100,), (H100 - 1,), "18446744073709551615"),            # low 64 bits
    ("zero_extend", (37,), (100,), (H99,), "633825300114114700748351602688"),
    ("sign_extend", (37,), (100,), (H99,), f"{(2 ** 137) - H99}"),                # -2^99 mod 2^137
    ("repeat", (2,), (65,), (3,), "110680464442257309699"),                       # 3 * (2^65 + 1)
    ("rotate_left", (101,), (100,), (H99,), "1"),                                 # k mod w = 1
    ("rotate_right", (101,), (100,), (H99,), f"{2 ** 98}"),                       # k mod w = 1
    ("sign_extend", (1,), (65,), (H64,), f"{(2 ** 66) - H64}"),                   # -2^64 mod 2^66
]
HAND_CASES += [
    # ---- arithmetic (width 8 and width 100) ----
    ("bvadd", None, (8,), (200, 55), "255"),
    ("bvadd", None, (8,), (200, 56), "0"),             # 256 wraps to 0
    ("bvadd", None, (100,), (H99, H99), "0"),
    ("bvadd", None, (100,), (1, 2), "3"),
    ("bvsub", None, (8,), (5, 7), "254"),              # -2 mod 256
    ("bvsub", None, (100,), (0, 2), f"{H100 - 2}"),
    ("bvmul", None, (8,), (200, 2), "144"),            # 400 mod 256
    ("bvmul", None, (8,), (7, 9), "63"),
    ("bvmul", None, (100,), (3, 4), "12"),
    ("bvneg", None, (8,), (0,), "0"),
    ("bvneg", None, (8,), (1,), "255"),
    ("bvneg", None, (8,), (128,), "128"),              # min signed negates to itself
    ("bvneg", None, (8,), (200,), "56"),
    ("bvneg", None, (100,), (H99,), f"{H99}"),
    ("bvneg", None, (100,), (1,), f"{H100 - 1}"),
    # ---- bitwise (width 8 and width 100) ----
    ("bvand", None, (8,), (5, 3), "1"),
    ("bvor", None, (8,), (4, 3), "7"),
    ("bvxor", None, (8,), (5, 2), "7"),
    ("bvnand", None, (8,), (5, 3), "254"),             # ~(5 & 3) = ~1
    ("bvnor", None, (8,), (4, 3), "248"),              # ~(4 | 3) = ~7
    ("bvxnor", None, (8,), (5, 2), "248"),             # ~(5 ^ 2) = ~7
    ("bvnot", None, (8,), (5,), "250"),
    ("bvnot", None, (100,), (0,), f"{H100 - 1}"),
    ("bvnot", None, (100,), (H99,), f"{H99 - 1}"),
    # ---- bvcomp (one-bit equality) ----
    ("bvcomp", None, (8,), (5, 5), "1"),
    ("bvcomp", None, (8,), (5, 6), "0"),
    ("bvcomp", None, (65,), (H64 // 2, H64 // 2), "1"),
    # ---- comparisons, width 8 (unsigned vs signed split) ----
    ("bvult", None, (8,), (7, 8), "true"),
    ("bvule", None, (8,), (8, 8), "true"),
    ("bvugt", None, (8,), (200, 100), "true"),
    ("bvuge", None, (8,), (255, 0), "true"),
    ("bvslt", None, (8,), (128, 127), "true"),        # -128 < 127
    ("bvsgt", None, (8,), (127, 128), "true"),        # 127 > -128
    ("bvsge", None, (8,), (128, 127), "false"),       # -128 >= 127 is false
    ("bvsle", None, (8,), (128, 127), "true"),
    # ---- comparisons, width 65 (signed boundary) ----
    ("bvslt", None, (65,), (H64, H64 - 1), "true"),   # min < max
    ("bvsge", None, (65,), (H64 - 1, H64), "true"),   # max >= min
    ("bvugt", None, (65,), (H64, H64 - 1), "true"),   # 2^64 > 2^64-1 unsigned
    ("bvsgt", None, (65,), (H64, H64 - 1), "false"),  # min > max is false
    # ---- shape operators at width 8 ----
    ("concat", None, (8, 8), (2 ** 7, 0), "32768"),   # 2^7 * 2^8
    ("extract", (3, 2), (8,), (15,), "3"),           # 0b1111 -> bits 3..2 = 0b11
    ("zero_extend", (4,), (8,), (5,), "5"),
    ("sign_extend", (4,), (8,), (128,), "3968"),      # -128 mod 2^12
    ("repeat", (3,), (8,), (3,), "197379"),          # 3 * (2^16 + 2^8 + 1)
    ("rotate_left", (3,), (8,), (12,), "96"),
    ("rotate_right", (3,), (8,), (12,), "129"),
]
class EvaluatorTests(unittest.TestCase):
    def test_handwritten_cases(self):
        self.assertGreaterEqual(len(HAND_CASES), 80)
        for base, indices, widths, ops, want in HAND_CASES:
            with self.subTest(op=base, w=widths, ops=ops):
                self.assertEqual(ev(base, indices, widths, ops), want)

    def test_overflow_predicates_inside_and_outside(self):
        for w in (8, 65):
            for pred in ("bvuaddo", "bvsaddo", "bvusubo", "bvssubo",
                         "bvumulo", "bvsmulo", "bvsdivo", "bvnego"):
                truth = [want for b, _i, wdt, _o, want in HAND_CASES
                         if b == pred and wdt == (w,)]
                self.assertIn("true", truth, (pred, w))
                self.assertIn("false", truth, (pred, w))

    def test_shape_operators_above_width_64(self):
        shape = set(bvref.SHAPE)
        seen = set()
        for b, _i, wdt, _o, _want in HAND_CASES:
            if b in shape and max(wdt) > 64:
                seen.add(b)
        self.assertEqual(seen, shape)

    def test_unsigned_signed_split(self):
        # 128 is unsigned 128, signed -128, at width 8.
        self.assertEqual(ev("bvuge", None, (8,), (128, 127)), "true")
        self.assertEqual(ev("bvsge", None, (8,), (128, 127)), "false")


class EnumerationTests(unittest.TestCase):
    def test_row_counts(self):
        rows = list(bvref.all_rows())
        self.assertEqual(len(rows), 16867)
        fam = {}
        for name in bvref.ARITHMETIC:
            fam[name] = "A"
        for name in bvref.BITWISE:
            fam[name] = "B"
        for name in bvref.COMPARISON:
            fam[name] = "C"
        for name in bvref.OVERFLOW:
            fam[name] = "O"
        for name in bvref.SHAPE:
            fam[name] = "S"
        byfam = {}
        for base, _i, _w, _o in rows:
            byfam[fam[base]] = byfam.get(fam[base], 0) + 1
        self.assertEqual(byfam, {"A": 1848, "B": 3528, "C": 5040,
                                 "O": 4088, "S": 2363})

    def test_rows_in_range(self):
        for base, _i, widths, ops in bvref.all_rows():
            for v, w in zip(ops, widths):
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

    def test_check_passes_on_committed(self):
        self.assertEqual(bvref.check(bvref.DEFAULT_WIDE_FIXTURE), [])

    def test_header_records_tool_digest(self):
        bvref.generate(self.fixture)
        header, _rows = bvref.parse_fixture(self.fixture.read_text())
        self.assertEqual(header["tool_sha256"], bvref.tool_sha256())
        self.assertEqual(header["rows"], "16867")
        for value in header.values():
            self.assertNotIn(str(self.tmp), value)

    def test_check_fails_on_changed_value(self):
        bvref.generate(self.fixture)
        lines = self.fixture.read_text().splitlines()
        target = next(l for l in lines
                      if l.startswith("bvmul\t8\t") and l.split("\t")[2] == "0,1")
        fields = target.split("\t")
        fields[3] = "1"
        lines[lines.index(target)] = "\t".join(fields)
        self.fixture.write_text("\n".join(lines) + "\n")
        problems = bvref.check(self.fixture)
        self.assertEqual(len(problems), 1)
        self.assertIn("bvmul w=(8,) ops=(0, 1)", problems[0])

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
        lines[-1] = lines[-2]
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
        good = lines[data_start]  # "bvadd\t8\t0,0\t0\t\t"
        cases = {
            "wrong field count": good + "\textra",
            "unknown operator": "bvdiv\t8\t0,0\t0\t\t",
            "bad width zero": "bvadd\t0\t0,0\t0\t\t",
            "binary with two widths": "bvadd\t8,8\t0,0\t0\t\t",
            "operand out of range": "bvadd\t8\t0,256\t0\t\t",
            "expected out of range": "bvadd\t8\t0,0\t256\t\t",
            "boolean casing": "bvult\t8\t0,1\tTrue\t\t",
            "bad solver column": "bvadd\t8\t0,0\t0\tsat\t",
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
            "cvc5", rows, text, {}, self.tmp / "logs", None, None, None)
        self.assertEqual(stats["unverified"], len(rows))
        self.assertEqual(disagree, [])
        self.assertEqual(reasons, {"absent": len(rows)})
        self.assertEqual(len(new_text.splitlines()), len(text.splitlines()))
        new_lines = new_text.splitlines()
        col = new_lines.index("\t".join(bvref.COLUMNS))
        for line in new_lines[col + 1:]:
            self.assertEqual(line.split("\t")[4], "unverified")

    def test_confirm_disagree_row_by_row(self):
        # A controlled fake cvc5 that answers unsat for the 2nd check-sat of
        # exactly one group (bvadd width 8); every other check-sat is sat.
        fake = self.tmp / "fake-cvc5"
        fake.write_text(
            "#!/usr/bin/env bash\n"
            'f="${@: -1}"; b=$(basename "$f")\n'
            "i=0\n"
            'while read -r l; do\n'
            '  if [ "$l" = "(check-sat)" ]; then\n'
            "    i=$((i+1))\n"
            '    if [ "$b" = "cvc5-bvadd-8.smt2" ] && [ $i -eq 2 ]; then\n'
            "      echo unsat\n"
            "    else\n"
            "      echo sat\n"
            "    fi\n"
            "  fi\n"
            "done < \"$f\"\n")
        os.chmod(fake, stat.S_IEXEC | stat.S_IREAD | stat.S_IWRITE)
        bvref.generate(self.fixture)
        binaries = {"cvc5": fake, "z3": None}
        exit_code, disagree = bvref.confirm(
            self.fixture, ["cvc5"], self.tmp / "logs", binaries, None, None)
        self.assertEqual(exit_code, 1)
        self.assertEqual(len(disagree), 1)
        solver, row = disagree[0]
        self.assertEqual(solver, "cvc5")
        base, _indices, widths, ops = row
        self.assertEqual(base, "bvadd")
        self.assertEqual(widths, (8,))
        self.assertEqual(ops, (0, 1))


class ScriptTests(unittest.TestCase):
    def test_push_pop_blocks_match_rows(self):
        ops = [(0,), (1,)]
        expected = {(0,): "0", (1,): "1"}
        text = bvref.script_for_group("bvneg", None, (1,), ops, expected)
        lines = text.splitlines()
        self.assertEqual(lines[0], "(set-logic QF_BV)")
        self.assertEqual(lines[-1], "(exit)")
        self.assertEqual(lines.count("(push 1)"), 2)
        self.assertEqual(lines.count("(pop 1)"), 2)
        self.assertEqual(lines.count("(check-sat)"), 2)
        self.assertIn("(assert (= (bvneg (_ bv1 1)) (_ bv1 1)))", lines)

    def test_boolean_assertion_negated_when_false(self):
        text = bvref.script_for_group("bvnego", None, (4,), [(7,)], {(7,): "false"})
        self.assertIn("(assert (not (bvnego (_ bv7 4))))", text.splitlines())

    def test_shape_term_forms(self):
        self.assertEqual(bvref.term("extract", (3, 2), (8,), (15,)),
                         "((_ extract 3 2) (_ bv15 8))")
        self.assertEqual(bvref.term("concat", None, (8, 8), (3, 4)),
                         "(concat (_ bv3 8) (_ bv4 8))")
        self.assertEqual(bvref.term("sign_extend", (4,), (8,), (128,)),
                         "((_ sign_extend 4) (_ bv128 8))")
        self.assertEqual(bvref.term("rotate_left", (3,), (8,), (12,)),
                         "((_ rotate_left 3) (_ bv12 8))")
        self.assertEqual(bvref.term("repeat", (2,), (8,), (5,)),
                         "((_ repeat 2) (_ bv5 8))")

    def test_concat_assertion_uses_result_width(self):
        text = bvref.script_for_group(
            "concat", None, (8, 8), [(1, 2)], {(1, 2): "258"})
        self.assertIn("(assert (= (concat (_ bv1 8) (_ bv2 8)) "
                      "(_ bv258 16)))", text.splitlines())

    def test_op_col_formatting(self):
        self.assertEqual(bvref.op_col("bvadd", None), "bvadd")
        self.assertEqual(bvref.op_col("extract", (3, 2)), "extract[3,2]")
        self.assertEqual(bvref.op_col("sign_extend", (37,)), "sign_extend[37]")
        self.assertEqual(bvref.op_col("rotate_left", (19,)), "rotate_left[19]")
        self.assertEqual(bvref.op_col("concat", None), "concat")


if __name__ == "__main__":
    unittest.main()
