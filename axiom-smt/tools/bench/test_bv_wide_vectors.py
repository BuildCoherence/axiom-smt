"""Tests for the wide bounded bit-vector vector generator (bv_wide_vectors.py).

The generator is the first reference: its ``evaluate`` is plain Python integers
written from the SMT-LIB FixedSizeBitVectors definitions, independent of the
Rust kernel. These tests pin that reference against hand-derived cases, check
the enumeration (count, range, no duplicates), and exercise the fixture
lifecycle (generate -> check round-trip, an altered cell goes red, a missing or
duplicated row is a structural error).

The table carries the word-level operators (``evaluate`` returns a bare
unsigned decimal for word results and ``true``/``false`` for predicates); the
width-independent Boolean operators are covered by the reference table instead.
"""

import importlib.util
import tempfile
import unittest
from pathlib import Path

MODULE = Path(__file__).with_name("bv_wide_vectors.py")
spec = importlib.util.spec_from_file_location("bv_wide_vectors", MODULE)
bwv = importlib.util.module_from_spec(spec)
spec.loader.exec_module(bwv)


def ev(op, w, ops):
    kind, value = bwv.evaluate(op, w, ops)
    return bwv.expected_text(kind, value)


class EvaluatorTests(unittest.TestCase):
    def test_narrow_word_and_select(self):
        self.assertEqual(ev("bvadd", 1, (1, 1)), "0")  # 2 mod 2
        self.assertEqual(ev("bvneg", 4, (8,)), "8")  # -8 mod 16
        self.assertEqual(ev("bvmul", 4, (3, 3)), "9")
        self.assertEqual(ev("bvselect", 8, (5, 2)), "true")  # bit 2 of 101b
        self.assertEqual(ev("bvselect", 8, (5, 0)), "true")  # bit 0 of 101b
        self.assertEqual(ev("bvselect", 8, (5, 1)), "false")  # bit 1 of 101b

    def test_signed_vs_unsigned_comparison(self):
        self.assertEqual(ev("bvslt", 4, (8, 7)), "true")  # -8 < 7 signed
        self.assertEqual(ev("bvult", 4, (8, 7)), "false")  # 8 > 7 unsigned
        self.assertEqual(ev("bvsgt", 4, (8, 7)), "false")  # -8 > 7? no
        self.assertEqual(ev("bvuge", 4, (8, 7)), "true")  # 8 >= 7 unsigned

    def test_word_operators_wrap_modulo_two_to_the_width(self):
        self.assertEqual(ev("bvadd", 64, (2**63 - 1, 1)), str(2**63))  # fits, no wrap
        self.assertEqual(ev("bvadd", 64, (2**64 - 1, 1)), "0")  # wraps
        self.assertEqual(ev("bvsub", 64, (0, 1)), str(2**64 - 1))
        self.assertEqual(ev("bvmul", 64, (2**63, 2)), "0")  # 2^64 mod 2^64
        self.assertEqual(ev("bvneg", 64, (2**63,)), str(2**63))

    def test_wide_word_operators(self):
        w = 257
        self.assertEqual(ev("bvadd", w, (2**(w - 1) - 1, 1)), str(2**(w - 1)))
        self.assertEqual(ev("bvadd", w, (2**w - 1, 1)), "0")
        self.assertEqual(ev("bvmul", w, (2**64, 2**64)), str(2**128))
        self.assertEqual(ev("bvsub", w, (2, 5)), str((2 - 5) % (2**w)))

    def test_overflow_predicates(self):
        self.assertEqual(ev("bvuaddo", 4, (15, 1)), "true")  # 16 overflows
        self.assertEqual(ev("bvuaddo", 4, (14, 1)), "false")
        self.assertEqual(ev("bvsmulo", 4, (3, 3)), "true")  # 9 > max signed 7
        self.assertEqual(ev("bvsdivo", 4, (8, 15)), "true")  # x=min, y=-1 (15)
        self.assertEqual(ev("bvsdivo", 4, (8, 7)), "false")  # 7 is +7, not -1
        self.assertEqual(ev("bvsdivo", 4, (8, 0)), "false")  # zero divisor
        self.assertEqual(ev("bvnego", 1, (1,)), "true")
        self.assertEqual(ev("bvnego", 1, (0,)), "false")

    def test_word_equality_and_distinctness(self):
        self.assertEqual(ev("bvequal", 4, (3, 3)), "true")
        self.assertEqual(ev("bvequal", 4, (3, 4)), "false")
        self.assertEqual(ev("bvdistinct", 4, (3, 3)), "false")
        self.assertEqual(ev("bvdistinct", 4, (3, 4)), "true")


class EnumerationTests(unittest.TestCase):
    def test_total_row_count(self):
        self.assertEqual(bwv.row_count(), 38018)

    def test_operands_in_range_and_no_duplicates(self):
        seen = set()
        for op, w, ops in bwv.all_rows():
            self.assertIn(w, bwv.WIDTHS)
            if op == "bvselect":
                self.assertEqual(len(ops), 2)
                word, bit = ops
                self.assertTrue(0 <= word < (1 << w))
                self.assertTrue(0 <= bit < w)
            else:
                self.assertTrue(all(0 <= v < (1 << w) for v in ops))
            key = (op, w, ops)
            self.assertNotIn(key, seen)
            seen.add(key)

    def test_every_operator_and_width_is_covered(self):
        covered = {(op, w) for op, w, _ in bwv.all_rows()}
        for op in bwv.OPERATORS:
            for w in bwv.WIDTHS:
                self.assertIn((op, w), covered)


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
        bwv.generate(first)
        bwv.generate(second)
        self.assertEqual(first.read_bytes(), second.read_bytes())

    def test_check_passes_on_generated(self):
        bwv.generate(self.fixture)
        self.assertEqual(bwv.check(self.fixture), [])

    def test_check_fails_on_changed_value(self):
        bwv.generate(self.fixture)
        lines = self.fixture.read_text().splitlines()
        target = next(l for l in lines if l.startswith("bvadd\t64\t") and l.split("\t")[2] == "0,1")
        fields = target.split("\t")
        fields[3] = "0"  # wrong: 0 + 1 = 1
        lines[lines.index(target)] = "\t".join(fields)
        self.fixture.write_text("\n".join(lines) + "\n")
        problems = bwv.check(self.fixture)
        self.assertEqual(len(problems), 1)
        self.assertIn("bvadd w=64 ops=(0, 1)", problems[0])

    def test_check_fails_on_missing_row(self):
        bwv.generate(self.fixture)
        lines = self.fixture.read_text().splitlines()
        self.fixture.write_text("\n".join(lines[:-1]) + "\n")
        with self.assertRaises(bwv.FixtureError) as ctx:
            bwv.check(self.fixture)
        self.assertIn("deterministic order or incomplete", str(ctx.exception))

    def test_check_fails_on_duplicated_row(self):
        bwv.generate(self.fixture)
        lines = self.fixture.read_text().splitlines()
        lines[-1] = lines[-2]
        self.fixture.write_text("\n".join(lines) + "\n")
        with self.assertRaises(bwv.FixtureError) as ctx:
            bwv.check(self.fixture)
        self.assertIn("duplicated row", str(ctx.exception))


if __name__ == "__main__":
    unittest.main()
