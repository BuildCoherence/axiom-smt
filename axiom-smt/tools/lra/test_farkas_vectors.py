#!/usr/bin/env python3
"""Tests for the Farkas-conflict vector tool: its checker mirrors the kernel's
precedence, its serialization round-trips, its generator keeps valid certificates
accepted and altered ones refused, and its check mode rejects a hand-corrupted
fixture. Solver paths are never needed here; the check mode recomputes the
deterministic columns from the seed.
"""
import argparse
import contextlib
import importlib.util
import io
import os
import random
import shutil
import tempfile
import unittest
from fractions import Fraction

MODULE_PATH = os.path.join(os.path.dirname(__file__), "farkas_vectors.py")
_spec = importlib.util.spec_from_file_location("farkas_vectors", MODULE_PATH)
fv = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(fv)


def run_check(path):
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        try:
            code = fv.cmd_check(argparse.Namespace(out=path))
        except fv.ToolError as exc:
            code = 1
            buf.write(str(exc) + "\n")
    return code, buf.getvalue()


class Checker(unittest.TestCase):
    """The tool's checker mirrors the kernel: the same verdict, the same reason token."""

    def _check(self, rows, bounds, conflict):
        return fv.checker_check(rows, bounds, conflict)

    def test_slack_cancelled_is_accepted(self):
        rows = [(10, [(1, Fraction(1))])]
        bounds = [(1, 10, "U", Fraction(0), False), (2, 10, "L", Fraction(1), False)]
        conflict = [(1, Fraction(1)), (2, Fraction(1))]
        self.assertEqual(self._check(rows, bounds, conflict), ("accepted", None))

    def test_two_rows_whose_sum_cancels(self):
        rows = [(10, [(1, Fraction(1))]), (11, [(1, Fraction(1))])]
        bounds = [(1, 10, "U", Fraction(1), False), (2, 11, "L", Fraction(2), False)]
        conflict = [(1, Fraction(1)), (2, Fraction(1))]
        self.assertEqual(self._check(rows, bounds, conflict), ("accepted", None))

    def test_empty_conflict(self):
        self.assertEqual(self._check([], [], []), ("refused", "empty_conflict"))

    def test_non_positive_multiplier(self):
        bounds = [(1, 1, "U", Fraction(0), False)]
        self.assertEqual(self._check([], bounds, [(1, Fraction(0))]), ("refused", "non_positive_multiplier"))
        self.assertEqual(self._check([], bounds, [(1, Fraction(-1))]), ("refused", "non_positive_multiplier"))

    def test_unknown_tag(self):
        bounds = [(1, 1, "U", Fraction(0), False)]
        self.assertEqual(self._check([], bounds, [(5, Fraction(1))]), ("refused", "unknown_tag"))

    def test_ambiguous_tag(self):
        bounds = [(1, 1, "U", Fraction(0), False), (1, 2, "L", Fraction(0), False)]
        self.assertEqual(self._check([], bounds, [(1, Fraction(1)), (1, Fraction(1))]), ("refused", "ambiguous_tag"))

    def test_duplicate_tag(self):
        bounds = [(1, 1, "U", Fraction(0), False), (2, 1, "L", Fraction(1), False)]
        self.assertEqual(self._check([], bounds, [(1, Fraction(1)), (1, Fraction(1))]), ("refused", "duplicate_tag"))

    def test_duplicate_slack(self):
        rows = [(5, [(1, Fraction(1))]), (5, [(2, Fraction(1))])]
        bounds = [(1, 1, "U", Fraction(0), False), (2, 2, "L", Fraction(0), False)]
        self.assertEqual(self._check(rows, bounds, [(1, Fraction(1)), (2, Fraction(1))]), ("refused", "duplicate_slack"))

    def test_slack_in_row(self):
        rows = [(10, [(11, Fraction(1))]), (11, [(1, Fraction(1))])]
        bounds = [(1, 10, "U", Fraction(0), False)]
        self.assertEqual(self._check(rows, bounds, [(1, Fraction(1))]), ("refused", "slack_in_row"))

    def test_residual_coefficient(self):
        bounds = [(1, 1, "U", Fraction(1), False), (2, 2, "L", Fraction(0), False)]
        self.assertEqual(self._check([], bounds, [(1, Fraction(1)), (2, Fraction(1))]), ("refused", "residual_coefficient"))

    def test_right_side_positive(self):
        bounds = [(1, 1, "U", Fraction(2), False), (2, 1, "L", Fraction(0), False)]
        self.assertEqual(self._check([], bounds, [(1, Fraction(1)), (2, Fraction(1))]), ("refused", "right_side_positive"))

    def test_right_side_zero_no_strict(self):
        bounds = [(1, 1, "U", Fraction(1), False), (2, 1, "L", Fraction(1), False)]
        self.assertEqual(self._check([], bounds, [(1, Fraction(1)), (2, Fraction(1))]), ("refused", "right_side_zero_no_strict"))

    def test_rationals_beyond_64_bits(self):
        big = Fraction(2 ** 70, 1)
        bounds = [(1, 1, "U", -big, False), (2, 1, "L", big, False)]
        self.assertEqual(self._check([], bounds, [(1, Fraction(1)), (2, Fraction(1))]), ("accepted", None))


class Serialization(unittest.TestCase):
    def test_round_trip(self):
        rows = [(10, [(1, Fraction(1, 2)), (2, Fraction(-3))]), (11, [])]
        bounds = [(1, 10, "U", Fraction(3, 2), True), (2, 1, "L", Fraction(0), False)]
        conflict = [(1, Fraction(2)), (2, Fraction(1))]
        self.assertEqual(fv.rows_from_str(fv.rows_to_str(rows)), rows)
        self.assertEqual(fv.bounds_from_str(fv.bounds_to_str(bounds)), bounds)
        self.assertEqual(fv.conflict_from_str(fv.conflict_to_str(conflict)), conflict)

    def test_empty_cells(self):
        self.assertEqual(fv.rows_from_str(""), [])
        self.assertEqual(fv.bounds_from_str(""), [])
        self.assertEqual(fv.conflict_from_str(""), [])


class Generation(unittest.TestCase):
    def test_valid_accepted_altered_refused(self):
        gen = fv.generate_rows(random.Random(20261013))
        for family, _r, _b, _c, verdict, reason, _cv, _z in gen:
            if family == "valid":
                self.assertEqual(verdict, "accepted", family)
                self.assertIsNone(reason)
            else:
                self.assertEqual(verdict, "refused", family)
                self.assertIn(reason, {
                    "residual_coefficient",
                    "non_positive_multiplier",
                    "duplicate_tag",
                    "right_side_zero_no_strict",
                    "right_side_positive",
                })

    def test_smt2_uses_the_division_form(self):
        rows = [(2, [(1, Fraction(1, 2))])]
        bounds = [(1, 1, "U", Fraction(3, 2), False)]
        conflict = [(1, Fraction(1))]
        smt2 = fv.to_smt2(rows, bounds, conflict)
        self.assertIn("(/ (* 1 x1) 2)", smt2)
        self.assertIn("(/ 3 2)", smt2)
        self.assertNotIn("1/2", smt2)


class CheckMode(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.mkdtemp()
        cls.fixture = os.path.join(cls.tmp, "fixture.tsv")
        gen = fv.generate_rows(random.Random(20261013))[:40]
        kept = []
        for (family, r, b, c, verdict, reason, _cv, _z) in gen:
            if family == "valid":
                cv = z = "unsat"
            else:
                cv = z = "unsat" if reason in (
                    "residual_coefficient", "non_positive_multiplier", "duplicate_tag"
                ) else "sat"
            kept.append((family, r, b, c, verdict, reason or "", cv, z))
        fv.write_fixture(cls.fixture, kept, 0)
        with open(cls.fixture) as f:
            cls._text = f.read().split("\n")
        header_end = next(i for i, ln in enumerate(cls._text) if ln and not ln.startswith("#")) + 1
        cls._header = cls._text[:header_end]
        cls._data = [ln for ln in cls._text[header_end:] if ln]

    @classmethod
    def tearDownClass(cls):
        shutil.rmtree(cls.tmp, ignore_errors=True)

    def _write(self, name, lines):
        p = os.path.join(self.tmp, name)
        with open(p, "w") as f:
            f.write("\n".join(lines) + "\n")
        return p

    def test_check_passes(self):
        code, out = run_check(self.fixture)
        self.assertEqual(code, 0, out)
        self.assertIn("all match", out)

    def test_check_fails_changed_data(self):
        row = next(ln for ln in self._data if ln.startswith("valid\t"))
        cells = row.split("\t")
        cells[4] = "refused"  # a valid row is always accepted by the seed
        cells[5] = "residual_coefficient"
        new_row = "\t".join(cells)
        lines = self._header + [ln if ln != row else new_row for ln in self._data]
        code, out = run_check(self._write("changed.tsv", lines))
        self.assertNotEqual(code, 0)
        self.assertIn("not produced by the seed", out)

    def test_check_fails_missing_row(self):
        lines = self._header + self._data[:-1]
        code, out = run_check(self._write("missing.tsv", lines))
        self.assertNotEqual(code, 0)
        self.assertIn("row count", out)

    def test_check_fails_duplicate_row(self):
        lines = self._header + self._data + [self._data[0]]
        code, out = run_check(self._write("dup.tsv", lines))
        self.assertNotEqual(code, 0)
        self.assertIn("row count", out)

    def test_check_fails_malformed_row(self):
        bad = "\t".join(self._data[0].split("\t")[:5])
        lines = self._header + self._data + [bad]
        code, out = run_check(self._write("bad.tsv", lines))
        self.assertNotEqual(code, 0)
        self.assertIn("column count", out)


if __name__ == "__main__":
    unittest.main()
