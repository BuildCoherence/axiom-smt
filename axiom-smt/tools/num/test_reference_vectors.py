#!/usr/bin/env python3
"""Hand-derived tests for the exact reference-vector evaluator.

The expected values below are computed by hand / independent reasoning, not by
the code under test. Arithmetic uses Python fractions/ints only. Root, sign and
comparison expected values are the mathematical truths (sqrt(2), sqrt(3), the
rational roots of the seeded polynomials, ...). The ``check`` tests build a
fixture, verify ``check`` passes, then verify a changed value / missing row /
duplicated row / malformed row are each refused.
"""
import argparse
import contextlib
import importlib.util
import io
import os
import shutil
import tempfile
import unittest
from fractions import Fraction

MODULE_PATH = os.path.join(os.path.dirname(__file__), "reference_vectors.py")
_spec = importlib.util.spec_from_file_location("reference_vectors", MODULE_PATH)
rv = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(rv)

B = 2 ** 256


def M(*terms):
    """terms: ((e0, e1, e2), coeff) -> canonical multivariate polynomial dict."""
    return rv.mvp_from_terms(list(terms))


def uv(*coeffs):
    return [Fraction(c) for c in coeffs]


def run_check(path):
    """Run the tool's check; return (return_code, printed_text)."""
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        code = rv.cmd_check(argparse.Namespace(fixture=path))
    return code, buf.getvalue()


class Arithmetic(unittest.TestCase):
    def test_add(self):
        a = M(((2, 0, 0), 1), ((1, 1, 0), 1), ((0, 0, 0), 1))
        b = M(((2, 0, 0), 1), ((1, 0, 0), -1), ((0, 0, 0), 3))
        self.assertEqual(rv.mvp_add(a, b),
                         {(2, 0, 0): Fraction(2), (1, 1, 0): Fraction(1),
                          (1, 0, 0): Fraction(-1), (0, 0, 0): Fraction(4)})

    def test_sub(self):
        a = M(((2, 0, 0), 1), ((1, 1, 0), 1), ((0, 0, 0), 1))
        b = M(((2, 0, 0), 1), ((1, 0, 0), -1), ((0, 0, 0), 3))
        self.assertEqual(rv.mvp_sub(a, b),
                         {(1, 1, 0): Fraction(1), (1, 0, 0): Fraction(1),
                          (0, 0, 0): Fraction(-2)})

    def test_mul_difference_of_squares(self):
        a = M(((1, 0, 0), 1), ((0, 0, 0), 1))    # x0 + 1
        b = M(((1, 0, 0), 1), ((0, 0, 0), -1))   # x0 - 1
        self.assertEqual(rv.mvp_mul(a, b),
                         {(2, 0, 0): Fraction(1), (0, 0, 0): Fraction(-1)})

    def test_square(self):
        a = M(((1, 0, 0), 1), ((0, 0, 0), 1))    # x0 + 1
        self.assertEqual(rv.mvp_square(a),
                         {(2, 0, 0): Fraction(1), (1, 0, 0): Fraction(2),
                          (0, 0, 0): Fraction(1)})

    def test_derivative_var0(self):
        p = M(((2, 1, 0), 1), ((1, 0, 0), 1))    # x0^2 x1 + x0
        self.assertEqual(rv.mvp_derivative(p, 0),
                         {(1, 1, 0): Fraction(2), (0, 0, 0): Fraction(1)})

    def test_derivative_var1(self):
        p = M(((2, 1, 0), 1), ((1, 0, 0), 1))    # x0^2 x1 + x0
        self.assertEqual(rv.mvp_derivative(p, 1), {(2, 0, 0): Fraction(1)})

    def test_eval(self):
        p = M(((2, 0, 0), 1), ((0, 1, 0), 1))    # x0^2 + x1
        self.assertEqual(rv.mvp_eval(p, (Fraction(2), Fraction(3), Fraction(5))),
                         Fraction(7))

    def test_cancellation_to_zero(self):
        a = M(((1, 0, 0), 2), ((0, 0, 0), 3))
        b = M(((1, 0, 0), -2), ((0, 0, 0), -3))
        self.assertEqual(rv.mvp_add(a, b), {})

    def test_negative_content_preserved(self):
        a = M(((2, 0, 0), 2))
        b = M(((2, 0, 0), -8))
        self.assertEqual(rv.mvp_add(a, b), {(2, 0, 0): Fraction(-6)})

    def test_monomial_order(self):
        # lexicographic ascending on (e0, e1, e2): x1^2 < x0 < x0*x2
        p = M(((1, 0, 0), 1), ((0, 2, 0), 1), ((1, 0, 1), 1))
        self.assertEqual(rv.mvp_to_str(p), "[0,2,0]1|[1,0,0]1|[1,0,1]1")

    def test_mvp_from_str_zero(self):
        self.assertEqual(rv.mvp_from_str("0"), {})

    def test_rational_cell(self):
        self.assertEqual(rv.str_to_rat("3/4"), Fraction(3, 4))
        self.assertEqual(rv.str_to_rat("5"), Fraction(5))
        self.assertEqual(rv.str_to_rat("-7/2"), Fraction(-7, 2))


class Roots(unittest.TestCase):
    def test_x(self):
        s = rv.root_structure(uv(0, 1))
        self.assertEqual(s["count"], 1)
        self.assertEqual(s["mult"], [1])
        self.assertEqual(s["roots"][0]["type"], "rat")
        self.assertEqual(s["roots"][0]["value"], Fraction(0))

    def test_two_x_minus_one(self):
        s = rv.root_structure(uv(-1, 2))
        self.assertEqual(s["count"], 1)
        self.assertEqual(s["roots"][0]["value"], Fraction(1, 2))
        self.assertEqual(s["mult"], [1])

    def test_x2_minus_2(self):
        s = rv.root_structure(uv(-2, 0, 1))
        self.assertEqual(s["count"], 2)
        self.assertEqual(s["mult"], [1, 1])
        self.assertEqual([r["type"] for r in s["roots"]], ["irr", "irr"])

    def test_x3_minus_2(self):
        s = rv.root_structure(uv(-2, 0, 0, 1))
        self.assertEqual(s["count"], 1)
        self.assertEqual(s["mult"], [1])

    def test_x2_plus_1_has_no_real_root(self):
        s = rv.root_structure(uv(1, 0, 1))
        self.assertEqual(s["count"], 0)
        self.assertEqual(s["roots"], [])

    def test_repeated_factors(self):
        # (x-1)^2 (x+2)^3 = x^5 + 4x^4 + x^3 - 10x^2 - 4x + 8
        p = rv._expand_product([uv(-1, 1), uv(-1, 1), uv(2, 1), uv(2, 1), uv(2, 1)])
        s = rv.root_structure(p)
        self.assertEqual(s["count"], 2)
        self.assertEqual(s["mult"], [3, 2])
        self.assertEqual(s["roots"][0]["value"], Fraction(-2))
        self.assertEqual(s["roots"][1]["value"], Fraction(1))

    def test_x2_2_times_x2_3(self):
        p = rv._expand_product([uv(-2, 0, 1), uv(-3, 0, 1)])
        s = rv.root_structure(p)
        self.assertEqual(s["count"], 4)
        self.assertEqual(s["mult"], [1, 1, 1, 1])
        mids = [(r["interval"][0] + r["interval"][1]) / 2 for r in s["roots"]]
        self.assertEqual(mids, sorted(mids))
        # order -sqrt3 < -sqrt2 < sqrt2 < sqrt3: outer roots farther from 0
        self.assertGreater(abs(mids[0]), abs(mids[1]))
        self.assertGreater(abs(mids[3]), abs(mids[2]))

    def test_wide_rational_roots_disjoint(self):
        p = rv._expand_product([uv(-1, B), uv(-2, B)])
        s = rv.root_structure(p)
        self.assertEqual(s["count"], 2)
        self.assertEqual(s["mult"], [1, 1])
        v0 = s["roots"][0]["value"]
        v1 = s["roots"][1]["value"]
        self.assertEqual(v0, Fraction(1, B))
        self.assertEqual(v1, Fraction(2, B))
        self.assertLess(v0, v1)

    def test_square_free_part_repeated(self):
        p = rv._expand_product([uv(-1, 1), uv(-1, 1), uv(2, 1), uv(2, 1), uv(2, 1)])
        self.assertEqual(rv.square_free_part(p), uv(-2, 1, 1))  # (x-1)(x+2)

    def test_square_free_part_already(self):
        self.assertEqual(rv.square_free_part(uv(-2, 0, 1)), uv(-2, 0, 1))

    def test_rational_roots_zero(self):
        self.assertEqual(rv.rational_roots(uv(0, 1)), [Fraction(0)])

    def test_rational_roots_2x_1(self):
        self.assertEqual(rv.rational_roots(uv(-1, 2)), [Fraction(1, 2)])


class Signs(unittest.TestCase):
    def _pos_sqrt2(self):
        s = rv.root_structure(uv(-2, 0, 1))
        return [r for r in s["roots"] if (r["interval"][0] + r["interval"][1]) / 2 > 0][0]

    def _neg_sqrt2(self):
        s = rv.root_structure(uv(-2, 0, 1))
        return [r for r in s["roots"] if (r["interval"][0] + r["interval"][1]) / 2 < 0][0]

    def _st(self):
        return rv.sturm_sequence(rv._canon(uv(-2, 0, 1)))

    def test_sign_x2_2_at_sqrt2_is_zero(self):
        self.assertEqual(rv.sign_at_root(uv(-2, 0, 1), self._st(), self._pos_sqrt2(), uv(-2, 0, 1)), 0)

    def test_sign_x_1_at_sqrt2_positive(self):
        self.assertEqual(rv.sign_at_root(uv(-2, 0, 1), self._st(), self._pos_sqrt2(), uv(-1, 1)), 1)

    def test_sign_x_2_at_sqrt2_negative(self):
        self.assertEqual(rv.sign_at_root(uv(-2, 0, 1), self._st(), self._pos_sqrt2(), uv(-2, 1)), -1)

    def test_sign_x2_2_at_neg_sqrt2_is_zero(self):
        self.assertEqual(rv.sign_at_root(uv(-2, 0, 1), self._st(), self._neg_sqrt2(), uv(-2, 0, 1)), 0)

    def test_sign_x2_3_at_sqrt2_negative(self):
        self.assertEqual(rv.sign_at_root(uv(-2, 0, 1), self._st(), self._pos_sqrt2(), uv(-3, 0, 1)), -1)

    def test_sign_x_plus_1_at_sqrt2_positive(self):
        self.assertEqual(rv.sign_at_root(uv(-2, 0, 1), self._st(), self._pos_sqrt2(), uv(1, 1)), 1)

    def test_sign_x2_2_at_sqrt3_positive(self):
        # the +root of (x^2-2)(x^2-3) equal to sqrt(3): x^2-2 -> 1
        p = rv._expand_product([uv(-2, 0, 1), uv(-3, 0, 1)])
        s = rv.root_structure(p)
        r3 = s["roots"][3]  # sqrt(3)
        st = rv.sturm_sequence(rv._canon(p))
        self.assertEqual(rv.sign_at_root(p, st, r3, uv(-2, 0, 1)), 1)

    def test_sign_x2_3_at_sqrt2_negative(self):
        p = rv._expand_product([uv(-2, 0, 1), uv(-3, 0, 1)])
        s = rv.root_structure(p)
        r2 = s["roots"][2]  # sqrt(2)
        st = rv.sturm_sequence(rv._canon(p))
        self.assertEqual(rv.sign_at_root(p, st, r2, uv(-3, 0, 1)), -1)


class Compare(unittest.TestCase):
    def test_equal_same_root_different_poly(self):
        # +root of x^2-2 == +root of (x^2-2)(x-7)
        pa = uv(-2, 0, 1)
        pb = rv._expand_product([uv(-2, 0, 1), uv(-7, 1)])
        a = rv.root_structure(pa)["roots"][1]   # +sqrt(2)
        b = rv.root_structure(pb)["roots"][1]   # +sqrt(2)
        self.assertEqual(
            rv.compare_roots(pa, a, rv.sturm_sequence(pa), pb, b, rv.sturm_sequence(pb)),
            "equal")

    def test_less_neg_sqrt2_vs_sqrt2(self):
        pa = uv(-2, 0, 1)
        s = rv.root_structure(pa)
        self.assertEqual(
            rv.compare_roots(pa, s["roots"][0], rv.sturm_sequence(pa),
                             pa, s["roots"][1], rv.sturm_sequence(pa)),
            "less")

    def test_greater_sqrt3_vs_sqrt2(self):
        p = rv._expand_product([uv(-2, 0, 1), uv(-3, 0, 1)])
        s = rv.root_structure(p)
        self.assertEqual(
            rv.compare_roots(p, s["roots"][3], rv.sturm_sequence(p),
                             p, s["roots"][2], rv.sturm_sequence(p)),
            "greater")

    def test_less_touching_intervals(self):
        # -sqrt(14) vs the middle-ish root of x^3-3x+1: touching isolators must
        # still refine to the correct order (regression: touch-at-boundary bug).
        pa = uv(-14, 0, 1)
        pb = uv(1, -3, 0, 1)
        sa, sb = rv.root_structure(pa), rv.root_structure(pb)
        self.assertEqual(
            rv.compare_roots(pa, sa["roots"][0], rv.sturm_sequence(pa),
                             pb, sb["roots"][1], rv.sturm_sequence(pb)),
            "less")


class CheckMode(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.mkdtemp()
        cls.fixture = os.path.join(cls.tmp, "fixture.tsv")
        rows = rv.generate_rows(rv.DEFAULT_SEED)
        rv.write_fixture(rows, cls.fixture, rv.DEFAULT_SEED)
        with open(cls.fixture) as f:
            cls._text = f.read().split("\n")
        # first data row (after 6 comments + 1 column header)
        cls._data = [ln for ln in cls._text if ln and not ln.startswith("#")][1:]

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
        self.assertIn("ok:", out)

    def test_check_fails_changed_value(self):
        row = next(ln for ln in self._data if ln.startswith("sign\t"))
        cells = row.split("\t")
        cells[6] = "+1" if cells[6] != "+1" else "-1"
        new_row = "\t".join(cells)
        lines = self._text[:7] + [ln if ln != row else new_row for ln in self._data]
        p = self._write("changed.tsv", lines)
        code, out = run_check(p)
        self.assertNotEqual(code, 0)
        self.assertIn("refuse", out)

    def test_check_fails_missing_row(self):
        lines = self._text[:7] + self._data[:-1]
        p = self._write("missing.tsv", lines)
        code, out = run_check(p)
        self.assertNotEqual(code, 0)
        self.assertIn("missing row", out)

    def test_check_fails_duplicate_row(self):
        lines = self._text[:7] + self._data + [self._data[0]]
        p = self._write("dup.tsv", lines)
        code, out = run_check(p)
        self.assertNotEqual(code, 0)
        self.assertIn("unexpected/duplicate row", out)

    def test_check_fails_malformed_row(self):
        bad = "\t".join(self._data[0].split("\t")[:5])  # too few columns
        lines = self._text[:7] + self._data + [bad]
        p = self._write("bad.tsv", lines)
        code, out = run_check(p)
        self.assertNotEqual(code, 0)


if __name__ == "__main__":
    unittest.main()
