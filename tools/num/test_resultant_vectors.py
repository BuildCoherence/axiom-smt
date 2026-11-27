#!/usr/bin/env python3
"""Hand-derived tests for the resultant and discriminant reference vectors.

The expected values below are computed by hand (the root formula, the
exchange law, closed discriminant forms), not by the code under test. The
Sylvester determinant is cross-checked between the cofactor path, field
elimination at evaluation points, and the evaluation-interpolation path.
The ``check`` tests build a fixture, verify ``check`` passes, then verify a
changed value / unknown kind / missing row / duplicated row / malformed row
are each refused.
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

MODULE_PATH = os.path.join(os.path.dirname(__file__), "resultant_vectors.py")
_spec = importlib.util.spec_from_file_location("resultant_vectors", MODULE_PATH)
rv = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(rv)

F = Fraction


def M(*terms):
    """terms: ((e0, e1, e2), coeff) -> multivariate polynomial dict."""
    return rv.mvp_from_terms(list(terms))


def run_check(path):
    """Run the tool's check; return (return_code, printed_text)."""
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        code = rv.cmd_check(argparse.Namespace(fixture=path))
    return code, buf.getvalue()


class ResultantReference(unittest.TestCase):
    def test_linear_first_is_evaluation(self):
        # res(x1 - 2, 3 x1 + 5) in x1 = g(2) = 11.
        f = M(((0, 1, 0), 1), ((0, 0, 0), -2))
        g = M(((0, 1, 0), 3), ((0, 0, 0), 5))
        self.assertEqual(rv.res_ref1(f, g, 1), M(((0, 0, 0), 11)))

    def test_quadratic_pair(self):
        # res(x^2 - 1, x^2 + 1) = (g(i) g(-i)) = 4, by the root formula.
        f = M(((2, 0, 0), 1), ((0, 0, 0), -1))
        g = M(((2, 0, 0), 1), ((0, 0, 0), 1))
        self.assertEqual(rv.res_ref1(f, g, 0), M(((0, 0, 0), 4)))

    def test_bivariate_sign_case(self):
        # res(-x1, 3 x1 - 2 x1^3 - x0^2) in x1: the root formula gives
        # (-1)^3 * g(0) = x0^2. SymPy 1.14.0's own resultant gives -x0^2
        # here (its swap defect); the Sylvester determinant gives +x0^2.
        f = M(((0, 1, 0), -1))
        g = M(((0, 1, 0), 3), ((0, 3, 0), -2), ((2, 0, 0), -1))
        self.assertEqual(rv.res_ref1(f, g, 1), M(((2, 0, 0), 1)))

    def test_exchange_law_odd_product(self):
        # deg f = 1, deg g = 3 in x0: res(g, f) = -res(f, g).
        f = M(((1, 0, 0), 1), ((0, 0, 0), -2))
        g = M(((3, 0, 0), 1), ((1, 0, 0), 1))
        self.assertEqual(rv.res_ref1(g, f, 0), rv.mvp_neg(rv.res_ref1(f, g, 0)))

    def test_exchange_law_even_product(self):
        # deg f = 1, deg g = 2 in x0: res(g, f) = res(f, g).
        f = M(((1, 0, 0), 1), ((0, 0, 0), 1))
        g = M(((2, 0, 0), 1), ((0, 0, 0), -3))
        self.assertEqual(rv.res_ref1(g, f, 0), rv.res_ref1(f, g, 0))

    def test_constant_operand(self):
        # res(2, x^2 + 3) = 2^2; res(x, 2) = 2^1.
        c2 = M(((0, 0, 0), 2))
        quad = M(((2, 0, 0), 1), ((0, 0, 0), 3))
        self.assertEqual(rv.res_ref1(c2, quad, 0), M(((0, 0, 0), 4)))
        lin = M(((1, 0, 0), 1))
        self.assertEqual(rv.res_ref1(lin, c2, 0), M(((0, 0, 0), 2)))

    def test_zero_conventions(self):
        z = rv.mvp_zero()
        five = M(((0, 0, 0), 5))
        lin = M(((1, 0, 0), 1), ((0, 0, 0), 1))
        self.assertEqual(rv.res_ref1(z, z, 0), z)
        self.assertEqual(rv.res_ref1(z, five, 0), M(((0, 0, 0), 1)))
        self.assertEqual(rv.res_ref1(five, z, 0), M(((0, 0, 0), 1)))
        self.assertEqual(rv.res_ref1(z, lin, 0), z)
        self.assertEqual(rv.res_ref1(lin, z, 0), z)


class DiscriminantReference(unittest.TestCase):
    def test_quadratic_formula(self):
        # disc(2 x^2 - 1) = b^2 - 4 a c = 8.
        f = M(((2, 0, 0), 2), ((0, 0, 0), -1))
        self.assertEqual(rv.disc_ref1(f, 0), M(((0, 0, 0), 8)))

    def test_x_squared_minus_one(self):
        f = M(((2, 0, 0), 1), ((0, 0, 0), -1))
        self.assertEqual(rv.disc_ref1(f, 0), M(((0, 0, 0), 4)))

    def test_cubic_formula(self):
        # disc(x^3 + p x + q) = -4 p^3 - 27 q^2; p = 1, q = 2 gives -112.
        f = M(((3, 0, 0), 1), ((1, 0, 0), 1), ((0, 0, 0), 2))
        self.assertEqual(rv.disc_ref1(f, 0), M(((0, 0, 0), -112)))

    def test_repeated_root_is_zero(self):
        f = M(((2, 0, 0), 1), ((1, 0, 0), -2), ((0, 0, 0), 1))  # (x - 1)^2
        self.assertEqual(rv.disc_ref1(f, 0), rv.mvp_zero())

    def test_constant_and_linear_are_one(self):
        self.assertEqual(rv.disc_ref1(M(((0, 0, 0), 7)), 0), M(((0, 0, 0), 1)))
        self.assertEqual(
            rv.disc_ref1(M(((1, 0, 0), 1), ((0, 0, 0), 3)), 0),
            M(((0, 0, 0), 1)),
        )


class Determinant(unittest.TestCase):
    def _random_pair(self, rng, var, max_deg):
        f = rv.gen_sparse(rng, 1 + rng.randrange(2), var, 1 + rng.randrange(max_deg))
        g = rv.gen_sparse(rng, 1 + rng.randrange(2), var, 1 + rng.randrange(max_deg))
        return f, g

    def test_sylvester_det_matches_cofactor_at_large_sizes(self):
        # The evaluation-interpolation path (used above COFACTOR_MAX) must
        # agree with the plain cofactor expansion at sizes it handles.
        rng = random.Random(7)
        for _ in range(3):
            var = rng.randrange(3)
            f = rv.gen_sparse(rng, 1 + rng.randrange(2), var, 3 + rng.randrange(2))
            g = rv.gen_sparse(rng, 1 + rng.randrange(2), var, 3 + rng.randrange(2))
            mat = rv.sylvester_matrix(f, g, var)
            self.assertGreater(len(mat), rv.COFACTOR_MAX)
            self.assertEqual(rv._sylvester_det(f, g, var), rv.det_cofactor(mat))

    def test_cofactor_matches_field_elimination_at_points(self):
        rng = random.Random(11)
        for _ in range(5):
            var = rng.randrange(3)
            f, g = self._random_pair(rng, var, 3)
            d = rv._sylvester_det(f, g, var)
            for pt in rv.VERIFY_PTS:
                mat = [
                    [rv.mvp_eval(entry, pt) for entry in row]
                    for row in rv.sylvester_matrix(f, g, var)
                ]
                self.assertEqual(rv.mvp_eval(d, pt), rv._det_over_q(mat))

    def test_interp_roundtrip(self):
        rng = random.Random(13)
        for _ in range(4):
            deg = rng.randrange(5)
            coeffs = [F(rng.randrange(-9, 10)) for _ in range(deg + 1)]
            grid = [F(i) for i in range(deg + 1)]
            values = [
                sum(c * i**k for k, c in enumerate(coeffs)) for i in grid
            ]
            self.assertEqual(rv._interp(values, grid), coeffs)


class SymPySwapCorrection(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        try:
            cls.sp = rv._import_sympy()
        except Exception as e:  # SymPy absent: nothing to confirm
            raise unittest.SkipTest(f"SymPy unavailable: {e}")
        cls.gens = rv._gens(cls.sp)

    def test_swap_defect_corrected(self):
        # res(-x, x^3 + 1) in x: the definition gives -1; SymPy 1.14.0's own
        # resultant gives +1 (the uncorrected swap); the corrected second
        # reference gives -1.
        a = M(((1, 0, 0), -1))
        b = M(((3, 0, 0), 1), ((0, 0, 0), 1))
        self.assertEqual(
            rv._sp_val(self.sp, rv._sp_resultant(self.sp, a, b, self.gens, 0), self.gens),
            rv.res_ref1(a, b, 0),
        )
        self.assertEqual(
            rv._sp_val(self.sp, rv._sp_resultant(self.sp, a, b, self.gens, 0), self.gens),
            M(((0, 0, 0), -1)),
        )

    def test_agrees_with_the_first_reference_on_shaped_pairs(self):
        rng = random.Random(17)
        for _ in range(4):
            var = rng.randrange(3)
            # degree of a below degree of b, odd product: the swap case.
            f = rv.gen_sparse(rng, 1, var, 1 + 2 * rng.randrange(2))
            g = rv.gen_sparse(rng, 1 + rng.randrange(2), var, 3)
            if rv.deg_in(f, var) >= rv.deg_in(g, var):
                continue
            self.assertEqual(
                rv._sp_val(
                    self.sp, rv._sp_resultant(self.sp, f, g, self.gens, var), self.gens
                ),
                rv.res_ref1(f, g, var),
            )


class CheckMode(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.mkdtemp()
        cls.fixture = os.path.join(cls.tmp, "fixture.tsv")
        rows = rv.generate_rows(rv.DEFAULT_SEED)
        rv.write_fixture(rows, cls.fixture, rv.DEFAULT_SEED)
        with open(cls.fixture) as f:
            cls._text = f.read().split("\n")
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

    def test_generate_is_deterministic(self):
        self.assertEqual(
            rv.generate_rows(rv.DEFAULT_SEED), rv.generate_rows(rv.DEFAULT_SEED)
        )

    def test_check_fails_changed_value(self):
        row = next(ln for ln in self._data if ln.split("\t")[0] == "res")
        cells = row.split("\t")
        cells[4] = "-1" if cells[4] != "-1" else "1"
        new_row = "\t".join(cells)
        lines = self._text[:7] + [
            ln if ln != row else new_row for ln in self._data
        ]
        p = self._write("changed.tsv", lines)
        code, out = run_check(p)
        self.assertNotEqual(code, 0)
        self.assertIn("refuse", out)

    def test_check_fails_unknown_kind(self):
        cells = self._data[0].split("\t")
        cells[0] = "bogus"
        bad = "\t".join(cells)
        lines = self._text[:7] + [
            ln if ln != self._data[0] else bad for ln in self._data
        ]
        p = self._write("kind.tsv", lines)
        code, out = run_check(p)
        self.assertNotEqual(code, 0)
        self.assertIn("refuse", out)

    def test_corpus_shape(self):
        specs = rv.build_corpus(rv.DEFAULT_SEED)
        self.assertLessEqual(len(specs), 300)
        kinds = [s[0] for s in specs]
        for kind in rv.KINDS:
            self.assertGreaterEqual(
                kinds.count(kind), 2, f"kind {kind} under-represented"
            )
        self.assertGreaterEqual(kinds.count("disc"), 60)
        self.assertGreaterEqual(kinds.count("res_swap") // 2, 30)
        nvars = set()
        for _, f, g, var in specs:
            used = {var}
            for p in (f, g):
                for e in p:
                    used.update(v for v in range(3) if e[v])
            nvars.add(len(used))
        self.assertEqual(nvars, {1, 2, 3})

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
        bad = "\t".join(self._data[0].split("\t")[:4])  # too few columns
        lines = self._text[:7] + self._data + [bad]
        p = self._write("bad.tsv", lines)
        code, out = run_check(p)
        self.assertNotEqual(code, 0)


if __name__ == "__main__":
    unittest.main()
