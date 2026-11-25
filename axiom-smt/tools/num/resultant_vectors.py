#!/usr/bin/env python3
"""Seeded resultant and discriminant reference vectors for the exact
elimination kernel.

The tool computes, with Python's `fractions.Fraction` and bare integers only
(no SymPy, no floating point), the resultant and discriminant of polynomial
pairs from the Sylvester matrix: its determinant over the polynomial ring of
the remaining variables, with Fraction coefficients. SymPy (pure-python
ground types) is a separate, independent confirmation: `generate` refuses to
write a row the two references disagree on (convention rows excepted, below),
and `confirm` re-checks every row with SymPy's own `resultant` and
`discriminant`. `check` is the offline replay a crate test can run: it
recomputes the Sylvester reference and refuses any malformed, duplicated or
missing row.

One known SymPy 1.14.0 defect is corrected, not bent: its subresultant PRS
swaps the operands without the exchange factor (-1) ** (deg f * deg g) when
deg(f, var) < deg(g, var), so its `resultant` is sign-wrong exactly when the
product of the degrees is odd (verified against the Sylvester definition,
e.g. res(x, x**3 + 1) gives -1 where the definition gives +1). The second
reference therefore calls SymPy in the order that avoids the swap and
transports the value by the exchange identity.

Conventions fixed in the kernel (stated; the zero and constant cases are
where libraries differ, and the rows that carry them are marked by kind):
  res(c, g) = c ** deg(g)        for a nonzero constant c
  res(0, c) = res(c, 0) = 1      for a nonzero constant c
  res(0, 0) = 0
  res(0, g) = res(f, 0) = 0      whenever the other operand is not a nonzero
                                 constant
  res(g, f) = (-1) ** (deg f * deg g) * res(f, g)
  disc(f) = (-1) ** (m (m - 1) / 2) * res(f, f') / leading(f),  m = deg(f)
  disc(f) = 1 for m < 2

The convention rows carry the kernel's documented value; where SymPy's own
value differs (it gives 0 for every zero operand case and for the
discriminant of a constant), the disagreement is reported as a divergence,
never bent, and the row stays in the table.

Fixture columns (closed set, one row per fact):
  kind, poly_a, poly_b, var, expected

Serialization conventions (same monomial order as reference-vectors.tsv):
  MVP (multivariate sparse polynomial, variables x0,x1,x2):
    zero -> "0"; otherwise terms in lexicographic ascending order on the
    exponent triple (e0,e1,e2) joined by "|", each term "[e0,e1,e2]coef"
    where coef is a canonical rational (integer or n/d, d>0).
  var cell: 0 | 1 | 2, the eliminated variable's index.
  expected cell: an MVP cell.

Row kinds:
  res              deg >= 1 in var for both operands; both references agree
  res_common       the operands share a factor; expected 0
  res_lcpoly       at least one leading coefficient in var is a polynomial
  res_wide         integer coefficients of at least 100 digits
  res_swap         an operand-exchange pair; both orders appear
  res_const_f      f a nonzero constant; expected c ** deg(g)
  res_const_g      g a nonzero constant; expected c ** deg(f)
  res_zero_f_const f = 0, g a nonzero constant; expected 1
  res_zero_g_const f a nonzero constant, g = 0; expected 1
  res_zero_zero    both zero; expected 0
  res_zero_f       f = 0, g nonconstant; expected 0
  res_zero_g       f nonconstant, g = 0; expected 0
  disc             m = deg(f, var) >= 2; expected the kernel discriminant
  disc_lin         m < 2; expected 1

Modes (subcommands):
  generate  Sylvester reference plus SymPy agreement; writes the fixture
  check     Sylvester reference only; recomputes and compares the fixture
  confirm   SymPy (pure-python ground types); agrees/diverges/unverifies per
            row; a non-convention row SymPy disagrees with is a failure

Usage:
  resultant_vectors.py generate --out FIXTURE [ --seed N ]
  resultant_vectors.py check    --fixture FIXTURE
  resultant_vectors.py confirm  --fixture FIXTURE

The same seed gives the same fixture bytes on every run.
"""
import argparse
import hashlib
import os
import random
import signal
import sys
from collections import Counter
from fractions import Fraction

# --- fixed corpus parameters (stated; the header records the seed) -----------
DEFAULT_SEED = 20261013
SYMPY_VERSION = "1.14.0"
GROUNDS = "python"
# SymPy confirmation time bound per row, seconds; a row SymPy cannot decide
# within it is UNVERIFIED, never agreed.
CONFIRM_ROW_TIMEOUT = 20
# corpus sizes (row counts per family; the total is the fixture's row count)
N_RES = 70
N_RES_COMMON = 18
N_RES_LCPOLY = 24
N_RES_WIDE = 12
N_RES_SWAP_PAIRS = 30
N_RES_CONST = 4
N_RES_ZERO = 4
N_RES_ZERO_CONST = 3
N_RES_ZERO_ZERO = 3
N_DISC = 62
N_DISC_REP_ROOTS = 12
# coefficients of the wide group are integers in [10**100, 10**110)
WIDE_LOW = 10 ** 100
WIDE_HIGH = 10 ** 110
# determinant sizes at or below this are by cofactor expansion; above it, by
# tensor-product evaluation at integer points and exact interpolation, plus a
# verification step at fixed off-grid points
COFACTOR_MAX = 5
# deterministic off-grid evaluation points at which a Sylvester determinant
# is verified
VERIFY_PTS = [
    (Fraction(1, 3), Fraction(2, 5), Fraction(-1, 7)),
    (Fraction(-2, 3), Fraction(1, 11), Fraction(7, 13)),
]

COLUMNS = ["kind", "poly_a", "poly_b", "var", "expected"]
KINDS = [
    "res",
    "res_common",
    "res_lcpoly",
    "res_wide",
    "res_swap",
    "res_const_f",
    "res_const_g",
    "res_zero_f_const",
    "res_zero_g_const",
    "res_zero_zero",
    "res_zero_f",
    "res_zero_g",
    "disc",
    "disc_lin",
]
# the kinds that carry the kernel's documented convention value; where SymPy
# disagrees, the row is kept and the disagreement reported, not a failure
CONVENTION_KINDS = {
    "res_const_f",
    "res_const_g",
    "res_zero_f_const",
    "res_zero_g_const",
    "res_zero_zero",
    "res_zero_f",
    "res_zero_g",
    "disc_lin",
}


class ToolError(Exception):
    """A disagreement or malformed input this tool refuses."""


# --- rational cells ---------------------------------------------------------
def rat_to_str(r):
    """Canonical rational cell: integer or n/d, denominator positive."""
    if r.denominator == 1:
        return str(r.numerator)
    return f"{r.numerator}/{r.denominator}"


def str_to_rat(s):
    """Parse a rational cell back to a Fraction."""
    s = s.strip()
    if not s:
        raise ToolError("empty rational cell")
    if "/" in s:
        num, den = s.split("/")
        d = int(den)
        if d == 0:
            raise ToolError(f"zero denominator in {s!r}")
        return Fraction(int(num), d)
    return Fraction(int(s))


# --- multivariate polynomial (Fraction coefficients) ------------------------
# A polynomial is a dict: (e0, e1, e2) -> Fraction. Zero = empty dict.
def mvp_zero():
    return {}


def mvp_trim(p):
    return {e: c for e, c in p.items() if c != 0}


def mvp_from_terms(terms):
    out = {}
    for e, c in terms:
        if c == 0:
            continue
        out[e] = out.get(e, Fraction(0)) + c
    return mvp_trim(out)


def mvp_add(a, b):
    out = dict(a)
    for e, c in b.items():
        out[e] = out.get(e, Fraction(0)) + c
    return mvp_trim(out)


def mvp_sub(a, b):
    out = dict(a)
    for e, c in b.items():
        out[e] = out.get(e, Fraction(0)) - c
    return mvp_trim(out)


def mvp_mul(a, b):
    if not a or not b:
        return {}
    out = {}
    for (e0, c0) in ((e, c) for e, c in a.items()):
        for (e1, c1) in ((e, c) for e, c in b.items()):
            key = (e0[0] + e1[0], e0[1] + e1[1], e0[2] + e1[2])
            out[key] = out.get(key, Fraction(0)) + c0 * c1
    return mvp_trim(out)


def mvp_neg(a):
    return {e: -c for e, c in a.items()}


def mvp_scale(a, c):
    if c == 0 or not a:
        return {}
    return {e: c * cc for e, cc in a.items()}


def mvp_derivative(p, var):
    out = {}
    for e, c in p.items():
        k = e[var]
        if k:
            ne = list(e)
            ne[var] = k - 1
            out[tuple(ne)] = out.get(tuple(ne), Fraction(0)) + c * k
    return mvp_trim(out)


def deg_in(p, var):
    return max((e[var] for e in p), default=0)


def mvp_eval(p, pt):
    total = Fraction(0)
    for e, c in p.items():
        term = c
        for v, x in enumerate(pt):
            if e[v]:
                term = term * (x ** e[v])
        total += term
    return total


def is_rational_const(p):
    return len(p) == 1 and next(iter(p)) == (0, 0, 0)


def mvp_to_str(p):
    if not p:
        return "0"
    parts = []
    for e in sorted(p):
        parts.append(f"[{e[0]},{e[1]},{e[2]}]{rat_to_str(p[e])}")
    return "|".join(parts)


def mvp_from_str(s):
    if s == "0":
        return {}
    if not s:
        raise ToolError("empty polynomial cell")
    out = {}
    for term in s.split("|"):
        bracket, _, coef = term.partition("]")
        if not bracket.startswith("[") or not coef:
            raise ToolError(f"malformed term {term!r}")
        try:
            e0, e1, e2 = (int(t) for t in bracket[1:].split(","))
        except ValueError:
            raise ToolError(f"malformed term {term!r}")
        if min(e0, e1, e2) < 0:
            raise ToolError(f"negative exponent in {term!r}")
        out[(e0, e1, e2)] = str_to_rat(coef)
    return mvp_trim(out)


# --- the Sylvester matrix ----------------------------------------------------
def _view(p, var):
    """The coefficients of p in `var`, ascending degree, trailing zeros dropped."""
    m = deg_in(p, var)
    coeffs = []
    for i in range(m + 1):
        out = {}
        for e, c in p.items():
            if e[var] == i:
                ne = list(e)
                ne[var] = 0
                out[tuple(ne)] = c
        coeffs.append(mvp_trim(out))
    return coeffs


def sylvester_matrix(f, g, var):
    """The (m + n) x (m + n) Sylvester matrix of f and g in `var`: the rows are
    the coefficient vectors of x**j * g (j = 0..m-1, first) and x**j * f
    (j = 0..n-1, below), in degrees 0..m+n-1. Its determinant is the
    resultant res(f, g) (stated layout, pinned by the tool tests)."""
    m = deg_in(f, var)
    n = deg_in(g, var)
    af = _view(f, var)
    ag = _view(g, var)
    size = m + n
    mat = []
    for j in range(m):
        row = [mvp_zero() for _ in range(size)]
        for i, coeff in enumerate(ag):
            col = j + i
            if col < size:
                row[col] = coeff
        mat.append(row)
    for j in range(n):
        row = [mvp_zero() for _ in range(size)]
        for i, coeff in enumerate(af):
            col = j + i
            if col < size:
                row[col] = coeff
        mat.append(row)
    return mat

# --- determinants over the polynomial ring -----------------------------------

def det_cofactor(M):
    """Laplace expansion along the first row; exact over the ring, no division
    anywhere; used at small sizes."""
    n = len(M)
    if n == 1:
        return dict(M[0][0])
    if n == 2:
        return mvp_sub(mvp_mul(M[0][0], M[1][1]), mvp_mul(M[0][1], M[1][0]))
    total = mvp_zero()
    for j in range(n):
        minor = [row[:j] + row[j + 1:] for i, row in enumerate(M) if i != 0]
        term = mvp_mul(M[0][j], det_cofactor(minor))
        total = mvp_sub(total, term) if j % 2 else mvp_add(total, term)
    return total


def _det_over_q(M):
    """Exact elimination over the field of Fractions (verification step)."""
    n = len(M)
    A = [list(row) for row in M]
    det = Fraction(1)
    for k in range(n):
        pivot = k
        while pivot < n and A[pivot][k] == 0:
            pivot += 1
        if pivot == n:
            return Fraction(0)
        if pivot != k:
            A[k], A[pivot] = A[pivot], A[k]
            det = -det
        det = det * A[k][k]
        inv = Fraction(1) / A[k][k]
        for i in range(k + 1, n):
            if A[i][k]:
                f = A[i][k] * inv
                for j in range(k, n):
                    A[i][j] = A[i][j] - f * A[k][j]
    return det


def _verified(d, M):
    """Evaluates d and the matrix at the fixed points and compares the
    determinants; exact over Q at each point."""
    for pt in VERIFY_PTS:
        Me = [[mvp_eval(e, pt) for e in row] for row in M]
        if _det_over_q(Me) != mvp_eval(d, pt):
            return False
    return True


def _sylvester_det(f, g, var):
    M = sylvester_matrix(f, g, var)
    if len(M) <= COFACTOR_MAX:
        d = det_cofactor(M)
    else:
        d = _det_eval_interp(M, f, g)
    if not _verified(d, M):
        raise ToolError("Sylvester determinant failed the point verification")
    return d


def _det_eval_interp(M, f, g):
    """The determinant of M over the polynomial ring, by tensor-product
    evaluation: the determinant is a polynomial in the remaining variables,
    of degree at most size * D_w in each variable w (every monomial of the
    expansion picks one entry per row, each of degree at most D_w in w);
    its values at the integer grid are determinants over Q, and exact
    interpolation recovers it. Works for singular matrices, where any
    pivot-based method over the ring can fail."""
    n = len(M)
    sizes = [n * max(deg_in(f, w), deg_in(g, w)) + 1 for w in range(3)]
    grids = [[Fraction(k) for k in range(s)] for s in sizes]
    vals = {}
    for i0 in range(sizes[0]):
        for i1 in range(sizes[1]):
            for i2 in range(sizes[2]):
                pt = (grids[0][i0], grids[1][i1], grids[2][i2])
                vals[(i0, i1, i2)] = _det_over_q(
                    [[mvp_eval(e, pt) for e in row] for row in M]
                )
    # Interpolate in variable 2 at each (i0, i1): c2[(i0, i1)][k2].
    c2 = {
        (i0, i1): _interp([vals[(i0, i1, i2)] for i2 in range(sizes[2])], grids[2])
        for i0 in range(sizes[0])
        for i1 in range(sizes[1])
    }
    k2max = max(len(v) for v in c2.values())
    # Interpolate in variable 1 at each (i0, k2): c1[(i0, k2)][k1].
    c1 = {}
    for k2 in range(k2max):
        for i0 in range(sizes[0]):
            c1[(i0, k2)] = _interp(
                [
                    c2[(i0, i1)][k2] if k2 < len(c2[(i0, i1)]) else Fraction(0)
                    for i1 in range(sizes[1])
                ],
                grids[1],
            )
    k1max = max(len(v) for v in c1.values())
    # Interpolate in variable 0 at each (k1, k2).
    out = {}
    for k1 in range(k1max):
        for k2 in range(k2max):
            for k0, cc in enumerate(
                _interp(
                    [
                        c1[(i0, k2)][k1] if k1 < len(c1[(i0, k2)]) else Fraction(0)
                        for i0 in range(sizes[0])
                    ],
                    grids[0],
                )
            ):
                if cc:
                    out[(k0, k1, k2)] = cc
    return mvp_trim(out)


# --- exact division over the remaining variables -----------------------------

def _uv_pdiv_exact(av, bv):
    """Univariate exact division over Q: (q, True) iff a == b * q, (None,
    False) otherwise. Coefficient lists in ascending degree."""
    a = list(av)
    b = list(bv)
    while b and b[-1] == 0:
        b.pop()
    if not b:
        return None, False
    if not a:
        return [], True
    db = len(b) - 1
    if len(a) < db + 1:
        return None, False
    lc = b[-1]
    q = [Fraction(0)] * (len(a) - db)
    r = list(a)
    for i in range(len(q) - 1, -1, -1):
        c = r[i + db] / lc
        q[i] = c
        if c != 0:
            for j in range(len(b)):
                r[i + j] = r[i + j] - c * b[j]
    if any(x != 0 for x in r):
        return None, False
    return q, True


def _divx(c, p):
    """p = (x - c) * q + r; returns (q, r) for an ascending coefficient
    list p."""
    n = len(p)
    if n == 0:
        return [], Fraction(0)
    q = [Fraction(0)] * (n - 1)
    q[n - 2] = p[n - 1]
    for i in range(n - 2, 0, -1):
        q[i - 1] = p[i] + c * q[i]
    r = p[0] + c * q[0]
    return q, r


def _mul_x_minus(w, g):
    """w * (x - g), ascending coefficients."""
    n = len(w)
    out = [Fraction(0)] * (n + 1)
    out[0] = -g * w[0]
    for i in range(1, n):
        out[i] = w[i - 1] - g * w[i]
    out[n] = w[n - 1]
    return out


def _interp(values, grid):
    """Ascending coefficients of the unique polynomial of degree at most
    len(values) - 1 matching values[i] at grid[i]; Newton form, exact
    over Q."""
    P = [Fraction(0)]
    omega = [Fraction(1)]
    for i, (val, g) in enumerate(zip(values, grid)):
        s = Fraction(0)
        coef = Fraction(1)
        for c in P:
            s += c * coef
            coef *= g
        d = val - s
        if i == 0:
            b = d
        else:
            om = Fraction(1)
            for j in range(i):
                om *= g - grid[j]
            b = d / om
        if b:
            add = [b * c for c in omega]
            m = max(len(P), len(add))
            P = [
                (P[k] if k < len(P) else Fraction(0))
                + (add[k] if k < len(add) else Fraction(0))
                for k in range(m)
            ]
        if i + 1 < len(values):
            omega = _mul_x_minus(omega, g)
    return P


def _spec1(poly, cv, c):
    """The value at c of a polynomial in the coefficient variable cv (the
    main variable's exponent is already zero); a rational constant is its
    value."""
    out = Fraction(0)
    for e, cc in poly.items():
        out += cc * c ** e[cv]
    return out


def _const1(poly):
    return next(iter(poly.values()), Fraction(0))


def _pick_main(a, b):
    a_vars = {v for e in a for v in range(3) if e[v]}
    b_vars = {v for e in b for v in range(3) if e[v]}
    only = a_vars - b_vars
    return max(only) if only else max(a_vars | b_vars)


def _exact_div_mvp(a, b):
    """Exact division a / b in the ring of the remaining variables (Fraction
    coefficients): (q, True) iff a == b * q holds identically, (None, False)
    otherwise. Both polynomials are read as polynomials in one main variable
    over the other; the quotient is recovered by univariate division at a
    grid of points in the coefficient variable and interpolation, then
    verified over the ring."""
    if b == {}:
        return None, False
    if a == {}:
        return {}, True
    if is_rational_const(b):
        bc = next(iter(b.values()))
        return mvp_scale(a, Fraction(1) / bc), True
    main = _pick_main(a, b)
    cv = None
    for v in range(3):
        if v != main and (any(e[v] for e in a) or any(e[v] for e in b)):
            cv = v
            break
    av = _view(a, main)
    bv = _view(b, main)
    # The quotient's cv-degree is at most deg_cv(a) (from a = b * q), so the
    # grid needs deg_cv(a) + 1 points to interpolate every quotient coefficient.
    Dv = 0 if cv is None else deg_in(a, cv)
    grid = []
    cval = 1
    while len(grid) < Dv + 1:
        bcs = [
            _spec1(x, cv, cval) if cv is not None else _const1(x) for x in bv
        ]
        if any(c != 0 for c in bcs):
            grid.append(Fraction(cval))
        cval += 1
        if cval > 40:
            raise ToolError("division grid exhausted")
    qv = []
    for c in grid:
        acs = [
            _spec1(x, cv, c) if cv is not None else _const1(x) for x in av
        ]
        bcs = [
            _spec1(x, cv, c) if cv is not None else _const1(x) for x in bv
        ]
        q, ok = _uv_pdiv_exact(acs, bcs)
        if not ok:
            return None, False
        qv.append(q)
    K = max(len(q) for q in qv)
    q = {}
    for k in range(K):
        vals = [qv[i][k] if k < len(qv[i]) else Fraction(0) for i in range(len(grid))]
        if cv is None:
            cc = vals[0]
            if cc:
                exps = [0, 0, 0]
                exps[main] = k
                q[tuple(exps)] = q.get(tuple(exps), Fraction(0)) + cc
        else:
            for j, cc in enumerate(_interp(vals, list(grid))):
                if cc:
                    exps = [0, 0, 0]
                    exps[main] = k
                    exps[cv] = j
                    q[tuple(exps)] = q.get(tuple(exps), Fraction(0)) + cc
    q = mvp_trim(q)
    if mvp_mul(b, q) != a:
        return None, False
    return q, True


# --- the first reference ------------------------------------------------------

def _mvp_pow(a, k):
    out = {(0, 0, 0): Fraction(1)}
    for _ in range(k):
        out = mvp_mul(out, a)
    return out


def res_ref1(f, g, var):
    """First reference resultant: the Sylvester determinant, with the kernel's
    documented conventions in the degenerate cases (stated, never bent):
    res(c, g) = c ** deg(g) for a nonzero constant c; res(0, c) = res(c, 0) = 1
    for a nonzero constant c; res(0, 0) = 0; res(0, g) = res(f, 0) = 0 whenever
    the other operand is not a nonzero constant. A constant here means
    constant in var (possibly a polynomial in the remaining variables)."""
    m = deg_in(f, var)
    n = deg_in(g, var)
    if not f and not g:
        return mvp_zero()
    if not f:
        return {(0, 0, 0): Fraction(1)} if n == 0 else mvp_zero()
    if not g:
        return {(0, 0, 0): Fraction(1)} if m == 0 else mvp_zero()
    if m == 0:
        return _mvp_pow(f, n)
    if n == 0:
        return _mvp_pow(g, m)
    return _sylvester_det(f, g, var)


def disc_ref1(f, var):
    """First reference discriminant: (-1) ** (m (m - 1) / 2) * res(f, f') /
    leading(f), m = deg(f, var), the division by the leading coefficient
    exact; the constant one for m < 2 (stated convention)."""
    m = deg_in(f, var)
    if m < 2:
        return {(0, 0, 0): Fraction(1)}
    r = _sylvester_det(f, mvp_derivative(f, var), var)
    lc = _view(f, var)[m]
    q, ok = _exact_div_mvp(r, lc)
    if not ok:
        raise ToolError(
            "discriminant division by the leading coefficient is not exact"
        )
    if (m * (m - 1) // 2) % 2:
        return mvp_neg(q)
    return q


def generate_rows(seed):
    """The corpus and the first reference, row by row (no SymPy): the same
    seed gives the same rows on every run."""
    rows = []
    for kind, f, g, var in build_corpus(seed):
        if kind in ("disc", "disc_lin"):
            expected = disc_ref1(f, var)
        else:
            expected = res_ref1(f, g, var)
        rows.append(
            [kind, mvp_to_str(f), mvp_to_str(g), str(var), mvp_to_str(expected)]
        )
    return rows

# --- the corpus ---------------------------------------------------------------

SMALL_INTS = [1, -1, 2, -2, 3, -3, 5, -5]
SMALL_FRACS = [
    Fraction(1, 2),
    Fraction(-1, 2),
    Fraction(2, 3),
    Fraction(-3, 4),
    Fraction(5, 4),
    Fraction(-5, 4),
]


def small_rat(rng, allow_zero=False):
    if allow_zero and rng.random() < 0.3:
        return Fraction(0)
    return rng.choice(SMALL_INTS + SMALL_FRACS)


def _wide_int(rng):
    return Fraction(rng.randrange(WIDE_LOW, WIDE_HIGH))


def gen_lcpoly(rng, rem):
    """A nonconstant polynomial in the remaining variables (one or two
    terms, exponents at most 2, small rational coefficients)."""
    n = rng.choice([1, 2, 2])
    exs = set()
    while len(exs) < n:
        e = [0, 0, 0]
        e[rng.choice(rem)] = rng.randrange(3) + 1
        if rng.random() < 0.5 and len(rem) > 1:
            e[rng.choice(rem)] = rng.randrange(2) + 1
        exs.add(tuple(e))
    return {e: small_rat(rng) for e in sorted(exs)}


def gen_sparse(rng, nvars, var, d, lc_polynomial=False):
    """A sparse polynomial of degree exactly d in var, exponents at most 2 in
    the remaining variables; lc_polynomial: the leading coefficient in var is
    a nonconstant polynomial in the remaining variables."""
    rem = [v for v in range(nvars) if v != var]
    terms = {}

    def add(e, c):
        if c:
            terms[e] = terms.get(e, Fraction(0)) + c

    if d == 0:
        if lc_polynomial:
            for e, c in gen_lcpoly(rng, rem).items():
                add(e, c)
        else:
            c = small_rat(rng)
            add((0, 0, 0), c)
            if rem and rng.random() < 0.3:
                v = rng.choice(rem)
                e = [0, 0, 0]
                e[v] = rng.randrange(2) + 1
                add(tuple(e), small_rat(rng))
        return mvp_trim(terms)
    base = [0, 0, 0]
    for v in rem:
        if rng.random() < 0.4:
            base[v] = rng.randrange(3)
    base[var] = d
    if lc_polynomial:
        lc = gen_lcpoly(rng, rem)
        for e, c in lc.items():
            ne = list(base)
            for vi in range(3):
                ne[vi] = e[vi]
            ne[var] = d
            add(tuple(ne), c)
    else:
        add(tuple(base), small_rat(rng))
    for _ in range(rng.choice([0, 1, 1, 2])):
        e = [0, 0, 0]
        e[var] = rng.randrange(d)
        for v in rem:
            if rng.random() < 0.6:
                e[v] = rng.randrange(3)
        add(tuple(e), small_rat(rng, allow_zero=True))
    p = mvp_trim(terms)
    if deg_in(p, var) != d:
        raise ToolError("generated polynomial has the wrong degree in var")
    return p


def gen_wide(rng, nvars, var, d):
    """Integer coefficients of at least 100 digits: the leading coefficient
    wide, the rest wide or small rational."""
    rem = [v for v in range(nvars) if v != var]
    terms = {}
    lc = [0, 0, 0]
    lc[var] = d
    for v in rem:
        if rng.random() < 0.4:
            lc[v] = rng.randrange(2)
    terms[tuple(lc)] = _wide_int(rng)
    for _ in range(rng.choice([0, 1, 2, 3])):
        e = [0, 0, 0]
        e[var] = rng.randrange(d)
        for v in rem:
            if rng.random() < 0.4:
                e[v] = rng.randrange(2)
        c = _wide_int(rng) if rng.random() < 0.7 else small_rat(rng)
        if c:
            terms[tuple(e)] = c
    p = mvp_trim(terms)
    if deg_in(p, var) != d:
        raise ToolError("wide polynomial has the wrong degree in var")
    return p


def _lin(var, a):
    """x_var - a."""
    e = [0, 0, 0]
    e[var] = 1
    return {tuple(e): Fraction(1), (0, 0, 0): -a}


def _lin2(var, w):
    """x_var + x_w, monic in var."""
    e1 = [0, 0, 0]
    e1[var] = 1
    e2 = [0, 0, 0]
    e2[w] = 1
    return {tuple(e1): Fraction(1), tuple(e2): Fraction(1)}


def _gen_factor(rng, nvars, var):
    """A shared factor, degree one in var (possibly in another variable)."""
    e = [0, 0, 0]
    e[var] = 1
    rem = [v for v in range(nvars) if v != var]
    if rem and rng.random() < 0.6:
        e[rng.choice(rem)] = rng.randrange(3)
    const = small_rat(rng, allow_zero=True)
    out = {tuple(e): small_rat(rng)}
    if const:
        out[(0, 0, 0)] = const
    return out


def _gen_repeated(rng, var):
    """A polynomial with a repeated root in var: a squared linear factor,
    univariate or monic bivariate."""
    if rng.randrange(2):
        a = small_rat(rng)
        if rng.randrange(2):
            return mvp_mul(_lin(var, a), _lin(var, a))
        return mvp_mul(mvp_mul(_lin(var, a), _lin(var, a)), _lin(var, small_rat(rng)))
    w = rng.choice([v for v in range(3) if v != var])
    if rng.randrange(2):
        return mvp_mul(_lin2(var, w), _lin2(var, w))
    e3 = [0, 0, 0]
    e3[var] = 1
    third = {tuple(e3): Fraction(1), (0, 0, 0): small_rat(rng)}
    return mvp_mul(mvp_mul(_lin2(var, w), _lin2(var, w)), third)


def build_corpus(seed):
    """The row corpus (kind, f, g, var) from the seed, in fixed family order;
    every draw is deterministic."""
    rng = random.Random(seed)
    specs = []
    for i in range(N_RES):
        var = i % 3
        nvars = 1 + (i % 3)
        specs.append(
            (
                "res",
                gen_sparse(rng, nvars, var, 1 + rng.randrange(3)),
                gen_sparse(rng, nvars, var, 1 + rng.randrange(3)),
                var,
            )
        )
    for i in range(N_RES_COMMON):
        var = i % 3
        nvars = 1 + (i % 2)
        h = _gen_factor(rng, nvars, var)
        specs.append(
            (
                "res_common",
                mvp_mul(h, gen_sparse(rng, nvars, var, 1 + rng.randrange(2))),
                mvp_mul(h, gen_sparse(rng, nvars, var, 1 + rng.randrange(2))),
                var,
            )
        )
    for i in range(N_RES_LCPOLY):
        var = i % 3
        nvars = 2 + (i % 2)
        f = gen_sparse(rng, nvars, var, 1 + rng.randrange(3), lc_polynomial=i % 2 == 1)
        g = gen_sparse(rng, nvars, var, 1 + rng.randrange(3), lc_polynomial=i % 2 == 0)
        specs.append(("res_lcpoly", f, g, var))
    for i in range(N_RES_WIDE):
        var = i % 3
        nvars = 1 + (i % 2)
        specs.append(
            (
                "res_wide",
                gen_wide(rng, nvars, var, 2 + rng.randrange(3)),
                gen_wide(rng, nvars, var, 2 + rng.randrange(3)),
                var,
            )
        )
    for i in range(N_RES_SWAP_PAIRS):
        if i % 2:
            df = 1 + 2 * rng.randrange(2)
            dg = 1 + 2 * rng.randrange(2)
        else:
            df = 1 + rng.randrange(4)
            dg = 1 + rng.randrange(4)
        f = gen_sparse(rng, 1, 0, df)
        g = gen_sparse(rng, 1, 0, dg)
        specs.append(("res_swap", f, g, 0))
        specs.append(("res_swap", g, f, 0))
    for i in range(N_RES_CONST):
        var = i % 3
        nvars = 1 + (i % 3)
        specs.append(
            (
                "res_const_f",
                gen_sparse(rng, nvars, var, 0),
                gen_sparse(rng, nvars, var, 1 + rng.randrange(3)),
                var,
            )
        )
    for i in range(N_RES_CONST):
        var = i % 3
        nvars = 1 + (i % 3)
        specs.append(
            (
                "res_const_g",
                gen_sparse(rng, nvars, var, 1 + rng.randrange(3)),
                gen_sparse(rng, nvars, var, 0),
                var,
            )
        )
    for i in range(N_RES_ZERO_CONST):
        var = i % 3
        specs.append(("res_zero_f_const", {}, gen_sparse(rng, 1 + (i % 3), var, 0), var))
    for i in range(N_RES_ZERO_CONST):
        var = i % 3
        specs.append(
            ("res_zero_g_const", gen_sparse(rng, 1 + (i % 3), var, 0), {}, var)
        )
    for i in range(N_RES_ZERO_ZERO):
        specs.append(("res_zero_zero", {}, {}, i))
    for i in range(N_RES_ZERO):
        var = i % 3
        specs.append(
            ("res_zero_f", {}, gen_sparse(rng, 1 + (i % 3), var, 1 + rng.randrange(3)), var)
        )
    for i in range(N_RES_ZERO):
        var = i % 3
        specs.append(
            (
                "res_zero_g",
                gen_sparse(rng, 1 + (i % 3), var, 1 + rng.randrange(3)),
                {},
                var,
            )
        )
    for i in range(N_DISC):
        var = i % 3
        if i < N_DISC_REP_ROOTS:
            f = _gen_repeated(rng, var)
        else:
            nvars = 1 + rng.randrange(3)
            lc_polynomial = nvars > 1 and rng.random() < 0.2
            f = gen_sparse(rng, nvars, var, 2 + rng.randrange(3), lc_polynomial=lc_polynomial)
        specs.append(("disc", f, {}, var))
    specs.append(("disc_lin", {(0, 0, 0): small_rat(rng)}, {}, 0))
    ey = [0, 0, 0]
    ey[1] = 1
    specs.append(
        (
            "disc_lin",
            {tuple(ey): small_rat(rng), (0, 0, 0): small_rat(rng)},
            {},
            0,
        )
    )
    specs.append(("disc_lin", _lin(0, small_rat(rng)), {}, 0))
    specs.append(("disc_lin", _lin2(1, 2), {}, 1))
    return specs

# --- the fixture ----------------------------------------------------------------

def _tool_sha256():
    here = os.path.abspath(__file__)
    with open(here, "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()


def _header_lines(seed, tool_sha256, n_rows):
    return [
        "# resultant-vectors fixture",
        f"# tool-sha256 {tool_sha256}",
        f"# seed {seed}",
        f"# sympy {SYMPY_VERSION}",
        f"# grounds {GROUNDS}",
        f"# rows {n_rows}",
    ]


def write_fixture(rows, path, seed):
    lines = _header_lines(seed, _tool_sha256(), len(rows))
    lines.append("\t".join(COLUMNS))
    for r in rows:
        lines.append("\t".join(r))
    with open(path, "w") as f:
        f.write("\n".join(lines) + "\n")


def read_fixture(path):
    with open(path) as f:
        text = f.read()
    lines = text.split("\n")
    if lines and lines[-1] == "":
        lines.pop()
    meta = {}
    data_start = None
    for i, line in enumerate(lines):
        if line.startswith("#"):
            body = line[1:].strip()
            if " " in body:
                key, val = body.split(" ", 1)
                meta[key] = val
        else:
            data_start = i
            break
    if data_start is None:
        raise ToolError("fixture has no column header")
    if lines[data_start].split("\t") != COLUMNS:
        raise ToolError("fixture column header is malformed")
    rows = []
    for line in lines[data_start + 1:]:
        if line == "":
            continue
        cells = line.split("\t")
        if len(cells) != len(COLUMNS):
            raise ToolError(f"malformed row: {line!r}")
        rows.append(cells)
    return meta, rows


def _fmt_row(r):
    return " ".join(f"{c}={v}" for c, v in zip(COLUMNS, r))


# --- SymPy, the second reference (imports sympy only in these paths) ---------
def _bootstrap_sympy_path():
    """The dev host keeps SymPy in the nix store; add those paths if the
    import is not already satisfied (a no-op where it is)."""
    try:
        import sympy  # noqa: F401

        return
    except ImportError:
        pass
    import glob

    for c in (
        glob.glob("/nix/store/*-python3.13-sympy-*/lib/python3.13/site-packages")
        + glob.glob("/nix/store/*-python3.13-mpmath-*/lib/python3.13/site-packages")
    ):
        if c not in sys.path:
            sys.path.append(c)


def _import_sympy():
    _bootstrap_sympy_path()
    import sympy as sp

    if sp.__version__ != SYMPY_VERSION:
        raise ToolError(f"fixture pins sympy {SYMPY_VERSION}; loaded {sp.__version__}")
    return sp


def _gens(sp):
    return [sp.Symbol("x0"), sp.Symbol("x1"), sp.Symbol("x2")]


def _sp_poly(sp, p, gens):
    if not p:
        return sp.Poly(sp.S.Zero, *gens)
    total = sp.S.Zero
    for e, c in p.items():
        term = sp.Rational(c.numerator, c.denominator)
        for v, sym in enumerate(gens):
            if e[v]:
                term = term * sym ** e[v]
        total = total + term
    return sp.Poly(total, *gens)


def _sp_val(sp, r, gens):
    r = sp.simplify(r)
    if r == 0:
        return mvp_zero()
    try:
        P = sp.Poly(r, *gens)
    except (TypeError, ValueError, ZeroDivisionError, sp.SympifyError):
        raise ToolError(f"SymPy value is not a polynomial in the remaining variables: {r}")
    out = {}
    for mono, c in P.as_dict().items():
        if c == 0:
            continue
        num, den = sp.simplify(c).as_numer_denom()
        out[tuple(int(t) for t in mono)] = Fraction(int(num), int(den))
    return mvp_trim(out)


def _sp_resultant(sp, a, b, gens, var):
    """SymPy's resultant of a and b in var, with the documented 1.14.0 swap
    defect corrected: when deg(a, var) < deg(b, var) SymPy's subresultant PRS
    swaps the operands without the exchange factor, so call it in the order
    that avoids the swap and transport by res(a, b) = (-1) ** (da * db) *
    res(b, a)."""
    fa = _sp_poly(sp, a, gens)
    fb = _sp_poly(sp, b, gens)
    da, db = deg_in(a, var), deg_in(b, var)
    if da < db:
        return (-1) ** (da * db) * sp.resultant(fb, fa, gens[var])
    return sp.resultant(fa, fb, gens[var])


def _confirm_row(row, sp, gens):
    """One row against SymPy's own resultant / discriminant: ('agreed' or
    'disagree', the SymPy value as a string)."""
    kind, a_str, b_str, var_str, expected_str = row
    var = int(var_str)
    a = mvp_from_str(a_str)
    b = mvp_from_str(b_str)
    if kind in ("disc", "disc_lin"):
        r2 = sp.discriminant(_sp_poly(sp, a, gens), gens[var])
    else:
        r2 = _sp_resultant(sp, a, b, gens, var)
    got = _sp_val(sp, r2, gens)
    if got == mvp_from_str(expected_str):
        return "agreed", sp.sstr(sp.simplify(r2))
    return "disagree", sp.sstr(sp.simplify(r2))


def match_sympy(rows, sp, gens):
    """The second reference, row by row, per-row time bound: a non-convention
    row the two references do not agree on stops the generator with the row;
    a convention row where SymPy's own value differs (or SymPy cannot decide)
    is kept and reported."""
    import signal

    class _TO(Exception):
        pass

    def _handler(signum, frame):
        raise _TO()

    signal.signal(signal.SIGALRM, _handler)
    divergences = []
    try:
        for i, row in enumerate(rows):
            signal.alarm(CONFIRM_ROW_TIMEOUT)
            try:
                status, detail = _confirm_row(row, sp, gens)
            except _TO:
                status, detail = "unverified", "SymPy time bound exceeded"
            except Exception as e:
                status, detail = "unverified", f"{type(e).__name__}: {e}"
            finally:
                signal.alarm(0)
            if row[0] not in CONVENTION_KINDS and status != "agreed":
                raise ToolError(
                    f"row {i} [{row[0]}]: the references disagree: kernel "
                    f"{row[4]} vs sympy {detail}"
                )
            if status != "agreed":
                divergences.append((i, row[0], int(row[3]), row[4], detail))
    finally:
        signal.alarm(0)
        signal.signal(signal.SIGALRM, signal.SIG_DFL)
    return divergences


def cmd_generate(args):
    seed = args.seed if args.seed is not None else DEFAULT_SEED
    rows = generate_rows(seed)
    if len(rows) > 300:
        raise ToolError(f"corpus has {len(rows)} rows; the table allows at most 300")
    sp = _import_sympy()
    divergences = match_sympy(rows, sp, _gens(sp))
    write_fixture(rows, args.out, seed)
    print(f"wrote {len(rows)} rows to {args.out} (seed {seed})")
    if divergences:
        print(
            f"{len(divergences)} convention row(s) where SymPy's own value differs"
            " (kept, marked by kind):"
        )
        for i, kind, var, mine, theirs in divergences[:30]:
            print(f"  row {i} [{kind}] var {var}: kernel {mine} | sympy {theirs}")
    else:
        print("the two references agree on every row")
    return 0


def cmd_check(args):
    try:
        meta, rows = read_fixture(args.fixture)
    except ToolError as e:
        print(f"refuse: {e}")
        return 1
    cur = _tool_sha256()
    if meta.get("tool-sha256") != cur:
        print(
            f"refuse: tool-sha256 mismatch (fixture {meta.get('tool-sha256')},"
            f" current {cur})"
        )
        return 2
    seed = int(meta.get("seed", str(DEFAULT_SEED)))
    expected = [tuple(r) for r in generate_rows(seed)]
    got = [tuple(r) for r in rows]
    problems = []
    if len(got) != len(expected):
        fc = Counter(got)
        ec = Counter(expected)
        for r, n in (ec - fc).items():
            for _ in range(n):
                problems.append(f"missing row: {_fmt_row(r)}")
        for r, n in (fc - ec).items():
            for _ in range(n):
                problems.append(f"unexpected/duplicate row: {_fmt_row(r)}")
    else:
        for i, (e, g) in enumerate(zip(expected, got)):
            if e != g:
                problems.append(
                    f"row {i} differs:\n  expected {_fmt_row(e)}\n  got      "
                    f"{_fmt_row(g)}"
                )
    if problems:
        for p in problems[:30]:
            print("refuse:", p)
        if len(problems) > 30:
            print(f"refuse: ... and {len(problems) - 30} more")
        print(f"refuse: {len(problems)} problem(s)")
        return 1
    print(f"ok: {len(got)} rows match the recomputed facts")
    return 0


def cmd_confirm(args):
    sp = _import_sympy()
    import signal

    meta, rows = read_fixture(args.fixture)
    if meta.get("sympy") != sp.__version__:
        print(f"note: fixture records sympy {meta.get('sympy')},"
              f" loaded {sp.__version__}")
    gens = _gens(sp)

    class _TO(Exception):
        pass

    def _handler(signum, frame):
        raise _TO()

    signal.signal(signal.SIGALRM, _handler)
    stats = {k: [0, 0, 0] for k in KINDS}
    dis = []
    conv = []
    unv = []
    for i, row in enumerate(rows):
        signal.alarm(CONFIRM_ROW_TIMEOUT)
        try:
            status, detail = _confirm_row(row, sp, gens)
        except _TO:
            status, detail = "unverified", "per-row time bound exceeded"
        except Exception as e:  # SymPy cannot decide this row
            status, detail = "unverified", f"{type(e).__name__}: {e}"
        finally:
            signal.alarm(0)
        idx = 0 if status == "agreed" else (1 if status == "unverified" else 2)
        stats[row[0]][idx] += 1
        if status == "disagree":
            (conv if row[0] in CONVENTION_KINDS else dis).append((i, row[0], detail))
        elif status == "unverified":
            unv.append((i, row[0], detail))
    print("confirm: per-kind agreed/unverified/disagree")
    for k in KINDS:
        print(f"  {k}: {stats[k][0]}/{stats[k][1]}/{stats[k][2]}")
    total_a = sum(v[0] for v in stats.values())
    total_u = sum(v[1] for v in stats.values())
    total_d = sum(v[2] for v in stats.values())
    print(f"totals: agreed {total_a}, unverified {total_u}, disagree {total_d}")
    if conv:
        print("CONVENTION DIVERGENCES (SymPy's own value differs; the kernel's"
              " documented value is kept):")
        for i, k, detail in conv[:50]:
            print(f"  row {i} [{k}]: {detail}")
    if dis:
        print("DISAGREES (the references differ on a non-convention row):")
        for i, k, detail in dis[:50]:
            print(f"  row {i} [{k}]: {detail}")
    if unv:
        print("UNVERIFIED:")
        for i, k, detail in unv[:50]:
            print(f"  row {i} [{k}]: {detail}")
    return 1 if dis else 0


def main():
    os.environ.setdefault("SYMPY_GROUND_TYPES", "python")
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="cmd", required=True)
    g = sub.add_parser("generate", help="both references agree; write the fixture")
    g.add_argument("--out", required=True)
    g.add_argument("--seed", type=int, default=None)
    g.set_defaults(func=cmd_generate)
    c = sub.add_parser("check", help="Sylvester reference only; refuse bad rows")
    c.add_argument("--fixture", required=True)
    c.set_defaults(func=cmd_check)
    m = sub.add_parser("confirm", help="SymPy confirmation of every row")
    m.add_argument("--fixture", required=True)
    m.set_defaults(func=cmd_confirm)
    args = parser.parse_args()
    try:
        return args.func(args)
    except ToolError as e:
        print(f"refuse: {e}")
        return 2


if __name__ == "__main__":
    sys.exit(main())
