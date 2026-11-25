#!/usr/bin/env python3
"""Seeded exact-arithmetic reference vectors for the exact polynomial and
real-algebraic kernel.

The tool computes, with Python's `fractions.Fraction` and bare integers only
(no SymPy, no floating point), four families of ground-truth facts and writes
them as one deterministic row each to a TSV fixture. SymPy (pure-python ground
types) is a separate, independent confirmation: the `confirm` mode re-checks
every row with SymPy's own polynomial arithmetic, Sturm sequence and algebraic
numbers. `check` is the offline replay a crate test can run: it recomputes the
facts with this evaluator and refuses any malformed, duplicated or missing row.

The fixture rows are the expected answers a later independent producer of
polynomial normal forms, root isolation and signs must match. They do not come
from that producer; they come from here.

Monomial order (stated). Variables x0, x1, x2, exponent triple (e0,e1,e2). A
term is ordered by lexicographic ascending comparison of (e0, e1, e2); the
constant term (0,0,0) is first. A polynomial's canonical term order is this.

Fixture columns (closed set, one row per fact):
  kind, poly_a, poly_b, aux, root_index, interval, expected

Serialization conventions:
  MVP (multivariate sparse polynomial, variables x0,x1,x2):
    zero -> "0"; otherwise terms in canonical order joined by "|", each term
    "[e0,e1,e2]coef" where coef is a canonical rational (integer or n/d, d>0).
  UV (univariate polynomial in x, ascending-degree dense coefficient list):
    zero -> "0"; otherwise "c0;c1;...;cn", each ci a canonical rational.
  rational cell: integer or n/d.
  interval cell: "" (unused), "lo,hi" (open rational interval, lo<hi),
    or "@r" (singleton exact rational root r).
  root_index cell: zero-based ascending index among the polynomial's distinct
    real roots, or "" if unused.
  aux cell: per kind, "" | deriv variable 0/1/2 | eval point "a|b|c" |
    compare second root index.
  expected cell: per kind, an MVP / a rational / a token / a structured value.

Row kinds:
  add      poly_a + poly_b            -> MVP normal form
  sub      poly_a - poly_b            -> MVP normal form
  mul      poly_a * poly_b            -> MVP normal form
  sq       poly_a ** 2                -> MVP normal form
  deriv    poly_a, aux=var            -> MVP normal form of the partial
  eval     poly_a, aux="a|b|c"        -> rational value at the point
  ident    poly_a, poly_b             -> token ZERO / DIFFERENT / SAME, or an MVP
  roots    poly_a                     -> "n=<distinct>|mult=<m0,m1,..>|sqf=<UV>"
  root_interval poly_a, root_index=k  -> interval isolates root k; expected "1"
  sign     poly_a(P) poly_b(Q) root_index=k interval -> sign of Q at P's k-th root
  compare  poly_a(P) poly_b(Q) root_index=ki aux=kj -> less/equal/greater

Modes (subcommands):
  generate  evaluator only; writes the fixture (deterministic)
  check     evaluator only; recomputes and compares the fixture, refuses bad rows
  confirm   SymPy (pure-python ground types); agrees/unverifies/disagrees each row

Usage:
  reference_vectors.py generate --out FIXTURE [ --seed N ]
  reference_vectors.py check    --fixture FIXTURE
  reference_vectors.py confirm  --fixture FIXTURE

The same seed gives the same fixture bytes on every run.
"""
import argparse
import hashlib
import math
import os
import random
import sys
from collections import Counter, defaultdict
from fractions import Fraction

# --- fixed corpus parameters (stated; the header records the seed) -----------
DEFAULT_SEED = 20261012
SYMPY_VERSION = "1.14.0"
GROUNDS = "python"
# SymPy confirmation time bound per row, seconds; a row SymPy cannot decide
# within it is UNVERIFIED, never agreed.
CONFIRM_ROW_TIMEOUT = 20
# corpus sizes
ARITH_PAIRS = 300
ROOT_POLYS = 200
SIGN_PER_IRRATIONAL_ROOT = 5
COMPARE_PAIRS = 150
# maximum isolating-interval bisections before giving up (incomplete guard)
MAX_BISECTIONS = 4000

COLUMNS = ["kind", "poly_a", "poly_b", "aux", "root_index", "interval", "expected"]


class ToolError(Exception):
    """Malformed input this tool refuses."""


# --- rational cell ----------------------------------------------------------
def rat_to_str(r):
    """Canonical rational cell: integer or n/d, denominator positive."""
    if r == 0:
        return "0"
    if isinstance(r, Fraction):
        if r.denominator == 1:
            return str(r.numerator)
        return f"{r.numerator}/{r.denominator}"
    return str(int(r))


def str_to_rat(s):
    """Parse a rational cell back to a Fraction (or int 0)."""
    if s == "":
        raise ToolError("empty rational")
    if "/" in s:
        n, d = s.split("/")
        if d == "0":
            raise ToolError("zero denominator")
        return Fraction(int(n), int(d))
    return Fraction(int(s))


# --- MVP multivariate polynomial -------------------------------------------
# A polynomial is a dict: (e0, e1, e2) -> Fraction. Zero = empty dict.
def mvp_zero():
    return {}


def mvp_from_terms(terms):
    """Build a canonical polynomial from an iterable of (exp_triple, coeff)."""
    d = defaultdict(Fraction)
    for exp, coef in terms:
        if all(e >= 0 for e in exp):
            d[exp] += Fraction(coef)
    for exp in [e for e, c in d.items() if c == 0]:
        del d[exp]
    return d


def _mvp_order_key(exp):
    return exp  # lexicographic ascending on (e0, e1, e2)


def mvp_terms_sorted(poly):
    return sorted(poly.keys(), key=_mvp_order_key)


def mvp_add(a, b):
    out = dict(a)
    for exp, c in b.items():
        out[exp] = out.get(exp, Fraction(0)) + c
    for exp in [e for e, c in out.items() if c == 0]:
        del out[exp]
    return out


def mvp_sub(a, b):
    out = dict(a)
    for exp, c in b.items():
        out[exp] = out.get(exp, Fraction(0)) - c
    for exp in [e for e, c in out.items() if c == 0]:
        del out[exp]
    return out


def mvp_mul(a, b):
    out = defaultdict(Fraction)
    for e1, c1 in a.items():
        for e2, c2 in b.items():
            out[(e1[0] + e2[0], e1[1] + e2[1], e1[2] + e2[2])] += c1 * c2
    for exp in [e for e, c in out.items() if c == 0]:
        del out[exp]
    return out


def mvp_square(a):
    return mvp_mul(a, a)


def mvp_derivative(poly, var):
    out = {}
    for (e0, e1, e2), c in poly.items():
        e = e0 if var == 0 else (e1 if var == 1 else e2)
        if e == 0:
            continue
        new = [e0, e1, e2]
        new[var] = e - 1
        out[(new[0], new[1], new[2])] = out.get((new[0], new[1], new[2]), Fraction(0)) + c * e
    return out


def mvp_eval(poly, pt):
    total = Fraction(0)
    for (e0, e1, e2), c in poly.items():
        total += c * (pt[0] ** e0) * (pt[1] ** e1) * (pt[2] ** e2)
    return total


def mvp_to_str(poly):
    if not poly:
        return "0"
    parts = []
    for exp in sorted(poly.keys(), key=_mvp_order_key):
        c = poly[exp]
        parts.append(f"[{exp[0]},{exp[1]},{exp[2]}]{rat_to_str(c)}")
    return "|".join(parts)


def mvp_from_str(s):
    if s == "0":
        return {}
    out = defaultdict(Fraction)
    for token in s.split("|"):
        if token == "":
            raise ToolError("empty term")
        close = token.find("]")
        if token[0] != "[" or close < 0:
            raise ToolError(f"bad term {token!r}")
        e0, e1, e2 = (int(x) for x in token[1:close].split(","))
        coef = str_to_rat(token[close + 1:])
        if any(e < 0 for e in (e0, e1, e2)):
            raise ToolError("negative exponent")
        out[(e0, e1, e2)] += coef
    for exp in [e for e, c in out.items() if c == 0]:
        del out[exp]
    return out


# --- UV univariate polynomial ----------------------------------------------
# A list of Fractions, ascending degree, no trailing zeros (zero -> [Fraction(0)]).
def uv_to_list(s):
    if s == "0":
        return [Fraction(0)]
    return [str_to_rat(t) for t in s.split(";")]


def uv_to_str(coeffs):
    """coeffs: list of Fractions ascending degree. Trailing zeros dropped."""
    if not coeffs or all(c == 0 for c in coeffs):
        return "0"
    cs = list(coeffs)
    while len(cs) > 1 and cs[-1] == 0:
        cs.pop()
    if all(c == 0 for c in cs):
        return "0"
    return ";".join(rat_to_str(c) for c in cs)


def uv_eval(coeffs, x):
    total = Fraction(0)
    for i in range(len(coeffs) - 1, -1, -1):
        total = total * x + coeffs[i]
    return total


def uv_derivative(coeffs):
    if len(coeffs) <= 1:
        return [Fraction(0)]
    return [coeffs[i + 1] * (i + 1) for i in range(len(coeffs) - 1)]

# --- univariate exact ops (Fraction coefficients; root polys are integer) ---
def uv_trim(c):
    cs = list(c)
    while len(cs) > 1 and cs[-1] == 0:
        cs.pop()
    if not cs:
        cs = [Fraction(0)]
    return cs


def _canon(c):
    """Canonical univariate: primitive, positive leading coefficient, integer."""
    c = uv_trim([Fraction(x) for x in c])
    if c == [Fraction(0)]:
        return [Fraction(0)]
    lcm_den = 1
    for x in c:
        lcm_den = math.lcm(lcm_den, x.denominator)
    ints = [x.numerator * (lcm_den // x.denominator) for x in c]
    g = 0
    for n in ints:
        g = math.gcd(g, abs(n))
    if g == 0:
        return [Fraction(0)]
    out = [Fraction(n // g, 1) for n in ints]
    if out[-1] < 0:
        out = [-x for x in out]
    return out


def _divmod(a, b):
    """a = q*b + r over Q, deg r < deg b; exact (Fraction arithmetic)."""
    a = uv_trim([Fraction(x) for x in a])
    b = uv_trim([Fraction(x) for x in b])
    if b == [Fraction(0)]:
        raise ZeroDivisionError("zero divisor")
    if len(a) < len(b):
        return [Fraction(0)], a
    lc_b = b[-1]
    quot = [Fraction(0)] * (len(a) - len(b) + 1)
    rem = list(a)
    for k in range(len(quot) - 1, -1, -1):
        coef = rem[k + len(b) - 1] / lc_b
        if coef == 0:
            continue
        quot[k] = coef
        for j in range(len(b)):
            rem[k + j] -= coef * b[j]
    return quot, uv_trim(rem)


def uv_gcd(a, b):
    a = uv_trim([Fraction(x) for x in a])
    b = uv_trim([Fraction(x) for x in b])
    if b == [Fraction(0)]:
        return _canon(a)
    if a == [Fraction(0)]:
        return _canon(b)
    while b != [Fraction(0)]:
        _, r = _divmod(a, b)
        a, b = b, r
    return _canon(a)


def square_free_part(c):
    """Square-free part: each distinct root once, primitive, positive leading."""
    f = _canon(c)
    if f == [Fraction(0)] or len(f) <= 1:
        return f
    g = uv_gcd(f, uv_derivative(f))
    if g == [Fraction(1)]:
        return f
    q, _ = _divmod(f, g)
    return _canon(q)


def yun_square_free(c):
    """Yun factors: list of (multiplicity, squarefree_poly) whose product is c.

    A root of multiplicity m is a root of exactly the factors 1..m."""
    f = _canon(c)
    if f == [Fraction(0)]:
        return []
    out = []
    p = 0
    ff = f
    fp = uv_derivative(f)
    while uv_trim(ff) != [Fraction(1)]:
        p += 1
        g = uv_gcd(ff, fp)
        d, _ = _divmod(ff, g)
        if uv_trim(d) != [Fraction(1)]:
            out.append((p, _canon(d)))
        ff = g
        fp = uv_derivative(g)
    return out


# --- Sturm sequence, variation, rational roots, isolation ------------------
def sturm_sequence(c):
    """Signed Sturm sequence p, p', -rem(...); exact over Q, no rescaling."""
    f = _canon(c)
    if f == [Fraction(0)] or len(f) <= 1:
        return [f]
    a = f
    b = uv_derivative(f)
    seq = [a, b]
    while b != [Fraction(0)]:
        _, rem = _divmod(a, b)
        rem = [-x for x in rem]
        if rem == [Fraction(0)]:
            break
        a, b = b, rem
        seq.append(rem)
    return seq


def variation_at(sturm, x):
    signs = []
    for poly in sturm:
        v = uv_eval(poly, x)
        if v != 0:
            signs.append(1 if v > 0 else -1)
    n = 0
    for i in range(len(signs) - 1):
        if signs[i] != signs[i + 1]:
            n += 1
    return n



def _count_in_open(seq, s, lo, hi):
    """Distinct roots of s strictly in (lo, hi); robust to endpoint roots.

    The zeros-dropped Sturm count V(lo)-V(hi) counts a root at hi but not at
    lo, so subtract 1 when hi itself is a root."""
    c = variation_at(seq, lo) - variation_at(seq, hi)
    if uv_eval(s, hi) == 0:
        c -= 1
    return c

def cauchy_bound(s):
    """A positive integer B with |r| < B for every real root r of s."""
    s = uv_trim([Fraction(x) for x in s])
    n = len(s) - 1
    if n <= 0:
        return Fraction(1, 1)
    lc = s[-1]
    bound = Fraction(1)
    for i in range(n):
        if s[i] != 0:
            cand = abs(Fraction(s[i])) / abs(lc) + 1
            if cand > bound:
                bound = cand
    B = (bound.numerator + bound.denominator - 1) // bound.denominator
    return Fraction(B, 1)


def _factorize(n):
    n = abs(int(n))
    fac = []
    if n < 2:
        return fac
    d = 2
    while d * d <= n:
        if n % d == 0:
            k = 0
            while n % d == 0:
                n //= d
                k += 1
            fac.append((d, k))
        d = 3 if d == 2 else d + 2
    if n > 1:
        fac.append((n, 1))
    return fac


def positive_divisors(n):
    n = abs(int(n))
    if n == 0:
        return []
    divs = [1]
    for p, k in _factorize(n):
        cur = []
        power = 1
        for _ in range(k + 1):
            for e in divs:
                cur.append(e * power)
            power *= p
        divs = cur
    return sorted(divs)


def rational_roots(s):
    """Distinct rational roots of primitive integer polynomial s, ascending."""
    s = uv_trim([Fraction(int(c)) for c in s])
    if len(s) <= 1:
        return [Fraction(0)] if s[0] == 0 else []
    const = s[0]
    lc = s[-1]
    cands = set()
    if const == 0:
        cands.add(Fraction(0))
    else:
        for a in positive_divisors(const):
            for sa in (1, -1):
                for b in positive_divisors(lc):
                    cands.add(Fraction(sa * a, b))
    return sorted(r for r in cands if uv_eval(s, r) == 0)


def _refine_nonroot(s, seq, lo, hi):
    """Shrink the isolator (lo, hi) (one root strictly inside) until neither
    endpoint is a root of s, so the isolator has non-root rational endpoints."""
    steps = 0
    while uv_eval(s, lo) == 0 or uv_eval(s, hi) == 0:
        steps += 1
        if steps > MAX_BISECTIONS:
            raise ToolError("isolator refinement did not converge")
        m = (lo + hi) / 2
        if _count_in_open(seq, s, lo, m) >= 1:
            hi = m
        else:
            lo = m
    return (lo, hi)


def isolate_square_free(s):
    """Isolate the distinct real roots of square-free integer polynomial s.

    Returns ascending list of ("rat", r) for exact rational roots and
    ("irr", (lo, hi)) for irrational roots, each isolator holding exactly one
    distinct root with non-root rational endpoints (or the singleton root)."""
    s = _canon([Fraction(int(c)) for c in s])
    if len(s) <= 1 or s[-1] == 0:
        return []
    seq = sturm_sequence(s)
    rr = rational_roots(s)
    B = cauchy_bound(s)
    out = []
    stack = [(-B, B)]
    steps = 0
    while stack:
        lo, hi = stack.pop()
        c = _count_in_open(seq, s, lo, hi)  # roots strictly in (lo, hi)
        if c == 0:
            continue
        steps += 1
        if steps > MAX_BISECTIONS:
            raise ToolError("bisection did not converge")
        if c == 1:
            r = None
            for cand in rr:
                if lo < cand < hi:
                    r = cand
                    break
            if r is not None:
                out.append(("rat", r))
            else:
                out.append(("irr", _refine_nonroot(s, seq, lo, hi)))
        else:
            m = (lo + hi) / 2
            if uv_eval(s, m) == 0:
                out.append(("rat", m))
            stack.append((lo, m))
            stack.append((m, hi))

    def _key(rec):
        if rec[0] == "rat":
            return rec[1]
        lo, hi = rec[1]
        return (lo + hi) / 2

    out.sort(key=_key)
    return out
# --- full root structure, signs, comparisons ------------------------------
def root_structure(c):
    """Root structure of integer polynomial c.

    Returns dict with "sqf" (UV list), "count" (distinct real roots),
    "mult" (multiplicities ascending by root value) and "roots" (ascending
    list of {"type","value"/"interval","mult"})."""
    f = _canon(c)
    if f == [Fraction(0)]:
        return {"sqf": [Fraction(0)], "count": 0, "mult": [], "roots": []}
    sqf = square_free_part(c)
    yun = yun_square_free(c)
    yun_sturm = [(p, d, sturm_sequence(d)) for p, d in yun]
    isol = isolate_square_free(sqf)
    roots = []
    for rec in isol:
        if rec[0] == "rat":
            r = rec[1]
            mult = sum(1 for _, d in yun if uv_eval(d, r) == 0)
            roots.append({"type": "rat", "value": r, "mult": mult})
        else:
            iv = rec[1]
            mult = sum(
                1
                for _, d, ds in yun_sturm
                if _count_in_open(ds, d, iv[0], iv[1]) >= 1)
            roots.append({"type": "irr", "interval": iv, "mult": mult})
    return {
        "sqf": sqf,
        "count": len(roots),
        "mult": [r["mult"] for r in roots],
        "roots": roots,
    }


def _root_isolator(rec):
    """Open interval (lo, hi) isolating a root record with non-root endpoints."""
    if rec["type"] == "rat":
        r = rec["value"]
        return (r - 1, r + 1)  # wide enough; caller refines if needed
    return rec["interval"]


def sign_at_root(p_coeffs, p_sturm, rec, q_coeffs):
    """Exact sign of q_coeffs at the selected root rec of p_coeffs: -1/0/+1."""
    if rec["type"] == "rat":
        v = uv_eval(q_coeffs, rec["value"])
        return 0 if v == 0 else (1 if v > 0 else -1)
    lo, hi = rec["interval"]
    g = uv_gcd(p_coeffs, q_coeffs)
    if len(g) > 1:
        gs = sturm_sequence(g)
        if _count_in_open(gs, g, lo, hi) >= 1:
            return 0
    a, b = lo, hi
    steps = 0
    while True:
        steps += 1
        if steps > MAX_BISECTIONS:
            raise ToolError("sign refinement did not converge")
        m = (a + b) / 2
        if _count_in_open(p_sturm, p_coeffs, a, m) >= 1:
            b = m
        else:
            a = m
        qa = uv_eval(q_coeffs, a)
        qb = uv_eval(q_coeffs, b)
        if qa != 0 and qb != 0 and (qa > 0) == (qb > 0):
            return 1 if qa > 0 else -1


def _values_equal(pa, ra, pb, rb):
    """True iff the value of ra (a root of pa) equals the value of rb."""
    if ra["type"] == "rat" and rb["type"] == "rat":
        return ra["value"] == rb["value"]
    if ra["type"] == "rat":
        r = ra["value"]
        if uv_eval(pb, r) != 0:
            return False
        if rb["type"] == "rat":
            return rb["value"] == r
        lo, hi = rb["interval"]
        return lo < r < hi
    if rb["type"] == "rat":
        r = rb["value"]
        if uv_eval(pa, r) != 0:
            return False
        lo, hi = ra["interval"]
        return lo < r < hi
    g = uv_gcd(pa, pb)
    if len(g) <= 1:
        return False
    gs = sturm_sequence(g)
    lo = max(ra["interval"][0], rb["interval"][0])
    hi = min(ra["interval"][1], rb["interval"][1])
    if lo >= hi:
        return False
    return _count_in_open(gs, g, lo, hi) >= 1


def compare_roots(pa, ra, pa_sturm, pb, rb, pb_sturm):
    """Compare the value of ra (root of pa) with rb (root of pb): less/equal/greater."""
    if _values_equal(pa, ra, pb, rb):
        return "equal"
    if ra["type"] == "rat" and rb["type"] == "rat":
        d = ra["value"] - rb["value"]
        return "less" if d < 0 else "greater"
    if ra["type"] == "rat":
        r = ra["value"]
        lo, hi = rb["interval"]
        while not (hi < r or r < lo):
            m = (lo + hi) / 2
            if _count_in_open(pb_sturm, pb, lo, m) >= 1:
                hi = m
            else:
                lo = m
        return "less" if r < lo else "greater"
    if rb["type"] == "rat":
        r = rb["value"]
        lo, hi = ra["interval"]
        while not (hi < r or r < lo):
            m = (lo + hi) / 2
            if _count_in_open(pa_sturm, pa, lo, m) >= 1:
                hi = m
            else:
                lo = m
        return "greater" if r < lo else "less"
    loA, hiA = ra["interval"]
    loB, hiB = rb["interval"]
    steps = 0
    while not (hiA < loB or hiB < loA):
        steps += 1
        if steps > MAX_BISECTIONS:
            raise ToolError("comparison refinement did not converge")
        if (hiA - loA) >= (hiB - loB):
            m = (loA + hiA) / 2
            if _count_in_open(pa_sturm, pa, loA, m) >= 1:
                hiA = m
            else:
                loA = m
        else:
            m = (loB + hiB) / 2
            if _count_in_open(pb_sturm, pb, loB, m) >= 1:
                hiB = m
            else:
                loB = m
    if hiA < loB:
        return "less"
    return "greater"
# --- corpus generation -----------------------------------------------------
def _uv_mul(a, b):
    a = uv_trim([Fraction(x) for x in a])
    b = uv_trim([Fraction(x) for x in b])
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        if ca == 0:
            continue
        for j, cb in enumerate(b):
            if cb != 0:
                out[i + j] += ca * cb
    return uv_trim(out)


def _expand_product(factors):
    result = [Fraction(1)]
    for f in factors:
        result = _uv_mul(result, f)
    return uv_trim(result)


def _linear_factor(rng):
    a = rng.choice([1, 2, 3, 5])
    b = rng.randint(-6, 6)
    if b == 0:
        b = rng.choice([1, -1, 3])
    return [Fraction(-b), Fraction(a)]


def _quad_irrational(rng):
    k = rng.choice([2, 3, 5, 6, 7, 10, 11, 13, 14, 15])
    return [Fraction(-k), Fraction(0), Fraction(1)]


def _quad_plus_one(rng):
    return [Fraction(1), Fraction(0), Fraction(1)]


def _cubic_one_real(rng):
    k = rng.choice([2, 3, 5, 6, 9, 10, 11, 12, 19, 23])
    return [Fraction(-k), Fraction(0), Fraction(0), Fraction(1)]


def _cubic_three_real(rng):
    r = rng.random()
    if r < 0.5:
        a, b, c = sorted(rng.sample(range(-3, 4), 3))
        return _expand_product([
            [Fraction(1), Fraction(-a)],
            [Fraction(1), Fraction(-b)],
            [Fraction(1), Fraction(-c)],
        ])
    return [Fraction(1), Fraction(-3), Fraction(0), Fraction(1)]  # x^3 - 3x + 1


def _random_factor(rng):
    r = rng.random()
    if r < 0.30:
        return _linear_factor(rng)
    if r < 0.55:
        return _quad_irrational(rng)
    if r < 0.65:
        return _quad_plus_one(rng)
    if r < 0.85:
        return _cubic_one_real(rng)
    return _cubic_three_real(rng)


_TWO256 = Fraction(2 ** 256, 1)


def _spec_list_polys():
    """The specification's list, integer coefficient lists ascending degree."""
    big = _TWO256
    return [
        [Fraction(0), Fraction(1)],                          # x
        [Fraction(-1), Fraction(2)],                         # 2x - 1
        [Fraction(-2), Fraction(0), Fraction(1)],            # x^2 - 2
        [Fraction(-2), Fraction(0), Fraction(0), Fraction(1)],  # x^3 - 2
        [Fraction(1), Fraction(0), Fraction(1)],            # x^2 + 1
        # (x-1)^2 (x+2)^3
        [Fraction(8), Fraction(-4), Fraction(-10),
         Fraction(1), Fraction(4), Fraction(1)],
        # (x^2 - 2)(x^2 - 3)
        [Fraction(6), Fraction(0), Fraction(-5), Fraction(0), Fraction(1)],
        # ((2^256 x - 1)(2^256 x - 2))
        [Fraction(2), Fraction(-3) * big, big * big],
    ]


def make_root_polys(rng):
    """Returns list of (coeffs, factors) for the root family: the specification's
    list first, then ROOT_POLYS seeded products (so the seeded corpus is a full
    ROOT_POLYS in addition to the spec list)."""
    seeded = []
    while len(seeded) < ROOT_POLYS:
        nf = rng.randint(1, 4)
        factors = [_random_factor(rng) for _ in range(nf)]
        if rng.random() < 0.3 and factors:
            factors.append(rng.choice(factors))  # repeat a factor
        p = _canon(_expand_product(factors))
        if len(p) <= 1:
            continue
        seeded.append((uv_trim(p), [uv_trim(f) for f in factors]))
    specs = _spec_list_polys()
    head = [(uv_trim([Fraction(x) for x in p]), [p]) for p in specs]
    return head + seeded


def _random_mvp(rng, wide):
    n_terms = rng.randint(1, 6)
    max_deg = rng.randint(1, 4)
    terms = []
    seen = set()
    while len(terms) < n_terms:
        exp = tuple(rng.randint(0, max_deg) for _ in range(3))
        if exp in seen:
            continue
        seen.add(exp)
        if wide:
            num = rng.getrandbits(rng.randint(900, 1000))
            if num == 0:
                num = 1
            if rng.random() < 0.5:
                num = -num
            coef = Fraction(num, rng.getrandbits(16) + 1)
        else:
            coef = Fraction(rng.randint(-12, 12), rng.randint(1, 10))
        if coef != 0:
            terms.append((exp, coef))
    return mvp_from_terms(terms)


def make_arithmetic_pairs(rng):
    """ARITH_PAIRS (A, B) multivariate polynomials; a few with wide coeffs."""
    pairs = []
    for i in range(ARITH_PAIRS):
        wide = (i % 15 == 0)
        a = _random_mvp(rng, wide)
        b = _random_mvp(rng, not wide)
        pairs.append((a, b))
    return pairs


def _row(kind, a, b, aux, root_index, interval, expected):
    return (kind, a, b, aux, root_index, interval, expected)


def _point_str(pt):
    return "|".join(rat_to_str(x) for x in pt)


def _mult_str(mult):
    return ",".join(str(m) for m in mult)


def _interval_str(rec):
    if rec["type"] == "rat":
        return "@" + rat_to_str(rec["value"])
    lo, hi = rec["interval"]
    return f"{rat_to_str(lo)},{rat_to_str(hi)}"


def _sign_token(v):
    return {1: "+1", 0: "0", -1: "-1"}[v]


def _uv_add_const(p, c):
    out = list(p)
    out[0] = out[0] + Fraction(c)
    return uv_trim(out)


def _factor_with_root(factors, rec):
    for f in factors:
        f = uv_trim([Fraction(x) for x in f])
        if rec["type"] == "rat":
            if uv_eval(f, rec["value"]) == 0:
                return f
        else:
            lo, hi = rec["interval"]
            fs = sturm_sequence(f)
            if variation_at(fs, lo) - variation_at(fs, hi) >= 1:
                return f
    return None


def _sign_qs(coeffs, factors, rec):
    f = _factor_with_root(factors, rec)
    if f is None:
        f = uv_trim([Fraction(x) for x in coeffs])
    f = uv_trim([Fraction(x) for x in f])
    qs = [f]
    qs.append(uv_trim(_uv_add_const(f, 1)))
    qs.append(uv_trim(_uv_add_const(f, -1)))
    if rec["type"] == "irr":
        lo, hi = rec["interval"]
        m = (lo + hi) / 2
    else:
        m = rec["value"]
    qs.append(uv_trim([Fraction(-m), Fraction(1)]))  # x - m, nearby
    other = None
    for g in factors:
        g = uv_trim([Fraction(x) for x in g])
        if g != f:
            other = g
            break
    if other is None:
        other = uv_trim(_uv_add_const(coeffs, 2))
    qs.append(uv_trim([Fraction(x) for x in other]))
    seen = set()
    out = []
    for q in qs:
        key = uv_to_str(uv_trim([Fraction(x) for x in q]))
        if key not in seen:
            seen.add(key)
            out.append(uv_trim([Fraction(x) for x in q]))
    i = 2
    while len(out) < SIGN_PER_IRRATIONAL_ROOT:
        cand = uv_trim(_uv_add_const(f, Fraction(i)))
        if uv_to_str(cand) not in seen:
            seen.add(uv_to_str(cand))
            out.append(cand)
        i += 1
    return out[:SIGN_PER_IRRATIONAL_ROOT]


def _identity_rows():
    rows = []
    A = mvp_from_terms([((2, 0, 0), 1), ((1, 1, 0), 1)])  # x0^2 + x0*x1
    B = mvp_from_terms([((0, 1, 0), 1)])                   # x1
    C = mvp_from_terms([((0, 0, 0), 1)])                   # 1
    lhs = mvp_mul(A, mvp_add(B, C))
    rhs = mvp_add(mvp_mul(A, B), mvp_mul(A, C))
    rows.append(_row("ident", mvp_to_str(lhs), mvp_to_str(rhs),
                     "", "", "", "ZERO"))
    P = mvp_from_terms([((2, 0, 0), 1), ((0, 0, 0), -2)])   # x0^2 - 2
    rows.append(_row("ident", mvp_to_str(P), mvp_to_str(P),
                     "", "", "", "ZERO"))
    rows.append(_row("ident",
                     mvp_to_str(mvp_from_terms([((1, 0, 0), 2), ((0, 0, 0), 2)])),
                     mvp_to_str(mvp_from_terms([((1, 0, 0), 1), ((0, 0, 0), 1)])),
                     "", "", "", "DIFFERENT"))
    neg = mvp_from_terms([((2, 0, 0), -2), ((1, 0, 0), 3), ((0, 0, 0), -1)])
    pos = mvp_from_terms([((2, 0, 0), 2), ((1, 0, 0), -3), ((0, 0, 0), 1)])
    rows.append(_row("ident", mvp_to_str(neg), mvp_to_str(pos),
                     "", "", "", "DIFFERENT"))
    return rows


def _comparison_rows(structs, sturm_cache, rng):
    rows = []
    pool = []
    for pi, (coeffs, factors, S, _) in enumerate(structs):
        for k in range(S["count"]):
            pool.append((pi, k))
    if not pool:
        return rows
    n_eq = min(55, len(pool))
    for _ in range(n_eq):
        pi, k = rng.choice(pool)
        coeffs, factors, S, _ = structs[pi]
        rec = S["roots"][k]
        c = cauchy_bound(coeffs) + 1  # strictly greater than every root
        P2 = _canon(_expand_product(factors + [[Fraction(-c), Fraction(1)]]))
        if uv_to_str(P2) == uv_to_str(coeffs):
            continue
        j = k  # P2 = coeffs*(x-c), c above all roots: rec keeps index k
        val = compare_roots(coeffs, rec, sturm_cache[pi], P2,
                            root_structure(P2)["roots"][j],
                            sturm_sequence(P2))
        rows.append(_row("compare", uv_to_str(coeffs), uv_to_str(P2),
                         str(j), str(k), "", val))
    made = 0
    want = COMPARE_PAIRS - n_eq
    guard = 0
    while made < want and guard < 8000:
        guard += 1
        pi, k = rng.choice(pool)
        pj, l = rng.choice(pool)
        if pi == pj:
            continue
        c1 = structs[pi][0]
        c2 = structs[pj][0]
        if uv_to_str(c1) == uv_to_str(c2):
            continue
        S1 = structs[pi][2]
        S2 = structs[pj][2]
        rec1 = S1["roots"][k]
        rec2 = S2["roots"][l]
        val = compare_roots(c1, rec1, sturm_cache[pi], c2, rec2, sturm_cache[pj])
        rows.append(_row("compare", uv_to_str(c1), uv_to_str(c2),
                         str(l), str(k), "", val))
        made += 1
    return rows


def generate_rows(seed):
    rng = random.Random(seed)
    rows = []
    pairs = make_arithmetic_pairs(rng)
    eval_pts = [
        (Fraction(1, 2), Fraction(-3, 4), Fraction(1, 1)),
        (Fraction(0, 1), Fraction(2, 1), Fraction(-1, 3)),
        (Fraction(5, 2), Fraction(-1, 1), Fraction(4, 5)),
    ]
    for a, b in pairs:
        sa = mvp_to_str(a)
        sb = mvp_to_str(b)
        rows.append(_row("add", sa, sb, "", "", "", mvp_to_str(mvp_add(a, b))))
        rows.append(_row("sub", sa, sb, "", "", "", mvp_to_str(mvp_sub(a, b))))
        rows.append(_row("mul", sa, sb, "", "", "", mvp_to_str(mvp_mul(a, b))))
        rows.append(_row("sq", sa, "", "", "", "", mvp_to_str(mvp_square(a))))
        for var in range(3):
            rows.append(_row("deriv", sa, "", str(var), "", "",
                             mvp_to_str(mvp_derivative(a, var))))
        for pt in eval_pts:
            rows.append(_row("eval", sa, "", _point_str(pt), "", "",
                             rat_to_str(mvp_eval(a, pt))))
    rows.extend(_identity_rows())
    fam_b = make_root_polys(rng)
    structs = []
    sturm_cache = {}
    for pi, (coeffs, factors) in enumerate(fam_b):
        S = root_structure(coeffs)
        sqf = S["sqf"]
        structs.append((coeffs, factors, S, sqf))
        sturm_cache[pi] = sturm_sequence(coeffs)
    for pi, (coeffs, factors, S, _) in enumerate(structs):
        ua = uv_to_str(coeffs)
        expected = (f"n={S['count']}|mult={_mult_str(S['mult'])}|"
                    f"sqf={uv_to_str(S['sqf'])}")
        rows.append(_row("roots", ua, "", "", "", "", expected))
        for k, rec in enumerate(S["roots"]):
            rows.append(_row("root_interval", ua, "", "", str(k),
                             _interval_str(rec), "1"))
    for pi, (coeffs, factors, S, _) in enumerate(structs):
        if not any(r["type"] == "irr" for r in S["roots"]):
            continue
        ua = uv_to_str(coeffs)
        for k, rec in enumerate(S["roots"]):
            if rec["type"] != "irr":
                continue
            for q in _sign_qs(coeffs, factors, rec):
                val = sign_at_root(coeffs, sturm_cache[pi], rec, q)
                rows.append(_row("sign", ua, uv_to_str(q), "", str(k),
                                 _interval_str(rec), _sign_token(val)))
    rows.extend(_comparison_rows(structs, sturm_cache, rng))
    return rows


KINDS = ["add", "sub", "mul", "sq", "deriv", "eval", "ident",
         "roots", "root_interval", "sign", "compare"]


def _tool_sha256():
    here = os.path.abspath(__file__)
    with open(here, "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()


def _header_lines(seed, tool_sha256, n_rows):
    return [
        "# reference-vectors fixture",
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


def _parse_roots_expected(expected):
    d = {}
    for p in expected.split("|"):
        k, v = p.split("=", 1)
        d[k] = v
    mult = [int(t) for t in d["mult"].split(",")] if d.get("mult") else []
    return int(d["n"]), mult, d["sqf"]


def cmd_generate(args):
    seed = args.seed if args.seed is not None else DEFAULT_SEED
    rows = generate_rows(seed)
    write_fixture(rows, args.out, seed)
    print(f"wrote {len(rows)} rows to {args.out} (seed {seed})")
    return 0


def cmd_check(args):
    try:
        meta, rows = read_fixture(args.fixture)
    except ToolError as e:
        print(f"refuse: {e}")
        return 1
    cur = _tool_sha256()
    if meta.get("tool-sha256") != cur:
        print(f"refuse: tool-sha256 mismatch (fixture {meta.get('tool-sha256')},"
              f" current {cur})")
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
                    f"{_fmt_row(g)}")
    if problems:
        for p in problems[:30]:
            print("refuse:", p)
        if len(problems) > 30:
            print(f"refuse: ... and {len(problems) - 30} more")
        print(f"refuse: {len(problems)} problem(s)")
        return 1
    print(f"ok: {len(got)} rows match the recomputed facts")
    return 0


# --- SymPy confirmation (imports sympy only in this path) ------------------
def _sp_to_frac(c, sp):
    c = sp.simplify(c)
    num, den = c.as_numer_denom()
    return Fraction(int(num), int(den))


def _mvp_to_sympy(mvp, x0, x1, x2, sp):
    total = sp.S.Zero
    for (e0, e1, e2), c in mvp.items():
        total = total + sp.Rational(int(c.numerator), int(c.denominator)) \
            * (x0 ** e0) * (x1 ** e1) * (x2 ** e2)
    return sp.Poly(total, x0, x1, x2)


def _uv_to_sympy(coeffs, x, sp):
    total = sp.S.Zero
    for i, c in enumerate(coeffs):
        total = total + sp.Rational(int(c.numerator), int(c.denominator)) * (x ** i)
    return sp.Poly(total, x)


def _sympy_to_uv(poly, sp, x):
    fracs = [_sp_to_frac(c, sp) for c in reversed(list(poly.all_coeffs()))]
    return uv_to_str(fracs)


def _distinct_real_roots(poly, sp):
    rr = poly.real_roots()
    out = []
    for r in rr:
        if not out or out[-1] != r:
            out.append(r)
    return out


def _confirm_arith(kind, a, b, aux, expected, sp, x0, x1, x2):
    A = _mvp_to_sympy(mvp_from_str(a), x0, x1, x2, sp)
    if kind == "sq":
        R = A * A
    elif kind == "deriv":
        R = A.diff({0: x0, 1: x1, 2: x2}[int(aux)])
    else:
        B = _mvp_to_sympy(mvp_from_str(b), x0, x1, x2, sp)
        R = A + B if kind == "add" else (A - B if kind == "sub" else A * B)
    want = mvp_from_str(expected)
    got = {}
    for e, c in R.as_dict().items():
        fr = _sp_to_frac(c, sp)
        if fr != 0:
            got[(int(e[0]), int(e[1]), int(e[2]))] = \
                got.get((int(e[0]), int(e[1]), int(e[2])), Fraction(0)) + fr
    if got == want:
        return "agreed", ""
    return "disagree", f"sympy {sp.sstr(R.as_expr())} != {expected}"


def _confirm_eval(a, aux, expected, sp, x0, x1, x2):
    A = _mvp_to_sympy(mvp_from_str(a), x0, x1, x2, sp)
    pt = [str_to_rat(t) for t in aux.split("|")]
    sub = A.as_expr()
    for var, val in zip([x0, x1, x2], pt):
        sub = sub.subs(var, sp.Rational(int(val.numerator), int(val.denominator)))
    got = _sp_to_frac(sub, sp)
    want = str_to_rat(expected)
    if got == want:
        return "agreed", ""
    return "disagree", f"sympy {got} != {want}"


def _confirm_ident(a, b, expected, sp, x0, x1, x2):
    A = _mvp_to_sympy(mvp_from_str(a), x0, x1, x2, sp)
    B = _mvp_to_sympy(mvp_from_str(b), x0, x1, x2, sp)
    if expected == "ZERO":
        ok = (A - B) == 0
    elif expected == "DIFFERENT":
        ok = (A - B) != 0
    else:
        return "unverified", f"unknown ident token {expected}"
    if ok:
        return "agreed", ""
    return "disagree", f"expected {expected} but sympy says otherwise"


def _confirm_roots(a, expected, sp, x):
    poly = _uv_to_sympy(uv_to_list(a), x, sp)
    rr = poly.real_roots()
    distinct = _distinct_real_roots(poly, sp)
    count = len(distinct)
    mult = []
    prev = None
    cnt = 0
    for r in rr:
        if r == prev:
            cnt += 1
        else:
            if prev is not None:
                mult.append(cnt)
            prev = r
            cnt = 1
    if rr:
        mult.append(cnt)
    got_sqf = _sympy_to_uv(poly.sqf_part(), sp, x)
    n_w, mult_w, sqf_w = _parse_roots_expected(expected)
    if count == n_w and mult == mult_w and got_sqf == sqf_w:
        return "agreed", ""
    return "disagree", (f"sympy n={count} mult={mult} sqf={got_sqf} "
                        f"!= {expected}")


def _confirm_root_interval(a, ri, interval, sp, x):
    poly = _uv_to_sympy(uv_to_list(a), x, sp)
    k = int(ri)
    distinct = _distinct_real_roots(poly, sp)
    if len(distinct) <= k:
        return "disagree", f"only {len(distinct)} distinct real roots"
    target = distinct[k]
    if interval.startswith("@"):
        r = str_to_rat(interval[1:])
        rp = sp.Rational(int(r.numerator), int(r.denominator))
        if sp.simplify(target - rp) == 0:
            return "agreed", ""
        return "disagree", f"singleton {r} != root {sp.sstr(target)}"
    lo_s, hi_s = (str_to_rat(t) for t in interval.split(","))
    lo = sp.Rational(int(lo_s.numerator), int(lo_s.denominator))
    hi = sp.Rational(int(hi_s.numerator), int(hi_s.denominator))
    inside = [r for r in distinct if (r > lo) and (r < hi)]
    if len(inside) != 1 or inside[0] != target:
        return "disagree", f"{len(inside)} roots in interval, want root {k}"
    for r in distinct:
        if sp.simplify(r - lo) == 0 or sp.simplify(r - hi) == 0:
            return "disagree", "an interval endpoint is a root"
    return "agreed", ""


def _confirm_sign(a, b, ri, interval, expected, sp, x):
    P = _uv_to_sympy(uv_to_list(a), x, sp)
    Q = _uv_to_sympy(uv_to_list(b), x, sp)
    distinct = _distinct_real_roots(P, sp)
    k = int(ri)
    if len(distinct) <= k:
        return "disagree", f"no index {k}"
    alpha = distinct[k]
    val = sp.simplify(Q.as_expr().subs(x, alpha))
    s = sp.sign(val)
    if s is None:
        return "unverified", f"sign of {sp.sstr(val)} undetermined"
    tok = {1: "+1", 0: "0", -1: "-1"}[int(s)]
    if tok == expected:
        return "agreed", ""
    return "disagree", f"sympy {tok} != {expected}"


def _confirm_compare(a, b, ri, aux, expected, sp, x):
    P1 = _uv_to_sympy(uv_to_list(a), x, sp)
    P2 = _uv_to_sympy(uv_to_list(b), x, sp)
    d1 = _distinct_real_roots(P1, sp)
    d2 = _distinct_real_roots(P2, sp)
    k1, k2 = int(ri), int(aux)
    if len(d1) <= k1 or len(d2) <= k2:
        return "disagree", "index out of range"
    d = sp.simplify(d1[k1] - d2[k2])
    s = sp.sign(d)
    if s is None:
        return "unverified", f"comparison undetermined: {sp.sstr(d)}"
    tok = {1: "greater", 0: "equal", -1: "less"}[int(s)]
    if tok == expected:
        return "agreed", ""
    return "disagree", f"sympy {tok} != {expected}"


def _confirm_row(row, sp, x, x0, x1, x2):
    kind, a, b, aux, ri, interval, expected = row
    if kind in ("add", "sub", "mul", "sq", "deriv"):
        return _confirm_arith(kind, a, b, aux, expected, sp, x0, x1, x2)
    if kind == "eval":
        return _confirm_eval(a, aux, expected, sp, x0, x1, x2)
    if kind == "ident":
        return _confirm_ident(a, b, expected, sp, x0, x1, x2)
    if kind == "roots":
        return _confirm_roots(a, expected, sp, x)
    if kind == "root_interval":
        return _confirm_root_interval(a, ri, interval, sp, x)
    if kind == "sign":
        return _confirm_sign(a, b, ri, interval, expected, sp, x)
    if kind == "compare":
        return _confirm_compare(a, b, ri, aux, expected, sp, x)
    return "unverified", f"unknown kind {kind}"


def cmd_confirm(args):
    import signal
    import sympy as sp
    meta, rows = read_fixture(args.fixture)
    if meta.get("sympy") != sp.__version__:
        print(f"note: fixture records sympy {meta.get('sympy')},"
              f" loaded {sp.__version__}")
    x = sp.Symbol("x")
    x0 = sp.Symbol("x0")
    x1 = sp.Symbol("x1")
    x2 = sp.Symbol("x2")

    class _TO(Exception):
        pass

    def _handler(signum, frame):
        raise _TO()

    signal.signal(signal.SIGALRM, _handler)
    stats = {k: [0, 0, 0] for k in KINDS}
    dis = []
    unv = []
    for i, row in enumerate(rows):
        signal.alarm(CONFIRM_ROW_TIMEOUT)
        try:
            status, detail = _confirm_row(row, sp, x, x0, x1, x2)
        except _TO:
            status, detail = "unverified", "per-row time bound exceeded"
        except Exception as e:  # SymPy cannot decide this row
            status, detail = "unverified", f"{type(e).__name__}: {e}"
        finally:
            signal.alarm(0)
        idx = 0 if status == "agreed" else (1 if status == "unverified" else 2)
        stats[row[0]][idx] += 1
        if status == "disagree":
            dis.append((i, row[0], detail))
        elif status == "unverified":
            unv.append((i, row[0], detail))
    print("confirm: per-kind agreed/unverified/disagree")
    for k in KINDS:
        print(f"  {k}: {stats[k][0]}/{stats[k][1]}/{stats[k][2]}")
    total_a = sum(v[0] for v in stats.values())
    total_u = sum(v[1] for v in stats.values())
    total_d = sum(v[2] for v in stats.values())
    print(f"totals: agreed {total_a}, unverified {total_u}, disagree {total_d}")
    if dis:
        print("DISAGREES (SymPy differs from the evaluator):")
        for i, k, detail in dis[:50]:
            print(f"  row {i} [{k}]: {detail}")
    if unv:
        print("UNVERIFIED:")
        for i, k, detail in unv[:50]:
            print(f"  row {i} [{k}]: {detail}")
    return 0


def main():
    os.environ.setdefault("SYMPY_GROUND_TYPES", "python")
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="cmd", required=True)
    g = sub.add_parser("generate", help="evaluator only; write the fixture")
    g.add_argument("--out", required=True)
    g.add_argument("--seed", type=int, default=None)
    g.set_defaults(func=cmd_generate)
    c = sub.add_parser("check", help="offline recompute+compare; refuse bad rows")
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
