#!/usr/bin/env python3
"""Generate the seeded generated-terms fixture for the real-text reader.

Deterministic from a fixed SEED. Each term is written to ``<dir>/<id>.smt2`` as
the shared preamble, ``(assert <term>)``, and ``(check-sat)``. A ``manifest.tsv``
(``id<TAB>category<TAB>term-sha256``) is written alongside so a Rust test can pin
the fixture's counts and rows.

Every term uses only the symbols the reader test environment declares (see the
reader's ``env_gen``) and is admitted by the reader (linear, correct sorts and
arity). The categories cover the whole vocabulary and each of the broken-reader
rows:

- real_arith   sums, unary/binary/n-ary minus, a product of a constant and one
               term, a division by a nonzero constant, and ite.
- cmp          binary comparisons and chains of length 3-4.
- bool_ops     not / and / or / xor / => and real comparisons.
- ite          if-then-else, real and Boolean branches.
- let_simple   a let whose bindings are independent of one another.
- let_seq      a let whose later binding references an earlier sibling,
               shadowing a declared symbol (the sequential-let row).
- defined_func applications of the declared functions f and g and the
               parameterised definition h.
- long_decimal terms built from a decimal with more than twenty places after
               the point (the decimal-truncation row).
- unary_minus  a unary minus, alone and inside a sum.

Usage:  python3 gen_terms.py <dir>
"""

import hashlib
import os
import random

SEED = 42
COUNT = 1500

REAL = ["x", "y", "z", "k1", "k2", "k3"]
BOOL = ["b", "c", "d"]
NUM = ["1", "2", "3", "17", "100", "99999999999999999999"]
SHORT_DEC = ["0.1", "1.0", "2.5", "1234.5678", "0.0001", "999999.1"]
LONG_DEC = [
    "0." + "0" * 25 + "1",
    "3." + "14159265358979323846264338327950",
    "17." + "9" * 30,
    "0.5" + "1" * 21,
    "10." + "7" * 25,
]
MAXD = 4

PREAMBLE = """(set-logic QF_UFLRA)
(declare-const x Real)
(declare-const y Real)
(declare-const z Real)
(declare-const k1 Real)
(declare-const k2 Real)
(declare-const k3 Real)
(declare-const b Bool)
(declare-const c Bool)
(declare-const d Bool)
(declare-fun f (Real) Real)
(declare-fun g (Bool Real) Bool)
(define-fun h ((a Real) (b Real)) Real (* 2 (- a b)))
"""


def real(r, d, allow_arith=True):
    """A linear Real term. With ``allow_arith=False`` no product or division is
    built, so the term is a single non-constant factor for its parent."""
    if d >= MAXD:
        return r.choice(REAL + NUM + SHORT_DEC)
    x = r.random()
    if x < 0.30:
        return r.choice(REAL)
    if x < 0.42:
        return r.choice(NUM + SHORT_DEC)
    if x < 0.56:
        n = r.randint(2, 4)
        return "(+ " + " ".join(real(r, d + 1) for _ in range(n)) + ")"
    if x < 0.68:
        if r.random() < 0.4:
            return "(- " + real(r, d + 1) + ")"
        n = r.randint(2, 4)
        return "(- " + " ".join(real(r, d + 1) for _ in range(n)) + ")"
    if x < 0.78 and allow_arith:
        return "(* " + r.choice(NUM + SHORT_DEC) + " " + real(r, d + 1, allow_arith=False) + ")"
    if x < 0.86 and allow_arith:
        return "(/ " + real(r, d + 1, allow_arith=False) + " " + r.choice(["1", "2", "3", "10", "2.5"]) + ")"
    if x < 0.94:
        return "(ite " + bl(r, d + 1) + " " + real(r, d + 1) + " " + real(r, d + 1) + ")"
    n = r.randint(1, 3)
    binds = " ".join("(t%d %s)" % (i, real(r, d + 1)) for i in range(n))
    return "(let (" + binds + ") " + real(r, d + 1) + ")"


def bl(r, d):
    """A Boolean term."""
    if d >= MAXD:
        return r.choice(BOOL)
    x = r.random()
    if x < 0.25:
        return r.choice(BOOL)
    if x < 0.42:
        op = r.choice(["<", "<=", ">", ">=", "="])
        return "(%s %s %s)" % (op, real(r, d + 1), real(r, d + 1))
    if x < 0.52:
        return "(not " + bl(r, d + 1) + ")"
    if x < 0.66:
        return "(=> " + bl(r, d + 1) + " " + bl(r, d + 1) + ")"
    op = r.choice(["and", "or", "xor"])
    n = r.randint(2, 4)
    return "(%s %s)" % (op, " ".join(bl(r, d + 1) for _ in range(n)))


def cmp_term(r, d):
    """A comparison, binary or a chain of three to four operands."""
    if d >= MAXD:
        return real(r, d + 1)
    x = r.random()
    if x < 0.4:
        return "(= " + real(r, d + 1) + " " + real(r, d + 1) + ")"
    op = r.choice(["<", "<=", ">", ">="])
    n = r.randint(2, 4)
    parts = [real(r, d + 1) for _ in range(n)]
    return "(%s %s)" % (op, " ".join(parts))


def ite_term(r, d):
    """An ite with a Boolean condition and same-sort branches."""
    cond = bl(r, d + 1)
    if r.random() < 0.7:
        return "(ite %s %s %s)" % (cond, real(r, d + 1), real(r, d + 1))
    return "(ite %s %s %s)" % (cond, bl(r, d + 1), bl(r, d + 1))


def let_simple(r, d):
    """A let whose bindings are mutually independent."""
    n = r.randint(1, 3)
    binds = " ".join("(t%d %s)" % (i, real(r, d + 1)) for i in range(n))
    return "(let (%s) %s)" % (binds, real(r, d + 1))


def let_seq(r, d):
    """A let whose later binding names an earlier sibling, shadowing a declared
    symbol. Under parallel binding the later value is the declared symbol; a
    sequential reader would give it the shadowed value."""
    syms = ["k1", "k2", "k3"]
    a = r.choice(syms)
    b = r.choice([s for s in syms if s != a])
    val = real(r, d + 1)
    if val in syms:  # keep the shadow value from being exactly the declared name
        val = "(+ %s 0)" % val
    body = r.choice([b, "(+ %s 0)" % b, real(r, d + 1)])
    return "(let ((%s %s) (%s %s)) %s)" % (a, val, b, a, body)


def defined_func(r, d):
    """An application of a declared function or the parameterised definition h."""
    x = r.random()
    if x < 0.5:
        return "(h %s %s)" % (real(r, d + 1), real(r, d + 1))
    if x < 0.75:
        return "(f %s)" % real(r, d + 1)
    return "(g %s %s)" % (bl(r, d + 1), real(r, d + 1))


def long_decimal(r, d):
    """A term built from a decimal with more than twenty fractional places."""
    dec = r.choice(LONG_DEC)
    x = r.random()
    if x < 0.30:
        return dec
    if x < 0.50:
        return "(+ %s %s)" % (dec, real(r, d + 1))
    if x < 0.70:
        return "(< %s %s)" % (dec, real(r, d + 1))
    if x < 0.85:
        return "(- %s)" % dec
    return "(* 2 %s)" % dec


def unary_minus(r, d):
    """A unary minus, alone and inside a sum."""
    x = r.random()
    if x < 0.5:
        return "(- %s)" % real(r, d + 1)
    if x < 0.7:
        return "(- %s)" % r.choice(NUM + SHORT_DEC + LONG_DEC)
    return "(+ (- %s) %s)" % (real(r, d + 1), real(r, d + 1))


BLOCKS = [
    ("real_arith", 380, real),
    ("cmp", 240, cmp_term),
    ("bool_ops", 200, bl),
    ("ite", 150, ite_term),
    ("let_simple", 150, let_simple),
    ("let_seq", 120, let_seq),
    ("defined_func", 130, defined_func),
    ("long_decimal", 110, long_decimal),
    ("unary_minus", 20, unary_minus),
]


def generate(dir_path):
    r = random.Random(SEED)
    os.makedirs(dir_path, exist_ok=True)
    manifest = []
    idx = 0
    for category, count, fn in BLOCKS:
        assert count >= 0
        for _ in range(count):
            term = fn(r, 0)
            text = PREAMBLE + "(assert %s)\n(check-sat)\n" % term
            with open(os.path.join(dir_path, "%d.smt2" % idx), "w") as fh:
                fh.write(text)
            manifest.append((idx, category, hashlib.sha256(term.encode()).hexdigest()))
            idx += 1
    assert idx == COUNT, "expected %d terms, generated %d" % (COUNT, idx)
    with open(os.path.join(dir_path, "manifest.tsv"), "w") as fh:
        for i, category, h in manifest:
            fh.write("%d\t%s\t%s\n" % (i, category, h))
    print("wrote %d terms to %s" % (idx, dir_path))


if __name__ == "__main__":
    import sys

    generate(sys.argv[1])
