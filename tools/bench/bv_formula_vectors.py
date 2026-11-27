#!/usr/bin/env python3
"""Pinned small bit-vector FORMULA reference vectors.

Whole small QF_BV problems (variables, one asserted conjunction, an answer),
whose expected status/witness/count come from an independent integer evaluator
plus two reference solvers, not from the solver under test. This is the
formula-level table beside the operator-level reference-vectors.tsv.

Signature (widths 1..4, at most 3 variables per formula):
  word ops        bvneg (1), bvadd bvsub bvmul (2)          -> BitVec
  comparisons     bvult bvule bvugt bvuge bvslt bvsle bvsgt bvsge -> Bool
  overflow preds  bvnego (1); bvuaddo bvsaddo bvusubo bvssubo bvumulo
                  bvsmulo bvsdivo (2)                        -> Bool
  word rel        = (n-ary, homogeneous) ; distinct (2 or 3) -> Bool
  Boolean conns   not (1); and or xor (n-ary); => (2); ite (3); = (n-ary Bool)

Each formula is ONE fully parenthesized prefix s-expression; a constant is
written (_ bvN w) and a variable by name. The operator-level meanings are
reused from bv_reference_vectors.evaluate() rather than re-implemented here.

Modes:
  generate  write the fixture with no solver (deterministic; twice byte-identical)
  confirm   run both solvers on every row; record ok/disagree/unverified
  check     no solver: recompute every status/witness/count and verify the tree
"""
import argparse
import hashlib
import os
import random
import re
import subprocess
import sys
import tempfile
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
DEFAULT_FIXTURE = HERE.parent.parent / "crates/axiom-smt/tests" / "fixtures" / "bv" / "formulas.tsv"

# The operator-level tool whose evaluator we reuse (already confirmed).
import importlib.util
_REF_PATH = HERE / "bv_reference_vectors.py"
_spec = importlib.util.spec_from_file_location("bv_reference_vectors", _REF_PATH)
bvref = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(bvref)

WIDTHS = (1, 2, 3, 4)
VAR_NAMES = ("a", "b", "c")

# Operators whose meaning is exactly one row of the operator-level table and
# whose name matches bv_reference_vectors. These are delegated to bvref.evaluate.
OP_LEVEL_OPS = frozenset((
    "bvneg", "bvadd", "bvsub", "bvmul",
    "bvult", "bvule", "bvugt", "bvuge",
    "bvslt", "bvsle", "bvsgt", "bvsge",
    "bvnego", "bvuaddo", "bvsaddo", "bvusubo", "bvssubo",
    "bvumulo", "bvsmulo", "bvsdivo"))

BV_WORD_OPS = ("bvneg", "bvadd", "bvsub", "bvmul")
BV_PRED_2ARY = ("bvult", "bvule", "bvugt", "bvuge", "bvslt", "bvsle", "bvsgt",
                "bvsge", "bvuaddo", "bvsaddo", "bvusubo", "bvssubo", "bvumulo",
                "bvsmulo", "bvsdivo")
BV_PRED_1ARY = ("bvnego",)
BOOL_CONN = ("not", "and", "or", "xor", "=>", "ite")
ALL_OPS = BV_WORD_OPS + BV_PRED_2ARY + BV_PRED_1ARY + ("=", "distinct") + BOOL_CONN

COLUMNS = ("id", "vars", "formula", "expected", "witness", "count", "cvc5", "z3")

SOLVERS = {
    "cvc5": {
        "env": "AXIOM_BENCH_CVC5",
        "flags": ["-L", "smt2.6", "--incremental", "--no-type-checking",
                  "--no-interactive", "--use-portfolio"],
        "version_args": ["--version"],
    },
    "z3": {
        "env": "AXIOM_BENCH_Z3",
        "flags": [],
        "version_args": ["-version"],
    },
}
SOLVER_TIMEOUT_SECONDS = 60
SOLVER_VMEM_KIB = 16000000

SOLVER_COLUMN_VALUES = {"", "ok", "disagree", "unverified"}

# Stratification targets for the seeded corpus.
SEED = 0x0B10F
MIN_SEEDED_TOTAL = 400
MIN_UNIQUE = 40
MIN_OP = 20
MIN_WIDTH = 80
MIN_SAT = 0.35
MIN_UNSAT = 0.35

HEADER_KEYS = (
    "format", "widths", "operators", "rows", "columns", "seed",
    "tool_sha256",
    "cvc5_sha256", "cvc5_flags", "cvc5_version",
    "z3_sha256", "z3_flags", "z3_version",
    "grammar", "semantics",
)
GRAMMAR_NOTE = (
    "one row per formula; columns id vars formula expected witness count cvc5 z3; "
    "vars = space-separated name:width (width 1..4, <=3 vars); formula = ONE fully "
    "parenthesized prefix s-expression over the signature; a constant is "
    "(_ bvN w), a variable is its name; expected = sat|unsat; witness (sat only) "
    "= lexicographically smallest satisfying assignment, vars in declaration "
    "order, values 0..2^w-1, as space-separated name=value; count = number of "
    "satisfying assignments (0 for unsat)")
SEMANTICS_NOTE = (
    "SMT-LIB two's complement; unsigned 0..2^w-1; signed by top bit; modular "
    "add/sub/mul/neg; overflow predicates true iff the exact result does not "
    "fit; = is n-ary homogeneous, distinct is 2- or 3-ary over words; the 20 "
    "operator-level meanings are evaluate() in tools/bench/bv_reference_vectors.py")

UNSIGNED = re.compile(r"(?:0|[1-9][0-9]*)\Z")


class ParseError(ValueError):
    pass


class TypeCheckError(ValueError):
    pass


def tokenize(text):
    """Tokenize into '(' ')' and symbol tokens (no string quoting needed)."""
    toks = []
    i = 0
    n = len(text)
    while i < n:
        c = text[i]
        if c.isspace():
            i += 1
        elif c == "(":
            toks.append("(")
            i += 1
        elif c == ")":
            toks.append(")")
            i += 1
        else:
            j = i
            while j < n and not text[j].isspace() and text[j] not in "()":
                j += 1
            toks.append(text[i:j])
            i = j
    return toks


def parse_formula(text, var_names):
    """Parse ONE fully parenthesized prefix s-expression into an AST.

    AST nodes:
      ('var', name)            a variable (width resolved at type-check)
      ('const', value, width)  a (_ bvN w) constant
      ('op', op, [kids], None) an operator application (result width filled
                                by typecheck; None for a Boolean result)
    var_names: set of declared variable names (unknown bare symbol -> error).
    """
    toks = tokenize(text)
    pos = [0]

    def read():
        if pos[0] >= len(toks):
            raise ParseError("unexpected end of expression")
        t = toks[pos[0]]
        if t != "(":
            pos[0] += 1
            if t not in var_names:
                raise ParseError(f"unknown variable {t!r}")
            return ("var", t)
        pos[0] += 1
        if pos[0] >= len(toks) or toks[pos[0]] in ("(", ")"):
            raise ParseError("malformed operator form")
        head = toks[pos[0]]
        pos[0] += 1
        if head == "_":
            # constant (_ bvN w)
            if pos[0] >= len(toks):
                raise ParseError("unterminated constant")
            bv = toks[pos[0]]
            pos[0] += 1
            if not bv.startswith("bv") or not bv[2:].isdigit():
                raise ParseError(f"bad constant value {bv!r}")
            value = int(bv[2:])
            if pos[0] >= len(toks):
                raise ParseError("unterminated constant")
            wtok = toks[pos[0]]
            pos[0] += 1
            if not wtok.isdigit():
                raise ParseError(f"bad constant width {wtok!r}")
            width = int(wtok)
            if pos[0] >= len(toks) or toks[pos[0]] != ")":
                raise ParseError("unterminated constant")
            pos[0] += 1
            if not (1 <= width <= 4) or value >= (1 << width):
                raise ParseError(f"constant out of width range {bv} w={width}")
            return ("const", value, width)
        if head not in ALL_OPS:
            raise ParseError(f"unknown operator {head!r}")
        kids = []
        while pos[0] < len(toks) and toks[pos[0]] != ")":
            kids.append(read())
        if pos[0] >= len(toks) or toks[pos[0]] != ")":
            raise ParseError("unterminated operator form")
        pos[0] += 1
        if not kids:
            raise ParseError(f"nullary operator {head!r}")
        return ("op", head, kids, None)

    node = read()
    if pos[0] != len(toks):
        raise ParseError("trailing tokens")
    return node


def _type(node, var_widths):
    """Return ('bool',) or ('bv', w); raise TypeCheckError on ill-typed."""
    kind = node[0]
    if kind == "var":
        w = var_widths.get(node[1])
        if w is None:
            raise TypeCheckError(f"undeclared variable {node[1]!r}")
        return ("bv", w)
    if kind == "const":
        return ("bv", node[2])
    _, op, kids, _ = node
    ats = [_type(k, var_widths) for k in kids]

    def all_bv_same_width():
        return all(t[0] == "bv" for t in ats) and len({t[1] for t in ats}) == 1

    if op in ("bvadd", "bvsub", "bvmul"):
        if not (len(kids) == 2 and all_bv_same_width()):
            raise TypeCheckError(f"{op}: two same-width BitVec args required")
        return ("bv", ats[0][1])
    if op == "bvneg":
        if not (len(kids) == 1 and ats[0][0] == "bv"):
            raise TypeCheckError("bvneg: one BitVec arg required")
        return ("bv", ats[0][1])
    if op in BV_PRED_2ARY:
        if not (len(kids) == 2 and all_bv_same_width()):
            raise TypeCheckError(f"{op}: two same-width BitVec args required")
        return ("bool",)
    if op == "bvnego":
        if not (len(kids) == 1 and ats[0][0] == "bv"):
            raise TypeCheckError("bvnego: one BitVec arg required")
        return ("bool",)
    if op == "=":
        if len(kids) < 2:
            raise TypeCheckError("=: at least two args required")
        if all(t == ("bool",) for t in ats):
            return ("bool",)
        if all_bv_same_width():
            return ("bool",)
        raise TypeCheckError("=: args must be homogeneous")
    if op == "distinct":
        if len(kids) not in (2, 3):
            raise TypeCheckError("distinct: 2 or 3 args required")
        if not all_bv_same_width():
            raise TypeCheckError("distinct: same-width BitVec args required")
        return ("bool",)
    if op == "not":
        if not (len(kids) == 1 and ats[0] == ("bool",)):
            raise TypeCheckError("not: one Bool arg required")
        return ("bool",)
    if op in ("and", "or", "xor"):
        if len(kids) < 2 or not all(t == ("bool",) for t in ats):
            raise TypeCheckError(f"{op}: two or more Bool args required")
        return ("bool",)
    if op == "=>":
        if not (len(kids) == 2 and all(t == ("bool",) for t in ats)):
            raise TypeCheckError("=>: two Bool args required")
        return ("bool",)
    if op == "ite":
        if not (len(kids) == 3 and ats[0] == ("bool",) and ats[1] == ats[2]):
            raise TypeCheckError("ite: (Bool, T, T) required")
        return ats[1]
    raise TypeCheckError(f"unknown operator {op!r}")


def render_prefix(node):
    """Render an AST as the canonical fully parenthesized prefix s-expression."""
    kind = node[0]
    if kind == "var":
        return node[1]
    if kind == "const":
        return f"(_ bv{node[1]} {node[2]})"
    _, op, kids, _ = node
    parts = [op] + [render_prefix(k) for k in kids]
    return "(" + " ".join(parts) + ")"


def _declaration_lines(vardefs):
    return [f"(declare-const {name} (_ BitVec {w}))" for name, w in vardefs]


def script_for(vardefs, assert_exprs):
    """SMT-LIB script: logic, declarations, one (push 1 assert check-sat pop)
    per expression, then exit. assert_exprs are already-rendered s-expressions.
    """
    lines = ["(set-logic QF_BV)"] + _declaration_lines(vardefs)
    for expr in assert_exprs:
        lines.append("(push 1)")
        lines.append(f"(assert {expr})")
        lines.append("(check-sat)")
        lines.append("(pop 1)")
    lines.append("(exit)")
    return "\n".join(lines) + "\n"


# ------------------------------------------------------------ evaluator

def eval_node(node, env, var_widths):
    """Evaluate a formula AST under an integer assignment env (var -> int).

    Returns an int for a BitVec result, a bool for a Boolean result. The 20
    operator-level meanings are delegated to bvref.evaluate; the formula-level
    combinators (=, distinct, not, and, or, xor, =>, ite) are evaluated over
    the already-computed child values.
    """
    kind = node[0]
    if kind == "var":
        return env[node[1]]
    if kind == "const":
        return node[1]
    _, op, kids, _ = node
    vals = [eval_node(k, env, var_widths) for k in kids]
    if op in OP_LEVEL_OPS:
        w = _type(kids[0], var_widths)[1]
        _, value = bvref.evaluate(op, w, tuple(vals))
        return value
    if op == "=":
        return all(v == vals[0] for v in vals[1:])
    if op == "distinct":
        return len(set(vals)) == len(vals)
    if op == "not":
        return not vals[0]
    if op == "and":
        return all(bool(v) for v in vals)
    if op == "or":
        return any(bool(v) for v in vals)
    if op == "xor":
        return sum(1 for v in vals if v) % 2 == 1
    if op == "=>":
        return (not vals[0]) or vals[1]
    if op == "ite":
        return vals[1] if vals[0] else vals[2]
    raise ValueError(f"unknown operator {op!r}")


def envs(vardefs):
    """Every assignment in lexicographic order (first var outermost, values
    ascending). The first satisfying one is the numerically smallest witness.
    """
    def rec(i, acc):
        if i == len(vardefs):
            yield dict(acc)
            return
        name, w = vardefs[i]
        for v in range(1 << w):
            acc[name] = v
            yield from rec(i + 1, acc)
    yield from rec(0, {})


def analyze(node, vardefs, var_widths):
    """Enumerate all assignments; return (status, witness_env, count, sat_list).

    witness_env is the lexicographically smallest satisfying assignment (or
    None if unsat). sat_list is the full list of satisfying assignments (used
    to build the count-exclusion probe for rows with at most 16 witnesses).
    """
    sat = []
    for env in envs(vardefs):
        if eval_node(node, env, var_widths):
            sat.append(env)
    count = len(sat)
    witness = sat[0] if sat else None
    return ("sat" if sat else "unsat"), witness, count, sat


def witness_str(env, vardefs):
    return " ".join(f"{name}={env[name]}" for name, _ in vardefs) if env else ""


def assign_eq(env, vardefs):
    """A satisfying assignment as a conjunction of (= var const) equalities."""
    parts = [f"(= {name} (_ bv{env[name]} {w}))" for name, w in vardefs]
    return parts[0] if len(parts) == 1 else "(and " + " ".join(parts) + ")"


def and_expr(*parts):
    s = " ".join(parts)
    return s if len(parts) == 1 else "(and " + s + ")"


# ------------------------------------------------------------ named cases

def _b1(x):
    """1-bit variable x read as a Boolean (x == 1)."""
    return f"(= {x} (_ bv1 1))"


def named_cases():
    """The bead's named cases, each as (id, vardefs, formula). Answers are
    computed by analyze(); the forms are hand-derived from the one-bit table.

    One-bit words a, b (b_x means ( = x (_ bv1 1))): each line of the one-bit
    table is a PAIR: the predicate differs from its Boolean form (unsat) and
    agrees with it (sat, with count).
    """
    AB = [("a", 1), ("b", 1)]
    ba, bb = _b1("a"), _b1("b")
    pairs = [
        ("ult", "bvult", f"(and (not {ba}) {bb})"),
        ("slt", "bvslt", f"(and {ba} (not {bb}))"),
        ("ule", "bvule", f"(or (not {ba}) {bb})"),
        ("sle", "bvsle", f"(or {ba} (not {bb}))"),
        ("uaddo", "bvuaddo", f"(and {ba} {bb})"),
        ("saddo", "bvsaddo", f"(and {ba} {bb})"),
        ("usubo", "bvusubo", f"(and (not {ba}) {bb})"),
        ("ssubo", "bvssubo", f"(and (not {ba}) {bb})"),
    ]
    rows = []
    for tag, pred, boolform in pairs:
        agree = f"(= ({pred} a b) {boolform})"
        diff = f"(xor ({pred} a b) {boolform})"
        rows.append((f"named-{tag}-diff", AB, diff))
        rows.append((f"named-{tag}-agree", AB, agree))
    # the sum's bit is a xor b: both sides read as Booleans (sum bit is (=
    # (bvadd a b) 1); a xor b is (xor (= a 1) (= b 1)))
    sumbit = "(= (bvadd a b) (_ bv1 1))"
    xorbit = f"(xor {ba} {bb})"
    rows.append(("named-add-diff", AB, f"(xor {sumbit} {xorbit})"))
    rows.append(("named-add-agree", AB, f"(= {sumbit} {xorbit})"))
    # negation overflow is a
    rows.append(("named-nego-diff", [("a", 1)], f"(xor (bvnego a) {ba})"))
    rows.append(("named-nego-agree", [("a", 1)], f"(= (bvnego a) {ba})"))

    # three distinct values
    rows.append(("named-distinct3-w1", [("x", 1), ("y", 1), ("z", 1)],
                "(distinct x y z)"))
    rows.append(("named-distinct3-w2", [("x", 2), ("y", 2), ("z", 2)],
                "(distinct x y z)"))
    rows.append(("named-pwdist-w1", [("x", 1), ("y", 1), ("z", 1)],
                "(and (distinct x y) (distinct x z) (distinct y z))"))

    # x + 1 = x at each width (modular wrap makes the successor distinct)
    for w in WIDTHS:
        rows.append((f"named-xplus1-w{w}", [("x", w)],
                     f"(= (bvadd x (_ bv1 {w})) x)"))
    # x * 2 = 1 at each width above 1 (the product is even)
    for w in (2, 3, 4):
        rows.append((f"named-xmul2-w{w}", [("x", w)],
                     f"(= (bvmul x (_ bv2 {w})) (_ bv1 {w}))"))

    # signed x < 0 and x = 0 (mutually exclusive)
    rows.append(("named-negzero-w1", [("x", 1)],
                 "(and (bvslt x (_ bv0 1)) (= x (_ bv0 1)))"))
    # bvsdivo at width 1: exactly one satisfying assignment (1, 1)
    rows.append(("named-sdivo-w1", [("x", 1), ("y", 1)], "(bvsdivo x y)"))

    # x * y = 15 with x > 1, y > 1, no unsigned mul overflow, width 4
    rows.append(("named-mul15-w4", [("x", 4), ("y", 4)],
                 "(and (= (bvmul x y) (_ bv15 4)) (bvugt x (_ bv1 4)) "
                 "(bvugt y (_ bv1 4)) (not (bvumulo x y)))"))
    # x * x = 2 with no overflow at width 4
    rows.append(("named-xsq2-w4", [("x", 4)],
                 "(and (= (bvmul x x) (_ bv2 4)) (not (bvumulo x x)))"))
    return rows


def build_row(rid, vardefs, formula):
    """Parse, type-check, and analyze one formula into a fixture row dict."""
    var_widths = dict(vardefs)
    names = {n for n, _ in vardefs}
    ast = parse_formula(formula, names)
    rt = _type(ast, var_widths)  # raises TypeCheckError if ill-typed
    if rt != ("bool",):
        raise TypeCheckError(f"formula root must be Bool, got {rt}")
    formula_canon = render_prefix(ast)
    status, wit, count, sat = analyze(ast, vardefs, var_widths)
    return {
        "id": rid, "vardefs": list(vardefs), "formula": formula_canon,
        "expected": status, "witness": witness_str(wit, vardefs),
        "count": count, "cvc5": "", "z3": "", "sat": sat or None,
    }


# ------------------------------------------------------------ corpus

BOOL_PROD_POOL = BV_PRED_2ARY + BV_PRED_1ARY + ("=", "distinct") + BOOL_CONN


def ops_of(node):
    """The set of operators present in a formula AST."""
    if node[0] in ("var", "const"):
        return set()
    kids = node[2]
    out = {node[1]}
    for k in kids:
        out |= ops_of(k)
    return out


def gen_vardefs(rng):
    n = rng.choice((1, 2, 3))
    return [(VAR_NAMES[i], rng.choice(WIDTHS)) for i in range(n)]


def gen_leaf_bv(w, rng, vardefs):
    vs = [n for n, ww in vardefs if ww == w]
    if vs and rng.random() < 0.6:
        return ("var", rng.choice(vs))
    return ("const", rng.randrange(1 << w), w)


def gen_node(t, B, rng, vardefs):
    """A random well-typed node of type t with operator-level budget B.

    t is ('bool',) or ('bv', w). Depth stays <= 4 by construction (budget
    decreases by one per operator level; the root is generated with B <= 4).
    """
    widths = [w for _, w in vardefs]
    if t[0] == "bv":
        w = t[1]
        if B <= 0:
            return gen_leaf_bv(w, rng, vardefs)
        op = rng.choice(BV_WORD_OPS)
        n = 1 if op == "bvneg" else 2
        return ("op", op, [gen_node(("bv", w), B - 1, rng, vardefs) for _ in range(n)], None)
    # Boolean target.
    if B <= 1:
        w = rng.choice(widths)
        op = rng.choice(BV_PRED_2ARY + BV_PRED_1ARY)
        n = 1 if op in BV_PRED_1ARY else 2
        return ("op", op, [gen_leaf_bv(w, rng, vardefs) for _ in range(n)], None)
    op = rng.choice(BOOL_PROD_POOL)
    if op in BV_PRED_2ARY:
        w = rng.choice(widths)
        return ("op", op, [gen_node(("bv", w), B - 1, rng, vardefs) for _ in range(2)], None)
    if op == "bvnego":
        w = rng.choice(widths)
        return ("op", op, [gen_node(("bv", w), B - 1, rng, vardefs)], None)
    if op == "=":
        n = rng.choice((2, 2, 3))
        if rng.random() < 0.5:
            kids = [gen_node(("bool",), B - 1, rng, vardefs) for _ in range(n)]
        else:
            w = rng.choice(widths)
            kids = [gen_node(("bv", w), B - 1, rng, vardefs) for _ in range(n)]
        return ("op", op, kids, None)
    if op == "distinct":
        w = rng.choice(widths)
        n = rng.choice((2, 3))
        return ("op", op, [gen_node(("bv", w), B - 1, rng, vardefs) for _ in range(n)], None)
    if op == "not":
        return ("op", op, [gen_node(("bool",), B - 1, rng, vardefs)], None)
    if op in ("and", "or", "xor"):
        return ("op", op, [gen_node(("bool",), B - 1, rng, vardefs) for _ in range(2)], None)
    if op == "=>":
        return ("op", op, [gen_node(("bool",), B - 1, rng, vardefs) for _ in range(2)], None)
    # ite: the target is Bool, so both branches must be Bool too.
    kids = [gen_node(("bool",), B - 1, rng, vardefs)]
    kids += [gen_node(("bool",), B - 1, rng, vardefs) for _ in range(2)]
    return ("op", op, kids, None)


def gen_random(rng):
    vardefs = gen_vardefs(rng)
    root = gen_node(("bool",), rng.choice((2, 3, 4)), rng, vardefs)
    return vardefs, render_prefix(root)


def gen_unique(rng):
    """Pin every variable to a constant: exactly one satisfying assignment."""
    vardefs = gen_vardefs(rng)
    parts = [f"(= {n} (_ bv{rng.randrange(1 << w)} {w}))" for n, w in vardefs]
    formula = parts[0] if len(parts) == 1 else "(and " + " ".join(parts) + ")"
    return vardefs, formula


def gen_for_op(op, rng):
    """A random formula guaranteed to contain operator op (root may differ)."""
    vardefs = gen_vardefs(rng)
    widths = [w for _, w in vardefs]

    def leaf(w):
        return gen_leaf_bv(w, rng, vardefs)

    def bl():
        w = rng.choice(widths)
        return ("op", rng.choice(BV_PRED_2ARY), [leaf(w), leaf(w)], None)

    if op in ("bvadd", "bvsub", "bvmul"):
        w = rng.choice(widths)
        term = ("op", op, [leaf(w), leaf(w)], None)
        root = ("op", rng.choice(BV_PRED_2ARY + ("=",)), [term, leaf(w)], None)
    elif op == "bvneg":
        w = rng.choice(widths)
        term = ("op", "bvneg", [leaf(w)], None)
        root = ("op", rng.choice(BV_PRED_2ARY), [term, leaf(w)], None)
    elif op in BV_PRED_2ARY:
        w = rng.choice(widths)
        root = ("op", op, [leaf(w), leaf(w)], None)
    elif op == "bvnego":
        w = rng.choice(widths)
        root = ("op", op, [leaf(w)], None)
    elif op == "=":
        if rng.random() < 0.5:
            w = rng.choice(widths)
            root = ("op", op, [leaf(w), leaf(w)], None)
        else:
            root = ("op", op, [bl(), bl()], None)
    elif op == "distinct":
        w = rng.choice(widths)
        n = rng.choice((2, 3))
        root = ("op", op, [leaf(w) for _ in range(n)], None)
    elif op == "not":
        root = ("op", op, [bl()], None)
    elif op in ("and", "or", "xor"):
        root = ("op", op, [bl(), bl()], None)
    elif op == "=>":
        root = ("op", op, [bl(), bl()], None)
    else:  # ite
        if rng.random() < 0.5:
            root = ("op", op, [bl(), bl(), bl()], None)
        else:
            w = rng.choice(widths)
            ite = ("op", op, [bl(), leaf(w), leaf(w)], None)
            root = ("op", rng.choice(BV_PRED_2ARY), [ite, leaf(w)], None)
    return vardefs, render_prefix(root)


def gen_for_width(w, rng):
    """A random formula whose variables include width w."""
    vardefs = [("a", w)]
    if rng.random() < 0.5:
        vardefs.append((rng.choice(VAR_NAMES[1:]), rng.choice(WIDTHS)))
    root = gen_node(("bool",), rng.choice((2, 3, 4)), rng, vardefs)
    return vardefs, render_prefix(root)


SAT_TEMPLATES = (
    "bvule", "bvuge", "=", "not-bvult", "not-bvslt")
UNSAT_TEMPLATES = (
    "bvult", "bvslt", "not-bvule", "not-bvuge")


def gen_status(status, rng):
    """An always-sat or always-unsat formula (to fix the status ratio)."""
    vardefs = gen_vardefs(rng)
    name = vardefs[0][0]

    def node_of(tag):
        op = tag if not tag.startswith("not-") else tag[4:]
        inner = ("op", op, [("var", name), ("var", name)], None)
        if tag.startswith("not-"):
            return ("op", "not", [inner], None)
        return inner

    if status == "sat":
        tag = rng.choice(SAT_TEMPLATES)
    else:
        tag = rng.choice(UNSAT_TEMPLATES)
    return vardefs, render_prefix(node_of(tag))


def gen_corpus(seed):
    """Build the whole fixture row list (named + seeded) with strata met.

    Returns (rows, stats) where rows is a list of row dicts in fixture order
    and stats is a summary dict for the report.
    """
    rng = random.Random(seed)
    rows = []
    op_counts = Counter()
    width_counts = Counter()
    status_counts = Counter()
    unique = 0

    def add(rid, vardefs, formula):
        nonlocal unique
        r = build_row(rid, vardefs, formula)
        rows.append(r)
        names = {n for n, _ in vardefs}
        op_counts.update(ops_of(parse_formula(formula, names)))
        for w in {w for _, w in vardefs}:
            width_counts[w] += 1
        status_counts[r["expected"]] += 1
        if r["count"] == 1:
            unique += 1

    for rid, vardefs, formula in named_cases():
        add(rid, vardefs, formula)

    i = 0
    while unique < MIN_UNIQUE:
        i += 1
        add(f"seeded-{i:04d}", *gen_unique(rng))
    while len(rows) - len(named_cases()) < MIN_SEEDED_TOTAL:
        i += 1
        add(f"seeded-{i:04d}", *gen_random(rng))
    for op in ALL_OPS:
        while op_counts[op] < MIN_OP:
            i += 1
            add(f"seeded-{i:04d}", *gen_for_op(op, rng))
    for w in WIDTHS:
        while width_counts[w] < MIN_WIDTH:
            i += 1
            add(f"seeded-{i:04d}", *gen_for_width(w, rng))
    while status_counts["sat"] / len(rows) < MIN_SAT:
        i += 1
        add(f"seeded-{i:04d}", *gen_status("sat", rng))
    while status_counts["unsat"] / len(rows) < MIN_UNSAT:
        i += 1
        add(f"seeded-{i:04d}", *gen_status("unsat", rng))

    stats = {
        "total": len(rows),
        "named": len(named_cases()),
        "seeded": len(rows) - len(named_cases()),
        "sat": status_counts["sat"],
        "unsat": status_counts["unsat"],
        "unique": unique,
        "min_op": min(op_counts[o] for o in ALL_OPS),
        "min_width": min(width_counts[w] for w in WIDTHS),
        "op_counts": {o: op_counts[o] for o in ALL_OPS},
        "width_counts": {w: width_counts[w] for w in WIDTHS},
    }
    return rows, stats


# ------------------------------------------------------------- fixture IO

class FixtureError(ValueError):
    pass


def digest_file(path):
    sha = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            sha.update(chunk)
    return sha.hexdigest()


def tool_sha256():
    return digest_file(HERE / "bv_formula_vectors.py")


def row_to_line(r):
    vars_str = " ".join(f"{n}:{w}" for n, w in r["vardefs"])
    return "\t".join((r["id"], vars_str, r["formula"], r["expected"],
                      r["witness"], str(r["count"]), r["cvc5"], r["z3"]))


def header_lines(meta, n_rows):
    return [
        f"# {k}: {v}" for k, v in [
            ("format", "bv-formula-vectors v1"),
            ("widths", " ".join(str(w) for w in WIDTHS)),
            ("operators", " ".join(ALL_OPS)),
            ("rows", str(n_rows)),
            ("columns", " ".join(COLUMNS)),
            ("seed", str(meta.get("seed", SEED))),
            ("tool_sha256", tool_sha256()),
            ("cvc5_sha256", meta.get("cvc5_sha256", "unconfirmed")),
            ("cvc5_flags", " ".join(SOLVERS["cvc5"]["flags"])),
            ("cvc5_version", meta.get("cvc5_version", "unconfirmed")),
            ("z3_sha256", meta.get("z3_sha256", "unconfirmed")),
            ("z3_flags", " ".join(SOLVERS["z3"]["flags"]) or "(none)"),
            ("z3_version", meta.get("z3_version", "unconfirmed")),
            ("grammar", GRAMMAR_NOTE),
            ("semantics", SEMANTICS_NOTE),
        ]
    ]


def generate_text(meta, rows):
    lines = header_lines(meta, len(rows)) + ["\t".join(COLUMNS)]
    for r in rows:
        lines.append(row_to_line(r))
    return "\n".join(lines) + "\n"


def generate(out_path, meta=None):
    """Write the fixture with no solver (deterministic). Returns (path, stats)."""
    rows, stats = gen_corpus(SEED)
    out_path = Path(out_path)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(generate_text(meta or {}, rows))
    return out_path, stats


def parse_fixture(text):
    """Parse header + rows; reject malformed content. Returns (header, rows).

    rows is a list of dicts (id, vardefs, formula, expected, witness, count,
    cvc5, z3) in file order.
    """
    lines = text.splitlines()
    header = {}
    i = 0
    while i < len(lines) and lines[i].startswith("# "):
        key, sep, value = lines[i][2:].partition(": ")
        if not sep:
            raise FixtureError(f"malformed header line {i + 1}")
        if key in header:
            raise FixtureError(f"duplicate header key {key!r}")
        header[key] = value
        i += 1
    if i >= len(lines):
        raise FixtureError("missing column header line")
    if lines[i] != "\t".join(COLUMNS):
        raise FixtureError(f"bad column header: {lines[i]!r}")
    i += 1
    rows = []
    seen = set()
    for lineno in range(i, len(lines)):
        line = lines[lineno]
        if line == "":
            continue
        if line.startswith("#"):
            raise FixtureError(f"malformed comment inside rows {lineno + 1}")
        fields = line.split("\t")
        if len(fields) != len(COLUMNS):
            raise FixtureError(f"line {lineno + 1}: expected {len(COLUMNS)} "
                               f"fields, found {len(fields)}")
        rid, vars_str, formula, expected, witness, count_str, c5, z3 = fields
        vardefs = []
        for part in vars_str.split():
            if ":" not in part:
                raise FixtureError(f"line {lineno + 1}: bad var {part!r}")
            name, w = part.split(":", 1)
            if not UNSIGNED.match(w):
                raise FixtureError(f"line {lineno + 1}: bad width {w!r}")
            w = int(w)
            if not 1 <= w <= 4:
                raise FixtureError(f"line {lineno + 1}: width out of range {w}")
            vardefs.append((name, w))
        if not 1 <= len(vardefs) <= 3:
            raise FixtureError(f"line {lineno + 1}: need 1..3 variables")
        if len({n for n, _ in vardefs}) != len(vardefs):
            raise FixtureError(f"line {lineno + 1}: duplicate variable name")
        if expected not in ("sat", "unsat"):
            raise FixtureError(f"line {lineno + 1}: bad expected {expected!r}")
        if not UNSIGNED.match(count_str):
            raise FixtureError(f"line {lineno + 1}: bad count {count_str!r}")
        count = int(count_str)
        if expected == "unsat":
            if count != 0 or witness != "":
                raise FixtureError(f"line {lineno + 1}: unsat needs count 0, "
                                   f"empty witness")
        else:
            if count < 1:
                raise FixtureError(f"line {lineno + 1}: sat needs count >= 1")
            wits = {}
            for part in witness.split():
                if "=" not in part:
                    raise FixtureError(f"line {lineno + 1}: bad witness {part!r}")
                name, v = part.split("=", 1)
                if not UNSIGNED.match(v):
                    raise FixtureError(f"line {lineno + 1}: bad witness {part!r}")
                wits[name] = int(v)
            if set(wits) != {n for n, _ in vardefs}:
                raise FixtureError(f"line {lineno + 1}: witness vars mismatch")
            for name, w in vardefs:
                if wits[name] >= (1 << w):
                    raise FixtureError(f"line {lineno + 1}: witness out of width")
        for col in (c5, z3):
            if col not in SOLVER_COLUMN_VALUES:
                raise FixtureError(f"line {lineno + 1}: bad solver column {col!r}")
        if rid in seen:
            raise FixtureError(f"line {lineno + 1}: duplicated id {rid!r}")
        seen.add(rid)
        rows.append({
            "id": rid, "vardefs": vardefs, "formula": formula,
            "expected": expected, "witness": witness, "count": count,
            "cvc5": c5, "z3": z3,
        })
    if str(len(rows)) != header.get("rows"):
        raise FixtureError(f"row count {len(rows)} != header {header.get('rows')!r}")
    return header, rows


# ------------------------------------------------------------------ check

def check(fixture_path):
    """Offline: recompute every status/witness/count, verify the tree and the
    row set; what a Rust test's fixture guard can rely on. Returns a list of
    problems (empty when consistent)."""
    fixture_path = Path(fixture_path)
    text = fixture_path.read_text()
    header, rows = parse_fixture(text)  # raises FixtureError on malformed/dup id
    problems = []
    exp_rows, _ = gen_corpus(int(header.get("seed", str(SEED))))
    exp_by_id = {r["id"]: r for r in exp_rows}
    fix_ids = {r["id"] for r in rows}
    missing = set(exp_by_id) - fix_ids
    if missing:
        problems.append(f"missing row(s) {len(missing)}; first: "
                        f"{sorted(missing)[:5]}")
    extra = fix_ids - set(exp_by_id)
    if extra:
        problems.append(f"unexpected row(s) {len(extra)}; first: "
                        f"{sorted(extra)[:5]}")
    for r in rows:
        var_widths = dict(r["vardefs"])
        names = {n for n, _ in r["vardefs"]}
        try:
            ast = parse_formula(r["formula"], names)
            rt = _type(ast, var_widths)
            if rt != ("bool",):
                problems.append(f"{r['id']}: root type {rt} not Bool")
                continue
            if render_prefix(ast) != r["formula"]:
                problems.append(f"{r['id']}: formula is not canonical")
            status, wit, count, _sat = analyze(ast, r["vardefs"], var_widths)
        except (ParseError, TypeCheckError) as e:
            problems.append(f"{r['id']}: {type(e).__name__}: {e}")
            continue
        if status != r["expected"]:
            problems.append(f"{r['id']}: recomputed status {status} "
                            f"!= fixture {r['expected']}")
        if count != r["count"]:
            problems.append(f"{r['id']}: recomputed count {count} "
                            f"!= fixture {r['count']}")
        if status == "sat" and witness_str(wit, r["vardefs"]) != r["witness"]:
            problems.append(f"{r['id']}: recomputed witness "
                            f"{witness_str(wit, r['vardefs'])!r} "
                            f"!= fixture {r['witness']!r}")
        e = exp_by_id.get(r["id"])
        if e is not None:
            if e["formula"] != r["formula"]:
                problems.append(f"{r['id']}: formula differs from generated")
            if e["expected"] != r["expected"]:
                problems.append(f"{r['id']}: generated status {e['expected']} "
                                f"!= fixture {r['expected']}")
            if e["count"] != r["count"]:
                problems.append(f"{r['id']}: generated count {e['count']} "
                                f"!= fixture {r['count']}")
    if "tool_sha256" in header and header["tool_sha256"] != tool_sha256():
        problems.append("tool_sha256 header does not match the current tool")
    return problems


# ----------------------------------------------------------------- solvers

def resolve_binary(solver, cli):
    """Solver binary from the CLI arg, the bench env var, or the qbench
    default (read at runtime so no machine path lives in this file)."""
    path = cli.get(solver) or os.environ.get(SOLVERS[solver]["env"])
    if not path:
        try:
            import sys
            if str(HERE) not in sys.path:
                sys.path.insert(0, str(HERE))
            spec = importlib.util.spec_from_file_location(
                "qbench", HERE / "qbench.py")
            qb = importlib.util.module_from_spec(spec)
            spec.loader.exec_module(qb)
            path = qb.REFERENCE_BINARIES.get(solver)
        except Exception:
            path = None
    if not path:
        return None
    path = Path(path)
    return path if (path.is_file() and os.access(path, os.X_OK)) else None


def binary_sha256(binary):
    return digest_file(binary) if binary is not None else "unconfirmed"


def _run_solver(binary, args, script_path, out_path, err_path):
    cmd = ("ulimit -v " + str(SOLVER_VMEM_KIB) + "; "
           "timeout -s KILL " + str(SOLVER_TIMEOUT_SECONDS) + " "
           + str(binary) + " " + " ".join(args) + " " + str(script_path))
    with open(out_path, "wb") as out, open(err_path, "wb") as err:
        proc = subprocess.run(["bash", "-c", cmd], stdout=out,
                              stderr=err, stdin=subprocess.DEVNULL)
    return proc.returncode


def solver_version(binary, version_args):
    if binary is None:
        return None
    proc = subprocess.run(
        ["bash", "-c", f"ulimit -v {SOLVER_VMEM_KIB}; timeout -s KILL "
                       f"{SOLVER_TIMEOUT_SECONDS} {binary} "
                       f"{' '.join(version_args)}"],
        stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
        stdin=subprocess.DEVNULL)
    out = proc.stdout.decode("utf-8", "replace").strip()
    return out.splitlines()[0] if out else None


def row_probes(r):
    """Build the probe expressions and their expected answers for a fixture row.

    The references come from the FIXTURE's expected status, witness and count
    (that is what confirm checks against the solvers); the exclusion probe is
    built from the evaluator's full satisfying set. Returns (exprs, refs,
    excl_done)."""
    var_widths = dict(r["vardefs"])
    names = {n for n, _ in r["vardefs"]}
    ast = parse_formula(r["formula"], names)
    _st, _wit, _count, sat_list = analyze(ast, r["vardefs"], var_widths)
    exprs = [r["formula"]]
    refs = ["sat" if r["expected"] == "sat" else "unsat"]
    excl_done = False
    if r["expected"] == "sat":
        wit_env = {}
        for part in r["witness"].split():
            n, v = part.split("=", 1)
            wit_env[n] = int(v)
        exprs.append(and_expr(r["formula"], assign_eq(wit_env, r["vardefs"])))
        refs.append("sat")
        if r["count"] <= 16:
            allor = " ".join(assign_eq(e, r["vardefs"]) for e in sat_list)
            exprs.append(and_expr(r["formula"], f"(not (or {allor}))"))
            refs.append("unsat")
            excl_done = True
    return exprs, refs, excl_done


def _probe(ans, ref):
    if ans == "unknown":
        return "unverified"
    return "ok" if ans == ref else "disagree"


def confirm_solver(solver, rows, versions, log_dir, binary):
    """Run one solver over every row's probes; return per-id records + stats."""
    spec = SOLVERS[solver]
    log_dir = Path(log_dir)
    log_dir.mkdir(parents=True, exist_ok=True)
    records = {}
    stats = {"ok": 0, "disagree": 0, "unverified": 0}
    disagree_rows = []
    unverified_reasons = Counter()
    witness_ok = 0
    excl_ok = 0
    status_ok = 0
    binary_present = binary is not None
    for r in rows:
        exprs, refs, excl_done = row_probes(r)
        rec = {"status": "unverified", "overall": "unverified",
               "witness": None, "excl": None}
        if not binary_present:
            unverified_reasons["absent"] += 1
        else:
            sp = log_dir / f"{solver}-{r['id']}.smt2"
            sp.write_text(script_for(r["vardefs"], exprs))
            outp = log_dir / f"{solver}-{r['id']}.out"
            errp = log_dir / f"{solver}-{r['id']}.err"
            code = _run_solver(binary, spec["flags"], sp, outp, errp)
            outtext = outp.read_text()
            answers = [ln.strip() for ln in outtext.splitlines()
                       if ln.strip() in ("sat", "unsat", "unknown")]
            has_err = any(ln.startswith("(error") for ln in outtext.splitlines())
            if code in (0, 137, -9) and not has_err and len(answers) == len(exprs):
                rec["status"] = _probe(answers[0], refs[0])
                if r["expected"] == "sat":
                    rec["witness"] = _probe(answers[1], refs[1])
                    if rec["witness"] == "ok":
                        witness_ok += 1
                    if excl_done:
                        rec["excl"] = _probe(answers[2], refs[2])
                        if rec["excl"] == "ok":
                            excl_ok += 1
                vals = [v for v in (rec["status"], rec["witness"], rec["excl"]) if v]
                if "disagree" in vals:
                    rec["overall"] = "disagree"
                elif "unverified" in vals:
                    rec["overall"] = "unverified"
                else:
                    rec["overall"] = "ok"
            else:
                reason = ("timeout" if code in (137, -9)
                          else ("error" if has_err else "malformed-output"))
                unverified_reasons[reason] += 1
        if rec["overall"] == "ok":
            stats["ok"] += 1
            if rec["status"] == "ok":
                status_ok += 1
        elif rec["overall"] == "disagree":
            stats["disagree"] += 1
            disagree_rows.append((r["id"], rec))
        else:
            stats["unverified"] += 1
        records[r["id"]] = rec
    versions[f"{solver}_version"] = (solver_version(binary, spec["version_args"])
                                    or "unconfirmed")
    versions[f"{solver}_sha256"] = binary_sha256(binary)
    return (records, stats, disagree_rows, unverified_reasons,
            witness_ok, excl_ok, status_ok)


def confirm(fixture_path, solvers, log_dir, binaries):
    """Run the given solvers over every row; write results into the fixture."""
    fixture_path = Path(fixture_path)
    text = fixture_path.read_text()
    _, rows = parse_fixture(text)
    versions = {}
    per_solver_records = {}
    exit_code = 0
    for solver in solvers:
        (records, stats, disagree_rows, reasons,
         witness_ok, excl_ok, status_ok) = confirm_solver(
            solver, rows, versions, log_dir, binaries.get(solver))
        per_solver_records[solver] = records
        print(f"{solver}: status_ok={status_ok} overall_ok={stats['ok']} "
              f"disagree={stats['disagree']} unverified={stats['unverified']} "
              f"witness_ok={witness_ok} excl_ok={excl_ok} "
              f"version={versions[f'{solver}_version']}")
        for rid, rec in disagree_rows:
            print(f"  DISAGREE {solver}: {rid} {rec}")
        for reason, n in sorted(reasons.items()):
            print(f"  unverified[{reason}]: {n}")
        if stats["disagree"] or stats["unverified"]:
            exit_code = 1
    lines = []
    header_done = False
    for line in text.splitlines():
        if line.startswith("# "):
            key = line[2:].split(": ", 1)[0]
            if key in versions:
                lines.append(f"# {key}: {versions[key]}")
            else:
                lines.append(line)
        elif not header_done:
            header_done = True
            lines.append(line)
        elif line == "":
            lines.append(line)
        else:
            fields = line.split("\t")
            rid = fields[0]
            for solver in solvers:
                fields[COLUMNS.index(solver)] = \
                    per_solver_records[solver][rid]["overall"]
            lines.append("\t".join(fields))
    fixture_path.write_text("\n".join(lines) + "\n")
    return exit_code, versions, per_solver_records


# -------------------------------------------------------------------- main

def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="mode", required=True)
    for mode in ("generate", "confirm", "check"):
        p = sub.add_parser(mode)
        p.add_argument("--fixture", default=str(DEFAULT_FIXTURE))
        if mode in ("generate", "confirm"):
            p.add_argument("--cvc5", default=None,
                           help="cvc5 binary (default: $AXIOM_BENCH_CVC5)")
            p.add_argument("--z3", default=None,
                           help="Z3 binary (default: $AXIOM_BENCH_Z3)")
        if mode == "confirm":
            p.add_argument("--solvers", default="cvc5,z3",
                           help="comma list: cvc5,z3,both")
            p.add_argument("--log-dir", default=None,
                           help="dir for solver scripts/outputs (default: temp)")
    args = parser.parse_args(argv)
    if args.mode == "generate":
        binaries = {s: resolve_binary(s, vars(args)) for s in SOLVERS}
        meta = {"seed": SEED}
        meta.update({f"{s}_sha256": binary_sha256(binaries[s]) for s in SOLVERS})
        out, stats = generate(args.fixture, meta)
        print(f"wrote {out} ({stats['total']} rows)")
        print(f"sat={stats['sat']} unsat={stats['unsat']} unique={stats['unique']} "
              f"min_op={stats['min_op']} min_width={stats['min_width']}")
        return 0
    if args.mode == "check":
        try:
            problems = check(args.fixture)
        except FixtureError as error:
            print(f"malformed: {error}")
            return 1
        if problems:
            for p in problems:
                print(f"mismatch: {p}")
            print(f"check FAILED: {len(problems)} problem(s)")
            return 1
        n = len(parse_fixture(Path(args.fixture).read_text())[1])
        print(f"ok: {n} rows consistent (row set, status, witness, count, "
              f"renderings)")
        return 0
    solvers = (["cvc5", "z3"] if args.solvers == "both"
               else [s for s in args.solvers.split(",") if s])
    if any(s not in SOLVERS for s in solvers):
        print("unknown solver in --solvers")
        return 2
    log_dir = args.log_dir or tempfile.mkdtemp(prefix="bvform-")
    binaries = {s: resolve_binary(s, vars(args)) for s in SOLVERS}
    try:
        exit_code, _versions, _recs = confirm(args.fixture, solvers, log_dir,
                                             binaries)
    except FixtureError as error:
        print(f"malformed: {error}")
        return 1
    print(f"log dir: {log_dir}")
    return exit_code


if __name__ == "__main__":
    sys.exit(main())
