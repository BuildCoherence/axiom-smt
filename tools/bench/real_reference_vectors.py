#!/usr/bin/env python3
"""Reference vectors for the exact Real evaluator.

Every row is an SMT-LIB formula over a fixed signature, a model (a value for
every symbol, finitely many interpretation rows plus a default for each
function, and an interpretation for division by zero), and an expected truth
value computed by the plain-Python exact evaluator in this file, independent
of the Rust crate.  Two reference solvers (cvc5 and Z3) confirm each row
through a ground query with the model asserted.

Signature: constants cx, cy, cz : Real; cb : Bool; cg : U; f : Real Real
-> Real; g : Real -> U.  U is an uninterpreted sort whose two members are
the constants a and b.

Commands:
    python3 tools/bench/real_reference_vectors.py generate
    python3 tools/bench/real_reference_vectors.py confirm
    python3 tools/bench/real_reference_vectors.py check
"""

import argparse
import hashlib
import os
import random
import resource
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
DEFAULT_FIXTURE = HERE.parent.parent / "crates/axiom-smt/tests" / "fixtures" / "real" / "vectors.tsv"
SEED = 0x5E2A11
CORPUS_SIZE = 2000
KIND_TARGET = 100
ZERO_TARGET = 60

REAL_VALUES = (
    Fraction(-2),
    Fraction(-1, 2),
    Fraction(0),
    Fraction(1, 3),
    Fraction(1),
    Fraction(3, 2),
)
MEMBERS = ("U0", "U1")

CONSTANTS = ("cx", "cy", "cz", "cb", "cg")
REAL_CONSTANTS = ("cx", "cy", "cz")
FUNCTIONS = {"f": 2, "g": 1}
KINDS = (
    "minus", "add", "mul", "div", "lt", "le", "gt", "ge", "eq", "distinct",
    "ite", "not", "and", "or", "xor", "implies", "f", "g",
)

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
SOLVER_TIMEOUT_SECONDS = 120
SOLVER_VMEM_KIB = 16000000

SOLVER_COLUMN_VALUES = {"", "ok", "disagree", "unverified"}
COLUMNS = ("formula", "model", "expected", "cvc5", "z3")
SEMANTICS_NOTE = (
    "SMT-LIB Real, exact rationals; non-decimal rationals are written as "
    "(/ n d); division is total: (/ x 0) takes its value from the "
    "exceptional interpretation (row by numerator value, default "
    "otherwise); functions take their value from interpretation rows "
    "keyed by argument values, default otherwise; = and distinct are "
    "n-ary over one sort; comparisons chain left to right; => folds "
    "right; U is an uninterpreted sort whose two members are the "
    "constants a and b; evaluator is evaluate() in "
    "tools/bench/real_reference_vectors.py")


def digest_file(path):
    sha = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            sha.update(chunk)
    return sha.hexdigest()


def tool_sha256():
    return digest_file(HERE / "real_reference_vectors.py")


def resolve_binary(solver, cli):
    """Solver binary from the CLI argument or the bench environment variable."""
    path = cli.get(solver) or os.environ.get(SOLVERS[solver]["env"])
    if not path:
        return None
    path = Path(path)
    if not (path.is_file() and os.access(path, os.X_OK)):
        return None
    return path


def binary_sha256(binary):
    return digest_file(binary) if binary is not None else "unconfirmed"


# ----------------------------------------------------------------- literals

def _decimal(value):
    two = value.denominator
    a = 0
    while two % 2 == 0:
        two //= 2
        a += 1
    five = value.denominator
    b = 0
    while five % 5 == 0:
        five //= 5
        b += 1
    places = max(a, b)
    scaled = int(value * (10 ** places))
    digits = str(scaled).rjust(places, "0")
    if places == 0:
        return digits
    whole = digits[:-places]
    return f"{whole if whole else '0'}.{digits[-places:]}"


def literal(value):
    """Exact SMT-LIB rendering of a Fraction; negatives and non-decimal
    rationals use term form so both reference solvers parse them."""
    if value < 0:
        return f"(- {literal(-value)})"
    if value.denominator == 1:
        return f"{value.numerator}.0"
    probe = value.denominator
    while probe % 2 == 0:
        probe //= 2
    while probe % 5 == 0:
        probe //= 5
    if probe == 1:
        return _decimal(value)
    return f"(/ {value.numerator}.0 {value.denominator}.0)"


def member_text(member):
    return "a" if member == "U0" else "b"


MEMBER_NAMES = ("a", "b")


def value_text(value):
    if isinstance(value, bool):
        return "true" if value else "false"
    if isinstance(value, str):
        return value
    if value.denominator == 1:
        return str(value.numerator)
    return f"{value.numerator}/{value.denominator}"

# ------------------------------------------------------------- term building

def const(name):
    return ("const", name)


def num(value):
    return ("num", value)


def bval(truth):
    return ("bool", truth)


def build(op, *args):
    return (op, list(args))


def is_leaf(term):
    return not isinstance(term, tuple) or term[0] in ("const", "num", "bool",
                                                      "mem")

# ------------------------------------------------------------- the evaluator

def _real(value):
    """Canonical exact form: rationals to lowest-terms Fraction, else as-is."""
    if isinstance(value, bool) or isinstance(value, str):
        return value
    return Fraction(value)

def evaluate(term, model):
    """Exact value of a term under a model.

    model is (constants, func_rows, func_defaults, zero_rows, zero_default);
    a function call or a division by zero is looked up by argument value.
    """
    if is_leaf(term):
        tag = term[0]
        value = term[1]
        if tag == "const":
            return model[0][value]
        return value
    op, args = term[0], [evaluate(a, model) for a in term[1]]
    if op == "-":
        if len(args) == 1:
            return -_real(args[0])
        result = _real(args[0])
        for value in args[1:]:
            result -= _real(value)
        return result
    if op == "+":
        return sum((_real(a) for a in args), Fraction(0))
    if op == "*":
        result = Fraction(1)
        for value in args:
            result *= _real(value)
        return result
    if op == "/":
        numerator, denominator = _real(args[0]), _real(args[1])
        if denominator == 0:
            if numerator in model[3]:
                return model[3][numerator]
            return model[4]
        return numerator / denominator
    if op in ("<", "<=", ">", ">="):
        pairs = {
            "<": lambda x, y: x < y,
            "<=": lambda x, y: x <= y,
            ">": lambda x, y: x > y,
            ">=": lambda x, y: x >= y,
        }[op]
        args = [_real(a) for a in args]
        return all(pairs(args[i], args[i + 1]) for i in range(len(args) - 1))
    if op == "=":
        args = [_real(a) for a in args]
        return all(value == args[0] for value in args[1:])
    if op == "distinct":
        return len(set(map(repr, map(_real, args)))) == len(args)
    if op == "ite":
        return args[1] if args[0] else args[2]
    if op == "not":
        return not args[0]
    if op == "and":
        return all(args)
    if op == "or":
        return any(args)
    if op == "xor":
        return sum(1 for value in args if value) % 2 == 1
    if op == "=>":
        result = args[-1]
        for value in reversed(args[:-1]):
            result = (not value) or result
        return result
    if op in FUNCTIONS:
        rows = model[1][op]
        default = model[2][op]
        if tuple(args) in rows:
            return rows[tuple(args)]
        return default
    raise ValueError(f"unknown operator {op}")


# ------------------------------------------------------------------ models

class Row:
    """One fixture row under construction."""

    def __init__(self):
        self.formula = None
        self.constants = {name: None for name in CONSTANTS}
        self.func_rows = {name: {} for name in FUNCTIONS}
        self.func_defaults = {name: None for name in FUNCTIONS}
        self.zero_rows = {}
        self.zero_default = None
        self.zero_used = False

    def model_for_eval(self):
        return (
            self.constants,
            self.func_rows,
            self.func_defaults,
            self.zero_rows,
            self.zero_default,
        )

    def model_text(self):
        values = []
        index = {}

        def value_index(value):
            key = repr(value)
            if key not in index:
                index[key] = len(values)
                values.append(value)
            return index[key]

        # First pass: register every value in deterministic order.
        for name in CONSTANTS:
            value_index(self.constants[name])
        for member in MEMBERS:
            value_index(member)
        for name in FUNCTIONS:
            for arguments, result in self.func_rows[name].items():
                for argument in arguments:
                    value_index(argument)
                value_index(result)
            value_index(self.func_defaults[name])
        if self.zero_used:
            for numerator, result in self.zero_rows.items():
                value_index(numerator)
                value_index(result)
            value_index(self.zero_default)

        tokens = [f"V{value_index(value)}={value_text(value)}"
                  for value in values]
        for name in CONSTANTS:
            tokens.append(f"C{name}={value_index(self.constants[name])}")
        for member_name, member_value in zip(MEMBER_NAMES, MEMBERS):
            tokens.append(f"C{member_name}={value_index(member_value)}")
        for name in FUNCTIONS:
            for arguments, result in self.func_rows[name].items():
                tail = ",".join(str(value_index(a)) for a in arguments)
                tokens.append(f"F{name}:{tail}->{value_index(result)}")
            tokens.append(f"D{name}={value_index(self.func_defaults[name])}")
        if self.zero_used:
            for numerator, result in self.zero_rows.items():
                tokens.append(f"Z{value_index(numerator)}->"
                              f"{value_index(result)}")
            tokens.append(f"Z*={value_index(self.zero_default)}")
        return ";".join(tokens)


def fresh_row():
    row = Row()
    row.constants["cb"] = True
    row.constants["cg"] = MEMBERS[0]
    for name in REAL_CONSTANTS:
        row.constants[name] = REAL_VALUES[0]
    row.func_defaults["f"] = REAL_VALUES[0]
    row.func_defaults["g"] = MEMBERS[0]
    row.zero_default = REAL_VALUES[0]
    return row


# ---------------------------------------------------------------- generation

def simple_real(rng, row):
    """A leaf real: a numeral or one of the real constants."""
    value = rng.choice(REAL_VALUES)
    if rng.random() < 0.4:
        name = rng.choice(REAL_CONSTANTS)
        row.constants[name] = value
        return const(name)
    return num(value)


def leaf_value(row, term):
    """The value of a simple real leaf."""
    if term[0] == "num":
        return term[1]
    return row.constants[term[1]]


def gen_real(rng, row, depth):
    if depth == 0 or rng.random() < 0.3:
        return simple_real(rng, row)
    choice = rng.random()
    if choice < 0.2:
        return build("-", simple_real(rng, row))
    if choice < 0.38:
        count = rng.randint(2, 3)
        return build("+", *[simple_real(rng, row) for _ in range(count)])
    if choice < 0.56:
        count = rng.randint(2, 3)
        return build("*", *[simple_real(rng, row) for _ in range(count)])
    if choice < 0.74:
        return build("/", simple_real(rng, row), simple_real(rng, row))
    if choice < 0.87:
        arguments = [simple_real(rng, row), simple_real(rng, row)]
        pair = (leaf_value(row, arguments[0]), leaf_value(row, arguments[1]))
        if pair not in row.func_rows["f"] and rng.random() < 0.6:
            row.func_rows["f"][pair] = rng.choice(REAL_VALUES)
        return build("f", *arguments)
    return gen_real(rng, row, depth)


def real_operand(rng, row, depth):
    return gen_real(rng, row, depth - 1)


def gen_comparison(rng, row, depth, op):
    count = rng.choice((2, 3)) if depth > 1 else 2
    args = [real_operand(rng, row, depth) for _ in range(count)]
    return build(op, *args)


def gen_u_operand(rng, row, depth):
    if rng.random() < 0.4:
        if row.constants["cg"] is None:
            row.constants["cg"] = rng.choice(MEMBERS)
        return const("cg")
    argument = [simple_real(rng, row)]
    value = leaf_value(row, argument[0])
    if (value,) not in row.func_rows["g"] and rng.random() < 0.6:
        row.func_rows["g"][(value,)] = rng.choice(MEMBERS)
    return build("g", *argument)


def gen_bool(rng, row, depth, focus):
    if depth == 0 or rng.random() < 0.25:
        if row.constants["cb"] is None:
            row.constants["cb"] = rng.choice((True, False))
        return const("cb")
    if focus in ("<", "<=", ">", ">=", "=", "distinct", "ite", "not",
                 "and", "or", "xor", "=>"):
        op = focus
    else:
        op = rng.choice(("<", "<=", ">", ">=", "=", "distinct", "ite",
                         "not", "and", "or", "xor", "=>"))
    if op in ("<", "<=", ">", ">="):
        return gen_comparison(rng, row, depth, op)
    if op in ("=", "distinct"):
        count = rng.choice((2, 3))
        if rng.random() < 0.3:
            args = [gen_u_operand(rng, row, depth) for _ in range(count)]
        else:
            args = [real_operand(rng, row, depth) for _ in range(count)]
        return build(op, *args)
    if op == "ite":
        condition = bval(rng.choice((True, False)))
        roll = rng.random()
        if roll < 0.3:
            branches = [gen_u_operand(rng, row, depth),
                        gen_u_operand(rng, row, depth)]
            ite = build("ite", condition, *branches)
            return build("=", ite, gen_u_operand(rng, row, depth))
        if roll < 0.8:
            branches = [real_operand(rng, row, depth),
                        real_operand(rng, row, depth)]
            ite = build("ite", condition, *branches)
            return build("=", ite, simple_real(rng, row))
        branches = [bval(rng.choice((True, False))),
                    bval(rng.choice((True, False)))]
        return build("ite", condition, *branches)
    if op == "not":
        return build("not", bval(rng.choice((True, False))))
    count = rng.choice((2, 3))
    return build(op, *[bval(rng.choice((True, False))) for _ in range(count)])


def kinds_of(term):
    """Every item-two kind present in the term."""
    mapping = {
        "-": "minus",
        "+": "add",
        "*": "mul",
        "/": "div",
        "<": "lt",
        "<=": "le",
        ">": "gt",
        ">=": "ge",
        "=": "eq",
        "distinct": "distinct",
        "ite": "ite",
        "not": "not",
        "and": "and",
        "or": "or",
        "xor": "xor",
        "=>": "implies",
        "f": "f",
        "g": "g",
    }
    found = set()

    def walk(t):
        if is_leaf(t):
            return
        op = t[0]
        if op in mapping:
            found.add(mapping[op])
        for argument in t[1]:
            walk(argument)

    walk(term)
    return found


K2OP = {
    "minus": "-",
    "add": "+",
    "mul": "*",
    "div": "/",
    "lt": "<",
    "le": "<=",
    "gt": ">",
    "ge": ">=",
    "eq": "=",
    "distinct": "distinct",
    "ite": "ite",
    "not": "not",
    "and": "and",
    "or": "or",
    "xor": "xor",
    "implies": "=>",
    "f": "f",
    "g": "g",
}


def focus_term(rng, row, op, depth):
    """A term guaranteed to contain the focus operator."""
    if op == "-":
        return build("-", simple_real(rng, row))
    if op in ("+", "*"):
        count = rng.randint(2, 3)
        return build(op, *[simple_real(rng, row) for _ in range(count)])
    if op == "/":
        return build("/", simple_real(rng, row), simple_real(rng, row))
    if op in ("<", "<=", ">", ">="):
        return gen_comparison(rng, row, depth, op)
    if op in ("=", "distinct"):
        count = rng.choice((2, 3))
        return build(op, *[real_operand(rng, row, depth)
                          for _ in range(count)])
    if op in ("ite", "not", "and", "or", "xor", "=>"):
        return gen_bool(rng, row, depth, op)
    if op == "f":
        arguments = [simple_real(rng, row), simple_real(rng, row)]
        pair = (leaf_value(row, arguments[0]), leaf_value(row, arguments[1]))
        row.func_rows["f"][pair] = rng.choice(REAL_VALUES)
        return build("f", *arguments)
    arguments = [simple_real(rng, row)]
    row.func_rows["g"][(leaf_value(row, arguments[0]),)] = rng.choice(MEMBERS)
    return build("g", *arguments)


def function_call_sites(term, row, name):
    if is_leaf(term):
        return
    if term[0] == name:
        yield tuple(leaf_value(row, argument) for argument in term[1])
    for argument in term[1]:
        yield from function_call_sites(argument, row, name)


def gen_corpus_row(rng, focus, flip, zero_focus):
    row = Row()
    row.constants["cb"] = rng.choice((True, False))
    row.constants["cg"] = rng.choice(MEMBERS)
    for name in REAL_CONSTANTS:
        row.constants[name] = rng.choice(REAL_VALUES)
    row.func_defaults["f"] = rng.choice(REAL_VALUES)
    row.func_defaults["g"] = rng.choice(MEMBERS)
    row.zero_default = rng.choice(REAL_VALUES)

    depth = rng.randint(2, 4)
    op = K2OP[focus]
    if op == "g":
        core = focus_term(rng, row, op, depth)
        term = build("=", core, gen_u_operand(rng, row, depth))
    elif op in ("-", "+", "*", "/", "f"):
        core = focus_term(rng, row, op, depth)
        if rng.random() < 0.5:
            term = build(rng.choice(("<", "<=", ">", ">=")),
                         real_operand(rng, row, depth), core)
        else:
            term = build(rng.choice(("<", "<=", ">", ">=")),
                         core, real_operand(rng, row, depth))
    else:
        term = gen_bool(rng, row, depth, op)
    if flip:
        term = build("not", term)
    if zero_focus:
        row.zero_used = True
        numerator = simple_real(rng, row)
        value = leaf_value(row, numerator)
        result = rng.choice(REAL_VALUES)
        if rng.random() < 0.6:
            row.zero_rows[value] = result
        else:
            row.zero_default = result
        taken = row.zero_rows.get(value, row.zero_default)
        zero_eq = build("=", build("/", numerator, num(0)), num(taken))
        term = build("and", zero_eq, term)
    row.formula = term
    return row


def mark_zero_sites(row):
    """A division by zero reached by any site marks the zero interpretation."""
    model = row.model_for_eval()

    def walk(t):
        if is_leaf(t):
            return
        if t[0] == "/" and evaluate(t[1][1], model) == 0:
            row.zero_used = True
        for argument in t[1]:
            walk(argument)

    walk(row.formula)


def corpus_rows():
    rng = random.Random(SEED)
    rows = []
    counts = {kind: 0 for kind in KINDS}
    true_count = 0
    zero_count = 0
    row_hit_rows = 0
    default_hit_rows = 0
    while len(rows) < CORPUS_SIZE:
        pending = [kind for kind in KINDS if counts[kind] < KIND_TARGET]
        focus = pending[0] if pending else rng.choice(KINDS)
        zero_focus = zero_count < ZERO_TARGET and rng.random() < 0.3
        ratio = true_count / len(rows) if rows else 0.5
        flip = ratio > 0.53 and rng.random() < 0.5
        row = gen_corpus_row(rng, focus, flip, zero_focus)
        mark_zero_sites(row)
        expected = bool(evaluate(row.formula, row.model_for_eval()))
        for kind in kinds_of(row.formula):
            counts[kind] += 1
        if expected:
            true_count += 1
        model = row.model_for_eval()
        hit = False
        miss = False
        for name in FUNCTIONS:
            for call in function_call_sites(row.formula, row, name):
                if call in model[1][name]:
                    hit = True
                else:
                    miss = True
        if hit:
            row_hit_rows += 1
        if miss:
            default_hit_rows += 1
        if row.zero_used:
            zero_count += 1
        rows.append((row, expected))
    if row_hit_rows < KIND_TARGET or default_hit_rows < KIND_TARGET:
        raise AssertionError(
            f"function stratification short: rows {row_hit_rows}, "
            f"defaults {default_hit_rows}")
    if not all(counts[kind] >= KIND_TARGET for kind in KINDS):
        raise AssertionError(f"kind stratification short: {counts}")
    if zero_count < ZERO_TARGET:
        raise AssertionError(f"zero stratification short: {zero_count}")
    return rows


def exhaustive_rows():
    """Every item-two kind at every combination of small operand values."""
    rng = random.Random(SEED + 1)
    rows = []
    v = REAL_VALUES

    def add(term, zero_rows=None):
        row = fresh_row()
        if zero_rows is not None:
            row.zero_used = True
            row.zero_rows.update(zero_rows)
        row.formula = term
        rows.append((row, evaluate(term, row.model_for_eval())))

    for a in v:
        add(build("=", build("-", num(a)), num(a)))
    for a in v:
        for b in v:
            add(build("=", build("+", num(a), num(b)), num(a + b)))
            add(build("=", build("-", num(a), num(b)), num(a - b)))
            add(build("=", build("*", num(a), num(b)), num(a * b)))
            if b != 0:
                add(build("=", build("/", num(a), num(b)), num(a / b)))
            else:
                zero = {a: rng.choice(REAL_VALUES)}
                add(build("=", build("/", num(a), num(0)),
                          num(zero[a])), zero_rows=zero)
            add(build("=", num(a), num(b)))
            add(build("=", build("<", num(a), num(b)), bval(a < b)))
            add(build("=", build("<=", num(a), num(b)), bval(a <= b)))
            add(build("=", build(">", num(a), num(b)), bval(a > b)))
            add(build("=", build(">=", num(a), num(b)), bval(a >= b)))
            add(build("distinct", num(a), num(b)))
    for a in v:
        for b in v:
            for c in v:
                add(build("=", build("+", num(a), num(b), num(c)),
                          num(a + b + c)))
                add(build("=", build("-", num(a), num(b), num(c)),
                          num(a - b - c)))
                add(build("=", build("*", num(a), num(b), num(c)),
                          num(a * b * c)))
                add(build("=", build("<", num(a), num(b), num(c)),
                      bval(a < b < c)))
                add(build("=", build("=", num(a), num(b), num(c)),
                      bval(a == b == c)))
                add(build("=", build("distinct", num(a), num(b), num(c)),
                      bval(len({a, b, c}) == 3)))
    for p in (True, False):
        add(build("=", build("not", bval(p)), bval(not p)))
        for q in (True, False):
            for r in (True, False):
                add(build("=", build("and", bval(p), bval(q), bval(r)),
                          bval(p and q and r)))
                add(build("=", build("or", bval(p), bval(q), bval(r)),
                      bval(p or q or r)))
                add(build("=", build("xor", bval(p), bval(q), bval(r)),
                      bval(p != q != r)))
                add(build("=", build("=>", bval(p), bval(q), bval(r)),
                      bval((not p) or (not q) or r)))
                add(build("=", build("=", bval(p), bval(q), bval(r)),
                      bval(p == q == r)))
                add(build("=", build("ite", bval(p), bval(q), bval(r)),
                      bval(q if p else r)))
    for p in (True, False):
        for a in v:
            for c in v:
                add(build("=", build("ite", bval(p), num(a), num(c)),
                          num(a if p else c)))
    for a in v:
        for b in v:
            row = fresh_row()
            row.func_rows["f"][(a, b)] = rng.choice(REAL_VALUES)
            row.formula = build("=", build("f", num(a), num(b)),
                                num(row.func_rows["f"][(a, b)]))
            rows.append((row, evaluate(row.formula, row.model_for_eval())))
    for a in v:
        row = fresh_row()
        row.func_rows["g"][(a,)] = rng.choice(MEMBERS)
        row.constants["cg"] = row.func_rows["g"][(a,)]
        row.formula = build("=", build("g", num(a)), const("cg"))
        rows.append((row, evaluate(row.formula, row.model_for_eval())))
    return rows


def boundary_rows():
    rows = []

    def add(term, zero_rows=None):
        row = fresh_row()
        if zero_rows is not None:
            row.zero_used = True
            row.zero_rows.update(zero_rows)
        row.formula = term
        rows.append((row, evaluate(term, row.model_for_eval())))

    big_a = Fraction("3" * 200)
    big_b = Fraction("7" * 200)
    add(build("=", build("/", num(big_a), num(big_b)),
              num(big_a / big_b)))
    add(build("=", build("*", num(big_a), num(big_b)), num(big_a * big_b)))
    add(build("=", num(Fraction(1, 10 ** 30)),
              build("/", num(1), num(10 ** 30))))
    add(build("=", build("+", num(Fraction(1, 10)), num(Fraction(1, 5))),
              num(Fraction(3, 10))))
    add(build("=", build("*", build("/", num(1), num(3)), num(3)), num(1)))
    add(build("=", num(Fraction(1, 3)),
              num(Fraction(int("3" * 30), 10 ** 30))))
    add(build("=", build("/", num(4), num(0)), num(Fraction(2))),
        zero_rows={Fraction(4): Fraction(2)})
    add(build("=", build("/", num(5), num(0)), num(Fraction(9))),
        zero_rows={Fraction(4): Fraction(2)})
    return rows


# --------------------------------------------------------------- emission

def emit(term):
    if is_leaf(term):
        tag = term[0]
        value = term[1]
        if tag == "const":
            return value
        if tag == "num":
            return literal(value)
        if tag == "mem":
            return member_text(value)
        return "true" if value else "false"
    return f"({term[0]} " + " ".join(emit(a) for a in term[1]) + ")"


def expected_text(value):
    return "true" if value else "false"


def header_lines(meta, count):
    lines = [
        f"# {k}: {v}"
        for k, v in [
            ("format", "real-eval-vectors v1"),
            ("rows", str(count)),
            ("reals", " ".join(REAL_CONSTANTS)),
            ("bool", "cb"),
            ("sort", "U"),
            ("members", "a b cg"),
            ("func", "f R R -> R"),
            ("func", "g R -> U"),
            ("columns", " ".join(COLUMNS)),
            ("tool_sha256", tool_sha256()),
            ("cvc5_sha256", meta.get("cvc5_sha256", "unconfirmed")),
            ("cvc5_flags", " ".join(SOLVERS["cvc5"]["flags"])),
            ("cvc5_version", meta.get("cvc5_version", "unconfirmed")),
            ("z3_sha256", meta.get("z3_sha256", "unconfirmed")),
            ("z3_flags", " ".join(SOLVERS["z3"]["flags"]) or "(none)"),
            ("z3_version", meta.get("z3_version", "unconfirmed")),
            ("semantics", SEMANTICS_NOTE),
        ]
    ]
    return lines


def all_rows():
    rows = corpus_rows()
    rows.extend(exhaustive_rows())
    rows.extend(boundary_rows())
    return rows


def generate(out_path, meta=None):
    out_path = Path(out_path)
    meta = meta or {}
    rows = all_rows()
    lines = header_lines(meta, len(rows))
    lines.append("\t".join(COLUMNS))
    for row, expected in rows:
        lines.append("\t".join([
            emit(row.formula),
            row.model_text(),
            expected_text(expected),
            meta.get("cvc5", ""),
            meta.get("z3", ""),
        ]))
    text = "\n".join(lines) + "\n"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(text)
    return len(rows)


# --------------------------------------------------------------- fixture IO

class FixtureError(Exception):
    pass


def parse_fixture(text):
    """Header dict and rows (formula, model, expected, cvc5, z3)."""
    header = {}
    rows = []
    seen_columns = False
    for line in text.splitlines():
        if not line:
            continue
        if line.startswith("#"):
            key, _, value = line[2:].partition(":")
            header[key.strip()] = value.strip()
            continue
        if not seen_columns:
            seen_columns = True
            continue
        fields = line.split("\t")
        if len(fields) != len(COLUMNS):
            raise FixtureError(f"expected {len(COLUMNS)} fields, "
                               f"found {len(fields)}")
        if fields[2] not in ("true", "false"):
            raise FixtureError(f"bad expected value {fields[2]!r}")
        for status in (fields[3], fields[4]):
            if status not in SOLVER_COLUMN_VALUES:
                raise FixtureError(f"bad solver status {status!r}")
        rows.append(tuple(fields))
    if header.get("rows") != str(len(rows)):
        raise FixtureError(
            f"header counts {header.get('rows')} rows, found {len(rows)}")
    return header, rows


# ----------------------------------------------------------------- parsing

def tokenize_s_expression(text):
    tokens = []
    position = 0
    while position < len(text):
        character = text[position]
        if character.isspace():
            position += 1
            continue
        if character in "()":
            tokens.append(character)
            position += 1
            continue
        start = position
        while position < len(text) and not text[position].isspace() \
                and text[position] not in "()":
            position += 1
        tokens.append(text[start:position])
    return tokens


def parse_real_literal(text):
    body = text
    if body.startswith("-"):
        body = body[1:]
    if "/" in body:
        whole, _, rest = body.partition("/")
        if not whole.isdigit() or not rest.isdigit():
            return None
        value = Fraction(int(whole), int(rest))
    elif "." in body:
        whole, _, frac = body.partition(".")
        if not (whole.isdigit() or whole == "") or not frac.isdigit():
            return None
        value = Fraction(int(whole or 0) * 10 ** len(frac) + int(frac),
                         10 ** len(frac))
    elif body.isdigit():
        value = Fraction(int(body))
    else:
        return None
    return -value if text.startswith("-") else value


OPERATORS = frozenset(
    ("-", "+", "*", "/", "<", "<=", ">", ">=", "=", "distinct", "ite",
     "not", "and", "or", "xor", "=>"))


def parse_formula(text):
    """Formula text into the term AST; raises FixtureError when malformed."""
    tokens = tokenize_s_expression(text)
    position = 0

    def take():
        nonlocal position
        if position >= len(tokens):
            raise FixtureError("unbalanced formula")
        token = tokens[position]
        position += 1
        return token

    def peek():
        if position >= len(tokens):
            return ")"
        return tokens[position]

    def leaf(token):
        if token == "true":
            return bval(True)
        if token == "false":
            return bval(False)
        if token in MEMBER_NAMES:
            return ("mem", "U0" if token == "a" else "U1")
        if token in CONSTANTS:
            return const(token)
        value = parse_real_literal(token)
        if value is not None:
            return num(value)
        raise FixtureError(f"unknown atom {token}")

    def expr():
        token = take()
        if token != "(":
            return leaf(token)
        operator = take()
        if operator == "(":
            raise FixtureError("nested open paren")
        if operator not in OPERATORS and operator not in FUNCTIONS:
            raise FixtureError(f"unknown operator {operator}")
        args = []
        while peek() != ")":
            args.append(expr())
        take()
        if not args:
            raise FixtureError(f"{operator} takes arguments")
        return (operator, args)

    term = expr()
    if position != len(tokens):
        raise FixtureError("trailing tokens in formula")
    return term


def parse_model(text, row):
    values = []

    def value_index(index_text):
        try:
            index = int(index_text)
        except ValueError:
            raise FixtureError(f"bad value index {index_text!r}")
        if index >= len(values):
            raise FixtureError(f"value index {index} out of range")
        return index

    def value_at(index_text):
        return values[value_index(index_text)]

    for token in text.split(";"):
        if not token:
            continue
        if token.startswith("V"):
            index_text, _, value_text = token[1:].partition("=")
            index = int(index_text)
            if index != len(values):
                raise FixtureError(f"value index {index} out of order")
            if value_text in ("true", "false"):
                values.append(value_text == "true")
            elif value_text in MEMBERS:
                values.append(value_text)
            else:
                value = parse_real_literal(value_text)
                if value is None:
                    raise FixtureError(f"bad value {value_text!r}")
                values.append(value)
        elif token.startswith("C"):
            name, _, index_text = token[1:].partition("=")
            if name not in CONSTANTS and name not in MEMBER_NAMES:
                raise FixtureError(f"unknown constant {name!r}")
            row.constants[name] = value_at(index_text)
        elif token.startswith("F"):
            signature, _, result_text = token[1:].partition("->")
            name, _, arguments_text = signature.partition(":")
            if name not in FUNCTIONS:
                raise FixtureError(f"unknown function {name!r}")
            arguments = [value_at(part) for part in arguments_text.split(",")]
            if len(arguments) != FUNCTIONS[name]:
                raise FixtureError(
                    f"row for {name} has {len(arguments)} arguments")
            row.func_rows[name][tuple(arguments)] = value_at(result_text)
        elif token.startswith("D"):
            name, _, index_text = token[1:].partition("=")
            if name not in FUNCTIONS:
                raise FixtureError(f"unknown function {name!r}")
            row.func_defaults[name] = value_at(index_text)
        elif token.startswith("Z"):
            body = token[1:]
            if body.startswith("*="):
                row.zero_default = value_at(body[2:])
                row.zero_used = True
            else:
                numerator_text, _, result_text = body.partition("->")
                row.zero_used = True
                row.zero_rows[value_at(numerator_text)] = \
                    value_at(result_text)
        else:
            raise FixtureError(f"bad model token {token!r}")


# -------------------------------------------------------------- the confirm

def zero_sites(term, model):
    """Yield each numerator value at a division-by-zero site in the term."""
    if is_leaf(term):
        return
    if term[0] == "/" and evaluate(term[1][1], model) == 0:
        yield evaluate(term[1][0], model)
    for argument in term[1]:
        yield from zero_sites(argument, model)


def script_for(row):
    formula = emit(row.formula)
    lines = [
        "(set-logic ALL)",
        "(declare-sort U 0)",
        "(declare-const a U)",
        "(declare-const b U)",
        "(assert (distinct a b))",
        "(declare-const cx Real)",
        "(declare-const cy Real)",
        "(declare-const cz Real)",
        "(declare-const cb Bool)",
        "(declare-const cg U)",
    ]
    f_body = literal(row.func_defaults["f"])
    for (px, py), result in row.func_rows["f"].items():
        f_body = (f"(ite (and (= x {literal(px)}) (= y {literal(py)})) "
                  f"{literal(result)} {f_body})")
    lines.append(f"(define-fun f ((x Real) (y Real)) Real {f_body})")
    g_body = member_text(row.func_defaults["g"])
    for (px,), result in row.func_rows["g"].items():
        g_body = f"(ite (= x {literal(px)}) {member_text(result)} {g_body})"
    lines.append(f"(define-fun g ((x Real)) U {g_body})")
    lines.append(f"(assert (= cx {literal(row.constants['cx'])}))")
    lines.append(f"(assert (= cy {literal(row.constants['cy'])}))")
    lines.append(f"(assert (= cz {literal(row.constants['cz'])}))")
    lines.append("(assert cb)" if row.constants["cb"]
                 else "(assert (not cb))")
    lines.append(f"(assert (= cg {member_text(row.constants['cg'])}))")
    if row.zero_used:
        model = row.model_for_eval()
        for numerator in zero_sites(row.formula, model):
            result = row.zero_rows.get(numerator, row.zero_default)
            lines.append(
                f"(assert (= (/ {literal(numerator)} 0.0) "
                f"{literal(result)}))")
    lines += [
        "(push 1)",
        f"(assert {formula})",
        "(check-sat)",
        "(pop 1)",
        "(push 1)",
        f"(assert (not {formula}))",
        "(check-sat)",
        "(pop 1)",
        "(exit)",
    ]
    return "\n".join(lines) + "\n"


def _run_solver(binary, args, script_path, out_path, err_path):
    with open(out_path, "w") as out, open(err_path, "w") as err:
        subprocess.run(
            [str(binary)] + args + [str(script_path)],
            stdout=out, stderr=err, stdin=subprocess.DEVNULL,
            timeout=SOLVER_TIMEOUT_SECONDS,
            preexec_fn=lambda: resource.setrlimit(
                resource.RLIMIT_AS,
                (SOLVER_VMEM_KIB * 1024, SOLVER_VMEM_KIB * 1024)))


def solver_version(binary, version_args):
    try:
        proc = subprocess.run(
            [str(binary)] + version_args,
            stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
            stdin=subprocess.DEVNULL, timeout=30)
    except (OSError, subprocess.TimeoutExpired):
        return "unconfirmed"
    output = proc.stdout.decode("utf-8", "replace").splitlines()
    return output[0].strip() if output else "unconfirmed"


def confirm_solver(solver, rows, log_dir, binary):
    """Run every row through one solver; map row index to a status."""
    log_dir = Path(log_dir)
    statuses = {}
    for index, (formula, model, expected, _c5, _z3) in enumerate(rows):
        row = Row()
        try:
            row.formula = parse_formula(formula)
            parse_model(model, row)
        except FixtureError:
            statuses[index] = "unverified"
            continue
        script_path = log_dir / f"row{index}.smt2"
        script_path.write_text(script_for(row))
        out_path = log_dir / f"row{index}.{solver}.out"
        err_path = log_dir / f"row{index}.{solver}.err"
        try:
            _run_solver(binary, SOLVERS[solver]["flags"],
                        script_path, out_path, err_path)
        except (OSError, subprocess.TimeoutExpired):
            statuses[index] = "unverified"
            continue
        output = out_path.read_text().split()
        want = ["sat", "unsat"] if expected == "true" else ["unsat", "sat"]
        if output == want:
            statuses[index] = "ok"
        elif output and set(output) <= {"sat", "unsat"}:
            statuses[index] = "disagree"
        else:
            statuses[index] = "unverified"
    return statuses


def confirm(fixture_path, solvers, log_dir, binaries):
    fixture_path = Path(fixture_path)
    text = fixture_path.read_text()
    _header, rows = parse_fixture(text)
    meta = {}
    updated = {}
    for solver in solvers:
        binary = binaries.get(solver)
        if binary is None:
            print(f"missing binary for {solver}; its rows stay as they are")
            continue
        meta[f"{solver}_sha256"] = binary_sha256(binary)
        meta[f"{solver}_version"] = solver_version(
            binary, SOLVERS[solver]["version_args"])
        statuses = confirm_solver(solver, rows, log_dir, binary)
        for index, status in statuses.items():
            column = 3 if solver == "cvc5" else 4
            old = rows[index][column]
            if old and old != status:
                print(f"row {index}: {solver} status {old} -> {status}")
            updated[(index, solver)] = status
    out_lines = header_lines(meta, len(rows))
    out_lines.append("\t".join(COLUMNS))
    for index, (formula, model, expected, c5, z3) in enumerate(rows):
        c5 = updated.get((index, "cvc5"), c5)
        z3 = updated.get((index, "z3"), z3)
        out_lines.append(f"{formula}\t{model}\t{expected}\t{c5}\t{z3}")
    fixture_path.write_text("\n".join(out_lines) + "\n")
    disagree = sum(
        1 for (_index, _solver), status in updated.items()
        if status == "disagree")
    return 1 if disagree else 0


# -------------------------------------------------------------------- check

def check(fixture_path):
    """Offline: recompute every expected value; compare with the fixture."""
    fixture_path = Path(fixture_path)
    text = fixture_path.read_text()
    header, rows = parse_fixture(text)
    problems = []
    for number, (formula, model, expected, _c5, _z3) in enumerate(rows):
        row = Row()
        try:
            row.formula = parse_formula(formula)
            parse_model(model, row)
        except FixtureError as error:
            problems.append(f"row {number}: malformed ({error})")
            continue
        value = evaluate(row.formula, row.model_for_eval())
        if not isinstance(value, bool):
            problems.append(f"row {number}: value {value!r} is not Boolean")
            continue
        if expected != expected_text(value):
            problems.append(
                f"row {number}: expected {expected_text(value)}, "
                f"fixture {expected}")
    if "tool_sha256" in header and header["tool_sha256"] != tool_sha256():
        problems.append("tool_sha256 header does not match the current tool")
    return problems


# --------------------------------------------------------------------- main

def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="mode", required=True)
    for mode in ("generate", "confirm", "check"):
        p = sub.add_parser(mode)
        p.add_argument("--fixture", default=str(DEFAULT_FIXTURE))
        if mode in ("generate", "confirm"):
            p.add_argument("--cvc5", default=None,
                           help="cvc5 binary path (default: $AXIOM_BENCH_CVC5)")
            p.add_argument("--z3", default=None,
                           help="Z3 binary path (default: $AXIOM_BENCH_Z3)")
        if mode == "confirm":
            p.add_argument("--solvers", default="cvc5,z3",
                           help="comma list: cvc5,z3,both")
            p.add_argument("--log-dir", default=None,
                           help="directory for solver scripts and outputs "
                                "(default: a fresh temp dir)")
    args = parser.parse_args(argv)
    if args.mode == "generate":
        binaries = {s: resolve_binary(s, vars(args)) for s in SOLVERS}
        meta = {f"{s}_sha256": binary_sha256(binaries[s]) for s in SOLVERS}
        count = generate(args.fixture, meta)
        print(f"wrote {args.fixture} ({count} rows)")
        return 0
    if args.mode == "check":
        try:
            problems = check(args.fixture)
        except FixtureError as error:
            print(f"malformed: {error}")
            return 1
        if problems:
            for problem in problems:
                print(f"mismatch: {problem}")
            return 1
        rows = parse_fixture(Path(args.fixture).read_text())[1]
        print(f"ok: {len(rows)} rows recomputed and matched")
        return 0
    solvers = ["cvc5", "z3"] if args.solvers == "both" \
        else [s for s in args.solvers.split(",") if s]
    if any(s not in SOLVERS for s in solvers):
        print("unknown solver in --solvers")
        return 2
    log_dir = args.log_dir or tempfile.mkdtemp(prefix="realref-")
    Path(log_dir).mkdir(parents=True, exist_ok=True)
    binaries = {s: resolve_binary(s, vars(args)) for s in SOLVERS}
    try:
        exit_code = confirm(args.fixture, solvers, log_dir, binaries)
    except FixtureError as error:
        print(f"malformed: {error}")
        return 1
    print(f"log dir: {log_dir}")
    return exit_code


if __name__ == "__main__":
    sys.exit(main())
