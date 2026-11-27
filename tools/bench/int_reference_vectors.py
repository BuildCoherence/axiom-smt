#!/usr/bin/env python3
"""Reference vectors for the exact Integer evaluator.

Every row is an SMT-LIB formula over a fixed signature, a model (a value for
every symbol, finitely many interpretation rows plus a default for the one
function, and the interpretations of integer div and mod by zero), and an
expected truth value computed by the plain-Python evaluator in this file,
independent of the Rust crate.  Two reference solvers (cvc5 and Z3) confirm
each row through a ground query with the model asserted.

Signature: constants ix, iy, iz : Int; rx : Real; cb : Bool; h : Int ->
Int.  Integer div and mod are Euclidean: for nonzero n, m = n*q + r with
0 <= r < |n|; by zero they are total, taking their value from the
interpretation (row by numerator value, default otherwise).  A real
division by zero never occurs in this table.

Commands:
    python3 tools/bench/int_reference_vectors.py generate
    python3 tools/bench/int_reference_vectors.py confirm
    python3 tools/bench/int_reference_vectors.py check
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
DEFAULT_FIXTURE = HERE.parent.parent / "crates/axiom-smt/tests" / "fixtures" / "int" / "vectors.tsv"
SEED = 0x7C3A55
CORPUS_SIZE = 2000
KIND_TARGET = 100
ZERO_TARGET = 120
MIXED_TARGET = 120

INT_VALUES = (-2, -1, 0, 1, 2, 3)
REAL_VALUES = (
    Fraction(-1, 2),
    Fraction(0),
    Fraction(1, 2),
    Fraction(1),
    Fraction(3, 2),
)

CONSTANTS = ("ix", "iy", "iz", "rx", "cb")
INT_CONSTANTS = ("ix", "iy", "iz")
REAL_CONSTANTS = ("rx",)
FUNCTIONS = {"h": 1}
KINDS = (
    "intdiv", "intmod", "intabs", "toreal", "toint", "isint", "minus",
    "add", "mul", "lt", "le", "gt", "ge", "eq", "distinct", "ite", "not",
    "and", "or", "h",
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
SOLVER_TIMEOUT_SECONDS = 60
SOLVER_VMEM_KIB = 16000000

SOLVER_COLUMN_VALUES = {"", "ok", "disagree", "unverified"}
COLUMNS = ("formula", "model", "expected", "cvc5", "z3")
SEMANTICS_NOTE = (
    "SMT-LIB Ints and Reals_Ints, exact integers and rationals; integer "
    "div and mod are Euclidean (m = n*q + r, 0 <= r < |n|) and total by "
    "zero, taking their value from the exceptional interpretation (row "
    "by numerator value, default otherwise); the function h takes its "
    "value from interpretation rows keyed by argument value, default "
    "otherwise; to_real is the same value, to_int is the floor, is_int "
    "is true exactly on integral values; = and distinct are n-ary over "
    "one sort; comparisons chain left to right; = over one sort is "
    "homogeneous, so a mixed comparison must pass through to_real; "
    "evaluator is evaluate() in tools/bench/int_reference_vectors.py")


def digest_file(path):
    sha = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            sha.update(chunk)
    return sha.hexdigest()


def tool_sha256():
    return digest_file(HERE / "int_reference_vectors.py")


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


def value_text(value):
    """Model-column rendering: integers bare, reals with a point or bar,
    booleans by name. The Rust reader disambiguates on '.' and '/'."""
    if isinstance(value, bool):
        return "true" if value else "false"
    if isinstance(value, int):
        return str(value)
    if value.denominator == 1:
        return f"{value.numerator}.0"
    return f"{value.numerator}/{value.denominator}"


# ------------------------------------------------------------- term building

def const(name):
    return ("const", name)


def num(value):
    """An integer literal."""
    return ("num", value)


def rnum(value):
    """A real literal."""
    return ("rnum", Fraction(value))


def bval(truth):
    return ("bool", truth)


def build(op, *args):
    return (op, list(args))


def is_leaf(term):
    return not isinstance(term, tuple) or term[0] in ("const", "num", "rnum",
                                                      "bool")


# ------------------------------------------------------------- the evaluator

def _coerce(value):
    """Canonical exact form: integers stay integers, rationals to
    lowest-terms Fraction."""
    if isinstance(value, bool):
        return value
    if isinstance(value, int):
        return value
    return Fraction(value)


def euc_div(m, n):
    """Euclidean quotient and remainder: 0 <= r < |n|, m = n*q + r.
    Python's divmod floors, so the remainder carries the divisor's sign;
    for a negative divisor one step brings it into 0 <= r < |n|."""
    q, r = divmod(m, n)
    if r < 0:
        r += abs(n)
        q += 1
    return q, r


def evaluate(term, model):
    """Exact value of a term under a model.

    model is (constants, func_rows, func_defaults, div_zero_rows,
    div_zero_default, mod_zero_rows, mod_zero_default); a function call or
    an integer div/mod by zero is looked up by argument value.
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
            return -_coerce(args[0])
        result = _coerce(args[0])
        for value in args[1:]:
            result -= _coerce(value)
        return result
    if op == "+":
        return sum((_coerce(a) for a in args), _coerce(args[0]) * 0)
    if op == "*":
        result = _coerce(args[0]) * 1
        for value in args[1:]:
            result *= _coerce(value)
        return result
    if op == "/":
        numerator, denominator = args[0], args[1]
        if denominator == 0:
            raise ValueError("a real division by zero is outside this table")
        return Fraction(numerator) / Fraction(denominator)
    if op == "div":
        m, n = _coerce(args[0]), _coerce(args[1])
        if n == 0:
            if m in model[3]:
                return model[3][m]
            return model[4]
        q, _r = euc_div(m, n)
        return q
    if op == "mod":
        m, n = _coerce(args[0]), _coerce(args[1])
        if n == 0:
            if m in model[5]:
                return model[5][m]
            return model[6]
        _q, r = euc_div(m, n)
        return r
    if op == "abs":
        return abs(_coerce(args[0]))
    if op == "to_real":
        return Fraction(_coerce(args[0]))
    if op == "to_int":
        return _coerce(args[0]).__floor__()
    if op == "is_int":
        value = _coerce(args[0])
        return value.denominator == 1
    if op in ("<", "<=", ">", ">="):
        pairs = {
            "<": lambda x, y: x < y,
            "<=": lambda x, y: x <= y,
            ">": lambda x, y: x > y,
            ">=": lambda x, y: x >= y,
        }[op]
        args = [_coerce(a) for a in args]
        return all(pairs(args[i], args[i + 1]) for i in range(len(args) - 1))
    if op == "=":
        args = [_coerce(a) for a in args]
        return all(value == args[0] for value in args[1:])
    if op == "distinct":
        return len(set(map(repr, map(_coerce, args)))) == len(args)
    if op == "ite":
        return args[1] if args[0] else args[2]
    if op == "not":
        return not args[0]
    if op == "and":
        return all(args)
    if op == "or":
        return any(args)
    if op in FUNCTIONS:
        rows = model[1][op]
        default = model[2][op]
        if tuple(_coerce(a) for a in args) in rows:
            return rows[tuple(_coerce(a) for a in args)]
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
        self.div_zero_rows = {}
        self.div_zero_default = None
        self.mod_zero_rows = {}
        self.mod_zero_default = None
        self.zero_used = False

    def model_for_eval(self):
        return (
            self.constants,
            self.func_rows,
            self.func_defaults,
            self.div_zero_rows,
            self.div_zero_default,
            self.mod_zero_rows,
            self.mod_zero_default,
        )

    def model_text(self):
        values = []
        index = {}

        def value_index(value):
            key = repr(_coerce(value))
            if key not in index:
                index[key] = len(values)
                values.append(value)
            return index[key]

        # First pass: register every value in deterministic order.
        for name in CONSTANTS:
            value_index(self.constants[name])
        for name in FUNCTIONS:
            for arguments, result in self.func_rows[name].items():
                for argument in arguments:
                    value_index(argument)
                value_index(result)
            value_index(self.func_defaults[name])
        if self.zero_used:
            for numerator, result in self.div_zero_rows.items():
                value_index(numerator)
                value_index(result)
            value_index(self.div_zero_default)
            for numerator, result in self.mod_zero_rows.items():
                value_index(numerator)
                value_index(result)
            value_index(self.mod_zero_default)

        tokens = [f"V{value_index(value)}={value_text(value)}"
                  for value in values]
        for name in CONSTANTS:
            tokens.append(f"C{name}={value_index(self.constants[name])}")
        for name in FUNCTIONS:
            for arguments, result in self.func_rows[name].items():
                tail = ",".join(str(value_index(a)) for a in arguments)
                tokens.append(f"F{name}:{tail}->{value_index(result)}")
            tokens.append(f"D{name}={value_index(self.func_defaults[name])}")
        if self.zero_used:
            for numerator, result in self.div_zero_rows.items():
                tokens.append(f"Zd{value_index(numerator)}->"
                              f"{value_index(result)}")
            tokens.append(f"Zd*={value_index(self.div_zero_default)}")
            for numerator, result in self.mod_zero_rows.items():
                tokens.append(f"Zm{value_index(numerator)}->"
                              f"{value_index(result)}")
            tokens.append(f"Zm*={value_index(self.mod_zero_default)}")
        return ";".join(tokens)


def fresh_row():
    row = Row()
    row.constants["cb"] = True
    for name in INT_CONSTANTS:
        row.constants[name] = INT_VALUES[0]
    row.constants["rx"] = REAL_VALUES[0]
    row.func_defaults["h"] = INT_VALUES[0]
    row.div_zero_default = INT_VALUES[0]
    row.mod_zero_default = INT_VALUES[0]
    return row


# ---------------------------------------------------------------- generation

def simple_int(rng, row):
    """A leaf int: a numeral or one of the int constants."""
    value = rng.choice(INT_VALUES)
    if rng.random() < 0.4:
        name = rng.choice(INT_CONSTANTS)
        row.constants[name] = value
        return const(name)
    return num(value)


def simple_real(rng, row):
    """A leaf real: a numeral or the real constant."""
    value = rng.choice(REAL_VALUES)
    if rng.random() < 0.4:
        row.constants["rx"] = value
        return const("rx")
    return rnum(value)


def nonzero_real(rng, row):
    """A non-zero real denominator.  A denominator must be a literal, not
    a constant: a constant's value is resolved at evaluation time, and a
    later leaf could overwrite it to zero."""
    value = rng.choice([v for v in REAL_VALUES if v != 0])
    return rnum(value)


def leaf_value(row, term):
    """The value of a simple leaf."""
    if term[0] in ("num", "rnum", "bool"):
        return term[1]
    return row.constants[term[1]]


def gen_int(rng, row, depth):
    if depth == 0 or rng.random() < 0.35:
        return simple_int(rng, row)
    choice = rng.random()
    if choice < 0.10:
        return build("-", simple_int(rng, row))
    if choice < 0.22:
        count = rng.randint(2, 3)
        return build("+", *[simple_int(rng, row) for _ in range(count)])
    if choice < 0.34:
        count = rng.randint(2, 3)
        return build("*", *[simple_int(rng, row) for _ in range(count)])
    if choice < 0.48:
        return build("div", simple_int(rng, row), simple_int(rng, row))
    if choice < 0.60:
        return build("mod", simple_int(rng, row), simple_int(rng, row))
    if choice < 0.70:
        return build("abs", simple_int(rng, row))
    value = rng.choice(INT_VALUES + (4, -3))
    if (value,) not in row.func_rows["h"] and rng.random() < 0.5:
        row.func_rows["h"][(value,)] = rng.choice(INT_VALUES)
    return build("h", num(value))


def int_operand(rng, row, depth):
    return gen_int(rng, row, depth - 1)


def mixed_real_operand(rng, row, depth):
    """A real operand that passes through to_real at least sometimes."""
    if rng.random() < 0.5:
        core = build("to_real", simple_int(rng, row))
        choice = rng.random()
        if choice < 0.3:
            return build("+", core, nonzero_real(rng, row))
        if choice < 0.5:
            return build("-", core)
        if choice < 0.7:
            return build("/", core, nonzero_real(rng, row))
        return core
    return gen_real_operand(rng, row, depth)


def gen_real_operand(rng, row, depth):
    if depth == 0 or rng.random() < 0.4:
        return simple_real(rng, row)
    choice = rng.random()
    if choice < 0.25:
        return build("-", simple_real(rng, row))
    if choice < 0.5:
        count = rng.randint(2, 3)
        return build("+",
                     *[simple_real(rng, row) for _ in range(count)])
    if choice < 0.75:
        return build("/", simple_real(rng, row), nonzero_real(rng, row))
    return build("to_int", simple_real(rng, row)) and gen_real_operand(
        rng, row, depth - 1)


def gen_comparison(rng, row, depth, op):
    """A comparison; mixed through to_real when the roll says so."""
    count = rng.choice((2, 3)) if depth > 1 else 2
    if rng.random() < 0.4:
        args = [mixed_real_operand(rng, row, depth) for _ in range(count)]
    else:
        args = [int_operand(rng, row, depth) for _ in range(count)]
    return build(op, *args)


def gen_bool(rng, row, depth, focus):
    if depth == 0 or rng.random() < 0.2:
        if row.constants["cb"] is None:
            row.constants["cb"] = rng.choice((True, False))
        return const("cb")
    if focus in ("<", "<=", ">", ">=", "=", "distinct", "ite", "not",
                 "and", "or", "isint"):
        op = focus
    else:
        op = rng.choice(("<", "<=", ">", ">=", "=", "distinct", "ite",
                         "not", "and", "or", "isint"))
    if op in ("<", "<=", ">", ">="):
        return gen_comparison(rng, row, depth, op)
    if op in ("=", "distinct"):
        count = rng.choice((2, 3))
        if rng.random() < 0.35:
            args = [mixed_real_operand(rng, row, depth) for _ in range(count)]
        else:
            args = [int_operand(rng, row, depth) for _ in range(count)]
        return build(op, *args)
    if op == "ite":
        condition = bval(rng.choice((True, False)))
        roll = rng.random()
        if roll < 0.4:
            branches = [int_operand(rng, row, depth),
                        int_operand(rng, row, depth)]
            ite = build("ite", condition, *branches)
            return build("=", ite, simple_int(rng, row))
        if roll < 0.75:
            branches = [mixed_real_operand(rng, row, depth),
                        mixed_real_operand(rng, row, depth)]
            ite = build("ite", condition, *branches)
            return build("=", ite, simple_real(rng, row))
        branches = [bval(rng.choice((True, False))),
                    bval(rng.choice((True, False)))]
        return build("ite", condition, *branches)
    if op == "isint":
        argument = mixed_real_operand(rng, row, depth)
        if rng.random() < 0.5:
            return build("is_int", argument)
        return build("not", build("is_int", argument))
    if op == "not":
        return build("not", gen_bool(rng, row, max(depth - 1, 0), ""))
    count = rng.choice((2, 3))
    return build(op, *[gen_bool(rng, row, max(depth - 1, 0), "")
                       for _ in range(count)])


def kinds_of(term):
    """Every item-two kind present in the term."""
    mapping = {
        "-": "minus",
        "+": "add",
        "*": "mul",
        "div": "intdiv",
        "mod": "intmod",
        "abs": "intabs",
        "to_real": "toreal",
        "to_int": "toint",
        "is_int": "isint",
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
        "h": "h",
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
    "intdiv": "div",
    "intmod": "mod",
    "intabs": "abs",
    "toreal": "to_real",
    "toint": "to_int",
    "isint": "is_int",
    "minus": "-",
    "add": "+",
    "mul": "*",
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
    "h": "h",
}


def focus_term(rng, row, op, depth):
    """A term guaranteed to contain the focus operator."""
    if op == "div":
        return build("div", simple_int(rng, row), simple_int(rng, row))
    if op == "mod":
        return build("mod", simple_int(rng, row), simple_int(rng, row))
    if op == "abs":
        return build("abs", simple_int(rng, row))
    if op == "to_real":
        return build("to_real", simple_int(rng, row))
    if op == "to_int":
        return build("to_int", simple_real(rng, row))
    if op == "is_int":
        return build("is_int", mixed_real_operand(rng, row, depth))
    if op in ("-", "+", "*"):
        count = rng.randint(2, 3)
        return build(op, *[simple_int(rng, row) for _ in range(count)])
    if op in ("<", "<=", ">", ">="):
        return gen_comparison(rng, row, depth, op)
    if op in ("=", "distinct"):
        count = rng.choice((2, 3))
        if rng.random() < 0.4:
            args = [mixed_real_operand(rng, row, depth)
                    for _ in range(count)]
        else:
            args = [int_operand(rng, row, depth) for _ in range(count)]
        return build(op, *args)
    if op in ("ite", "not", "and", "or"):
        return gen_bool(rng, row, depth, op)
    value = rng.choice(INT_VALUES + (4, -3))
    row.func_rows["h"][(value,)] = rng.choice(INT_VALUES)
    return build("h", num(value))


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
    for name in INT_CONSTANTS:
        row.constants[name] = rng.choice(INT_VALUES)
    row.constants["rx"] = rng.choice(REAL_VALUES)
    row.func_defaults["h"] = rng.choice(INT_VALUES)
    row.div_zero_default = rng.choice(INT_VALUES)
    row.mod_zero_default = rng.choice(INT_VALUES)

    depth = rng.randint(2, 4)
    op = K2OP[focus]
    if op == "to_real":
        core = focus_term(rng, row, op, depth)
        term = build(rng.choice(("<", "<=", ">", ">=", "=")),
                     core, simple_real(rng, row))
    elif op == "to_int":
        core = focus_term(rng, row, op, depth)
        term = build(rng.choice(("<", "<=", ">", ">=", "=")),
                     core, simple_int(rng, row))
    elif op == "is_int":
        core = focus_term(rng, row, op, depth)
        term = build("=", core, bval(rng.choice((True, False))))
    elif op in ("div", "mod", "abs", "-", "+", "*", "h"):
        core = focus_term(rng, row, op, depth)
        if rng.random() < 0.5:
            term = build(rng.choice(("<", "<=", ">", ">=", "=")),
                         core, int_operand(rng, row, depth))
        else:
            term = build(rng.choice(("<", "<=", ">", ">=", "=")),
                         int_operand(rng, row, depth), core)
    else:
        term = gen_bool(rng, row, depth, op)
    if flip:
        term = build("not", term)
    if zero_focus:
        row.zero_used = True
        zero_op = rng.choice(("div", "mod"))
        if zero_op == "div":
            numerator = simple_int(rng, row)
            value = leaf_value(row, numerator)
            result = rng.choice(INT_VALUES)
            if rng.random() < 0.6:
                row.div_zero_rows[value] = result
            else:
                row.div_zero_default = result
            taken = row.div_zero_rows.get(value, row.div_zero_default)
            zero_eq = build("=", build("div", numerator, num(0)), num(taken))
        else:
            numerator = simple_int(rng, row)
            value = leaf_value(row, numerator)
            result = rng.choice(INT_VALUES)
            if rng.random() < 0.6:
                row.mod_zero_rows[value] = result
            else:
                row.mod_zero_default = result
            taken = row.mod_zero_rows.get(value, row.mod_zero_default)
            zero_eq = build("=", build("mod", numerator, num(0)), num(taken))
        term = build("and", zero_eq, term)
    row.formula = term
    return row


def mark_zero_sites(row):
    """An integer div or mod by zero reached by any site marks the zero
    interpretation."""
    model = row.model_for_eval()

    def walk(t):
        if is_leaf(t):
            return
        if t[0] in ("div", "mod") and evaluate(t[1][1], model) == 0:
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
    mixed_count = 0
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
        if "toreal" in kinds_of(row.formula):
            mixed_count += 1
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
    if mixed_count < MIXED_TARGET:
        raise AssertionError(f"mixed stratification short: {mixed_count}")
    return rows


def exhaustive_rows():
    """div and mod at every m and n in -7..7 (n = 0 through the
    interpretation), abs on -3..3, to_int and is_int at the seven small
    rationals, and every comparison mixing to_real of an int with a real."""
    rows = []
    m_values = range(-7, 8)
    div_result = 7
    mod_result = -3

    def add(term, div_rows=None, mod_rows=None):
        row = fresh_row()
        if div_rows is not None or mod_rows is not None:
            row.zero_used = True
            if div_rows is not None:
                row.div_zero_rows.update(div_rows)
            if mod_rows is not None:
                row.mod_zero_rows.update(mod_rows)
        row.formula = term
        rows.append((row, evaluate(term, row.model_for_eval())))

    for m in m_values:
        for n in m_values:
            if n != 0:
                q, r = euc_div(m, n)
                term = build("and",
                             build("=", build("div", num(m), num(n)),
                                   num(q)),
                             build("=", build("mod", num(m), num(n)),
                                   num(r)))
                add(term)
            else:
                term = build("and",
                             build("=", build("div", num(m), num(0)),
                                   num(div_result)),
                             build("=", build("mod", num(m), num(0)),
                                   num(mod_result)))
                add(term,
                    div_rows={m: div_result},
                    mod_rows={m: mod_result})
    for m in range(-3, 4):
        add(build("=", build("abs", num(m)), num(abs(m))))
    small = (Fraction(-5, 2), Fraction(-2), Fraction(-1, 2), Fraction(0),
             Fraction(1, 2), Fraction(2), Fraction(5, 2))
    for value in small:
        add(build("=", build("to_int", rnum(value)),
                 num(value.__floor__())))
        add(build("is_int", rnum(value)))
    for a in range(-2, 3):
        for b in (Fraction(-1), Fraction(0), Fraction(1)):
            add(build("=", build("to_real", num(a)), rnum(b)))
            add(build("<", build("to_real", num(a)), rnum(b)))
            add(build("<=", build("to_real", num(a)), rnum(b)))
            add(build(">", build("to_real", num(a)), rnum(b)))
            add(build(">=", build("to_real", num(a)), rnum(b)))
    return rows


def boundary_rows():
    rows = []

    def add(term):
        row = fresh_row()
        row.formula = term
        rows.append((row, evaluate(term, row.model_for_eval())))

    big_a = int("3" * 200)
    big_b = int("7" * 200)
    big_neg = -int("9" * 200)

    def divmod_pair(m, n):
        q, r = euc_div(m, n)
        add(build("=", build("div", num(m), num(n)), num(q)))
        add(build("=", build("mod", num(m), num(n)), num(r)))

    divmod_pair(big_a, big_b)
    divmod_pair(big_a, -3)
    divmod_pair(-big_a, -3)
    divmod_pair(big_a, big_neg)
    divmod_pair(-big_a, big_b)
    divmod_pair(big_b, -3)
    add(build("=", build("abs", num(-big_a)), num(big_a)))
    add(build("=", build("to_int", build("to_real", num(big_a))),
              num(big_a)))
    add(build("=", build("to_real", num(big_a)),
              rnum(Fraction(big_a))))
    add(build("<", build("to_real", num(-big_a)),
              build("to_real", num(big_a))))
    return rows


# --------------------------------------------------------------- emission

def emit(term):
    if is_leaf(term):
        tag = term[0]
        value = term[1]
        if tag == "const":
            return value
        if tag == "num":
            return str(value)
        if tag == "rnum":
            return literal(value)
        return "true" if value else "false"
    return f"({term[0]} " + " ".join(emit(a) for a in term[1]) + ")"


def expected_text(value):
    return "true" if value else "false"


def header_lines(meta, count):
    lines = [
        f"# {k}: {v}"
        for k, v in [
            ("format", "int-eval-vectors v1"),
            ("rows", str(count)),
            ("ints", " ".join(INT_CONSTANTS)),
            ("real", " ".join(REAL_CONSTANTS)),
            ("bool", "cb"),
            ("func", "h I -> I"),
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
        if not line.strip():
            continue
        if line.startswith("#"):
            key, _, value = line[2:].partition(":")
            if not key.strip() or not value:
                raise FixtureError(f"bad header line {line!r}")
            header[key.strip()] = value.strip()
            continue
        if not seen_columns:
            seen_columns = True
            if line != "\t".join(COLUMNS):
                raise FixtureError(f"bad column header {line!r}")
            continue
        fields = line.split("\t")
        if len(fields) != len(COLUMNS):
            raise FixtureError(f"bad field count in {line!r}")
        if fields[2] not in ("true", "false"):
            raise FixtureError(f"bad expected value {fields[2]!r}")
        for status in (fields[3], fields[4]):
            if status not in SOLVER_COLUMN_VALUES:
                raise FixtureError(f"bad solver status {status!r}")
        rows.append(tuple(fields))
    if not seen_columns:
        raise FixtureError("no data rows")
    if header.get("rows") != str(len(rows)):
        raise FixtureError(
            f"header counts {header.get('rows')}, found {len(rows)}")
    return header, rows


# ----------------------------------------------------------------- parsing

def tokenize_s_expression(text):
    tokens = []
    i = 0
    while i < len(text):
        c = text[i]
        if c.isspace():
            i += 1
        elif c == "(":
            tokens.append(("open", "("))
            i += 1
        elif c == ")":
            tokens.append(("close", ")"))
            i += 1
        else:
            j = i
            while j < len(text) and not text[j].isspace() and text[j] not in "()":
                j += 1
            tokens.append(("atom", text[i:j]))
            i = j
    return tokens


def parse_int_literal(text):
    if text.startswith("-"):
        body = text[1:]
        if not body or not body.isdigit():
            raise FixtureError(f"bad integer literal {text!r}")
        return -int(body)
    if not text.isdigit():
        raise FixtureError(f"bad integer literal {text!r}")
    return int(text)


def parse_real_literal(text):
    body = text
    negative = False
    if body.startswith("-"):
        negative = True
        body = body[1:]
    if "." in body:
        whole, _, tail = body.partition(".")
        if not whole.isdigit() or not tail.isdigit():
            raise FixtureError(f"bad real literal {text!r}")
        value = Fraction(int(whole + tail), 10 ** len(tail))
    elif "/" in body:
        left, _, right = body.partition("/")
        if not left.isdigit() or not right.isdigit():
            raise FixtureError(f"bad real literal {text!r}")
        value = Fraction(int(left), int(right))
    else:
        if not body.isdigit():
            raise FixtureError(f"bad real literal {text!r}")
        value = Fraction(int(body))
    return -value if negative else value


def parse_formula(text):
    """Formula text into the term AST; raises FixtureError when malformed."""
    tokens = tokenize_s_expression(text)
    position = 0

    def peek():
        return tokens[position] if position < len(tokens) else None

    def take():
        nonlocal position
        token = tokens[position]
        position += 1
        return token

    def parse_term():
        token = peek()
        if token is None:
            raise FixtureError("empty term")
        if token[0] == "open":
            take()
            operator = take()
            if operator[0] != "atom":
                raise FixtureError("empty application")
            args = []
            while True:
                next_token = peek()
                if next_token is None:
                    raise FixtureError("unbalanced term")
                if next_token[0] == "close":
                    take()
                    break
                args.append(parse_term())
            if not args:
                raise FixtureError(f"{operator[1]} takes arguments")
            return build(operator[1], *args)
        if token[0] == "atom":
            take()
            name = token[1]
            if name == "true":
                return bval(True)
            if name == "false":
                return bval(False)
            try:
                return num(parse_int_literal(name))
            except FixtureError:
                pass
            if "." in name or "/" in name:
                return rnum(parse_real_literal(name))
            if name in CONSTANTS or name in FUNCTIONS:
                return const(name)
            raise FixtureError(f"unknown atom {name!r}")
        if token[0] == "close":
            raise FixtureError("unexpected close")

    term = parse_term()
    if position != len(tokens):
        raise FixtureError("trailing tokens")
    return term


def parse_model(text, row):
    values = []
    index = {}

    def value_index(i):
        key = int(i)
        if key >= len(values):
            raise FixtureError(f"value index {key} out of range")
        return key

    def register(value):
        key = repr(_coerce(value))
        if key not in index:
            index[key] = len(values)
            values.append(value)
        return index[key]

    for token in text.split(";"):
        if not token:
            continue
        if token.startswith("V"):
            body = token[1:]
            if "=" not in body:
                raise FixtureError(f"bad value token {token!r}")
            key, value_text = body.split("=", 1)
            i = int(key)
            if i == len(values):
                values.append(parse_value(value_text))
            elif i < len(values):
                if repr(_coerce(values[i])) != repr(parse_value(value_text)):
                    raise FixtureError(f"conflicting value at {i}")
            else:
                raise FixtureError(f"out-of-order value index {i}")
        elif token.startswith("C"):
            name, value_text = token[1:].split("=", 1)
            if name not in CONSTANTS:
                raise FixtureError(f"unknown constant {name!r}")
            if row.constants[name] is not None:
                raise FixtureError(f"repeated constant {name!r}")
            row.constants[name] = values[value_index(value_text)]
        elif token.startswith("F"):
            signature, result_text = token[1:].split("->", 1)
            name, arguments_text = signature.split(":", 1)
            if name not in FUNCTIONS:
                raise FixtureError(f"unknown function {name!r}")
            if not arguments_text:
                raise FixtureError(f"empty argument list in {token!r}")
            arguments = tuple(values[value_index(a)]
                              for a in arguments_text.split(","))
            if row.func_rows[name].get(arguments) is not None:
                raise FixtureError(f"repeated function row {token!r}")
            row.func_rows[name][arguments] = values[value_index(result_text)]
        elif token.startswith("D"):
            name, value_text = token[1:].split("=", 1)
            if name not in FUNCTIONS:
                raise FixtureError(f"unknown function default {name!r}")
            if row.func_defaults[name] is not None:
                raise FixtureError(f"repeated default {name!r}")
            row.func_defaults[name] = values[value_index(value_text)]
        elif token.startswith("Zd"):
            body = token[2:]
            row.zero_used = True
            if body.startswith("*="):
                row.div_zero_default = values[value_index(body[2:])]
            else:
                argument_text, result_text = body.split("->", 1)
                numerator = values[value_index(argument_text)]
                if row.div_zero_rows.get(numerator) is not None:
                    raise FixtureError(f"repeated zero row {token!r}")
                row.div_zero_rows[numerator] = values[value_index(
                    result_text)]
        elif token.startswith("Zm"):
            body = token[2:]
            row.zero_used = True
            if body.startswith("*="):
                row.mod_zero_default = values[value_index(body[2:])]
            else:
                argument_text, result_text = body.split("->", 1)
                numerator = values[value_index(argument_text)]
                if row.mod_zero_rows.get(numerator) is not None:
                    raise FixtureError(f"repeated zero row {token!r}")
                row.mod_zero_rows[numerator] = values[value_index(
                    result_text)]
        else:
            raise FixtureError(f"bad model token {token!r}")
    if any(value is None for value in row.constants.values()):
        missing = [name for name in CONSTANTS if row.constants[name] is None]
        raise FixtureError(f"no value for {missing}")
    if row.func_defaults["h"] is None:
        raise FixtureError("no default for h")
    if row.zero_used and (row.div_zero_default is None
                          or row.mod_zero_default is None):
        raise FixtureError("zero interpretations need defaults")


def parse_value(text):
    if text == "true":
        return True
    if text == "false":
        return False
    if "." in text or "/" in text:
        return parse_real_literal(text)
    return parse_int_literal(text)


# -------------------------------------------------------------- the confirm

def zero_sites(term, model):
    """Yield (operator, numerator value) at each div/mod-by-zero site."""
    if is_leaf(term):
        return
    if term[0] in ("div", "mod") and evaluate(term[1][1], model) == 0:
        yield term[0], evaluate(term[1][0], model)
    for argument in term[1]:
        yield from zero_sites(argument, model)


def script_for(row):
    formula = emit(row.formula)
    lines = [
        "(set-logic ALL)",
        "(declare-const ix Int)",
        "(declare-const iy Int)",
        "(declare-const iz Int)",
        "(declare-const rx Real)",
        "(declare-const cb Bool)",
    ]
    h_body = str(row.func_defaults["h"])
    for (px,), result in row.func_rows["h"].items():
        h_body = f"(ite (= x {px}) {result} {h_body})"
    lines.append(f"(define-fun h ((x Int)) Int {h_body})")
    lines.append(f"(assert (= ix {row.constants['ix']}))")
    lines.append(f"(assert (= iy {row.constants['iy']}))")
    lines.append(f"(assert (= iz {row.constants['iz']}))")
    lines.append(f"(assert (= rx {literal(row.constants['rx'])}))")
    lines.append("(assert cb)" if row.constants["cb"]
                 else "(assert (not cb))")
    if row.zero_used:
        model = row.model_for_eval()
        seen = set()
        for operator, numerator in zero_sites(row.formula, model):
            key = (operator, numerator)
            if key in seen:
                continue
            seen.add(key)
            if operator == "div":
                result = row.div_zero_rows.get(numerator,
                                               row.div_zero_default)
            else:
                result = row.mod_zero_rows.get(numerator,
                                               row.mod_zero_default)
            lines.append(f"(assert (= ({operator} {numerator} 0) {result}))")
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
        except (FixtureError, ValueError):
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
        except (FixtureError, ValueError) as error:
            problems.append(f"row {number}: malformed ({error})")
            continue
        try:
            value = evaluate(row.formula, row.model_for_eval())
        except ValueError as error:
            problems.append(f"row {number}: malformed ({error})")
            continue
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
    log_dir = args.log_dir or tempfile.mkdtemp(prefix="intref-")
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

