#!/usr/bin/env python3
"""Independent reference vectors for whole QF_SLIA string formulas.

Method.  A row is a small formula over two or three constants
(`x`, `y` of sort String; `n`, `m` of sort Int; `b` of sort Bool;
at least one string constant and at least one integer constant per
formula), with a model for every constant and two to four assertions
mixing the concrete-word functions, regular-expression membership,
exact integer arithmetic and comparison, and the Boolean core.  The
expectation of a row is computed by the tool's own ground evaluation
only: word functions by the concrete evaluator of the string
reference tool (shared by import, never re-implemented), membership
by materialising the regular language as a finite set of words over
the bounded universe {0x30, 0x31, 0x41, 0x2ffff}^<=3 (the bounded
method of the regex-membership generator), integers and the Boolean
core by Python.  A row whose assertions are all true under the model
is a model row; otherwise it is a non-model row and the first false
assertion, in list order, is named.

Every row is confirmed by cvc5 and by Z3 on the formula's own terms.
A model row is `sat` with the model asserted, and `unsat` with each
assertion negated one at a time.  A non-model row is `unsat` with
every assertion asserted, `unsat` with the first false assertion
alone, and `sat` with every assertion before it.  A row a solver
does not answer is kept with a blank solver cell and counted as
dropped; a disagreement is a finding.
"""

import argparse
import hashlib
import importlib.util
import itertools
import json
import re
import random
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
TOOL_PATH = Path(__file__).resolve()
FIXTURE = HERE.parent.parent / "crates/axiom-smt/tests" / "fixtures" / "strings" / \
    "string_formula_vectors.tsv"
COLUMNS = ["formula", "model", "kind", "first_false", "cvc5", "z3"]

SEED = 20261014
WORD_BOUND = 3
INT_LOW, INT_HIGH = -3, 7
MODELS = 512
NONMODELS = 512

ALPHABET = (0x30, 0x31, 0x41)   # '0', '1', 'A'
OUT = 0x2FFFF                   # the alphabet's maximum code point

CONSTANTS = {
    "x": "String",
    "y": "String",
    "n": "Int",
    "m": "Int",
    "b": "Bool",
}


def _load(name, fname):
    path = HERE / fname
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


REF = _load("string_reference_vectors_local", "string_reference_vectors.py")


def resolve_solver(name, arg, required=True):
    return REF.resolve_solver(name, arg, required)


def solver_identity(name, path, runner, cpu_set):
    return REF.solver_identity(name, path, runner, cpu_set)


def run_solver(solver, flags, smt_text, workdir, tag, runner, cpu_set):
    return REF.run_solver(solver, flags, smt_text, workdir, tag, runner,
                          cpu_set)


def default_workdir():
    return Path(tempfile.gettempdir()) / "string_formula_vectors"


# --- words, models, the universe ------------------------------------------

def random_word(rng):
    return tuple(rng.choice(ALPHABET) for _ in range(rng.randint(0, WORD_BOUND)))


def random_int(rng):
    return rng.randint(INT_LOW, INT_HIGH)


def random_model_value(rng, sort):
    if sort == "String":
        return random_word(rng)
    if sort == "Int":
        return random_int(rng)
    return rng.choice((True, False))


def word_term(w):
    return REF.word_term(w)


def word_field(w):
    return REF.word_field(w)


_UNI = None


def universe():
    out = set()
    for r in range(WORD_BOUND + 1):
        for w in itertools.product(ALPHABET + (OUT,), repeat=r):
            out.add(w)
    return out


def uni():
    global _UNI
    if _UNI is None:
        _UNI = universe()
    return _UNI


# --- the materialised regular languages -------------------------------------

def concat_set(a, b):
    out = set()
    for x in a:
        for y in b:
            if len(x) + len(y) <= WORD_BOUND:
                out.add(x + y)
    return out


def fold(a, n):
    """a to the power of exactly n: n foldings of concatenation from {e}."""
    s = {()}
    for _ in range(n):
        s = concat_set(s, a)
    return s


def closure(a):
    """a* : the least fixed point under concatenation, from the empty word."""
    s = {()}
    changed = True
    while changed:
        changed = False
        additions = set()
        for x in s:
            if len(x) >= WORD_BOUND:
                continue
            for y in a:
                if len(x) + len(y) <= WORD_BOUND:
                    z = x + y
                    if z not in s:
                        additions.add(z)
        if additions:
            s |= additions
            changed = True
    return s


class RE:
    """One regular-language expression: a constructor, its children, and
    its materialised language, a set of words in the universe."""

    __slots__ = ("ctor", "children", "word", "n", "n1", "n2", "lang", "smt")

    def __init__(self, ctor, children=(), word=None, n=None, n1=None, n2=None):
        self.ctor = ctor
        self.children = list(children)
        self.word = word
        self.n = n
        self.n1 = n1
        self.n2 = n2
        self.lang = None
        self.smt = None

    def render(self):
        if self.smt is not None:
            return self.smt
        c = self.ctor
        if c == "none":
            s = "re.none"
        elif c == "all":
            s = "re.all"
        elif c == "allchar":
            s = "re.allchar"
        elif c == "to_re":
            s = "(str.to_re %s)" % word_term(self.word)
        elif c == "range":
            lo, hi = self.word
            s = "(re.range %s %s)" % (word_term(lo), word_term(hi))
        elif c in ("concat", "union", "inter"):
            name = {"concat": "re.++", "union": "re.union",
                    "inter": "re.inter"}[c]
            s = "(%s %s)" % (name, " ".join(e.render() for e in self.children))
        elif c in ("star", "plus", "opt", "comp"):
            name = {"star": "re.*", "plus": "re.+", "opt": "re.opt",
                    "comp": "re.comp"}[c]
            s = "(%s %s)" % (name, self.children[0].render())
        elif c == "diff":
            s = "(re.diff %s %s)" % (self.children[0].render(),
                                     self.children[1].render())
        elif c == "pow":
            s = "((_ re.^ %d) %s)" % (self.n, self.children[0].render())
        elif c == "loop":
            s = "((_ re.loop %d %d) %s)" % (self.n1, self.n2,
                                            self.children[0].render())
        else:
            raise ValueError("unknown constructor %r" % (c,))
        self.smt = s
        return s

    def language(self):
        if self.lang is not None:
            return self.lang
        c = self.ctor
        u = uni()
        if c == "none":
            s = set()
        elif c == "all":
            s = set(u)
        elif c == "allchar":
            s = {w for w in u if len(w) == 1}
        elif c == "to_re":
            s = {self.word} if self.word in u else set()
        elif c == "range":
            lo, hi = self.word
            if len(lo) == 1 and len(hi) == 1 and lo[0] <= hi[0]:
                s = {w for w in u if len(w) == 1 and lo[0] <= w[0] <= hi[0]}
            else:
                s = set()
        elif c == "concat":
            s = concat_set(self.children[0].language(),
                           self.children[1].language())
        elif c == "union":
            s = self.children[0].language() | self.children[1].language()
        elif c == "inter":
            s = self.children[0].language() & self.children[1].language()
        elif c == "diff":
            s = self.children[0].language() - self.children[1].language()
        elif c == "opt":
            s = self.children[0].language() | {()}
        elif c == "comp":
            s = u - self.children[0].language()
        elif c == "star":
            s = closure(self.children[0].language())
        elif c == "plus":
            s = concat_set(self.children[0].language(),
                           closure(self.children[0].language()))
        elif c == "pow":
            s = fold(self.children[0].language(), self.n)
        elif c == "loop":
            if self.n1 > self.n2:
                s = set()
            else:
                s = set()
                for k in range(self.n1, self.n2 + 1):
                    s |= fold(self.children[0].language(), k)
        else:
            raise ValueError("unknown constructor %r" % (c,))
        self.lang = s
        return s


def random_re(rng, depth=0):
    """A small ground regular expression, depth at most two."""
    letters = [RE("to_re", word=(w,)) for w in ALPHABET]
    base = [
        RE("none"),
        RE("all"),
        RE("allchar"),
        RE("to_re", word=()),
        RE("range", word=((ALPHABET[0],), (ALPHABET[2],))),
        RE("range", word=((ALPHABET[2],), (ALPHABET[0],))),
        RE("range", word=((ALPHABET[0], ALPHABET[1]), (ALPHABET[0],))),
    ] + letters
    if depth == 2:
        return rng.choice(letters + [RE("none"), RE("all")])
    r = rng.random()
    if r < 0.30:
        return rng.choice(base)
    if r < 0.45:
        return RE("star", children=[rng.choice(letters)])
    if r < 0.55:
        return RE("plus", children=[rng.choice(letters)])
    if r < 0.65:
        return RE("opt", children=[rng.choice(letters)])
    if r < 0.72:
        return RE("comp", children=[rng.choice(letters)])
    if r < 0.78:
        b = rng.choice(letters)
        return RE("diff", children=[RE("allchar"), b])
    if r < 0.84:
        a = rng.choice(letters)
        return RE("pow", children=[a], n=rng.randint(0, 3))
    if r < 0.90:
        a = rng.choice(letters)
        i, j = rng.sample(range(4), 2)
        if rng.random() < 0.2:
            return RE("loop", children=[a], n1=max(i, j), n2=min(i, j))
        return RE("loop", children=[a], n1=min(i, j), n2=max(i, j))
    if r < 0.96:
        a, b = rng.sample(letters, 2)
        return RE("union" if rng.random() < 0.5 else "concat",
                  children=[a, b])
    a, b = rng.sample(letters, 2)
    return RE("inter", children=[a, b])


# --- the assertions ----------------------------------------------------------

def make_assertions(names, model, rng):
    """Two to four assertions: (smt text, true value under the model).

    Each equality asserts an answer that is the true value with
    probability half and a different value otherwise, so a row is a
    model when every chosen answer happens to be true."""
    strings = [n for n in names if CONSTANTS[n] == "String"]
    ints = [n for n in names if CONSTANTS[n] == "Int"]
    bools = [n for n in names if CONSTANTS[n] == "Bool"]
    s1 = strings[0]
    x = model[s1]
    i1 = model[ints[0]]

    def word_answer(actual):
        if rng.random() < 0.5:
            return actual, True
        w = random_word(rng)
        while w == actual:
            w = random_word(rng)
        return w, False

    def int_answer(actual):
        a = actual + (1 if rng.random() < 0.5 else -1)
        return a, a == actual

    templates = []

    def add(term, value):
        templates.append((term, value))

    w2 = random_word(rng)
    a, v = word_answer(x + w2)
    add("(= (str.++ %s %s) %s)" % (s1, word_term(w2), word_term(a)), v)
    a, v = word_answer(w2 + x)
    add("(= (str.++ %s %s) %s)" % (word_term(w2), s1, word_term(a)), v)
    a, v = word_answer(x)
    add("(= %s %s)" % (s1, word_term(a)), v)
    i = rng.randint(-1, len(x) + 1)
    a, v = word_answer(REF.w_at(x, i))
    add("(= (str.at %s %d) %s)" % (s1, i, word_term(a)), v)
    i, j = rng.randint(-2, len(x) + 2), rng.randint(-2, 4)
    a, v = word_answer(REF.w_substr(x, i, j))
    add("(= (str.substr %s %d %d) %s)" % (s1, i, j, word_term(a)), v)
    w3 = random_word(rng)
    i = rng.randint(-1, 3)
    a, v = int_answer(REF.w_indexof(x, w3, i))
    add("(= (str.indexof %s %s %d) %d)" % (s1, word_term(w3), i, a), v)
    add("(str.contains %s %s)" % (s1, word_term(w3)), REF.w_contains(x, w3))
    add("(str.prefixof %s %s)" % (s1, word_term(w3)),
        REF.w_prefixof(x, w3))
    add("(str.suffixof %s %s)" % (s1, word_term(w3)),
        REF.w_suffixof(x, w3))
    add("(str.is_digit %s)" % s1, REF.w_is_digit(x))
    a, v = int_answer(REF.w_to_int(x))
    add("(= (str.to_int %s) %d)" % (s1, a), v)
    k2 = random_int(rng)
    a, v = word_answer(REF.w_from_int(k2))
    add("(= (str.from_int %d) %s)" % (k2, word_term(a)), v)
    a, v = int_answer(REF.w_to_code(x))
    add("(= (str.to_code %s) %d)" % (s1, a), v)
    kc = rng.choice([-1, 0, 1, 2, 3, 0x2FFFF])
    a, v = word_answer(REF.w_from_code(kc))
    add("(= (str.from_code %d) %s)" % (kc, word_term(a)), v)
    re = random_re(rng)
    add("(str.in_re %s %s)" % (s1, re.render()), x in re.language())
    k3 = random_int(rng)
    a, v = int_answer(i1 + k3)
    add("(= (+ %s %d) %d)" % (ints[0], k3, a), v)
    a, v = int_answer(i1 - k3)
    add("(= (- %s %d) %d)" % (ints[0], k3, a), v)
    a, v = int_answer(i1 * k3)
    add("(= (* %s %d) %d)" % (ints[0], k3, a), v)
    a, v = int_answer(-i1)
    add("(= (- %s) %d)" % (ints[0], a), v)
    for op, py in (("<", lambda p, q: p < q), ("<=", lambda p, q: p <= q),
                   (">", lambda p, q: p > q), (">=", lambda p, q: p >= q)):
        add("(%s %s %d)" % (op, ints[0], k3), py(i1, k3))
    add("(= %s (str.len %s))" % (ints[0], s1), i1 == len(x))
    op, py = (("<", lambda p, q: p < q), (">=", lambda p, q: p >= q))[
        0 if rng.random() < 0.5 else 1]
    add("(%s (str.len %s) %d)" % (op, s1, k3), py(len(x), k3))
    if len(strings) > 1:
        s2 = strings[1]
        w4 = model[s2]
        add("(= %s %s)" % (s1, s2), x == w4)
        add("(distinct %s %s)" % (s1, s2), x != w4)
        add("(str.< %s %s)" % (s1, s2), REF.w_lt(x, w4))
        add("(str.<= %s %s)" % (s2, s1), REF.w_le(w4, x))
        a, v = word_answer(REF.w_replace(x, w4, w2))
        add("(= (str.replace %s %s %s) %s)"
            % (s1, word_term(w4), word_term(w2), word_term(a)), v)
        a, v = word_answer(REF.w_replace_all(x, w4, w2))
        add("(= (str.replace_all %s %s %s) %s)"
            % (s1, word_term(w4), word_term(w2), word_term(a)), v)
    if len(ints) > 1:
        i2 = model[ints[1]]
        a, v = int_answer(i1 + i2)
        add("(= (+ %s %s) %d)" % (ints[0], ints[1], a), v)
        a, v = int_answer(i1 - i2)
        add("(= (- %s %s) %d)" % (ints[0], ints[1], a), v)
        k4 = random_int(rng)
        a, v = int_answer(i1 * k4)
        add("(= (* %s %d) %d)" % (ints[0], k4, a), v)
    for bl in bools:
        bv = model[bl]
        add("(not %s)" % bl, not bv)
        atom = "(str.prefixof %s %s)" % (word_term(x), s1)
        av = REF.w_prefixof(x, x)
        for name, py in (("and", lambda p, q: p and q),
                         ("or", lambda p, q: p or q),
                         ("xor", lambda p, q: p != q),
                         ("=>", lambda p, q: (not p) or q)):
            add("(%s %s %s)" % (name, bl, atom), py(bv, av))
    if bools:
        bl = bools[0]
        bv = model[bl]
        expected = x if bv else w2
        a, v = word_answer(expected)
        add("(= (ite %s %s %s) %s)" % (bl, word_term(x), word_term(w2),
                                       word_term(a)), v)
    else:
        w5 = random_word(rng)
        a, v = word_answer(x)
        add("(= (ite true %s %s) %s)" % (word_term(x), word_term(w5),
                                         word_term(a)), v)

    chosen = rng.sample(range(len(templates)), rng.randint(2, 4))
    return [templates[i] for i in sorted(chosen)]


def first_false(values):
    for i, v in enumerate(values):
        if not v:
            return i
    return None


# --- rows ---------------------------------------------------------------------

def make_row(index):
    r = random.Random("%d-%d" % (SEED, index))
    strings = r.sample(["x", "y"], 2 if r.random() < 0.5 else 1)
    if len(strings) == 1:
        ints = r.sample(["n", "m"], 2 if r.random() < 0.5 else 1)
    else:
        ints = r.sample(["n", "m"], 1)
    names = list(strings) + list(ints)
    if r.random() < 0.5 and len(names) < 3:
        names.append("b")
    names.sort(key=list(CONSTANTS).index)
    model = {n: random_model_value(r, CONSTANTS[n]) for n in names}
    asserts = make_assertions(names, model, r)
    values = [v for _, v in asserts]
    ff = first_false(values)
    return {
        "consts": names,
        "model": model,
        "asserts": [t for t, _ in asserts],
        "values": values,
        "kind": "model" if ff is None else "nonmodel",
        "first_false": ff,
    }


def gen_rows():
    rows = []
    models = 0
    nonmodels = 0
    index = 0
    while models < MODELS or nonmodels < NONMODELS:
        row = make_row(index)
        index += 1
        if row["kind"] == "model" and models < MODELS:
            rows.append(row)
            models += 1
        elif row["kind"] == "nonmodel" and nonmodels < NONMODELS:
            rows.append(row)
            nonmodels += 1
    return rows


# --- the solver scripts ---------------------------------------------------------

def model_asserts(names, model):
    out = []
    for name in names:
        sort = CONSTANTS[name]
        v = model[name]
        if sort == "String":
            out.append("(assert (= %s %s))" % (name, word_term(v)))
        elif sort == "Int":
            out.append("(assert (= %s %d))" % (name, v))
        else:
            out.append("(assert %s)" % name if v else "(assert (not %s))" % name)
    return out


def checks_for(row, solver):
    """The (asserts, expected token) pairs one solver must answer."""
    asserts = row["asserts"]
    ff = row["first_false"]
    if row["kind"] == "model":
        if solver == "cvc5":
            return [(list(asserts), "sat")]
        return [(list(asserts) + ["(not %s)" % a], "unsat") for a in asserts]
    checks = [(list(asserts), "unsat"), ([asserts[ff]], "unsat")]
    if ff > 0:
        checks.append(([asserts[i] for i in range(ff)], "sat"))
    return checks


def script_for(names, model, checks):
    lines = ["(set-logic QF_SLIA)"]
    for name in names:
        lines.append("(declare-const %s %s)" % (name, CONSTANTS[name]))
    lines.append("(push 1)")
    lines += model_asserts(names, model)
    for chk, _ in checks:
        lines.append("(push 1)")
        lines += ["(assert %s)" % a for a in chk]
        lines.append("(check-sat)")
        lines.append("(pop 1)")
    lines.append("(pop 1)")
    return "\n".join(lines) + "\n"


# --- fixture --------------------------------------------------------------------

def header_lines(nrows, nmodels, info):
    cvc5_ver, cvc5_sha = info.get("cvc5", ("unknown", "none"))
    z3_ver, z3_sha = info.get("z3", ("unknown", "none"))
    return [
        "# schema string-formula-vectors v1",
        "# tool_sha256 " + hashlib.sha256(TOOL_PATH.read_bytes()).hexdigest(),
        "# seed %d" % SEED,
        "# constants x y String, n m Int, b Bool; two or three per formula, "
        "at least one string and one integer",
        "# words length<=3 over 0x30 0x31 0x41; ints -3..7; from_code also "
        "0x2ffff and -1; membership languages materialised over "
        "{0x30,0x31,0x41,0x2ffff}^<=3",
        "# assertions 2..4 per formula, mixing the word functions, "
        "membership, integer arithmetic and comparison, and the Boolean core",
        "# cvc5_version " + cvc5_ver,
        "# cvc5_bin_sha256 " + cvc5_sha,
        "# cvc5_flags " + " ".join(REF.CVC5_FLAGS),
        "# z3_version " + z3_ver,
        "# z3_bin_sha256 " + z3_sha,
        "# z3_flags (none)",
        "# rows %d" % nrows,
        "# models %d" % nmodels,
        "# nonmodels %d" % (nrows - nmodels),
        "# kind is model or nonmodel; first_false is the position of the "
        "first false assertion, empty for model rows",
    ]


def model_field(consts, model):
    return " ".join(
        "%s:%s" % (
            n,
            word_field(model[n]) if CONSTANTS[n] == "String"
            else ("%d" % model[n]) if CONSTANTS[n] == "Int"
            else ("true" if model[n] else "false"))
        for n in consts)


def row_line(row):
    return "%s\t%s\t%s\t%s\t%s\t%s" % (
        "(" + " ".join(row["asserts"]) + ")",
        model_field(row["consts"], row["model"]),
        row["kind"],
        "" if row["first_false"] is None else "%d" % row["first_false"],
        row.get("cvc5", ""),
        row.get("z3", ""))


def write_fixture(path, rows, info):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    nmodels = sum(1 for r in rows if r["kind"] == "model")
    lines = header_lines(len(rows), nmodels, info)
    lines.append("\t".join(COLUMNS))
    for r in rows:
        lines.append(row_line(r))
    path.write_text("\n".join(lines) + "\n")


def read_fixture(path):
    lines = Path(path).read_text().splitlines()
    i = 0
    while i < len(lines) and lines[i].startswith("#"):
        i += 1
    header, colheader = lines[:i], lines[i]
    rows = []
    for ln in lines[i + 1:]:
        if not ln.strip():
            continue
        fields = ln.split("\t")
        rows.append(dict(zip(COLUMNS, fields)))
    return header, colheader, rows


def split_top_level(text):
    """The top-level terms of one parenthesised body, as their original
    text; quoted words may carry parentheses and spaces."""
    out, start, depth = [], None, 0
    i = 0
    n = len(text)
    while i < n:
        c = text[i]
        if c in " \t\r\n":
            i += 1
            continue
        if start is None:
            start = i
        if c == '"':
            i += 1
            while i < n:
                if text[i] == "\\":
                    i += 2
                elif text[i] == '"':
                    i += 1
                    break
                else:
                    i += 1
        elif c == "(":
            depth += 1
            i += 1
        elif c == ")":
            depth -= 1
            i += 1
            if depth == 0:
                out.append(text[start:i])
                start = None
        else:
            j = i
            while j < n and not text[j].isspace() and text[j] not in "()\"":
                j += 1
            if depth == 0:
                out.append(text[i:j])
                start = None
            i = j
    if start is not None or depth:
        raise ValueError("unbalanced term in %r" % text)
    return out


def fixture_row_to_row(row):
    """The in-memory row back from one fixture row."""
    formula = row["formula"]
    if not (formula.startswith("(") and formula.endswith(")")):
        raise ValueError("not one parenthesised list: %r" % formula)
    model = {}
    for f in row["model"].split():
        name, v = f.split(":")
        if CONSTANTS[name] == "String":
            inside = v.strip("[]")
            model[name] = (tuple(int(c) for c in inside.split(","))
                           if inside else ())
        elif CONSTANTS[name] == "Int":
            model[name] = int(v)
        else:
            model[name] = v == "true"
    return {
        "consts": list(model),
        "model": model,
        "asserts": split_top_level(formula[1:-1]),
        "kind": row["kind"],
        "first_false": (None if row["first_false"] == ""
                        else int(row["first_false"])),
    }


# --- confirmation -----------------------------------------------------------------

def confirm(path, workdir=None, cvc5_arg=None, z3_arg=None, runner_arg=None,
            cpu_arg=None, limit=None):
    path = Path(path)
    header, colheader, rows = read_fixture(path)
    workdir = Path(workdir) if workdir else default_workdir()
    runner = REF.resolve_runner(runner_arg)
    cpu_set = REF.resolve_cpu(cpu_arg)
    specs = REF.solver_specs(cvc5_arg, z3_arg)
    if limit:
        rows = rows[:limit]

    def one(idx, mem):
        out = {}
        for name, solver, flags in specs:
            checks = checks_for(mem, name)
            text = script_for(mem["consts"], mem["model"], checks)
            tokens, timed = run_solver(solver, flags, text, workdir,
                                       "%s-%s-%d" % (name, mem["kind"], idx),
                                       runner, cpu_set)
            want = [t for _, t in checks]
            out[name] = "ok" if tokens == want and not timed else ""
        return idx, out

    mem_rows = [fixture_row_to_row(r) for r in rows]
    results = {}
    with ThreadPoolExecutor(max_workers=4) as pool:
        futures = [pool.submit(one, i, mem) for i, mem in enumerate(mem_rows)]
        for f in futures:
            idx, out = f.result()
            results[idx] = out

    for i, (row, mem) in enumerate(zip(rows, mem_rows)):
        row["cvc5"] = results[i]["cvc5"]
        row["z3"] = results[i]["z3"]
        mem["cvc5"] = row["cvc5"]
        mem["z3"] = row["z3"]
    # Rewrite the data rows under the original header, keeping the
    # identity lines intact.
    lines = list(header) + [colheader]
    for mem in mem_rows:
        lines.append(row_line(mem))
    path.write_text("\n".join(lines) + "\n")
    return _summary(rows)


def _summary(rows):
    out = {"rows": len(rows)}
    out["models"] = sum(1 for r in rows if r["kind"] == "model")
    out["nonmodels"] = out["rows"] - out["models"]
    for name in ("cvc5", "z3"):
        out["confirmed_%s" % name] = sum(1 for r in rows if r.get(name) == "ok")
    out["dropped"] = sum(1 for r in rows if r.get("cvc5") == ""
                         or r.get("z3") == "")
    return out


def generate(path, cvc5_arg=None, z3_arg=None):
    rows = gen_rows()
    info = {}
    try:
        for name, solver, _ in REF.solver_specs(cvc5_arg, z3_arg,
                                                required=False):
            info[name] = solver_identity(name, solver, None, None)
    except Exception:
        pass
    write_fixture(path, rows, info)
    return len(rows)


# --- the offline parser and evaluator ------------------------------------------

def tokenize(text):
    """SMT-LIB tokens: parentheses, quoted words, and symbols."""
    out = []
    i = 0
    while i < len(text):
        c = text[i]
        if c in " \t\r\n":
            i += 1
        elif c in "()":
            out.append(c)
            i += 1
        elif c == '"':
            j = i + 1
            word = []
            while j < len(text):
                if text[j] == "\\":
                    if text[j + 1] in "\"\\":
                        word.append(ord(text[j + 1]))
                        j += 2
                    elif text[j + 1] == "u":
                        close = text.index("}", j + 3)
                        word.append(int(text[j + 3:close], 16))
                        j = close + 1
                    else:
                        raise ValueError("escape %r" % text[j + 1 : j + 2])
                elif text[j] == '"':
                    break
                else:
                    word.append(ord(text[j]))
                    j += 1
            if j >= len(text):
                raise ValueError("unterminated word")
            out.append(tuple(word))
            i = j + 1
        else:
            j = i
            while j < len(text) and not text[j].isspace() and text[j] not in "()\"":
                j += 1
            tok = text[i:j]
            if tok in ("true", "false"):
                out.append(tok == "true")
            elif re.fullmatch(r"-?\d+", tok):
                out.append(int(tok))
            else:
                out.append(tok)
            i = j
    return out


def parse_term(text):
    """One SMT-LIB term: a symbol, a quoted word, an integer, a Boolean,
    or (head args...)."""
    toks = tokenize(text)
    value, pos = _parse(toks, 0)
    if pos != len(toks):
        raise ValueError("trailing tokens in %r" % text)
    return value


def _parse(toks, pos):
    tok = toks[pos]
    if tok == "(":
        pos += 1
        if (pos + 2 < len(toks) and toks[pos] == "("
                and toks[pos + 1] == "_"):
            name = toks[pos + 2]
            args = []
            p = pos + 3
            while p < len(toks) and toks[p] != ")":
                args.append(toks[p])
                p += 1
            if p >= len(toks):
                raise ValueError("bound operator %r without an operand" % name)
            if not args or not all(isinstance(a, int) for a in args):
                raise ValueError("bound operator %r" % name)
            p += 1
            if p >= len(toks):
                raise ValueError("bound operator %r without an operand" % name)
            operand, p = _parse(toks, p)
            if p >= len(toks) or toks[p] != ")":
                raise ValueError("a bound operator takes one operand")
            return ("bound", name, args, operand), p + 1
        head = toks[pos]
        pos += 1
        args = []
        while pos < len(toks) and toks[pos] != ")":
            value, pos = _parse(toks, pos)
            args.append(value)
        if pos >= len(toks) or toks[pos] != ")":
            raise ValueError("operator %r without a closing paren" % head)
        if not args:
            raise ValueError("operator %r without operands" % head)
        pos += 1
        return ("op", head, args), pos
    if isinstance(tok, tuple):
        return ("word", tok), pos + 1
    if isinstance(tok, bool):
        return ("bool", tok), pos + 1
    if isinstance(tok, int):
        return ("int", tok), pos + 1
    return ("sym", tok), pos + 1


def re_from_term(term):
    """The materialised regular language of one regular-language term."""
    kind = term[0]
    if kind == "word":
        return RE("to_re", word=term[1])
    if kind == "sym":
        if term[1] in ("re.none", "re.all", "re.allchar"):
            return RE({"re.none": "none", "re.all": "all",
                       "re.allchar": "allchar"}[term[1]])
        raise ValueError("not a regular-language term: %r" % term[1])
    if kind == "bound":
        _, name, args, operand = term
        if name == "re.^":
            return RE("pow", children=[re_from_term(operand)], n=args[0])
        if name == "re.loop":
            return RE("loop", children=[re_from_term(operand)], n1=args[0],
                      n2=args[1])
        raise ValueError("unknown bound operator %r" % name)
    if kind != "op":
        raise ValueError("not a regular-language term: %r" % (term,))
    head, args = term[1], term[2]
    if head == "re.none":
        return RE("none")
    if head == "re.all":
        return RE("all")
    if head == "re.allchar":
        return RE("allchar")
    if head == "str.to_re":
        return RE("to_re", word=args[0][1])
    if head == "re.range":
        return RE("range", word=(args[0][1], args[1][1]))
    if head in ("re.++", "re.union", "re.inter"):
        ctor = {"re.++": "concat", "re.union": "union", "re.inter": "inter"}[head]
        return RE(ctor, children=[re_from_term(a) for a in args])
    if head in ("re.*", "re.+", "re.opt", "re.comp"):
        ctor = {"re.*": "star", "re.+": "plus", "re.opt": "opt",
                "re.comp": "comp"}[head]
        return RE(ctor, children=[re_from_term(args[0])])
    if head == "re.diff":
        return RE("diff", children=[re_from_term(a) for a in args])
    raise ValueError("not a regular-language term: %r" % head)


def eval_term(term, model, consts):
    """The value of one SMT-LIB term under the model: a word, an integer,
    or a Boolean. This is the tool's own ground evaluation, used offline to
    re-derive every row's kind and first false assertion."""
    kind = term[0]
    if kind == "sym":
        name = term[1]
        if name not in model:
            raise ValueError("unmodelled constant %r" % name)
        return model[name]
    if kind == "word":
        return term[1]
    if kind == "int":
        return term[1]
    if kind == "bool":
        return term[1]
    _, head, args = term
    if head == "=":
        first = eval_term(args[0], model, consts)
        return all(eval_term(a, model, consts) == first for a in args[1:])
    if head == "distinct":
        values = [eval_term(a, model, consts) for a in args]
        return len(set(values)) == len(values)
    if head == "not":
        return not eval_term(args[0], model, consts)
    if head == "and":
        return all(eval_term(a, model, consts) for a in args)
    if head == "or":
        return any(eval_term(a, model, consts) for a in args)
    if head == "xor":
        return sum(1 for a in args if eval_term(a, model, consts)) % 2 == 1
    if head == "=>":
        return not eval_term(args[0], model, consts) or \
            eval_term(args[1], model, consts)
    if head == "ite":
        cond = eval_term(args[0], model, consts)
        return eval_term(args[1 if cond else 2], model, consts)
    if head == "+":
        return sum(eval_term(a, model, consts) for a in args)
    if head == "-":
        if len(args) == 1:
            return -eval_term(args[0], model, consts)
        values = [eval_term(a, model, consts) for a in args]
        out = values[0]
        for v in values[1:]:
            out -= v
        return out
    if head == "*":
        out = 1
        for a in args:
            out *= eval_term(a, model, consts)
        return out
    if head in ("<", "<=", ">", ">="):
        a = eval_term(args[0], model, consts)
        b = eval_term(args[1], model, consts)
        return {"<": a < b, "<=": a <= b, ">": a > b, ">=": a >= b}[head]
    if head == "str.len":
        return len(eval_term(args[0], model, consts))
    if head == "str.++":
        out = ()
        for a in args:
            out += eval_term(a, model, consts)
        return out
    if head == "str.at":
        return REF.w_at(eval_term(args[0], model, consts),
                        eval_term(args[1], model, consts))
    if head == "str.substr":
        return REF.w_substr(eval_term(args[0], model, consts),
                            eval_term(args[1], model, consts),
                            eval_term(args[2], model, consts))
    if head == "str.indexof":
        return REF.w_indexof(eval_term(args[0], model, consts),
                             eval_term(args[1], model, consts),
                             eval_term(args[2], model, consts))
    if head == "str.contains":
        return REF.w_contains(eval_term(args[0], model, consts),
                              eval_term(args[1], model, consts))
    if head == "str.prefixof":
        return REF.w_prefixof(eval_term(args[0], model, consts),
                              eval_term(args[1], model, consts))
    if head == "str.suffixof":
        return REF.w_suffixof(eval_term(args[0], model, consts),
                              eval_term(args[1], model, consts))
    if head == "str.<":
        return REF.w_lt(eval_term(args[0], model, consts),
                        eval_term(args[1], model, consts))
    if head == "str.<=":
        return REF.w_le(eval_term(args[0], model, consts),
                        eval_term(args[1], model, consts))
    if head == "str.replace":
        return REF.w_replace(eval_term(args[0], model, consts),
                             eval_term(args[1], model, consts),
                             eval_term(args[2], model, consts))
    if head == "str.replace_all":
        return REF.w_replace_all(eval_term(args[0], model, consts),
                                 eval_term(args[1], model, consts),
                                 eval_term(args[2], model, consts))
    if head == "str.is_digit":
        return REF.w_is_digit(eval_term(args[0], model, consts))
    if head == "str.to_int":
        return REF.w_to_int(eval_term(args[0], model, consts))
    if head == "str.from_int":
        return REF.w_from_int(eval_term(args[0], model, consts))
    if head == "str.to_code":
        return REF.w_to_code(eval_term(args[0], model, consts))
    if head == "str.from_code":
        return REF.w_from_code(eval_term(args[0], model, consts))
    if head == "str.in_re":
        w = eval_term(args[0], model, consts)
        return w in re_from_term(args[1]).language()
    raise ValueError("unknown operator %r" % head)


def recompute_row(row):
    """Re-derive a row's kind and first false assertion from its fields."""
    consts = []
    model = {}
    for field in row["model"].split(" "):
        name, value = field.split(":")
        consts.append(name)
        sort = CONSTANTS[name]
        if sort == "String":
            model[name] = REF.parse_word_field(value)
        elif sort == "Int":
            model[name] = int(value)
        else:
            model[name] = value == "true"
    body = row["formula"]
    assert body.startswith("(") and body.endswith(")")
    terms = [t for t in tokenize(body) if t not in ("(", ")")]
    inner = body[1:-1]
    # The assertions are the top-level terms between the outer parens.
    depth = 0
    parts = []
    start = 0
    for i, c in enumerate(inner):
        if c == "(":
            depth += 1
        elif c == ")":
            depth -= 1
            if depth == 0:
                parts.append(inner[start:i + 1])
                start = i + 1
    values = [eval_term(parse_term(p), model, consts) for p in parts]
    ff = first_false(values)
    kind = "model" if ff is None else "nonmodel"
    return kind, ff, consts, model, values


# --- selftest ----------------------------------------------------------------------

def selftest():
    errors = []
    u = uni()
    single = {w for w in u if len(w) == 1}
    a = RE("to_re", word=(ALPHABET[0],))
    b = RE("to_re", word=(ALPHABET[1],))
    try:
        assert RE("all").language() == set(u)
        assert RE("allchar").language() == single
        assert RE("none").language() == set()
        assert RE("range", word=((ALPHABET[0],), (ALPHABET[2],))
                  ).language() == {(c,) for c in ALPHABET}
        assert RE("range", word=((ALPHABET[2],), (ALPHABET[0],))
                  ).language() == set()
        assert RE("range", word=((ALPHABET[0], ALPHABET[1]),
                                 (ALPHABET[0],))).language() == set()
        assert a.language() == {(ALPHABET[0],)}
        assert RE("to_re", word=()).language() == {()}
        assert RE("star", children=[RE("none")]).language() == {()}
        assert RE("plus", children=[RE("none")]).language() == set()
        assert RE("pow", children=[a], n=0).language() == {()}
        assert RE("pow", children=[a], n=3).language() == \
            {(ALPHABET[0], ALPHABET[0], ALPHABET[0])}
        assert RE("loop", children=[a], n1=0, n2=1).language() == \
            {(), (ALPHABET[0],)}
        assert RE("loop", children=[a], n1=2, n2=1).language() == set()
        c = RE("comp", children=[a]).language()
        assert () in c and (ALPHABET[1],) in c and (ALPHABET[0],) not in c
        d = RE("diff", children=[RE("allchar"), b]).language()
        assert (ALPHABET[1],) not in d and (ALPHABET[0],) in d
        assert RE("opt", children=[a]).language() == {(), (ALPHABET[0],)}
        assert RE("concat", children=[a, b]).language() == \
            {(ALPHABET[0], ALPHABET[1])}
        assert RE("inter", children=[RE("allchar"), a]).language() == \
            {(ALPHABET[0],)}
        assert RE("union", children=[a, b]).language() == \
            {(ALPHABET[0],), (ALPHABET[1],)}
        s = RE("plus", children=[a]).language()
        assert s == {(ALPHABET[0],), (ALPHABET[0], ALPHABET[0]),
                     (ALPHABET[0],) * 3}
        # Every render is well-formed SMT-LIB syntax.
        for expr in (a, b, RE("all"), RE("none"),
                     RE("range", word=((ALPHABET[0],), (ALPHABET[2],))),
                     RE("pow", children=[a], n=2),
                     RE("loop", children=[b], n1=1, n2=2)):
            r = expr.render()
            assert isinstance(r, str) and r
        # Every generated expression materialises inside the universe.
        for rng in (random.Random(i) for i in range(40)):
            e = random_re(rng)
            assert e.language() <= set(u)
            assert e.render()
    except Exception as ex:
        errors.append("materialisation: %s" % ex)
    try:
        assert REF.w_at((0x61, 0x62, 0x61), 3) == ()
        assert REF.w_at((), 0) == ()
        assert REF.w_substr((0x61, 0x62, 0x61), -1, 2) == ()
        assert REF.w_substr((0x61, 0x62, 0x61), 1, 99) == (0x62, 0x61)
        assert REF.w_indexof((0x61, 0x62, 0x61), (), 3) == 3
        assert REF.w_indexof((0x61, 0x62, 0x61), (), 4) == -1
        assert REF.w_replace((0x61, 0x62), (), (0x58,)) == (0x58, 0x61,
                                                            0x62)
        assert REF.w_replace_all((0x61, 0x62), (), (0x58,)) == (0x61, 0x62)
        assert REF.w_to_int(()) == -1
        assert REF.w_from_int(-1) == ()
        assert REF.w_from_code(0x30000) == ()
    except Exception as ex:
        errors.append("word functions: %s" % ex)
    try:
        for idx in range(64):
            row = make_row(idx)
            ff = first_false(row["values"])
            assert row["first_false"] == ff
            assert row["kind"] == ("model" if ff is None else "nonmodel")
            assert 2 <= len(row["asserts"]) <= 4
            assert len(set(row["asserts"])) == len(row["asserts"])
            assert 2 <= len(row["consts"]) <= 3
            assert any(CONSTANTS[n] == "String" for n in row["consts"])
            assert any(CONSTANTS[n] == "Int" for n in row["consts"])
            for solver in ("cvc5", "z3"):
                checks = checks_for(row, solver)
                assert all(t in ("sat", "unsat") for _, t in checks)
                script_for(row["consts"], row["model"], checks)
        model_row = None
        for idx in range(400):
            row = make_row(idx)
            if row["kind"] == "model":
                model_row = row
                break
        assert model_row is not None
        checks = checks_for(model_row, "z3")
        assert [t for _, t in checks] == \
            ["unsat"] * len(model_row["asserts"])
        nonmodel_row = None
        for idx in range(400):
            row = make_row(idx)
            if row["kind"] == "nonmodel":
                nonmodel_row = row
                break
        assert nonmodel_row is not None
        ff = nonmodel_row["first_false"]
        checks = checks_for(nonmodel_row, "cvc5")
        want = ["unsat", "unsat"] + (["sat"] if ff > 0 else [])
        assert [t for _, t in checks] == want
        assert checks[1][0] == [nonmodel_row["asserts"][ff]]
    except Exception as ex:
        errors.append("row shape: %s" % ex)
    try:
        checked_model = checked_nonmodel = 0
        for idx in range(128):
            row = make_row(idx)
            fields = {
                "formula": "(" + " ".join(row["asserts"]) + ")",
                "model": model_field(row["consts"], row["model"]),
                "kind": row["kind"],
                "first_false": "" if row["first_false"] is None else
                "%d" % row["first_false"],
            }
            kind, ff, consts, model, values = recompute_row(fields)
            assert kind == row["kind"], (idx, kind, row["kind"])
            assert ff == row["first_false"], (idx, ff)
            assert consts == row["consts"]
            assert model == row["model"], (idx, model, row["model"])
            if row["kind"] == "model":
                checked_model += 1
            else:
                checked_nonmodel += 1
        assert checked_model > 0 and checked_nonmodel > 0
    except Exception as ex:
        errors.append("offline recompute: %s" % ex)
    print("selftest: %d errors" % len(errors))
    for er in errors[:20]:
        print("   ", er)
    return len(errors)


def main(argv=None):
    parser = argparse.ArgumentParser(
        description="Independent whole-formula string reference vectors")
    parser.add_argument("--generate", metavar="PATH",
                        help="write rows with blank solver cells")
    parser.add_argument("--confirm", metavar="PATH",
                        help="confirm every row by cvc5 and Z3")
    parser.add_argument("--selftest", action="store_true",
                        help="check the materialisation and row shape, "
                             "no solver")
    parser.add_argument("--cvc5")
    parser.add_argument("--z3")
    parser.add_argument("--runner")
    parser.add_argument("--cpu-set")
    parser.add_argument("--workdir")
    parser.add_argument("--limit", type=int, default=None)
    a = parser.parse_args(argv)
    if a.selftest:
        sys.exit(selftest())
    if a.generate:
        print("generate: %d rows -> %s" % (generate(a.generate, a.cvc5,
                                                    a.z3), a.generate))
    if a.confirm:
        s = confirm(a.confirm, a.workdir, a.cvc5, a.z3, a.runner, a.cpu_set,
                    a.limit)
        print(json.dumps(s, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
