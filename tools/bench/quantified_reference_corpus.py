#!/usr/bin/env python3
"""Seeded reference corpus of quantified formulas under fixed finite
interpretations, every truth value confirmed by cvc5 and by Z3.

A closed quantified SMT-LIB formula is decided against a PINTERPRETATION whose
uninterpreted sorts are finite and whose functions and predicates are given by
complete tables. Two solvers (cvc5 with --mbqi, Z3) independently confirm the
expected truth of every obligation; a Rust model-checker later re-derives the
same truth offline from the model file, so the corpus is reference evidence for
that check with no solver in the loop.

An interpretation is written twice from one source of truth:

  (a) as SMT-LIB assertions that pin it: one element constant per domain
      element, a pairwise ``distinct`` over them, a closure axiom
      ``(forall ((x S)) (or (= x e0) ...))``, and one ``assert`` per table row;
  (b) as a machine-readable model file (``model.tsv``), one tab-separated line
      per fact: sort lines, symbol lines, and fact lines (see README).

The obligation file (``obligations.tsv``) holds one closed formula per line with
its EXPECTED truth under the interpretation, computed by this module's own
evaluator (plain recursion over the finite domains; it shares nothing with a
solver).

Modes:
  generate  write model.tsv + obligations.tsv per interpretation and the
            manifest; deterministic (two runs byte-identical).
  check     offline: recompute every expected value from the model file and the
            formula, verify file hashes and row counts; exit non-zero on any
            difference.
  confirm   run both solvers over every obligation (script A and script B) and
            record the answers into the manifest.

See the corpus README for the exact on-disk formats.
"""

import argparse
import hashlib
import os
import random
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
DEFAULT_CORPUS = HERE.parent.parent / "crates/axiom-smt/tests" / "fixtures" / "quantified-certification" / "corpus"

SEED = 0x0B1C0E

# Defaults for one solver run; confirm overrides them via --timeout and
# --vmem-kib, and takes --cores (a comma list) to pin each side-by-side run to
# a CPU core (default: no pinning). cvc5 needs --mbqi to decide on the fixed
# finite domain (the model-based quantifier instantiation that makes finite-
# model checking complete); Z3 needs no extra flag.
DEFAULT_TIMEOUT_SECONDS = 20
DEFAULT_VMEM_KIB = 16000000
CVC5_FLAGS = ("-L", "smt2.6", "--no-incremental", "--no-type-checking",
              "--no-interactive", "--use-portfolio", "--mbqi")

SORT_NAMES = ("U", "V")
BOOL_SORT = "Bool"
BOOL_VALUES = (True, False)


# ============================================================ model record
class Model:
    """A fixed finite interpretation.

    sorts:   sort name -> ordered list of element constant names.
    symbols: symbol name -> dict(result=<sort|'Bool'>, args=[<sort>, ...]).
             A constant has args == [].
    table:   symbol name -> mapping arg-tuple -> value. Values are element
             constant names (strings) for an uninterpreted-sort result, or a
             Python bool for a Bool result.
    """

    def __init__(self, sorts, symbols, table):
        self.sorts = sorts
        self.symbols = symbols
        self.table = table

    def has_sort(self, name):
        return name in self.sorts

    def elements(self, sort):
        if sort == BOOL_SORT:
            return list(BOOL_VALUES)
        return list(self.sorts[sort])

    def result_sort(self, name):
        return self.symbols[name]["result"]

    def arg_sorts(self, name):
        return list(self.symbols[name]["args"])

    def arity(self, name):
        return len(self.symbols[name]["args"])

    def constant_value(self, name):
        return self.table[name][()]

    def lookup(self, name, argvals):
        return self.table[name][tuple(argvals)]

    def two_sort(self):
        return len(self.sorts) >= 2
    def is_element(self, name):
        return any(name in els for els in self.sorts.values())


# ============================================================ SMT-LIB pinning
def _result_str(sort):
    return "Bool" if sort == BOOL_SORT else sort


def _value_str(v):
    if isinstance(v, bool):
        return "true" if v else "false"
    return str(v)


def smt_declaration_lines(model):
    """declare-sort / declare-fun lines for every sort element and symbol."""
    lines = []
    for sort in sorted(model.sorts):
        lines.append(f"(declare-sort {sort} 0)")
    for sort in sorted(model.sorts):
        for e in model.sorts[sort]:
            lines.append(f"(declare-fun {e} () {sort})")
    for name in sorted(model.symbols):
        sym = model.symbols[name]
        args = " ".join(_result_str(s) for s in sym["args"])
        if args:
            lines.append(f"(declare-fun {name} ({args}) {_result_str(sym['result'])})")
        else:
            lines.append(f"(declare-fun {name} () {_result_str(sym['result'])})")
    return lines


def _pin_assertions(model):
    """Pinning asserts: distinct elements per sort, closure, one fact per row."""
    asserts = []
    for sort in sorted(model.sorts):
        els = model.sorts[sort]
        if len(els) >= 2:
            asserts.append(f"(distinct {' '.join(els)})")
        if els:
            disj = " ".join(f"(= x {e})" for e in els)
            body = disj if len(els) == 1 else "(or " + disj + ")"
            asserts.append(f"(forall ((x {sort})) {body})")
    for name in sorted(model.symbols):
        sym = model.symbols[name]
        args = sym["args"]
        # iterate the full table in deterministic order
        doms = [model.elements(s) for s in args]
        for combo in _cartesian(doms):
            value = model.table[name][tuple(combo)]
            if args:
                app = f"({name} {' '.join(_value_str(c) for c in combo)})"
                if isinstance(value, bool):
                    asserts.append(app if value else f"(not {app})")
                else:
                    asserts.append(f"(= {app} {_value_str(value)})")
            else:
                if isinstance(value, bool):
                    asserts.append(name if value else f"(not {name})")
                else:
                    asserts.append(f"(= {name} {_value_str(value)})")
    return asserts


def _cartesian(doms):
    if not doms:
        yield ()
        return
    for v in doms[0]:
        for rest in _cartesian(doms[1:]):
            yield (v,) + rest


def pinning_script(model, obligation, negate=False, logic="UF"):
    """A full SMT-LIB script: pinning asserts plus one obligation.

    ``negate`` wraps the obligation in ``(not ...)``. Returns the script text.
    """
    lines = [f"(set-logic {logic})"]
    lines += smt_declaration_lines(model)
    for a in _pin_assertions(model):
        lines.append(f"(assert {a})")
    assert_text = f"(not {obligation})" if negate else obligation
    lines.append(f"(assert {assert_text})")
    lines.append("(check-sat)")
    lines.append("(exit)")
    return "\n".join(lines) + "\n"


# ============================================================ model.tsv I/O
def _args_field(arg_sorts):
    return ",".join(_result_str(s) for s in arg_sorts)


def _values_field(values):
    return ",".join(_value_str(v) for v in values)


def model_to_tsv(model):
    """One tab-separated line per fact: sort lines, symbol lines, fact lines."""
    lines = []
    for sort in sorted(model.sorts):
        lines.append("\t".join(("sort", sort, _values_field(model.sorts[sort]))))
    for name in sorted(model.symbols):
        sym = model.symbols[name]
        lines.append("\t".join(("sym", name, _result_str(sym["result"]), _args_field(sym["args"]))))
    for name in sorted(model.symbols):
        args = model.symbols[name]["args"]
        doms = [model.elements(s) for s in args]
        for combo in _cartesian(doms):
            value = model.table[name][tuple(combo)]
            if args:
                lines.append("\t".join(("fact", name, _values_field(combo), _value_str(value))))
            else:
                lines.append("\t".join(("fact", name, _value_str(value))))
    return "\n".join(lines) + "\n"


class ModelParseError(ValueError):
    pass


def model_from_tsv(text):
    """Parse a model.tsv back into a Model (round-trip; used by check)."""
    sorts = {}
    symbols = {}
    table = {}
    for raw in text.splitlines():
        if not raw.strip():
            continue
        parts = raw.split("\t")
        kind = parts[0]
        if kind == "sort":
            sorts[parts[1]] = [x for x in parts[2].split(",") if x != ""]
        elif kind == "sym":
            args = [x for x in parts[3].split(",") if x != ""]
            symbols[parts[1]] = {"result": parts[2], "args": args}
        elif kind == "fact":
            if len(parts) == 3:
                name, value, args = parts[1], parts[2], ()
            elif len(parts) == 4:
                name, args, value = parts[1], tuple(parts[2].split(",")), parts[3]
            else:
                raise ModelParseError(f"bad fact line: {raw!r}")
            value = True if value == "true" else False if value == "false" else value
            table.setdefault(name, {})[args] = value
        else:
            raise ModelParseError(f"unknown line kind {kind!r}")
    # cross-check: every symbol's table is complete and arities agree
    for name, sym in symbols.items():
        ar = len(sym["args"])
        for key, _v in table.get(name, {}).items():
            if len(key) != ar:
                raise ModelParseError(f"{name}: table row arity {len(key)} != {ar}")
    return Model(sorts, symbols, table)
# ============================================================ formula AST
# Node tags are tuples:
#   ("sym", name)                         bare symbol (bound var or constant)
#   ("app", fname, [arg_nodes])           function / predicate application
#   ("eq", a, b)                          = (term-term or Bool-Bool)
#   ("distinct", [arg_nodes])             distinct over terms
#   ("not", f) / ("and", [fs]) / ("or", [fs]) / ("xor", [fs])
#   ("imp", a, b)                         =>
#   ("ite", f, t, e)
#   ("forall", [(var, sort), ...], body)  exists likewise
#   ("let", [(sym, term_node), ...], body)
TRUE_LITERALS = {"true"}
FALSE_LITERALS = {"false"}
BOOL_OPS = frozenset({"=", "=>", "xor", "not", "and", "or", "ite"})
SPECIAL_OPS = BOOL_OPS | {"forall", "exists", "let", "distinct"}


class FormulaError(ValueError):
    pass


def tokenize(text):
    toks = []
    i, n = 0, len(text)
    while i < n:
        c = text[i]
        if c in " \t\n\r":
            i += 1
        elif c == "(":
            toks.append("("); i += 1
        elif c == ")":
            toks.append(")"); i += 1
        else:
            j = i
            while j < n and text[j] not in " \t\n\r()":
                j += 1
            toks.append(text[i:j]); i = j
    return toks


def parse_formula(text):
    toks = tokenize(text)
    if not toks:
        raise FormulaError("empty formula")
    idx = [0]
    node = _read_atom(toks, idx)
    if idx[0] != len(toks):
        raise FormulaError("trailing tokens")
    return node


def _peek(toks, idx):
    return toks[idx[0]] if idx[0] < len(toks) else None


def _read_atom(toks, idx):
    if _peek(toks, idx) != "(":
        name = _read_token(toks, idx)
        return ("sym", name)
    _read_token(toks, idx)  # "("
    op = _read_token(toks, idx)
    if op in ("forall", "exists"):
        pairs = _read_binder_list(toks, idx)
        body = _read_atom(toks, idx)
        _expect(toks, idx, ")")
        return (op, pairs, body)
    if op == "let":
        bindings = _read_let_list(toks, idx)
        body = _read_atom(toks, idx)
        _expect(toks, idx, ")")
        return ("let", bindings, body)
    if op == "=":
        a = _read_atom(toks, idx)
        b = _read_atom(toks, idx)
        _expect(toks, idx, ")")
        return ("eq", a, b)
    if op == "=>":
        a = _read_atom(toks, idx)
        b = _read_atom(toks, idx)
        _expect(toks, idx, ")")
        return ("imp", a, b)
    if op == "ite":
        f = _read_atom(toks, idx)
        t = _read_atom(toks, idx)
        e = _read_atom(toks, idx)
        _expect(toks, idx, ")")
        return ("ite", f, t, e)
    if op == "not":
        f = _read_atom(toks, idx)
        _expect(toks, idx, ")")
        return ("not", f)
    if op == "distinct":
        args = []
        while _peek(toks, idx) != ")":
            args.append(_read_atom(toks, idx))
        _expect(toks, idx, ")")
        if len(args) < 2:
            raise FormulaError("distinct needs at least two arguments")
        return ("distinct", args)
    if op in ("and", "or", "xor"):
        args = []
        while _peek(toks, idx) != ")":
            args.append(_read_atom(toks, idx))
        _expect(toks, idx, ")")
        if not args:
            raise FormulaError(f"{op} needs at least one argument")
        return (op, args)
    # any other op is a function / predicate application
    args = []
    while _peek(toks, idx) != ")":
        args.append(_read_atom(toks, idx))
    _expect(toks, idx, ")")
    if not args:
        raise FormulaError(f"empty application of {op!r}")
    return ("app", op, args)


def _read_token(toks, idx):
    if idx[0] >= len(toks):
        raise FormulaError("unexpected end of input")
    t = toks[idx[0]]; idx[0] += 1
    return t


def _expect(toks, idx, want):
    got = _read_token(toks, idx)
    if got != want:
        raise FormulaError(f"expected {want!r}, got {got!r}")


def _read_binder_list(toks, idx):
    _expect(toks, idx, "(")
    pairs = []
    while _peek(toks, idx) != ")":
        _expect(toks, idx, "(")
        var = _read_token(toks, idx)
        sort = _read_token(toks, idx)
        _expect(toks, idx, ")")
        pairs.append((var, sort))
    _expect(toks, idx, ")")
    return pairs


def _read_let_list(toks, idx):
    _expect(toks, idx, "(")
    bindings = []
    while _peek(toks, idx) != ")":
        _expect(toks, idx, "(")
        sym = _read_token(toks, idx)
        term = _read_atom(toks, idx)
        _expect(toks, idx, ")")
        bindings.append((sym, term))
    _expect(toks, idx, ")")
    return bindings


# ============================================================ evaluator
def _quant(tag, pairs, body, model, env):
    seqs = [(name, model.elements(sort)) for (name, sort) in pairs]
    state = {"result": (tag == "forall")}

    def rec(i, newenv):
        if i == len(seqs):
            v = evaluate(body, model, newenv)
            if tag == "forall":
                state["result"] = state["result"] and v
            else:
                state["result"] = state["result"] or v
            return
        if tag == "forall" and not state["result"]:
            return
        if tag == "exists" and state["result"]:
            return
        name, vals = seqs[i]
        for val in vals:
            newenv[name] = val
            rec(i + 1, newenv)

    rec(0, dict(env))
    return state["result"]


def evaluate(node, model, env):
    tag = node[0]
    if tag == "sym":
        name = node[1]
        if name in env:
            return env[name]
        if name in model.table:
            return model.constant_value(name)
        if model.is_element(name):
            return name
        raise FormulaError(f"unknown symbol {name!r}")
    if tag == "app":
        fname = node[1]
        if fname not in model.table:
            raise FormulaError(f"unknown function {fname!r}")
        argvals = [evaluate(a, model, env) for a in node[2]]
        return model.lookup(fname, argvals)
    if tag == "eq":
        a = evaluate(node[1], model, env)
        b = evaluate(node[2], model, env)
        if isinstance(a, bool) and isinstance(b, bool):
            return a == b
        if isinstance(a, str) and isinstance(b, str):
            return a == b
        raise FormulaError("mixed-type equality")
    if tag == "distinct":
        vals = [evaluate(x, model, env) for x in node[1]]
        return len(set(vals)) == len(vals)
    if tag == "not":
        return not evaluate(node[1], model, env)
    if tag == "and":
        return all(evaluate(x, model, env) for x in node[1])
    if tag == "or":
        return any(evaluate(x, model, env) for x in node[1])
    if tag == "xor":
        return sum(1 for x in node[1] if evaluate(x, model, env)) % 2 == 1
    if tag == "imp":
        a = evaluate(node[1], model, env)
        if not a:
            return True
        return evaluate(node[2], model, env)
    if tag == "ite":
        if evaluate(node[1], model, env):
            return evaluate(node[2], model, env)
        return evaluate(node[3], model, env)
    if tag in ("forall", "exists"):
        return _quant(tag, node[1], node[2], model, env)
    if tag == "let":
        newenv = dict(env)
        for sym, term in node[1]:
            newenv[sym] = evaluate(term, model, newenv)
        return evaluate(node[2], model, newenv)
    raise FormulaError(f"unknown node {tag!r}")


def expected_truth(model, formula_text):
    """Recompute a closed formula's truth over the finite model (offline)."""
    node = parse_formula(formula_text)
    return bool(evaluate(node, model, {}))
# ============================================================ obligation templates
# Each template builds a closed formula string from a Model. The expected truth
# is never asserted here; it is always recomputed by the evaluator. A template
# returns None when the model lacks the sorts/symbols it needs, so the caller
# substitutes the next eligible template.

def _e0(model):
    return model.sorts["U"][0]


def _e1(model):
    return model.sorts["U"][1] if len(model.sorts["U"]) > 1 else model.sorts["U"][0]


def _ve0(model):
    return model.sorts["V"][0] if model.has_sort("V") else model.sorts["U"][0]


def t_forall(model):
    return "(forall ((x U)) (p0 x))"


def t_exists(model):
    return "(exists ((x U)) (p0 x))"


def t_multibind2(model):
    return "(forall ((x U) (y U)) (p1 x y))"


def t_multibind3(model):
    return "(forall ((x U) (y U) (z U)) (or (p1 x y) (= y z)))"


def t_boolbind(model):
    return "(forall ((b Bool)) (=> b (p0 " + _e0(model) + ")))"


def t_diffsort(model):
    if not model.has_sort("V"):
        return None
    return "(forall ((x U) (y V)) (=> (= x " + _e0(model) + ") (p2 y)))"


def t_diffsort_nested(model):
    if not model.has_sort("V"):
        return None
    return "(forall ((x U)) (exists ((y V)) (=> (= x " + _e0(model) + ") (p2 y))))"


def t_depth2(model):
    return "(forall ((x U)) (exists ((y U)) (p1 x y)))"


def t_depth2_rev(model):
    return "(exists ((y U)) (forall ((x U)) (p1 x y)))"


def t_depth3(model):
    return "(forall ((x U)) (exists ((y U)) (forall ((z U)) (and (= x z) (= y z)))))"


def t_depth3_alt(model):
    return "(exists ((x U)) (forall ((y U)) (exists ((z U)) (or (= x z) (not (= y z))))))"


def t_shadowvar(model):
    return "(forall ((x U)) (forall ((x U)) (=> (= x (f0 x)) (p0 x))))"


def t_shadowvar_exists(model):
    return "(exists ((x U)) (forall ((x U)) (p1 x x)))"


def t_shadowconst(model):
    return "(exists ((c0 U)) (p0 c0))"


def t_shadowconst_forall(model):
    return "(forall ((c0 U)) (=> (p0 c0) (p0 (f0 c0))))"


def t_vacuous(model):
    return "(forall ((x U)) (p0 " + _e0(model) + "))"


def t_vacuous_exists(model):
    return "(exists ((x U)) (p1 " + _e0(model) + " " + _e1(model) + "))"


def t_under_not(model):
    return "(not (forall ((x U)) (p0 x)))"


def t_under_and(model):
    return "(and (exists ((x U)) (p0 x)) (forall ((x U)) (not (p0 x))))"


def t_under_or(model):
    return "(or (forall ((x U)) (p0 x)) (exists ((x U)) (p0 x)))"


def t_under_imp(model):
    return "(=> (forall ((x U)) (p0 x)) (exists ((x U)) (p0 x)))"


def t_under_xor(model):
    return "(xor (exists ((x U)) (p0 x)) (forall ((x U)) (p0 x)))"


def t_under_ite(model):
    return "(ite (p0 " + _e0(model) + ") (forall ((x U)) (p0 x)) (exists ((x U)) (p0 x)))"


def t_booleq(model):
    return "(= (forall ((x U)) (p0 x)) (exists ((y U)) (p0 y)))"


def t_booleq_nested(model):
    return "(= (forall ((x U)) (exists ((y U)) (p1 x y))) (exists ((y U)) (forall ((x U)) (p1 x y))))"


def t_let_quant(model):
    return "(let ((b (forall ((x U)) (p0 x)))) (or b (p0 " + _e0(model) + ")))"


def t_let_shadowbind(model):
    return "(let ((x " + _e0(model) + ")) (forall ((x U)) (p0 x)))"


def t_bind_shadowlet(model):
    return "(forall ((x U)) (let ((x " + _e0(model) + ")) (p0 x)))"


def t_distinct3(model):
    return "(forall ((x U)) (distinct (f0 x) (f1 x) " + _e0(model) + "))"


def t_nestedfn(model):
    return "(forall ((x U)) (= (f0 (f0 x)) (f1 (f1 x))))"


def t_nestedfn_g(model):
    return "(exists ((x U)) (= (g0 x (f0 x)) " + _e0(model) + "))"


def t_termeq(model):
    return "(exists ((x U)) (= (f0 x) " + _e0(model) + "))"


def t_termeq_forall(model):
    return "(forall ((x U)) (=> (= x " + _e0(model) + ") (p0 x)))"


TEMPLATES = (
    ("forall", ("forall_base",), t_forall),
    ("exists", ("exists_base",), t_exists),
    ("multibind2", ("multivar",), t_multibind2),
    ("multibind3", ("multivar",), t_multibind3),
    ("boolbind", ("boolbinder",), t_boolbind),
    ("diffsort", ("diffsort",), t_diffsort),
    ("diffsort_nested", ("diffsort",), t_diffsort_nested),
    ("depth2", ("depth2",), t_depth2),
    ("depth2_rev", ("depth2",), t_depth2_rev),
    ("depth3", ("depth3",), t_depth3),
    ("depth3_alt", ("depth3",), t_depth3_alt),
    ("shadowvar", ("shadowvar",), t_shadowvar),
    ("shadowvar_exists", ("shadowvar",), t_shadowvar_exists),
    ("shadowconst", ("shadowconst",), t_shadowconst),
    ("shadowconst_forall", ("shadowconst",), t_shadowconst_forall),
    ("vacuous", ("vacuous",), t_vacuous),
    ("vacuous_exists", ("vacuous",), t_vacuous_exists),
    ("under_not", ("under_not",), t_under_not),
    ("under_and", ("under_and",), t_under_and),
    ("under_or", ("under_or",), t_under_or),
    ("under_imp", ("under_imp",), t_under_imp),
    ("under_xor", ("under_xor",), t_under_xor),
    ("under_ite", ("under_ite",), t_under_ite),
    ("booleq", ("booleq",), t_booleq),
    ("booleq_nested", ("booleq",), t_booleq_nested),
    ("let_quant", ("let_quant",), t_let_quant),
    ("let_shadowbind", ("let_shadow",), t_let_shadowbind),
    ("bind_shadowlet", ("let_shadow",), t_bind_shadowlet),
    ("distinct3", ("distinct",), t_distinct3),
    ("nestedfn", ("nestedfn",), t_nestedfn),
    ("nestedfn_g", ("nestedfn",), t_nestedfn_g),
    ("termeq", ("termeq",), t_termeq),
    ("termeq_forall", ("termeq",), t_termeq_forall),
)

# Required constructs and the minimum number of obligations that must contain
# each. "let_shadow" covers both shadow directions; the base forall/exists and
# the connective contexts are tracked too even though the report line names a
# subset.
REQUIRED_CONSTRUCTS = (
    "multivar", "boolbinder", "diffsort", "depth2", "depth3",
    "shadowvar", "shadowconst", "vacuous",
    "under_not", "under_and", "under_or", "under_imp", "under_xor", "under_ite",
    "booleq", "let_quant", "let_shadow", "distinct", "nestedfn", "termeq",
)
MIN_CONSTRUCT = 25
# ============================================================ model generation

def gen_seeded_model(idx, rng):
    ku = rng.choice((1, 2, 3))
    sorts = {"U": ["u%d" % i for i in range(ku)]}
    two = rng.random() < 0.60
    if two:
        kv = rng.choice((1, 2, 3))
        sorts["V"] = ["v%d" % i for i in range(kv)]
    symbols, table = {}, {}

    def el(name, result, args, valkey):
        symbols[name] = {"result": result, "args": list(args)}
        table[name] = {}
        doms = [sorts[s] if s != BOOL_SORT else list(BOOL_VALUES) for s in args]
        for combo in _cartesian(doms):
            table[name][tuple(combo)] = valkey(name, combo)

    el("c0", "U", [], lambda n, c: rng.choice(sorts["U"]))
    el("f0", "U", ("U",), lambda n, c: rng.choice(sorts["U"]))
    el("f1", "U", ("U",), lambda n, c: rng.choice(sorts["U"]))
    el("p0", "Bool", ("U",), lambda n, c: rng.choice(BOOL_VALUES))
    el("p1", "Bool", ("U", "U"), lambda n, c: rng.choice(BOOL_VALUES))
    el("g0", "U", ("U", "U"), lambda n, c: rng.choice(sorts["U"]))
    if two:
        el("c2", "V", [], lambda n, c: rng.choice(sorts["V"]))
        el("f2", "V", ("V",), lambda n, c: rng.choice(sorts["V"]))
        el("p2", "Bool", ("V",), lambda n, c: rng.choice(BOOL_VALUES))
    return Model(sorts, symbols, table)


# ============================================================ named models
# A compact, hand-written specification: a list of 40 (id, sort_sizes, facts)
# where sort_sizes maps a sort name to its element count and facts is a list of
# (symbol, result, [args], {argcombo-str: value}). Element names are u0.. / v0..
# in order; Bool values are true/false.

def _named_build(sort_sizes, facts):
    sorts = {}
    for s in sorted(sort_sizes):
        prefix = "v" if s == "V" else "u"
        sorts[s] = ["%s%d" % (prefix, i) for i in range(sort_sizes[s])]
    symbols, table = {}, {}
    for (name, result, args, rows) in facts:
        symbols[name] = {"result": result, "args": list(args)}
        table[name] = {}
        doms = [sorts[s] if s != BOOL_SORT else list(BOOL_VALUES) for s in args]
        for combo in _cartesian(doms):
            key = "|".join(str(c) for c in combo) if combo else ""
            v = rows[key]
            table[name][tuple(combo)] = (True if v == "true" else False) if result == "Bool" else v
    return Model(sorts, symbols, table)


def named_interpretations():
    out = []

    def add(idn, sort_sizes, facts):
        out.append((idn, _named_build(sort_sizes, facts)))

    # --- theme: finite swap (finite-sat / finite-unsat re-done) ---
    add("n01-swap-differs", {"U": 2}, [
        ("c0", "U", [], {"": "u1"}),
        ("f0", "U", ["U"], {"u0": "u1", "u1": "u0"}),
        ("f1", "U", ["U"], {"u0": "u0", "u1": "u1"}),
        ("p0", "Bool", ["U"], {"u0": "true", "u1": "false"}),
        ("p1", "Bool", ["U", "U"], {"u0|u0": "true", "u0|u1": "false", "u1|u0": "false", "u1|u1": "true"}),
        ("g0", "U", ["U", "U"], {"u0|u0": "u0", "u0|u1": "u0", "u1|u0": "u1", "u1|u1": "u1"}),
    ])
    # --- theme: diagonal predicate (forall-exists true / exists-forall false) ---
    add("n02-diagonal", {"U": 2}, [
        ("c0", "U", [], {"": "u0"}),
        ("f0", "U", ["U"], {"u0": "u1", "u1": "u0"}),
        ("f1", "U", ["U"], {"u0": "u0", "u1": "u1"}),
        ("p0", "Bool", ["U"], {"u0": "true", "u1": "true"}),
        ("p1", "Bool", ["U", "U"], {"u0|u0": "true", "u0|u1": "false", "u1|u0": "false", "u1|u1": "true"}),
        ("g0", "U", ["U", "U"], {"u0|u0": "u0", "u0|u1": "u1", "u1|u0": "u0", "u1|u1": "u1"}),
    ])
    # --- theme: shadowing (both p true) ---
    add("n03-shadowing-alltrue", {"U": 2}, [
        ("c0", "U", [], {"": "u0"}),
        ("f0", "U", ["U"], {"u0": "u1", "u1": "u0"}),
        ("f1", "U", ["U"], {"u0": "u0", "u1": "u1"}),
        ("p0", "Bool", ["U"], {"u0": "true", "u1": "true"}),
        ("p1", "Bool", ["U", "U"], {"u0|u0": "true", "u0|u1": "true", "u1|u0": "true", "u1|u1": "true"}),
        ("g0", "U", ["U", "U"], {"u0|u0": "u0", "u0|u1": "u1", "u1|u0": "u0", "u1|u1": "u1"}),
    ])
    # --- permutation without a fixed point (swap on 2, cycle on 3) ---
    add("n04-perm-nofixed-2", {"U": 2}, [
        ("c0", "U", [], {"": "u1"}),
        ("f0", "U", ["U"], {"u0": "u1", "u1": "u0"}),
        ("f1", "U", ["U"], {"u0": "u1", "u1": "u0"}),
        ("p0", "Bool", ["U"], {"u0": "false", "u1": "true"}),
        ("p1", "Bool", ["U", "U"], {"u0|u0": "false", "u0|u1": "true", "u1|u0": "true", "u1|u1": "false"}),
        ("g0", "U", ["U", "U"], {"u0|u0": "u1", "u0|u1": "u0", "u1|u0": "u1", "u1|u1": "u0"}),
    ])
    add("n05-perm-nofixed-3", {"U": 3}, [
        ("c0", "U", [], {"": "u1"}),
        ("f0", "U", ["U"], {"u0": "u1", "u1": "u2", "u2": "u0"}),
        ("f1", "U", ["U"], {"u0": "u2", "u1": "u0", "u2": "u1"}),
        ("p0", "Bool", ["U"], {"u0": "true", "u1": "false", "u2": "true"}),
        ("p1", "Bool", ["U", "U"], {"u0|u0": "true", "u0|u1": "false", "u0|u2": "true",
                                   "u1|u0": "false", "u1|u1": "true", "u1|u2": "false",
                                   "u2|u0": "true", "u2|u1": "false", "u2|u2": "true"}),
        ("g0", "U", ["U", "U"], {"u0|u0": "u1", "u0|u1": "u2", "u0|u2": "u0",
                                 "u1|u0": "u2", "u1|u1": "u0", "u1|u2": "u1",
                                 "u2|u0": "u0", "u2|u1": "u1", "u2|u2": "u2"}),
    ])
    # --- row-coverage: forall x exists y true, exists y forall x false ---
    add("n06-rowcover", {"U": 3}, [
        ("c0", "U", [], {"": "u0"}),
        ("f0", "U", ["U"], {"u0": "u1", "u1": "u2", "u2": "u0"}),
        ("f1", "U", ["U"], {"u0": "u0", "u1": "u1", "u2": "u2"}),
        ("p0", "Bool", ["U"], {"u0": "true", "u1": "true", "u2": "false"}),
        ("p1", "Bool", ["U", "U"], {"u0|u0": "true", "u0|u1": "false", "u0|u2": "false",
                                   "u1|u0": "false", "u1|u1": "true", "u1|u2": "false",
                                   "u2|u0": "false", "u2|u1": "false", "u2|u2": "true"}),
        ("g0", "U", ["U", "U"], {"u0|u0": "u0", "u0|u1": "u0", "u0|u2": "u0",
                                 "u1|u0": "u1", "u1|u1": "u1", "u1|u2": "u1",
                                 "u2|u0": "u2", "u2|u1": "u2", "u2|u2": "u2"}),
    ])
    # --- column-coverage (reverse): exists y forall x true, forall x exists y false ---
    add("n07-colcover", {"U": 2}, [
        ("c0", "U", [], {"": "u0"}),
        ("f0", "U", ["U"], {"u0": "u1", "u1": "u0"}),
        ("f1", "U", ["U"], {"u0": "u0", "u1": "u1"}),
        ("p0", "Bool", ["U"], {"u0": "true", "u1": "false"}),
        ("p1", "Bool", ["U", "U"], {"u0|u0": "true", "u0|u1": "true",
                                   "u1|u0": "false", "u1|u1": "false"}),
        ("g0", "U", ["U", "U"], {"u0|u0": "u0", "u0|u1": "u1", "u1|u0": "u1", "u1|u1": "u0"}),
    ])
    # --- one-element domain: forall and exists coincide ---
    add("n08-oneel-coincide", {"U": 1}, [
        ("c0", "U", [], {"": "u0"}),
        ("f0", "U", ["U"], {"u0": "u0"}),
        ("f1", "U", ["U"], {"u0": "u0"}),
        ("p0", "Bool", ["U"], {"u0": "true"}),
        ("p1", "Bool", ["U", "U"], {"u0|u0": "true"}),
        ("g0", "U", ["U", "U"], {"u0|u0": "u0"}),
    ])
    add("n09-oneel-coincide-false", {"U": 1}, [
        ("c0", "U", [], {"": "u0"}),
        ("f0", "U", ["U"], {"u0": "u0"}),
        ("f1", "U", ["U"], {"u0": "u0"}),
        ("p0", "Bool", ["U"], {"u0": "false"}),
        ("p1", "Bool", ["U", "U"], {"u0|u0": "false"}),
        ("g0", "U", ["U", "U"], {"u0|u0": "u0"}),
    ])
    # --- vacuous binder over Bool, and cross-sort variety ---
    add("n10-bool-vacuous", {"U": 2}, [
        ("c0", "U", [], {"": "u1"}),
        ("f0", "U", ["U"], {"u0": "u0", "u1": "u1"}),
        ("f1", "U", ["U"], {"u0": "u1", "u1": "u0"}),
        ("p0", "Bool", ["U"], {"u0": "true", "u1": "false"}),
        ("p1", "Bool", ["U", "U"], {"u0|u0": "true", "u0|u1": "true", "u1|u0": "false", "u1|u1": "true"}),
        ("g0", "U", ["U", "U"], {"u0|u0": "u0", "u0|u1": "u1", "u1|u0": "u0", "u1|u1": "u1"}),
    ])
    # --- two-sort cross interpretations (V present) ---
    for n, (ku, kv) in enumerate(((1, 1), (1, 2), (1, 3), (2, 1), (2, 2),
                                  (2, 3), (3, 1), (3, 2), (3, 3)), start=11):
        sizes = {"U": ku, "V": kv}
        uels = ["u%d" % i for i in range(ku)]
        vels = ["v%d" % i for i in range(kv)]
        p0 = {e: ("true" if i % 2 == 0 else "false") for i, e in enumerate(uels)}
        p1 = {f"{a}|{b}": ("true" if a == b else "false") for a in uels for b in uels}
        f0 = {e: uels[(i + 1) % ku] for i, e in enumerate(uels)}
        facts = [
            ("c0", "U", [], {"": uels[0]}),
            ("f0", "U", ["U"], f0),
            ("f1", "U", ["U"], {e: e for e in uels}),
            ("p0", "Bool", ["U"], p0),
            ("p1", "Bool", ["U", "U"], p1),
            ("g0", "U", ["U", "U"], {f"{a}|{b}": a for a in uels for b in uels}),
            ("c2", "V", [], {"": vels[0]}),
            ("f2", "V", ["V"], {e: vels[(i + 1) % kv] for i, e in enumerate(vels)}),
            ("p2", "Bool", ["V"], {e: ("true" if i % 2 == 0 else "false") for i, e in enumerate(vels)}),
        ]
        add("n%02d-twosort-u%dv%d" % (n, ku, kv), sizes, facts)
    # --- single-sort variety: 3 sizes x 7 table shapes = 21 named ---
    modes = ("half", "inv", "const", "cycle", "mixed", "diag", "alt")
    for n, (ku, mode) in enumerate(((ku, mode) for ku in (1, 2, 3) for mode in modes),
                                   start=20):
        uels = ["u%d" % i for i in range(ku)]

        def p0_of(i):
            if mode == "half":
                return i < ku // 2
            if mode == "inv":
                return i >= ku // 2
            if mode == "const":
                return True
            if mode == "alt":
                return i % 2 == 1
            if mode == "diag":
                return i % 2 == 0
            if mode == "cycle":
                return i % 2 == 0
            return i % 3 != 0  # mixed

        p0 = {e: ("true" if p0_of(i) else "false") for i, e in enumerate(uels)}
        if mode == "const":
            f0 = {e: uels[0] for e in uels}
        elif mode == "alt":
            f0 = {e: uels[(i + 2) % ku] for i, e in enumerate(uels)}
        else:
            f0 = {e: uels[(i + 1) % ku] for i, e in enumerate(uels)}
        if mode == "diag":
            p1 = {f"{a}|{b}": ("true" if a == b else "false") for a in uels for b in uels}
        elif mode == "half":
            p1 = {f"{a}|{b}": ("true" if a != b else "false") for a in uels for b in uels}
        else:
            p1 = {f"{a}|{b}": ("true" if (a == b or a == uels[0]) else "false")
                  for a in uels for b in uels}
        facts = [
            ("c0", "U", [], {"": uels[-1]}),
            ("f0", "U", ["U"], f0),
            ("f1", "U", ["U"], {e: e for e in uels}),
            ("p0", "Bool", ["U"], p0),
            ("p1", "Bool", ["U", "U"], p1),
            ("g0", "U", ["U", "U"], {f"{a}|{b}": b for a in uels for b in uels}),
        ]
        add("n%02d-single-u%d-%s" % (n, ku, mode), {"U": ku}, facts)
    return out
# ============================================================ obligation selection
def select_obligations(model, i):
    """Pick 8 distinct eligible templates via a round-robin offset. Deterministic
    in (model, i): the offset i*8 cycles the 34-template window so each template
    is used roughly 960/34 times across the corpus."""
    seen = set()
    out = []
    L = len(TEMPLATES)
    base = i * 8
    k = 0
    while len(out) < 8 and k < L * 4:
        idx = (base + k) % L
        name, tags, fn = TEMPLATES[idx]
        k += 1
        if name in seen:
            continue
        formula = fn(model)
        if formula is None:
            continue
        seen.add(name)
        out.append((name, tags, formula))
    if len(out) < 8:
        raise RuntimeError("could not select 8 distinct obligations")
    return out


def build_corpus():
    interp_list = []
    named = named_interpretations()
    if len(named) != 40:
        raise RuntimeError("expected 40 named interpretations, got %d" % len(named))
    for i, (idn, model) in enumerate(named):
        interp_list.append((idn, model, "named"))
    for i in range(80):
        rng = random.Random("QVCORPUS-%d" % i)
        model = gen_seeded_model(i, rng)
        interp_list.append(("s%03d" % i, model, "seeded"))
    return interp_list


def make_obligations(idn, model, i):
    rows = []
    for j, (tname, tags, formula) in enumerate(select_obligations(model, i)):
        expected = expected_truth(model, formula)
        rows.append({
            "id": "%s.o%d" % (idn, j),
            "formula": formula,
            "expected": expected,
            "constructs": tags,
            "template": tname,
        })
    return rows


# ============================================================ file IO
def digest_bytes(b):
    return hashlib.sha256(b).hexdigest()


def digest_file(path):
    return digest_bytes(Path(path).read_bytes())


def corpus_files(corpus):
    interp_root = corpus / "interpretations"
    files = []
    for d in sorted(interp_root.iterdir()):
        if not d.is_dir():
            continue
        files.append((d.name, d / "model.tsv"))
        files.append((d.name, d / "obligations.tsv"))
    return files


def obligations_of(corpus, idn):
    path = corpus / "interpretations" / idn / "obligations.tsv"
    rows = []
    for line in path.read_text().splitlines():
        if not line.strip():
            continue
        parts = line.split("\t")
        if len(parts) != 3:
            raise ModelParseError("bad obligations row: %r" % line)
        rows.append({"id": parts[0], "formula": parts[1],
                     "expected": parts[2] == "true"})
    return rows


# ============================================================ generate
def _summary(corpus_interp):
    construct_counts = {c: 0 for c in REQUIRED_CONSTRUCTS}
    domain_counts = {"one_element": 0, "two_element": 0, "three_element": 0,
                     "one_sort": 0, "two_sorts": 0}
    n_true = n_false = 0
    for idn, model, kind in corpus_interp:
        els = sum(len(v) for v in model.sorts.values())
        if len(model.sorts) == 1:
            domain_counts["one_sort"] += 1
        else:
            domain_counts["two_sorts"] += 1
        if els == 1:
            domain_counts["one_element"] += 1
        elif els == 2:
            domain_counts["two_element"] += 1
        else:
            domain_counts["three_element"] += 1
        for row in make_obligations(idn, model, _interp_index(idn, corpus_interp)):
            if row["expected"]:
                n_true += 1
            else:
                n_false += 1
            for c in row["constructs"]:
                if c in construct_counts:
                    construct_counts[c] += 1
    return construct_counts, domain_counts, n_true, n_false


_INTERP_ORDER = {}


def _interp_index(idn, corpus_interp):
    return _INTERP_ORDER.get(idn)


def generate(corpus, interp_list=None):
    global _INTERP_ORDER
    corpus = Path(corpus)
    (corpus / "interpretations").mkdir(parents=True, exist_ok=True)
    interp_list = interp_list or build_corpus()
    _INTERP_ORDER = {idn: i for i, (idn, _, _) in enumerate(interp_list)}
    all_rows = []
    for i, (idn, model, kind) in enumerate(interp_list):
        d = corpus / "interpretations" / idn
        d.mkdir(parents=True, exist_ok=True)
        model_text = model_to_tsv(model)
        (d / "model.tsv").write_text(model_text)
        rows = make_obligations(idn, model, i)
        ob_lines = ["\t".join((r["id"], r["formula"],
                               "true" if r["expected"] else "false")) for r in rows]
        (d / "obligations.tsv").write_text("\n".join(ob_lines) + "\n")
        all_rows.extend(rows)
    # construct + domain summary
    construct_counts = {c: 0 for c in REQUIRED_CONSTRUCTS}
    for r in all_rows:
        for c in r["constructs"]:
            if c in construct_counts:
                construct_counts[c] += 1
    domain_counts = {"one_element": 0, "two_element": 0, "three_element": 0,
                     "one_sort": 0, "two_sorts": 0}
    for idn, model, kind in interp_list:
        els = sum(len(v) for v in model.sorts.values())
        domain_counts["one_sort" if len(model.sorts) == 1 else "two_sorts"] += 1
        domain_counts[{"1": "one_element", "2": "two_element",
                       "3": "three_element"}.get(str(els), "three_element")] += 1
    n_true = sum(1 for r in all_rows if r["expected"])
    n_false = len(all_rows) - n_true
    manifest = _write_manifest(corpus, interp_list, all_rows)
    _write_summary(corpus, construct_counts, domain_counts, n_true, n_false)
    return {
        "interpretations": len(interp_list),
        "obligations": len(all_rows),
        "true": n_true, "false": n_false,
        "constructs": construct_counts, "domains": domain_counts,
        "manifest": manifest,
    }


def _write_manifest(corpus, interp_list, all_rows):
    lines = ["# qv-corpus manifest v1",
             "# seed: 0x%x" % SEED,
             "# interpretations: %d" % len(interp_list),
             "# obligations: %d" % len(all_rows)]
    data = []
    for idn, model, kind in interp_list:
        for fname in ("model.tsv", "obligations.tsv"):
            p = corpus / "interpretations" / idn / fname
            data.append((p.relative_to(corpus).as_posix(), digest_file(p),
                         len(p.read_text().splitlines())))
    for rel, sha, n in data:
        lines.append("\t".join(("file", rel, sha, str(n))))
    (corpus / "manifest.tsv").write_text("\n".join(lines) + "\n")
    return {"interpretations": len(interp_list), "obligations": len(all_rows)}


def _write_summary(corpus, construct_counts, domain_counts, n_true, n_false):
    lines = ["# qv-corpus summary v1", "# construct<TAB>count"]
    for c in REQUIRED_CONSTRUCTS:
        lines.append("\t".join((c, str(construct_counts[c]))))
    lines.append("# domain<TAB>count")
    for k, v in domain_counts.items():
        lines.append("\t".join((k, str(v))))
    lines.append("# truth<TAB>count")
    lines.append("\t".join(("true", str(n_true))))
    lines.append("\t".join(("false", str(n_false))))
    (corpus / "summary.tsv").write_text("\n".join(lines) + "\n")


# ============================================================ check
def _read_manifest(corpus):
    meta = {}
    files = {}
    for line in (corpus / "manifest.tsv").read_text().splitlines():
        if not line.strip():
            continue
        if line.startswith("#"):
            kv = line[2:].split(":", 1)
            if len(kv) == 2:
                meta[kv[0].strip()] = kv[1].strip()
            continue
        parts = line.split("\t")
        if parts and parts[0] == "file" and len(parts) == 4:
            files[parts[1]] = {"sha256": parts[2], "lines": int(parts[3])}
    return meta, files


def check(corpus):
    corpus = Path(corpus)
    problems = []
    meta, files = _read_manifest(corpus)
    # 1) verify every file hash + row count
    for rel, info in sorted(files.items()):
        p = corpus / rel
        if not p.exists():
            problems.append("missing file: %s" % rel)
            continue
        sha = digest_file(p)
        if sha != info["sha256"]:
            problems.append("hash mismatch: %s (have %s, manifest %s)"
                            % (rel, sha[:12], info["sha256"][:12]))
        n = len(p.read_text().splitlines())
        if n != info["lines"]:
            problems.append("row count mismatch: %s (have %d, manifest %d)"
                            % (rel, n, info["lines"]))
    # 2) per interpretation: recompute expected values; detect dup/missing ids
    interp_root = corpus / "interpretations"
    for d in sorted(interp_root.iterdir()):
        if not d.is_dir():
            continue
        idn = d.name
        model = model_from_tsv((d / "model.tsv").read_text())
        rows = obligations_of(corpus, idn)
        seen_ids = set()
        for r in rows:
            if r["id"] in seen_ids:
                problems.append("duplicate row id: %s" % r["id"])
            seen_ids.add(r["id"])
            recomputed = expected_truth(model, r["formula"])
            if recomputed != r["expected"]:
                problems.append("expected value changed: %s (file %s, recomputed %s)"
                                % (r["id"], "true" if r["expected"] else "false",
                                   "true" if recomputed else "false"))
        # ids must be unique within the interpretation
    return problems
# ============================================================ confirm
# The provenance wrapper lives in the sibling dev-env checkout. Derive it by
# walking up from this file to the checkout directory whose parent holds
# prover-devenv, so no machine path is embedded in the tracked tool and both
# the main checkout and a worktree resolve it.
def _find_run_wrapper():
    env = os.environ.get("QVCORPUS_RUN")
    if env:
        return env
    cur = HERE
    for _ in range(12):
        cand = cur.parent / "prover-devenv" / "run"
        if cand.exists() and os.access(str(cand), os.X_OK):
            return str(cand)
        if cur.parent == cur:
            break
        cur = cur.parent
    return None


def resolve_binary(solver, cli=None):
    if cli:
        p = Path(cli)
        return str(p) if p.is_file() else None
    env = {"cvc5": "AXIOM_BENCH_CVC5", "z3": "AXIOM_BENCH_Z3"}[solver]
    v = os.environ.get(env)
    if v and Path(v).is_file():
        return v
    try:
        import qbench
        return qbench.REFERENCE_BINARIES[solver]
    except Exception:
        return None


def binary_sha256(binary):
    return digest_file(binary) if binary else "unconfirmed"


def solver_version(binary, version_args):
    import subprocess
    if not binary:
        return None
    try:
        proc = subprocess.run([binary] + list(version_args), capture_output=True,
                              text=True, timeout=20)
        out = (proc.stdout or proc.stderr).strip().splitlines()
        return out[0] if out else None
    except Exception:
        return None


def parse_answer(stdout, returncode):
    lines = [l.strip() for l in stdout.strip().splitlines() if l.strip()]
    for l in reversed(lines):
        if l in ("sat", "unsat", "unknown"):
            return l
    if returncode in (137, 124) or (returncode is not None and returncode < 0):
        return "timeout"
    return "error"


def _solver_inner(binary, extra, script_path, core, timeout, vmem_kib):
    import shlex
    inner = "ulimit -v %d; timeout -s KILL %d" % (vmem_kib, timeout)
    if core is not None:
        inner += " taskset -c %d" % core
    inner += " " + shlex.quote(binary)
    if extra:
        inner += " " + " ".join(shlex.quote(x) for x in extra)
    inner += " " + shlex.quote(str(script_path))
    return inner


def _load_results(path):
    res = {}
    if path.exists():
        for line in path.read_text().splitlines():
            if not line.strip() or line.startswith("#"):
                continue
            parts = line.split("\t")
            if len(parts) >= 4:
                res[(parts[0], parts[1], parts[2])] = parts[3]
    return res


def confirm(corpus, log_dir, cvc5_bin=None, z3_bin=None, cores=None,
            timeout=None, vmem_kib=None):
    import subprocess
    run_wrapper = _find_run_wrapper()
    if not run_wrapper:
        raise RuntimeError(
            "provenance wrapper (prover-devenv/run) not found; set QVCORPUS_RUN "
            "or run from the checkout/worktree")
    if timeout is None:
        timeout = DEFAULT_TIMEOUT_SECONDS
    if vmem_kib is None:
        vmem_kib = DEFAULT_VMEM_KIB
    core_list = None
    if cores is not None:
        core_list = [int(x) for x in str(cores).split(",") if x.strip() != ""]
    corpus = Path(corpus)
    log_dir = Path(log_dir)
    scripts_dir = log_dir / "scripts"
    scripts_dir.mkdir(parents=True, exist_ok=True)
    results_path = log_dir / "results.tsv"
    results = _load_results(results_path)
    res_f = open(results_path, "a")
    res_f.write("# id\tscript\tsolver\tanswer\trc\twall\n") if results_path.stat().st_size == 0 else None
    res_f.flush()

    cvc5 = resolve_binary("cvc5", cvc5_bin)
    z3 = resolve_binary("z3", z3_bin)
    if not cvc5 or not z3:
        raise RuntimeError("solver binary not found (cvc5=%s z3=%s)" % (cvc5, z3))
    versions = {"cvc5": solver_version(cvc5, ["--version"]),
                "z3": solver_version(z3, ["--version"])}
    binaries = {"cvc5": cvc5, "z3": z3}
    interp_list = build_corpus()

    def append(oid, script, solver, ans, rc, wall):
        res_f.write("\t".join((oid, script, solver, ans, str(rc), "%.3f" % wall)) + "\n")
        res_f.flush()
        results[(oid, script, solver)] = ans

    def expected_for(exp, script):
        if script == "A":
            return "sat" if exp else "unsat"
        return "unsat" if exp else "sat"

    # iterate obligations in order; 4 runs side by side per obligation
    total_jobs = 0
    for i, (idn, model, kind) in enumerate(interp_list):
        rows = make_obligations(idn, model, i)
        for r in rows:
            oid = r["id"]
            exp = r["expected"]
            pa = scripts_dir / (oid + "_A.smt2")
            pb = scripts_dir / (oid + "_B.smt2")
            if not pa.exists():
                pa.write_text(pinning_script(model, r["formula"], negate=False))
            if not pb.exists():
                pb.write_text(pinning_script(model, r["formula"], negate=True))
            jobs = [
                ("A", "cvc5", cvc5, list(CVC5_FLAGS), pa),
                ("A", "z3", z3, [], pa),
                ("B", "cvc5", cvc5, list(CVC5_FLAGS), pb),
                ("B", "z3", z3, [], pb),
            ]
            procs = {}
            for job_index, (script, solver, binary, flags, spath) in enumerate(jobs):
                if (oid, script, solver) in results:
                    continue
                core = core_list[job_index % len(core_list)] if core_list else None
                inner = _solver_inner(binary, flags, spath, core, timeout, vmem_kib)
                procs[(script, solver)] = subprocess.Popen(
                    [run_wrapper, "bash", "-c", inner],
                    stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
            for (script, solver), p in procs.items():
                t0 = time.time()
                out, _err = p.communicate()
                wall = time.time() - t0
                ans = parse_answer(out, p.returncode)
                append(oid, script, solver, ans, p.returncode, wall)
                total_jobs += 1
            if i % 40 == 0:
                print("confirmed %d/%d interpretations" % (i + 1, len(interp_list)), flush=True)

    res_f.close()

    # determine confirmed + leftovers, then write the pruned tracked files
    leftovers = []
    kept_rows = []
    confirmed_total = 0
    for i, (idn, model, kind) in enumerate(interp_list):
        rows = make_obligations(idn, model, i)
        kept = []
        for r in rows:
            oid = r["id"]
            ok = True
            reasons = []
            for script in ("A", "B"):
                want = expected_for(r["expected"], script)
                for solver in ("cvc5", "z3"):
                    ans = results.get((oid, script, solver))
                    if ans != want:
                        ok = False
                        reasons.append("%s/%s=%s(want %s)" % (solver, script, ans, want))
            if ok:
                kept.append(r)
                confirmed_total += 1
            else:
                leftovers.append((idn, oid, r["expected"], "; ".join(reasons)))
        d = corpus / "interpretations" / idn
        if kept:
            ob_lines = ["\t".join((r["id"], r["formula"],
                                   "true" if r["expected"] else "false")) for r in kept]
            (d / "obligations.tsv").write_text("\n".join(ob_lines) + "\n")
        else:
            (d / "obligations.tsv").write_text("")
        kept_rows.extend(kept)
    _write_manifest_pruned(corpus, interp_list)
    _write_summary_pruned(corpus, interp_list, kept_rows)
    _write_leftovers(log_dir / "leftovers.tsv", leftovers)
    stats = {"confirmed": confirmed_total, "left_out": len(leftovers)}
    print("confirmed %d, left out %d" % (confirmed_total, len(leftovers)), flush=True)
    return stats, versions, results


def _write_leftovers(path, leftovers):
    lines = ["# id\tinterpretation\texpected\treason"]
    for idn, oid, exp, reason in leftovers:
        lines.append("\t".join((oid, idn, "true" if exp else "false", reason)))
    Path(path).write_text("\n".join(lines) + "\n")


def _write_manifest_pruned(corpus, interp_list):
    """Recompute the manifest over the current (pruned) tracked files."""
    lines = ["# qv-corpus manifest v1", "# seed: 0x%x" % SEED,
             "# interpretations: %d" % len(interp_list),
             "# obligations: %d" % _count_oblig(corpus)]
    for idn, model, kind in interp_list:
        for fname in ("model.tsv", "obligations.tsv"):
            p = corpus / "interpretations" / idn / fname
            data = p.read_text() if p.exists() else ""
            lines.append("\t".join(( "file", p.relative_to(corpus).as_posix(),
                                     digest_bytes(data.encode()),
                                     str(len(data.splitlines()) if data else 0))))
    (corpus / "manifest.tsv").write_text("\n".join(lines) + "\n")


def _count_oblig(corpus):
    n = 0
    for d in sorted((corpus / "interpretations").iterdir()):
        if not d.is_dir():
            continue
        p = d / "obligations.tsv"
        if p.exists():
            n += len([l for l in p.read_text().splitlines() if l.strip()])
    return n
def _write_summary_pruned(corpus, interp_list, kept_rows):
    construct_counts = {c: 0 for c in REQUIRED_CONSTRUCTS}
    for r in kept_rows:
        for c in r["constructs"]:
            if c in construct_counts:
                construct_counts[c] += 1
    domain_counts = {"one_element": 0, "two_element": 0, "three_element": 0,
                     "one_sort": 0, "two_sorts": 0}
    for idn, model, kind in interp_list:
        els = sum(len(v) for v in model.sorts.values())
        domain_counts["one_sort" if len(model.sorts) == 1 else "two_sorts"] += 1
        domain_counts[{"1": "one_element", "2": "two_element",
                       "3": "three_element"}.get(str(els), "three_element")] += 1
    n_true = sum(1 for r in kept_rows if r["expected"])
    n_false = len(kept_rows) - n_true
    _write_summary(corpus, construct_counts, domain_counts, n_true, n_false)


# ============================================================ CLI
def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[1])
    sub = parser.add_subparsers(dest="mode")
    g = sub.add_parser("generate")
    g.add_argument("--corpus", default=str(DEFAULT_CORPUS))
    c = sub.add_parser("check")
    c.add_argument("--corpus", default=str(DEFAULT_CORPUS))
    cf = sub.add_parser("confirm")
    cf.add_argument("--corpus", default=str(DEFAULT_CORPUS))
    cf.add_argument("--log-dir", required=True)
    cf.add_argument("--cvc5", default=None)
    cf.add_argument("--z3", default=None)
    cf.add_argument("--cores", default=None,
                    help="comma list of CPU cores to pin each side-by-side run "
                         "to (default: no pinning)")
    cf.add_argument("--timeout", type=int, default=DEFAULT_TIMEOUT_SECONDS,
                    help="per-run timeout in seconds (default %d)"
                         % DEFAULT_TIMEOUT_SECONDS)
    cf.add_argument("--vmem-kib", type=int, default=DEFAULT_VMEM_KIB,
                    help="per-run address-space limit in KiB (default %d)"
                         % DEFAULT_VMEM_KIB)
    args = parser.parse_args(argv)

    if args.mode == "generate":
        stats = generate(args.corpus)
        print("generated %d interpretations, %d obligations (%d true, %d false)"
              % (stats["interpretations"], stats["obligations"],
                 stats["true"], stats["false"]))
        print("constructs:")
        for k, v in stats["constructs"].items():
            print("  %-12s %d %s" % (k, v, "OK" if v >= MIN_CONSTRUCT else "SHORT"))
        print("domains:")
        for k, v in stats["domains"].items():
            print("  %-12s %d" % (k, v))
        return 0
    if args.mode == "check":
        problems = check(args.corpus)
        if problems:
            for p in problems:
                print("PROBLEM:", p)
            print("%d problem(s)" % len(problems))
            return 1
        print("check OK")
        return 0
    if args.mode == "confirm":
        try:
            stats, versions, results = confirm(
                args.corpus, args.log_dir, cvc5_bin=args.cvc5, z3_bin=args.z3,
                cores=args.cores, timeout=args.timeout, vmem_kib=args.vmem_kib)
        except RuntimeError as e:
            print("confirm: %s" % e)
            return 2
        print("versions: cvc5=%s z3=%s" % (versions["cvc5"], versions["z3"]))
        print("cvc5 sha256 %s" % binary_sha256(resolve_binary("cvc5", args.cvc5)))
        print("z3   sha256 %s" % binary_sha256(resolve_binary("z3", args.z3)))
        print("confirmed %d, left out %d" % (stats["confirmed"], stats["left_out"]))
        return 0
    parser.print_help()
    return 2


if __name__ == "__main__":
    sys.exit(main())
