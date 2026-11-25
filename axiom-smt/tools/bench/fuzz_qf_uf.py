#!/usr/bin/env python3
"""Differential and metamorphic QF_UF fuzzer for AxiomSMT.

Usage:
  fuzz_qf_uf.py [--axiom PATH] [--cases N] [--seed S] [--profile P] [--jobs J]
                [--timeout SEC] [--out DIR] [--batch N] [--no-minimize]
                [--minimize-budget SEC] [--minimize-per-signature K]
                [--yices PATH] [--z3 PATH] [--cvc5 PATH]
  fuzz_qf_uf.py campaign --cases N --out DIR [--resume] [--seed S] [--profile P]
                         [--jobs J] [--timeout SEC] [--audit-every N]
                         [--no-minimize] [--minimize-budget SEC]
                         [--minimize-per-signature K]
                         [--yices PATH] [--z3 PATH] [--cvc5 PATH]
  fuzz_qf_uf.py replay [--axiom PATH] [--timeout SEC] [--yices/--z3/--cvc5 PATH] PATH...
  fuzz_qf_uf.py replay --list FILE --out DIR [--axiom PATH] [--jobs J] [--timeout SEC]
  fuzz_qf_uf.py gen [--seed S] [--index I] [--profile P]

Case I of seed S is a well-sorted QF_UF script drawn from random.Random("S:I")
under a profile; the default, mixed, draws one of the first six per case, and
fold-args draws fold-core or fold-full:

  small        few symbols, shallow terms, one check
  medium       more sorts, symbols, definitions, and assertions
  large        10-22 assertions over up to 9 constants per sort
  eq-heavy     equality chains, function orbits, small classes, distinct blocks
  bool-heavy   Boolean connectives and Boolean arguments and results of functions
  incremental  push/pop, check-sat-assuming, reset, get-model/get-value per check
  fold-core    a Boolean term beside its fold spellings ((= X true), (not (not X)),
               a define-fun, ...) as arguments of one function, range constraints
               over interchangeable constants, one check or push/pop; only not,
               and, or, distinct, and binary =, the operators under which a
               certify build breaks symmetries
  fold-full    fold-core with every operator and fold spelling

Assertions hold in a planted interpretation unless the generator deliberately
twists one, which keeps sat and unsat answers balanced. Pinned cvc5 and Z3 must
agree on every check. Yices2 is diagnostic only. AxiomSMT runs the script with
model queries kept only after checks the references answered sat, and Z3
re-checks each returned model and value list against the declarations,
assertions, and assumptions in scope, with abstract values declared as
pairwise-distinct constants; cvc5 confirms any refutation.

Each generated script also receives every applicable named same-status
transformation. Their identities and checked side conditions are included in
failure records.

A wrong or unknown answer, an error or unsupported response, a crash, a bad
model, or a reference-solver error or disagreement fails the case; an AxiomSMT
timeout counts as slow and prints a SLOW line whose arguments `gen` accepts to
regenerate the script. A failing case is delta-debugged at command, assertion,
and term level while its failure signature persists, and written to --out as
NAME.smt2 (the minimized script as given to AxiomSMT), NAME.orig.smt2 (the
generated script), and NAME.json. `replay` re-runs .smt2 reproducers or
directories of them. `replay --list FILE --out DIR` reads JSONL FuzzCase records,
regenerates queries without query_base64, verifies their identities, and writes
campaign-format cases.jsonl and failure bundles. It checks every applicable
metamorph, compares recorded expected statuses with current references, and
fails on every non-clean classification. An exception inside the fuzzer is printed as TOOL-ERROR
and counted under tool. One summary line is printed per batch; the exit status
is 1 when any case or reproducer fails.

Solver paths default to REFERENCE_BINARIES, so AXIOM_BENCH_YICES,
AXIOM_BENCH_Z3, and AXIOM_BENCH_CVC5 override them.
"""

import argparse
import base64
import copy
import dataclasses
from dataclasses import dataclass, field
import json
import math
import os
import random
import re
import signal
import shutil
import subprocess
import sys
import tempfile
import threading
import time
import traceback
from collections import Counter, namedtuple
from pathlib import Path

import fuzz_harness as harness
from fuzz_harness import FuzzCase, GeneratorIdentity, PlannedCase, bounded_map
import qbench

REFERENCE_BINARIES = harness.default_reference_binaries(qbench.DATA, qbench.REFERENCE_BINARIES)

HERE = Path(__file__).resolve().parent
DEFAULT_AXIOM = HERE.parents[1] / "target/release/axiom-smt"
CHECKS = ("check-sat", "check-sat-assuming")
MODEL_QUERIES = ("get-model", "get-value")
SYMBOL_DECLARATIONS = ("declare-fun", "declare-const", "define-fun")
USER_DECLARATIONS = (*SYMBOL_DECLARATIONS, "declare-sort")
ANSWERS = ("sat", "unsat", "unknown")
DECIDED = ("sat", "unsat")
BOOLEAN_RESULTS = ("not", "and", "or", "xor", "=>", "=", "distinct")
NARY = ("and", "or", "xor", "=>", "=", "distinct")
RESERVED = {"let", "par", "!", "_", "as", "exists", "forall", "match"}
TOKEN = re.compile(r'\s+|;[^\n]*|(\|[^|]*\||"(?:[^"]|"")*"|[()]|[^\s()|";]+)')
SIMPLE_SYMBOL = re.compile(r"[A-Za-z~!@$%^&*_+=<>.?/-][0-9A-Za-z~!@$%^&*_+=<>.?/-]*\Z")
PANIC = re.compile(r"panicked at ([^\s:]+):(\d+)")
POOL_LIMIT = 16
POOL_TERM_CHARS = 120
CAMPAIGN_AUDIT_EVERY = 1000
CATEGORIES = ("agree", "disagree", "model", "error", "reference", "tool", "slow", "undetermined")
FAILING = ("disagree", "model", "error", "reference", "tool")
KIND_CATEGORY = {
    "wrong-answer": "disagree", "unknown": "disagree",
    "model-invalid": "model", "values-invalid": "model", "model-malformed": "model",
    "model-check-error": "model", "model-unvalidated": "model",
    "error": "error", "protocol": "error", "crash": "error",
    "reference-error": "reference", "reference-disagreement": "reference",
}

BASE_PROFILE = {
    "sorts": (1, 2), "consts": (2, 4), "bools": (1, 3), "funs": (1, 3), "arity": (1, 2),
    "defs": (0, 1), "asserts": (2, 5), "depth": (1, 3), "steps": (0, 0), "restart": 0,
    "early_leaf": 0.25, "bool_arg": 0.25, "bool_result": 0.35, "bool_equality": 0.2,
    "endomorphism": 0.5, "constant_free_sort": 0.15,
    "shared_subterm": 0.25, "named": 0.15, "reuse_retired_name": 0.3, "twist": 0.2,
    "check_sat_assuming": 0.1, "get_model": 0.4, "get_value": 0.4, "binary_equality": 0.7,
    "templates": {"random": 4, "chain": 2, "iterate": 1, "classes": 1, "boolarg": 1,
                  "ite": 1, "distinct": 1, "letchain": 1},
    "bool_ops": {"=": 3, "distinct": 1, "app": 2, "not": 1, "and": 1.5, "or": 1.5, "xor": 1,
                 "=>": 1, "ite": 1, "let": 0.5},
    "term_ops": {"app": 4, "ite": 1, "let": 0.3},
}
FOLD_PROFILE = BASE_PROFILE | {
    "consts": (1, 3), "bools": (2, 4), "funs": (2, 4), "arity": (1, 3), "defs": (0, 2),
    "steps": (0, 6), "restart": 0.1, "bool_arg": 0.7, "bool_result": 0.5}
PROFILES = {
    "small": BASE_PROFILE,
    "medium": BASE_PROFILE | {
        "sorts": (1, 3), "consts": (3, 6), "bools": (2, 4), "funs": (2, 5), "arity": (1, 3),
        "defs": (0, 3), "asserts": (4, 9), "depth": (2, 4)},
    "eq-heavy": BASE_PROFILE | {
        "sorts": (1, 3), "consts": (3, 7), "bools": (1, 2), "funs": (2, 4), "arity": (1, 3),
        "asserts": (4, 9), "bool_arg": 0.15, "bool_result": 0.2, "endomorphism": 0.9,
        "templates": {"random": 2, "chain": 4, "iterate": 3, "classes": 3, "boolarg": 1,
                      "ite": 2, "distinct": 3, "letchain": 1},
        "bool_ops": {"=": 6, "distinct": 2, "app": 2, "not": 1, "and": 1, "or": 1, "xor": 0.3,
                     "=>": 0.5, "ite": 0.5, "let": 0.5}},
    "bool-heavy": BASE_PROFILE | {
        "bools": (3, 6), "funs": (2, 4), "arity": (1, 3), "asserts": (3, 7), "depth": (2, 4),
        "bool_arg": 0.5, "bool_result": 0.6,
        "templates": {"random": 5, "chain": 1, "iterate": 0.5, "classes": 0.5, "boolarg": 3,
                      "ite": 2, "distinct": 0.5, "letchain": 1},
        "bool_ops": {"=": 1.5, "distinct": 0.5, "app": 3, "not": 2, "and": 2, "or": 2, "xor": 2,
                     "=>": 2, "ite": 2, "let": 1}},
    "incremental": BASE_PROFILE | {
        "sorts": (1, 3), "consts": (2, 5), "bools": (2, 4), "funs": (1, 4), "arity": (1, 3),
        "defs": (0, 2), "asserts": (1, 3), "steps": (4, 12), "restart": 0.3, "twist": 0.3,
        "check_sat_assuming": 0.4, "get_model": 0.5, "get_value": 0.5},
    "large": BASE_PROFILE | {
        "sorts": (1, 3), "consts": (4, 9), "bools": (2, 5), "funs": (3, 7), "arity": (1, 3),
        "defs": (0, 3), "asserts": (10, 22), "depth": (2, 4), "twist": 0.06},
    "fold-core": FOLD_PROFILE | {
        "binary_equality": 1,
        "templates": {"foldarg": 6, "random": 2, "classes": 0.5, "distinct": 0.5, "letchain": 0.5},
        "bool_ops": {"=": 2, "distinct": 1, "app": 3, "not": 1, "and": 3, "or": 2, "let": 0.5, "fold": 2},
        "term_ops": {"app": 4, "let": 0.3}},
    "fold-full": FOLD_PROFILE | {
        "templates": {"foldarg": 6, "random": 2, "boolarg": 1, "ite": 1, "classes": 0.5, "distinct": 0.5,
                      "letchain": 0.5},
        "bool_ops": {"=": 1.5, "distinct": 0.5, "app": 3, "not": 1, "and": 3, "or": 2, "xor": 1,
                     "=>": 1, "ite": 2, "let": 0.5, "fold": 2}},
}
SINGLE_CHECK_PROFILES = tuple(name for name, profile in PROFILES.items() if profile["steps"] == (0, 0))
MIXTURES = {
    "mixed": {"small": 3, "medium": 2, "eq-heavy": 2, "bool-heavy": 2, "incremental": 3, "large": 1},
    "fold-args": {"fold-core": 1, "fold-full": 1},
}
GENERATOR = GeneratorIdentity("qf_uf", "1")
METAMORPH_VERSION = "1"
# Spellings of a Boolean term that fold to it, and to its negation.
FOLD_SAME = (
    "(= {x} true)", "(= true {x})", "(not (not {x}))", "(and {x} true)", "(and true {x})", "(or {x} false)",
    "(distinct {x} false)", "(distinct false {x})", "(xor {x} false)", "(=> true {x})", "(ite {x} true false)",
    "(= (not {x}) false)", "(= false (not {x}))")
FOLD_NEGATED = (
    "(= {x} false)", "(= false {x})", "(not {x})", "(distinct {x} true)", "(distinct true {x})",
    "(xor {x} true)", "(=> {x} false)", "(ite {x} false true)", "(= (not {x}) true)", "(= true (not {x}))")

METAMORPH_SIDE_CONDITIONS = {
    "alpha-renaming": (
        "the renamed declared symbol is not a binder or assertion name and the replacement is fresh"
    ),
    "assertion-reordering": "the two assertions are adjacent in the same stack frame",
    "assertion-duplication": "the duplicated assertion has no :named annotation",
    "equality-symmetry": "the input is well-sorted QF_UF and the equality has at least two operands",
    "double-negation": "the transformed term is the Boolean body of an assertion",
    "fresh-boolean-alias": (
        "the alias is fresh and replaces an unannotated ground Boolean assertion in the same frame"
    ),
}

Run = namedtuple("Run", "out err code timed_out stdout stderr argv")


def pick(rng, weights):
    names = [name for name, weight in weights.items() if weight > 0]
    return rng.choices(names, weights=[weights[name] for name in names])[0]


class CaseGenerator:
    """Builds one script; every assertion not marked as a twist holds in a planted interpretation."""

    def __init__(self, rng, profile):
        self.rng = rng
        self.p = PROFILES[profile]
        self.lines = []
        self.counter = 0
        self.sort_count = 0
        self.models = False
        self.values = {}
        self.tables = {}
        self.macros = {}
        self.clear()

    def clear(self):
        self.sorts = []
        self.domain = {}
        self.nullary = {"Bool": []}
        self.functions = []
        self.pool = {"Bool": []}
        self.names = set()
        self.retired = []
        self.saved = []

    def build(self):
        p, rng = self.p, self.rng
        self.models = rng.random() < 0.85
        self.header(rng.random() < 0.9)
        self.populate()
        for _ in range(rng.randint(*p["steps"])):
            self.step()
        if self.saved and rng.random() < 0.5:
            self.check()
            self.pop(len(self.saved))
        self.check()
        if rng.random() < 0.9:
            self.lines.append("(exit)")
        return "\n".join(self.lines) + "\n"

    def header(self, set_logic):
        if self.models:
            self.lines.append("(set-option :produce-models true)")
        if set_logic:
            self.lines.append("(set-logic QF_UF)")

    def restart(self):
        # Sort and symbol names stay fresh: Z3 keeps declarations across reset-assertions.
        if self.rng.random() < 0.5:
            self.lines.append("(reset-assertions)")
        else:
            self.lines.append("(reset)")
            self.header(True)
        self.clear()
        self.populate()

    def populate(self):
        p, rng = self.p, self.rng
        for _ in range(rng.randint(*p["sorts"])):
            self.declare_sort()
        for sort in self.sorts:
            for _ in range(rng.randint(*p["consts"])):
                self.declare_const(sort)
        for _ in range(rng.randint(*p["bools"])):
            self.declare_const("Bool")
        for _ in range(rng.randint(*p["funs"])):
            self.declare_function()
        if rng.random() < p["constant_free_sort"]:
            populated = self.sorts + ["Bool"]
            self.declare_sort()
            for _ in range(rng.randint(1, 2)):
                self.declare_function([rng.choice(populated) for _ in range(rng.randint(1, 2))], self.sorts[-1])
        if rng.random() < p["endomorphism"]:
            sort = rng.choice(self.sorts)
            extra = [] if rng.random() < 0.7 else [self.pick_sort(p["bool_arg"])]
            self.declare_function([sort] + extra, sort)
        for _ in range(rng.randint(*p["defs"])):
            self.define_function()
        for _ in range(rng.randint(*p["asserts"])):
            self.assertion()

    def fresh(self, prefix):
        if self.retired and self.rng.random() < self.p["reuse_retired_name"]:
            name = self.retired.pop(self.rng.randrange(len(self.retired)))
        else:
            self.counter += 1
            name = f"{prefix}{self.counter}"
        self.names.add(name)
        for interpretation in (self.values, self.tables, self.macros):
            interpretation.pop(name, None)
        return name

    def pick_sort(self, bool_probability):
        return "Bool" if self.rng.random() < bool_probability else self.rng.choice(self.sorts)

    def twist(self):
        return self.rng.random() < self.p["twist"]

    def random_value(self, sort):
        return self.rng.random() < 0.5 if sort == "Bool" else self.rng.randrange(self.domain[sort])

    def declare_sort(self):
        name = f"U{self.sort_count}"
        self.sort_count += 1
        self.lines.append(f"(declare-sort {name} 0)")
        self.sorts.append(name)
        self.domain[name] = self.rng.choice((1, 2, 2, 3, 3, 4))
        self.nullary[name] = []
        self.pool[name] = []

    def declare_const(self, sort, pooled=True):
        """Declares a constant and returns its name; one that is not pooled is never drawn as a leaf."""
        name = self.fresh("p" if sort == "Bool" else "abcdeghijk"[self.sorts.index(sort) % 10])
        if self.rng.random() < 0.2:
            self.lines.append(f"(declare-fun {name} () {sort})")
        else:
            self.lines.append(f"(declare-const {name} {sort})")
        if pooled:
            self.nullary[sort].append(name)
        self.values[name] = self.random_value(sort)
        return name

    def declare_function(self, args=None, result=None):
        p = self.p
        if args is None:
            args = [self.pick_sort(p["bool_arg"]) for _ in range(self.rng.randint(*p["arity"]))]
        if result is None:
            result = self.pick_sort(p["bool_result"])
        name = self.fresh("f")
        self.lines.append(f"(declare-fun {name} ({' '.join(args)}) {result})")
        self.functions.append((name, tuple(args), result))
        self.tables[name] = ({}, result)

    def define_function(self):
        rng, p = self.rng, self.p
        arity = rng.choice([0, 0] + list(range(1, p["arity"][1] + 1)))
        params = [(f"x{i}", self.pick_sort(p["bool_arg"])) for i in range(arity)]
        result = self.pick_sort(0.5)
        self.define(params, result, self.term(result, rng.randint(1, p["depth"][1]), dict(params)))

    def define(self, params, result, body):
        name = self.fresh("m")
        signature = " ".join(f"({x} {sort})" for x, sort in params)
        self.lines.append(f"(define-fun {name} ({signature}) {result} {body})")
        if params:
            self.functions.append((name, tuple(sort for _, sort in params), result))
        else:
            self.nullary[result].append(name)
        self.macros[name] = ([x for x, _ in params], parse(body)[0][0])
        return name

    def evaluate(self, tree, env):
        if isinstance(tree, str):
            if tree in ("true", "false"):
                return tree == "true"
            if tree in env:
                return env[tree]
            if tree in self.macros:
                return self.evaluate(self.macros[tree][1], {})
            return self.values[tree]
        op = tree[0]
        if op == "let":
            inner = dict(env)
            for name, value in tree[1]:
                inner[name] = self.evaluate(value, env)
            return self.evaluate(tree[2], inner)
        if op == "!":
            return self.evaluate(tree[1], env)
        if op == "ite":
            return self.evaluate(tree[2] if self.evaluate(tree[1], env) else tree[3], env)
        values = [self.evaluate(arg, env) for arg in tree[1:]]
        if op == "not":
            return not values[0]
        if op == "and":
            return all(values)
        if op == "or":
            return any(values)
        if op == "xor":
            return sum(values) % 2 == 1
        if op == "=>":
            result = values[-1]
            for value in reversed(values[:-1]):
                result = not value or result
            return result
        if op == "=":
            return all(value == values[0] for value in values)
        if op == "distinct":
            return len(set(values)) == len(values)
        if op in self.macros:
            params, body = self.macros[op]
            return self.evaluate(body, dict(zip(params, values)))
        graph, result = self.tables[op]
        key = tuple(values)
        if key not in graph:
            graph[key] = self.random_value(result)
        return graph[key]

    def value_of(self, text):
        return self.evaluate(parse(text)[0][0], {})

    def snapshot(self):
        return ({sort: list(names) for sort, names in self.nullary.items()}, list(self.functions),
                {sort: list(terms) for sort, terms in self.pool.items()}, set(self.names))

    def push(self, levels):
        self.lines.append(f"(push {levels})")
        self.saved.extend(self.snapshot() for _ in range(levels))

    def pop(self, levels):
        self.lines.append(f"(pop {levels})")
        nullary, functions, pool, names = self.saved[-levels]
        del self.saved[-levels:]
        self.retired.extend(sorted(self.names - names))
        self.nullary, self.functions, self.pool, self.names = nullary, functions, pool, names

    def step(self):
        rng = self.rng
        action = pick(rng, {"assert": 4, "check": 3.5, "declare": 1.5, "restart": self.p["restart"],
                            "push": 2 if len(self.saved) < 4 else 0, "pop": 3 if self.saved else 0})
        if action == "restart":
            self.restart()
        elif action == "push":
            self.push(1 if rng.random() < 0.8 else 2)
        elif action == "pop":
            self.pop(rng.randint(1, min(2, len(self.saved))))
        elif action == "declare":
            kind = rng.randrange(3)
            if kind == 0:
                self.declare_const(self.pick_sort(0.4))
            elif kind == 1:
                self.declare_function()
            else:
                self.define_function()
        elif action == "assert":
            self.assertion()
        else:
            self.check()

    def check(self):
        rng = self.rng
        literals = self.nullary["Bool"]
        if literals and rng.random() < self.p["check_sat_assuming"]:
            chosen = rng.sample(literals, min(len(literals), rng.randint(1, 3)))
            parts = [x if self.value_of(x) != self.twist() else f"(not {x})" for x in chosen]
            if rng.random() < 0.1:
                parts.append(rng.choice(parts))
            self.lines.append(f"(check-sat-assuming ({' '.join(parts)}))")
        else:
            self.lines.append("(check-sat)")
        if self.models:
            queries = []
            if rng.random() < self.p["get_model"]:
                queries.append("(get-model)")
            if rng.random() < self.p["get_value"]:
                terms = [self.term(self.pick_sort(0.4), rng.randint(0, 2), {}, lets=False)
                         for _ in range(rng.randint(1, 4))]
                queries.append(f"(get-value ({' '.join(terms)}))")
            rng.shuffle(queries)
            self.lines.extend(queries)

    def assertion(self):
        template = pick(self.rng, self.p["templates"])
        for term, twist in getattr(self, "template_" + template)():
            if not twist and not self.value_of(term):
                term = f"(not {term})"
            if self.rng.random() < self.p["named"]:
                term = f"(! {term} :named {self.fresh('A')})"
            self.lines.append(f"(assert {term})")

    def leaf(self, sort, env):
        rng = self.rng
        bound = [name for name, bound_sort in env.items() if bound_sort == sort]
        if bound and rng.random() < 0.6:
            return rng.choice(bound)
        pool = self.pool[sort]
        if pool and rng.random() < self.p["shared_subterm"]:
            return rng.choice(pool)
        if sort == "Bool" and rng.random() < 0.08:
            return rng.choice(("true", "false"))
        names = [name for name in self.nullary[sort] if env.get(name, sort) == sort]
        if names:
            return rng.choice(names)
        if bound:
            return rng.choice(bound)
        if sort == "Bool":
            return rng.choice(("true", "false"))
        producers = [f for f in self.functions if f[2] == sort and all(s == "Bool" or self.nullary[s] for s in f[1])]
        name, args, _ = rng.choice(producers)
        return f"({name} {' '.join(self.leaf(s, env) for s in args)})"

    def term(self, sort, depth, env, lets=True):
        rng = self.rng
        if depth <= 0 or rng.random() < self.p["early_leaf"]:
            return self.leaf(sort, env)
        weights = dict(self.p["bool_ops"] if sort == "Bool" else self.p["term_ops"])
        results = [f for f in self.functions if f[2] == sort]
        if not results:
            weights["app"] = 0
        if not lets:
            weights["let"] = 0
        if not any(weights.values()):
            return self.leaf(sort, env)
        op = pick(rng, weights)
        below = depth - 1
        if op == "app":
            name, args, _ = rng.choice(results)
            text = f"({name} {' '.join(self.term(s, below, env, lets) for s in args)})"
        elif op == "ite":
            text = (f"(ite {self.term('Bool', below, env, lets)} {self.term(sort, below, env, lets)} "
                    f"{self.term(sort, below, env, lets)})")
        elif op == "let":
            text = self.let_term(sort, depth, env)
        elif op in ("=", "distinct"):
            compared = self.pick_sort(self.p["bool_equality"])
            binary = rng.random() < self.p["binary_equality"] or (op == "distinct" and compared == "Bool")
            count = 2 if binary else rng.randint(3, 4)
            text = f"({op} {' '.join(self.term(compared, below, env, lets) for _ in range(count))})"
        elif op == "not":
            text = f"(not {self.term('Bool', below, env, lets)})"
        elif op == "fold":
            text = self.spell(self.term("Bool", below, env, lets), FOLD_SAME + FOLD_NEGATED)
        else:
            count = 2 if rng.random() < 0.6 else rng.randint(3, 4)
            text = f"({op} {' '.join(self.term('Bool', below, env, lets) for _ in range(count))})"
        if not env and len(text) <= POOL_TERM_CHARS and len(self.pool[sort]) < POOL_LIMIT \
                and rng.random() < self.p["shared_subterm"]:
            self.pool[sort].append(text)
        return text

    def let_term(self, sort, depth, env):
        rng = self.rng
        bindings, inner, used = [], dict(env), set()
        for _ in range(1 if rng.random() < 0.7 else rng.randint(2, 3)):
            bound_sort = self.pick_sort(0.3)
            rebindable = [name for name in env if name.startswith("v") and name not in used]
            # Shared pool terms mention declared symbols, so those are only shadowed at their own sort.
            same_sort = [name for name in self.nullary[bound_sort] if name not in env and name not in used]
            if rebindable and rng.random() < 0.08:
                name = rng.choice(rebindable)
            elif same_sort and rng.random() < 0.03:
                name = rng.choice(same_sort)
            else:
                self.counter += 1
                name = f"v{self.counter}"
            used.add(name)
            bindings.append(f"({name} {self.term(bound_sort, depth - 1, env)})")
            inner[name] = bound_sort
        return f"(let ({' '.join(bindings)}) {self.term(sort, depth - 1, inner)})"

    def small_term(self, sort):
        return self.leaf(sort, {}) if self.rng.random() < 0.65 else self.term(sort, 1, {})

    def term_pair(self, sort):
        first = self.small_term(sort)
        for _ in range(6):
            second = self.small_term(sort)
            if second != first:
                break
        return first, second

    def term_with_value(self, sort, value, avoid):
        """Returns a small term with the planted value, preferring one not in avoid, and adds it to avoid."""
        fallback = None
        for _ in range(12):
            text = self.small_term(sort)
            if self.value_of(text) == value:
                fallback = fallback or text
                if text not in avoid:
                    break
        else:
            text = fallback or text
        avoid.add(text)
        return text

    def distinct_values(self, sort, count):
        values = list(range(self.domain[sort]))
        self.rng.shuffle(values)
        return [values[i % len(values)] for i in range(count)]

    def application(self, predicate):
        """Returns a wrapper placing a hole at a random argument position that satisfies predicate."""
        candidates = [f for f in self.functions if any(predicate(s) for s in f[1])]
        if not candidates:
            return None, None
        name, args, result = self.rng.choice(candidates)
        hole = self.rng.choice([i for i, s in enumerate(args) if predicate(s)])
        fixed = [None if i == hole else self.leaf(s, {}) for i, s in enumerate(args)]

        def apply(text):
            return f"({name} {' '.join(text if a is None else a for a in fixed)})"
        return apply, (args[hole], result)

    def context(self, sort, levels):
        wrappers = []
        for _ in range(levels):
            apply, sorts = self.application(lambda s, current=sort: s == current)
            if apply is None:
                break
            wrappers.append(apply)
            sort = sorts[1]

        def wrap(text):
            for apply in wrappers:
                text = apply(text)
            return text
        return wrap

    def template_random(self):
        return [(self.term("Bool", self.rng.randint(*self.p["depth"]), {}), self.twist())]

    def template_letchain(self):
        rng = self.rng
        env, bindings = {}, []
        for _ in range(rng.randint(2, 4)):
            self.counter += 1
            name, sort = f"v{self.counter}", self.pick_sort(0.25)
            bindings.append((name, self.term(sort, rng.randint(1, 2), env)))
            env[name] = sort
        text = self.term("Bool", rng.randint(1, 3), env)
        for name, value in reversed(bindings):
            text = f"(let (({name} {value})) {text})"
        return [(text, self.twist())]

    def template_chain(self):
        rng = self.rng
        sort = rng.choice(self.sorts)
        nodes = [self.small_term(sort)]
        target, seen = self.value_of(nodes[0]), set(nodes)
        nodes += [self.term_with_value(sort, target, seen) for _ in range(rng.randint(2, 5))]
        equalities = [f"(= {x} {y})" for x, y in zip(nodes, nodes[1:])]
        style = rng.randrange(4)
        if style == 0:
            out = [(e, False) for e in equalities]
        elif style == 1:
            out = [(f"(= {' '.join(nodes)})", False)]
        elif style == 2:
            out = [(f"(and {' '.join(equalities)})", False)]
        else:
            out = [(f"(=> {self.leaf('Bool', {})} {e})", False) for e in equalities]
        wrap = self.context(sort, rng.randint(0, 2))
        first, last = wrap(nodes[0]), wrap(nodes[-1])
        if self.twist():
            out.append((rng.choice((f"(not (= {first} {last}))", f"(distinct {first} {last})")), True))
        else:
            other = wrap(self.small_term(sort))
            out.append((rng.choice((f"(= {first} {last})", f"(distinct {first} {other})")), False))
        return out

    def template_iterate(self):
        rng = self.rng
        endomorphisms = [f for f in self.functions if f[2] != "Bool" and f[2] in f[1]]
        if not endomorphisms:
            return self.template_chain()
        name, args, sort = rng.choice(endomorphisms)
        hole = rng.choice([i for i, s in enumerate(args) if s == sort])
        fixed = [None if i == hole else self.leaf(s, {}) for i, s in enumerate(args)]
        base = self.leaf(sort, {})

        def power(k):
            text = base
            for _ in range(k):
                text = f"({name} {' '.join(text if a is None else a for a in fixed)})"
            return text
        orbit = [self.value_of(power(k)) for k in range(7)]
        pairs = [(i, j) for i in range(7) for j in range(i + 1, 7) if orbit[i] == orbit[j]]
        cycles = [pair for pair in pairs if pair[0] == 0]
        i, j = rng.choice(cycles or pairs)
        out = [(f"(= {power(j)} {power(i)})", False)]
        if self.twist():
            k = i + rng.randint(0, 2)
            out.append((f"(not (= {power(k)} {power(k + j - i)}))", True))
        else:
            unequal = [(a, b) for a in range(7) for b in range(a + 1, 7) if orbit[a] != orbit[b]]
            if unequal:
                a, b = rng.choice(unequal)
                out.append((f"(not (= {power(a)} {power(b)}))", False))
        return out

    def template_classes(self):
        rng = self.rng
        sort = rng.choice(self.sorts)
        count = rng.randint(2, 3)
        values = self.distinct_values(sort, count)
        seen = set()
        representatives = [self.term_with_value(sort, v, seen) for v in values]
        members = [self.term_with_value(sort, rng.choice(values), seen)
                   for _ in range(rng.randint(count, count + 2))]
        out = [(f"(or {' '.join(f'(= {m} {r})' for r in representatives)})", False) for m in members]
        if len(members) > count and self.twist():
            out.append((f"(distinct {' '.join(members[:count + 1])})", True))
        else:
            out.append((f"(distinct {' '.join(representatives)})", False))
        return out

    def template_distinct(self):
        rng = self.rng
        sort = rng.choice(self.sorts)
        count = rng.randint(2, max(2, min(5, self.domain[sort])))
        seen = set()
        terms = [self.term_with_value(sort, v, seen) for v in self.distinct_values(sort, count)]
        out = [(f"(distinct {' '.join(terms)})", False)]
        if self.twist():
            i, j = rng.sample(range(count), 2)
            middle = self.leaf(sort, {})
            out += [(f"(= {terms[i]} {middle})", True), (f"(= {middle} {terms[j]})", True)]
        return out

    def template_boolarg(self):
        rng = self.rng
        apply, _ = self.application(lambda s: s == "Bool")
        if apply is None:
            return self.template_random()
        if rng.random() < 0.4:
            sort = rng.choice(self.sorts)
            x, y = self.term_pair(sort)
            first, same = f"(= {x} {y})", f"(= {y} {x})"
        else:
            first = self.term("Bool", rng.randint(1, 2), {})
            same = rng.choice((f"(not (not {first}))", f"(ite {first} true false)",
                               f"(= {first} true)", f"(and {first} {first})", f"(or {first} false)",
                               f"(xor {first} false)", f"(=> (not {first}) false)",
                               f"(distinct {first} false)"))
        out = []
        aliases = [name for name in self.nullary["Bool"] if self.value_of(name) == self.value_of(first)]
        if aliases and rng.random() < 0.3:
            alias = rng.choice(aliases)
            out.append((f"(= {alias} {first})", False))
            first = alias
        if self.twist():
            out.append((f"(not (= {apply(first)} {apply(same)}))", True))
        else:
            out.append((f"(not (= {apply(first)} {apply(self.term('Bool', rng.randint(0, 2), {}))}))", False))
        return out

    def spell(self, term, spellings):
        """Spells term through one of the spellings whose operator the profile draws."""
        drawn = [s for s in spellings if self.p["bool_ops"].get(s[1:s.index(" ")])]
        return self.rng.choice(drawn).format(x=term)

    def fold(self, term, spellings):
        """Spells term as spell does, at times behind a define-fun of the spelling."""
        if self.rng.random() < 0.15:
            return f"({self.define([('x0', 'Bool')], 'Bool', self.spell('x0', spellings))} {term})"
        return self.spell(term, spellings)

    def template_foldarg(self):
        rng = self.rng
        apply, sorts = self.application(lambda s: s == "Bool")
        if apply is None:
            return self.template_random()
        for _ in range(4):
            x = self.term("Bool", rng.randint(1, 2), {})
            if x.startswith("("):
                break
        same = [x] + [self.fold(x, FOLD_SAME) for _ in range(rng.randint(1, 2))]
        if sorts[1] != "Bool" and rng.random() < 0.4:
            # Constants met nowhere else stay interchangeable, so the disjunction ranges over an orbit.
            constants = [self.declare_const(sorts[1], pooled=False) for _ in range(rng.randint(2, 3))]
            self.values[rng.choice(constants)] = self.value_of(apply(x))
            out = [(f"(or {' '.join(f'(= {apply(rng.choice(same))} {c})' for c in constants)})", False)]
            if self.twist():
                out += [(f"(not (= {apply(rng.choice(same))} {c}))", True) for c in constants]
            return out
        sites = [apply(s) for s in same] + [apply(self.fold(x, FOLD_NEGATED)), apply(rng.choice(("true", "false")))]
        if sorts[1] == "Bool":
            sites.append(apply(self.fold(rng.choice(sites), FOLD_SAME)))
        out = [(f"(= {' '.join(rng.sample(sites, 2))})", False) for _ in range(rng.randint(1, 3))]
        if sorts[1] == "Bool" and rng.random() < 0.5:
            out.append((rng.choice(sites), False))
        if self.twist():
            first, second = rng.sample(("true", "false"), 2)
            out += [(f"(not (= {apply(first)} {apply(same[1])}))", True),
                    (f"(not (= {apply(second)} {apply(x)}))", True)]
        return out

    def template_ite(self):
        rng = self.rng
        sort = self.pick_sort(0.3)
        apply, _ = self.application(lambda s: s == sort)
        if apply is None:
            return self.template_random()
        condition = self.term("Bool", rng.randint(0, 2), {})
        x, y = self.term_pair(sort)
        lifted = apply(f"(ite {condition} {x} {y})")
        if self.twist():
            return [(f"(not (= {lifted} (ite {condition} {apply(x)} {apply(y)})))", True)]
        return [(f"(not (= {lifted} (ite {condition} {apply(y)} {apply(x)})))", False)]


def generate(seed, index, profile):
    if profile in MIXTURES:
        profile = pick(random.Random(f"{seed}:{index}:profile"), MIXTURES[profile])
    return profile, CaseGenerator(random.Random(f"{seed}:{index}"), profile).build()


def tokens(text):
    position = 0
    while position < len(text):
        match = TOKEN.match(text, position)
        if not match:
            raise ValueError(f"bad token at offset {position}")
        position = match.end()
        if match.group(1):
            yield match.group(1)


def atom(token):
    if token.startswith("|") and SIMPLE_SYMBOL.match(token[1:-1]) and token[1:-1] not in RESERVED:
        return token[1:-1]
    return token


def parse(text):
    """Returns the complete top-level S-expressions and whether the text ends inside one."""
    stack, items = [], []
    for token in tokens(text):
        if token == "(":
            stack.append([])
        elif token == ")":
            if not stack:
                raise ValueError("unbalanced )")
            done = stack.pop()
            (stack[-1] if stack else items).append(done)
        else:
            (stack[-1] if stack else items).append(atom(token))
    return items, bool(stack)


def dump(tree):
    if isinstance(tree, list):
        return "(" + " ".join(dump(t) for t in tree) + ")"
    return tree


def render(commands):
    return "".join(dump(c) + "\n" for c in commands)


def head(tree):
    return tree[0] if isinstance(tree, list) and tree and isinstance(tree[0], str) else None


def numeral(command):
    return int(command[1]) if len(command) > 1 and str(command[1]).isdigit() else 1


def _case_commands(case):
    if case.logic != "QF_UF" or case.generator != GENERATOR:
        raise ValueError("QF_UF metamorph requires the registered QF_UF generator")
    commands, truncated = parse(case.query.decode())
    if truncated:
        raise ValueError("QF_UF metamorph requires a complete script")
    return commands


def _walk(tree):
    yield tree
    if isinstance(tree, list):
        for child in tree:
            yield from _walk(child)


def _contains(tree, value):
    return any(node == value for node in _walk(tree) if isinstance(node, str))


def _fresh_symbol(commands, prefix):
    occupied = {node for command in commands for node in _walk(command)
                if isinstance(node, str)}
    index = 0
    while f"{prefix}{index}" in occupied:
        index += 1
    return f"{prefix}{index}"


def _binder_and_assertion_names(commands):
    names = set()
    for command in commands:
        if head(command) == "define-fun" and len(command) >= 3:
            names.update(parameter[0] for parameter in command[2]
                         if isinstance(parameter, list) and parameter)
        for node in _walk(command):
            if head(node) == "let" and len(node) >= 2:
                names.update(binding[0] for binding in node[1]
                             if isinstance(binding, list) and binding)
            if head(node) == "!" and ":named" in node:
                position = node.index(":named")
                if position + 1 < len(node):
                    names.add(node[position + 1])
    return names


def _find_term_path(tree, predicate, path=()):
    if predicate(tree):
        return path
    if isinstance(tree, list):
        for index, child in enumerate(tree):
            found = _find_term_path(child, predicate, path + (index,))
            if found is not None:
                return found
    return None


def _term_at(tree, path):
    for index in path:
        if not isinstance(tree, list) or not 0 <= index < len(tree):
            raise ValueError("metamorph term path is absent")
        tree = tree[index]
    return tree


def _discover_metamorph(commands, name):
    if name == "alpha-renaming":
        blocked = _binder_and_assertion_names(commands)
        targets = [command[1] for command in commands
                   if head(command) in SYMBOL_DECLARATIONS
                   and len(command) > 1 and command[1] not in blocked]
        targets += [command[1] for command in commands
                    if head(command) == "declare-sort"
                    and len(command) > 1 and command[1] not in blocked]
        if targets:
            return {"target": targets[0], "replacement": _fresh_symbol(commands, "fuzz_alpha_")}
    elif name == "assertion-reordering":
        for index in range(len(commands) - 1):
            if head(commands[index]) == head(commands[index + 1]) == "assert":
                return {"left": index, "right": index + 1}
    elif name == "assertion-duplication":
        for index, command in enumerate(commands):
            if head(command) == "assert" and not _contains(command, ":named"):
                return {"command": index}
    elif name == "equality-symmetry":
        for index, command in enumerate(commands):
            if head(command) != "assert":
                continue
            path = _find_term_path(command[1], lambda term: head(term) == "=" and len(term) >= 3)
            if path is not None:
                return {"command": index, "path": list(path)}
    elif name == "double-negation":
        for index, command in enumerate(commands):
            if head(command) == "assert" and len(command) == 2:
                return {"command": index}
    elif name == "fresh-boolean-alias":
        for index, command in enumerate(commands):
            if head(command) == "assert" and len(command) == 2 \
                    and not _contains(command, ":named"):
                return {"command": index, "alias": _fresh_symbol(commands, "fuzz_alias_")}
    return None


def _apply_metamorph(commands, identity):
    parameters = json.loads(identity.parameters_json)
    expected = METAMORPH_SIDE_CONDITIONS.get(identity.name)
    if identity.version != METAMORPH_VERSION or parameters.pop("side_condition", None) != expected:
        raise ValueError("QF_UF metamorph identity differs")
    transformed = copy.deepcopy(commands)
    if identity.name == "alpha-renaming":
        target, replacement = parameters.get("target"), parameters.get("replacement")
        discovered = {command[1] for command in transformed
                      if head(command) in USER_DECLARATIONS
                      and len(command) > 1}
        occupied = {node for command in transformed for node in _walk(command)
                    if isinstance(node, str)}
        if target not in discovered or target in _binder_and_assertion_names(transformed) \
                or replacement in occupied:
            raise ValueError("alpha-renaming side condition failed")

        def rename(tree):
            if isinstance(tree, list):
                return [rename(child) for child in tree]
            return replacement if tree == target else tree

        transformed = [rename(command) for command in transformed]
    elif identity.name == "assertion-reordering":
        left, right = parameters.get("left"), parameters.get("right")
        if not isinstance(left, int) or right != left + 1 or right >= len(transformed) \
                or head(transformed[left]) != "assert" or head(transformed[right]) != "assert":
            raise ValueError("assertion-reordering side condition failed")
        transformed[left], transformed[right] = transformed[right], transformed[left]
    elif identity.name == "assertion-duplication":
        index = parameters.get("command")
        if not isinstance(index, int) or not 0 <= index < len(transformed) \
                or head(transformed[index]) != "assert" or _contains(transformed[index], ":named"):
            raise ValueError("assertion-duplication side condition failed")
        transformed.insert(index + 1, copy.deepcopy(transformed[index]))
    elif identity.name == "equality-symmetry":
        index, path = parameters.get("command"), parameters.get("path")
        if not isinstance(index, int) or not 0 <= index < len(transformed) \
                or head(transformed[index]) != "assert" or not isinstance(path, list):
            raise ValueError("equality-symmetry side condition failed")
        equality = _term_at(transformed[index][1], path)
        if head(equality) != "=" or len(equality) < 3:
            raise ValueError("equality-symmetry side condition failed")
        equality[1:] = reversed(equality[1:])
    elif identity.name == "double-negation":
        index = parameters.get("command")
        if not isinstance(index, int) or not 0 <= index < len(transformed) \
                or head(transformed[index]) != "assert" or len(transformed[index]) != 2:
            raise ValueError("double-negation side condition failed")
        body = transformed[index][1]
        if head(body) == "!" and len(body) >= 2:
            body[1] = ["not", ["not", body[1]]]
        else:
            transformed[index][1] = ["not", ["not", body]]
    elif identity.name == "fresh-boolean-alias":
        index, alias = parameters.get("command"), parameters.get("alias")
        occupied = {node for command in transformed for node in _walk(command)
                    if isinstance(node, str)}
        if not isinstance(index, int) or not 0 <= index < len(transformed) \
                or head(transformed[index]) != "assert" or len(transformed[index]) != 2 \
                or _contains(transformed[index], ":named") or alias in occupied:
            raise ValueError("fresh-boolean-alias side condition failed")
        body = transformed[index][1]
        transformed[index:index + 1] = [
            ["declare-const", alias, "Bool"],
            ["assert", ["=", alias, body]],
            ["assert", alias],
        ]
    else:
        raise ValueError(f"unknown QF_UF metamorph {identity.name}")
    return render(transformed).encode()


def metamorphic_cases(case):
    """Return every applicable named QF_UF same-status transformation."""
    commands = _case_commands(case)
    derived = []
    for name, side_condition in METAMORPH_SIDE_CONDITIONS.items():
        parameters = _discover_metamorph(commands, name)
        if parameters is None:
            continue
        identity = harness.MetamorphIdentity.create(
            name, METAMORPH_VERSION,
            parameters={**parameters, "side_condition": side_condition})
        derived.append(harness.MetamorphicCase.create(
            case, identity, _apply_metamorph(commands, identity)))
    return tuple(derived)


def rederive_metamorph(case, identity):
    """Reapply a recorded QF_UF metamorph after checking its side condition."""
    return harness.MetamorphicCase.create(
        case, identity, _apply_metamorph(_case_commands(case), identity))


def signature_of(command):
    kind = head(command)
    if kind == "declare-fun":
        return command[1], (tuple(dump(s) for s in command[2]), dump(command[3]))
    if kind == "declare-const":
        return command[1], ((), dump(command[2]))
    if kind == "define-fun":
        return command[1], (tuple(dump(p[1]) for p in command[2]), dump(command[3]))
    return None


def active_scopes(commands):
    """Yields (index, command, active commands) with the declarations and assertions in scope before it."""
    frames = [[]]
    global_declarations = False
    for index, command in enumerate(commands):
        yield index, command, [c for frame in frames for c in frame]
        kind = head(command)
        if kind in USER_DECLARATIONS:
            frames[0 if global_declarations else -1].append(command)
        elif kind == "assert":
            frames[-1].append(command)
        elif kind == "set-option" and len(command) == 3 \
                and command[1] == ":global-declarations" and command[2] in ("true", "false"):
            global_declarations = command[2] == "true"
        elif kind == "push":
            frames.extend([] for _ in range(numeral(command)))
        elif kind == "pop":
            for _ in range(numeral(command)):
                if len(frames) > 1:
                    frames.pop()
        elif kind == "reset":
            frames = [[]]
            global_declarations = False
        elif kind == "reset-assertions":
            frames = [[c for c in frames[0] if head(c) in USER_DECLARATIONS]
                      if global_declarations else []]


def signatures(active):
    return dict(signature_of(c) for c in active if head(c) in SYMBOL_DECLARATIONS)


def strip_name(term):
    return term[1] if head(term) == "!" else term


def is_error(item):
    return item == "unsupported" or head(item) == "error"


def error_message(item):
    return "unsupported" if item == "unsupported" else " ".join(dump(x) for x in item[1:])


def normalized(message):
    text = re.sub(r"\S*\.smt2", "FILE", message)
    text = re.sub(r'""[^"]*""', '""S""', text)
    return re.sub(r"\d+", "N", text)[:240]


def reference_commands(commands):
    kept = [c for c in commands if head(c) not in MODEL_QUERIES]
    position = next((i for i, c in enumerate(kept) if head(c) not in ("set-option", "set-info")), len(kept))
    if position < len(kept) and head(kept[position]) == "set-logic":
        return kept
    # yices-smt2 requires set-logic before declarations; AxiomSMT defaults to QF_UF.
    return kept[:position] + [["set-logic", "QF_UF"]] + kept[position:]


def check_queries(commands):
    """Project each active check into one standalone status-only query."""
    for _, command, active in active_scopes(commands):
        if head(command) in CHECKS:
            yield render(reference_commands(active + [command, ["exit"]]))


def axiom_commands(commands, expected):
    kept, last, check = [["set-option", ":produce-models", "true"]], None, 0
    for position, command in enumerate(commands):
        kind = head(command)
        if kind in CHECKS:
            last = expected[check] if check < len(expected) else None
            check += 1
        elif kind in MODEL_QUERIES:
            # get-model and get-value are valid only directly after a sat check.
            if last != "sat":
                continue
        else:
            last = None
        kept.append(command)
        if kind == "reset":
            kept.append(["set-option", ":produce-models", "true"])
        if kind in CHECKS and last == "sat":
            # Inspect only this check's following observation commands.
            following, has_model = position + 1, False
            while following < len(commands) and head(commands[following]) in MODEL_QUERIES:
                if head(commands[following]) == "get-model":
                    has_model = True
                    break
                following += 1
            if not has_model:
                kept.append(["get-model"])
    return kept


class AbstractValues:
    def __init__(self):
        self.names = {}

    def lift(self, tree):
        if isinstance(tree, list):
            if len(tree) == 3 and tree[0] == "as" and isinstance(tree[1], str) and tree[1].startswith("@"):
                key = (tree[1], dump(tree[2]))
                if key not in self.names:
                    self.names[key] = f"fuzz_av{len(self.names)}"
                return self.names[key]
            return [self.lift(t) for t in tree]
        if tree.startswith("@"):
            raise ValueError(f"abstract value {tree} has no sort")
        return tree

    def declarations(self):
        lines, by_sort = [], {}
        for (_, sort), name in self.names.items():
            lines.append(f"(declare-const {name} {sort})")
            by_sort.setdefault(sort, []).append(name)
        lines += [f"(assert (distinct {' '.join(names)}))" for names in by_sort.values() if len(names) > 1]
        return lines


def model_entries(model, declared):
    if not isinstance(model, list):
        return None, "get-model response is not a list"
    entries = {}
    for entry in model:
        if not (isinstance(entry, list) and len(entry) == 5 and entry[0] == "define-fun"
                and isinstance(entry[1], str) and isinstance(entry[2], list)
                and all(isinstance(p, list) and len(p) == 2 for p in entry[2])):
            return None, f"unexpected model entry {dump(entry)[:160]}"
        name = entry[1]
        if name not in declared:
            return None, f"model defines {name}, which is not a declared symbol in scope"
        if name in entries:
            return None, f"model defines {name} twice"
        signature = (tuple(dump(p[1]) for p in entry[2]), dump(entry[3]))
        if signature != declared[name]:
            return None, f"model gives {name} signature {signature}, declared {declared[name]}"
        entries[name] = entry
    missing = [name for name in declared if name not in entries]
    if missing:
        return None, f"model omits {' '.join(missing)}"
    return entries, None


def dependency_order(entries):
    order, state = [], {}

    def symbols(tree):
        return {s for t in tree for s in symbols(t)} if isinstance(tree, list) else {tree}

    def visit(name):
        if state.get(name) == 2:
            return True
        if state.get(name) == 1:
            return False
        state[name] = 1
        entry = entries[name]
        parameters = {p[0] for p in entry[2]}
        for dependency in sorted((symbols(entry[4]) - parameters) & set(entries)):
            if not visit(dependency):
                return False
        state[name] = 2
        order.append(name)
        return True
    return order if all(visit(name) for name in entries) else None


def failure(kind, signature, check=None, observed=None, expected=None, detail=""):
    return {"kind": kind, "category": KIND_CATEGORY[kind], "signature": signature, "check": check,
            "observed": observed, "expected": expected, "detail": detail[:2000]}


class Evaluator:
    def __init__(self, argv, timeout, scratch, specs=None):
        self.argv = argv
        self.timeout = timeout
        self.scratch = scratch
        self.specs = specs or {}
        self.oracle = None
        if set(harness.REQUIRED_REFERENCES) <= set(self.specs):
            self.oracle = harness.StrictOracle(
                {name: self.specs[name] for name in harness.REQUIRED_REFERENCES})

    def references(self, commands):
        return harness.REQUIRED_REFERENCES

    def run(self, solver, text):
        with tempfile.NamedTemporaryFile("w", suffix=".smt2", dir=self.scratch, delete=False) as f:
            f.write(text)
        argv = self.argv[solver] + [f.name]
        try:
            proc = subprocess.run(argv, stdin=subprocess.DEVNULL,
                                  capture_output=True, timeout=self.timeout)
            return Run(proc.stdout.decode("utf-8", "replace"), proc.stderr.decode("utf-8", "replace"),
                       proc.returncode, False, proc.stdout, proc.stderr, tuple(argv))
        except subprocess.TimeoutExpired as expired:
            stdout, stderr = expired.stdout or b"", expired.stderr or b""
            out = stdout.decode("utf-8", "replace")
            # A killed solver can leave a partial last line.
            return Run(out[:out.rfind("\n") + 1], stderr.decode("utf-8", "replace"),
                       None, True, stdout, stderr, tuple(argv))
        finally:
            os.unlink(f.name)

    def reference_answers(self, solver, commands):
        answers, runs = [], []
        for text in check_queries(commands):
            run = self.run(solver, text)
            runs.append(run)
            try:
                items, truncated = parse(run.out)
            except ValueError as error:
                return None, f"unparsable output ({error}): {run.out[-300:]}", runs
            if run.timed_out:
                answers.append(None)
                continue
            if run.code != 0 or truncated or len(items) != 1:
                problem = f"exit {run.code} with {len(items)} answers: {run.err[-300:]}"
                return None, problem, runs
            item = items[0]
            if is_error(item):
                return None, error_message(item), runs
            if item not in ANSWERS:
                return None, f"unexpected response {dump(item)[:200]}", runs
            answers.append(item)
        return answers, None, runs

    def harness_outcome(self, solver, run, logical, *, malformed=False):
        """Adapt one projected QF_UF result to the shared outcome contract."""
        spec = self.specs[solver]
        status = "timeout" if run.timed_out else ("completed" if run.code == 0 else "crash")
        if spec.role == "candidate" and (malformed or (status == "completed" and logical not in ANSWERS)):
            status = "malformed"
        return harness.OutcomeRecord(
            spec.solver_id, spec.role, spec.binary_sha256, spec.config_sha256,
            run.argv, (), status, logical if status == "completed" else None,
            run.stdout, run.stderr, run.code, 0.0)

    def evaluate(self, text):
        commands, _ = parse(text)
        outcome = {"failures": [], "slow": False, "undetermined": False, "expected": [], "observed": [],
                   "models": 0, "axiom_script": None, "references": self.references(commands), "outvoted": []}
        answers, problems, reference_runs = {}, {}, {}
        for solver in outcome["references"]:
            answers[solver], problem, reference_runs[solver] = self.reference_answers(solver, commands)
            if problem:
                problems[solver] = problem
        outcome["reference_answers"] = answers
        outcome["reference_runs"] = reference_runs
        outcome["diagnostics"] = {}
        if "yices" in self.argv:
            diagnostic, problem, runs = self.reference_answers("yices", commands)
            outcome["diagnostics"]["yices"] = {
                "answers": diagnostic, "problem": problem, "runs": runs}
        if problems:
            first = next(iter(problems.values()))
            outcome["failures"].append(failure(
                "reference-error", f"reference-error {'+'.join(problems)} {normalized(first)}",
                detail="; ".join(f"{solver}: {problem}" for solver, problem in problems.items())))
            return self.record_unadjudicated_candidate(commands, outcome)
        rows = list(zip(*(answers[name] for name in harness.REQUIRED_REFERENCES)))
        outcome["reference_outcomes"] = {name: [] for name in harness.REQUIRED_REFERENCES}
        expected = []
        for check, row in enumerate(rows):
            spread = ", ".join(
                f"{solver} {answer}" for solver, answer in zip(harness.REQUIRED_REFERENCES, row))
            decision = None
            if self.oracle is not None:
                projected = tuple(
                    self.harness_outcome(name, reference_runs[name][check], answer)
                    for name, answer in zip(harness.REQUIRED_REFERENCES, row))
                for result in projected:
                    outcome["reference_outcomes"][result.solver_id].append(result)
                decision = self.oracle.classify(projected)
            if decision is not None and decision.classification != "clean":
                kind = ("reference-disagreement"
                        if decision.classification == "reference_split" else "reference-error")
                signature = ("reference-disagreement"
                             if decision.classification == "reference_split"
                             else decision.classification.replace("_", "-"))
                outcome["failures"].append(failure(
                    kind, signature, check, detail=decision.detail))
                return self.record_unadjudicated_candidate(commands, outcome)
            if decision is None and any(answer not in DECIDED for answer in row):
                outcome["failures"].append(failure(
                    "reference-error", "reference-inconclusive", check, detail=spread))
                return self.record_unadjudicated_candidate(commands, outcome)
            if decision is None and len(set(row)) != 1:
                outcome["failures"].append(failure(
                    "reference-disagreement", "reference-disagreement", check, detail=spread))
                return self.record_unadjudicated_candidate(commands, outcome)
            expected.append(decision.expected if decision is not None else row[0])
        outcome["expected"] = expected
        commands = axiom_commands(commands, expected)
        outcome["axiom_script"] = render(commands)
        candidate_run = self.run("axiom", outcome["axiom_script"])
        outcome["candidate_run"] = candidate_run
        self.compare(commands, expected, candidate_run, outcome)
        outcome["harness_evaluations"] = []
        if self.oracle is not None:
            for check, observed in enumerate(outcome["observed"]):
                candidate = self.harness_outcome(
                    "axiom", candidate_run, observed,
                    malformed=any(problem["kind"] == "protocol" for problem in outcome["failures"]))
                references = tuple(
                    outcome["reference_outcomes"][name][check]
                    for name in harness.REQUIRED_REFERENCES)
                outcome["harness_evaluations"].append(
                    harness.classify_evaluation(self.oracle, references, candidate))
        return outcome

    def record_unadjudicated_candidate(self, commands: list, outcome: dict) -> dict:
        """Retain candidate evidence without assigning an expected answer."""
        outcome["axiom_script"] = render(axiom_commands(commands, []))
        candidate = self.run("axiom", outcome["axiom_script"])
        outcome["candidate_run"] = candidate
        try:
            items, truncated = parse(candidate.out)
        except ValueError:
            items, truncated = [], True
        checks = sum(head(command) in CHECKS for command in commands)
        outcome["candidate_answers"] = (items if not truncated and len(items) == checks
                                        and all(item in ANSWERS for item in items) else [])
        return outcome

    def receipt(self, outcome):
        """Return exact solver outputs for a retained QF_UF evaluation."""
        def encode(run):
            return {
                "argv": list(run.argv),
                "status": "timeout" if run.timed_out else ("completed" if run.code == 0 else "crash"),
                "returncode": run.code,
                "stdout_sha256": harness.sha256_bytes(run.stdout),
                "stderr_sha256": harness.sha256_bytes(run.stderr),
                "stdout_base64": base64.b64encode(run.stdout).decode(),
                "stderr_base64": base64.b64encode(run.stderr).decode(),
            }

        references = {}
        for name in harness.REQUIRED_REFERENCES:
            spec = self.specs.get(name)
            references[name] = {
                "solver": None if spec is None else spec.record(),
                "answers": outcome.get("reference_answers", {}).get(name),
                "runs": [encode(run) for run in outcome.get("reference_runs", {}).get(name, ())],
            }
        candidate = self.specs.get("axiom")
        candidate_run = outcome.get("candidate_run")
        return {
            "expected": outcome.get("expected", []),
            "observed": outcome.get("observed", []),
            "references": references,
            "candidate": {
                "solver": None if candidate is None else candidate.record(),
                "run": None if candidate_run is None else encode(candidate_run),
                "answers": outcome.get("candidate_answers", outcome.get("observed", [])),
            },
        }

    def compare(self, commands, expected, run, outcome):
        failures = outcome["failures"]
        panic = PANIC.search(run.err)
        if run.code is not None and (run.code < 0 or panic):
            where = f"panic {panic.group(1)}:{panic.group(2)}" if panic else f"signal {-run.code}"
            failures.append(failure("crash", f"crash {where}", detail=run.err[-2000:]))
            return
        try:
            items, truncated = parse(run.out)
        except ValueError as error:
            failures.append(failure("protocol", "protocol unparsable output", detail=f"{error}: {run.out[-500:]}"))
            return
        responders = [(c, scope) for _, c, scope in active_scopes(commands) if head(c) in CHECKS + MODEL_QUERIES]
        check, pending = -1, None
        for position, item in enumerate(items):
            if is_error(item):
                message = error_message(item)
                failures.append(failure("error", f"error {normalized(message)}", check, detail=message))
                return
            if position >= len(responders):
                failures.append(failure("protocol", "protocol extra output", detail=dump(item)[:500]))
                return
            command, scope = responders[position]
            if head(command) in CHECKS:
                if pending and self.validate(pending, outcome):
                    return
                check += 1
                pending = None
                outcome["observed"].append(item)
                wanted = expected[check]
                if item not in ANSWERS:
                    failures.append(failure("protocol", "protocol non-answer", check, dump(item)[:200], wanted))
                    return
                if wanted is None:
                    continue
                if item == "unknown":
                    failures.append(failure("unknown", "unknown", check, item, wanted))
                    return
                if item != wanted:
                    failures.append(failure("wrong-answer", f"wrong-answer {item}/{wanted}", check, item, wanted))
                    return
                assumptions = command[1] if head(command) == "check-sat-assuming" else []
                pending = {"check": check, "scope": scope, "assumptions": assumptions,
                           "model": None, "values": []}
            elif pending is not None:
                if head(command) == "get-model":
                    pending["model"] = item
                else:
                    pending["values"].append((command[1], item))
        if pending and self.validate(pending, outcome):
            return
        if run.timed_out:
            outcome["slow"] = True
        elif run.code != 0:
            failures.append(failure("crash", f"crash exit {run.code}", detail=run.err[-2000:]))
        elif truncated or len(items) != len(responders):
            failures.append(failure("protocol", "protocol missing output",
                                    detail=f"{len(items)} of {len(responders)} responses"))

    def validate(self, pending, outcome):
        """Records a failure and returns True when Z3 refutes the model or values given after a sat check."""
        if pending["model"] is None and not pending["values"]:
            return False
        check, scope = pending["check"], pending["scope"]
        abstract = AbstractValues()
        sorts = [dump(c) for c in scope if head(c) == "declare-sort"]
        declared = {c[1]: signature_of(c)[1] for c in scope if head(c) in ("declare-fun", "declare-const")}
        body = []
        try:
            if pending["model"] is not None:
                entries, problem = model_entries(pending["model"], declared)
                order = None if problem else dependency_order(entries)
                if problem or order is None:
                    problem = problem or "model definitions are cyclic"
                    outcome["failures"].append(failure("model-malformed", "model-malformed", check, detail=problem))
                    return True
                body += [dump(abstract.lift(entries[name])) for name in order]
                body += [dump(c) for c in scope if head(c) == "define-fun"]
            else:
                body += [dump(c) for c in scope if head(c) in SYMBOL_DECLARATIONS]
            body += [f"(assert {dump(strip_name(c[1]))})" for c in scope if head(c) == "assert"]
            body += [f"(assert {dump(literal)})" for literal in pending["assumptions"]]
            for terms, response in pending["values"]:
                if not (isinstance(response, list) and len(response) == len(terms)
                        and all(isinstance(pair, list) and len(pair) == 2 and dump(pair[0]) == dump(term)
                                for pair, term in zip(response, terms))):
                    outcome["failures"].append(failure(
                        "model-malformed", "values-malformed", check,
                        detail=f"get-value {dump(terms)} answered {dump(response)}"[:2000]))
                    return True
                body += [f"(assert (= {dump(term)} {dump(abstract.lift(pair[1]))}))"
                         for term, pair in zip(terms, response)]
        except ValueError as error:
            outcome["failures"].append(failure("model-malformed", "model-malformed", check, detail=str(error)))
            return True
        script = "\n".join(["(set-logic QF_UF)"] + sorts + abstract.declarations() + body + ["(check-sat)", ""])
        outcome["models"] += 1
        checked = {solver: self.verdict(solver, script)
                   for solver in harness.REQUIRED_REFERENCES}
        output = "\n".join(f"{solver}: {text}" for solver, (_answer, text) in checked.items())
        answers = [answer for answer, _text in checked.values()]
        if all(answer == "sat" for answer in answers):
            return False
        if all(answer == "unsat" for answer in answers):
            kind = "model-invalid" if pending["model"] is not None else "values-invalid"
            problem = failure(kind, kind, pending["check"], detail=output or script)
        elif set(answers) == {"sat", "unsat"}:
            problem = failure("reference-disagreement", "reference-disagreement model check",
                              pending["check"], detail=output or script)
        elif any(answer in ("unknown", None) for answer in answers):
            problem = failure("model-unvalidated", "model-unvalidated", pending["check"],
                              detail=output or script)
        else:
            problem = failure("model-check-error", "model-check-error", pending["check"],
                              detail=output or script)
        outcome["failures"].append(problem)
        return True

    def verdict(self, solver, script):
        commands, truncated = parse(script)
        if truncated:
            return None, "truncated validation query"
        answers, problem, runs = self.reference_answers(solver, commands)
        output = "\n".join(result.out for result in runs)
        if problem or len(answers) != 1:
            return None, output or str(problem)
        return answers[0], output


def size(tree):
    return 1 + sum(size(t) for t in tree) if isinstance(tree, list) else 1


def lets(tree):
    return (head(tree) == "let") + sum(lets(t) for t in tree) if isinstance(tree, list) else 0


def sort_of(term, env, sigs):
    if isinstance(term, str):
        if term in ("true", "false"):
            return "Bool"
        if term in env:
            return env[term]
        signature = sigs.get(term)
        return signature[1] if signature and not signature[0] else None
    kind = head(term)
    if kind in BOOLEAN_RESULTS:
        return "Bool"
    if kind == "ite" and len(term) == 4:
        return sort_of(term[2], env, sigs)
    if kind == "!" and len(term) > 1:
        return sort_of(term[1], env, sigs)
    if kind == "let" and len(term) == 3:
        return sort_of(term[2], bind(term[1], env, sigs), sigs)
    signature = sigs.get(kind)
    return signature[1] if signature else None


def bind(bindings, env, sigs):
    inner = dict(env)
    for binding in bindings:
        if isinstance(binding, list) and len(binding) == 2:
            inner[binding[0]] = sort_of(binding[1], env, sigs)
    return inner


def substitute(term, mapping):
    if isinstance(term, str):
        return mapping.get(term, term)
    kind = head(term)
    if kind == "let" and len(term) == 3:
        bindings = [[b[0], substitute(b[1], mapping)] for b in term[1]]
        inner = {k: v for k, v in mapping.items() if k not in {b[0] for b in term[1]}}
        return ["let", bindings, substitute(term[2], inner)]
    if kind == "as":
        return term
    if kind == "!":
        return ["!", substitute(term[1], mapping)] + term[2:]
    return term[:1] + [substitute(t, mapping) for t in term[1:]]


def occurrences(tree, term):
    if tree == term:
        return 1
    return sum(occurrences(t, term) for t in tree) if isinstance(tree, list) else 0


def replace_all(tree, term, new):
    if tree == term:
        return new
    return [replace_all(t, term, new) for t in tree] if isinstance(tree, list) else tree


def replace(tree, path, new):
    if not path:
        return new
    copy = list(tree)
    copy[path[0]] = replace(tree[path[0]], path[1:], new)
    return copy


def locate(command, path, sigs):
    """Returns the term at path and the sorts of the variables bound around it."""
    env = {p[0]: dump(p[1]) for p in command[2]} if head(command) == "define-fun" else {}
    node, k = command, 0
    while k < len(path):
        if head(node) == "let" and path[k] == 2:
            env = bind(node[1], env, sigs)
            node = node[2]
            k += 1
        elif head(node) == "let" and path[k] == 1:
            node = node[1][path[k + 1]][path[k + 2]]
            k += 3
        else:
            node = node[path[k]]
            k += 1
    return node, env


def descendants(term, sort, env, sigs, limit=12):
    """Returns same-sort proper descendants below the children of term, outside nested binders."""
    found, queue = [], [t for t in term[1:] if isinstance(t, list)]
    while queue and len(found) < limit:
        node = queue.pop(0)
        if head(node) in ("let", "!", "as"):
            continue
        for child in node[1:]:
            if sort_of(child, env, sigs) == sort:
                found.append(child)
            if isinstance(child, list):
                queue.append(child)
    return found[:limit]


def child_paths(term, path):
    kind = head(term)
    if not isinstance(term, list) or kind == "as":
        return []
    if kind == "let":
        return [path + (1, j, 1) for j in range(len(term[1]))] + [path + (2,)]
    if kind == "!":
        return [path + (1,)]
    return [path + (k,) for k in range(1, len(term))]


class Minimizer:
    def __init__(self, evaluator, signature, budget):
        self.evaluator = evaluator
        self.signature = signature
        self.deadline = time.monotonic() + budget
        self.cache = {}
        self.tests = 0

    def live(self):
        return time.monotonic() < self.deadline

    def interesting(self, commands):
        text = render(commands)
        if text not in self.cache:
            if not self.live():
                return False
            self.tests += 1
            outcome = self.evaluator.evaluate(text)
            self.cache[text] = any(f["signature"] == self.signature for f in outcome["failures"])
        return self.cache[text]

    def minimize(self, text):
        commands, _ = parse(text)
        while self.live():
            before = render(commands)
            commands = self.commands_pass(commands)
            commands = self.assertions_pass(commands)
            commands = self.terms_pass(commands)
            if render(commands) == before:
                break
        return render(commands)

    def commands_pass(self, commands):
        parts = 2
        while len(commands) >= 2 and self.live():
            chunk = math.ceil(len(commands) / parts)
            for start in reversed(range(0, len(commands), chunk)):
                candidate = commands[:start] + commands[start + chunk:]
                if self.interesting(candidate):
                    commands = candidate
                    parts = max(parts - 1, 2)
                    break
            else:
                if parts >= len(commands):
                    break
                parts = min(parts * 2, len(commands))
        return commands

    def assertions_pass(self, commands):
        index = 0
        while index < len(commands):
            command = commands[index]
            if head(command) == "assert":
                term = command[1]
                replacements = []
                if head(term) == "!":
                    replacements.append([["assert", term[1]]])
                if head(term) == "and":
                    replacements.append([["assert", t] for t in term[1:]])
                if head(term) == "not" and head(term[1]) == "or":
                    replacements.append([["assert", ["not", t]] for t in term[1][1:]])
                for replacement in replacements:
                    candidate = commands[:index] + replacement + commands[index + 1:]
                    if self.interesting(candidate):
                        commands = candidate
                        break
                else:
                    index += 1
            else:
                index += 1
        return commands

    def terms_pass(self, commands):
        index = 0
        while index < len(commands) and self.live():
            kind = head(commands[index])
            roots = []
            if kind == "assert":
                roots = [(1,)]
            elif kind == "define-fun":
                roots = [(4,)]
            elif kind == "get-value":
                commands = self.shrink_list(commands, index, 1)
                roots = [(1, j) for j in range(len(commands[index][1]))]
            elif kind == "check-sat-assuming":
                candidate = commands[:index] + [["check-sat"]] + commands[index + 1:]
                if self.interesting(candidate):
                    commands = candidate
                else:
                    commands = self.shrink_list(commands, index, 0)
            for root in roots:
                commands = self.reduce_term(commands, index, root)
            index += 1
        return commands

    def shrink_list(self, commands, index, keep):
        position = 0
        while position < len(commands[index][1]) and len(commands[index][1]) > keep:
            command = commands[index]
            items = command[1][:position] + command[1][position + 1:]
            candidate = commands[:index] + [[command[0], items] + command[2:]] + commands[index + 1:]
            if self.interesting(candidate):
                commands = candidate
            else:
                position += 1
        return commands

    def reduce_term(self, commands, index, path):
        while self.live():
            scope = signatures(next(s for i, _, s in active_scopes(commands) if i == index))
            term, env = locate(commands[index], path, scope)
            shared = isinstance(term, list) and sum(occurrences(c, term) for c in commands) > 1
            attempts = []
            for candidate in self.candidates(term, env, scope):
                if shared:
                    attempts.append([replace_all(c, term, candidate) for c in commands])
                attempts.append(commands[:index] + [replace(commands[index], path, candidate)] + commands[index + 1:])
            for attempt in attempts:
                if self.interesting(attempt):
                    commands = attempt
                    break
            else:
                break
        term, _ = locate(commands[index], path, {})
        for child in child_paths(term, path):
            commands = self.reduce_term(commands, index, child)
        return commands

    def candidates(self, term, env, sigs):
        sort = sort_of(term, env, sigs)
        canonical = set()
        out = []
        if sort == "Bool":
            canonical = {"true", "false"}
            out += ["false", "true"]
        elif sort is not None:
            constants = [name for name, (args, result) in sigs.items()
                         if not args and result == sort and env.get(name, sort) == sort]
            constants += [name for name, bound in env.items() if bound == sort and name not in constants]
            if constants:
                canonical = {constants[0]}
                out.append(constants[0])
        kind = head(term)
        if kind == "let" and len(term) == 3:
            out.append(substitute(term[2], {b[0]: b[1] for b in term[1]}))
            out += [["let", term[1][:j] + term[1][j + 1:], term[2]] for j in range(len(term[1]))
                    if len(term[1]) > 1]
        elif kind == "!":
            out.append(term[1])
        elif isinstance(term, list) and kind not in (None, "as") and sort is not None:
            out += [child for child in term[1:] if sort_of(child, env, sigs) == sort]
            if kind in NARY and len(term) > 3:
                out += [term[:j] + term[j + 1:] for j in range(1, len(term))]
            out += descendants(term, sort, env, sigs)

        def measure(tree):
            return lets(tree), size(tree), 0 if isinstance(tree, str) and tree in canonical else 1
        return [c for c in out if measure(c) < measure(term)]


def shrink_bytes(query, interesting, budget=180.0):
    """Shrink exact QF_UF bytes with the existing syntax-aware reducer."""
    signature = "shared-harness-interesting"

    class PredicateEvaluator:
        def evaluate(self, text):
            failures = [{"signature": signature}] if interesting(text.encode()) else []
            return {"failures": failures}

    minimized = Minimizer(PredicateEvaluator(), signature, budget).minimize(query.decode())
    return minimized.encode()


def classify_metamorphic_outcomes(identity, base, derived):
    """Classify a QF_UF vector of checks through the shared metamorphic relation."""
    if base["failures"]:
        return "base_" + base["failures"][0]["signature"]
    if derived["failures"]:
        return "derived_" + derived["failures"][0]["signature"]
    base_rows = list(zip(base["expected"], base["observed"]))
    derived_rows = list(zip(derived["expected"], derived["observed"]))
    if len(base_rows) != len(derived_rows):
        return "metamorphic_check_count"
    for (base_expected, base_observed), (derived_expected, derived_observed) \
            in zip(base_rows, derived_rows):
        base_evaluation = harness.CaseEvaluation(
            "clean", base_expected, base_observed, (), None)
        derived_evaluation = harness.CaseEvaluation(
            "clean", derived_expected, derived_observed, (), None)
        relation = harness.classify_metamorphic(
            identity, base_evaluation, derived_evaluation)
        if relation.classification != "clean":
            return relation.classification
    return "clean"


def metamorphic_failure(identity, signature, base, derived):
    """Describe a failed same-status relation in the ordinary failure schema."""
    category = "reference" if signature.startswith("reference_") else "disagree"
    return {
        "kind": "metamorphic-relation", "category": category,
        "signature": signature, "check": None,
        "observed": derived["observed"], "expected": base["observed"],
        "detail": identity.parameters_json,
    }


class Fuzzer:
    def __init__(self, args, evaluator):
        self.args = args
        self.evaluator = evaluator
        self.out = Path(args.out)
        self.lock = threading.Lock()
        self.signatures = Counter()

    def run_case(self, index):
        """Returns the case category and its statistics."""
        try:
            profile, text = generate(self.args.seed, index, self.args.profile)
            outcome = self.evaluator.evaluate(text)
            plan = PlannedCase("QF_UF", GENERATOR, self.args.seed, index, profile)
            base_case = FuzzCase.create(plan, text.encode())
            case = f"--seed {self.args.seed} --index {index} --profile {profile}"
            for vote in outcome["outvoted"]:
                print(f"NOTE {case}: reference outvoted at {vote}", flush=True)
            if outcome["slow"]:
                print(f"SLOW {case}", flush=True)
            if outcome["failures"]:
                self.record(index, profile, text, outcome)
            elif not outcome["slow"] and not outcome["undetermined"]:
                stats = Counter()
                account(stats, outcome)
                for pair in metamorphic_cases(base_case):
                    derived_text = pair.derived_query.decode()
                    derived = self.evaluator.evaluate(derived_text)
                    stats["metamorphs"] += 1
                    account(stats, derived)
                    relation = classify_metamorphic_outcomes(
                        pair.metamorph, outcome, derived)
                    if derived["failures"]:
                        self.record(index, profile, derived_text, derived, pair, outcome)
                        return classify(derived), stats
                    if derived["slow"]:
                        print(f"SLOW {case} metamorph {pair.metamorph.name}", flush=True)
                        return "slow", stats
                    if relation != "clean":
                        derived["failures"].append(
                            metamorphic_failure(pair.metamorph, relation, outcome, derived))
                        self.record(index, profile, derived_text, derived, pair, outcome)
                        return derived["failures"][0]["category"], stats
                return "agree", stats
        except Exception:
            print(f"TOOL-ERROR {self.args.seed}:{index}\n{traceback.format_exc()}", flush=True)
            return "tool", Counter()
        stats = Counter()
        account(stats, outcome)
        return classify(outcome), stats

    def record(self, index, profile, text, outcome, metamorph=None, base_outcome=None):
        first = outcome["failures"][0]
        signature = first["signature"]
        with self.lock:
            self.signatures[signature] += 1
            minimize = not self.args.no_minimize and self.signatures[signature] <= self.args.minimize_per_signature
            self.out.mkdir(parents=True, exist_ok=True)
        name = f"s{self.args.seed}-{index:06d}-{profile}"
        if metamorph is not None:
            name += "-" + metamorph.metamorph.name
        plan = PlannedCase("QF_UF", GENERATOR, self.args.seed, index, profile)
        case_identity = metamorph.base if metamorph is not None else FuzzCase.create(plan, text.encode())
        reproducer = outcome.get("axiom_script") or text
        final, tests, seconds = outcome, 0, 0.0
        pair_reproducer = None
        if first["kind"] == "metamorphic-relation":
            original_base = metamorph.base.query
            original_derived = metamorph.derived_query
            minimized_base = original_base
            minimized_derived = original_derived
            minimized_base_outcome = base_outcome
            if minimize:
                class RelationEvaluator:
                    def evaluate(_, candidate_text):
                        try:
                            candidate = FuzzCase.create(plan, candidate_text.encode())
                            transformed = rederive_metamorph(candidate, metamorph.metamorph)
                        except (AssertionError, IndexError, KeyError, TypeError, ValueError):
                            return {"failures": []}
                        candidate_base = self.evaluator.evaluate(candidate_text)
                        candidate_derived = self.evaluator.evaluate(
                            transformed.derived_query.decode())
                        relation = classify_metamorphic_outcomes(
                            transformed.metamorph, candidate_base, candidate_derived)
                        failures = [{"signature": signature}] if relation == signature else []
                        return {"failures": failures}

                start = time.monotonic()
                minimizer = Minimizer(
                    RelationEvaluator(), signature, self.args.minimize_budget)
                reduced_base = minimizer.minimize(original_base.decode())
                tests, seconds = minimizer.tests, round(time.monotonic() - start, 1)
                try:
                    reduced_case = FuzzCase.create(plan, reduced_base.encode())
                    reduced_pair = rederive_metamorph(reduced_case, metamorph.metamorph)
                    reduced_base_outcome = self.evaluator.evaluate(reduced_base)
                    reduced_derived_outcome = self.evaluator.evaluate(
                        reduced_pair.derived_query.decode())
                    reduced_relation = classify_metamorphic_outcomes(
                        reduced_pair.metamorph, reduced_base_outcome, reduced_derived_outcome)
                except (AssertionError, IndexError, KeyError, TypeError, ValueError):
                    reduced_relation = "clean"
                if reduced_relation == signature:
                    minimized_base = reduced_case.query
                    minimized_derived = reduced_pair.derived_query
                    minimized_base_outcome = reduced_base_outcome
                    final = reduced_derived_outcome
                    final["failures"].append(metamorphic_failure(
                        reduced_pair.metamorph, signature,
                        minimized_base_outcome, final))
            reproducer = minimized_derived.decode()
            pair_reproducer = {
                "base_original": original_base,
                "base_minimized": minimized_base,
                "derived_original": original_derived,
                "derived_minimized": minimized_derived,
                "base_outcome": minimized_base_outcome,
            }
        elif minimize:
            start = time.monotonic()
            minimizer = Minimizer(self.evaluator, signature, self.args.minimize_budget)
            reduced = minimizer.minimize(text)
            tests, seconds = minimizer.tests, round(time.monotonic() - start, 1)
            final = self.evaluator.evaluate(reduced)
            if any(f["signature"] == signature for f in final["failures"]):
                reproducer = final.get("axiom_script") or reduced
            else:
                final = outcome
        (self.out / f"{name}.orig.smt2").write_text(text)
        (self.out / f"{name}.smt2").write_text(reproducer)
        record = {"case": f"{self.args.seed}:{index}", "case_id": case_identity.case_id,
                  "case_identity": case_identity.record(False),
                  "profile": profile, "signature": signature,
                  "failure": first, "minimized_failure": final["failures"][0], "minimized": minimize,
                  "minimize_tests": tests, "minimize_seconds": seconds,
                  "commands": [text.count("\n"), reproducer.count("\n")],
                  "expected": final["expected"], "observed": final["observed"],
                  "solvers": self.evaluator.argv,
                  "evidence": self.evaluator.receipt(final)}
        if metamorph is not None:
            base_path = self.out / f"{name}.base"
            base_path.write_bytes(
                pair_reproducer["base_minimized"] if pair_reproducer else metamorph.base.query)
            record.update({
                "metamorph": metamorph.record(False),
                "base_query": {"path": base_path.name,
                               "sha256": harness.sha256_bytes(base_path.read_bytes())},
                "derived_query_sha256": metamorph.derived_sha256,
                "base_evidence": self.evaluator.receipt(base_outcome),
            })
            if pair_reproducer:
                original_base_path = self.out / f"{name}.base.orig"
                original_base_path.write_bytes(pair_reproducer["base_original"])
                record["metamorphic_reproducer"] = {
                    "base_original_path": original_base_path.name,
                    "base_original_sha256": harness.sha256_bytes(
                        pair_reproducer["base_original"]),
                    "base_minimized_path": base_path.name,
                    "base_minimized_sha256": harness.sha256_bytes(
                        pair_reproducer["base_minimized"]),
                    "derived_original_path": f"{name}.orig.smt2",
                    "derived_original_sha256": harness.sha256_bytes(
                        pair_reproducer["derived_original"]),
                    "derived_minimized_path": f"{name}.smt2",
                    "derived_minimized_sha256": harness.sha256_bytes(
                        pair_reproducer["derived_minimized"]),
                }
                record["minimized_base_evidence"] = self.evaluator.receipt(
                    pair_reproducer["base_outcome"])
        (self.out / f"{name}.json").write_text(json.dumps(record, indent=2, sort_keys=True) + "\n")
        print(f"FAIL {name}: {signature} -> {self.out / (name + '.smt2')}", flush=True)


def classify(outcome):
    if outcome["failures"]:
        return outcome["failures"][0]["category"]
    if outcome["slow"]:
        return "slow"
    return "undetermined" if outcome["undetermined"] else "agree"


def summary_line(label, tally, stats, seconds):
    counts = " ".join(f"{category} {tally[category]}" for category in CATEGORIES)
    references = " ".join(
        f"{pair} {stats[pair]}" for pair in ("cvc5+z3", "yices+z3", "z3+cvc5", "z3")
        if stats[pair])
    return (f"{label}: cases {sum(tally.values())} {counts} | checks {stats['checks']} "
            f"(sat {stats['sat']} unsat {stats['unsat']}) models-checked {stats['models']} "
            f"metamorphs {stats['metamorphs']} | references {references} "
            f"outvoted {stats['outvoted']} | {seconds:.1f}s")


def account(stats, outcome):
    stats["checks"] += len(outcome["expected"])
    stats["sat"] += outcome["expected"].count("sat")
    stats["unsat"] += outcome["expected"].count("unsat")
    stats["models"] += outcome["models"]
    stats["+".join(outcome["references"])] += 1
    stats["outvoted"] += bool(outcome["outvoted"])


def resolve(name, path, required=True):
    found = shutil.which(path) if os.sep not in path else (path if os.access(path, os.X_OK) else None)
    if found:
        return str(Path(found).resolve())
    hint = f" or set AXIOM_BENCH_{name.upper()}" if name != "axiom" else ""
    message = f"{name} not found at {path}; pass --{name}{hint}"
    if required:
        raise SystemExit(message)
    print(f"{message}; diagnostic disabled", file=sys.stderr)
    return None


def add_solver_options(parser):
    parser.add_argument("--axiom", default=str(DEFAULT_AXIOM), help="axiom-smt binary")
    parser.add_argument("--yices", default=REFERENCE_BINARIES["yices"],
                        help="optional diagnostic yices-smt2 binary")
    parser.add_argument("--z3", default=REFERENCE_BINARIES["z3"],
                        help="required hash-pinned Z3 binary")
    parser.add_argument("--cvc5", default=REFERENCE_BINARIES["cvc5"],
                        help="required hash-pinned cvc5 binary")
    parser.add_argument("--reference-fleet", type=Path, default=harness.FLEET_PATH,
                        help="JSON declaration pinning required reference binaries and configurations")
    parser.add_argument("--timeout", type=float, default=10.0, help="per-solver-run wall limit in seconds")


def make_evaluator(args, scratch):
    bindings = {name: resolve(name, getattr(args, name))
                for name in harness.REQUIRED_REFERENCES}
    references = harness.qualified_reference_specs(bindings, fleet_path=args.reference_fleet)
    for name, spec in references.items():
        if harness.sha256_file(spec.binary) != spec.binary_sha256:
            raise SystemExit(f"{name} binary hash differs from qualified reference fleet")

    axiom = resolve("axiom", args.axiom)
    candidate_definition = {
        "binary_sha256": harness.sha256_file(axiom),
        "arguments": ["--competition", "{input}"],
        "source": "current Axiom build",
    }
    specs = dict(references)
    specs["axiom"] = harness.SolverSpec.create(
        "axiom", "candidate", axiom, candidate_definition)

    def prefix(spec):
        arguments = list(spec.arguments)
        if arguments[-1] != "{input}" or any("{input}" in arg for arg in arguments[:-1]):
            raise SystemExit(f"{spec.solver_id} qualified arguments cannot be adapted")
        return [spec.binary, *arguments[:-1]]

    argv = {name: prefix(spec) for name, spec in specs.items()}
    yices = resolve("yices", args.yices, required=False)
    if yices:
        argv["yices"] = [yices, "--incremental"]
    return Evaluator(argv, args.timeout, scratch, specs)


def cmd_fuzz(args, scratch):
    fuzzer = Fuzzer(args, make_evaluator(args, scratch))
    total, stats = Counter(), Counter()
    batch, batch_stats = Counter(), Counter()
    start = batch_start = time.monotonic()
    for done, (category, case_stats) in enumerate(
            bounded_map(fuzzer.run_case, range(args.cases), args.jobs), 1):
        total[category] += 1
        batch[category] += 1
        stats.update(case_stats)
        batch_stats.update(case_stats)
        if done % args.batch == 0 or done == args.cases:
            label = f"batch {math.ceil(done / args.batch)}"
            print(summary_line(label, batch, batch_stats, time.monotonic() - batch_start), flush=True)
            batch, batch_stats, batch_start = Counter(), Counter(), time.monotonic()
    print(summary_line(f"total seed {args.seed} profile {args.profile}", total, stats,
                       time.monotonic() - start), flush=True)
    for signature, count in sorted(fuzzer.signatures.items()):
        print(f"signature {count}x {signature}", flush=True)
    return 1 if any(total[c] for c in FAILING) else 0


def _campaign_outcomes(evaluator, outcome):
    references = []
    answers = outcome.get("reference_answers", {})
    for name in harness.REQUIRED_REFERENCES:
        spec = evaluator.specs[name]
        for index, run in enumerate(outcome.get("reference_runs", {}).get(name, ())):
            logical = answers.get(name) or ()
            logical = logical[index] if index < len(logical) else None
            references.append(evaluator.harness_outcome(name, run, logical))
    candidate_run = outcome.get("candidate_run")
    candidate = None
    if candidate_run is not None:
        observed = outcome.get("candidate_answers", outcome.get("observed", ()))
        logical = observed[-1] if observed and observed[-1] in ANSWERS else None
        candidate = evaluator.harness_outcome(
            "axiom", candidate_run, logical,
            malformed=any(problem["kind"] == "protocol" for problem in outcome["failures"]))
    return tuple(references), candidate


@dataclass(frozen=True)
class QfUfCampaignEvaluation(harness.CaseEvaluation):
    reproducer_query: bytes | None = field(default=None, repr=False)
    base_query: bytes | None = field(default=None, repr=False)
    metamorph: harness.MetamorphIdentity | None = None
    variants: tuple = field(default=(), repr=False)


def _campaign_evaluation(evaluator, outcome, classification, *, reproducer_query=None,
                         base_query=None, metamorph=None, variants=()):
    references, candidate = _campaign_outcomes(evaluator, outcome)
    expected = ",".join(outcome.get("expected", ())) or None
    observed = ",".join(value for value in outcome.get("observed", ()) if value in ANSWERS) or None
    if candidate is not None and candidate.status == "malformed":
        observed = None
    return QfUfCampaignEvaluation(
        classification, expected, observed, references, candidate,
        reproducer_query=reproducer_query, base_query=base_query,
        metamorph=metamorph, variants=tuple(variants))


def _campaign_failure(outcome):
    if outcome["failures"]:
        return outcome["failures"][0]["signature"]
    if outcome["slow"]:
        return "candidate-timeout"
    if outcome["undetermined"]:
        return "candidate-inconclusive"
    return None


class QfUfCampaign(harness.Campaign):
    """Adapt vector-valued QF_UF evaluations to shared campaign retention."""

    def __init__(self, *, evaluator, minimize_per_signature=2, **kwargs):
        super().__init__(**kwargs)
        self.evaluator = evaluator
        self.evidence = QfUfEvidenceStore(self.output, evaluator)
        self.minimize_per_signature = minimize_per_signature
        self.minimized_signatures = Counter()

    def _minimize(self, case, evaluation):
        self.minimized_signatures[evaluation.signature] += 1
        if self.minimized_signatures[evaluation.signature] > self.minimize_per_signature:
            return case.query, evaluation
        return super()._minimize(case, evaluation)

    def run(self, *args, **kwargs):
        self.minimized_signatures.clear()
        if self.ledger.path.exists():
            with self.ledger.path.open("rb") as rows:
                for line in rows:
                    row = json.loads(line)
                    if row["classification"] != "clean":
                        signature = (f"{row['classification']}:"
                                     f"{row['expected']}:{row['observed']}")
                        self.minimized_signatures[signature] += 1
        return super().run(*args, **kwargs)

    def evaluate(self, case):
        try:
            base = self.evaluator.evaluate(case.query.decode())
            problem = _campaign_failure(base)
            if problem is not None:
                return _campaign_evaluation(
                    self.evaluator, base, problem, reproducer_query=case.query)
            variants = []
            for pair in metamorphic_cases(case):
                derived = self.evaluator.evaluate(pair.derived_query.decode())
                variants.append((pair, derived))
                problem = _campaign_failure(derived)
                if problem is not None:
                    return _campaign_evaluation(
                        self.evaluator, derived, f"{pair.metamorph.name}:{problem}",
                        reproducer_query=pair.derived_query, base_query=case.query,
                        metamorph=pair.metamorph, variants=variants)
                relation = classify_metamorphic_outcomes(pair.metamorph, base, derived)
                if relation != "clean":
                    return _campaign_evaluation(
                        self.evaluator, derived, f"{pair.metamorph.name}:{relation}",
                        reproducer_query=pair.derived_query, base_query=case.query,
                        metamorph=pair.metamorph, variants=variants)
            return _campaign_evaluation(
                self.evaluator, base, "clean", variants=variants)
        except Exception:
            spec = self.candidate
            error = traceback.format_exc().encode()
            candidate = harness.OutcomeRecord(
                spec.solver_id, spec.role, spec.binary_sha256, spec.config_sha256,
                (spec.binary,), (), "harness_error", None, b"", error, None, 0.0)
            return harness.CaseEvaluation(
                "harness-error", None, None, (), candidate)


class QfUfEvidenceStore(harness.EvidenceStore):
    """Retain QF_UF metamorphic evidence beside shared campaign artifacts."""

    def __init__(self, root, evaluator):
        super().__init__(root)
        self.evaluator = evaluator

    def _variants(self, evaluation):
        return [
            {"case": pair.record(False), "evidence": self.evaluator.receipt(outcome)}
            for pair, outcome in getattr(evaluation, "variants", ())
        ]

    def audit(self, case, evaluation):
        directory = super().audit(case, evaluation)
        variants = self._variants(evaluation)
        if variants:
            receipt_path = directory / "receipt.json"
            receipt = json.loads(receipt_path.read_text())
            receipt["metamorphs"] = variants
            harness._atomic_json(receipt_path, receipt)
        return directory

    def failure(self, case, evaluation, minimized, minimized_evaluation):
        original_query = getattr(evaluation, "reproducer_query", None) or case.query
        minimized_query = (getattr(minimized_evaluation, "reproducer_query", None)
                           or minimized)
        plan = PlannedCase(
            case.logic, case.generator, case.seed, case.index, case.profile)
        reproducer_case = FuzzCase.create(plan, original_query)
        directory = super().failure(
            reproducer_case, evaluation, minimized_query, minimized_evaluation)
        metamorph = getattr(evaluation, "metamorph", None)
        if metamorph is None:
            return directory

        base_original = getattr(evaluation, "base_query", None) or case.query
        base_minimized = getattr(minimized_evaluation, "base_query", None) or minimized
        (directory / "base.original.smt2").write_bytes(base_original)
        (directory / "base.minimized.smt2").write_bytes(base_minimized)
        receipt_path = directory / "receipt.json"
        receipt = json.loads(receipt_path.read_text())
        receipt["metamorphic_reproducer"] = {
            "original": metamorph.record(),
            "minimized": minimized_evaluation.metamorph.record(),
            "base_original": {
                "path": "base.original.smt2",
                "sha256": harness.sha256_bytes(base_original),
            },
            "base_minimized": {
                "path": "base.minimized.smt2",
                "sha256": harness.sha256_bytes(base_minimized),
            },
        }
        receipt["metamorphs"] = self._variants(evaluation)
        harness._atomic_json(receipt_path, receipt)

        intake_path = directory / "p0-intake.json"
        intake = json.loads(intake_path.read_text())
        intake["case_id"] = harness.MetamorphicCase.create(
            case, metamorph, original_query).case_id
        intake["regression"].update({
            "base_path": "base.minimized.smt2",
            "base_sha256": harness.sha256_bytes(base_minimized),
            "metamorph": minimized_evaluation.metamorph.record(),
        })
        harness._atomic_json(intake_path, intake)
        return directory


def cmd_campaign(args, scratch):
    if args.cases <= 0 or args.seed < 0 or args.jobs <= 0 or args.timeout <= 0 \
            or args.audit_every <= 0 or args.minimize_budget <= 0 \
            or args.minimize_per_signature < 0:
        raise SystemExit(
            "cases, jobs, timeout, audit interval, and minimization budget must be positive; "
            "seed and minimizations per signature must be nonnegative")
    output = Path(args.out)
    ledger = output / "cases.jsonl"
    if args.resume and not ledger.is_file():
        raise SystemExit(f"cannot resume: campaign ledger does not exist: {ledger}")
    if not args.resume and ledger.exists():
        raise SystemExit(f"campaign ledger already exists; pass --resume: {ledger}")

    evaluator = make_evaluator(args, scratch)
    schedule = harness.CaseSchedule(
        logic="QF_UF", generator=GENERATOR, seed=args.seed,
        profile=args.profile, count=args.cases)

    def generate_case(plan):
        _, text = generate(plan.seed, plan.index, plan.profile)
        return FuzzCase.create(plan, text.encode())

    def shrink(query, interesting):
        return shrink_bytes(query, interesting, budget=args.minimize_budget)

    campaign = QfUfCampaign(
        schedule=schedule, generator=generate_case, runner=None,
        oracle=evaluator.oracle,
        references=tuple(evaluator.specs[name] for name in harness.REQUIRED_REFERENCES),
        candidate=evaluator.specs["axiom"], output=output,
        shrinker=None if args.no_minimize else shrink,
        retention=harness.RetentionPolicy(audit_every=args.audit_every),
        evaluator=evaluator,
        minimize_per_signature=args.minimize_per_signature)
    stopped = threading.Event()

    def request_stop(_signum, _frame):
        stopped.set()

    handled = (signal.SIGINT, signal.SIGTERM)
    previous = {number: signal.getsignal(number) for number in handled}
    try:
        for number in handled:
            signal.signal(number, request_stop)
        try:
            result = campaign.run(jobs=args.jobs, stop_requested=stopped.is_set)
        except ValueError as error:
            raise SystemExit(f"invalid campaign ledger: {error}") from error
    finally:
        for number, handler in previous.items():
            signal.signal(number, handler)

    total = sum(result.counts.values())
    print(f"campaign: invocation {result.completed} total {total}/{args.cases} "
          f"next-index {result.next_index} counts "
          f"{json.dumps(result.counts, sort_keys=True)} ledger {ledger}", flush=True)
    for bundle in result.bundles:
        intake_path = bundle / "p0-intake.json"
        intake = json.loads(intake_path.read_text())
        print(f"{intake['priority']} {intake['title']}: {intake_path}", flush=True)
    if stopped.is_set() and result.next_index != schedule.stop:
        print("campaign interrupted; resume with the same schedule and --resume", flush=True)
        return 130
    return result.exit_code


def replay_metamorphic_record(path, evaluator):
    """Rebuild and evaluate a retained base/derived relation reproducer."""
    record_path = path.with_suffix(".json")
    record = json.loads(record_path.read_text())
    reproducer = record["metamorphic_reproducer"]

    def retained_bytes(path_key, hash_key):
        retained = path.parent / reproducer[path_key]
        data = retained.read_bytes()
        if harness.sha256_bytes(data) != reproducer[hash_key]:
            raise ValueError(f"retained query hash differs: {retained}")
        return data

    base_query = retained_bytes("base_minimized_path", "base_minimized_sha256")
    derived_query = retained_bytes("derived_minimized_path", "derived_minimized_sha256")
    identity_record = record["metamorph"]["metamorph"]
    identity = harness.MetamorphIdentity.create(
        identity_record["name"], identity_record["version"],
        identity_record["relation"], identity_record["parameters"])
    case_record = record["case_identity"]
    generator_record = case_record["generator"]
    generator = harness.GeneratorIdentity(
        generator_record["name"], generator_record["version"])
    plan = PlannedCase(
        case_record["logic"], generator, case_record["seed"],
        case_record["index"], case_record["profile"])
    base_case = FuzzCase.create(plan, base_query)
    rebuilt = rederive_metamorph(base_case, identity)
    if rebuilt.derived_query != derived_query:
        raise ValueError("retained derived query differs from deterministic metamorph")
    base_outcome = evaluator.evaluate(base_query.decode())
    derived_outcome = evaluator.evaluate(derived_query.decode())
    relation = classify_metamorphic_outcomes(
        identity, base_outcome, derived_outcome)
    return relation, record["signature"]


def load_replay_list(path, expectations=None):
    cases, seen = [], set()
    for number, line in enumerate(Path(path).read_text().splitlines(), 1):
        try:
            record = json.loads(line)
            if record["logic"] != "QF_UF" or record["generator"] != GENERATOR.record():
                raise ValueError("replay generator differs")
            if "query_base64" in record:
                query = base64.b64decode(record["query_base64"], validate=True)
            else:
                _, text = generate(record["seed"], record["index"], record["profile"])
                query = text.encode()
            case = FuzzCase.from_record(record, query)
            if len(query) != record["query_size"]:
                raise ValueError("replay query size differs")
            if case.case_id != record["case_id"]:
                raise ValueError("replay case identity differs")
            if case.case_id in seen:
                raise ValueError("duplicate replay case")
            if expectations is not None and "expected" in record:
                expectations[case.case_id] = record["expected"]
            seen.add(case.case_id)
            cases.append(case)
        except (KeyError, TypeError, ValueError) as error:
            raise ValueError(f"{path}:{number}: {error}") from error
    if not cases:
        raise ValueError("replay list is empty")
    return cases


def cmd_replay_list(args, scratch):
    if args.paths or args.out is None or args.jobs <= 0 or args.timeout <= 0:
        raise SystemExit("list replay needs --out, positive jobs and timeout, and no paths")
    output = Path(args.out)
    if (output / "cases.jsonl").exists():
        raise SystemExit(f"replay ledger already exists: {output / 'cases.jsonl'}")
    expectations = {}
    try:
        cases = load_replay_list(args.list, expectations)
    except (OSError, ValueError) as error:
        raise SystemExit(f"invalid replay list: {error}") from error
    evaluator = make_evaluator(args, scratch)
    identity = harness.sha256_bytes(harness.canonical_json([case.case_id for case in cases]))
    schedule = harness.CaseSchedule(
        logic="QF_UF", generator=GENERATOR, seed=0,
        profile=f"replay:{identity}", count=len(cases))
    campaign = QfUfCampaign(
        schedule=schedule, generator=None, runner=None, oracle=evaluator.oracle,
        references=tuple(evaluator.specs[name] for name in harness.REQUIRED_REFERENCES),
        candidate=evaluator.specs["axiom"], output=output, evaluator=evaluator)

    def evaluate(case):
        evaluation = campaign.evaluate(case)
        if (evaluation.classification == "clean" and case.case_id in expectations
                and evaluation.expected != expectations[case.case_id]):
            evaluation = dataclasses.replace(
                evaluation, classification="replay-expected-disagreement",
                expected=expectations[case.case_id], observed=evaluation.expected)
        return case, evaluation

    counts, failures = Counter(), []
    start = time.monotonic()
    with campaign.ledger.writer() as append:
        for case, evaluation in harness.bounded_ordered_map(evaluate, cases, args.jobs):
            evidence_path = None
            if evaluation.failed:
                bundle = campaign.evidence.failure(case, evaluation, case.query, evaluation)
                evidence_path = bundle.relative_to(output)
                failures.append((case.case_id, evaluation.classification))
            append(case, evaluation, "failure" if evaluation.failed else None, evidence_path)
            counts[evaluation.classification] += 1
    seconds = time.monotonic() - start
    for case_id, classification in failures:
        print(f"FAIL {case_id}: {classification}", flush=True)
    print(f"replayed {len(cases)} counts {json.dumps(counts, sort_keys=True)} "
          f"in {seconds:.3f}s ledger {campaign.ledger.path}", flush=True)
    return 0 if set(counts) == {"clean"} else 1


def cmd_replay(args, scratch):
    if args.list is not None:
        return cmd_replay_list(args, scratch)
    if not args.paths:
        raise SystemExit("replay needs paths or --list")
    evaluator = make_evaluator(args, scratch)
    files = []
    for path in map(Path, args.paths):
        found = sorted(path.glob("*.smt2")) if path.is_dir() else [path]
        files += [f for f in found if not f.name.endswith(".orig.smt2")]
    failed = 0
    for path in files:
        record_path = path.with_suffix(".json")
        try:
            record = json.loads(record_path.read_text()) if record_path.exists() else {}
            if "metamorphic_reproducer" in record:
                relation, retained_signature = replay_metamorphic_record(path, evaluator)
                if relation != "clean":
                    failed += 1
                    suffix = "" if relation == retained_signature else f" (was {retained_signature})"
                    print(f"FAIL {path}: {relation}{suffix}", flush=True)
                else:
                    print(f"ok {path}: metamorphic relation clean", flush=True)
                continue
        except (KeyError, OSError, TypeError, ValueError, json.JSONDecodeError) as error:
            failed += 1
            print(f"FAIL {path}: replay-artifact-error {error}", flush=True)
            continue
        outcome = evaluator.evaluate(path.read_text())
        for vote in outcome["outvoted"]:
            print(f"NOTE {path}: reference outvoted at {vote}", flush=True)
        if outcome["failures"]:
            failed += 1
            first = outcome["failures"][0]
            print(f"FAIL {path}: {first['signature']} check {first['check']} observed {first['observed']} "
                  f"expected {first['expected']} "
                  f"candidate {outcome.get('candidate_answers', outcome['observed'])}", flush=True)
        else:
            print(f"ok {path}: {classify(outcome)} expected {outcome['expected']}", flush=True)
    print(f"replayed {len(files)}, failed {failed}", flush=True)
    return 1 if failed else 0


def cmd_gen(args, _):
    profile, text = generate(args.seed, args.index, args.profile)
    sys.stdout.write(f"; profile {profile}\n{text}")
    return 0


def main(argv=None):
    argv = sys.argv[1:] if argv is None else argv
    command = argv[0] if argv and argv[0] in ("campaign", "replay", "gen") else "fuzz"
    if command != "fuzz":
        argv = argv[1:]
    parser = argparse.ArgumentParser(prog="fuzz_qf_uf.py" + ("" if command == "fuzz" else f" {command}"),
                                     description=__doc__.splitlines()[0])
    profiles = list(MIXTURES) + list(PROFILES)
    if command == "fuzz":
        add_solver_options(parser)
        parser.add_argument("--cases", type=int, default=1000)
        parser.add_argument("--seed", type=int, default=1)
        parser.add_argument("--profile", choices=profiles, default="mixed")
        parser.add_argument("--jobs", type=int, default=16)
        parser.add_argument("--batch", type=int, default=1000, help="cases per summary line")
        parser.add_argument("--out", default="fuzz-qf-uf-failures", help="reproducer directory")
        parser.add_argument("--no-minimize", action="store_true")
        parser.add_argument("--minimize-budget", type=float, default=180.0, help="seconds per failure")
        parser.add_argument("--minimize-per-signature", type=int, default=2,
                            help="failures minimized per failure signature; later ones are kept as found")
    elif command == "campaign":
        add_solver_options(parser)
        parser.add_argument("--cases", type=int, required=True, help="total case budget")
        parser.add_argument("--seed", type=int, default=1, help="deterministic schedule seed")
        parser.add_argument("--profile", choices=profiles, default="mixed")
        parser.add_argument("--jobs", type=int, default=16,
                            help="maximum concurrently evaluated cases")
        parser.add_argument(
            "--out", required=True,
            help="campaign directory for cases.jsonl, audits, and failure intake bundles")
        parser.add_argument("--resume", action="store_true",
                            help="continue the matching schedule in --out")
        parser.add_argument("--audit-every", type=int, default=CAMPAIGN_AUDIT_EVERY,
                            help="retain full evidence for every Nth clean case")
        parser.add_argument("--no-minimize", action="store_true",
                            help="retain failing queries without shrinking")
        parser.add_argument("--minimize-budget", type=float, default=180.0,
                            help="seconds per failing-query minimization")
        parser.add_argument("--minimize-per-signature", type=int, default=2,
                            help="failures minimized per signature; later failures stay unshrunk")
    elif command == "replay":
        add_solver_options(parser)
        parser.add_argument("paths", nargs="*", help="reproducer files or directories")
        parser.add_argument("--list", type=Path, help="JSONL case identities; minimized queries embed query_base64")
        parser.add_argument("--out", type=Path, help="list replay ledger and failure directory")
        parser.add_argument("--jobs", type=int, default=4, help="maximum concurrently evaluated list cases")
    else:
        parser.add_argument("--seed", type=int, default=1)
        parser.add_argument("--index", type=int, default=0)
        parser.add_argument("--profile", choices=profiles, default="mixed")
    args = parser.parse_args(argv)
    handler = {"fuzz": cmd_fuzz, "campaign": cmd_campaign,
               "replay": cmd_replay, "gen": cmd_gen}[command]
    with tempfile.TemporaryDirectory(prefix="fuzz_qf_uf.") as scratch:
        return handler(args, scratch)


if __name__ == "__main__":
    sys.exit(main())
