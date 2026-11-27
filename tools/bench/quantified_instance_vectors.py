#!/usr/bin/env python3
"""Independent instance vectors for universal instantiation checking.

Generates assertions over a fixed grammar (sorts U and V; constants; a unary
and a binary function; three predicates; equality; the Boolean connectives;
nested forall and exists inside the body, with inner binders that may shadow a
block variable; universal blocks of one to three variables of mixed sorts).
Seven rows are written by hand; the rest come from a seeded random generator.
For each row the expected instance is computed by a plain Python
capture-avoiding substituter written on NAMED variables (no de Bruijn
arithmetic, so it shares no index bookkeeping with the checker under test),
and the row is kept only when both cvc5 and Z3 confirm it: "(and assertion
(not instance))" must answer unsat from each, because the instance follows
from the assertion.

Each row also plants one wrong claim, which must be shown wrong:

- "unsubstituted": one free occurrence of a block variable is replaced by a
  fresh stand-in constant before substitution, as if that occurrence had been
  left unsubstituted;
- "wrong_term": one free occurrence of a block variable is replaced by a
  different closed term of its sort, so the substitution is not uniform;
- "ill_sorted": one vector entry is replaced by a closed term of the other
  sort, which the substituter refuses.

An occurrence plant is made only at a variable that occurs at least twice:
changing a variable's only occurrence gives another uniform substitution,
which the assertion entails. A hand row may name "swapped" (two same-sort
entries exchanged) as its first plant; that is also uniform, so it is
expected to be discarded.

An instance plant is kept only when at least one solver answers sat for
"(and assertion (not wrong))", which shows the wrong instance is not entailed;
a plant that no solver refutes is discarded and counted, and the row falls back
to an ill-sorted vector.

The fixture is a tab-separated file with a solver-identity header, following
the shape of tools/bench/nfa_reference_vectors.py.

The grammar's names are fixed: constants and bound variables use distinct
names, so no constant is ever textually identical to a bound variable. A
vector term is closed, and the substituter's capture-avoidance (and the
checker's closedness rule, which enforces it) guarantees it is never captured.
"""

import argparse
import hashlib
import os
import random
import subprocess
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve()
TOOL_PATH = HERE

# --- pinned reference solvers (resolved from env / arguments; no machine path) ---
# Solvers are located by AXIOM_BENCH_CVC5 / AXIOM_BENCH_Z3 (or --cvc5 / --z3);
# there is no machine-specific default.  The optional run wrapper and CPU
# affinity come from AXIOM_SMT_RUNNER / AXIOM_CPU_SET (or --runner / --cpu-set).
# The fixture header names each solver binary by the sha256 of its file.
# Finite model finding lets cvc5 answer sat for a planted wrong instance over
# the uninterpreted sorts; its unsat answers stay refutations.
CVC5_FLAGS = ["-L", "smt2.6", "--no-interactive", "--finite-model-find"]
Z3_FLAGS = []
RUN_TIMEOUT = 30
MEM_KB = 16000000
LOGIC = "ALL"
SEED = 823
GENERATED_ROWS = 220
MINIMUM_ROWS = 200
# Instance plants tried per row before the row falls back to an ill-sorted vector.
PLANT_ATTEMPTS = 3

# --- grammar symbols ---
# Sorts: U, V.  Constants: ca, cb (U), cv (V).  Functions: f (U -> U),
# g (U V -> U).  Predicates: p (U -> Bool), q (U U -> Bool), qv (U V -> Bool).
# Connectives: and, or, not, implies.  Equality on U and V.  Stand-ins for an
# unsubstituted occurrence: wu (U), wv (V).
SORTS = ("U", "V")
CONSTANTS = {"ca": "U", "cb": "U", "cv": "V"}
STAND_INS = {"U": "wu", "V": "wv"}
# Each function maps to its argument sorts and its result sort.
FUNCTIONS = {"f": (("U",), "U"), "g": (("U", "V"), "U")}
PREDICATES = {"p": ("U",), "q": ("U", "U"), "qv": ("U", "V")}
VARIABLE_NAMES = ("x", "y", "z", "w")


def resolve_solver(name, arg, required=True):
    env = "AXIOM_BENCH_CVC5" if name == "cvc5" else "AXIOM_BENCH_Z3"
    path = arg or os.environ.get(env)
    if not path:
        if required:
            raise SystemExit("%s binary not resolvable (set %s or pass --%s)"
                             % (name, env, name))
        return None
    return path


def resolve_runner(arg):
    return arg or os.environ.get("AXIOM_SMT_RUNNER")


def resolve_cpu(arg):
    return arg or os.environ.get("AXIOM_CPU_SET")


def solver_version(path):
    try:
        out = subprocess.run([path, "--version"], capture_output=True,
                             text=True, timeout=20)
        line = (out.stdout or out.stderr).splitlines()
        return line[0].strip() if line else "unknown"
    except Exception:
        return "unknown"


def sha256_file(path):
    h = hashlib.sha256()
    h.update(Path(path).read_bytes())
    return h.hexdigest()


# --- named-form terms ---
# A term is a tuple whose head is the constructor name:
#   ("const", name, sort)
#   ("var", name, sort)
#   ("app", name, args_tuple, result_sort)   # function/predicate
#   ("eq", left, right, result_sort)
#   ("and"|"or"|"implies", args_tuple)
#   ("not", term)
#   ("forall"|"exists", binders_tuple, body) # binders: ((name, sort), ...)


def const(name):
    if name in CONSTANTS:
        return ("const", name, CONSTANTS[name])
    for sort, stand_in in STAND_INS.items():
        if name == stand_in:
            return ("const", name, sort)
    raise ValueError("unknown constant %r" % name)


def var(name, sort):
    return ("var", name, sort)


def app(name, args):
    a = tuple(args)
    if name in FUNCTIONS:
        _, cod = FUNCTIONS[name]
    elif name in PREDICATES:
        cod = "Bool"
    else:
        raise ValueError("unknown function %r" % name)
    return ("app", name, a, cod)


def eq(left, right):
    return ("eq", left, right, "Bool")


def con(op, args):
    return (op, tuple(args))


def quant(kind, binders, body):
    return (kind, tuple((n, s) for (n, s) in binders), body)


def sort_of(term):
    """The sort of a named-form term."""
    t = term[0]
    if t in ("const", "var"):
        return term[2]
    if t in ("app", "eq"):
        return term[3]
    return "Bool"


def free_names(term, bound=frozenset()):
    """The free variable names of a named-form term."""
    t = term[0]
    if t == "var":
        return {term[1]} if term[1] not in bound else set()
    if t == "const":
        return set()
    if t == "app":
        return set().union(*[free_names(a, bound) for a in term[2]]) if term[2] else set()
    if t == "eq":
        return free_names(term[1], bound) | free_names(term[2], bound)
    if t in ("and", "or", "implies"):
        return set().union(*[free_names(a, bound) for a in term[1]]) if term[1] else set()
    if t == "not":
        return free_names(term[1], bound)
    if t in ("forall", "exists"):
        new_bound = bound | {b[0] for b in term[1]}
        return free_names(term[2], new_bound)
    raise ValueError("unknown term %r" % (term,))


class _Fresh:
    def __init__(self, used):
        self.used = set(used)

    def next(self, prefix):
        i = 0
        while True:
            cand = "%s_%d" % (prefix, i)
            if cand not in self.used:
                self.used.add(cand)
                return cand
            i += 1


def substitute(term, block, vector):
    """Capture-avoiding substitution of the block's variables by `vector`.

    `block` is the root binder block, a tuple ((name, sort), ...) in de Bruijn
    order (index 0 = the innermost variable, the assertion's last binder).
    `vector` is a tuple of closed terms in de Bruijn index order, one per block
    variable (index 0 = the innermost variable). A vector term of another sort
    than its variable, or an open one, is refused. Returns the instance as a
    named-form term.
    """
    k = len(block)
    if len(vector) != k:
        raise ValueError("vector length %d != block %d" % (len(vector), k))
    if term[0] != "forall" or len(term[1]) != k:
        raise ValueError("assertion is not a root universal block of %d vars" % k)
    for (name, sort), entry in zip(block, vector):
        if sort_of(entry) != sort:
            raise ValueError("vector entry for %s is of sort %s, not %s"
                             % (name, sort_of(entry), sort))
        if free_names(entry):
            raise ValueError("vector entry for %s is open" % name)
    # The instance is the root block's body with the block variables
    # substituted; inner quantifiers of the body are preserved.
    body = term[2]
    used = free_names(body) | {n for (n, _) in block}
    fresh = _Fresh(used)
    result = body
    # Substitute from the outermost variable to the innermost, so an outer
    # replacement cannot be disturbed by an inner substitution.  The block and
    # the vector are both in de Bruijn order: index idx (0 = the innermost
    # variable) names block[idx] and vector[idx].
    for idx in range(k - 1, -1, -1):
        result = _subst(result, block[idx][0], vector[idx], frozenset(), fresh)
    return result


def _subst(term, name, rep, bound, fresh):
    t = term[0]
    if t == "var":
        if term[1] in bound:
            return term
        return rep if term[1] == name else term
    if t == "const":
        return term
    if t == "app":
        return ("app", term[1], tuple(_subst(a, name, rep, bound, fresh)
                                      for a in term[2]), term[3])
    if t == "eq":
        return ("eq", _subst(term[1], name, rep, bound, fresh),
                _subst(term[2], name, rep, bound, fresh), term[3])
    if t in ("and", "or", "implies"):
        return (t, tuple(_subst(a, name, rep, bound, fresh) for a in term[1]))
    if t == "not":
        return ("not", _subst(term[1], name, rep, bound, fresh))
    if t in ("forall", "exists"):
        binders = term[1]
        body = term[2]
        new_bound = bound | {b[0] for b in binders}
        # Capture avoidance: if a free name of `rep` is bound by one of the
        # binders, rename that binder (and its scope) to a fresh name.
        free_rep = free_names(rep)
        new_binders = []
        for (bn, bs) in binders:
            if bn in free_rep:
                fresh_name = fresh.next(bs)
                body = _subst(body, bn, var(fresh_name, bs), frozenset(), fresh)
                new_bound = new_bound - {bn} | {fresh_name}
                new_binders.append((fresh_name, bs))
            else:
                new_binders.append((bn, bs))
        return (t, tuple(new_binders), _subst(body, name, rep, new_bound, fresh))
    raise ValueError("unknown term %r" % (term,))


def count_free(term, name, bound=frozenset()):
    """The number of free occurrences of variable `name` in `term`."""
    t = term[0]
    if t == "var":
        return 1 if term[1] == name and name not in bound else 0
    if t == "const":
        return 0
    if t == "app":
        return sum(count_free(a, name, bound) for a in term[2])
    if t == "eq":
        return count_free(term[1], name, bound) + count_free(term[2], name, bound)
    if t in ("and", "or", "implies"):
        return sum(count_free(a, name, bound) for a in term[1])
    if t == "not":
        return count_free(term[1], name, bound)
    if t in ("forall", "exists"):
        return count_free(term[2], name, bound | {b[0] for b in term[1]})
    raise ValueError("unknown term %r" % (term,))


def replace_free_occurrence(term, name, occurrence, replacement):
    """Return `term` with free occurrence number `occurrence` (depth-first,
    left to right, from zero) of variable `name` replaced by `replacement`."""
    counter = [occurrence]

    def walk(term, bound):
        t = term[0]
        if t == "var":
            if term[1] == name and name not in bound:
                counter[0] -= 1
                if counter[0] == -1:
                    return replacement
            return term
        if t == "const":
            return term
        if t == "app":
            return ("app", term[1], tuple(walk(a, bound) for a in term[2]), term[3])
        if t == "eq":
            return ("eq", walk(term[1], bound), walk(term[2], bound), term[3])
        if t in ("and", "or", "implies"):
            return (t, tuple(walk(a, bound) for a in term[1]))
        if t == "not":
            return ("not", walk(term[1], bound))
        if t in ("forall", "exists"):
            return (t, term[1], walk(term[2], bound | {b[0] for b in term[1]}))
        raise ValueError("unknown term %r" % (term,))

    out = walk(term, frozenset())
    if counter[0] >= 0:
        raise ValueError("variable %s has fewer than %d free occurrences"
                         % (name, occurrence + 1))
    return out


# --- SMT-LIB printing ---

def smt_term(term):
    t = term[0]
    if t == "const":
        return term[1]
    if t == "var":
        return term[1]
    if t == "app":
        return "(%s %s)" % (term[1], " ".join(smt_term(a) for a in term[2]))
    if t == "eq":
        return "(= %s %s)" % (smt_term(term[1]), smt_term(term[2]))
    if t in ("and", "or"):
        return "(%s %s)" % (t, " ".join(smt_term(a) for a in term[1]))
    if t == "implies":
        return "(=> %s %s)" % (smt_term(term[1][0]), smt_term(term[1][1]))
    if t == "not":
        return "(not %s)" % smt_term(term[1])
    if t in ("forall", "exists"):
        bs = " ".join("(%s %s)" % (n, s) for (n, s) in term[1])
        return "(%s (%s) %s)" % (t, bs, smt_term(term[2]))
    raise ValueError("unknown term %r" % (term,))


def smt_vector(vector):
    """The vector as one list of closed SMT-LIB terms, in de Bruijn order."""
    return "(%s)" % " ".join(smt_term(v) for v in vector)


PRELUDE = (
    "(set-logic %s)\n"
    "(declare-sort U 0)\n"
    "(declare-sort V 0)\n"
    "(declare-const ca U)\n"
    "(declare-const cb U)\n"
    "(declare-const cv V)\n"
    "(declare-const wu U)\n"
    "(declare-const wv V)\n"
    "(declare-fun f (U) U)\n"
    "(declare-fun g (U V) U)\n"
    "(declare-fun p (U) Bool)\n"
    "(declare-fun q (U U) Bool)\n"
    "(declare-fun qv (U V) Bool)\n"
) % LOGIC


def entailment_query(assertion, instance):
    """The SMT-LIB script whose unsat answer shows `assertion` entails
    `instance`."""
    return "".join([
        PRELUDE,
        "(assert (and %s (not %s)))\n" % (smt_term(assertion), smt_term(instance)),
        "(check-sat)\n",
    ])


# --- the rows ---
# Each row: (id, assertion, block, vector).  block: tuple of (name, sort),
# innermost first (de Bruijn order).  vector: tuple of closed named-form terms
# in de Bruijn index order (index 0 = innermost).


def block_of(assertion):
    """The root block of a universal assertion, in de Bruijn order."""
    return tuple(reversed(assertion[1]))


def row_rows():
    """The hand-written rows: (id, assertion, block, vector, wrong_kind), with
    the block in de Bruijn order and `wrong_kind` the plant tried first."""
    rows = []

    # r1: single U block; body pins x via q x (f x).
    a1 = quant("forall", [("x", "U")], app("q", (var("x", "U"), app("f", (var("x", "U"),)))))
    rows.append(("r1", a1, (("x", "U"),), (const("ca"),), "unsubstituted"))

    # r2: mixed block (x U, y V); innermost y last.
    a2 = quant("forall", [("x", "U"), ("y", "V")],
               app("qv", (var("x", "U"), var("y", "V"))))
    rows.append(("r2", a2, (("y", "V"), ("x", "U")),
                 (const("cv"), const("ca")),  # idx0=y=cv, idx1=x=ca
                 "unsubstituted"))

    # r3: shadowing -- the inner binder reuses the outer name; the outer x
    # still appears in the body (q x x), so the substitution reaches it.
    a3 = quant("forall", [("x", "U")],
               con("and", (app("q", (var("x", "U"), var("x", "U"))),
                           quant("forall", [("x", "U")], app("p", (var("x", "U"),))))))
    rows.append(("r3", a3, (("x", "U"),), (const("ca"),), "unsubstituted"))

    # r4: nested exists.
    a4 = quant("forall", [("x", "U")],
               quant("exists", [("z", "U")], app("q", (var("x", "U"), var("z", "U")))))
    rows.append(("r4", a4, (("x", "U"),), (const("ca"),), "unsubstituted"))

    # r5: three-variable mixed block (x U, y V, z U); innermost z last.
    a5 = quant("forall", [("x", "U"), ("y", "V"), ("z", "U")],
               app("qv", (app("f", (var("x", "U"),)), var("y", "V"))))
    rows.append(("r5", a5, (("z", "U"), ("y", "V"), ("x", "U")),
                 (const("ca"), const("cv"), const("cb")),  # idx0=z=ca, idx1=y=cv, idx2=x=cb
                 "swapped"))

    # r6: implication body.
    p1 = app("p", (var("x", "U"),))
    p2 = app("p", (app("f", (var("x", "U"),)),))
    a6 = quant("forall", [("x", "U")], con("implies", (p1, p2)))
    rows.append(("r6", a6, (("x", "U"),), (const("ca"),), "unsubstituted"))

    # r7: equality body (x under two inner binders).
    a7 = quant("forall", [("x", "U")],
               quant("forall", [("y", "U"), ("z", "V")],
                     eq(var("x", "U"), app("g", (var("y", "U"), var("z", "V"))))))
    rows.append(("r7", a7, (("x", "U"),), (const("ca"),), "unsubstituted"))

    return rows


CLOSED_TERMS = {
    "U": (("const", "ca"), ("const", "cb"), ("f", "ca"), ("f", "cb"),
          ("g", "ca"), ("ff", "cb")),
    "V": (("const", "cv"),),
}


def closed_term(rng, sort):
    """A random closed term of `sort` from a fixed menu."""
    shape, leaf = rng.choice(CLOSED_TERMS[sort])
    if shape == "const":
        return const(leaf)
    if shape == "f":
        return app("f", (const(leaf),))
    if shape == "ff":
        return app("f", (app("f", (const(leaf),)),))
    return app("g", (const(leaf), const("cv")))


def random_term(rng, sort, scope, depth):
    """A random term of `sort` (U or V) over the variables in `scope`."""
    in_scope = [name for (name, s) in visible(scope) if s == sort]
    if sort == "V":
        if in_scope and rng.random() < 0.7:
            return var(rng.choice(in_scope), "V")
        return const("cv")
    roll = rng.random()
    if in_scope and (roll < 0.55 or depth <= 0):
        return var(rng.choice(in_scope), "U")
    if depth <= 0 or roll < 0.7:
        return const(rng.choice(("ca", "cb")))
    if roll < 0.87:
        return app("f", (random_term(rng, "U", scope, depth - 1),))
    return app("g", (random_term(rng, "U", scope, depth - 1),
                     random_term(rng, "V", scope, depth - 1)))


def visible(scope):
    """The variables visible in `scope` (outermost first): an inner binder
    hides an outer one of the same name."""
    seen = {}
    for name, sort in scope:
        seen[name] = sort
    return list(seen.items())


def random_atom(rng, scope):
    roll = rng.random()
    if roll < 0.25:
        return app("p", (random_term(rng, "U", scope, 2),))
    if roll < 0.5:
        return app("q", (random_term(rng, "U", scope, 2), random_term(rng, "U", scope, 2)))
    if roll < 0.7:
        return app("qv", (random_term(rng, "U", scope, 2), random_term(rng, "V", scope, 1)))
    if roll < 0.9:
        return eq(random_term(rng, "U", scope, 2), random_term(rng, "U", scope, 2))
    return eq(random_term(rng, "V", scope, 1), random_term(rng, "V", scope, 1))


def random_formula(rng, scope, depth):
    """A random formula over `scope`; may nest quantifiers whose binders reuse
    (and so shadow) a name already in scope."""
    roll = rng.random()
    if depth <= 0 or roll < 0.3:
        return random_atom(rng, scope)
    if roll < 0.45:
        return con("and", (random_formula(rng, scope, depth - 1),
                           random_formula(rng, scope, depth - 1)))
    if roll < 0.58:
        return con("or", (random_formula(rng, scope, depth - 1),
                          random_formula(rng, scope, depth - 1)))
    if roll < 0.68:
        return con("implies", (random_formula(rng, scope, depth - 1),
                               random_formula(rng, scope, depth - 1)))
    if roll < 0.78:
        return ("not", random_formula(rng, scope, depth - 1))
    kind = "forall" if roll < 0.9 else "exists"
    count = rng.choice((1, 1, 2))
    binders = [(rng.choice(VARIABLE_NAMES), rng.choice(("U", "U", "V")))
               for _ in range(count)]
    if count == 2 and binders[0][0] == binders[1][0]:
        binders = binders[:1]
    body = random_formula(rng, scope + binders, depth - 1)
    return quant(kind, binders, body)


def generated_rows(seed=SEED, count=GENERATED_ROWS):
    """`count` seeded random rows (id, assertion, vector). Every block variable
    occurs free in the body, so each substitution reaches the instance, and
    one occurs at least twice, so a wrong instance can be planted at one of
    its occurrences."""
    rng = random.Random(seed)
    rows = []
    while len(rows) < count:
        size = rng.choice((1, 1, 2, 2, 3))
        names = rng.sample(VARIABLE_NAMES, size)
        binders = [(name, rng.choice(("U", "U", "V"))) for name in names]
        body = random_formula(rng, binders, rng.choice((1, 2, 3)))
        occurrences = [count_free(body, name) for (name, _) in binders]
        if min(occurrences) == 0 or max(occurrences) < 2:
            continue
        assertion = quant("forall", binders, body)
        vector = tuple(closed_term(rng, sort) for (_, sort) in block_of(assertion))
        rows.append(("g%03d" % len(rows), assertion, vector))
    return rows


def all_rows():
    """Every row as (id, assertion, vector, first plant kind or None)."""
    hand = [(rid, assertion, vector, kind)
            for (rid, assertion, _, vector, kind) in row_rows()]
    return hand + [row + (None,) for row in generated_rows()]


def swapped_plant(assertion, vector):
    """The instance with two same-sort vector entries exchanged, or None. It is
    again a uniform substitution, so a universal assertion entails it."""
    block = block_of(assertion)
    for i in range(len(block)):
        for j in range(i + 1, len(block)):
            if block[i][1] == block[j][1] and vector[i] != vector[j]:
                swapped = list(vector)
                swapped[i], swapped[j] = swapped[j], swapped[i]
                return ("swapped", substitute(assertion, block, tuple(swapped)))
    return None


def instance_plants(rng, assertion, vector, first=None):
    """Candidate wrong instances (kind, instance), each differing from the
    substituted instance. Apart from a swap tried first, each changes one free
    occurrence of a block variable that occurs at least twice: changing a
    variable's only occurrence gives another uniform substitution, which the
    assertion entails."""
    block = block_of(assertion)
    expected = substitute(assertion, block, vector)
    body = assertion[2]
    plants = []
    if first == "swapped":
        swap = swapped_plant(assertion, vector)
        if swap is not None and swap[1] != expected:
            plants.append(swap)
    candidates = [index for index in range(len(block))
                  if count_free(body, block[index][0]) >= 2]
    for _ in range(PLANT_ATTEMPTS * 4):
        if not candidates or len(plants) >= PLANT_ATTEMPTS:
            break
        index = rng.choice(candidates)
        name, sort = block[index]
        occurrences = count_free(body, name)
        occurrence = rng.randrange(occurrences)
        if rng.random() < 0.5:
            kind, replacement = "unsubstituted", const(STAND_INS[sort])
        else:
            kind = "wrong_term"
            replacement = closed_term(rng, sort)
            if replacement == vector[index]:
                continue
        slipped = (assertion[0], assertion[1],
                   replace_free_occurrence(body, name, occurrence, replacement))
        wrong = substitute(slipped, block, vector)
        if wrong != expected and (kind, wrong) not in plants:
            plants.append((kind, wrong))
    return plants


def ill_sorted_vector(rng, assertion, vector):
    """`vector` with one entry replaced by a closed term of the other sort."""
    block = block_of(assertion)
    index = rng.randrange(len(block))
    other = "V" if block[index][1] == "U" else "U"
    wrong = list(vector)
    wrong[index] = closed_term(rng, other)
    return tuple(wrong)


# --- solver confirmation ---

def run_solver(solver, flags, script, path, runner, cpu_set):
    """Run the solver on `script` (written to `path`) and return the check-sat
    answer ('sat', 'unsat', or 'unknown')."""
    Path(path).write_text(script)
    argv = []
    if runner:
        argv += [runner]
    if cpu_set:
        argv += ["taskset", "-c", cpu_set]
    argv += [solver] + flags + [str(path)]
    try:
        proc = subprocess.run(argv, capture_output=True, text=True, timeout=RUN_TIMEOUT,
                              preexec_fn=_limit_memory)
        for line in reversed(proc.stdout.splitlines()):
            line = line.strip()
            if line in ("sat", "unsat", "unknown"):
                return line
        return "unknown"
    except subprocess.TimeoutExpired:
        return "unknown"


def _limit_memory():
    import resource
    limit = MEM_KB * 1024
    resource.setrlimit(resource.RLIMIT_AS, (limit, limit))


def tool_sha256():
    return hashlib.sha256(TOOL_PATH.read_bytes()).hexdigest()


FIXTURE = HERE.parents[2] / "crates/axiom-smt/tests" / "fixtures" / "quantified-instances" / "instances.tsv"
COLUMNS = ["id", "assertion", "vector", "expected", "wrong_kind", "wrong_vector", "wrong",
           "cvc5_expected", "z3_expected", "cvc5_wrong", "z3_wrong"]


class Oracle:
    """Both solvers over a pool of workers; each query gets its own file."""

    def __init__(self, cvc5, z3, workdir, runner, cpu_set, jobs):
        self.cvc5, self.z3 = cvc5, z3
        self.workdir, self.runner, self.cpu_set = workdir, runner, cpu_set
        self.pool = ThreadPoolExecutor(max_workers=jobs)

    def answers(self, tag, assertion, instance):
        script = entailment_query(assertion, instance)
        futures = [
            self.pool.submit(run_solver, self.cvc5, CVC5_FLAGS, script,
                             Path(self.workdir) / ("%s.cvc5.smt2" % tag),
                             self.runner, self.cpu_set),
            self.pool.submit(run_solver, self.z3, Z3_FLAGS, script,
                             Path(self.workdir) / ("%s.z3.smt2" % tag),
                             self.runner, self.cpu_set),
        ]
        return futures


def confirm(rows, oracle, seed=SEED):
    """Run the solvers over every row; return the kept rows and the counts of
    rows and plants set aside."""
    rng = random.Random(seed + 1)
    pending = []
    for (rid, assertion, vector, first) in rows:
        block = block_of(assertion)
        expected = substitute(assertion, block, vector)
        plants = instance_plants(rng, assertion, vector, first)
        fallback = ill_sorted_vector(rng, assertion, vector)
        pending.append((rid, assertion, vector, expected, plants, fallback,
                        oracle.answers("exp_%s" % rid, assertion, expected),
                        [oracle.answers("wrg_%s_%d" % (rid, n), assertion, wrong)
                         for n, (_, wrong) in enumerate(plants)]))
    kept, counts = [], {"unconfirmed_rows": 0, "unrefuted_plants": 0, "ill_sorted_fallbacks": 0}
    for (rid, assertion, vector, expected, plants, fallback, exp_f, wrong_fs) in pending:
        cvc5_expected, z3_expected = (f.result() for f in exp_f)
        if (cvc5_expected, z3_expected) != ("unsat", "unsat"):
            counts["unconfirmed_rows"] += 1
            for futures in wrong_fs:
                for f in futures:
                    f.result()
            continue
        row = {"id": rid, "assertion": smt_term(assertion), "vector": smt_vector(vector),
               "expected": smt_term(expected), "cvc5_expected": cvc5_expected,
               "z3_expected": z3_expected}
        chosen = None
        for (kind, wrong), futures in zip(plants, wrong_fs):
            cvc5_wrong, z3_wrong = (f.result() for f in futures)
            if chosen is None and "sat" in (cvc5_wrong, z3_wrong):
                chosen = (kind, smt_vector(vector), smt_term(wrong), cvc5_wrong, z3_wrong)
            elif chosen is None:
                counts["unrefuted_plants"] += 1
        if chosen is None:
            try:
                substitute(assertion, block_of(assertion), fallback)
            except ValueError:
                pass
            else:
                raise AssertionError("the substituter accepted an ill-sorted vector")
            counts["ill_sorted_fallbacks"] += 1
            chosen = ("ill_sorted", smt_vector(fallback), "-", "-", "-")
        (row["wrong_kind"], row["wrong_vector"], row["wrong"],
         row["cvc5_wrong"], row["z3_wrong"]) = chosen
        kept.append(row)
    return kept, counts


def header_lines(rows, solver_info, counts):
    out = ["# schema quantified-instances v2",
           "# tool_sha256 %s" % tool_sha256(),
           "# seed %d" % SEED]
    for name, (version, sha) in solver_info.items():
        flags = " ".join(CVC5_FLAGS if name == "cvc5" else Z3_FLAGS)
        out.append("# %s_version %s" % (name, version))
        out.append("# %s_bin_sha256 %s" % (name, sha))
        out.append("# %s_flags %s" % (name, flags if flags else "(none)"))
    out.append("# rows %d" % len(rows))
    for key in sorted(counts):
        out.append("# %s %d" % (key, counts[key]))
    out.append("# format id<TAB>assertion<TAB>vector<TAB>expected<TAB>wrong_kind<TAB>"
               "wrong_vector<TAB>wrong<TAB>cvc5_expected<TAB>z3_expected<TAB>cvc5_wrong<TAB>"
               "z3_wrong; assertion/expected/wrong are SMT-LIB; a vector is one list of "
               "closed terms in de Bruijn order; solver cells are sat/unsat/unknown; an "
               "ill_sorted row has no wrong instance and no solver cells (-)")
    return out


def write_fixture(path, rows, solver_info, counts):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    lines = header_lines(rows, solver_info, counts)
    lines.append("\t".join(COLUMNS))
    for r in rows:
        lines.append("\t".join(r[c] for c in COLUMNS))
    path.write_text("\n".join(lines) + "\n")


def generate(path=FIXTURE, cvc5_arg=None, z3_arg=None, runner_arg=None,
             cpu_arg=None, jobs=8):
    cvc5 = resolve_solver("cvc5", cvc5_arg)
    z3 = resolve_solver("z3", z3_arg)
    runner = resolve_runner(runner_arg)
    cpu = resolve_cpu(cpu_arg)
    workdir = Path(tempfile.mkdtemp(prefix="quantified_instance_vectors-"))
    oracle = Oracle(cvc5, z3, workdir, runner, cpu, jobs)
    kept, counts = confirm(all_rows(), oracle)
    if len(kept) < MINIMUM_ROWS:
        raise SystemExit("only %d rows confirmed by both solvers, below %d"
                         % (len(kept), MINIMUM_ROWS))
    solver_info = {"cvc5": (solver_version(cvc5), sha256_file(cvc5)),
                   "z3": (solver_version(z3), sha256_file(z3))}
    write_fixture(Path(path), kept, solver_info, counts)
    return dict(counts, rows=len(kept))


def main(argv=None):
    parser = argparse.ArgumentParser(
        description="Independent instance vectors for universal instantiation.")
    parser.add_argument("--cvc5", help="path to the cvc5 binary")
    parser.add_argument("--z3", help="path to the z3 binary (not a wrapper script)")
    parser.add_argument("--runner", help="run wrapper command")
    parser.add_argument("--cpu-set", help="CPU affinity set")
    parser.add_argument("--jobs", type=int, default=8, help="solver runs at once")
    parser.add_argument("--out", default=str(FIXTURE), help="fixture path")
    args = parser.parse_args(argv)
    summary = generate(args.out, args.cvc5, args.z3, args.runner, args.cpu_set, args.jobs)
    import json
    print(json.dumps(summary, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
