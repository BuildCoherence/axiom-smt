#!/usr/bin/env python3
"""Independent Skolemization vectors for the Skolem witness check.

Each row is an assertion over the grammar of quantified_instance_vectors.py,
one existential block in positive position or universal block in negative
position, and the Skolemized assertion: the block replaced by its body with
each block variable replaced by a fresh witness applied to every enclosing
universal variable, outermost first. The Skolemizer here works on NAMED
variables with capture-avoiding substitution, so it shares no de Bruijn
arithmetic with the checker under test.

A row is kept only when both cvc5 and Z3 confirm the pair is equisatisfiable:
each solver decides the original and the Skolemized assertion with the same
answer, and answers unsat for "(and skolemized (not original))", because the
Skolemized assertion entails the original. Each row also plants one wrong
step the checker must refuse:

- "constant_witness": the witnesses drop their dependencies (only where the
  block has enclosing universal variables);
- "reversed": a block of the wrong polarity, Skolemized the same way;
- "wrong_occurrence": one witness occurrence in the conclusion is replaced by
  an original constant of its sort.

The fixture is a tab-separated file with a solver-identity header.
"""

import argparse
import hashlib
import importlib.util
import json
import random
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve()
_spec = importlib.util.spec_from_file_location(
    "quantified_instance_vectors", HERE.with_name("quantified_instance_vectors.py"))
iv = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(iv)

SEED = 2823
GENERATED_ROWS = 260
MINIMUM_ROWS = 200
FIXTURE = HERE.parents[2] / "crates/axiom-smt/tests" / "fixtures" / "quantified-skolem" / "pairs.tsv"
COLUMNS = ["id", "assertion", "path", "witnesses", "conclusion",
           "cvc5_original", "cvc5_conclusion", "cvc5_entails",
           "z3_original", "z3_conclusion", "z3_entails",
           "wrong_kind", "wrong_path", "wrong_witnesses", "wrong_conclusion"]


def children(term):
    """The argument positions of a named-form term and the subterms there;
    a quantifier's body is its argument 0."""
    t = term[0]
    if t == "app":
        return list(enumerate(term[2]))
    if t == "eq":
        return [(0, term[1]), (1, term[2])]
    if t in ("and", "or", "implies"):
        return list(enumerate(term[1]))
    if t == "not":
        return [(0, term[1])]
    if t in ("forall", "exists"):
        return [(0, term[2])]
    return []


def with_child(term, position, child):
    """`term` with the subterm at argument `position` replaced by `child`."""
    t = term[0]
    if t == "app":
        args = list(term[2])
        args[position] = child
        return ("app", term[1], tuple(args), term[3])
    if t == "eq":
        return ("eq", child, term[2], term[3]) if position == 0 else ("eq", term[1], child, term[3])
    if t in ("and", "or", "implies"):
        args = list(term[1])
        args[position] = child
        return (t, tuple(args))
    if t == "not":
        return ("not", child)
    if t in ("forall", "exists"):
        return (t, term[1], child)
    raise ValueError("no argument %d in %r" % (position, term))


def blocks(term):
    """Every quantifier occurrence of a formula: (path, node, positive,
    enclosing, universal_context, polar). `enclosing` lists the binders above
    it, outermost first; `universal_context` is whether every quantifier above
    is universal in its polarity; `polar` is whether every connective above
    gives a polarity."""
    out = []

    def walk(node, path, positive, enclosing, universal, polar):
        t = node[0]
        if t in ("forall", "exists"):
            out.append((tuple(path), node, positive, tuple(enclosing), universal, polar))
            context = (t == "forall") == positive
            walk(node[2], path + [0], positive, enclosing + list(node[1]),
                 universal and context, polar)
            return
        if t == "not":
            walk(node[1], path + [0], not positive, enclosing, universal, polar)
        elif t == "implies":
            walk(node[1][0], path + [0], not positive, enclosing, universal, polar)
            walk(node[1][1], path + [1], positive, enclosing, universal, polar)
        elif t in ("and", "or"):
            for i, a in enumerate(node[1]):
                walk(a, path + [i], positive, enclosing, universal, polar)
        elif t == "eq" and node[3] == "Bool":
            walk(node[1], path + [0], positive, enclosing, universal, False)
            walk(node[2], path + [1], positive, enclosing, universal, False)

    walk(term, [], True, [], True, True)
    return out


def at_path(term, path):
    for position in path:
        term = dict(children(term))[position]
    return term


def replace_at(term, path, replacement):
    if not path:
        return replacement
    child = dict(children(term))[path[0]]
    return with_child(term, path[0], replace_at(child, path[1:], replacement))


def skolemize(assertion, path, enclosing, witnesses):
    """The assertion with the block at `path` replaced by its body, each block
    variable replaced by its witness applied to the enclosing variables.
    `witnesses` is in de Bruijn order (index 0 the innermost variable): tuples
    (name, dependencies) where dependencies are enclosing binder names,
    outermost first, or () for a constant."""
    block = at_path(assertion, path)
    variables = list(reversed(block[1]))
    body = block[2]
    fresh = iv._Fresh(iv.free_names(body) | {n for (n, _) in block[1]}
                      | {n for (n, _) in enclosing})
    # Substitute from the outermost block variable inwards (de Bruijn order
    # reversed), so a later binder of the block shadows an earlier one.
    for index in range(len(variables) - 1, -1, -1):
        name, sort = variables[index]
        witness_name, dependencies = witnesses[index]
        sorts = dict(enclosing)
        if dependencies:
            application = ("app", witness_name,
                           tuple(iv.var(d, sorts[d]) for d in dependencies), sort)
        else:
            application = ("const", witness_name, sort)
        body = iv._subst(body, name, application, frozenset(), fresh)
    return replace_at(assertion, list(path), body)


def witness_cell(witnesses, enclosing):
    """The witnesses as one list: (name (argument sorts) result (dependency
    indices)), with dependencies as de Bruijn indices at the block."""
    count = len(enclosing)
    items = []
    for (name, sort, dependencies) in witnesses:
        positions = [max(i for i, (n, _) in enumerate(enclosing) if n == d) for d in dependencies]
        sorts = " ".join(enclosing[p][1] for p in positions)
        indices = " ".join(str(count - 1 - p) for p in positions)
        items.append("(%s (%s) %s (%s))" % (name, sorts, sort, indices))
    return "(%s)" % " ".join(items)


def unique_names(block, enclosing):
    """Whether every enclosing binder has its own name, none shared with a
    variable of the block, so a witness's dependencies name them unambiguously."""
    names = [n for (n, _) in enclosing]
    return (all(names.count(n) == 1 for n in names)
            and not {n for (n, _) in block[1]} & set(names))


def plan(assertion, path, enclosing):
    """The witnesses of the block at `path`: (name, sort, dependencies), in
    de Bruijn order."""
    block = at_path(assertion, path)
    variables = list(reversed(block[1]))
    dependencies = tuple(n for (n, _) in enclosing)
    return [("sk%d" % i, sort, dependencies) for i, (_, sort) in enumerate(variables)]


def random_assertion(rng):
    """A closed formula with at least one quantifier, built by the instance
    generator's grammar; most are under a universal block, so a nested
    block has a universal context."""
    while True:
        if rng.random() < 0.7:
            names = rng.sample(iv.VARIABLE_NAMES, rng.choice((1, 1, 2)))
            binders = [(name, rng.choice(("U", "U", "V"))) for name in names]
            body = iv.random_formula(rng, binders, rng.choice((2, 3, 3)))
            formula = iv.quant("forall", binders, body)
        else:
            formula = iv.random_formula(rng, [], rng.choice((2, 3, 3, 4)))
        if blocks(formula) and not iv.free_names(formula):
            return formula


def candidate_rows(seed=SEED, count=GENERATED_ROWS):
    """Seeded rows: (id, assertion, path, enclosing, witnesses, wrong) with
    `wrong` = (kind, path, enclosing, witnesses, conclusion or None)."""
    rng = random.Random(seed)
    rows = []
    while len(rows) < count:
        assertion = random_assertion(rng)
        found = blocks(assertion)
        good = [b for b in found
                if b[5] and b[4] and unique_names(b[1], b[3])
                and ((b[1][0] == "exists") == b[2])]
        if not good:
            continue
        dependent = [b for b in good if b[3]]
        if dependent and rng.random() < 0.8:
            good = dependent
        path, block, positive, enclosing, _, _ = rng.choice(good)
        witnesses = plan(assertion, path, enclosing)
        conclusion = skolemize(assertion, path, enclosing,
                               [(n, d) for (n, _, d) in witnesses])
        reversed_blocks = [b for b in found
                           if b[5] and b[4] and unique_names(b[1], b[3])
                           and ((b[1][0] == "exists") != b[2])]
        occurring = [w for w in witnesses if mentions(conclusion, w[0])]
        kinds = ["wrong_occurrence"] if occurring else []
        if enclosing:
            kinds.append("constant_witness")
        if reversed_blocks:
            kinds.append("reversed")
        if not kinds:
            continue
        kind = rng.choice(kinds)
        if kind == "constant_witness":
            constant = [(n, s, ()) for (n, s, _) in witnesses]
            wrong = (kind, path, enclosing, constant,
                     skolemize(assertion, path, enclosing, [(n, ()) for (n, _, _) in constant]))
        elif kind == "reversed":
            rpath, _, _, renclosing, _, _ = rng.choice(reversed_blocks)
            rwitnesses = plan(assertion, rpath, renclosing)
            wrong = (kind, rpath, renclosing, rwitnesses,
                     skolemize(assertion, rpath, renclosing,
                               [(n, d) for (n, _, d) in rwitnesses]))
        else:
            name, sort, _ = rng.choice(occurring)
            replacement = iv.const("ca" if sort == "U" else "cv")
            wrong_conclusion = replace_first_application(conclusion, name, replacement)
            wrong = (kind, path, enclosing, witnesses, wrong_conclusion)
        rows.append(("s%03d" % len(rows), assertion, path, enclosing, witnesses,
                     conclusion, wrong))
    return rows


def mentions(term, name):
    """Whether `term` applies the symbol `name`."""
    if term[0] in ("app", "const") and term[1] == name:
        return True
    return any(mentions(child, name) for (_, child) in children(term))


def replace_first_application(term, name, replacement):
    """`term` with its first application of `name` replaced."""
    done = [False]

    def walk(node):
        if done[0]:
            return node
        if node[0] in ("app", "const") and node[1] == name:
            done[0] = True
            return replacement
        out = node
        for position, child in children(node):
            new = walk(child)
            if new is not child:
                out = with_child(out, position, new)
        return out

    result = walk(term)
    if not done[0]:
        raise ValueError("no application of %s" % name)
    return result


def prelude(witnesses, enclosing):
    sorts = dict(enclosing)
    lines = [iv.PRELUDE]
    for (name, sort, dependencies) in witnesses:
        lines.append("(declare-fun %s (%s) %s)\n"
                     % (name, " ".join(sorts[d] for d in dependencies), sort))
    return "".join(lines)


def scripts(assertion, conclusion, witnesses, enclosing):
    head = prelude(witnesses, enclosing)
    return {
        "original": head + "(assert %s)\n(check-sat)\n" % iv.smt_term(assertion),
        "conclusion": head + "(assert %s)\n(check-sat)\n" % iv.smt_term(conclusion),
        "entails": head + "(assert (and %s (not %s)))\n(check-sat)\n"
        % (iv.smt_term(conclusion), iv.smt_term(assertion)),
    }


def confirm(rows, cvc5, z3, workdir, runner, cpu_set, jobs):
    from concurrent.futures import ThreadPoolExecutor
    pool = ThreadPoolExecutor(max_workers=jobs)
    pending = []
    for row in rows:
        (rid, assertion, path, enclosing, witnesses, conclusion, wrong) = row
        futures = {}
        for key, script in scripts(assertion, conclusion, witnesses, enclosing).items():
            for solver_name, solver, flags in (("cvc5", cvc5, iv.CVC5_FLAGS), ("z3", z3, iv.Z3_FLAGS)):
                futures["%s_%s" % (solver_name, key)] = pool.submit(
                    iv.run_solver, solver, flags, script,
                    Path(workdir) / ("%s.%s.%s.smt2" % (rid, key, solver_name)),
                    runner, cpu_set)
        pending.append((row, futures))
    kept, counts = [], {"unconfirmed_rows": 0}
    for (row, futures) in pending:
        answers = {key: f.result() for key, f in futures.items()}
        confirmed = all(
            answers["%s_original" % s] in ("sat", "unsat")
            and answers["%s_original" % s] == answers["%s_conclusion" % s]
            and answers["%s_entails" % s] == "unsat"
            for s in ("cvc5", "z3"))
        if not confirmed:
            counts["unconfirmed_rows"] += 1
            continue
        kept.append((row, answers))
    return kept, counts


def cells(row, answers):
    (rid, assertion, path, enclosing, witnesses, conclusion, wrong) = row
    (kind, wpath, wenclosing, wwitnesses, wconclusion) = wrong
    out = {"id": rid, "assertion": iv.smt_term(assertion),
           "path": "(%s)" % " ".join(str(p) for p in path),
           "witnesses": witness_cell(witnesses, enclosing),
           "conclusion": iv.smt_term(conclusion),
           "wrong_kind": kind, "wrong_path": "(%s)" % " ".join(str(p) for p in wpath),
           "wrong_witnesses": witness_cell(wwitnesses, wenclosing),
           "wrong_conclusion": iv.smt_term(wconclusion)}
    out.update(answers)
    return out


def generate(path=FIXTURE, cvc5_arg=None, z3_arg=None, runner_arg=None, cpu_arg=None, jobs=8):
    cvc5 = iv.resolve_solver("cvc5", cvc5_arg)
    z3 = iv.resolve_solver("z3", z3_arg)
    runner = iv.resolve_runner(runner_arg)
    cpu = iv.resolve_cpu(cpu_arg)
    workdir = Path(tempfile.mkdtemp(prefix="quantified_skolem_vectors-"))
    kept, counts = confirm(candidate_rows(), cvc5, z3, workdir, runner, cpu, jobs)
    if len(kept) < MINIMUM_ROWS:
        raise SystemExit("only %d rows confirmed by both solvers, below %d"
                         % (len(kept), MINIMUM_ROWS))
    lines = ["# schema quantified-skolem v1",
             "# tool_sha256 %s" % hashlib.sha256(HERE.read_bytes()).hexdigest(),
             "# grammar_sha256 %s" % iv.tool_sha256(),
             "# seed %d" % SEED]
    for name, solver, flags in (("cvc5", cvc5, iv.CVC5_FLAGS), ("z3", z3, iv.Z3_FLAGS)):
        lines.append("# %s_version %s" % (name, iv.solver_version(solver)))
        lines.append("# %s_bin_sha256 %s" % (name, iv.sha256_file(solver)))
        lines.append("# %s_flags %s" % (name, " ".join(flags) if flags else "(none)"))
    lines.append("# rows %d" % len(kept))
    for key in sorted(counts):
        lines.append("# %s %d" % (key, counts[key]))
    lines.append("# format: a path is a list of argument positions from the root (a "
                 "quantifier's body is 0); witnesses are (name (argument sorts) result "
                 "(dependency indices)) in de Bruijn order; solver cells are sat/unsat/unknown")
    lines.append("\t".join(COLUMNS))
    for row, answers in kept:
        c = cells(row, answers)
        lines.append("\t".join(c[column] for column in COLUMNS))
    out = Path(path)
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text("\n".join(lines) + "\n")
    return dict(counts, rows=len(kept))


def main(argv=None):
    parser = argparse.ArgumentParser(description="Independent Skolemization vectors.")
    parser.add_argument("--cvc5", help="path to the cvc5 binary")
    parser.add_argument("--z3", help="path to the z3 binary (not a wrapper script)")
    parser.add_argument("--runner", help="run wrapper command")
    parser.add_argument("--cpu-set", help="CPU affinity set")
    parser.add_argument("--jobs", type=int, default=8, help="solver runs at once")
    parser.add_argument("--out", default=str(FIXTURE), help="fixture path")
    args = parser.parse_args(argv)
    print(json.dumps(generate(args.out, args.cvc5, args.z3, args.runner, args.cpu_set,
                              args.jobs), indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
