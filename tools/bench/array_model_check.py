#!/usr/bin/env python3
"""Independently check the array lane's models against both reference solvers.

Each model is written as assertions over its QF_AX original: the original's
constants are pinned to the model's value symbols, the arrays are pinned over
the named index universe, and the original's assertions are added. Both solvers
must agree with the verdict the model warrants: the twenty base models are sat;
a single-value alteration the evaluator vetoes is unsat and one it accepts is
sat; the oracle's falsifying alterations are unsat. The results are written to
a fixture the Rust lane pins, row by row.
"""

import argparse
import concurrent.futures
import hashlib
import importlib.util
import os
import random
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ORACLE_DIR = HERE / "array_oracle"
FIXTURE = HERE / ".." / ".." / "crates/axiom-smt/tests" / "fixtures" / "array"
OUT = FIXTURE / "model_check.tsv"
SYN_OUT = FIXTURE / "synthetic_check.tsv"
TOOL_PATH = Path(__file__).resolve()

# --- pinned reference solvers (resolved from env / arguments) ---
CVC5_FLAGS = ["-L", "smt2.6", "--incremental", "--no-type-checking",
              "--no-interactive", "--use-portfolio", "--arrays-exp"]
Z3_FLAGS = []
RUN_TIMEOUT = 60
MEM_KB = 16000000
SOLVER_WORKERS = 4
# I3: a seeded sample of the synthetic evaluation cases, cross-checked by
# both solvers. The seed and rule are pinned in the fixture README.
DEFAULT_SAMPLE = 3000
DEFAULT_SEED = 20261014

sys.path.insert(0, str(ORACLE_DIR))
for _f in ("reader", "evaluator", "translator"):
    _spec = importlib.util.spec_from_file_location("array_oracle_%s" % _f,
                                                  ORACLE_DIR / (_f + ".py"))
    _mod = importlib.util.module_from_spec(_spec)
    sys.modules[_spec.name] = _mod
    _spec.loader.exec_module(_mod)
    globals()[_f] = _mod


def _env_or(arg, env):
    return arg or os.environ.get(env)


def resolve_solver(name, arg, required=True):
    env = "AXIOM_BENCH_CVC5" if name == "cvc5" else "AXIOM_BENCH_Z3"
    path = _env_or(arg, env)
    if not path and required:
        raise SystemExit(
            "%s solver not resolvable: set %s or pass --%s"
            % (name, env, name))
    return path


def resolve_runner(arg):
    return _env_or(arg, "AXIOM_SMT_RUNNER")


def resolve_cpu(arg):
    return _env_or(arg, "AXIOM_CPU_SET")


def tool_sha256():
    return hashlib.sha256(TOOL_PATH.read_bytes()).hexdigest()


def oracle_sha256s():
    out = {}
    for f in sorted(ORACLE_DIR.glob("*.py")):
        if f.name.startswith("_") or f.name == "__init__.py":
            continue
        out[f.name] = hashlib.sha256(f.read_bytes()).hexdigest()
    return out


# ---------------------------------------------------------------------------
# Model -> assertions over the QF_AX original
# ---------------------------------------------------------------------------

def _sym_sort(value):
    """The sort name a value symbol carries: @<sort>_<n> gives <sort>; None
    for a symbol that is not a value symbol."""
    if value in ("true", "false"):
        return "Bool"
    body = value[1:] if value.startswith("@") else value
    if "_" not in body:
        return None
    return body.rsplit("_", 1)[0]

def _fresh_name(value):
    return "v_" + value[1:].replace("__", "_")


def _array_form_of(const_sorts, name, array_forms):
    """The index/element sorts of an array-sorted constant, from its declared
    array sort form matched against the original's array sort list."""
    s = const_sorts[name]
    if not (isinstance(s, tuple) and s[0] == "Array"):
        return None
    target = reader.canon(["Array", s[1], s[2]])
    for i, form in enumerate(array_forms):
        if reader.canon(form) == target:
            return s[1], s[2], i
    raise SystemExit("%s: array sort not in the original" % name)


def _index_universe(model, index_sort, fresh_sort=None):
    """The model's named values of one index sort: the value symbols of that
    sort used as row indices or index-constant values, plus a fresh index
    constant's value when the fresh value is of this sort."""
    out = set()
    for rows in model["rows"].values():
        for index, _ in rows:
            if _sym_sort(index) == index_sort:
                out.add(index)
    for _name, value in model["const_values"].items():
        if _sym_sort(value) == index_sort:
            out.add(value)
    if fresh_sort == index_sort and "__fresh" in model["const_values"].values():
        out.add("__fresh")
    return sorted(out)

def model_to_smt2(orig_path, model, fresh_sort=None):
    """The model as assertions over the QF_AX original: its constants pinned
    to the model's value symbols, its arrays pinned over the named values of
    their own index sort, and the original's assertions kept. Returns the
    SMT2 text, the model assertions inserted just before the check."""
    script = reader.parse_script(orig_path)
    const_sorts, _ = evaluator.original_sorts(script)
    declared = evaluator.declared_sorts(script)
    array_forms = evaluator.array_sort_numbers(
        list(script["funs"].values()))

    value_syms = set()
    for value in model["const_values"].values():
        value_syms.add(value)
    for rows in model["rows"].values():
        for index, element in rows:
            value_syms.add(index)
            value_syms.add(element)
    for value in model["sort_defaults"].values():
        value_syms.add(value)

    # A value symbol to its fresh constant, per sort, for every scalar value.
    fresh = {}
    fresh_by_sort = {}
    for value in sorted(value_syms):
        if value == "__fresh":
            if fresh_sort is None:
                raise SystemExit("a __fresh value needs a sort")
            fresh[value] = "v_fresh"
            fresh_by_sort.setdefault(fresh_sort, []).append("v_fresh")
            continue
        sort = _sym_sort(value)
        if sort is None or sort == "Bool" or sort not in declared:
            continue  # a true/false or an array value tag
        fresh[value] = _fresh_name(value)
        fresh_by_sort.setdefault(sort, []).append(fresh[value])

    model_assertions = []
    for sort in sorted(fresh_by_sort):
        for value in fresh_by_sort[sort]:
            model_assertions.append("(declare-fun %s () %s)"
                                    % (value, sort))
    for sort in sorted(fresh_by_sort):
        values = fresh_by_sort[sort]
        if len(values) > 1:
            model_assertions.append("(assert (distinct %s))"
                                    % " ".join(values))
    for name in sorted(model["const_values"]):
        value = model["const_values"][name]
        sort = const_sorts.get(name)
        if isinstance(sort, tuple) and sort[0] == "Array":
            continue
        if value in ("true", "false"):
            model_assertions.append("(assert %s)"
                                    % (name if value == "true"
                                       else "(not %s)" % name))
        elif value in fresh:
            model_assertions.append("(assert (= %s %s))"
                                    % (name, fresh[value]))
    default_of = {}
    for i, form in enumerate(array_forms):
        default_of[reader.canon(form)] = model["sort_defaults"].get(
            "__Ary%d" % i)
    row_dicts = {n: dict(rows) for n, rows in model["rows"].items()}
    for name in sorted(model["const_values"]):
        sort = const_sorts.get(name)
        if not (isinstance(sort, tuple) and sort[0] == "Array"):
            continue
        index_sort = _array_form_of(const_sorts, name, array_forms)[0]
        default = default_of[reader.canon(["Array", index_sort, sort[2]])]
        for index in _index_universe(model, index_sort, fresh_sort):
            element = row_dicts.get(name, {}).get(index, default)
            if index in fresh and element in fresh:
                model_assertions.append("(assert (= (select %s %s) %s))"
                                        % (name, fresh[index], fresh[element]))

    lines = Path(orig_path).read_text().splitlines()
    out = []
    for line in lines:
        stripped = line.strip()
        if stripped.startswith("(set-info :status"):
            continue
        if stripped == "(check-sat)":
            out.extend(model_assertions)
        out.append(line)
    return "\n".join(out) + "\n"


# ---------------------------------------------------------------------------
# Alterations: the Rust lane's single-value set and the oracle's falsifying set
# ---------------------------------------------------------------------------

def flip_value(symbol):
    if symbol == "true":
        return "false"
    if symbol == "false":
        return "true"
    if not symbol.startswith("@"):
        return None
    body = symbol[1:]
    if "_" not in body:
        return None
    prefix, ordinal = body.rsplit("_", 1)
    if not ordinal.isdigit():
        return None
    return "@%s_%d" % (prefix, 1 if int(ordinal) == 0 else 0)


def _is_array_value(model, value):
    sort = _sym_sort(value)
    return sort is not None and sort in model["sort_defaults"]


def _clone(model):
    return {
        "const_values": dict(model["const_values"]),
        "rows": {n: [list(p) for p in rows] for n, rows in model["rows"].items()},
        "sort_defaults": dict(model["sort_defaults"]),
    }


def single_value_alterations(model):
    """Every single-value alteration of one lifted model, in the Rust lane's
    order: each scalar constant's value, each row's element, each row deleted,
    and each default. Returns (kind, label, altered model) triples."""
    out = []
    for name in sorted(model["const_values"]):
        value = model["const_values"][name]
        if _is_array_value(model, value):
            continue
        new = flip_value(value)
        if new is None:
            continue
        altered = _clone(model)
        altered["const_values"][name] = new
        out.append(("const", "const %s %s->%s" % (name, value, new),
                    altered))
    for name in sorted(model["rows"]):
        rows = model["rows"][name]
        for position, (index, element) in enumerate(rows):
            new = flip_value(element)
            if new is not None:
                altered = _clone(model)
                altered["rows"][name][position] = [index, new]
                out.append(("row-element",
                            "row %s[%d] elem %s->%s"
                            % (name, position, element, new), altered))
            altered = _clone(model)
            del altered["rows"][name][position]
            out.append(("row-deleted",
                        "row %s[%d] (%s,%s) deleted"
                        % (name, position, index, element), altered))
    for sort in sorted(model["sort_defaults"]):
        value = model["sort_defaults"][sort]
        new = flip_value(value)
        if new is None:
            continue
        altered = _clone(model)
        altered["sort_defaults"][sort] = new
        out.append(("default", "default %s %s->%s" % (sort, value, new),
                    altered))
    return out


def _lift_info(model):
    """The oracle evaluator's lift structure from an ordered model."""
    return {
        "const_values": model["const_values"],
        "rows": {n: dict(rows) for n, rows in model["rows"].items()},
        "sort_defaults": model["sort_defaults"],
    }


def _eval_false(info, const_sorts, expanded, sn):
    ev = evaluator.Evaluator(info, const_sorts, expanded, sn)
    return not all(v is True for (_, _, v) in ev.check())


def oracle_alterations(text, const_sorts, expanded, sn):
    """The oracle's falsifying alterations of one lifted model: the ones its
    evaluator answers false. Each row element, default, and scalar constant
    value changed to up to twelve other values of its sort plus a fresh value.
    Returns (kind, target, index, new value, altered model) tuples."""
    arr_consts = set()
    const_by_sort = {}
    row_vals_by_arr = {}
    all_row_vals = set()
    for line in text.splitlines():
        p = line.split("\t")
        if p and p[0] in ("row", "default") and len(p) >= 2:
            arr_consts.add(p[1])
        if p[0] == "const" and len(p) >= 4:
            const_by_sort.setdefault(p[3], set()).add(p[2])
        elif p[0] == "row" and len(p) >= 4:
            row_vals_by_arr.setdefault(p[1], set()).add(p[3])
            all_row_vals.add(p[3])
    out = []
    for line in text.splitlines():
        p = line.split("\t")
        if len(p) < 2:
            continue
        if p[0] == "row" and len(p) >= 4:
            kind, target, index, cell = "row", p[1], p[2], 3
            pool = row_vals_by_arr.get(p[1], all_row_vals)
        elif p[0] == "default":
            kind, target, index, cell = "default", p[1], None, 2
            pool = all_row_vals
        elif p[0] == "const" and len(p) >= 4 and p[1] not in arr_consts:
            kind, target, index, cell = "const", p[1], None, 2
            pool = const_by_sort.get(p[3], set())
        else:
            continue
        for new in sorted(v for v in pool if v != p[cell])[:12] + ["__fresh"]:
            altered = _load_ordered(text)
            if kind == "row":
                for pos, (idx, _e) in enumerate(altered["rows"][target]):
                    if idx == index:
                        altered["rows"][target][pos] = [index, new]
                        break
            elif kind == "default":
                altered["sort_defaults"][target] = new
            else:
                altered["const_values"][target] = new
            if _eval_false(_lift_info(altered), const_sorts, expanded, sn):
                out.append((kind, target, index, new, altered))
    return out


def _load_ordered(text):
    const_values = {}
    rows = {}
    sort_defaults = {}
    for line in text.splitlines():
        if not line:
            continue
        p = line.split("\t")
        if p[0] == "const":
            const_values[p[1]] = p[2]
        elif p[0] == "row":
            rows.setdefault(p[1], []).append([p[2], p[3]])
        elif p[0] == "default":
            sort_defaults[p[1]] = p[2]
    return {"const_values": const_values, "rows": rows,
            "sort_defaults": sort_defaults}


# ---------------------------------------------------------------------------
# Solvers
# ---------------------------------------------------------------------------

def run_solver_once(solver, flags, smt_text, workdir, tag, runner, cpu_set):
    path = workdir / ("%s.smt2" % tag)
    path.write_text(smt_text)
    inner = "ulimit -v %d; exec %s %s %s" % (MEM_KB, solver,
                                            " ".join(flags), str(path))
    argv = []
    if cpu_set:
        argv += ["taskset", "-c", cpu_set]
    argv += ["timeout", "-s", "KILL", str(RUN_TIMEOUT)]
    if runner:
        argv += [runner]
    argv += ["bash", "-c", inner]
    try:
        proc = subprocess.run(argv, capture_output=True, text=True,
                              timeout=RUN_TIMEOUT + 45)
    except subprocess.TimeoutExpired:
        return None
    tokens = [ln.strip() for ln in (proc.stdout or "").splitlines()
              if ln.strip() in ("sat", "unsat")]
    return tokens[0] if tokens else None


def _sat_rows(fixture):
    from array_reference_vectors import read_table
    _, rows = read_table(fixture / "array_rows.tsv")
    return [r for r in rows if r["expected"] == "admitted"
            and r["cvc5"] == "sat"]


def check_models(fixture=FIXTURE, cvc5_arg=None, z3_arg=None,
                 runner_arg=None, cpu_arg=None, verbose=True):
    """Ask both solvers on the twenty base models, the single-value
    alterations, and the oracle's falsifying alterations. Writes the fixture
    and returns (counts, problems)."""
    fixture = Path(fixture)
    cvc5 = resolve_solver("cvc5", cvc5_arg)
    z3 = resolve_solver("z3", z3_arg)
    runner = resolve_runner(runner_arg)
    cpu = resolve_cpu(cpu_arg)
    workdir = Path(tempfile.mkdtemp(prefix="array_model_check."))
    rows = _sat_rows(fixture)
    if len(rows) != 20:
        raise SystemExit("expected 20 sat rows, found %d" % len(rows))

    entries = []
    for r in rows:
        name = r["row"]
        orig_path = str(fixture / "orig" / (name + ".smt2"))
        model_text = (fixture / "models" / r["model"]).read_text()
        base = _load_ordered(model_text)
        script = reader.parse_script(orig_path)
        const_sorts, _ = evaluator.original_sorts(script)
        declared = evaluator.declared_sorts(script)
        expanded = [reader.expand_lets(a, {}, set(const_sorts) | set(declared))
                    for a in script["asserts"]]
        sn = dict((v, k) for k, v in evaluator.sort_numbers(script).items())
        elem_of_ary = {}
        for i, form in enumerate(
                evaluator.array_sort_numbers(list(script["funs"].values()))):
            elem_of_ary["__Ary%d" % i] = form[2]
        entries.append({"id": "%s|base" % name, "kind": "base", "detail": "",
                        "smt": model_to_smt2(orig_path, base), "meta": None})
        if name != "h_adm_two_sorts":
            for _kind, label, altered in single_value_alterations(base):
                entries.append({"id": "%s|alt|%s" % (name, label),
                                "kind": "alt", "detail": label,
                                "smt": model_to_smt2(orig_path, altered),
                                "meta": None})
        for kind, target, index, new, altered in oracle_alterations(
                model_text, const_sorts, expanded, sn):
            fs = None
            if new == "__fresh":
                if kind == "row":
                    fs = const_sorts[target][2]
                elif kind == "const":
                    fs = const_sorts.get(target)
                elif kind == "default":
                    fs = elem_of_ary.get(target)
            entries.append({"id": "%s|oracle|%s|%s|%s|%s"
                            % (name, kind, target, index or "", new),
                            "kind": "oracle",
                            "detail": "%s|%s|%s|%s"
                                      % (kind, target, index or "", new),
                            "smt": model_to_smt2(orig_path, altered,
                                                 fresh_sort=fs),
                            "meta": (kind, target, index, new)})

    jobs = []
    for idx, entry in enumerate(entries):
        for solver, path_bin, flags in (("cvc5", cvc5, CVC5_FLAGS),
                                        ("z3", z3, Z3_FLAGS)):
            jobs.append((idx, solver, path_bin, flags,
                         entry["smt"], "%s_%d" % (solver, idx)))

    results = {}
    with concurrent.futures.ThreadPoolExecutor(
            max_workers=SOLVER_WORKERS) as pool:
        futs = {pool.submit(run_solver_once, path_bin, flags, smt,
                            workdir, tag, runner, cpu): (idx, solver)
                for idx, solver, path_bin, flags, smt, tag in jobs}
        for fut in concurrent.futures.as_completed(futs):
            idx, solver = futs[fut]
            results[(idx, solver)] = fut.result()

    out_lines = ["# tool %s" % TOOL_PATH.name,
                 "# cvc5_bin_sha256 %s" % _bin_sha(cvc5),
                 "# z3_bin_sha256 %s" % _bin_sha(z3),
                 "# columns: id kind detail cvc5 z3", "id\tkind\tdetail"
                 "\tcvc5\tz3"]
    counts = {"base": 0, "alt": 0, "oracle": 0}
    problems = []
    for idx, entry in enumerate(entries):
        entry_id, kind = entry["id"], entry["kind"]
        cvc5_v = results.get((idx, "cvc5"))
        z3_v = results.get((idx, "z3"))
        counts[kind] += 1
        if cvc5_v is None or z3_v is None:
            problems.append("%s: no answer (cvc5 %r z3 %r)"
                            % (entry_id, cvc5_v, z3_v))
        if cvc5_v is not None and z3_v is not None and cvc5_v != z3_v:
            problems.append("%s: solvers disagree (cvc5 %r z3 %r)"
                            % (entry_id, cvc5_v, z3_v))
        out_lines.append("%s\t%s\t%s\t%s\t%s"
                         % (entry_id, kind, entry["detail"],
                            cvc5_v or "-", z3_v or "-"))
    if verbose:
        print("model-check: base %d alt %d oracle %d problems %d"
              % (counts["base"], counts["alt"], counts["oracle"],
                 len(problems)))
    for p in problems:
        print("model-check: " + p)
    OUT.write_text("\n".join(out_lines) + "\n")
    if verbose:
        print("wrote %s" % OUT)
    return counts, problems

# ---------------------------------------------------------------------------
# I3: the synthetic evaluation cases, a seeded sample cross-checked by both
# solvers. The rule and seed are pinned in the fixture README.
# ---------------------------------------------------------------------------

def synthetic_values():
    """Every array value over two index values and two element values with at
    most two rows: (default, at0, at1), the order the deep test enumerates."""
    out = []
    for default in (0, 1):
        out.append((default, None, None))
        for element in (0, 1):
            out.append((default, element, None))
        for element in (0, 1):
            out.append((default, None, element))
        for element0 in (0, 1):
            for element1 in (0, 1):
                out.append((default, element0, element1))
    return out


def synthetic_terms():
    """The sixty-two terms built from a, b, select and store, in the deep
    test's order. Returns (index, tree, is_array) where a tree is a tuple
    ("a",) / ("b",) / ("c0",) ... / ("sel", arr, index) /
    ("sto", arr, index, element)."""
    terms = [(0, ("a",), True), (1, ("b",), True)]
    depth1 = []
    for base in (("a",), ("b",)):
        for index in (("c0",), ("c1",)):
            depth1.append(("sel", base, index))
        for index in (("c0",), ("c1",)):
            for element in (("c0",), ("c1",)):
                depth1.append(("sto", base, index, element))
    for tree in depth1:
        is_array = tree[0] == "sto"
        terms.append((len(terms), tree, is_array))
    depth2 = []
    for tree in depth1:
        if tree[0] != "sto":
            continue
        for index in (("c0",), ("c1",)):
            depth2.append(("sel", tree, index))
        for index in (("c0",), ("c1",)):
            for element in (("c0",), ("c1",)):
                depth2.append(("sto", tree, index, element))
    for tree in depth2:
        is_array = tree[0] == "sto"
        terms.append((len(terms), tree, is_array))
    return terms


def _render(tree):
    if len(tree) == 1:
        return tree[0]
    if tree[0] == "sel":
        return "(select %s %s)" % (_render(tree[1]), _render(tree[2]))
    if tree[0] == "sto":
        return ("(store %s %s %s)"
                % (_render(tree[1]), _render(tree[2]), _render(tree[3])))
    raise SystemExit("an unknown tree node: %r" % (tree,))


def _value_at(value, index):
    if index == 0 and value[1] is not None:
        return value[1]
    if index == 1 and value[2] is not None:
        return value[2]
    return value[0]


def _eval(tree, va, vb):
    """The dumb value of a term under two array values: an array value tuple
    for an array-sorted term, an element ordinal for a scalar term."""
    if len(tree) == 1:
        if tree[0] == "a":
            return va
        if tree[0] == "b":
            return vb
        return int(tree[0][1])
    if tree[0] == "sel":
        arr = _eval(tree[1], va, vb)
        return _value_at(arr, _eval(tree[2], va, vb))
    arr = _eval(tree[1], va, vb)
    index = _eval(tree[2], va, vb)
    element = _eval(tree[3], va, vb)
    out = list(arr)
    if index in (0, 1):
        out[1 + index] = element
    return tuple(out)


def _s_value_symbol(ordinal):
    return "vS%d" % ordinal


def synthetic_smt2(va, vb, tree, is_array, probe, good):
    """One synthetic case as assertions over the QF_AX skeleton: the two
    arrays pinned at c0, c1, c2 to their values, the three constants pinned to
    distinct symbols, and the case's assertion. `probe` is the index for an
    array term; `good` selects the assertion the model satisfies."""
    value = _eval(tree, va, vb)
    if is_array:
        at_probe = _value_at(value, probe)
        k = at_probe if good else 1 - at_probe
        assertion = "(= (select %s c%d) c%d)" % (_render(tree), probe, k)
    else:
        at_probe = value
        k = at_probe if good else 1 - at_probe
        assertion = "(= %s c%d)" % (_render(tree), k)
    lines = [
        "(set-logic QF_AX)",
        "(declare-sort S 0)",
        "(declare-fun a () (Array S S))",
        "(declare-fun b () (Array S S))",
        "(declare-fun c0 () S)",
        "(declare-fun c1 () S)",
        "(declare-fun c2 () S)",
        "(declare-fun vS0 () S)",
        "(declare-fun vS1 () S)",
        "(declare-fun vS2 () S)",
        "(assert (distinct vS0 vS1 vS2))",
        "(assert (= c0 vS0))",
        "(assert (= c1 vS1))",
        "(assert (= c2 vS2))",
    ]
    for name, value in (("a", va), ("b", vb)):
        for index in (0, 1, 2):
            lines.append("(assert (= (select %s c%d) %s))"
                         % (name, index,
                            _s_value_symbol(_value_at(value, index))))
    lines.append("(assert %s)" % assertion)
    lines.append("(check-sat)")
    return "\n".join(lines) + "\n"


def check_synthetic(fixture=FIXTURE, cvc5_arg=None, z3_arg=None,
                    runner_arg=None, cpu_arg=None, sample=DEFAULT_SAMPLE,
                    seed=DEFAULT_SEED, verbose=True):
    """Ask both solvers on a seeded sample of the synthetic evaluation cases,
    written as assertions over the QF_AX skeleton. Writes the fixture and
    returns (counts, problems). The rule: the cases are enumerated in the deep
    test's order (every array value for a, then b, then every term, then the
    probes and both assertions), and a seeded uniform sample of `sample` is
    taken; the seed and size are recorded in the fixture."""
    fixture = Path(fixture)
    cvc5 = resolve_solver("cvc5", cvc5_arg)
    z3 = resolve_solver("z3", z3_arg)
    runner = resolve_runner(runner_arg)
    cpu = resolve_cpu(cpu_arg)
    workdir = Path(tempfile.mkdtemp(prefix="array_synthetic_check."))

    values = synthetic_values()
    terms = synthetic_terms()
    cases = []
    for va_index, va in enumerate(values):
        for vb_index, vb in enumerate(values):
            for term_index, tree, is_array in terms:
                if is_array:
                    probes = (0, 1, 2)
                else:
                    probes = (None,)
                for probe in probes:
                    for good in (True, False):
                        cases.append((va_index, vb_index, term_index, tree,
                                      is_array, probe, good))
    if sample > len(cases):
        raise SystemExit("sample %d exceeds the %d synthetic cases"
                         % (sample, len(cases)))
    chosen = sorted(random.Random(seed).sample(range(len(cases)), sample))

    entries = []
    for index in chosen:
        case = cases[index]
        va_index, vb_index, term_index, tree, is_array, probe, good = case
        detail = ("va%d vb%d t%d %s p%d g%d"
                  % (va_index, vb_index, term_index,
                     "arr" if is_array else "sca",
                     -1 if probe is None else probe, 1 if good else 0))
        entries.append({"id": detail, "kind": "synthetic", "detail": detail,
                        "smt": synthetic_smt2(values[va_index],
                                               values[vb_index], tree,
                                               is_array, probe, good),
                        "expected": "sat" if good else "unsat"})

    jobs = []
    for idx, entry in enumerate(entries):
        for solver, path_bin, flags in (("cvc5", cvc5, CVC5_FLAGS),
                                        ("z3", z3, Z3_FLAGS)):
            jobs.append((idx, solver, path_bin, flags,
                         entry["smt"], "%s_%d" % (solver, idx)))
    results = {}
    with concurrent.futures.ThreadPoolExecutor(
            max_workers=SOLVER_WORKERS) as pool:
        futs = {pool.submit(run_solver_once, path_bin, flags, smt,
                            workdir, tag, runner, cpu): (idx, solver)
                for idx, solver, path_bin, flags, smt, tag in jobs}
        for fut in concurrent.futures.as_completed(futs):
            idx, solver = futs[fut]
            results[(idx, solver)] = fut.result()

    out_lines = ["# tool %s" % TOOL_PATH.name,
                 "# mode synthetic",
                 "# cvc5_bin_sha256 %s" % _bin_sha(cvc5),
                 "# z3_bin_sha256 %s" % _bin_sha(z3),
                 "# seed %d" % seed,
                 "# sample %d of %d" % (sample, len(cases)),
                 "# columns: id kind detail cvc5 z3", "id\tkind\tdetail"
                 "\tcvc5\tz3"]
    problems = []
    for idx, entry in enumerate(entries):
        cvc5_v = results.get((idx, "cvc5"))
        z3_v = results.get((idx, "z3"))
        if cvc5_v is None or z3_v is None:
            problems.append("%s: no answer (cvc5 %r z3 %r)"
                            % (entry["id"], cvc5_v, z3_v))
        if cvc5_v != z3_v:
            problems.append("%s: solvers disagree (cvc5 %r z3 %r)"
                            % (entry["id"], cvc5_v, z3_v))
        for name, verdict in (("cvc5", cvc5_v), ("z3", z3_v)):
            if verdict is not None and verdict != entry["expected"]:
                problems.append("%s: %s %r != expected %s"
                                % (entry["id"], name, verdict,
                                   entry["expected"]))
        out_lines.append("%s\t%s\t%s\t%s\t%s"
                         % (entry["id"], entry["kind"], entry["detail"],
                            cvc5_v or "-", z3_v or "-"))
    if verbose:
        print("synthetic-check: %d sampled problems %d"
              % (len(entries), len(problems)))
    for p in problems:
        print("synthetic-check: " + p)
    SYN_OUT.write_text("\n".join(out_lines) + "\n")
    if verbose:
        print("wrote %s" % SYN_OUT)
    return {"synthetic": len(entries)}, problems



def _bin_sha(path):
    if not path:
        return "none"
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mode", choices=("models", "synthetic"),
                        default="models",
                        help="which fixture to build")
    parser.add_argument("--cvc5", help="the cvc5 binary")
    parser.add_argument("--z3", help="the z3 binary")
    parser.add_argument("--runner", help="a solver runner")
    parser.add_argument("--cpu", help="a taskset cpu set")
    parser.add_argument("--sample", type=int, default=DEFAULT_SAMPLE,
                        help="the synthetic sample size")
    parser.add_argument("--seed", type=int, default=DEFAULT_SEED,
                        help="the synthetic sample seed")
    args = parser.parse_args(argv)
    if args.mode == "synthetic":
        counts, problems = check_synthetic(cvc5_arg=args.cvc5, z3_arg=args.z3,
                                           runner_arg=args.runner,
                                           cpu_arg=args.cpu,
                                           sample=args.sample, seed=args.seed)
    else:
        counts, problems = check_models(cvc5_arg=args.cvc5, z3_arg=args.z3,
                                        runner_arg=args.runner,
                                        cpu_arg=args.cpu)
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
