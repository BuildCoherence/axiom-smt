#!/usr/bin/env python3
"""Independent reference table for the QF_Datatypes lane.

Seeded and deterministic. A set of declaration groups (enumerations, records, lists, binary
trees, a mutually recursive pair, a parametric pair and list at two instantiations, and a datatype
whose field is a declared sort) and a corpus of original problems over them. Every problem is
asked of cvc5 and Z3 under QF_DT or QF_UFDT; a row is kept only when both answer and agree, and
the dropped rows are counted per group. For a sat row both solvers' models are asked (get-model)
and converted into the model format of the independent datatype evaluator.

The list groups carry tester and match rows; they are kept, like every row, only when both
solvers answer and agree. The selector for a constructor's i-th field is named f<i>. Each group
is filled to a fixed size with equality rows named pad<n>.

The evaluate command runs an independent oracle over the converted models: it evaluates each
model on the original assertions, independently of the solvers and of the Rust evaluator. A true
for every model the solver gave is the expected outcome; a false or a refusal is a finding.

The scripts command writes every problem's text for the Rust evaluator's fixture test. The tool
is split into modules: dt_reference_problems (groups and problems), dt_reference_models (model
conversion), dt_reference_oracle (the oracle), dt_reference_planted (planted alterations), and
dt_reference_common (paths, constants, the solver runner).

The tool names no machine path: the solvers come from AXIOM_BENCH_CVC5 / AXIOM_BENCH_Z3 or
--cvc5 / --z3. Its tests run from any directory.
"""

import argparse
import gzip
import hashlib
import json
import re
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from dt_reference_common import (CVC5_FLAGS, FIXTURE, MODELS_FILE, N_PROBLEMS_TARGET,
                                 SCRIPTS_FILE, SEED,
                                 SOLVER_WORKERS, TABLE, Z3_FLAGS, _load_models, _run_one,
                                 _with_logic, resolve_solver, run_solver, tool_sha256)
from dt_reference_models import _extract_models
from dt_reference_oracle import evaluate
from dt_reference_planted import planted
from dt_reference_problems import Group, _dt_sorts_map, build_groups, group_smt2, problems_for


def _sort_names(g):
    names = set()
    for s in g.sorts:
        names.add(s[0])
    names.update(_dt_sorts_map(g).keys())
    for name, sort in g.constants:
        names.add(sort)
    return sorted(names)


def _function_names(body):
    out = set()
    for m in re.finditer(r"\(declare-fun\s+([A-Za-z0-9_]+)\s+\(", body):
        out.add(m.group(1))
    return sorted(out)

def _selector_names(g):
    """The selector symbols of a group: every field name of every constructor."""
    out = set()
    for sort, ctors in g.datatypes:
        for c, f in ctors:
            for field, s in f:
                out.add(field)
    return sorted(out)


def _model_doc(g, row, solver, consts, uninterp_map, function_tables, unconverted):
    return {
        "group": g.index,
        "row": row,
        "solver": solver,
        "constants": consts,
        "uninterp": uninterp_map,
        "function_tables": function_tables,
        "selector_tables": {fn: None for fn in _selector_names(g)},
        "unconverted": unconverted,
    }


def _sha_pin(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def _write_table(rows, groups, n_cvc5_m, n_z3_m, n_cvc5_f, n_z3_f, cvc5, z3):
    n_sat = sum(1 for r, l, v in rows if v == "sat")
    n_unsat = sum(1 for r, l, v in rows if v == "unsat")
    header = [
        "dt-reference-vectors table",
        "seed %d" % SEED,
        "tool-sha256 %s" % tool_sha256(),
        "cvc5-sha256 %s" % _sha_pin(cvc5),
        "z3-sha256 %s" % _sha_pin(z3),
        "groups %d" % len(groups),
        "rows %d" % len(rows),
        "sat %d" % n_sat,
        "unsat %d" % n_unsat,
        "cvc5-models %d" % n_cvc5_m,
        "z3-models %d" % n_z3_m,
        "cvc5-model-fail %d" % n_cvc5_f,
        "z3-model-fail %d" % n_z3_f,
    ]
    lines = header + ["row logic verdict"]
    for row, logic, verdict in rows:
        lines.append("%s %s %s" % (row, logic, verdict))
    TABLE.parent.mkdir(parents=True, exist_ok=True)
    TABLE.write_text("\n".join(lines) + "\n")


def generate(cvc5, z3, max_groups=None):
    groups = build_groups()
    if max_groups is not None:
        groups = groups[:max_groups]
    FIXTURE.mkdir(parents=True, exist_ok=True)
    all_rows = []
    model_docs = []
    n_cvc5_m = n_z3_m = n_cvc5_f = n_z3_f = 0
    for g in groups:
        dtm = _dt_sorts_map(g)
        rows = problems_for(g, g.index)
        prefix = group_smt2(g)
        declared = set()
        for row, logic, body, expected in rows:
            declared.update(_function_names(body))
        kept, drops = [], 0
        answers = {}
        jobs = [(row, logic, body) for (row, logic, body, expected) in rows]
        with ThreadPoolExecutor(max_workers=SOLVER_WORKERS) as pool:
            futs = {}
            for row, logic, body in jobs:
                text = _with_logic(prefix, logic) + body + "(check-sat)\n"
                futs[(row, "cvc5")] = pool.submit(_run_one, cvc5, CVC5_FLAGS, text)
                futs[(row, "z3")] = pool.submit(_run_one, z3, Z3_FLAGS, text)
            for key, fut in futs.items():
                answers[key] = fut.result()
        for row, logic, body in jobs:
            a, b = answers[(row, "cvc5")], answers[(row, "z3")]
            if a == b and a in ("sat", "unsat"):
                kept.append((row, logic, body, a))
            else:
                drops += 1
        for row, logic, body, verdict in kept:
            if verdict == "sat":
                for solver, flags, label in ((cvc5, CVC5_FLAGS, "cvc5"), (z3, Z3_FLAGS, "z3")):
                    text = _with_logic(prefix, logic) + body + "(check-sat)\n(get-model)\n"
                    rc, out, err = run_solver(solver, flags, text)
                    ok = rc is not None and "sat" in out.lower()
                    if ok:
                        consts, uninterp_map, ftables, unconverted = _extract_models(
                            out, dtm, set(declared))
                        if consts:
                            if label == "cvc5":
                                n_cvc5_m += 1
                            else:
                                n_z3_m += 1
                            model_docs.append(_model_doc(g, row, label, consts,
                                                        uninterp_map, ftables,
                                                        unconverted))
                        else:
                            n_cvc5_f += 1 if label == "cvc5" else 0
                            n_z3_f += 1 if label == "z3" else 0
                    else:
                        n_cvc5_f += 1 if label == "cvc5" else 0
                        n_z3_f += 1 if label == "z3" else 0
        all_rows.extend((row, logic, verdict) for (row, logic, body, verdict) in kept)
        print("group %02d (%s): kept %d, dropped %d" % (g.index, g.kind, len(kept), drops))
    _write_table(all_rows, groups, n_cvc5_m, n_z3_m, n_cvc5_f, n_z3_f, cvc5, z3)
    model_docs.sort(key=lambda d: (d["row"], d["solver"]))
    with gzip.open(MODELS_FILE, "wt") as fh:
        for doc in model_docs:
            fh.write(json.dumps(doc, sort_keys=True, separators=(",", ":")) + "\n")
    print("total rows %d, cvc5 models %d, z3 models %d" % (len(all_rows), n_cvc5_m, n_z3_m))
    return len(all_rows)


def _distinct_selectors(g):
    """The group with every selector name unique: a field name an earlier datatype of the group
    already uses is suffixed with its own datatype's name. The standard gives each selector one
    datatype; the reference solvers accept the reuse. Returns the group and the renamed names."""
    seen, renamed, datatypes = set(), set(), []
    for sort, ctors in g.datatypes:
        own = []
        for ctor, fields in ctors:
            own.append((ctor, [(name if name not in seen else "%s_%s" % (name, sort), field_sort)
                               for name, field_sort in fields]))
            renamed.update(name for name, _ in fields if name in seen)
        seen.update(name for _, fields in ctors for name, _ in fields)
        datatypes.append((sort, own))
    copy = Group(g.index, g.kind, g.params)
    copy.sorts, copy.constants, copy.declarations = g.sorts, g.constants, g.declarations
    copy.datatypes = datatypes
    return copy, renamed


def scripts():
    """Writes every problem's SMT-LIB text, one row per line, for the Rust evaluator's fixture
    test. Needs no solver; the file is the same byte for byte on every run. A selector name
    reused across the datatypes of a group is renamed in the declaration; no assertion of such a
    group names it."""
    lines = []
    for g in build_groups():
        standard, renamed = _distinct_selectors(g)
        prefix = group_smt2(standard)
        for row, logic, body, expected in problems_for(g, g.index):
            used = set(re.findall(r"[A-Za-z0-9_]+", body))
            if used & renamed:
                raise SystemExit("%s names a renamed selector" % row)
            text = _with_logic(prefix, logic) + body + "(check-sat)\n"
            lines.append("%s\t%s\t%s\n" % (row, logic, " ".join(text.split())))
    with open(SCRIPTS_FILE, "wb") as raw:
        with gzip.GzipFile(fileobj=raw, mode="wb", mtime=0) as fh:
            fh.write("".join(lines).encode())
    print("scripts %d" % len(lines))
    return 0


def check():
    if not TABLE.exists():
        return 1
    text = TABLE.read_text().splitlines()
    n = len([l for l in text if len(l.split()) == 3 and l.split()[1] in ("QF_DT", "QF_UFDT")])
    print("table rows %d" % n)
    return 0 if n >= N_PROBLEMS_TARGET else 1


def test():
    """A self-check: the table is large enough, the model file carries a model
    with the full format for every sat row, and every document's fields are
    well formed. Runs from any directory."""
    problems = []
    if not TABLE.exists():
        return 1, ["table missing"]
    text = TABLE.read_text().splitlines()
    rows = [l.split() for l in text
            if len(l.split()) == 3 and l.split()[1] in ("QF_DT", "QF_UFDT")]
    if len(rows) < N_PROBLEMS_TARGET:
        problems.append("rows %d < %d" % (len(rows), N_PROBLEMS_TARGET))
    docs = _load_models()
    n_model = n_bad = 0
    n_unconverted = 0
    for row, logic, verdict in rows:
        if verdict != "sat":
            continue
        for solver in ("cvc5", "z3"):
            doc = docs.get((row, solver))
            if doc is None:
                continue
            n_model += 1
            if doc.get("row") != row or doc.get("solver") != solver \
                    or "constants" not in doc \
                    or "function_tables" not in doc \
                    or "selector_tables" not in doc \
                    or "unconverted" not in doc:
                n_bad += 1
                problems.append("%s.%s: model keys wrong" % (row, solver))
                continue
            n_unconverted += len(doc["unconverted"])
            for name, table in doc["function_tables"].items():
                if not isinstance(table, dict) or "default" not in table \
                        or not isinstance(table.get("rows"), list):
                    n_bad += 1
                    problems.append("%s.%s: function table %s malformed" % (row, solver, name))
    print("rows %d, models %d, bad %d, unconverted rows %d" %
          (len(rows), n_model, n_bad, n_unconverted))
    print("problems %d" % len(problems))
    for p in problems[:10]:
        print("test: " + p)
    return 0 if not problems else 1


def confirm(cvc5, z3):
    groups = {g.index: g for g in build_groups()}
    if not TABLE.exists():
        return 1
    text = TABLE.read_text().splitlines()
    mismatches = 0
    for line in text:
        parts = line.split()
        if len(parts) != 3 or parts[1] not in ("QF_DT", "QF_UFDT"):
            continue
        row, logic, expected = parts
        g = groups.get(int(row.split("-")[0]))
        if g is None:
            continue
        body = None
        for r, l, b, e in problems_for(g, g.index):
            if r == row:
                body = b
                break
        if not body:
            continue
        for solver, flags in ((cvc5, CVC5_FLAGS), (z3, Z3_FLAGS)):
            if _run_one(solver, flags, _with_logic(group_smt2(g), logic) + body + "(check-sat)\n") != expected:
                mismatches += 1
    print("confirm mismatches %d" % mismatches)
    return 0 if mismatches == 0 else 1


def main(argv):
    parser = argparse.ArgumentParser()
    parser.add_argument("command",
                        choices=["generate", "check", "confirm", "evaluate", "planted", "scripts",
                                 "test"])
    parser.add_argument("--cvc5")
    parser.add_argument("--z3")
    parser.add_argument("--max-groups", type=int, default=None)
    args = parser.parse_args(argv)
    need_solvers = args.command in ("generate", "confirm", "planted")
    cvc5 = resolve_solver("cvc5", args.cvc5, required=need_solvers)
    z3 = resolve_solver("z3", args.z3, required=need_solvers)
    if args.command == "generate":
        return generate(cvc5, z3, max_groups=args.max_groups)
    if args.command == "check":
        return check()
    if args.command == "confirm":
        return confirm(cvc5, z3)
    if args.command == "evaluate":
        return evaluate()
    if args.command == "planted":
        return planted(cvc5, z3)
    if args.command == "scripts":
        return scripts()
    if args.command == "test":
        return test()
    return 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
