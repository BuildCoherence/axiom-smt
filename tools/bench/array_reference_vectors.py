#!/usr/bin/env python3
"""Independent reference table for the QF_AX array reduction.

Tracks fixture rows: each row is one original QF_AX (or QF_AUFLIA)
problem beside its abstract form (the same problem with each array
sort as a declared sort and select/store as declared functions) and
its role table.  For every admitted row the table records the
expected reduction outcome, the pre-merge axiom instance count, and
the independent lemma counts (row, other, extensionality,
definitions, witnesses) produced by the oracle translator and the
oracle matcher.  For every sat admitted row the table records the
lifted model, a text file the evaluator re-checks.

Modes
  generate   recompute the offline columns and rewrite the table;
             the pinned columns (solver verdicts, expected outcome,
             refusal class) are taken from the existing table.
  confirm    run both solvers over every original and compare the
             verdicts with the table; a disagreement or a no-answer
             fails and is reported, rows are never excluded.
  check      recompute every row offline, without a solver, and fail
             on any difference; the header pins the tool hash and
             the two solver versions.
  flip-check prove that a wrong expected value cannot stand: alter
             each lemma class of every admitted translation (the
             matcher must refuse each alteration) and alter model
             cells of every sat row (each alteration that keeps the
             model true is counted separately and kept apart).
  abstract   build the abstract form and role table of one original.

The oracle tools live in array_oracle/ next to this file.  Solvers
are located by AXIOM_BENCH_CVC5 / AXIOM_BENCH_Z3 (or --cvc5 / --z3);
there is no machine-specific default.  The optional run wrapper and
CPU affinity come from AXIOM_SMT_RUNNER / AXIOM_CPU_SET (or --runner
/ --cpu-set).  The fixture header names each solver binary by the
sha256 of its file.
"""

import argparse
import concurrent.futures
import hashlib
import importlib.util
import json
import os
import subprocess
import sys
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
ORACLE_DIR = HERE / "array_oracle"
FIXTURE = HERE / ".." / ".." / "crates/axiom-smt/tests" / "fixtures" / "array"
TABLE = FIXTURE / "array_rows.tsv"
TOOL_PATH = Path(__file__).resolve()

# --- pinned reference solvers (resolved from env / arguments) ---
# --arrays-exp: cvc5's stock array decision procedure cannot answer
# assertions containing a store-all (const array) term; the flag
# enables the experimental path.  Verdicts on rows without a const
# term are unchanged with the flag (verified at table build time).
CVC5_FLAGS = ["-L", "smt2.6", "--incremental", "--no-type-checking",
              "--no-interactive", "--use-portfolio", "--arrays-exp"]
Z3_FLAGS = []
RUN_TIMEOUT = 120
MEM_KB = 16000000
SOLVER_WORKERS = 4
FLIP_MIN_FALSE_PER_ROW = 5

COLUMNS = ["row", "logic", "cvc5", "z3", "expected", "class",
           "n_instances_raw", "n_row", "n_other", "n_ext", "n_defs",
           "n_witnesses", "model", "oracle"]
REFUSAL_CLASSES = ["nested", "interpreted-sort", "const-array",
                   "function-over-arrays"]

sys.path.insert(0, str(ORACLE_DIR))

for _f in ("reader", "translator", "evaluator", "matcher", "abstract"):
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


def solver_version(path, runner, cpu_set):
    argv = []
    if cpu_set:
        argv += ["taskset", "-c", cpu_set]
    argv += ["timeout", "-s", "KILL", "15"]
    if runner:
        argv += [runner]
    argv += [path, "--version"]
    try:
        proc = subprocess.run(argv, capture_output=True, text=True,
                              timeout=20)
    except Exception:
        return "unknown"
    for ln in (proc.stdout or "").splitlines():
        ln = ln.strip()
        if ln:
            for pre in ("cvc5 version ", "Z3 version "):
                if ln.startswith(pre):
                    ln = ln[len(pre):]
            return ln
    return "unknown"


def solver_identity(name, path, runner, cpu_set):
    if not path:
        return ("unknown", "none")
    sha = hashlib.sha256(Path(path).read_bytes()).hexdigest()
    return (solver_version(path, runner, cpu_set), sha)


# ---------------------------------------------------------------------------
# Table I/O
# ---------------------------------------------------------------------------

def header_lines(rows, solver_info, oracle_shas, counts):
    cvc5, z3 = solver_info["cvc5"], solver_info["z3"]
    n_lib = sum(1 for r in rows if not r["row"].startswith("h_"))
    return [
        "# array reference table",
        "# tool_sha256 %s" % tool_sha256(),
    ] + ["# oracle_sha256 %s %s" % (k, v) for k, v in sorted(oracle_shas.items())] + [
        "# cvc5_version %s" % cvc5[0],
        "# cvc5_bin_sha256 %s" % cvc5[1],
        "# cvc5_flags %s" % (" ".join(CVC5_FLAGS) or "(none)"),
        "# z3_version %s" % z3[0],
        "# z3_bin_sha256 %s" % z3[1],
        "# z3_flags %s" % (" ".join(Z3_FLAGS) or "(none)"),
        "# rows %d  library %d  hand %d" % (len(rows), n_lib,
                                            len(rows) - n_lib),
        "# abstracts %d  models %d  oracle %d" % (
            counts["abstracts"], counts["models"], counts["oracle"]),
        "# columns: row logic cvc5 z3 expected class n_instances_raw "
        "n_row n_other n_ext n_defs n_witnesses model oracle",
        "# expected is admitted or refused; class is one of %s, blank "
        "when admitted" % "|".join(REFUSAL_CLASSES),
        "# n_instances_raw counts axiom instances before duplicates are "
        "merged; the counts are blank for refused rows",
    ]


def read_table(path):
    lines = Path(path).read_text().splitlines()
    i = 0
    while i < len(lines) and lines[i].startswith("#"):
        i += 1
    header, colheader = lines[:i], lines[i]
    if colheader != "\t".join(COLUMNS):
        raise SystemExit("table column header mismatch: %r" % colheader)
    rows = []
    for ln in lines[i + 1:]:
        if not ln.strip():
            continue
        rows.append(dict(zip(COLUMNS, ln.split("\t"))))
    return header, rows


def write_table(path, rows, solver_info, oracle_shas, counts):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    lines = header_lines(rows, solver_info, oracle_shas, counts) \
        + ["\t".join(COLUMNS)]
    for row in rows:
        lines.append("\t".join(row[c] for c in COLUMNS))
    path.write_text("\n".join(lines) + "\n")


# ---------------------------------------------------------------------------
# Offline recomputation
# ---------------------------------------------------------------------------

def logic_of(orig_path):
    text = Path(orig_path).read_text()
    for form in reader.read_sexps(text):
        if isinstance(form, list) and form and form[0] == "set-logic" \
                and len(form) >= 2:
            return form[1]
    return ""


def translate_in_memory(orig_path, workdir, tag):
    """Run the oracle translator; return (result, translation text)."""
    forms = translator.parse_file(str(orig_path))
    res = translator.Translator(forms).translate()
    if res["status"] != "ok":
        raise SystemExit("translator failed on %s: %s"
                         % (orig_path, res.get("reason")))
    trans_path = Path(workdir) / ("%s.trans.smt2" % tag)
    trans_path.write_text(res["_text"])
    return res, trans_path


def match_counts(orig_path, trans_path, workdir, tag):
    out = Path(workdir) / ("%s.match.json" % tag)
    res = matcher.match(str(orig_path), str(trans_path))
    out.write_text(json.dumps(res, sort_keys=True))
    return res


def recompute_row(row, fixture, workdir, name):
    """Recompute one row's offline columns.  Returns (row, problems)."""

    orig = fixture / "orig" / (name + ".smt2")
    problems = []
    logic = logic_of(orig)
    if logic != row["logic"]:
        problems.append("%s: logic %r != table %r" % (name, logic,
                                                      row["logic"]))
    abst = fixture / "abstract" / (name + ".smt2")
    roles = fixture / "abstract" / (name + ".roles")
    if not (abst.exists() and roles.exists()):
        problems.append("%s: abstract or roles missing" % name)
    if row["expected"] == "refused":
        if row["class"] not in REFUSAL_CLASSES:
            problems.append("%s: refusal class %r not in %r"
                            % (name, row["class"], REFUSAL_CLASSES))
        for c in COLUMNS[6:12]:
            if row[c] != "":
                problems.append("%s: count %s filled on refused row"
                                % (name, c))
        return row, problems
    if row["expected"] != "admitted":
        problems.append("%s: expected %r not admitted/refused"
                        % (name, row["expected"]))
        return row, problems
    if row["class"] != "":
        problems.append("%s: class %r on admitted row" % (name, row["class"]))
    res, trans_path = translate_in_memory(orig, workdir, name)
    m = match_counts(orig, trans_path, workdir, name)
    if not m.get("accepted"):
        problems.append("%s: matcher refused its own translation: %s"
                        % (name, "; ".join(m.get("refusals", []))))
    got = {
        "n_instances_raw": str(res["n_instances_raw"]),
        "n_row": str(m["counts"]["row"]),
        "n_other": str(m["counts"]["other"]),
        "n_ext": str(m["counts"]["ext"]),
        "n_defs": str(m["counts"]["def"]),
        "n_witnesses": str(m["n_witnesses"]),
    }
    for c, v in got.items():
        if row[c] != v:
            problems.append("%s: %s %r != recomputed %r" % (name, c,
                                                            row[c], v))
    orel = row["oracle"]
    orel_path = (fixture / "oracle" / orel) if orel else None
    if orel_path and orel_path.exists():
        if orel_path.read_text() != trans_path.read_text():
            problems.append("%s: oracle file differs from fresh "
                            "translation" % name)
    elif orel:
        problems.append("%s: oracle file %s missing" % (name, orel))
    model = row["model"]
    model_path = (fixture / "models" / model) if model else None
    if model_path and model_path.exists():
        out = evaluator.evaluate_original(str(orig), str(model_path))
        if not out.get("all_true"):
            problems.append("%s: evaluator refuses its own model: %s"
                            % (name, out.get("reason")))
    elif model:
        problems.append("%s: model file %s missing" % (name, model))
    return row, problems


def counts_of(rows, fixture):
    n_abs = sum(1 for r in rows
                if (fixture / "abstract" / (r["row"] + ".smt2")).exists())
    n_mod = sum(1 for r in rows if r["model"]
                and (fixture / "models" / r["model"]).exists())
    n_or = sum(1 for r in rows if r["oracle"]
               and (fixture / "oracle" / r["oracle"]).exists())
    return {"abstracts": n_abs, "models": n_mod, "oracle": n_or}


def check(path=TABLE, fixture=FIXTURE, verbose=True):
    path, fixture = Path(path), Path(fixture)
    header, rows = read_table(path)
    pin = dict(ln[2:].split(" ", 1) for ln in header
               if ln.startswith("# tool_sha256")
               or ln.startswith("# oracle_sha256"))
    if pin.get("tool_sha256") != tool_sha256():
        raise SystemExit("check: header pins a different tool hash")
    want = dict(oracle_sha256s())
    for ln in header:
        if ln.startswith("# oracle_sha256"):
            _, k, v = ln[2:].split(" ", 2)
            if want.pop(k, None) != v:
                raise SystemExit("check: header pins a different hash for "
                                 "%s" % k)
    if want:
        raise SystemExit("check: missing oracle pins: %r" % sorted(want))
    names = [r["row"] for r in rows]
    if len(set(names)) != len(names):
        raise SystemExit("check: duplicate row names")
    workdir = Path(tempfile.gettempdir()) / "array_reference_vectors"
    workdir.mkdir(parents=True, exist_ok=True)
    all_problems = []
    for row in rows:
        _, problems = recompute_row(row, fixture, workdir, row["row"])
        all_problems += problems
    if verbose:
        print("rows %d  problems %d" % (len(rows), len(all_problems)))
    for p in all_problems:
        print("check: " + p)
    return all_problems


# ---------------------------------------------------------------------------
# Confirmation (pinned cvc5 and Z3)
# ---------------------------------------------------------------------------

def run_solver_once(solver, flags, smt_path, runner, cpu_set):
    """One check-sat run over one original file.  Returns the verdict or
    None for a no-answer (error, timeout, bad exit)."""
    inner = "ulimit -v %d; exec %s %s %s" % (MEM_KB, solver,
                                            " ".join(flags), str(smt_path))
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


def confirm(path=TABLE, fixture=FIXTURE, workdir=None, cvc5_arg=None,
            z3_arg=None, runner_arg=None, cpu_arg=None, verbose=True):
    path, fixture = Path(path), Path(fixture)
    _, rows = read_table(path)
    cvc5 = resolve_solver("cvc5", cvc5_arg)
    z3 = resolve_solver("z3", z3_arg)
    runner = resolve_runner(runner_arg)
    cpu = resolve_cpu(cpu_arg)
    workdir = Path(workdir) if workdir else (
        Path(tempfile.gettempdir()) / "array_confirm")
    workdir.mkdir(parents=True, exist_ok=True)
    jobs = [(r["row"], solver, path_bin, flags)
            for r in rows for solver, path_bin, flags in
            (("cvc5", cvc5, CVC5_FLAGS), ("z3", z3, Z3_FLAGS))]
    results = {}
    with concurrent.futures.ThreadPoolExecutor(
            max_workers=SOLVER_WORKERS) as pool:
        futs = {pool.submit(run_solver_once, path_bin, flags,
                            fixture / "orig" / (name + ".smt2"), runner,
                            cpu): (name, solver)
                for name, solver, path_bin, flags in jobs}
        for fut in concurrent.futures.as_completed(futs):
            name, solver = futs[fut]
            results[(name, solver)] = fut.result()
    problems = []
    for r in rows:
        for solver in ("cvc5", "z3"):
            got = results.get((r["row"], solver))
            want = r[solver]
            if got is None:
                problems.append("%s: %s no answer (table %r)"
                                % (r["row"], solver, want))
            elif got != want:
                problems.append("%s: %s %r != table %r"
                                % (r["row"], solver, got, want))
    if verbose:
        print("confirmed %d rows, problems %d" % (len(rows), len(problems)))
    for p in problems:
        print("confirm: " + p)
    return problems


# ---------------------------------------------------------------------------
# Generate
# ---------------------------------------------------------------------------

def generate(path=TABLE, fixture=FIXTURE, cvc5_arg=None, z3_arg=None,
             runner_arg=None, cpu_arg=None, verbose=True):
    path, fixture = Path(path), Path(fixture)
    if path.exists():
        header, rows = read_table(path)
    else:
        raise SystemExit("generate: %s does not exist; the table is "
                         "seed data, not generated from nothing" % path)
    names = sorted((fixture / "orig").glob("*.smt2"))
    have = {n.stem for n in names}
    if {r["row"] for r in rows} != have:
        raise SystemExit("generate: table rows != orig files: "
                         "table-only %r, file-only %r" % (
                             sorted({r['row'] for r in rows} - have),
                             sorted(have - {r['row'] for r in rows})))
    workdir = Path(tempfile.gettempdir()) / "array_generate"
    workdir.mkdir(parents=True, exist_ok=True)
    for r in rows:
        _, problems = recompute_row(r, fixture, workdir, r["row"])
        for p in problems:
            print("generate: " + p)
    solver_info = {}
    for name, arg in (("cvc5", cvc5_arg), ("z3", z3_arg)):
        p = resolve_solver(name, arg, required=False)
        if p:
            solver_info[name] = solver_identity(
                name, p, resolve_runner(runner_arg),
                resolve_cpu(cpu_arg))
        else:
            old = dict(ln[2:].split(" ", 1) for ln in header
                       if ln.startswith("# %s_version" % name)
                       or ln.startswith("# %s_bin_sha256" % name))
            if name + "_version" not in old or name + "_bin_sha256" \
                    not in old:
                raise SystemExit("generate: no solver and no existing "
                                 "header pin for %s" % name)
            solver_info[name] = (old[name + "_version"],
                                 old[name + "_bin_sha256"])
    write_table(path, rows, solver_info, oracle_sha256s(),
                counts_of(rows, fixture))
    if verbose:
        print("wrote %s (%d rows)" % (path, len(rows)))
    return len(rows)


# ---------------------------------------------------------------------------
# Flip-check
# ---------------------------------------------------------------------------

def _lemmas_of(trans_text):
    """Classify the added assertions of a translation text by lemma
    class.  Extensionality lemmas carry a negated equality disjunct,
    read-over-write lemmas carry a plain one; row lemmas are
    select-of-store equalities; definition lemmas bind the __L
    constants."""
    forms = reader.read_sexps(trans_text)
    lems = {"row": [], "other": [], "ext": [], "def": [], "asserts": []}
    for f in forms:
        if not (isinstance(f, list) and f and f[0] == "assert"):
            continue
        t = f[1]
        if isinstance(t, list) and t and t[0] == "or" and len(t) == 3:
            if isinstance(t[2], list) and t[2][0] == "not":
                lems["ext"].append(t)
            else:
                lems["other"].append(t)
            continue
        if isinstance(t, list) and t and t[0] == "=":
            lhs = t[1]
            if isinstance(lhs, list) and lhs and \
                    lhs[0].startswith("sel_") and len(lhs) == 3 and \
                    isinstance(lhs[1], list) and lhs[1] and \
                    lhs[1][0].startswith("sto_"):
                lems["row"].append(t)
                continue
            if isinstance(lhs, str) and lhs.startswith("__L"):
                lems["def"].append(t)
                continue
        lems["asserts"].append(t)
    return lems


def _emit(t):
    if isinstance(t, str):
        return t
    return "(" + " ".join(_emit(c) for c in t) + ")"


def _const_pools(forms):
    """(index consts, element consts) of a translation: declared
    constants whose sort is the index or element sort of some
    sel_N/sto_N operator."""
    index_sorts = set()
    elem_sorts = set()
    for f in forms:
        if not (isinstance(f, list) and f and f[0] == "declare-fun"
                and len(f) >= 2):
            continue
        name, tf = f[1], f[2]
        if not (isinstance(name, str) and isinstance(tf, list)):
            continue
        if name.startswith("sel_") and len(tf) == 2:
            index_sorts.add(tf[1])
        if name.startswith("sto_") and len(tf) == 4:
            elem_sorts.add(tf[2])
    ic = set()
    ec = set()
    for f in forms:
        if isinstance(f, list) and f and f[0] == "declare-fun" \
                and len(f) >= 4 and isinstance(f[1], str) \
                and not f[1].startswith("__") \
                and isinstance(f[2], list) and not f[2] \
                and isinstance(f[3], str):
            if f[3] in index_sorts:
                ic.add(f[1])
            if f[3] in elem_sorts:
                ec.add(f[1])
    return ic, ec


def _is_l1(t):
    """L1 term (= (sel_N (sto_M A I V) I) E), or None."""
    if not (isinstance(t, list) and t and t[0] == "=" and len(t) == 3):
        return None
    lhs = t[1]
    if not (isinstance(lhs, list) and lhs and
            lhs[0].startswith("sel_") and len(lhs) == 3 and
            isinstance(lhs[1], list) and lhs[1] and
            lhs[1][0].startswith("sto_") and len(lhs[1]) == 4):
        return None
    if lhs[1][2] != lhs[2]:
        return None
    return lhs


def _is_l2(t):
    """L2 term (or (= I J) (= (sel (sto B I V) J) (sel B J))), or None."""
    if not (isinstance(t, list) and t and t[0] == "or" and len(t) == 3):
        return None
    d1, d2 = t[1], t[2]
    if not (isinstance(d1, list) and d1 and d1[0] == "="
            and len(d1) == 3 and isinstance(d2, list) and d2 and
            d2[0] == "=" and len(d2) == 3):
        return None
    s1, s2 = d2[1], d2[2]
    if not (isinstance(s1, list) and s1 and
            s1[0].startswith("sel_") and len(s1) == 3 and
            isinstance(s1[1], list) and s1[1] and
            s1[1][0].startswith("sto_") and len(s1[1]) == 4):
        return None
    if not (isinstance(s2, list) and s2 and
            s2[0].startswith("sel_") and len(s2) == 3):
        return None
    if not (s1[2] == d1[2] == s2[2]):
        return None
    return d1


def _is_l3(t):
    """L3 term (or (= A B) (not (= (sel A K) (sel B K)))), or None."""
    if not (isinstance(t, list) and t and t[0] == "or" and len(t) == 3):
        return None
    d1, d2 = t[1], t[2]
    if not (isinstance(d1, list) and d1 and d1[0] == "="
            and len(d1) == 3 and isinstance(d2, list) and d2 and
            d2[0] == "not" and len(d2) == 2):
        return None
    eq = d2[1]
    if not (isinstance(eq, list) and eq and eq[0] == "="
            and len(eq) == 3):
        return None
    s1, s2 = eq[1], eq[2]
    return s1 if (isinstance(s1, list) and s1 and
                  s1[0].startswith("sel_") and len(s1) == 3 and
                  isinstance(s2, list) and s2 and
                  s2[0].startswith("sel_") and len(s2) == 3 and
                  s1[2] == s2[2]) else None


def flip_lemmas(trans_text, kind):
    """Alter one translation in a way the matcher's acceptance contract
    must refuse: every added assertion must be a definition equality
    or a correct instance of one of the three axiom schemas, with each
    witness fresh and used in index roles only.

    swap-indexes    L2: make the second select's index differ from the
                    index-equality disjunct's index
    drop-disjunct   L2: replace (or D1 D2) by D2 alone
    change-e        L1: replace the read-back value by a different
                    declared element constant
    witness-twice   add a second extensionality lemma reusing an
                    existing witness
    drop-ext        remove one extensionality lemma
    unnegate-ext    remove the negation from one extensionality lemma
    drop-def        remove one definition equality
    drop-witness    remove one witness declaration

    Returns altered text, or None when the kind has no instance."""
    forms = reader.read_sexps(trans_text)
    if kind == "drop-witness":
        victim = None
        for f in forms:
            if isinstance(f, list) and f and f[0] == "declare-fun" \
                    and isinstance(f[1], str) and f[1].startswith("__w"):
                victim = f
                break
        if victim is None:
            return None
        out = [f for f in forms if f is not victim]
        return "".join(reader.write_sexp(f) + "\n" for f in out)
    if kind == "witness-twice":
        for f in forms:
            if isinstance(f, list) and f and f[0] == "assert" \
                    and _is_l3(f[1]) is not None:
                return trans_text + reader.write_sexp(f) + "\n"
        return None
    if kind in ("drop-ext", "unnegate-ext"):
        pool = _lemmas_of(trans_text)["ext"]
        if not pool:
            return None
        victim = pool[0]
        out = []
        for f in forms:
            if isinstance(f, list) and f and f[0] == "assert" \
                    and reader.canon(f[1]) == reader.canon(victim):
                if kind == "unnegate-ext":
                    t = f[1]
                    out.append(["assert", [t[0], t[1], t[2][1]]])
                continue
            out.append(f)
        return "".join(reader.write_sexp(f) + "\n" for f in out)
    if kind == "drop-def":
        pool = _lemmas_of(trans_text)["def"]
        if not pool:
            return None
        victim = pool[0]
        out = [f for f in forms
               if not (isinstance(f, list) and f and f[0] == "assert"
                       and reader.canon(f[1]) == reader.canon(victim))]
        return "".join(reader.write_sexp(f) + "\n" for f in out)
    if kind in ("swap-indexes", "drop-disjunct"):
        for f in forms:
            if not (isinstance(f, list) and f and f[0] == "assert"):
                continue
            d1 = _is_l2(f[1])
            if d1 is None:
                continue
            if kind == "drop-disjunct":
                f[1] = f[1][2]
                break
            ic, _ = _const_pools(forms)
            f[1][2][2][2] = next((c for c in sorted(ic)
                                  if c != d1[2]), "__altJ")
            break
        else:
            return None
        return "".join(reader.write_sexp(f) + "\n" for f in forms)
    if kind == "change-e":
        _, ec = _const_pools(forms)
        for f in forms:
            if not (isinstance(f, list) and f and f[0] == "assert"):
                continue
            if _is_l1(f[1]) is None:
                continue
            e = f[1][2]
            f[1][2] = next((c for c in sorted(ec)
                            if not (isinstance(e, str) and c == e)),
                           "__altE")
            break
        else:
            return None
        return "".join(reader.write_sexp(f) + "\n" for f in forms)
    raise ValueError("unknown flip kind: %r" % kind)


def flip_check_lemmas(path=TABLE, fixture=FIXTURE, workdir=None,
                      verbose=True):
    path, fixture = Path(path), Path(fixture)
    _, rows = read_table(path)
    workdir = Path(workdir) if workdir else (
        Path(tempfile.gettempdir()) / "array_flip_lemmas")
    workdir.mkdir(parents=True, exist_ok=True)
    kinds = ["swap-indexes", "drop-disjunct", "change-e",
             "witness-twice", "drop-ext", "unnegate-ext",
             "drop-def", "drop-witness"]
    applied = 0
    refused = 0
    problems = []
    for r in rows:
        if r["expected"] != "admitted":
            continue
        name = r["row"]
        orig = fixture / "orig" / (name + ".smt2")
        _, trans_path = translate_in_memory(orig, workdir, name + "_fc")
        base = trans_path.read_text()
        for kind in kinds:
            altered = flip_lemmas(base, kind)
            if altered is None:
                continue
            applied += 1
            alt_path = workdir / ("flip_%s_%s.smt2" % (kind, name))
            alt_path.write_text(altered)
            m = matcher.match(str(orig), str(alt_path))
            if m.get("accepted"):
                problems.append("%s %s: altered translation accepted"
                                % (name, kind))
            else:
                refused += 1
    if verbose:
        print("flip-check lemmas: applied %d refused %d" % (applied,
                                                            refused))
    for p in problems:
        print("flip-check: " + p)
    return applied, refused, problems


def _lift_values(lift_text):
    """Every model-value symbol the lift assigns, in any column."""
    vals = set()
    for line in lift_text.splitlines():
        p = line.split("\t")
        if len(p) >= 3:
            vals.add(p[2])
        if len(p) >= 4 and p[0] == "row":
            vals.add(p[3])
    return sorted(vals)


def flip_check_models(path=TABLE, fixture=FIXTURE, workdir=None,
                      verbose=True):
    """For every sat admitted row alter lifted-model cells one at a
    time: each row cell (index value, element value) of every
    array-sorted constant, each sort default, and each scalar
    constant value.  Count the alterations the evaluator answers
    false and, kept apart, the alterations that leave it true."""
    path, fixture = Path(path), Path(fixture)
    _, rows = read_table(path)
    workdir = Path(workdir) if workdir else (
        Path(tempfile.gettempdir()) / "array_flip_models")
    workdir.mkdir(parents=True, exist_ok=True)
    problems = []
    total_false = 0
    total_true = 0
    for r in rows:
        if r["expected"] != "admitted" or r["cvc5"] != "sat":
            continue
        name = r["row"]
        orig = fixture / "orig" / (name + ".smt2")
        model = fixture / "models" / r["model"]
        text = model.read_text()
        vals = _lift_values(text)
        script = reader.parse_script(str(orig))
        const_sorts, arr_sorts = evaluator.original_sorts(script)
        declared = evaluator.declared_sorts(script)
        expanded = [reader.expand_lets(a, {}, set(const_sorts)
                                       | set(declared))
                    for a in script["asserts"]]
        sn = dict((v, k) for k, v in
                  evaluator.sort_numbers(script).items())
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

        def eval_alt(alt_path):
            info = evaluator.load_lift(str(alt_path))
            ev = evaluator.Evaluator(info, const_sorts, expanded, sn)
            return all(v is True for (_, _, v) in ev.check())

        n_false = 0
        n_true = 0
        for i, line in enumerate(text.splitlines()):
            p = line.split("\t")
            if len(p) < 2:
                continue
            if p[0] == "row" and len(p) >= 4:
                cells, pool = [3], row_vals_by_arr.get(p[1],
                                                         all_row_vals)
            elif p[0] == "default":
                cells, pool = [2], all_row_vals
            elif p[0] == "const" and len(p) >= 4 \
                    and p[1] not in arr_consts:
                cells, pool = [2], const_by_sort.get(p[3], set())
            else:
                continue
            for j in cells:
                new_vals = sorted(v for v in pool if v != p[j])[:12] \
                    + ["__fresh"]
                for new in new_vals:
                    lines = text.splitlines()
                    q = list(p)
                    q[j] = new
                    lines[i] = "\t".join(q)
                    alt = workdir / ("%s_line%d_cell%d_%s.lift"
                                     % (name, i, j,
                                        new.replace("__", "x")))
                    alt.write_text("\n".join(lines) + "\n")
                    if eval_alt(alt):
                        n_true += 1
                    else:
                        n_false += 1
        if n_false < FLIP_MIN_FALSE_PER_ROW:
            problems.append("%s: only %d falsifying cell alterations "
                            "(need %d)" % (name, n_false,
                                           FLIP_MIN_FALSE_PER_ROW))
        if verbose:
            print("flip-check model %s: false %d true %d"
                  % (name, n_false, n_true))
        total_false += n_false
        total_true += n_true
    for p in problems:
        print("flip-check: " + p)
    return total_false, total_true, problems


# ---------------------------------------------------------------------------
# Abstract
# ---------------------------------------------------------------------------

def build_abstract(orig_path, out_dir=None):
    """Build the abstract form and role table of one original."""
    orig_path = Path(orig_path)
    text = orig_path.read_text()
    abst, roles = abstract.Builder(text).build()
    out_dir = Path(out_dir) if out_dir else \
        FIXTURE / "abstract"
    out_dir.mkdir(parents=True, exist_ok=True)
    base = orig_path.name[:-5] if orig_path.name.endswith(".smt2") \
        else orig_path.name
    (out_dir / (base + ".smt2")).write_text(abst)
    (out_dir / (base + ".roles")).write_text(roles)
    return out_dir / (base + ".smt2"), out_dir / (base + ".roles")


def reader_accepts(text, binary):
    """Does the reader accept this text under QF_UF with the binary?"""
    with tempfile.TemporaryDirectory() as td:
        p = Path(td) / "probe.smt2"
        p.write_text(text)
        proc = subprocess.run([binary, str(p)], capture_output=True,
                              text=True, timeout=30)
    return proc.returncode == 0


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

def main(argv):
    parser = argparse.ArgumentParser(
        description=__doc__,
        formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = parser.add_subparsers(dest="mode", required=True)
    for name in ("generate", "confirm", "check", "flip-check"):
        sp = sub.add_parser(name)
        sp.add_argument("--table", default=str(TABLE))
        sp.add_argument("--fixture", default=str(FIXTURE))
        sp.add_argument("--workdir", default=None)
        if name in ("generate", "confirm"):
            sp.add_argument("--cvc5", default=None)
            sp.add_argument("--z3", default=None)
            sp.add_argument("--runner", default=None)
            sp.add_argument("--cpu-set", default=None)
    sp = sub.add_parser("abstract")
    sp.add_argument("orig")
    sp.add_argument("--out-dir", default=None)
    args = parser.parse_args(argv)
    if args.mode == "generate":
        generate(args.table, args.fixture, args.cvc5, args.z3,
                 args.runner, args.cpu_set)
    elif args.mode == "confirm":
        problems = confirm(args.table, args.fixture, args.workdir,
                           args.cvc5, args.z3, args.runner, args.cpu_set)
        return 1 if problems else 0
    elif args.mode == "check":
        problems = check(args.table, args.fixture)
        return 1 if problems else 0
    elif args.mode == "flip-check":
        a, r, p = flip_check_lemmas(args.table, args.fixture,
                                    args.workdir)
        f, t, p2 = flip_check_models(args.table, args.fixture,
                                     args.workdir)
        print("flip-check: lemmas applied %d refused %d; model cells "
              "false %d true %d" % (a, r, f, t))
        return 1 if (p or p2) else 0
    else:
        build_abstract(args.orig, args.out_dir)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
