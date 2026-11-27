#!/usr/bin/env python3
"""Independent reference vectors for single-variable string-constraint membership.

For ONE string variable and a set of regular constraints, each row records the
expected answer ("sat" or "unsat") as decided by BOTH pinned solvers on the row
written as SMT-LIB.  A row the two solvers disagree on, or one of them does not
answer, is kept apart in a sidecar file and never dropped silently.

Rows are deterministic (a fixed seed): boundary cases, a guaranteed block for
every one of the fifteen regular-expression operators, random constraint sets,
and extra blocks guaranteeing enough complement and negative constraints.  The
Rust table test re-reads the same table and checks the membership kernel's
verdict against the expected column for every row.

Subcommands:
    generate  run both solvers over the generated rows, fill the expected
              column, write the TSV and the kept-apart sidecar.
    confirm   read the kernel's witness / core files (written by the table
              test), regenerate the same rows, and have both solvers confirm
              every witness (row plus `(assert (= x witness))` is sat) and
              every core (the core's constraints alone are unsat).
    check     no solver: verify the table's structure, solver agreement, row
              count, per-operator coverage and the complement / negative
              minimums.

Pinned reference solvers are resolved from the environment or arguments
(AXIOM_BENCH_CVC5 / AXIOM_BENCH_Z3, or --cvc5 / --z3); there is no
machine-specific default.  The optional run wrapper and CPU affinity come from
AXIOM_SMT_RUNNER / AXIOM_CPU_SET (or --runner / --cpu-set).  The fixture header
names each solver binary by the sha256 of its file.
"""

import argparse
import concurrent.futures
import hashlib
import json
import os
import random
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent

# --- pinned reference solvers (resolved from env / arguments; no machine path) ---
CVC5_FLAGS = ["-L", "smt2.6", "--incremental", "--no-type-checking",
              "--no-interactive", "--use-portfolio"]
Z3_FLAGS = []
RUN_TIMEOUT = 60
MEM_KB = 16000000
BATCH = 40          # rows per incremental SMT file
WORKERS = 4         # solver processes at a time
TOOL_PATH = Path(__file__).resolve()

# --- deterministic seeds and sizes ---
SEED = 20261013
ALPHA = (0x61, 0x62, 0x63)   # a b c
N_PER_OP = 50                # guaranteed rows per operator (>= 50)
N_RANDOM = 1300
N_COMP_EXTRA = 60
N_NEG_EXTRA = 60
MAX_EXPR_DEPTH = 4
MAX_WORD_LEN = 3
MAX_CONSTRAINTS = 5

# the fifteen regular-expression operators (SMT-LIB RegLan), in fixed order
OPS = ["none", "all", "allchar", "tore", "range", "concat", "union",
       "inter", "diff", "star", "plus", "opt", "comp", "power", "loop"]
# DSL head token for each operator (used to count operator coverage)
OP_DSL = {"none": "none(", "all": "all(", "allchar": "allchar(",
          "tore": "tore(", "range": "range(", "concat": "concat(",
          "union": "union(", "inter": "inter(", "diff": "diff(",
          "star": "star(", "plus": "plus(", "opt": "opt(", "comp": "comp(",
          "power": "pow(", "loop": "loop("}

FIXTURE = HERE.parents[1] / "crates/axiom-smt/tests" / "fixtures" / "strings-membership" / \
    "reference-vectors.tsv"
KEPT_APART = FIXTURE.with_name("kept-apart.tsv")
WITNESSES = FIXTURE.with_name("witnesses.tsv")
CORES = FIXTURE.with_name("cores.tsv")
COLUMNS = ["id", "constraints", "expected", "cvc5", "z3"]

# --- reference solvers (resolved from env / arguments; no machine path) ---
# Solvers are located by AXIOM_BENCH_CVC5 / AXIOM_BENCH_Z3 (or --cvc5 / --z3);
# there is no machine-specific default.  The optional run wrapper and CPU
# affinity come from AXIOM_SMT_RUNNER / AXIOM_CPU_SET (or --runner / --cpu-set).


def _env_or(arg, env):
    return arg or os.environ.get(env)


def resolve_solver(name, arg):
    env = "AXIOM_BENCH_CVC5" if name == "cvc5" else "AXIOM_BENCH_Z3"
    path = _env_or(arg, env)
    if not path:
        raise SystemExit("no %s solver (set %s or pass --%s)"
                         % (name, env, name))
    return path


def resolve_runner(arg):
    return _env_or(arg, "AXIOM_SMT_RUNNER")


def resolve_cpu(arg):
    return _env_or(arg, "AXIOM_CPU_SET")

# --- SMT-LIB printing ---

def _esc(c):
    # printable ASCII (space..tilde) prints raw; quote/backslash must escape.
    if 0x20 <= c <= 0x7e and c not in (0x22, 0x5c):
        return chr(c)
    return "\\u{%x}" % c


def wordstr(w):
    return '"' + "".join(_esc(c) for c in w) + '"'


def smte(r):
    """Render an expression tuple as the SMT-LIB regex term accepted by the
    pinned solvers: re.++ is binary concatenation, re.+ is unary one-or-more,
    re.comp is the unary complement."""
    t = r[0]
    if t == "none":
        return "re.none"
    if t == "all":
        return "re.all"
    if t == "allchar":
        return "re.allchar"
    if t == "tore":
        return "(str.to_re %s)" % wordstr(r[1])
    if t == "range":
        return "(re.range %s %s)" % (wordstr((r[1],)), wordstr((r[2],)))
    if t == "concat":
        return "(re.++ %s %s)" % (smte(r[1]), smte(r[2]))
    if t == "union":
        return "(re.union %s %s)" % (smte(r[1]), smte(r[2]))
    if t == "inter":
        return "(re.inter %s %s)" % (smte(r[1]), smte(r[2]))
    if t == "diff":
        return "(re.diff %s %s)" % (smte(r[1]), smte(r[2]))
    if t == "star":
        return "(re.* %s)" % smte(r[1])
    if t == "plus":
        return "(re.+ %s)" % smte(r[1])
    if t == "opt":
        return "(re.opt %s)" % smte(r[1])
    if t == "comp":
        return "(re.comp %s)" % smte(r[1])
    if t == "power":
        return "((_ re.^ %d) %s)" % (r[2], smte(r[1]))
    if t == "loop":
        return "((_ re.loop %d %d) %s)" % (r[2], r[3], smte(r[1]))
    raise ValueError("unknown expression node %r" % (t,))


def smt_constraint(c):
    """Render one constraint tuple as the SMT-LIB boolean over x."""
    k = c[0]
    if k == "in":
        return "(str.in_re x %s)" % smte(c[1])
    if k == "notin":
        return "(not (str.in_re x %s))" % smte(c[1])
    if k == "eq":
        return "(= x %s)" % wordstr(c[1])
    if k == "neq":
        return "(not (= x %s))" % wordstr(c[1])
    raise ValueError("unknown constraint %r" % (k,))


def build_smt(rows_subset):
    """One incremental push/pop SMT file for a batch of rows: each row is a
    `(push 1) <asserts> (check-sat) (pop 1)` block, so the result tokens come
    out in row order."""
    lines = ["(set-logic QF_S)", "(declare-const x String)"]
    for row in rows_subset:
        lines.append("(push 1)")
        for c in row["constraints"]:
            lines.append("(assert %s)" % smt_constraint(c))
        lines.append("(check-sat)")
        lines.append("(pop 1)")
    return "\n".join(lines) + "\n"


def build_smt_asserts(asserts):
    """A standalone SMT file: declare x, the given asserts, one check-sat."""
    lines = ["(set-logic QF_S)", "(declare-const x String)"]
    lines += ["(assert %s)" % a for a in asserts]
    lines.append("(check-sat)")
    return "\n".join(lines) + "\n"


# --- DSL printing (the row grammar the Rust table test parses) ---

def word_field(w):
    return "[" + ",".join(str(c) for c in w) + "]"


def expr_dsl(r):
    t = r[0]
    if t == "none":
        return "none()"
    if t == "all":
        return "all()"
    if t == "allchar":
        return "allchar()"
    if t == "tore":
        return "tore(%s)" % word_field(r[1])
    if t == "range":
        return "range(%d,%d)" % (r[1], r[2])
    if t in ("concat", "union", "inter", "diff"):
        return "%s(%s,%s)" % (t, expr_dsl(r[1]), expr_dsl(r[2]))
    if t in ("star", "plus", "opt", "comp"):
        return "%s(%s)" % (t, expr_dsl(r[1]))
    if t == "power":
        return "pow(%d,%s)" % (r[2], expr_dsl(r[1]))
    if t == "loop":
        return "loop(%d,%d,%s)" % (r[2], r[3], expr_dsl(r[1]))
    raise ValueError("unknown expression node %r" % (t,))


def constraint_dsl(c):
    k = c[0]
    if k == "in":
        return "in(%s)" % expr_dsl(c[1])
    if k == "notin":
        return "notin(%s)" % expr_dsl(c[1])
    if k in ("eq", "neq"):
        return "%s(%s)" % (k, word_field(c[1]))
    raise ValueError("unknown constraint %r" % (k,))


def constraints_dsl(constraints):
    return ";".join(constraint_dsl(c) for c in constraints)

# --- row generation (deterministic) ---

def random_word(rng, maxlen=MAX_WORD_LEN):
    n = rng.randint(0, maxlen)
    return tuple(rng.choice(ALPHA) for _ in range(n))


def gen_atom(rng):
    """A leaf expression over the alphabet."""
    kind = rng.randint(0, 4)
    if kind == 0:
        return ("none",)
    if kind == 1:
        return ("all",)
    if kind == 2:
        return ("allchar",)
    if kind == 3:
        return ("tore", random_word(rng))
    lo = rng.choice(ALPHA)
    hi = rng.choice(ALPHA)
    if hi < lo:
        lo, hi = hi, lo
    return ("range", lo, hi)


def gen_node(rng, op, depth):
    """A node with the given operator and random children one level deeper."""
    d = depth + 1
    if op in ("none", "all", "allchar"):
        return (op,)
    if op == "tore":
        return ("tore", random_word(rng))
    if op == "range":
        lo = rng.choice(ALPHA)
        hi = rng.choice(ALPHA)
        if hi < lo:
            lo, hi = hi, lo
        return ("range", lo, hi)
    if op in ("concat", "union", "inter", "diff"):
        return (op, gen_expr(rng, d), gen_expr(rng, d))
    if op in ("star", "plus", "opt", "comp"):
        return (op, gen_expr(rng, d))
    if op == "power":
        return ("power", gen_expr(rng, d), rng.randint(0, 3))
    if op == "loop":
        lo = rng.randint(0, 3)
        hi = rng.randint(0, 5)
        if hi < lo:
            hi = lo
        return ("loop", gen_expr(rng, d), lo, hi)
    raise ValueError("unknown operator %r" % (op,))


def gen_expr(rng, depth=0, force_root=None):
    """A random expression of bounded depth; force_root pins the root op."""
    if force_root is not None:
        return gen_node(rng, force_root, depth)
    if depth >= MAX_EXPR_DEPTH or rng.random() < 0.35:
        return gen_atom(rng)
    return gen_node(rng, rng.choice(OPS), depth)


def gen_constraint(rng, force_kind=None, force_expr=None):
    kind = force_kind or rng.choice(["in", "notin", "eq", "neq"])
    if kind in ("in", "notin"):
        expr = force_expr if force_expr is not None else gen_expr(rng)
        return (kind, expr)
    return (kind, random_word(rng))


def boundary_rows():
    """Fixed constraint sets covering the ruled boundary cases."""
    a, b, c = ALPHA
    return [
        [("eq", ())],                                # the empty word
        [("neq", ())],
        [("in", ("none",))],                         # re.none: empty
        [("in", ("all",))],                          # re.all: everything
        [("notin", ("none",))],
        [("notin", ("all",))],
        [("eq", (c,))],                              # alphabet's last code point
        [("in", ("range", a, c))],
        [("eq", (0x10000,))],                         # a code point above 0xFFFF
        [("in", ("tore", (0x10000,)))],
        [("in", ("range", 0x10000, 0x2FFFF))],
        [("in", ("loop", ("tore", (a,)), 0, 0))],    # (_ re.loop 0 0): empty
        [("in", ("loop", ("star", ("tore", (a,))), 0, 0))],
        [("in", ("range", c, a))],                   # lo above hi: empty
        [("notin", ("range", c, a))],
        [("in", ("power", ("tore", (a,)), 0))],      # a power of 0: {epsilon}
        [("in", ("power", ("tore", (a,)), 0)), ("eq", ())],
        [("eq", (a,)), ("neq", (a,))],               # = w and != w: unsat
        [("in", ("comp", ("comp", ("tore", (a,)))))],  # complement of a complement
        [("notin", ("comp", ("comp", ("tore", (a,))))), ("eq", (a,))],
        [("in", ("tore", (b,))), ("notin", ("tore", (b,)))],  # in R / not in R
    ]


def generate_rows():
    """The full deterministic row list: each row is {"id","constraints"}."""
    rng = random.Random(SEED)
    rows = []
    rows += boundary_rows()
    for op in OPS:                                    # guaranteed per-operator
        for _ in range(N_PER_OP):
            first = ("in", gen_expr(rng, 0, force_root=op))
            rest = [gen_constraint(rng) for _ in range(rng.randint(0, 2))]
            rows.append([first] + rest)
    for _ in range(N_RANDOM):                         # random constraint sets
        rows.append([gen_constraint(rng)
                     for _ in range(rng.randint(1, MAX_CONSTRAINTS))])
    for _ in range(N_COMP_EXTRA):                     # guaranteed complements
        first = ("in", gen_expr(rng, 0, force_root="comp"))
        rows.append([first] + [gen_constraint(rng) for _ in range(rng.randint(0, 1))])
    for _ in range(N_NEG_EXTRA):                      # guaranteed negatives
        first = gen_constraint(rng, force_kind=rng.choice(["notin", "neq"]))
        rows.append([first] + [gen_constraint(rng) for _ in range(rng.randint(0, 1))])
    return [{"id": "m%05d" % i, "constraints": r} for i, r in enumerate(rows)]

# --- solver invocation ---

def default_workdir():
    return Path(tempfile.gettempdir()) / "membership_reference_vectors"


def run_solver(solver, flags, smt_text, workdir, tag, runner, cpu_set,
               z3_wrapper=False):
    """Run one solver over a push/pop file.  Returns the list of result tokens
    (sat/unsat/unknown) in check-sat order, plus whether it timed out.  The
    z3 wrapper is a `#!/bin/bash` script (cat file | z3-bin -in) run through
    bash because /bin/bash is absent on this workstation."""
    workdir = Path(workdir)
    workdir.mkdir(parents=True, exist_ok=True)
    smt_file = workdir / ("%s.smt2" % tag)
    smt_file.write_text(smt_text)
    if z3_wrapper:
        inner = "ulimit -v %d; bash '%s' '%s'" % (MEM_KB, solver, smt_file)
    else:
        inner = "ulimit -v %d; '%s' %s '%s'" % (MEM_KB, solver, " ".join(flags),
                                               smt_file)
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
        return [], True
    tokens = [ln.strip() for ln in (proc.stdout or "").splitlines()
              if ln.strip() in ("sat", "unsat", "unknown")]
    return tokens, proc.returncode == 124


def run_batch(bi, solver_name, batches, cvc5, z3, workdir, runner, cpu_set):
    batch_rows = batches[bi]
    smt = build_smt(batch_rows)
    if solver_name == "cvc5":
        tokens, t_o = run_solver(cvc5, CVC5_FLAGS, smt, workdir,
                                 "cvc5-b%d" % bi, runner, cpu_set)
    else:
        tokens, t_o = run_solver(z3, Z3_FLAGS, smt, workdir, "z3-b%d" % bi,
                                 runner, cpu_set, z3_wrapper=True)
    return bi, solver_name, tokens, t_o


# --- fixture I/O ---

def tool_sha256():
    return hashlib.sha256(TOOL_PATH.read_bytes()).hexdigest()


def solver_sha256(path):
    try:
        return hashlib.sha256(Path(path).read_bytes()).hexdigest()
    except OSError:
        return "none"


def header_lines(rows, cvc5, z3):
    n_sat = sum(1 for r in rows if r["expected"] == "sat")
    n_unsat = sum(1 for r in rows if r["expected"] == "unsat")
    n_kept = sum(1 for r in rows if r["expected"] == "")
    return [
        "# tool_sha256=%s" % tool_sha256(),
        "# cvc5_sha256=%s" % solver_sha256(cvc5),
        "# z3_sha256=%s" % solver_sha256(z3),
        "# rows=%d sat=%d unsat=%d kept_apart=%d" % (len(rows), n_sat, n_unsat,
                                                     n_kept),
        "\t".join(COLUMNS),
    ]


def row_line(r):
    return "\t".join([r["id"], constraints_dsl(r["constraints"]),
                      r["expected"], r["cvc5"], r["z3"]])


def write_fixture(path, rows, cvc5, z3):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    lines = header_lines(rows, cvc5, z3) + [row_line(r) for r in rows]
    path.write_text("\n".join(lines) + "\n")
    kept = [r for r in rows if r["expected"] == ""]
    kp = KEPT_APART
    kp.parent.mkdir(parents=True, exist_ok=True)
    kp.write_text("id\tcvc5\tz3\n" +
                  "".join("%s\t%s\t%s\n" % (r["id"], r["cvc5"], r["z3"])
                          for r in kept))


def read_tsv(path):
    """Read a tab-separated file (no header): a list of row lists."""
    out = []
    for line in Path(path).read_text().splitlines():
        if line.startswith("#") or not line.strip():
            continue
        out.append(line.split("\t"))
    return out


# --- generate ---

def generate(path=FIXTURE, workdir=None, cvc5_arg=None, z3_arg=None,
             runner_arg=None, cpu_arg=None, batch=BATCH, workers=WORKERS):
    rows = generate_rows()
    cvc5 = resolve_solver("cvc5", cvc5_arg)
    z3 = resolve_solver("z3", z3_arg)
    runner = resolve_runner(runner_arg)
    cpu_set = resolve_cpu(cpu_arg)
    workdir = Path(workdir) if workdir else default_workdir()
    batches = [rows[i:i + batch] for i in range(0, len(rows), batch)]
    cvc5_tokens = [None] * len(batches)
    z3_tokens = [None] * len(batches)
    timed_out = [False] * len(batches)
    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as pool:
        futs = [pool.submit(run_batch, bi, name, batches, cvc5, z3, workdir,
                            runner, cpu_set)
                for bi in range(len(batches)) for name in ("cvc5", "z3")]
        for f in concurrent.futures.as_completed(futs):
            bi, name, tokens, t_o = f.result()
            if name == "cvc5":
                cvc5_tokens[bi] = tokens
            else:
                z3_tokens[bi] = tokens
            timed_out[bi] = timed_out[bi] or t_o
    for i, row in enumerate(rows):
        bi = i // batch
        j = i % batch
        c = cvc5_tokens[bi][j] if cvc5_tokens[bi] and j < len(cvc5_tokens[bi]) \
            else None
        z = z3_tokens[bi][j] if z3_tokens[bi] and j < len(z3_tokens[bi]) \
            else None
        row["cvc5"] = c or ""
        row["z3"] = z or ""
        if c == z and c in ("sat", "unsat"):
            row["expected"] = "sat" if c == "sat" else "unsat"
        else:
            row["expected"] = ""
    write_fixture(path, rows, cvc5, z3)
    n_sat = sum(1 for r in rows if r["expected"] == "sat")
    n_unsat = sum(1 for r in rows if r["expected"] == "unsat")
    n_kept = sum(1 for r in rows if r["expected"] == "")
    return {"rows": len(rows), "sat": n_sat, "unsat": n_unsat, "kept_apart":
            n_kept, "timed_out": sum(1 for t in timed_out if t)}

# --- confirm (pinned cvc5 and Z3 over the kernel's witnesses and cores) ---

def _parse_word_field(field):
    field = field.strip()
    if field in ("", "[]"):
        return ()
    return tuple(int(x) for x in field[1:-1].split(","))


def confirm(witnesses_path=WITNESSES, cores_path=CORES, workdir=None,
            cvc5_arg=None, z3_arg=None, runner_arg=None, cpu_arg=None,
            chunk=200):
    """Regenerate the same rows; for each kernel witness confirm the row plus
    `(assert (= x witness))` is sat, and for each core confirm the core's
    constraints alone are unsat, on both solvers."""
    rows = generate_rows()
    by_id = {r["id"]: r for r in rows}
    cvc5 = resolve_solver("cvc5", cvc5_arg)
    z3 = resolve_solver("z3", z3_arg)
    runner = resolve_runner(runner_arg)
    cpu_set = resolve_cpu(cpu_arg)
    workdir = Path(workdir) if workdir else default_workdir()

    wit = read_tsv(witnesses_path)
    cor = read_tsv(cores_path)

    def witness_asserts(item):
        rid, _dsl, wf = item
        row = by_id[rid]
        out = [smt_constraint(c) for c in row["constraints"]]
        out.append("(= x %s)" % wordstr(_parse_word_field(wf)))
        return out

    def core_asserts(item):
        rid, _dsl, idxs = item
        row = by_id[rid]
        idxs = idxs.strip()
        if idxs.startswith("[") and idxs.endswith("]"):
            idxs = idxs[1:-1]
        idx = [int(x) for x in idxs.split(",") if x.strip() != ""]
        return [smt_constraint(row["constraints"][i]) for i in idx]

    def single_token(solver, flags, b, tag, z3_wrapper):
        smt = "\n".join(["(set-logic QF_S)", "(declare-const x String)"] +
                        ["(assert %s)" % a for a in b] + ["(check-sat)"]) + "\n"
        tokens, _ = run_solver(solver, flags, smt, workdir, tag, runner,
                               cpu_set, z3_wrapper=z3_wrapper)
        return tokens[0] if tokens else "unknown"

    def run_blocks(blocks, prefix, expect):
        ok_c = ok_z = 0
        for start in range(0, len(blocks), chunk):
            sub = blocks[start:start + chunk]
            lines = ["(set-logic QF_S)", "(declare-const x String)"]
            for b in sub:
                lines.append("(push 1)")
                lines += ["(assert %s)" % a for a in b]
                lines.append("(check-sat)")
                lines.append("(pop 1)")
            smt = "\n".join(lines) + "\n"
            ct = list(run_solver(cvc5, CVC5_FLAGS, smt, workdir,
                                 "%sc%d" % (prefix, start), runner,
                                 cpu_set)[0])
            zt = list(run_solver(z3, Z3_FLAGS, smt, workdir,
                                 "%sz%d" % (prefix, start), runner, cpu_set,
                                 z3_wrapper=True)[0])
            # A timed-out chunk yields fewer tokens than blocks; re-run the
            # shortfall individually so no block is left silently unconfirmed.
            for i in range(len(sub)):
                if i >= len(ct):
                    ct.append(single_token(cvc5, CVC5_FLAGS, sub[i],
                                           "%sc%d" % (prefix, start + i), False))
                if i >= len(zt):
                    zt.append(single_token(z3, Z3_FLAGS, sub[i],
                                           "%sz%d" % (prefix, start + i), True))
            for i in range(len(sub)):
                if ct[i] == expect:
                    ok_c += 1
                if zt[i] == expect:
                    ok_z += 1
        return ok_c, ok_z, len(blocks)

    w_cvc5, w_z3, w_n = run_blocks([witness_asserts(w) for w in wit],
                                   "wit-", "sat")
    c_cvc5, c_z3, c_n = run_blocks([core_asserts(c) for c in cor], "core-",
                                   "unsat")
    return {"witnesses": w_n, "witness_cvc5": w_cvc5, "witness_z3": w_z3,
            "cores": c_n, "core_cvc5": c_cvc5, "core_z3": c_z3}


# --- offline check (no solver) ---

def check_agreement(rows):
    """Per-row solver agreement: an expected verdict must be matched by both
    solvers, and a blank (kept-apart) row must not have both solvers agreeing.
    Returns a list of problems."""
    errors = []
    for r in rows:
        exp, cv, z3 = r["expected"], r["cvc5"], r["z3"]
        if exp in ("sat", "unsat"):
            if cv != exp or z3 != exp:
                errors.append("%s: expected %s but cvc5=%s z3=%s"
                              % (r["id"], exp, cv, z3))
        elif exp == "":
            if cv == z3 and cv in ("sat", "unsat"):
                errors.append("%s: kept apart yet both solvers say %s"
                              % (r["id"], cv))
        else:
            errors.append("%s: bad expected %r" % (r["id"], exp))
    return errors


def check_counts(rows):
    """Coverage minimums: agreed-row count, per-operator rows, complement and
    negative rows.  Returns a list of problems."""
    errors = []
    n_agreed = sum(1 for r in rows if r["expected"] in ("sat", "unsat"))
    if n_agreed < 2000:
        errors.append("only %d agreed rows (< 2000)" % n_agreed)
    for op in OPS:
        n = sum(1 for r in rows if OP_DSL[op] in r["constraints"])
        if n < 50:
            errors.append("operator %s in only %d rows (< 50)" % (op, n))
    n_comp = sum(1 for r in rows if "comp(" in r["constraints"])
    if n_comp < 100:
        errors.append("only %d rows with a complement (< 100)" % n_comp)
    n_neg = sum(1 for r in rows
                if "notin(" in r["constraints"] or "neq(" in r["constraints"])
    if n_neg < 100:
        errors.append("only %d rows with a negative constraint (< 100)"
                      % n_neg)
    return errors


def check(path=FIXTURE):
    """Verify the table's structure, solver agreement, row count, per-operator
    coverage and the complement / negative minimums.  Returns a list of
    problems (empty means the table is sound)."""
    p = Path(path)
    if not p.exists():
        return ["missing fixture %s" % p]
    lines = p.read_text().splitlines()
    errors = []
    colheader = None
    rows = []
    for ln in lines:
        if ln.startswith("#"):
            continue
        if colheader is None:
            colheader = ln.split("\t")
            if colheader != COLUMNS:
                errors.append("column header %r != %r" % (colheader, COLUMNS))
            continue
        parts = ln.split("\t")
        if len(parts) != len(COLUMNS):
            errors.append("row with %d cols: %r" % (len(parts), ln))
            continue
        rows.append(dict(zip(COLUMNS, parts)))
    errors += check_agreement(rows)
    errors += check_counts(rows)
    return errors


def main(argv=None):
    parser = argparse.ArgumentParser(
        description="Independent reference vectors for single-variable "
        "string-constraint membership.")
    sub = parser.add_subparsers(dest="cmd", required=True)
    g = sub.add_parser("generate", help="run both solvers, fill expected")
    g.add_argument("--out", default=str(FIXTURE))
    g.add_argument("--workdir", default=None)
    g.add_argument("--cvc5", default=None)
    g.add_argument("--z3", default=None)
    g.add_argument("--runner", default=None)
    g.add_argument("--cpu-set", default=None)
    g.add_argument("--batch", type=int, default=BATCH)
    g.add_argument("--workers", type=int, default=WORKERS)
    c = sub.add_parser("confirm", help="confirm witnesses and cores")
    c.add_argument("--witnesses", default=str(WITNESSES))
    c.add_argument("--cores", default=str(CORES))
    c.add_argument("--workdir", default=None)
    c.add_argument("--cvc5", default=None)
    c.add_argument("--z3", default=None)
    c.add_argument("--runner", default=None)
    c.add_argument("--cpu-set", default=None)
    c.add_argument("--chunk", type=int, default=200)
    k = sub.add_parser("check", help="offline structural check")
    k.add_argument("--fixture", default=str(FIXTURE))
    args = parser.parse_args(argv)
    if args.cmd == "generate":
        print(json.dumps(generate(Path(args.out), args.workdir, args.cvc5,
                                  args.z3, args.runner, args.cpu_set,
                                  args.batch, args.workers),
                         indent=2, sort_keys=True))
    elif args.cmd == "confirm":
        print(json.dumps(confirm(args.witnesses, args.cores, args.workdir,
                                 args.cvc5, args.z3, args.runner, args.cpu_set,
                                 args.chunk), indent=2, sort_keys=True))
    elif args.cmd == "check":
        problems = check(Path(args.fixture))
        print(json.dumps({"ok": not problems, "problems": problems},
                         indent=2, sort_keys=True))
        return 1 if problems else 0


if __name__ == "__main__":
    raise SystemExit(main())
