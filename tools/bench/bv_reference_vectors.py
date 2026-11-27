#!/usr/bin/env python3
"""Exhaustive bounded bit-vector reference vectors.

Independent integer evaluator for the bounded bit-vector signature (widths
1..4) plus confirmation by the two reference SMT solvers (cvc5 and Z3)
through ground QF_BV queries.

Signature (22 operators): modular bvneg, bvadd, bvsub, bvmul; the eight
overflow predicates bvnego, bvuaddo, bvsaddo, bvusubo, bvssubo, bvumulo,
bvsmulo, bvsdivo; the eight signed/unsigned comparisons bvult, bvule, bvugt,
bvuge, bvslt, bvsle, bvsgt, bvsge; equality and distinctness bvequal,
bvdistinct. Constants are the identity and have no rows.

Semantics (SMT-LIB, two's complement): unsigned value 0..2^w-1; signed value
by the top bit; add/sub/mul/negate modulo 2^w; unsigned overflow predicates
true exactly when the exact unsigned result does not fit in w bits, signed
overflow predicates true exactly when the exact signed result does not fit
in w bits signed; bvnego true for the minimum signed value; bvsdivo is
two-ary per SMT-LIB and true exactly when x is the minimum signed value and
y is -1 (division by zero is false, matching both reference solvers).

Fixture: one row per (operator, width, operands), deterministic order:
operators in canonical order, widths ascending, operands ascending.

Modes:
  generate  write the fixture from the evaluator alone (solver columns empty)
  confirm   run the reference solvers and fill or verify their columns
  check     offline: recompute every expected value and compare with the
            fixture, rejecting malformed, missing, duplicated, reordered or
            wrong rows
"""
import argparse
import hashlib
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
DEFAULT_FIXTURE = HERE.parent.parent / "crates/axiom-smt/tests" / "fixtures" / "bv" / "reference-vectors.tsv"

WIDTHS = (1, 2, 3, 4)
UNARY_OPS = ("bvneg", "bvnego")
BINARY_OPS = ("bvadd", "bvsub", "bvmul", "bvuaddo", "bvsaddo", "bvusubo",
              "bvssubo", "bvumulo", "bvsmulo", "bvsdivo",
              "bvult", "bvule", "bvugt", "bvuge",
              "bvslt", "bvsle", "bvsgt", "bvsge", "bvequal", "bvdistinct")
OPERATORS = UNARY_OPS + BINARY_OPS
BOOL_OPS = frozenset(
    ("bvnego", "bvuaddo", "bvsaddo", "bvusubo", "bvssubo", "bvumulo", "bvsmulo",
     "bvsdivo", "bvult", "bvule", "bvugt", "bvuge", "bvslt", "bvsle", "bvsgt",
     "bvsge", "bvequal", "bvdistinct"))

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
SOLVER_TIMEOUT_SECONDS = 120
SOLVER_VMEM_KIB = 16000000

SOLVER_COLUMN_VALUES = {"", "ok", "disagree", "unverified"}
COLUMNS = ("operator", "width", "operands", "expected", "cvc5", "z3")
HEADER_KEYS = (
    "format", "widths", "operators", "rows", "columns",
    "tool_sha256",
    "cvc5_sha256", "cvc5_flags", "cvc5_version",
    "z3_sha256", "z3_flags", "z3_version",
    "expansions", "semantics",
)
EXPANSIONS_NOTE = (
    "none; all operators are natively supported; bvequal/bvdistinct use the "
    "standard = / distinct syntax; bvsdivo is two-ary per SMT-LIB (true iff "
    "x is the minimum signed value and y is -1)")
SEMANTICS_NOTE = (
    "SMT-LIB two's complement; unsigned 0..2^w-1; signed by top bit; modular "
    "add/sub/mul/neg; overflow predicates true iff the exact result does not "
    "fit; evaluator is evaluate() in tools/bench/bv_reference_vectors.py")

UNSIGNED = re.compile(r"(?:0|[1-9][0-9]*)\Z")


def digest_file(path):
    sha = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            sha.update(chunk)
    return sha.hexdigest()


def tool_sha256():
    return digest_file(HERE / "bv_reference_vectors.py")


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


# ---------------------------------------------------------------- evaluator

def _signed(x, w):
    half = 1 << (w - 1)
    return x - (1 << w) if x >= half else x


def _fits_signed(v, w):
    lo = -(1 << (w - 1))
    return lo <= v <= (1 << (w - 1)) - 1


def evaluate(op, w, ops):
    """Expected answer as (kind, value); kind is 'bv' or 'bool'."""
    a = ops[0]
    b = ops[1] if len(ops) > 1 else None
    if op == "bvneg":
        return "bv", (-a) % (1 << w)
    if op == "bvadd":
        return "bv", (a + b) % (1 << w)
    if op == "bvsub":
        return "bv", (a - b) % (1 << w)
    if op == "bvmul":
        return "bv", (a * b) % (1 << w)
    if op == "bvnego":
        return "bool", a == (1 << (w - 1))
    if op == "bvuaddo":
        return "bool", a + b > (1 << w) - 1
    if op == "bvsaddo":
        return "bool", not _fits_signed(_signed(a, w) + _signed(b, w), w)
    if op == "bvusubo":
        return "bool", a < b
    if op == "bvssubo":
        return "bool", not _fits_signed(_signed(a, w) - _signed(b, w), w)
    if op == "bvumulo":
        return "bool", a * b > (1 << w) - 1
    if op == "bvsmulo":
        return "bool", not _fits_signed(_signed(a, w) * _signed(b, w), w)
    if op == "bvsdivo":
        return "bool", a == (1 << (w - 1)) and b == (1 << w) - 1
    if op == "bvequal":
        return "bool", a == b
    if op == "bvdistinct":
        return "bool", a != b
    if op in ("bvult", "bvule", "bvugt", "bvuge"):
        return "bool", {"bvult": a < b, "bvule": a <= b, "bvugt": a > b,
                        "bvuge": a >= b}[op]
    if op in ("bvslt", "bvsle", "bvsgt", "bvsge"):
        sa, sb = _signed(a, w), _signed(b, w)
        return "bool", {"bvslt": sa < sb, "bvsle": sa <= sb,
                        "bvsgt": sa > sb, "bvsge": sa >= sb}[op]
    raise ValueError(f"unknown operator {op}")


def expected_text(kind, value):
    return ("true" if value else "false") if kind == "bool" else str(value)


# ------------------------------------------------------------- enumeration

def all_rows():
    """Deterministic (op, w, ops) enumeration: operators, widths, operands."""
    for op in OPERATORS:
        for w in WIDTHS:
            hi = 1 << w
            if op in UNARY_OPS:
                for a in range(hi):
                    yield op, w, (a,)
            else:
                for a in range(hi):
                    for b in range(hi):
                        yield op, w, (a, b)


def row_count():
    return sum(1 for _ in all_rows())


def _bv_const(v, w):
    return f"(_ bv{v} {w})"


def term(op, w, ops):
    a, b = ops if len(ops) > 1 else (ops[0], None)
    if op in UNARY_OPS:
        return f"({op} {_bv_const(a, w)})"
    if op == "bvequal":
        return f"(= {_bv_const(a, w)} {_bv_const(b, w)})"
    if op == "bvdistinct":
        return f"(distinct {_bv_const(a, w)} {_bv_const(b, w)})"
    return f"({op} {_bv_const(a, w)} {_bv_const(b, w)})"


def assertion(op, w, ops, expected):
    kind = evaluate(op, w, ops)[0]
    t = term(op, w, ops)
    if kind == "bv":
        return f"(= {t} {_bv_const(int(expected), w)})"
    return t if expected == "true" else f"(not {t})"


def script_for(op, w, ops_list, expected_by_ops):
    lines = ["(set-logic QF_BV)"]
    for ops in ops_list:
        lines.append("(push 1)")
        lines.append(f"(assert {assertion(op, w, ops, expected_by_ops[ops])})")
        lines.append("(check-sat)")
        lines.append("(pop 1)")
    lines.append("(exit)")
    return "\n".join(lines) + "\n"


# --------------------------------------------------------------- fixture IO

def header_lines(meta):
    lines = [
        f"# {k}: {v}"
        for k, v in [
            ("format", "bv-reference-vectors v1"),
            ("widths", " ".join(str(w) for w in WIDTHS)),
            ("operators", " ".join(OPERATORS)),
            ("rows", str(row_count())),
            ("columns", " ".join(COLUMNS)),
            ("tool_sha256", tool_sha256()),
            ("cvc5_sha256", meta.get("cvc5_sha256", "unconfirmed")),
            ("cvc5_flags", " ".join(SOLVERS["cvc5"]["flags"])),
            ("cvc5_version", meta.get("cvc5_version", "unconfirmed")),
            ("z3_sha256", meta.get("z3_sha256", "unconfirmed")),
            ("z3_flags", " ".join(SOLVERS["z3"]["flags"]) or "(none)"),
            ("z3_version", meta.get("z3_version", "unconfirmed")),
            ("expansions", EXPANSIONS_NOTE),
            ("semantics", SEMANTICS_NOTE),
        ]
    ]
    return lines


def generate_text(meta):
    lines = header_lines(meta) + ["\t".join(COLUMNS)]
    for op, w, ops in all_rows():
        kind, value = evaluate(op, w, ops)
        lines.append("\t".join(
            (op, str(w), ",".join(str(v) for v in ops),
             expected_text(kind, value), "", "")))
    return "\n".join(lines) + "\n"


def generate(out_path, meta=None):
    out_path = Path(out_path)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(generate_text(meta or {}))
    return out_path


class FixtureError(ValueError):
    pass


def parse_fixture(text):
    """Parse header + rows; reject malformed content. Returns (header, rows).

    rows is a list of (op, w, ops, expected_text, cvc5, z3) in file order.
    """
    lines = text.splitlines()
    header = {}
    i = 0
    while i < len(lines) and lines[i].startswith("# "):
        key, sep, value = lines[i][2:].partition(": ")
        if not sep:
            raise FixtureError(f"malformed header line {i + 1}: {lines[i]}")
        if key in header:
            raise FixtureError(f"duplicate header key {key!r}")
        header[key] = value
        i += 1
    if i >= len(lines):
        raise FixtureError("missing column header line")
    if lines[i] != "\t".join(COLUMNS):
        raise FixtureError(f"bad column header: {lines[i]!r}")
    i += 1
    rows = []
    seen = set()
    for lineno in range(i, len(lines)):
        line = lines[lineno]
        if line.startswith("#") or line == "":
            raise FixtureError(f"malformed line {lineno + 1}: {line!r}")
        fields = line.split("\t")
        if len(fields) != len(COLUMNS):
            raise FixtureError(f"line {lineno + 1}: expected {len(COLUMNS)} "
                               f"fields, found {len(fields)}")
        op, w_text, ops_text, exp_text, c5, z3 = fields
        if op not in OPERATORS:
            raise FixtureError(f"line {lineno + 1}: unknown operator {op!r}")
        if not UNSIGNED.match(w_text) or not 1 <= int(w_text) <= 4:
            raise FixtureError(f"line {lineno + 1}: bad width {w_text!r}")
        w = int(w_text)
        arity = 1 if op in UNARY_OPS else 2
        parts = ops_text.split(",")
        if len(parts) != arity or any(not UNSIGNED.match(p) for p in parts):
            raise FixtureError(f"line {lineno + 1}: bad operands {ops_text!r}")
        ops = tuple(int(p) for p in parts)
        if any(v >= (1 << w) for v in ops):
            raise FixtureError(f"line {lineno + 1}: operand out of width range")
        kind = evaluate(op, w, ops)[0]
        if kind == "bool":
            if exp_text not in ("true", "false"):
                raise FixtureError(f"line {lineno + 1}: bad expected {exp_text!r}")
        elif not UNSIGNED.match(exp_text) or int(exp_text) >= (1 << w):
            raise FixtureError(f"line {lineno + 1}: bad expected {exp_text!r}")
        for col in (c5, z3):
            if col not in SOLVER_COLUMN_VALUES:
                raise FixtureError(f"line {lineno + 1}: bad solver column {col!r}")
        key = (op, w, ops)
        if key in seen:
            raise FixtureError(f"line {lineno + 1}: duplicated row {key}")
        seen.add(key)
        rows.append((op, w, ops, exp_text, c5, z3))
    missing = set(all_rows()) - seen
    if missing:
        first = min(missing)
        raise FixtureError(f"missing row(s); first: {first}")
    if len(rows) != row_count():
        raise FixtureError("row count mismatch")
    if [(r[0], r[1], r[2]) for r in rows] != list(all_rows()):
        raise FixtureError("rows are not in deterministic order")
    return header, rows


# ----------------------------------------------------------------- solvers

def _run_solver(binary, args, script_path, out_path, err_path):
    cmd = ("ulimit -v " + str(SOLVER_VMEM_KIB) + "; "
           "timeout -s KILL " + str(SOLVER_TIMEOUT_SECONDS) + " "
           + str(binary) + " " + " ".join(args) + " " + str(script_path))
    with open(out_path, "wb") as out, open(err_path, "wb") as err:
        proc = subprocess.run(["bash", "-c", cmd], stdout=out,
                              stderr=err, stdin=subprocess.DEVNULL)
    return proc.returncode


def solver_version(binary, version_args):
    if binary is None:
        return None
    proc = subprocess.run(
        ["bash", "-c", f"ulimit -v {SOLVER_VMEM_KIB}; timeout -s KILL "
                       f"{SOLVER_TIMEOUT_SECONDS} {binary} "
                       f"{' '.join(version_args)}"],
        stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
        stdin=subprocess.DEVNULL)
    out = proc.stdout.decode("utf-8", "replace").strip()
    return out.splitlines()[0] if out else None


def confirm_solver(solver, rows, fixture_text, versions, log_dir, binary):
    """Run one solver over every row; return updated fixture text + stats."""
    spec = SOLVERS[solver]
    col_index = COLUMNS.index(solver)
    results = {}
    log_dir = Path(log_dir)
    log_dir.mkdir(parents=True, exist_ok=True)
    by_ow = {}
    for r in rows:
        by_ow.setdefault((r[0], r[1]), []).append(r)
    stats = {"ok": 0, "disagree": 0, "unverified": 0, "changed": 0}
    disagree_rows = []
    unverified_reasons = {}
    binary_present = binary is not None
    for (op, w), group in by_ow.items():
        ops_list = [r[2] for r in group]
        expected_by_ops = {r[2]: r[3] for r in group}
        script = script_for(op, w, ops_list, expected_by_ops)
        script_path = log_dir / f"{solver}-{op}-{w}.smt2"
        script_path.write_text(script)
        out_path = log_dir / f"{solver}-{op}-{w}.out"
        err_path = log_dir / f"{solver}-{op}-{w}.err"
        if not binary_present:
            for ops in ops_list:
                results[(op, w, ops)] = "unverified"
            unverified_reasons["absent"] = unverified_reasons.get("absent", 0) + len(ops_list)
            continue
        code = _run_solver(binary, spec["flags"], script_path, out_path,
                           err_path)
        answers = []
        err = ""
        if code == 0:
            for line in out_path.read_text().splitlines():
                line = line.strip()
                if line in ("sat", "unsat", "unknown"):
                    answers.append(line)
                elif line.startswith("(error"):
                    err = line
                    break
        if len(answers) != len(ops_list) or err or code not in (0, 137, -9):
            reason = "timeout" if code in (137, -9) else ("error" if err else "malformed-output")
            for ops in ops_list:
                results[(op, w, ops)] = "unverified"
            unverified_reasons[reason] = unverified_reasons.get(reason, 0) + len(ops_list)
            continue
        for ops, ans in zip(ops_list, answers):
            results[(op, w, ops)] = {"sat": "ok", "unsat": "disagree"}.get(ans, "unverified")
            if ans == "unknown":
                unverified_reasons["unknown"] = unverified_reasons.get("unknown", 0) + 1
    for r in rows:
        op, w, ops, _exp, c5, z3 = r
        new = results[(op, w, ops)]
        if solver == "cvc5" and c5 and c5 != new:
            stats["changed"] += 1
        if solver == "z3" and z3 and z3 != new:
            stats["changed"] += 1
        if new == "ok":
            stats["ok"] += 1
        elif new == "disagree":
            stats["disagree"] += 1
            disagree_rows.append((op, w, ops))
        else:
            stats["unverified"] += 1
    versions[solver] = solver_version(binary, spec["version_args"]) or "unconfirmed"
    versions[f"{solver}_sha256"] = binary_sha256(binary)
    lines = []
    header_done = False
    for line in fixture_text.splitlines():
        if line.startswith("# "):
            key = line[2:].split(": ", 1)[0]
            if key == f"{solver}_version":
                lines.append(f"# {key}: {versions[solver]}")
            elif key == f"{solver}_sha256":
                lines.append(f"# {key}: {versions[key]}")
            else:
                lines.append(line)
        elif not header_done:
            header_done = True
            lines.append(line)
        else:
            fields = line.split("\t")
            fields[col_index] = results[(fields[0], int(fields[1]),
                                         tuple(int(x) for x in fields[2].split(",")))]
            lines.append("\t".join(fields))
    return "\n".join(lines) + "\n", stats, disagree_rows, unverified_reasons


def confirm(fixture_path, solvers, log_dir, binaries):
    fixture_path = Path(fixture_path)
    text = fixture_path.read_text()
    _, rows = parse_fixture(text)
    versions = {}
    all_disagree = []
    exit_code = 0
    for solver in solvers:
        text, stats, disagree_rows, reasons = confirm_solver(
            solver, rows, text, versions, log_dir, binaries.get(solver))
        print(f"{solver}: ok={stats['ok']} disagree={stats['disagree']} "
              f"unverified={stats['unverified']} version={versions[solver]}")
        for row in disagree_rows:
            op, w, ops = row
            print(f"  DISAGREE {solver}: {op} w={w} ops={ops}")
        for reason, n in sorted(reasons.items()):
            print(f"  unverified[{reason}]: {n}")
        if stats["changed"]:
            print(f"  NOTE: {stats['changed']} row(s) differ from the "
                  f"previously recorded column value")
        if stats["disagree"] or stats["unverified"]:
            exit_code = 1
        all_disagree.extend((solver, r) for r in disagree_rows)
    fixture_path.write_text(text)
    return exit_code, all_disagree


# -------------------------------------------------------------------- check

def check(fixture_path):
    """Offline: recompute every expected value; compare with the fixture."""
    fixture_path = Path(fixture_path)
    text = fixture_path.read_text()
    header, rows = parse_fixture(text)  # raises FixtureError on malformed
    problems = []
    for op, w, ops, exp_text, _c5, _z3 in rows:
        kind, value = evaluate(op, w, ops)
        want = expected_text(kind, value)
        if exp_text != want:
            problems.append(f"{op} w={w} ops={ops}: expected {want}, "
                            f"fixture {exp_text}")
    if "tool_sha256" in header and header["tool_sha256"] != tool_sha256():
        problems.append("tool_sha256 header does not match the current tool")
    return problems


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
        generate(args.fixture, meta)
        print(f"wrote {args.fixture} ({row_count()} rows)")
        return 0
    if args.mode == "check":
        try:
            problems = check(args.fixture)
        except FixtureError as error:
            print(f"malformed: {error}")
            return 1
        if problems:
            for p in problems:
                print(f"mismatch: {p}")
            return 1
        print(f"ok: {row_count()} rows recomputed and matched")
        return 0
    solvers = ["cvc5", "z3"] if args.solvers == "both" \
        else [s for s in args.solvers.split(",") if s]
    if any(s not in SOLVERS for s in solvers):
        print("unknown solver in --solvers")
        return 2
    log_dir = args.log_dir or tempfile.mkdtemp(prefix="bvref-")
    binaries = {s: resolve_binary(s, vars(args)) for s in SOLVERS}
    try:
        exit_code, _disagree = confirm(args.fixture, solvers, log_dir, binaries)
    except FixtureError as error:
        print(f"malformed: {error}")
        return 1
    print(f"log dir: {log_dir}")
    return exit_code


if __name__ == "__main__":
    sys.exit(main())
