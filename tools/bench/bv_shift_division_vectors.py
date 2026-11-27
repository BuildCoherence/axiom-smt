#!/usr/bin/env python3
"""Reference vectors for the shift and division bit-vector operators.

Independent integer evaluator for the eight SMT-LIB FixedSizeBitVectors
operators bvshl, bvlshr, bvashr, bvudiv, bvurem, bvsdiv, bvsrem, bvsmod,
plus confirmation by the two reference SMT solvers (cvc5 and Z3) through
ground QF_BV queries.

Rows: exhaustive at widths 1..4 (every operand pair of every operator,
8 x 340 = 2720 rows), then the conventions at real widths 5 7 8 12 16 24
32 33 64 65 100: per operator the 12 x 12 boundary pairs (values 0, 1, 2,
3, w-1, w, w+1, 2^(w-1)-1, 2^(w-1), 2^(w-1)+1, 2^w-2, 2^w-1; they contain
the zero divisor, the smallest signed value against minus one, and shift
amounts just below, at and above the width) plus 40 seeded pairs, 16192
rows.

Semantics (SMT-LIB QF_BV; values are unsigned 0..2^w-1, "negative" means
the top bit is set, neg(x) is 2^w - x modulo 2^w):
  bvshl a b   a * 2^b modulo 2^w when b < w, else 0
  bvlshr a b  floor(a / 2^b) when b < w, else 0
  bvashr a b  the signed value of a shifted right with sign fill; when
              b >= w it is 0 for a non-negative a and all ones for a
              negative a
  bvudiv a b  floor(a / b) when b is not 0, else ALL ONES
  bvurem a b  a modulo b when b is not 0, else a
  bvsdiv      the four sign cases over bvudiv: (a, b non-negative)
              bvudiv(a, b); (a negative only) neg(bvudiv(neg a, b));
              (b negative only) neg(bvudiv(a, neg b)); (both negative)
              bvudiv(neg a, neg b). So by zero: all ones for a
              non-negative a, 1 for a negative a; the smallest signed
              value divided by minus one is itself
  bvsrem      the four sign cases over bvurem, the sign of the result
              follows the DIVIDEND: (a, b non-negative) bvurem(a, b);
              (a negative only) neg(bvurem(neg a, b)); (b negative
              only) bvurem(a, neg b); (both negative) neg(bvurem(neg a,
              neg b)). So bvsrem a 0 = a
  bvsmod      u = bvurem(|a|, |b|); u = 0 gives 0; else the sign of the
              result follows the DIVISOR: (a, b non-negative) u;
              (a negative only) neg(u) + b; (b negative only) u + b;
              (both negative) neg(u); all modulo 2^w. So bvsmod a 0 = a

Fixture: one row per (operator, width, operands), deterministic order:
operators in canonical order, widths ascending, within a width the
exhaustive pairs (widths 1..4), then the boundary pairs, then the seeded
pairs. Operands and results are unsigned decimal integers.

Modes:
  generate  write the fixture from the evaluator alone (solver columns
            empty)
  confirm   run the reference solvers and fill or verify their columns
  check     offline: recompute every expected value and compare with the
            fixture, rejecting malformed, missing, duplicated, reordered
            or wrong rows
"""
import argparse
import hashlib
import os
import random
import re
import shlex
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
DEFAULT_FIXTURE = HERE.parent.parent / "crates/axiom-smt/tests" / "fixtures" / "bv" / "shift-division-vectors.tsv"

OPERATORS = ("bvshl", "bvlshr", "bvashr",
             "bvudiv", "bvurem", "bvsdiv", "bvsrem", "bvsmod")
EXHAUSTIVE_WIDTHS = (1, 2, 3, 4)
REAL_WIDTHS = (5, 7, 8, 12, 16, 24, 32, 33, 64, 65, 100)
WIDTHS = EXHAUSTIVE_WIDTHS + REAL_WIDTHS
SEEDS_PER_OP_WIDTH = 40
EXHAUSTIVE_ROW_COUNT = 2720
REAL_ROW_COUNT = 16192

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
RUN_TIMEOUT_SECONDS = 120
VMEM_KIB = 16000000

SOLVER_COLUMN_VALUES = {"", "ok", "disagree", "unverified"}
COLUMNS = ("operator", "width", "operands", "expected", "cvc5", "z3")
HEADER_KEYS = (
    "format", "widths", "operators", "rows", "columns",
    "tool_sha256",
    "cvc5_sha256", "cvc5_flags", "cvc5_version",
    "z3_sha256", "z3_flags", "z3_version",
    "row_mix", "semantics",
)
ROW_MIX_NOTE = (
    "exhaustive: widths 1 2 3 4, all operand pairs, 2720 rows; real widths "
    "5 7 8 12 16 24 32 33 64 65 100: per operator 144 boundary pairs "
    "(12 values: 0 1 2 3 w-1 w w+1 2^(w-1)-1 2^(w-1) 2^(w-1)+1 2^w-2 2^w-1) "
    "and 40 seeded pairs, 16192 rows")
SEMANTICS_NOTE = (
    "SMT-LIB QF_BV; unsigned 0..2^w-1, signed by the top bit; bvudiv by "
    "zero is all ones, bvurem by zero is the dividend; bvsdiv and bvsrem "
    "by the four sign cases over bvudiv and bvurem (bvsdiv by zero: all "
    "ones for a non-negative a, 1 for a negative a; bvsrem by zero is a); "
    "bvsmod by the magnitude remainder with the sign of the divisor (by "
    "zero is a); bvshl and bvlshr by >= w are 0, bvashr by >= w is 0 for a "
    "non-negative a and all ones for a negative a; evaluator is evaluate() "
    "in tools/bench/bv_shift_division_vectors.py")

UNSIGNED = re.compile(r"(?:0|[1-9][0-9]*)\Z")


def digest_file(path):
    sha = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            sha.update(chunk)
    return sha.hexdigest()


def tool_sha256():
    return digest_file(HERE / "bv_shift_division_vectors.py")


def _env_or(arg, env):
    return arg or os.environ.get(env)


def resolve_binary(solver, cli):
    """Solver binary from the CLI argument or the bench environment variable."""
    path = cli.get(solver) or os.environ.get(SOLVERS[solver]["env"])
    if not path:
        return None
    path = Path(path)
    if not (path.is_file() and os.access(path, os.X_OK)):
        return None
    return path


def resolve_runner(arg):
    return _env_or(arg, "AXIOM_SMT_RUNNER")


def resolve_cpu(arg):
    return _env_or(arg, "AXIOM_CPU_SET")


def binary_sha256(binary):
    return digest_file(binary) if binary is not None else "unconfirmed"


# ---------------------------------------------------------------- evaluator

def _signed(x, w):
    half = 1 << (w - 1)
    return x - (1 << w) if x >= half else x


def _neg(x, w):
    return (-x) % (1 << w)


def _bvudiv(a, b, w):
    return (1 << w) - 1 if b == 0 else a // b


def _bvurem(a, b):
    return a if b == 0 else a % b


def _bvsdiv(a, b, w):
    sa, sb = _signed(a, w), _signed(b, w)
    if sa >= 0 and sb >= 0:
        return _bvudiv(a, b, w)
    if sa < 0 and sb >= 0:
        return _neg(_bvudiv(_neg(a, w), b, w), w)
    if sa >= 0 and sb < 0:
        return _neg(_bvudiv(a, _neg(b, w), w), w)
    return _bvudiv(_neg(a, w), _neg(b, w), w)


def _bvsrem(a, b, w):
    sa, sb = _signed(a, w), _signed(b, w)
    if sa >= 0 and sb >= 0:
        return _bvurem(a, b)
    if sa < 0 and sb >= 0:
        return _neg(_bvurem(_neg(a, w), b), w)
    if sa >= 0 and sb < 0:
        return _bvurem(a, _neg(b, w))
    return _neg(_bvurem(_neg(a, w), _neg(b, w)), w)


def _bvsmod(a, b, w):
    modulus = 1 << w
    sa, sb = _signed(a, w), _signed(b, w)
    abs_a = a if sa >= 0 else _neg(a, w)
    abs_b = b if sb >= 0 else _neg(b, w)
    u = _bvurem(abs_a, abs_b)
    if u == 0:
        return 0
    if sa >= 0 and sb >= 0:
        return u
    if sa < 0 and sb >= 0:
        return (_neg(u, w) + b) % modulus
    if sa >= 0 and sb < 0:
        return (u + b) % modulus
    return _neg(u, w)


def evaluate(op, w, ops):
    """Expected answer as (kind, value); kind is 'bv'."""
    a, b = ops
    modulus = 1 << w
    if op == "bvshl":
        return "bv", 0 if b >= w else (a * (1 << b)) % modulus
    if op == "bvlshr":
        return "bv", 0 if b >= w else a >> b
    if op == "bvashr":
        signed_a = _signed(a, w)
        if b >= w:
            return "bv", modulus - 1 if signed_a < 0 else 0
        return "bv", (signed_a >> b) % modulus
    if op == "bvudiv":
        return "bv", _bvudiv(a, b, w)
    if op == "bvurem":
        return "bv", _bvurem(a, b)
    if op == "bvsdiv":
        return "bv", _bvsdiv(a, b, w)
    if op == "bvsrem":
        return "bv", _bvsrem(a, b, w)
    if op == "bvsmod":
        return "bv", _bvsmod(a, b, w)
    raise ValueError(f"unknown operator {op}")


def expected_text(kind, value):
    return ("true" if value else "false") if kind == "bool" else str(value)


# ------------------------------------------------------------- enumeration

def boundary_values(w):
    """The 12 boundary values of a real width, ascending, deduplicated."""
    half = 1 << (w - 1)
    top = 1 << w
    values = (0, 1, 2, 3, w - 1, w, w + 1,
              half - 1, half, half + 1, top - 2, top - 1)
    return tuple(sorted(set(values)))


def seeded_pairs(op, w):
    """40 deterministic pseudo-random pairs, ascending, excluding the
    boundary pairs; seed is the string '<op>:<w>'."""
    modulus = 1 << w
    boundary = boundary_values(w)
    excluded = {(x, y) for x in boundary for y in boundary}
    rng = random.Random(f"{op}:{w}")
    pairs = set()
    while len(pairs) < SEEDS_PER_OP_WIDTH:
        pair = (rng.randrange(modulus), rng.randrange(modulus))
        if pair not in excluded:
            pairs.add(pair)
    return tuple(sorted(pairs))


def all_rows():
    """Deterministic (op, w, ops) enumeration: operators, widths ascending,
    within a width the exhaustive (widths 1..4), boundary and seeded
    pairs."""
    for op in OPERATORS:
        for w in WIDTHS:
            modulus = 1 << w
            if w in EXHAUSTIVE_WIDTHS:
                for a in range(modulus):
                    for b in range(modulus):
                        yield op, w, (a, b)
            else:
                boundary = boundary_values(w)
                for a in boundary:
                    for b in boundary:
                        yield op, w, (a, b)
                for ops in seeded_pairs(op, w):
                    yield op, w, ops


def row_count():
    return EXHAUSTIVE_ROW_COUNT + REAL_ROW_COUNT


def _bv_const(v, w):
    return f"(_ bv{v} {w})"


def term(op, w, ops):
    return f"({op} {_bv_const(ops[0], w)} {_bv_const(ops[1], w)})"


def assertion(op, w, ops, expected):
    return f"(= {term(op, w, ops)} {_bv_const(int(expected), w)})"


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
            ("format", "bv-shift-division-vectors v1"),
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
            ("row_mix", ROW_MIX_NOTE),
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
    width_set = frozenset(WIDTHS)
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
        if not UNSIGNED.match(w_text) or int(w_text) not in width_set:
            raise FixtureError(f"line {lineno + 1}: bad width {w_text!r}")
        w = int(w_text)
        parts = ops_text.split(",")
        if len(parts) != 2 or any(not UNSIGNED.match(p) for p in parts):
            raise FixtureError(f"line {lineno + 1}: bad operands {ops_text!r}")
        ops = tuple(int(p) for p in parts)
        if any(v >= (1 << w) for v in ops):
            raise FixtureError(f"line {lineno + 1}: operand out of width range")
        modulus = 1 << w
        if not UNSIGNED.match(exp_text) or int(exp_text) >= modulus:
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

def _solver_argv(binary, flags, script_path, runner, cpu_set):
    inner = ("ulimit -v %d; exec %s %s %s"
             % (VMEM_KIB, shlex.quote(str(binary)),
                " ".join(flags), shlex.quote(str(script_path))))
    argv = []
    if cpu_set:
        argv += ["taskset", "-c", cpu_set]
    argv += ["timeout", "-s", "KILL", str(RUN_TIMEOUT_SECONDS)]
    if runner:
        argv += [runner]
    argv += ["bash", "-c", inner]
    return argv


def _run_solver(binary, flags, script_path, out_path, err_path,
                runner, cpu_set):
    argv = _solver_argv(binary, flags, script_path, runner, cpu_set)
    with open(out_path, "wb") as out, open(err_path, "wb") as err:
        proc = subprocess.run(argv, stdout=out, stderr=err,
                              stdin=subprocess.DEVNULL)
    return proc.returncode


def solver_version(binary, version_args, runner, cpu_set):
    if binary is None:
        return None
    inner = ("ulimit -v %d; exec %s %s"
             % (VMEM_KIB, shlex.quote(str(binary)), " ".join(version_args)))
    argv = []
    if cpu_set:
        argv += ["taskset", "-c", cpu_set]
    argv += ["timeout", "-s", "KILL", str(RUN_TIMEOUT_SECONDS)]
    if runner:
        argv += [runner]
    argv += ["bash", "-c", inner]
    proc = subprocess.run(argv, stdout=subprocess.PIPE,
                          stderr=subprocess.DEVNULL,
                          stdin=subprocess.DEVNULL)
    out = proc.stdout.decode("utf-8", "replace").strip()
    return out.splitlines()[0] if out else None


def confirm_solver(solver, rows, fixture_text, versions, log_dir, binary,
                   runner, cpu_set):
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
                           err_path, runner, cpu_set)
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
    versions[solver] = solver_version(binary, spec["version_args"], runner, cpu_set) or "unconfirmed"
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


def confirm(fixture_path, solvers, log_dir, binaries, runner, cpu_set):
    fixture_path = Path(fixture_path)
    text = fixture_path.read_text()
    _, rows = parse_fixture(text)
    versions = {}
    all_disagree = []
    exit_code = 0
    for solver in solvers:
        text, stats, disagree_rows, reasons = confirm_solver(
            solver, rows, text, versions, log_dir, binaries.get(solver),
            runner, cpu_set)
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
    p = sub.add_parser("generate")
    p.add_argument("--fixture", default=str(DEFAULT_FIXTURE))
    p.add_argument("--cvc5", default=None,
                   help="cvc5 binary path (default: $AXIOM_BENCH_CVC5)")
    p.add_argument("--z3", default=None,
                   help="Z3 binary path (default: $AXIOM_BENCH_Z3)")
    p = sub.add_parser("check")
    p.add_argument("--fixture", default=str(DEFAULT_FIXTURE))
    p = sub.add_parser("confirm")
    p.add_argument("--fixture", default=str(DEFAULT_FIXTURE))
    p.add_argument("--cvc5", default=None,
                   help="cvc5 binary path (default: $AXIOM_BENCH_CVC5)")
    p.add_argument("--z3", default=None,
                   help="Z3 binary path (default: $AXIOM_BENCH_Z3)")
    p.add_argument("--solvers", default="cvc5,z3",
                   help="comma list: cvc5,z3,both")
    p.add_argument("--log-dir", default=None,
                   help="directory for solver scripts and outputs "
                        "(default: a fresh temp dir)")
    p.add_argument("--runner", default=None,
                   help="run wrapper (default: $AXIOM_SMT_RUNNER)")
    p.add_argument("--cpu-set", default=None,
                   help="taskset CPU set (default: $AXIOM_CPU_SET)")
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
    log_dir = args.log_dir or tempfile.mkdtemp(prefix="bvref2-")
    runner = resolve_runner(args.runner)
    cpu_set = resolve_cpu(args.cpu_set)
    binaries = {s: resolve_binary(s, vars(args)) for s in SOLVERS}
    try:
        exit_code, _disagree = confirm(args.fixture, solvers, log_dir,
                                       binaries, runner, cpu_set)
    except FixtureError as error:
        print(f"malformed: {error}")
        return 1
    print(f"log dir: {log_dir}")
    return exit_code


if __name__ == "__main__":
    sys.exit(main())
