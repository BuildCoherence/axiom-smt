#!/usr/bin/env python3
"""Wide bit-vector reference vectors.

Boundary plus seeded expected answers for the bounded bit-vector signature at
widths 1, 2, 8, 63, 64, 65, 128, 257, computed by an independent integer
evaluator and confirmed by two reference SMT solvers through ground QF_BV
queries. The widths include one bit and several above the small inline path
(63, 64, 65, 128, 257), so both evaluation paths are exercised against
independent references.

Columns (tab-separated): operator width operands expected cvc5 z3. operands is
unsigned decimal, one value for the unary operators, two for the binary
operators, and "word,index" for bvselect. expected is unsigned decimal for the
word-producing operators and true / false for the rest. cvc5 and z3 are ok,
disagree, unverified, or empty (not yet confirmed).

Commands: python3 tools/bench/bv_wide_vectors.py {generate|confirm|check}
"""
import argparse
import hashlib
import os
import random
import re
import subprocess
import sys
import tempfile
import zlib
from pathlib import Path

HERE = Path(__file__).resolve().parent
DEFAULT_FIXTURE = HERE.parent.parent / "crates/axiom-smt/tests" / "fixtures" / "bv" / "wide-vectors.tsv"

WIDTHS = (1, 2, 8, 63, 64, 65, 128, 257)
SEED = 45327
SEEDED = 200

WORD_OPS = ("bvneg", "bvadd", "bvsub", "bvmul")
BOOL_OPS = (
    "bvnego", "bvuaddo", "bvsaddo", "bvusubo", "bvssubo", "bvumulo", "bvsmulo",
    "bvsdivo", "bvult", "bvule", "bvugt", "bvuge", "bvslt", "bvsle", "bvsgt",
    "bvsge", "bvequal", "bvdistinct",
)
SELECT_OPS = ("bvselect",)
OPERATORS = WORD_OPS + BOOL_OPS + SELECT_OPS
UNARY_OPS = ("bvneg", "bvnego")

COLUMNS = ("operator", "width", "operands", "expected", "cvc5", "z3")
SOLVER_COLUMN_VALUES = {"", "ok", "disagree", "unverified"}
UNSIGNED = re.compile(r"^[0-9]+$")

SEMANTICS_NOTE = (
    "SMT-LIB two's complement; unsigned 0..2^w-1; signed by the top bit; "
    "modular add/sub/mul/neg; overflow predicates true exactly when the exact "
    "result does not fit; bvsdivo true iff the first operand is the minimum "
    "signed value and the second is -1 (a zero divisor is false); bvselect is "
    "the bit at index, 0 the least significant"
)
EXPANSIONS_NOTE = (
    "per operator and width: boundary operands (0, 1, all ones, the min and "
    "max signed value, the values around 2^(w/2)) in all pairs for binary "
    "operators, plus a seeded sample of operand pairs; bvselect uses those "
    "words at index 0, the middle, and w-1"
)

SOLVERS = {
    "cvc5": {
        "env": "AXIOM_BENCH_CVC5",
        "flags": ["-L", "smt2.6", "--incremental", "--no-type-checking",
                  "--no-interactive"],
        "version_args": ["--version"],
    },
    "z3": {
        "env": "AXIOM_BENCH_Z3",
        "flags": [],
        "version_args": ["--version"],
    },
}
SOLVER_TIMEOUT_SECONDS = 180
SOLVER_VMEM_KIB = 16000000


def digest_file(path):
    digest = hashlib.sha256()
    with open(path, "rb") as handle:
        for chunk in iter(lambda: handle.read(1 << 20), b""):
            digest.update(chunk)
    return digest.hexdigest()


def tool_sha256():
    return digest_file(HERE / "bv_wide_vectors.py")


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
    """Expected answer as (kind, value); kind is 'bv', 'bool', or 'select'."""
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
    if op == "bvselect":
        return "select", (a >> b) & 1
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
    if op == "bvult":
        return "bool", a < b
    if op == "bvule":
        return "bool", a <= b
    if op == "bvugt":
        return "bool", a > b
    if op == "bvuge":
        return "bool", a >= b
    if op == "bvslt":
        return "bool", _signed(a, w) < _signed(b, w)
    if op == "bvsle":
        return "bool", _signed(a, w) <= _signed(b, w)
    if op == "bvsgt":
        return "bool", _signed(a, w) > _signed(b, w)
    if op == "bvsge":
        return "bool", _signed(a, w) >= _signed(b, w)
    if op == "bvequal":
        return "bool", a == b
    if op == "bvdistinct":
        return "bool", a != b
    raise ValueError(f"unknown operator {op}")


def expected_text(kind, value):
    if kind == "bv":
        return str(value)
    return "true" if value else "false"


# ------------------------------------------------------------- enumeration

def boundary_values(w):
    """The named boundary words for a width: the endpoints, the signed
    extremes, and the values around 2^(w/2)."""
    values = {0, 1, (1 << w) - 1, 1 << (w - 1), (1 << (w - 1)) - 1}
    half = 1 << (w // 2)
    for delta in (-1, 0, 1):
        candidate = half + delta
        if 0 <= candidate < (1 << w):
            values.add(candidate)
    return sorted(v for v in values if 0 <= v < (1 << w))


def _seed_stream(op, w, salt):
    return random.Random(SEED ^ zlib.crc32(f"{op}:{w}:{salt}".encode("utf-8")))


def seeded_pairs(op, w, count):
    stream = _seed_stream(op, w, "pair")
    for _ in range(count):
        yield stream.randrange(1 << w), stream.randrange(1 << w)


def seeded_single(op, w, count):
    stream = _seed_stream(op, w, "single")
    for _ in range(count):
        yield stream.randrange(1 << w)


def _rows_for(op, w):
    bounds = boundary_values(w)
    if op == "bvselect":
        indices = sorted({0, w // 2, w - 1})
        for word in bounds:
            for index in indices:
                yield (word, index)
        for word in seeded_single(op, w, SEEDED):
            for index in indices:
                yield (word, index)
        return
    if op in UNARY_OPS:
        for value in bounds:
            yield (value,)
        for value in seeded_single(op, w, SEEDED):
            yield (value,)
        return
    for a in bounds:
        for b in bounds:
            yield (a, b)
    for a, b in seeded_pairs(op, w, SEEDED):
        yield (a, b)


def all_rows():
    """Deterministic deduplicated (op, w, ops) enumeration."""
    seen = set()
    for op in OPERATORS:
        for w in WIDTHS:
            for ops in _rows_for(op, w):
                if (op, w, ops) not in seen:
                    seen.add((op, w, ops))
                    yield op, w, ops


def row_count():
    return sum(1 for _ in all_rows())


def _bv_const(v, w):
    return f"(_ bv{v} {w})"


def term(op, w, ops):
    a = ops[0]
    if op in UNARY_OPS:
        return f"({op} {_bv_const(a, w)})"
    b = ops[1]
    if op == "bvselect":
        word, index = a, b
        return f"((_ extract {index} {index}) {_bv_const(word, w)})"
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
    if kind == "select":
        return f"(= {t} {_bv_const(1 if expected == 'true' else 0, 1)})"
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
            ("format", "bv-wide-vectors v1"),
            ("widths", " ".join(str(w) for w in WIDTHS)),
            ("operators", " ".join(OPERATORS)),
            ("rows", str(row_count())),
            ("columns", " ".join(COLUMNS)),
            ("seed", str(SEED)),
            ("seeded_per_op_width", str(SEEDED)),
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
    """Parse header + rows; reject malformed content. Returns (header, rows)."""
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
            raise FixtureError(
                f"line {lineno + 1}: expected {len(COLUMNS)} fields, "
                f"found {len(fields)}")
        op, w_text, ops_text, exp_text, c5, z3 = fields
        if op not in OPERATORS:
            raise FixtureError(f"line {lineno + 1}: unknown operator {op!r}")
        if not UNSIGNED.match(w_text) or int(w_text) not in WIDTHS:
            raise FixtureError(f"line {lineno + 1}: bad width {w_text!r}")
        w = int(w_text)
        parts = ops_text.split(",")
        if any(not UNSIGNED.match(p) for p in parts):
            raise FixtureError(f"line {lineno + 1}: bad operands {ops_text!r}")
        values = [int(p) for p in parts]
        if op == "bvselect":
            if len(values) != 2 or values[0] >= (1 << w) or values[1] >= w:
                raise FixtureError(
                    f"line {lineno + 1}: bad select operands {ops_text!r}")
            ops = tuple(values)
            kind = "select"
        elif op in UNARY_OPS:
            if len(values) != 1 or values[0] >= (1 << w):
                raise FixtureError(
                    f"line {lineno + 1}: bad unary operand {ops_text!r}")
            ops = (values[0],)
            kind = "bv" if op in WORD_OPS else "bool"
        else:
            if len(values) != 2 or any(v >= (1 << w) for v in values):
                raise FixtureError(
                    f"line {lineno + 1}: bad binary operands {ops_text!r}")
            ops = tuple(values)
            kind = "bv" if op in WORD_OPS else "bool"
        if kind == "bool" or kind == "select":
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
    if [(r[0], r[1], r[2]) for r in rows] != list(all_rows()):
        raise FixtureError("rows are not in deterministic order or incomplete")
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
            unverified_reasons["absent"] = (
                unverified_reasons.get("absent", 0) + len(ops_list))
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
            reason = ("timeout" if code in (137, -9)
                      else ("error" if err else "malformed-output"))
            for ops in ops_list:
                results[(op, w, ops)] = "unverified"
            unverified_reasons[reason] = (
                unverified_reasons.get(reason, 0) + len(ops_list))
            continue
        for ops, ans in zip(ops_list, answers):
            results[(op, w, ops)] = {"sat": "ok", "unsat": "disagree"}.get(
                ans, "unverified")
            if ans == "unknown":
                unverified_reasons["unknown"] = (
                    unverified_reasons.get("unknown", 0) + 1)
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
            problems.append(
                f"{op} w={w} ops={ops}: expected {want}, fixture {exp_text}")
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
    log_dir = args.log_dir or tempfile.mkdtemp(prefix="bvwide-")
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
