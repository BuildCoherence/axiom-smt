#!/usr/bin/env python3
"""Bounded bit-vector shape and bitwise reference vectors.

Exhaustive expected answers for the bit-vector shape and bitwise signature:
widths 1..4 over every operand pair and every admitted parameter, plus seeded
wide rows at host-word edge widths (31..1024). Expected answers come from
plain Python integers, confirmed by cvc5 and Z3 through ground QF_BV queries.
"""
import argparse
import hashlib
import re
import sys
import tempfile
from collections import Counter
from pathlib import Path

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(500_000)

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from bv_reference_vectors import (  # noqa: E402
    SOLVERS,
    FixtureError,
    _run_solver,
    binary_sha256,
    digest_file,
    resolve_binary,
    solver_version,
)

DEFAULT_FIXTURE = HERE.parent.parent / "crates/axiom-smt/tests" / "fixtures" / "bv" / "shape-vectors.tsv"

WIDTHS_SMALL = (1, 2, 3, 4)
WIDTHS_WIDE = (31, 32, 33, 63, 64, 65, 257, 1024)
WIDTHS = WIDTHS_SMALL + WIDTHS_WIDE
UNARY_OPS = ("bvnot",)
BINARY_OPS = ("bvand", "bvor", "bvxor", "bvnand", "bvnor", "bvxnor", "bvcomp")
PARAM_OPS = ("extract", "repeat", "zext", "sext", "rotl", "rotr")
# The widest result a wide repeat row may name; bounds the fixture size.
MAX_REPEAT_RESULT = 4300
OPERATORS = ("concat",) + UNARY_OPS + BINARY_OPS + PARAM_OPS

COLUMNS = ("operator", "width", "params", "operands", "expected", "cvc5", "z3")
SOLVER_COLUMN_VALUES = {"", "ok", "disagree", "unverified"}
HEADER_KEYS = (
    "format", "widths", "operators", "rows", "columns",
    "tool_sha256",
    "cvc5_sha256", "cvc5_flags", "cvc5_version",
    "z3_sha256", "z3_flags", "z3_version",
    "expansions", "semantics",
)
EXPANSIONS_NOTE = "none; every operator is a standard QF_BV symbol"
SEMANTICS_NOTE = (
    "SMT-LIB two's complement; unsigned 0..2^w-1; bit 0 is the least "
    "significant bit; concat puts its second argument in the low part; "
    "extract i j returns bits j..i; rotations by n modulo the width; "
    "evaluator is evaluate() in tools/bench/bv_shape_vectors.py")

UNSIGNED = re.compile(r"(?:0|[1-9][0-9]*)\Z")


def tool_sha256():
    return digest_file(HERE / "bv_shape_vectors.py")


def _seed(op, w, params, slot):
    """A deterministic w-bit value, distinct per row and operand slot."""
    key = f"{op}:{w}:{','.join(str(p) for p in params)}:{slot}"
    seed = int.from_bytes(hashlib.sha256(key.encode()).digest()[:8], "big")
    value = 0
    for i in range(w):
        seed = (seed + 0x9E3779B97F4A7C15) & 0xFFFFFFFFFFFFFFFF
        z = seed
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & 0xFFFFFFFFFFFFFFFF
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & 0xFFFFFFFFFFFFFFFF
        z = z ^ (z >> 31)
        if (z >> 63) & 1:
            value |= 1 << i
    return value


def seeded_ops(op, w, params):
    if op in BINARY_OPS:
        return (_seed(op, w, params, 0), _seed(op, w, params, 1))
    return (_seed(op, w, params, 0),)


def seeded_concat(m, n, w):
    return (
        _seed("concat", w, (n,), 0) & ((1 << m) - 1),
        _seed("concat", w, (n,), 1) & ((1 << n) - 1),
    )


# ---------------------------------------------------------------- evaluator

def evaluate(op, w, params, ops):
    """Expected answer as (value, result width); every result is a word, and
    the one-bit result of bvcomp is 1 or 0."""
    a = ops[0]
    mask = (1 << w) - 1
    if op in UNARY_OPS:
        return (~a) & mask, w
    if op in BINARY_OPS:
        b = ops[1]
        if op == "bvcomp":
            return 1 if a == b else 0, 1
        result = {
            "bvand": a & b,
            "bvor": a | b,
            "bvxor": a ^ b,
            "bvnand": (a & b) ^ mask,
            "bvnor": (a | b) ^ mask,
            "bvxnor": (a ^ b) ^ mask,
        }[op]
        return result, w
    if op == "concat":
        n = params[0]
        return (a << n) | ops[1], w + n
    if op == "extract":
        i, j = params
        return (a >> j) & ((1 << (i - j + 1)) - 1), i - j + 1
    if op == "repeat":
        n = params[0]
        return sum(a << (k * w) for k in range(n)), n * w
    if op == "zext":
        return a, w + params[0]
    if op == "sext":
        n = params[0]
        top = (a >> (w - 1)) & 1
        return a + top * ((1 << (w + n)) - (1 << w)), w + n
    if op in ("rotl", "rotr"):
        n = params[0] % w
        if op == "rotl":
            return ((a << n) | (a >> (w - n))) & mask, w
        return ((a >> n) | (a << (w - n))) & mask, w


# ------------------------------------------------------------- enumeration

def all_rows():
    """Deterministic (op, w, params, ops) enumeration."""
    for op in UNARY_OPS:
        for w in WIDTHS_SMALL:
            for a in range(1 << w):
                yield op, w, (), (a,)
    for op in BINARY_OPS:
        for w in WIDTHS_SMALL:
            for a in range(1 << w):
                for b in range(1 << w):
                    yield op, w, (), (a, b)
    for m in WIDTHS_SMALL:
        for n in WIDTHS_SMALL:
            for a in range(1 << m):
                for b in range(1 << n):
                    yield "concat", m, (n,), (a, b)
    for m in WIDTHS_SMALL:
        for i in range(m - 1, -1, -1):
            for j in range(i, -1, -1):
                for a in range(1 << m):
                    yield "extract", m, (i, j), (a,)
    for m in WIDTHS_SMALL:
        for n in range(1, m + 2):
            for a in range(1 << m):
                yield "repeat", m, (n,), (a,)
    for op in PARAM_OPS:
        if op in ("extract", "repeat"):
            continue
        for m in WIDTHS_SMALL:
            for n in range(0, m + 2):
                for a in range(1 << m):
                    yield op, m, (n,), (a,)
    for w in WIDTHS_WIDE:
        for op in UNARY_OPS + BINARY_OPS:
            yield op, w, (), seeded_ops(op, w, ())
        for (m, n) in ((w, 1), (1, w), (w, w)):
            yield "concat", m, (n,), seeded_concat(m, n, w)
        for (i, j) in ((0, 0), (1, 0), (1, 1), (w - 1, 0), (w - 1, 1)):
            yield "extract", w, (i, j), seeded_ops("extract", w, (i, j))
        for n in (1, w - 1, w, w + 1):
            if n * w <= MAX_REPEAT_RESULT:
                yield "repeat", w, (n,), seeded_ops("repeat", w, (n,))
        for op in ("zext", "sext"):
            for n in (0, 1, w - 1, w, w + 1):
                yield op, w, (n,), seeded_ops(op, w, (n,))
        for op in ("rotl", "rotr"):
            for n in (0, 1, w - 1, w, w + 1, 2 ** 31, 2 ** 32 - 1):
                yield op, w, (n,), seeded_ops(op, w, (n,))


def row_count():
    return sum(1 for _ in all_rows())


# ------------------------------------------------------------------- terms

def _bv_const(v, w):
    return f"(_ bv{v} {w})"


def term(op, w, params, ops):
    a = ops[0]
    if op in UNARY_OPS:
        return f"(bvnot {_bv_const(a, w)})"
    if op in BINARY_OPS:
        b = ops[1]
        return f"({op} {_bv_const(a, w)} {_bv_const(b, w)})"
    if op == "concat":
        n = params[0]
        return f"(concat {_bv_const(a, w)} {_bv_const(ops[1], n)})"
    if op == "extract":
        i, j = params
        return f"((_ extract {i} {j}) {_bv_const(a, w)})"
    names = {"repeat": "repeat", "zext": "zero_extend",
             "sext": "sign_extend",
             "rotl": "rotate_left", "rotr": "rotate_right"}
    n = params[0]
    return f"((_ {names[op]} {n}) {_bv_const(a, w)})"


def assertion(op, w, params, ops):
    value, width = evaluate(op, w, params, ops)
    t = term(op, w, params, ops)
    return f"(= {t} {_bv_const(int(value), width)})"


def script_for(op, w, rows):
    lines = ["(set-logic QF_BV)"]
    for params, ops in rows:
        lines.append("(push 1)")
        lines.append(f"(assert {assertion(op, w, params, ops)})")
        lines.append("(check-sat)")
        lines.append("(pop 1)")
    lines.append("(exit)")
    return "\n".join(lines) + "\n"


# --------------------------------------------------------------- fixture IO

def header_lines(meta):
    lines = [
        f"# {k}: {v}"
        for k, v in [
            ("format", "bv-shape-vectors v1"),
            ("widths", " ".join(str(w) for w in WIDTHS_SMALL + WIDTHS_WIDE)),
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
    for op, w, params, ops in all_rows():
        value, _width = evaluate(op, w, params, ops)
        lines.append("\t".join((
            op, str(w),
            ",".join(str(p) for p in params),
            ",".join(str(v) for v in ops),
            str(value), "", "")))
    return "\n".join(lines) + "\n"


def generate(out_path, meta=None):
    out_path = Path(out_path)
    out_path.write_text(generate_text(meta or {}))
    return out_path


def _int_list(field, label):
    if field == "":
        return ()
    parts = field.split(",")
    for part in parts:
        if not UNSIGNED.match(part):
            raise FixtureError(f"{label} field {part!r} is malformed")
    return tuple(int(p) for p in parts)


def _operand_widths(op, w, params):
    if op in UNARY_OPS:
        if params:
            raise FixtureError(f"{op} takes no params, got {params}")
        return (w,)
    if op in BINARY_OPS:
        if params:
            raise FixtureError(f"{op} takes no params, got {params}")
        return (w, w)
    if op == "concat":
        if len(params) != 1 or params[0] < 1:
            raise FixtureError(f"concat params must be one width >= 1, "
                               f"got {params}")
        return (w, params[0])
    if op == "extract":
        if len(params) != 2:
            raise FixtureError(f"extract params must be (i, j), got {params}")
        i, j = params
        if not (w - 1 >= i >= j >= 0):
            raise FixtureError(f"extract range {params} is outside "
                               f"the width {w}")
        return (w,)
    if len(params) != 1 or params[0] < (1 if op == "repeat" else 0):
        raise FixtureError(f"{op} params must be one count"
                           + (" >= 1" if op == "repeat" else " >= 0")
                           + f", got {params}")
    return (w,)


def parse_fixture(text):
    """Parse header + rows; reject malformed content. Returns (header, rows)."""
    header = {}
    rows = []
    past_headers = False
    for line in text.splitlines():
        if line.startswith("# "):
            key, _, value = line[2:].partition(": ")
            header[key] = value
            continue
        if not past_headers:
            if line != "\t".join(COLUMNS):
                raise FixtureError(
                    f"column row is {line!r}, not {'\t'.join(COLUMNS)!r}")
            past_headers = True
            continue
        fields = line.split("\t")
        if len(fields) != len(COLUMNS):
            raise FixtureError(f"row has {len(fields)} fields, "
                               f"not {len(COLUMNS)}")
        op = fields[0]
        if op not in OPERATORS:
            raise FixtureError(f"unknown operator {op!r}")
        if not UNSIGNED.match(fields[1]):
            raise FixtureError(f"width field {fields[1]!r} is malformed")
        width = int(fields[1])
        if width not in WIDTHS:
            raise FixtureError(f"width {width} is not in the table's widths")
        params = _int_list(fields[2], "params")
        ops = _int_list(fields[3], "operands")
        operand_widths = _operand_widths(op, width, params)
        if len(ops) != len(operand_widths):
            raise FixtureError(f"row for {op} has {len(ops)} operand(s), "
                               f"not {len(operand_widths)}")
        for value, ow in zip(ops, operand_widths):
            if not (0 <= value < (1 << ow)):
                raise FixtureError(f"operand {value} is outside its width "
                                   f"{ow} for {op}")
        if not UNSIGNED.match(fields[4]):
            raise FixtureError(f"expected field {fields[4]!r} is malformed")
        for field in (fields[5], fields[6]):
            if field not in SOLVER_COLUMN_VALUES:
                raise FixtureError(f"solver field {field!r} is malformed")
        rows.append((op, width, params, ops, fields[4], fields[5], fields[6]))
    if not past_headers:
        raise FixtureError("no column row after the header lines")
    return header, rows


# ----------------------------------------------------------------- solvers
def confirm_solver(solver, rows, fixture_text, versions, log_dir, binary):
    """Run one solver over every row; return updated fixture text + stats."""
    spec = SOLVERS[solver]
    col_index = COLUMNS.index(solver)
    results = {}
    log_dir = Path(log_dir)
    log_dir.mkdir(parents=True, exist_ok=True)
    by_ow = {}
    for row in rows:
        by_ow.setdefault((row[0], row[1]), []).append(row)
    stats = {"ok": 0, "disagree": 0, "unverified": 0, "changed": 0}
    disagree_rows = []
    unverified_reasons = {}
    binary_present = binary is not None
    for (op, w), group in by_ow.items():
        keys = [(r[2], r[3]) for r in group]
        script = script_for(op, w, keys)
        script_path = log_dir / f"{solver}-{op}-{w}.smt2"
        script_path.write_text(script)
        out_path = log_dir / f"{solver}-{op}-{w}.out"
        err_path = log_dir / f"{solver}-{op}-{w}.err"
        if not binary_present:
            for key in keys:
                results[(op, w, key[0], key[1])] = "unverified"
            unverified_reasons["absent"] = unverified_reasons.get(
                "absent", 0) + len(keys)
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
        if len(answers) != len(keys) or err or code not in (0, 137, -9):
            reason = ("timeout" if code in (137, -9)
                      else ("error" if err else "malformed-output"))
            for key in keys:
                results[(op, w, key[0], key[1])] = "unverified"
            unverified_reasons[reason] = unverified_reasons.get(
                reason, 0) + len(keys)
            continue
        for key, ans in zip(keys, answers):
            results[(op, w, key[0], key[1])] = {
                "sat": "ok", "unsat": "disagree"}.get(ans, "unverified")
            if ans == "unknown":
                unverified_reasons["unknown"] = unverified_reasons.get(
                    "unknown", 0) + 1
    for row in rows:
        op, w, params, ops, exp, c5, z3 = row
        new = results[(op, w, params, ops)]
        if solver == "cvc5" and c5 and c5 != new:
            stats["changed"] += 1
        if solver == "z3" and z3 and z3 != new:
            stats["changed"] += 1
        if new == "ok":
            stats["ok"] += 1
        elif new == "disagree":
            stats["disagree"] += 1
            disagree_rows.append((op, w, params, ops))
        else:
            stats["unverified"] += 1
    versions[solver] = solver_version(binary, spec["version_args"]) \
        or "unconfirmed"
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
            params = tuple(int(p) for p in fields[2].split(",")) \
                if fields[2] else ()
            ops = tuple(int(p) for p in fields[3].split(","))
            fields[col_index] = results[(fields[0], int(fields[1]),
                                         params, ops)]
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
            op, w, params, ops = row
            print(f"  DISAGREE {solver}: {op} w={w} params={params} ops={ops}")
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
    header, rows = parse_fixture(text)
    expected_keys = [(op, w, params, ops)
                     for op, w, params, ops in all_rows()]
    actual_keys = [(op, w, params, ops)
                   for op, w, params, ops, *_ in rows]
    if len(actual_keys) != len(expected_keys):
        which = ("missing row(s)"
                 if len(actual_keys) < len(expected_keys)
                 else "duplicated row(s)")
        raise FixtureError(f"{which}: fixture has {len(actual_keys)}, "
                           f"the table has {len(expected_keys)}")
    if Counter(actual_keys) != Counter(expected_keys):
        raise FixtureError("duplicated row(s) or missing row(s): the row "
                           "set differs from the table")
    for idx, (got, want) in enumerate(zip(actual_keys, expected_keys)):
        if got != want:
            raise FixtureError(f"row {idx} is {got}, not {want}: "
                               "deterministic order violated")
    problems = []
    for op, w, params, ops, exp, _c5, _z3 in rows:
        value, _width = evaluate(op, w, params, ops)
        want = str(value)
        if exp != want:
            problems.append(f"{op} w={w} params={params} ops={ops}: "
                            f"expected {want}, fixture {exp}")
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
    log_dir = args.log_dir or tempfile.mkdtemp(prefix="bvshape-")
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
