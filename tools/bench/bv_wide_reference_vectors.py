#!/usr/bin/env python3
"""Wide-width bit-vector reference vectors.

Independent integer evaluator for the arithmetic, bitwise, comparison,
overflow and shape operators of the SMT-LIB FixedSizeBitVectors theory, at
the real widths 8, 16, 32, 33, 64, 65 and 100, plus confirmation by the two
reference SMT solvers (cvc5 and Z3) through ground QF_BV queries.  Widths 1..4
are covered by the bounded table reference-vectors.tsv; this table adds the
widths the bit-vector division lane needs.

Values are unsigned 0..2^w-1; a value is signed by its top bit.  Operators:
  arithmetic (same width in, same width out): bvadd, bvsub, bvmul (modulo 2^w),
      bvneg (2^w - x modulo 2^w).
  bitwise (same width in, same width out): bvand, bvor, bvxor bit by bit;
      bvnand, bvnor, bvxnor the bitwise complement of the above; bvnot
      (2^w - 1 - x).
  comparison: bvcomp a b yields the single bit 1 when a = b else 0; bvult,
      bvule, bvugt, bvuge on the unsigned values; bvslt, bvsle, bvsgt, bvsge
      on the signed values.
  overflow (Boolean, true exactly when the exact result does not fit):
      bvuaddo (a + b >= 2^w), bvsaddo (signed sum outside
      -2^(w-1)..2^(w-1)-1), bvusubo (a < b), bvssubo (signed difference
      outside that range), bvumulo (a * b >= 2^w), bvsmulo (signed product
      outside that range), bvsdivo (a is the smallest signed value and b is
      all ones), bvnego (x is the smallest signed value).
  shape: concat a b (a is the high part, value a * 2^(width b) + b);
      (_ extract i j) a (floor(a / 2^j) modulo 2^(i-j+1)); (_ zero_extend k)
      a (same value, width w + k); (_ sign_extend k) a (the signed value
      modulo 2^(w+k), width w + k); (_ repeat k) a (a written k times, width
      k * w, k >= 1); (_ rotate_left k) a and (_ rotate_right k) a (rotation
      by k modulo w, k may exceed w).

Fixture: one row per (operator, indices, operand-widths, operands)
combination, deterministic order.  Columns: operator width(s) operands
expected cvc5 z3; operands and results are unsigned decimal integers of any
size, Booleans true/false.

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
DEFAULT_WIDE_FIXTURE = (HERE.parent.parent / "crates/axiom-smt/tests" / "fixtures" / "bv" /
                        "wide-reference-vectors.tsv")

WIDTHS = (8, 16, 32, 33, 64, 65, 100)

# Operator families, in canonical fixture order.
ARITHMETIC = ("bvadd", "bvsub", "bvmul", "bvneg")
BITWISE = ("bvand", "bvor", "bvxor", "bvnand", "bvnor", "bvxnor", "bvnot")
COMPARISON = ("bvcomp", "bvult", "bvule", "bvugt", "bvuge",
              "bvslt", "bvsle", "bvsgt", "bvsge")
OVERFLOW = ("bvuaddo", "bvsaddo", "bvusubo", "bvssubo", "bvumulo",
            "bvsmulo", "bvsdivo", "bvnego")
SHAPE = ("concat", "extract", "zero_extend", "sign_extend", "repeat",
         "rotate_left", "rotate_right")
OPERATORS = ARITHMETIC + BITWISE + COMPARISON + OVERFLOW + SHAPE

# Same-width unary (one operand of width w).
UNARY_W = ("bvneg", "bvnot", "bvnego")
# Same-width binary (two operands of width w): 25 operators.
BINARY_W = ("bvadd", "bvsub", "bvmul", "bvand", "bvor", "bvxor", "bvnand",
            "bvnor", "bvxnor", "bvcomp", "bvult", "bvule", "bvugt", "bvuge",
            "bvslt", "bvsle", "bvsgt", "bvsge", "bvuaddo", "bvsaddo",
            "bvusubo", "bvssubo", "bvumulo", "bvsmulo", "bvsdivo")
# Operators whose result is Boolean (yield true/false, no result width).
BOOL_OPS = frozenset(
    ("bvult", "bvule", "bvugt", "bvuge", "bvslt", "bvsle", "bvsgt", "bvsge",
     "bvuaddo", "bvsaddo", "bvusubo", "bvssubo", "bvumulo", "bvsmulo",
     "bvsdivo", "bvnego"))
# Shape-operator enumeration constants.
CONCAT_WIDTHS = ((1, 7), (8, 8), (3, 61), (32, 33), (64, 36), (100, 1))
REPEAT_WIDTHS = (1, 3, 8, 33)
REPEAT_K = (1, 2, 3, 5)
#
# Solver configuration: no machine path.  Binaries come from the CLI flags
# --cvc5 / --z3 or the environment AXIOM_BENCH_CVC5 / AXIOM_BENCH_Z3; the run
# wrapper and CPU affinity from AXIOM_SMT_RUNNER / AXIOM_CPU_SET or
# --runner / --cpu-set.  The fixture header names each binary by its sha256.
SOLVERS = {
    "cvc5": {
        "env": "AXIOM_BENCH_CVC5",
        "flags": ["-L", "smt2.6", "--incremental", "--no-type-checking",
                  "--no-interactive", "--use-portfolio"],
        "version_args": ["--version"],
        "stdin": False,
    },
    "z3": {
        "env": "AXIOM_BENCH_Z3",
        "flags": [],
        "version_args": ["--version"],
        "stdin": True,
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
    "none; all 35 operators including every overflow predicate are supported "
    "by name in both solvers; overflow predicates are queried natively, no "
    "extension to wider arithmetic was needed")
SEMANTICS_NOTE = (
    "SMT-LIB FixedSizeBitVectors; unsigned 0..2^w-1; signed by the top bit; "
    "modular add/sub/mul/neg; overflow predicates true iff the exact result "
    "does not fit; concat puts its first operand in the high half; rotate "
    "index is taken modulo the width; evaluator is expected() in "
    "tools/bench/bv_wide_reference_vectors.py")

UNSIGNED = re.compile(r"(?:0|[1-9][0-9]*)\Z")


def digest_file(path):
    sha = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            sha.update(chunk)
    return sha.hexdigest()


def tool_sha256():
    return digest_file(HERE / "bv_wide_reference_vectors.py")


def resolve_binary(solver, cli):
    """Solver binary from the CLI argument or the bench environment variable."""
    path = cli.get(solver) or os.environ.get(SOLVERS[solver]["env"])
    if not path:
        return None
    path = Path(path)
    if not (path.is_file() and os.access(path, os.X_OK)):
        return None
    return path


def resolve_runner(cli):
    return cli.get("runner") or os.environ.get("AXIOM_SMT_RUNNER")


def resolve_cpu(cli):
    return cli.get("cpu_set") or os.environ.get("AXIOM_CPU_SET")


def binary_sha256(binary):
    return digest_file(binary) if binary is not None else "unconfirmed"
# ---------------------------------------------------------------- evaluator
def _signed(x, w):
    half = 1 << (w - 1)
    return x - (1 << w) if x >= half else x


def _fits_signed(v, w):
    lo = -(1 << (w - 1))
    return lo <= v <= (1 << (w - 1)) - 1


def result_width(op, indices, widths):
    """Result bit-width of the operator's value (None for Boolean)."""
    if op == "bvcomp":
        return 1
    if op == "concat":
        return widths[0] + widths[1]
    if op == "extract":
        return indices[0] - indices[1] + 1
    if op in ("zero_extend", "sign_extend"):
        return widths[0] + indices[0]
    if op == "repeat":
        return indices[0] * widths[0]
    return widths[0]  # same-width binary/unary, including rotate


def expected(op, indices, widths, ops):
    """Expected answer as (kind, value); kind is 'bv' or 'bool'."""
    w = widths[0]
    a = ops[0]
    b = ops[1] if len(ops) > 1 else None
    mask = (1 << w) - 1
    if op == "bvadd":
        return "bv", (a + b) % (1 << w)
    if op == "bvsub":
        return "bv", (a - b) % (1 << w)
    if op == "bvmul":
        return "bv", (a * b) % (1 << w)
    if op == "bvneg":
        return "bv", (-a) % (1 << w)
    if op == "bvand":
        return "bv", a & b
    if op == "bvor":
        return "bv", a | b
    if op == "bvxor":
        return "bv", a ^ b
    if op == "bvnand":
        return "bv", (a & b) ^ mask
    if op == "bvnor":
        return "bv", (a | b) ^ mask
    if op == "bvxnor":
        return "bv", (a ^ b) ^ mask
    if op == "bvnot":
        return "bv", a ^ mask
    if op == "bvcomp":
        return "bv", 1 if a == b else 0
    if op in ("bvult", "bvule", "bvugt", "bvuge"):
        return "bool", {"bvult": a < b, "bvule": a <= b,
                        "bvugt": a > b, "bvuge": a >= b}[op]
    if op in ("bvslt", "bvsle", "bvsgt", "bvsge"):
        sa, sb = _signed(a, w), _signed(b, w)
        return "bool", {"bvslt": sa < sb, "bvsle": sa <= sb,
                        "bvsgt": sa > sb, "bvsge": sa >= sb}[op]
    if op == "bvuaddo":
        return "bool", a + b >= (1 << w)
    if op == "bvsaddo":
        return "bool", not _fits_signed(_signed(a, w) + _signed(b, w), w)
    if op == "bvusubo":
        return "bool", a < b
    if op == "bvssubo":
        return "bool", not _fits_signed(_signed(a, w) - _signed(b, w), w)
    if op == "bvumulo":
        return "bool", a * b >= (1 << w)
    if op == "bvsmulo":
        return "bool", not _fits_signed(_signed(a, w) * _signed(b, w), w)
    if op == "bvsdivo":
        return "bool", a == (1 << (w - 1)) and b == mask
    if op == "bvnego":
        return "bool", a == (1 << (w - 1))
    if op == "concat":
        wa, wb = widths
        return "bv", a * (1 << wb) + b
    if op == "extract":
        i, j = indices
        return "bv", (a >> j) & ((1 << (i - j + 1)) - 1)
    if op == "zero_extend":
        return "bv", a
    if op == "sign_extend":
        return "bv", _signed(a, w) % (1 << (w + indices[0]))
    if op == "repeat":
        k = indices[0]
        rep = 0
        for _ in range(k):
            rep = (rep << w) | a
        return "bv", rep
    if op in ("rotate_left", "rotate_right"):
        r = indices[0] % w
        if r == 0:
            return "bv", a
        if op == "rotate_left":
            return "bv", ((a << r) | (a >> (w - r))) & mask
        return "bv", ((a >> r) | (a << (w - r))) & mask
    raise ValueError(f"unknown operator {op}")


def expected_text(kind, value):
    return ("true" if value else "false") if kind == "bool" else str(value)
# ------------------------------------------------------------- enumeration
def boundary_vals(w):
    """The 8-value boundary set, kept valid and deduplicated, ascending."""
    raw = (0, 1, 2, (1 << (w - 1)) - 1, (1 << (w - 1)),
           (1 << (w - 1)) + 1, (1 << w) - 2, (1 << w) - 1)
    out, seen = [], set()
    for v in raw:
        if 0 <= v < (1 << w) and v not in seen:
            out.append(v)
            seen.add(v)
    return out


def concat_boundary(w):
    """0, 1, the top-bit-only value, and all ones, deduplicated, ascending."""
    raw = (0, 1, (1 << (w - 1)), (1 << w) - 1)
    out, seen = [], set()
    for v in raw:
        if 0 <= v < (1 << w) and v not in seen:
            out.append(v)
            seen.add(v)
    return out


def _seed_val(w, i, salt):
    h = hashlib.sha256(f"{salt}|{w}|{i}".encode("utf-8")).digest()
    return int.from_bytes(h[:16], "big") % (1 << w)


def seeded_values(w, n, salt):
    out, seen = [], set()
    for i in range(n):
        v = _seed_val(w, i, salt)
        if v not in seen:
            out.append(v)
            seen.add(v)
    return out


def _boundary_pairs(w):
    b = boundary_vals(w)
    return [(a, c) for a in b for c in b]


def operand_pairs_binary(w):
    """All 64 boundary pairs then 16 seeded pairs, deduplicated."""
    pairs = _boundary_pairs(w)
    seen = set(pairs)
    for i in range(16):
        p = (_seed_val(w, i, "pa"), _seed_val(w, i, "pb"))
        if p not in seen:
            pairs.append(p)
            seen.add(p)
    return pairs


def _operand_values(w, boundary, seed_n, salt):
    vals = list(boundary)
    seen = set(vals)
    for v in seeded_values(w, seed_n, salt):
        if v not in seen:
            vals.append(v)
            seen.add(v)
    return vals


def operand_values_unary(w):
    return _operand_values(w, boundary_vals(w), 16, "un")


def operand_values_84(w):
    return _operand_values(w, boundary_vals(w), 4, "s84")


def operand_values_44(w):
    return _operand_values(w, boundary_vals(w)[:4], 4, "s44")


def concat_pairs(wa, wb):
    """16 boundary pairs over the 4-value restricted sets then 8 seeded."""
    pairs = [(a, b) for a in concat_boundary(wa) for b in concat_boundary(wb)]
    seen = set(pairs)
    for i in range(8):
        p = (_seed_val(wa, i, "ca"), _seed_val(wb, i, "cb"))
        if p not in seen:
            pairs.append(p)
            seen.add(p)
    return pairs


def extract_indices(w):
    idx = [(0, 0), (w - 1, w - 1), (w - 1, 0), (w - 2, 1),
           (w // 2, w // 2 - 1)]
    if w in (64, 65, 100):
        idx.append((63, 0))
        if w > 64:
            idx.append((64, 32))
    out, seen = [], set()
    for ij in idx:
        if ij not in seen:
            out.append(ij)
            seen.add(ij)
    return out


def extend_ks(w):
    return sorted({0, 1, w, 37})


def rotate_ks(w):
    return sorted({0, 1, w - 1, w, w + 1, 2 * w + 3})


def all_rows():
    """Deterministic enumeration: operators in canonical order, then the
    operator's widths/index combinations, then operands ascending."""
    for op in OPERATORS:
        if op in BINARY_W:
            for w in WIDTHS:
                for pair in operand_pairs_binary(w):
                    yield op, None, (w,), pair
        elif op in UNARY_W:
            for w in WIDTHS:
                for v in operand_values_unary(w):
                    yield op, None, (w,), (v,)
        elif op == "concat":
            for wa, wb in CONCAT_WIDTHS:
                for pair in concat_pairs(wa, wb):
                    yield op, None, (wa, wb), pair
        elif op == "extract":
            for w in WIDTHS:
                for ij in extract_indices(w):
                    for v in operand_values_84(w):
                        yield op, ij, (w,), (v,)
        elif op in ("zero_extend", "sign_extend"):
            for w in WIDTHS:
                for k in extend_ks(w):
                    for v in operand_values_84(w):
                        yield op, (k,), (w,), (v,)
        elif op == "repeat":
            for w in REPEAT_WIDTHS:
                for k in REPEAT_K:
                    for v in operand_values_44(w):
                        yield op, (k,), (w,), (v,)
        elif op in ("rotate_left", "rotate_right"):
            for w in WIDTHS:
                for k in rotate_ks(w):
                    for v in operand_values_84(w):
                        yield op, (k,), (w,), (v,)


def row_count():
    return sum(1 for _ in all_rows())
# -------------------------------------------------------------------- terms
def op_col(op, indices):
    """The fixture 'operator' field: name, plus [i,j] or [k] for indexed ops."""
    if indices is None:
        return op
    if op == "extract":
        return f"{op}[{indices[0]},{indices[1]}]"
    return f"{op}[{indices[0]}]"


def _bv_const(v, w):
    return f"(_ bv{v} {w})"


def term(op, indices, widths, ops):
    a = ops[0]
    b = ops[1] if len(ops) > 1 else None
    if op in ("concat",):
        wa, wb = widths
        return f"(concat {_bv_const(a, wa)} {_bv_const(b, wb)})"
    w = widths[0]
    if op in ("extract", "zero_extend", "sign_extend", "repeat",
              "rotate_left", "rotate_right"):
        if op == "extract":
            idx = f"(_ {op} {indices[0]} {indices[1]})"
        else:
            idx = f"(_ {op} {indices[0]})"
        return f"({idx} {_bv_const(a, w)})"
    if len(ops) > 1:
        return f"({op} {_bv_const(a, w)} {_bv_const(b, w)})"
    return f"({op} {_bv_const(a, w)})"


def assertion(op, indices, widths, ops, exp_text):
    kind, _value = expected(op, indices, widths, ops)
    t = term(op, indices, widths, ops)
    if kind == "bv":
        rw = result_width(op, indices, widths)
        return f"(= {t} {_bv_const(int(exp_text), rw)})"
    return t if exp_text == "true" else f"(not {t})"


def group_key(op, indices, widths):
    return (op_col(op, indices), ",".join(str(x) for x in widths))


def script_for_group(op, indices, widths, rows, expected_by_ops):
    """One ground push/pop/check-sat script for every operand set in rows."""
    lines = ["(set-logic QF_BV)"]
    for ops in rows:
        lines.append("(push 1)")
        lines.append(f"(assert {assertion(op, indices, widths, ops, expected_by_ops[ops])})")
        lines.append("(check-sat)")
        lines.append("(pop 1)")
    lines.append("(exit)")
    return "\n".join(lines) + "\n"
# --------------------------------------------------------------- fixture IO
def header_lines(meta):
    return [f"# {k}: {v}" for k, v in [
        ("format", "bv-wide-reference-vectors v1"),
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
    ]]


def generate_text(meta):
    lines = header_lines(meta) + ["\t".join(COLUMNS)]
    for op, indices, widths, ops in all_rows():
        kind, value = expected(op, indices, widths, ops)
        lines.append("\t".join((
            op_col(op, indices), ",".join(str(x) for x in widths),
            ",".join(str(x) for x in ops), expected_text(kind, value), "", "")))
    return "\n".join(lines) + "\n"


def generate(out_path, meta=None):
    out_path = Path(out_path)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(generate_text(meta or {}))
    return out_path


class FixtureError(ValueError):
    pass


def _parse_op_col(col, lineno):
    m = re.match(r"^([a-z_]+)\[([0-9]+)(?:,([0-9]+))?\]$", col)
    if m:
        base = m.group(1)
        if base == "extract":
            if m.group(3) is None:
                raise FixtureError(f"line {lineno + 1}: extract needs two "
                                   f"indices: {col!r}")
            return base, (int(m.group(2)), int(m.group(3)))
        if m.group(3) is not None:
            raise FixtureError(f"line {lineno + 1}: {base} takes one index")
        return base, (int(m.group(2)),)
    if col in OPERATORS:
        return col, None
    raise FixtureError(f"line {lineno + 1}: unknown operator {col!r}")


def _parse_widths(wtext, base, lineno):
    parts = wtext.split(",")
    want = 2 if base == "concat" else 1
    if len(parts) != want:
        raise FixtureError(f"line {lineno + 1}: {base} needs {want} width(s): "
                           f"{wtext!r}")
    for p in parts:
        if not UNSIGNED.match(p) or int(p) < 1:
            raise FixtureError(f"line {lineno + 1}: bad width {wtext!r}")
    return tuple(int(p) for p in parts)


def _parse_ops(opstext, widths, base, lineno):
    arity = 2 if (base in BINARY_W or base == "concat") else 1
    parts = opstext.split(",")
    if len(parts) != arity or any(not UNSIGNED.match(p) for p in parts):
        raise FixtureError(f"line {lineno + 1}: bad operands {opstext!r}")
    ops = tuple(int(p) for p in parts)
    for v, wdt in zip(ops, widths):
        if v >= (1 << wdt):
            raise FixtureError(f"line {lineno + 1}: operand out of width "
                               f"range: {opstext!r}")
    return ops


def parse_fixture(text):
    """Parse header + rows; reject malformed content.  Returns (header, rows).

    rows is a list of (op, indices, widths, ops, expected, cvc5, z3) in file
    order; op is the base name, indices None or a tuple.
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
        opcol, wtext, opstext, exp, c5, z3 = fields
        base, indices = _parse_op_col(opcol, lineno)
        widths = _parse_widths(wtext, base, lineno)
        ops = _parse_ops(opstext, widths, base, lineno)
        if base == "extract":
            if not 0 <= indices[1] <= indices[0] < widths[0]:
                raise FixtureError(f"line {lineno + 1}: bad extract indices "
                                   f"{opcol!r}")
        kind, _value = expected(base, indices, widths, ops)
        if kind == "bool":
            if exp not in ("true", "false"):
                raise FixtureError(f"line {lineno + 1}: bad expected "
                                   f"{exp!r}")
        elif not UNSIGNED.match(exp) or int(exp) >= (
                1 << result_width(base, indices, widths)):
            raise FixtureError(f"line {lineno + 1}: bad expected {exp!r}")
        for col in (c5, z3):
            if col not in SOLVER_COLUMN_VALUES:
                raise FixtureError(f"line {lineno + 1}: bad solver column "
                                   f"{col!r}")
        key = (base, indices, widths, ops)
        if key in seen:
            raise FixtureError(f"line {lineno + 1}: duplicated row "
                               f"{opcol} w={widths} ops={ops}")
        seen.add(key)
        rows.append((base, indices, widths, ops, exp, c5, z3))
    canonical = list(all_rows())
    got = [(r[0], r[1], r[2], r[3]) for r in rows]
    if got != canonical:
        missing = set(canonical) - set(got)
        if missing:
            first = min(missing, key=repr)
            raise FixtureError(f"missing row(s); first: {first}")
        raise FixtureError("rows are not in deterministic order")
    return header, rows
# ----------------------------------------------------------------- solvers
def _safe(s):
    return re.sub(r"[^A-Za-z0-9]+", "_", s)


def _run_solver(binary, flags, script_path, solver, runner, cpu_set,
                out_path, err_path):
    """Run one solver over a ground script under ulimit + timeout + wrapper."""
    spec = SOLVERS[solver]
    if spec["stdin"]:
        inner = "ulimit -v %d; exec $1 -in < $2" % SOLVER_VMEM_KIB
    else:
        inner = "ulimit -v %d; exec $1 %s $2" % (SOLVER_VMEM_KIB,
                                                 " ".join(flags))
    argv = []
    if cpu_set:
        argv += ["taskset", "-c", cpu_set]
    argv += ["timeout", "-s", "KILL", str(SOLVER_TIMEOUT_SECONDS)]
    if runner:
        argv += [runner]
    argv += ["bash", "-c", inner, "_", str(binary), str(script_path)]
    with open(out_path, "wb") as out, open(err_path, "wb") as err:
        proc = subprocess.run(argv, stdout=out, stderr=err,
                              stdin=subprocess.DEVNULL)
    return proc.returncode


def solver_version(solver, binary, runner, cpu_set):
    if binary is None:
        return None
    spec = SOLVERS[solver]
    inner = "ulimit -v %d; exec $1 %s" % (SOLVER_VMEM_KIB,
                                          " ".join(spec["version_args"]))
    argv = []
    if cpu_set:
        argv += ["taskset", "-c", cpu_set]
    argv += ["timeout", "-s", "KILL", str(SOLVER_TIMEOUT_SECONDS)]
    if runner:
        argv += [runner]
    argv += ["bash", "-c", inner, "_", str(binary)]
    try:
        proc = subprocess.run(argv, stdout=subprocess.PIPE,
                              stderr=subprocess.DEVNULL,
                              stdin=subprocess.DEVNULL,
                              timeout=SOLVER_TIMEOUT_SECONDS + 20)
    except Exception:
        return None
    out = proc.stdout.decode("utf-8", "replace").strip()
    return out.splitlines()[0] if out else None


def _parse_group_key(gk):
    opcol, wstr = gk
    base, indices = _parse_op_col(opcol, -1)
    widths = tuple(int(x) for x in wstr.split(","))
    return base, indices, widths


def confirm_solver(solver, rows, fixture_text, versions, log_dir, binary,
                   runner, cpu_set):
    """Run one solver over every row; return updated fixture text + stats."""
    spec = SOLVERS[solver]
    col_index = COLUMNS.index(solver)
    results = {}
    log_dir = Path(log_dir)
    log_dir.mkdir(parents=True, exist_ok=True)
    groups = {}
    for r in rows:
        base, indices, widths, ops = r[0], r[1], r[2], r[3]
        groups.setdefault(group_key(base, indices, widths), []).append(r)
    stats = {"ok": 0, "disagree": 0, "unverified": 0, "changed": 0}
    disagree_rows = []
    unverified_reasons = {}
    binary_present = binary is not None
    for gk, group in groups.items():
        base, indices, widths = _parse_group_key(gk)
        ops_list = [r[3] for r in group]
        expected_by_ops = {r[3]: r[4] for r in group}
        script = script_for_group(base, indices, widths, ops_list,
                                  expected_by_ops)
        base_name = f"{solver}-{_safe(gk[0])}-{_safe(gk[1])}"
        script_path = log_dir / f"{base_name}.smt2"
        script_path.write_text(script)
        out_path = log_dir / f"{base_name}.out"
        err_path = log_dir / f"{base_name}.err"
        if not binary_present:
            for ops in ops_list:
                results[(base, indices, widths, ops)] = "unverified"
            unverified_reasons["absent"] = (unverified_reasons.get("absent", 0)
                                            + len(ops_list))
            continue
        code = _run_solver(binary, spec["flags"], script_path, solver,
                          runner, cpu_set, out_path, err_path)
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
                results[(base, indices, widths, ops)] = "unverified"
            unverified_reasons[reason] = (unverified_reasons.get(reason, 0)
                                          + len(ops_list))
            continue
        for ops, ans in zip(ops_list, answers):
            results[(base, indices, widths, ops)] = \
                {"sat": "ok", "unsat": "disagree"}.get(ans, "unverified")
            if ans == "unknown":
                unverified_reasons["unknown"] = \
                    unverified_reasons.get("unknown", 0) + 1
    for r in rows:
        base, indices, widths, ops, _exp, c5, z3 = r
        new = results[(base, indices, widths, ops)]
        if solver == "cvc5" and c5 and c5 != new:
            stats["changed"] += 1
        if solver == "z3" and z3 and z3 != new:
            stats["changed"] += 1
        if new == "ok":
            stats["ok"] += 1
        elif new == "disagree":
            stats["disagree"] += 1
            disagree_rows.append((base, indices, widths, ops))
        else:
            stats["unverified"] += 1
    versions[solver] = solver_version(solver, binary, runner, cpu_set) or "unconfirmed"
    versions[f"{solver}_sha256"] = binary_sha256(binary)
    lines = []
    header_done = False
    idx = 0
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
            base, indices, widths, ops = rows[idx][0], rows[idx][1], \
                rows[idx][2], rows[idx][3]
            idx += 1
            fields = line.split("\t")
            fields[col_index] = results[(base, indices, widths, ops)]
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
            base, indices, widths, ops = row
            print(f"  DISAGREE {solver}: {op_col(base, indices)} "
                  f"w={widths} ops={ops}")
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
    for base, indices, widths, ops, exp_text, _c5, _z3 in rows:
        kind, value = expected(base, indices, widths, ops)
        want = expected_text(kind, value)
        if exp_text != want:
            problems.append(f"{op_col(base, indices)} w={widths} ops={ops}: "
                            f"expected {want}, fixture {exp_text}")
    if "tool_sha256" in header and header["tool_sha256"] != tool_sha256():
        problems.append("tool_sha256 header does not match the current tool")
    return problems


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="mode", required=True)
    for mode in ("generate", "confirm", "check"):
        p = sub.add_parser(mode)
        p.add_argument("--fixture", default=str(DEFAULT_WIDE_FIXTURE))
        if mode in ("generate", "confirm"):
            p.add_argument("--cvc5", default=None,
                           help="cvc5 binary path (default: $AXIOM_BENCH_CVC5)")
            p.add_argument("--z3", default=None,
                           help="Z3 binary path (default: $AXIOM_BENCH_Z3)")
            p.add_argument("--runner", default=None,
                           help="run wrapper (default: $AXIOM_SMT_RUNNER)")
            p.add_argument("--cpu-set", dest="cpu_set", default=None,
                           help="CPU affinity (default: $AXIOM_CPU_SET)")
        if mode == "confirm":
            p.add_argument("--solvers", default="cvc5,z3",
                           help="comma list: cvc5,z3,both")
            p.add_argument("--log-dir", default=None,
                           help="directory for solver scripts and outputs "
                                "(default: a fresh temp dir)")
    args = parser.parse_args(argv)
    cli = vars(args)
    if args.mode == "generate":
        binaries = {s: resolve_binary(s, cli) for s in SOLVERS}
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
    solvers = (["cvc5", "z3"] if args.solvers == "both"
               else [s for s in args.solvers.split(",") if s])
    if any(s not in SOLVERS for s in solvers):
        print("unknown solver in --solvers")
        return 2
    binaries = {s: resolve_binary(s, cli) for s in SOLVERS}
    missing = [s for s in solvers if binaries[s] is None]
    if missing:
        for s in missing:
            print(f"{s} solver not resolvable: set "
                  f"{SOLVERS[s]['env']} or pass --{s}")
        return 2
    log_dir = args.log_dir or tempfile.mkdtemp(prefix="bvwide-")
    try:
        exit_code, _disagree = confirm(
            args.fixture, solvers, log_dir, binaries, resolve_runner(cli),
            resolve_cpu(cli))
    except FixtureError as error:
        print(f"malformed: {error}")
        return 1
    print(f"log dir: {log_dir}")
    return exit_code


if __name__ == "__main__":
    sys.exit(main())
