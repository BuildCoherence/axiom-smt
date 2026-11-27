#!/usr/bin/env python3
"""Independent reference vectors for concrete-string and exact-integer kernels.

Ground rows carry an operation, its concrete word/integer operands, and the
expected result, computed here by plain-Python definitions written from the
SMT-LIB Strings theory and sharing nothing with the Rust kernels. Each row is
then confirmed, row by row, by cvc5 and by Z3: the ground assertion
"(= (op args) expected)" must answer sat and its negation must answer unsat.
The header pins the generator hash, seed, and both solver identities.

A row a solver does not answer is kept (its cell stays blank) and counted; a
row whose expectation a solver contradicts is a disagreement and is reported
in full, not dropped or averaged away.
"""

import argparse
import hashlib
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
TOOL_PATH = Path(__file__).resolve()
FIXTURE = (HERE.parents[1] / "crates/axiom-smt/tests" / "fixtures" / "strings" /
           "string_reference_vectors.tsv")
COLUMNS = ["op", "args", "expected", "cvc5", "z3"]

# Pinned reference solvers: resolved from env / arguments; no machine default.
CVC5_FLAGS = ["-L", "smt2.6", "--incremental", "--no-type-checking",
              "--no-interactive", "--use-portfolio"]
Z3_FLAGS = []
RUN_TIMEOUT = 120
MEM_KB = 16000000

# The exact alphabet maximum from the SMT-LIB UnicodeStrings theory.
MAX_CODE_POINT = 0x2FFFF
ALPHABET = (0x30, 0x31, 0x41)  # '0', '1', 'A'
ASCII_DIGIT_LO = 0x30
ASCII_DIGIT_HI = 0x39
SEED = 20261013
CHUNK = 50


def _env_or(arg, env):
    return arg or os.environ.get(env)


def resolve_solver(name, arg, required=True):
    env = "AXIOM_BENCH_CVC5" if name == "cvc5" else "AXIOM_BENCH_Z3"
    path = _env_or(arg, env)
    if not path and required:
        raise SystemExit(
            "%s solver not resolvable: set %s or pass --%s" % (name, env, name))
    return path


def resolve_runner(arg):
    return _env_or(arg, "AXIOM_SMT_RUNNER")


def resolve_cpu(arg):
    return _env_or(arg, "AXIOM_CPU_SET")


def solver_specs(cvc5_arg, z3_arg, required=True):
    return [("cvc5", resolve_solver("cvc5", cvc5_arg, required), CVC5_FLAGS),
            ("z3", resolve_solver("z3", z3_arg, required), Z3_FLAGS)]


def solver_version(path, runner, cpu_set):
    if not path:
        return "unknown"
    argv = []
    if cpu_set:
        argv += ["taskset", "-c", cpu_set]
    argv += ["timeout", "-s", "KILL", "15"]
    if runner:
        argv += [runner]
    argv += [path, "--version"]
    try:
        proc = subprocess.run(argv, capture_output=True, text=True, timeout=20)
    except Exception:
        return "unknown"
    for ln in (proc.stdout or "").splitlines():
        ln = ln.strip()
        if not ln:
            continue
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


DEFAULT_SOLVER_INFO = {"cvc5": ("unknown", "none"), "z3": ("unknown", "none")}

# --- independent definitions, written from the standard ---------------------
# A word is a tuple of integer code points.

def w_concat(a, b):
    return a + b


def w_len(a):
    return len(a)


def w_at(a, i):
    return (a[i],) if 0 <= i < len(a) else ()


def w_substr(a, start, length):
    if start < 0 or length <= 0 or start >= len(a):
        return ()
    return a[start:start + min(length, len(a) - start)]


def w_indexof(a, b, start):
    if len(b) == 0:
        return start if 0 <= start <= len(a) else -1
    if start < 0 or start > len(a) - len(b):
        return -1
    for i in range(start, len(a) - len(b) + 1):
        if a[i:i + len(b)] == b:
            return i
    return -1


def w_contains(a, b):
    if len(b) == 0:
        return True
    return any(a[i:i + len(b)] == b for i in range(len(a) - len(b) + 1))


def w_prefixof(a, b):
    return len(a) <= len(b) and b[:len(a)] == a


def w_suffixof(a, b):
    return len(a) <= len(b) and b[len(b) - len(a):] == a


def w_lt(a, b):
    for x, y in zip(a, b):
        if x != y:
            return x < y
    return len(a) < len(b)


def w_le(a, b):
    return w_lt(a, b) or a == b


def w_replace(a, b, c):
    if len(b) == 0:
        return c + a
    i = w_indexof(a, b, 0)
    if i < 0:
        return a
    return a[:i] + c + a[i + len(b):]


def w_replace_all(a, b, c):
    if len(b) == 0:
        return a
    out = []
    i = 0
    while i <= len(a) - len(b):
        if a[i:i + len(b)] == b:
            out.extend(c)
            i += len(b)
        else:
            out.append(a[i])
            i += 1
    out.extend(a[i:])
    return tuple(out)


def w_is_digit(a):
    return len(a) == 1 and ASCII_DIGIT_LO <= a[0] <= ASCII_DIGIT_HI


def w_to_int(a):
    if len(a) == 0:
        return -1
    for cp in a:
        if not (ASCII_DIGIT_LO <= cp <= ASCII_DIGIT_HI):
            return -1
    return int("".join(chr(cp) for cp in a))


def w_from_int(n):
    if n < 0:
        return ()
    return tuple(ord(ch) for ch in str(n))


def w_to_code(a):
    return a[0] if len(a) == 1 else -1


def w_from_code(cp):
    return (cp,) if 0 <= cp <= MAX_CODE_POINT else ()


OP_NAMES = {
    "++": "str.++", "len": "str.len", "at": "str.at", "substr": "str.substr",
    "indexof": "str.indexof", "contains": "str.contains",
    "prefixof": "str.prefixof", "suffixof": "str.suffixof", "<": "str.<",
    "<=": "str.<=", "replace": "str.replace", "replace_all": "str.replace_all",
    "is_digit": "str.is_digit", "to_int": "str.to_int",
    "from_int": "str.from_int", "to_code": "str.to_code",
    "from_code": "str.from_code",
}


def eval_op(op, args):
    if op == "len":
        return w_len(args[0])
    if op == "at":
        return w_at(args[0], args[1])
    if op == "substr":
        return w_substr(args[0], args[1], args[2])
    if op == "indexof":
        return w_indexof(args[0], args[1], args[2])
    if op == "contains":
        return w_contains(args[0], args[1])
    if op == "prefixof":
        return w_prefixof(args[0], args[1])
    if op == "suffixof":
        return w_suffixof(args[0], args[1])
    if op == "<":
        return w_lt(args[0], args[1])
    if op == "<=":
        return w_le(args[0], args[1])
    if op == "replace":
        return w_replace(args[0], args[1], args[2])
    if op == "replace_all":
        return w_replace_all(args[0], args[1], args[2])
    if op == "is_digit":
        return w_is_digit(args[0])
    if op == "to_int":
        return w_to_int(args[0])
    if op == "from_int":
        return w_from_int(args[0])
    if op == "to_code":
        return w_to_code(args[0])
    if op == "from_code":
        return w_from_code(args[0])
    if op == "++":
        return w_concat(args[0], args[1])
    raise ValueError("unknown operation %r" % (op,))

# --- row generation ----------------------------------------------------------


def words_up_to(n):
    """Every word of length 0..n over ALPHABET, length then code point."""
    out = [()]
    cur = [()]
    for _ in range(n):
        nxt = [w + (c,) for w in cur for c in ALPHABET]
        out.extend(nxt)
        cur = nxt
    return out


def boundary_rows():
    """The edges the exhaustive sweep does not reach: the last and the
    out-of-alphabet code points, indices beyond any machine word, leading
    zeros, and the empty word used everywhere."""
    big1 = 2 ** 64
    big2 = 2 ** 64 + 1
    rows = []

    def add(op, args, fn, *a):
        rows.append((op, args, fn(*a)))

    add("from_code", (0x2FFFF,), w_from_code, 0x2FFFF)
    add("from_code", (0x30000,), w_from_code, 0x30000)
    add("from_code", (0x10000,), w_from_code, 0x10000)
    add("to_code", ((0x2FFFF,),), w_to_code, (0x2FFFF,))
    add("to_code", ((0x10000,),), w_to_code, (0x10000,))
    add("at", ((0x61, 0x62), big1), w_at, (0x61, 0x62), big1)
    add("at", ((0x61, 0x62), big2), w_at, (0x61, 0x62), big2)
    add("is_digit", ((0x31, 0x32, 0x33, 0x34),), w_is_digit,
        (0x31, 0x32, 0x33, 0x34))
    add("is_digit", ((0x2468,),), w_is_digit, (0x2468,))
    add("is_digit", ((0x2480,),), w_is_digit, (0x2480,))
    add("substr", ((0x61, 0x62, 0x63), 1, big1), w_substr,
        (0x61, 0x62, 0x63), 1, big1)
    add("indexof", ((0x61, 0x62, 0x61), (0x61,), big1), w_indexof,
        (0x61, 0x62, 0x61), (0x61,), big1)
    add("to_int", ((0x30, 0x30, 0x30, 0x37),), w_to_int,
        (0x30, 0x30, 0x30, 0x37))
    add("to_int", (tuple(0x30 + d for d in list(range(10)) * 4),),
        w_to_int, tuple(0x30 + d for d in list(range(10)) * 4))
    add("from_int", (0,), w_from_int, 0)
    add("from_int", (9999999999999999999999999999999999999999,),
        w_from_int, 9999999999999999999999999999999999999999)
    add("len", ((),), w_len, ())
    add("at", ((), 0), w_at, (), 0)
    add("substr", ((), 0, 3), w_substr, (), 0, 3)
    add("to_code", ((),), w_to_code, ())
    add("to_int", ((),), w_to_int, ())
    add("indexof", ((), (), 0), w_indexof, (), (), 0)
    add("contains", ((), ()), w_contains, (), ())
    add("++", ((), ()), w_concat, (), ())
    # Integer arguments at every power-of-two boundary and beyond, and their
    # negatives where the argument may be negative (at, substr start/length,
    # indexof start). from_code and from_int take the full set: a low-bit
    # truncation of an exact integer is the defect the table must be able to
    # see.
    w4 = (0x61, 0x62, 0x63, 0x64)
    needle = (0x61,)
    vals = [2 ** 31 - 1, 2 ** 31, 2 ** 32 - 1, 2 ** 32, 2 ** 32 + 0x41,
            2 ** 63 - 1, 2 ** 63]
    for v in vals:
        add("from_code", (v,), w_from_code, v)
        add("from_code", (-v,), w_from_code, -v)
        add("from_int", (v,), w_from_int, v)
        add("from_int", (-v,), w_from_int, -v)
        add("at", (w4, v), w_at, w4, v)
        add("at", (w4, -v), w_at, w4, -v)
        add("substr", (w4, v, 3), w_substr, w4, v, 3)
        add("substr", (w4, -v, 3), w_substr, w4, -v, 3)
        add("substr", (w4, 1, v), w_substr, w4, 1, v)
        add("substr", (w4, 1, -v), w_substr, w4, 1, -v)
        add("indexof", (w4, needle, v), w_indexof, w4, needle, v)
        add("indexof", (w4, needle, -v), w_indexof, w4, needle, -v)
    return rows


def gen_rows():
    w3 = words_up_to(3)
    w2 = words_up_to(2)
    ints = list(range(-2, 6))
    rows = []

    def add(op, args, fn, *a):
        rows.append((op, args, fn(*a)))

    for w in w3:
        add("len", (w,), w_len, w)
        add("to_int", (w,), w_to_int, w)
        add("to_code", (w,), w_to_code, w)
    for w in w3:
        for i in ints:
            add("at", (w, i), w_at, w, i)
    for w in w3:
        for s in ints:
            for l in ints:
                add("substr", (w, s, l), w_substr, w, s, l)
    for c in ints:
        add("from_code", (c,), w_from_code, c)
    for n in ints:
        add("from_int", (n,), w_from_int, n)
    for w in w3:
        add("is_digit", (w,), w_is_digit, w)
    for a in w2:
        for b in w2:
            add("++", (a, b), w_concat, a, b)
            add("contains", (a, b), w_contains, a, b)
            add("prefixof", (a, b), w_prefixof, a, b)
            add("suffixof", (a, b), w_suffixof, a, b)
            add("<", (a, b), w_lt, a, b)
            add("<=", (a, b), w_le, a, b)
    for a in w2:
        for b in w2:
            for i in ints:
                add("indexof", (a, b, i), w_indexof, a, b, i)
    for a in w2:
        for b in w2:
            for c in w2:
                add("replace", (a, b, c), w_replace, a, b, c)
                add("replace_all", (a, b, c), w_replace_all, a, b, c)
    rows.extend(boundary_rows())
    seen = set()
    out = []
    for row in rows:
        if row not in seen:
            seen.add(row)
            out.append(row)
    return out

# --- SMT-LIB rendering and table fields --------------------------------------


def _esc(c):
    # printable ASCII (space..tilde) prints raw; quote/backslash must escape.
    if 0x20 <= c <= 0x7e and c not in (0x22, 0x5c):
        return chr(c)
    return "\\u{%x}" % c


def word_term(w):
    return '"' + "".join(_esc(c) for c in w) + '"'


def render_arg(a):
    if isinstance(a, int):
        return str(a)
    return word_term(a)


def op_term(op, args):
    return "(%s %s)" % (OP_NAMES[op], " ".join(render_arg(a) for a in args))


def render_expected(v):
    if isinstance(v, bool):
        return "true" if v else "false"
    if isinstance(v, int):
        return str(v)
    return word_term(v)


def word_field(w):
    return "[" + ",".join(str(c) for c in w) + "]"


def args_field(args):
    return " ".join(word_field(a) if isinstance(a, tuple) else str(a)
                    for a in args)


def expected_field(v):
    if isinstance(v, bool):
        return "true" if v else "false"
    if isinstance(v, int):
        return str(v)
    return word_field(v)


def parse_word_field(field):
    if field in ("", "[]"):
        return ()
    return tuple(int(x) for x in field.strip("[]").split(","))


def parse_value_field(field):
    if field.startswith("["):
        return parse_word_field(field)
    if field == "true":
        return True
    if field == "false":
        return False
    return int(field)


def parse_args_field(field):
    return tuple(parse_value_field(tok) for tok in field.split())


def build_smt(rows):
    lines = ["(set-logic QF_S)"]
    for r in rows:
        op = r["op"]
        args = parse_args_field(r["args"])
        expected = parse_value_field(r["expected"])
        eq = "(= %s %s)" % (op_term(op, args), render_expected(expected))
        lines += ["(push)", "(assert %s)" % eq, "(check-sat)", "(pop)"]
        lines += ["(push)", "(assert (not %s))" % eq, "(check-sat)", "(pop)"]
    return "\n".join(lines) + "\n"


def header_lines(nrows, info):
    cvc5_ver, cvc5_sha = info.get("cvc5", ("unknown", "none"))
    z3_ver, z3_sha = info.get("z3", ("unknown", "none"))
    return [
        "# schema strings-reference-vectors v1",
        "# tool_sha256 " + hashlib.sha256(TOOL_PATH.read_bytes()).hexdigest(),
        "# seed %d" % SEED,
        "# alphabet 0x30 0x31 0x41",
        "# word_sets length<=3: len,at,substr,to_int,to_code,is_digit; length<=2: ++,contains,prefixof,suffixof,<,<=,indexof,replace,replace_all",
        "# int_range -2..5",
        "# cvc5_version " + cvc5_ver,
        "# cvc5_bin_sha256 " + cvc5_sha,
        "# cvc5_flags " + " ".join(CVC5_FLAGS),
        "# z3_version " + z3_ver,
        "# z3_bin_sha256 " + z3_sha,
        "# z3_flags (none)",
        "# rows %d" % nrows,
        "# arg_format words are [c1,c2,...] decimal code points; integers are decimal; expected is a word [..], a decimal int, true, or false",
    ]


def read_fixture(path):
    lines = Path(path).read_text().splitlines()
    i = 0
    while i < len(lines) and lines[i].startswith("#"):
        i += 1
    header, colheader = lines[:i], lines[i]
    rows = []
    for ln in lines[i + 1:]:
        if not ln.strip():
            continue
        rows.append(dict(zip(COLUMNS, ln.split("\t"))))
    return header, colheader, rows


def write_fixture(path, header, colheader, rows, info):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    header = header_lines(len(rows), info)
    lines = header + [colheader]
    for r in rows:
        lines.append("%s\t%s\t%s\t%s\t%s" %
                     (r["op"], r["args"], r["expected"],
                      r.get("cvc5", ""), r.get("z3", "")))
    path.write_text("\n".join(lines) + "\n")

# --- confirmation -------------------------------------------------------------


def run_solver(solver, flags, smt_text, workdir, tag, runner, cpu_set):
    """One solver over an incremental push/pop file; the result tokens in
    check-sat order, plus whether the process timed out."""
    workdir = Path(workdir)
    workdir.mkdir(parents=True, exist_ok=True)
    smt_file = workdir / ("%s.smt2" % tag)
    smt_file.write_text(smt_text)
    inner = "ulimit -v %d; exec %s %s %s" % (MEM_KB, solver, " ".join(flags),
                                             str(smt_file))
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
    timed_out = proc.returncode == 124
    return tokens, timed_out


def default_workdir():
    return Path(tempfile.gettempdir()) / "string_reference_vectors"


def _verdict(a, b):
    """'true' when asserting the expectation is sat and its negation unsat;
    '' when a result is missing, unknown, or timed out; 'false' on a
    disagreement (the expectation contradicted)."""
    if a is None or b is None:
        return ""
    if a == "unknown" or b == "unknown":
        return ""
    if a == "sat" and b == "unsat":
        return "true"
    return "false"


def confirm(path, workdir=None, cvc5_arg=None, z3_arg=None,
            runner_arg=None, cpu_arg=None, limit=None):
    path = Path(path)
    header, colheader, rows = read_fixture(path)
    workdir = Path(workdir) if workdir else default_workdir()
    runner = resolve_runner(runner_arg)
    cpu = resolve_cpu(cpu_arg)
    if limit:
        rows = rows[:limit]
    info = {}
    for name, binpath, flags in solver_specs(cvc5_arg, z3_arg):
        info[name] = solver_identity(name, binpath, runner, cpu)
        for start in range(0, len(rows), CHUNK):
            batch = rows[start:start + CHUNK]
            tokens, _timed = run_solver(binpath, flags, build_smt(batch),
                                        workdir, "%s_%d" % (name, start),
                                        runner, cpu)
            for i, r in enumerate(batch):
                a = tokens[2 * i] if 2 * i < len(tokens) else None
                b = tokens[2 * i + 1] if 2 * i + 1 < len(tokens) else None
                r[name] = _verdict(a, b)
    write_fixture(path, header, colheader, rows, info)
    return _summary(rows)


def _summary(rows):
    out = {"rows": len(rows)}
    for name in ("cvc5", "z3"):
        out["confirmed_%s" % name] = sum(1 for r in rows if r.get(name) == "true")
        out["unanswered_%s" % name] = sum(1 for r in rows if r.get(name) == "")
        out["disagreements_%s" % name] = [
            {"op": r["op"], "args": r["args"], "expected": r["expected"]}
            for r in rows if r.get(name) == "false"]
    return out


def generate(path, cvc5_arg=None, z3_arg=None):
    rows = gen_rows()
    info = {}
    for name, binpath, _flags in solver_specs(cvc5_arg, z3_arg, required=False):
        info[name] = solver_identity(name, binpath, None, None)
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    lines = header_lines(len(rows), info)
    lines.append("op\targs\texpected\tcvc5\tz3")
    for op, args, expected in rows:
        lines.append("%s\t%s\t%s\t\t" %
                     (op, args_field(args), expected_field(expected)))
    path.write_text("\n".join(lines) + "\n")
    return len(rows)

# --- offline self-test ---------------------------------------------------------


def selftest():
    rows = gen_rows()
    errors = []
    for op, args, expected in rows:
        if op not in OP_NAMES:
            errors.append("unknown op %r" % (op,))
            continue
        if eval_op(op, args) != expected:
            errors.append("recompute mismatch: op %r args %r" % (op, args))
        if parse_args_field(args_field(args)) != args:
            errors.append("args round-trip: op %r args %r" % (op, args))
        if parse_value_field(expected_field(expected)) != expected:
            errors.append("expected round-trip: op %r" % (op,))
    # Hand values written out, each a distinct decision.
    assert w_at((0x61, 0x62, 0x61), 1) == (0x62,)
    assert w_at((0x61, 0x62, 0x61), -1) == ()
    assert w_at((0x61, 0x62, 0x61), 3) == ()
    assert w_substr((0x61, 0x62, 0x61), 1, 2) == (0x62, 0x61)
    assert w_substr((0x61, 0x62, 0x61), -1, 1) == ()
    assert w_substr((0x61, 0x62, 0x61), 0, 0) == ()
    assert w_indexof((0x61, 0x62, 0x61), (), 3) == 3
    assert w_indexof((0x61, 0x62, 0x61), (), 4) == -1
    assert w_indexof((0x61, 0x62, 0x61), (0x61,), 1) == 2
    assert w_replace((0x61, 0x61, 0x61), (0x61, 0x61,), (0x62,)) == (0x62, 0x61)
    assert w_replace((0x61, 0x62), (), (0x58,)) == (0x58, 0x61, 0x62)
    assert w_replace_all((0x61, 0x61, 0x61), (0x61, 0x61,), (0x62,)) == (0x62, 0x61)
    assert w_replace_all((0x61, 0x62), (0x62,), (0x61, 0x62)) == (0x61, 0x61, 0x62)
    assert w_replace_all((0x61, 0x62), (), (0x58,)) == (0x61, 0x62)
    assert w_to_int((0x30, 0x30, 0x30, 0x37)) == 7
    assert w_to_int(()) == -1
    assert w_to_int((0x2d, 0x31)) == -1
    assert w_to_int((0x2480, 0x31)) == -1
    assert w_from_int(-1) == ()
    assert w_from_int(0) == (0x30,)
    assert w_to_code(()) == -1
    assert w_to_code((0x61, 0x62)) == -1
    assert w_to_code((0x61,)) == 0x61
    assert w_from_code(0x30000) == ()
    assert w_from_code(0x2FFFF) == (0x2FFFF,)
    assert w_is_digit((0x31,)) is True
    assert w_is_digit((0x41,)) is False
    assert w_is_digit(()) is False
    assert w_is_digit((0x30, 0x31,)) is False
    assert w_is_digit((0x2480,)) is False
    assert w_lt((0x10000,), (0x10001,)) is True
    assert w_lt((0x41,), (0x41, 0x42,)) is True
    assert w_prefixof((0x61,), (0x61, 0x62,)) is True
    assert w_suffixof((0x62,), (0x61, 0x62,)) is True
    assert w_contains((0x61, 0x62), ()) is True
    print("selftest: %d rows, %d errors" % (len(rows), len(errors)))
    for e in errors[:20]:
        print("   ", e)
    return len(errors)


def main(argv=None):
    parser = argparse.ArgumentParser(
        description="Independent string/integer reference vectors")
    parser.add_argument("--generate", metavar="PATH",
                        help="write ground rows with blank solver cells")
    parser.add_argument("--confirm", metavar="PATH",
                        help="confirm every row by cvc5 and Z3")
    parser.add_argument("--selftest", action="store_true",
                        help="recompute expected values, no solver")
    parser.add_argument("--cvc5")
    parser.add_argument("--z3")
    parser.add_argument("--runner")
    parser.add_argument("--cpu-set")
    parser.add_argument("--workdir")
    parser.add_argument("--limit", type=int, default=None)
    a = parser.parse_args(argv)
    if a.selftest:
        sys.exit(selftest())
    if a.generate:
        print("generate: %d rows -> %s" % (generate(a.generate, a.cvc5, a.z3),
                                           a.generate))
    if a.confirm:
        s = confirm(a.confirm, a.workdir, a.cvc5, a.z3, a.runner, a.cpu_set,
                    a.limit)
        print(json.dumps(s, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
