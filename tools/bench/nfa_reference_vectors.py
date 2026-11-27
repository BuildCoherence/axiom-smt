#!/usr/bin/env python3
"""Independent reference vectors for regular-language membership.

Builds a deterministic corpus of SMT-LIB regular expressions and words,
computes the expected membership -- and, only where provably exact, the
expected emptiness -- with an independent structural evaluator, writes a TSV
fixture, confirms the values against cvc5 and Z3, and re-checks the expected
values offline (no solver).

The tracked fixture holds only the rows a solver answered: the seeded
membership sample plus every emptiness row.  The full membership table is
available on demand with --full.  Solvers are located by AXIOM_BENCH_CVC5 /
AXIOM_BENCH_Z3 (or --cvc5 / --z3); there is no machine-specific default, and
the fixture header names each solver binary by the sha256 of its file.

The evaluator is the source of the "expected" column.  It is written as plain
structural recursion with a position dynamic program for Kleene star, so that
a nullable operand cannot loop.  It never imports or re-uses the automaton
library under test.

Modes:
  generate   write the tracked fixture (expected column only; solver blank)
  confirm    run cvc5 and Z3, fill/verify the solver columns of those rows
  check      no solver: recompute every expected value and the row set
  flip-check flip 3 expected values and show the solvers detect each one
"""

import argparse
import hashlib
import json
import os
import itertools
import random
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent

# --- pinned reference solvers (resolved from env / arguments; no machine path) ---
# Solvers are located by AXIOM_BENCH_CVC5 / AXIOM_BENCH_Z3 (or --cvc5 / --z3);
# there is no machine-specific default.  The optional run wrapper and CPU
# affinity come from AXIOM_SMT_RUNNER / AXIOM_CPU_SET (or --runner / --cpu-set).
# The fixture header names each solver binary by the sha256 of its file.
CVC5_FLAGS = ["-L", "smt2.6", "--incremental", "--no-type-checking",
              "--no-interactive", "--use-portfolio"]
Z3_FLAGS = []
RUN_TIMEOUT = 60
MEM_KB = 16000000
TOOL_PATH = Path(__file__).resolve()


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


def _version_argv(path, runner, cpu_set):
    argv = []
    if cpu_set:
        argv += ["taskset", "-c", cpu_set]
    argv += ["timeout", "-s", "KILL", "15"]
    if runner:
        argv += [runner]
    argv += [path, "--version"]
    return argv


def solver_version(path, runner, cpu_set):
    try:
        proc = subprocess.run(_version_argv(path, runner, cpu_set),
                              capture_output=True, text=True, timeout=20)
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
    """(version, binary_sha256) for a resolved solver, or ('unknown','none')."""
    if not path:
        return ("unknown", "none")
    sha = hashlib.sha256(Path(path).read_bytes()).hexdigest()
    return (solver_version(path, runner, cpu_set), sha)


def solver_specs(cvc5_arg, z3_arg):
    return [("cvc5", resolve_solver("cvc5", cvc5_arg), CVC5_FLAGS),
            ("z3", resolve_solver("z3", z3_arg), Z3_FLAGS)]


DEFAULT_SOLVER_INFO = {"cvc5": ("unknown", "none"), "z3": ("unknown", "none")}

# --- deterministic seeds and sizes ---
CORPUS_SEED = 20261012
WORD_SEED = 3377
SAMPLE_N = 3000
MEMBERSHIP_CAP = 300000
WORDS_PER_EXPR = 40
CONFIRM_SAMPLE = 4000
EMPTINESS_CHUNK = 100
MEMBERSHIP_CHUNK = 200

# --- alphabets ---
# ASCII corpus words are drawn from code point 0 (NUL), 'a' (0x61) and 'b' (0x62).
A_ASCII = (0x00, 0x61, 0x62)
A_UNICODE = (0x00, 0xD7FF, 0xD800, 0xDFFF, 0xE000, 0xFFFF, 0x10000, 0x2FFFF)
# --- SMT-LIB printing ---

def _esc(c):
    # printable ASCII (space..tilde) prints raw; quote/backslash must escape.
    if 0x20 <= c <= 0x7e and c not in (0x22, 0x5c):
        return chr(c)
    return "\\u{%x}" % c

def wordstr(w):
    return '"' + "".join(_esc(c) for c in w) + '"'

def charstr(c):
    return wordstr((c,))

def smte(r):
    """Render an expression tuple as the SMT-LIB regex term accepted by the
    pinned solvers: re.++ is binary concatenation, re.+ is unary one-or-more."""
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
        return "(re.range %s %s)" % (wordstr(r[1]), wordstr(r[2]))
    if t == "union":
        return "(re.union %s %s)" % (smte(r[1]), smte(r[2]))
    if t == "concat":
        return "(re.++ %s %s)" % (smte(r[1]), smte(r[2]))
    if t == "star":
        return "(re.* %s)" % smte(r[1])
    if t == "plus":
        return "(re.+ %s)" % smte(r[1])
    if t == "opt":
        return "(re.opt %s)" % smte(r[1])
    if t == "inter":
        return "(re.inter %s %s)" % (smte(r[1]), smte(r[2]))
    if t == "comp":
        return "(re.comp %s)" % smte(r[1])
    if t == "diff":
        return "(re.diff %s %s)" % (smte(r[1]), smte(r[2]))
    if t == "power":
        return "((_ re.^ %d) %s)" % (r[2], smte(r[1]))
    if t == "loop":
        return "((_ re.loop %d %d) %s)" % (r[2], r[3], smte(r[1]))
    raise ValueError("unknown expression node %r" % (t,))

FIXTURE = HERE.parents[1] / "crates/axiom-smt/tests" / "fixtures" / "nfa" / "reference-vectors.tsv"
COLUMNS = ["kind", "expr", "word", "expected", "cvc5", "z3"]
INF = 10 ** 9  # unbounded max-length sentinel (larger than any bound we test)
# --- membership evaluator (independent; plain recursion + star DP) ---
# A word is a tuple of integer code points.  An expression is a nested tuple
# whose head is the operator name.  plus/power/loop are evaluated by reducing
# to the core operators so their semantics ride on the same split and star
# definitions.  The memo is per (expression, word-substring).

_MEMO = {}

def mem(r, s):
    """Is the word s (tuple of code points) a member of the language of r?"""
    key = (r, s)
    hit = _MEMO.get(key)
    if hit is not None:
        return hit
    res = _mem(r, s)
    _MEMO[key] = res
    return res

def _mem(r, s):
    t = r[0]
    if t == "none":
        return False
    if t == "all":
        return True
    if t == "allchar":
        return len(s) == 1
    if t == "tore":
        return s == r[1]
    if t == "range":
        return (len(r[1]) == 1 and len(r[2]) == 1 and len(s) == 1
                and r[1][0] <= s[0] <= r[2][0])
    if t == "union":
        return mem(r[1], s) or mem(r[2], s)
    if t == "inter":
        return mem(r[1], s) and mem(r[2], s)
    if t == "comp":
        return not mem(r[1], s)
    if t == "diff":
        return mem(r[1], s) and not mem(r[2], s)
    if t == "opt":
        return len(s) == 0 or mem(r[1], s)
    if t == "concat":
        a, b = r[1], r[2]
        for k in range(len(s) + 1):
            if mem(a, s[:k]) and mem(b, s[k:]):
                return True
        return False
    if t == "star":
        return _star(r[1], s)
    if t == "plus":
        return mem(("concat", r[1], ("star", r[1])), s)
    if t == "power":
        a, n = r[1], r[2]
        if n == 0:
            return len(s) == 0
        return mem(("concat", a, ("power", a, n - 1)), s)
    if t == "loop":
        a, lo, hi = r[1], r[2], r[3]
        if lo > hi:
            return False
        for k in range(lo, hi + 1):
            if mem(("power", a, k), s):
                return True
        return False
    raise ValueError("unknown expression node %r" % (t,))

def _star(a, s):
    """s in a* : empty, or a non-empty prefix in a and the rest in a*.
    The prefix is non-empty, so a nullable a cannot loop."""
    n = len(s)
    f = [False] * (n + 1)
    f[n] = True
    for k in range(n - 1, -1, -1):
        for m in range(k + 1, n + 1):
            if f[m] and mem(a, s[k:m]):
                f[k] = True
                break
    return f[0]
# --- emptiness (exact only where the bounded enumeration is complete) ---

def max_len(r):
    """Upper bound on the length of a word in the language of r.
    Returns -1 when the language is provably empty, INF when unbounded, else an
    integer length bound."""
    t = r[0]
    if t == "none":
        return -1
    if t == "all":
        return INF
    if t == "allchar":
        return 1
    if t == "tore":
        return len(r[1])
    if t == "range":
        return (1 if len(r[1]) == 1 and len(r[2]) == 1 and r[1][0] <= r[2][0]
                else -1)
    if t == "union":
        return max(max_len(r[1]), max_len(r[2]))
    if t == "concat":
        la, lb = max_len(r[1]), max_len(r[2])
        if la < 0 or lb < 0:
            return -1
        return INF if (la == INF or lb == INF) else la + lb
    if t == "star":
        return INF if max_len(r[1]) >= 1 else 0
    if t == "plus":
        la = max_len(r[1])
        return INF if la >= 1 else (0 if la == 0 else -1)
    if t == "opt":
        return max(0, max_len(r[1]))
    if t == "inter":
        la, lb = max_len(r[1]), max_len(r[2])
        if la < 0 or lb < 0:
            return -1
        if la == INF:
            return INF if lb == INF else lb
        if lb == INF:
            return INF
        return min(la, lb)
    if t == "comp":
        return -1 if r[1] == ("all",) else INF
    if t == "diff":
        return max_len(r[1])
    if t == "power":
        if r[2] == 0:
            return 0
        la = max_len(r[1])
        return -1 if la < 0 else (INF if la == INF else r[2] * la)
    if t == "loop":
        a, lo, hi = r[1], r[2], r[3]
        if lo > hi:
            return -1
        la = max_len(a)
        if la < 0:
            return 0 if lo == 0 else -1
        return INF if la == INF else hi * la
    raise ValueError("unknown expression node %r" % (t,))

def _interval_subset(lo, hi):
    # [lo, hi] is contained in the sparse ASCII alphabet only if it is narrow.
    if hi - lo > 2:
        return False
    return all(c in A_ASCII for c in range(lo, hi + 1))

def charset_bounded(r):
    """True iff every word in the language of r uses only code points 0,a,b."""
    t = r[0]
    if t == "none":
        return True
    if t == "all" or t == "allchar":
        return False
    if t == "tore":
        return all(c in A_ASCII for c in r[1])
    if t == "range":
        if len(r[1]) != 1 or len(r[2]) != 1:
            return True
        return (_interval_subset(r[1][0], r[2][0])
                if r[1][0] <= r[2][0] else True)
    if t == "comp":
        return r[1] == ("all",)
    if t == "diff":
        return charset_bounded(r[1])
    if t == "inter":
        return charset_bounded(r[1]) or charset_bounded(r[2])
    if t in ("union", "concat"):
        return charset_bounded(r[1]) and charset_bounded(r[2])
    return charset_bounded(r[1])  # star, plus, opt, power, loop

def expected_emptiness(r, words):
    """'empty', 'nonempty' or '' (blank).  Filled only where the length<=4
    enumeration over words is provably complete, i.e. max_len<=4 and the whole
    language is over {0,a,b}; then a witness word is decisive."""
    ml = max_len(r)
    if ml in (-1, 0, 1, 2, 3, 4) and (charset_bounded(r) or ml == 0):
        for w in words:
            if mem(r, w):
                return "nonempty"
        return "empty"
    return ""
# --- corpus generation (depth <= 2 over the fixed atoms and operators) ---

ATOMS = [
    ("none",),
    ("all",),
    ("allchar",),
    ("tore", ()),
    ("tore", (97,)),
    ("tore", (98,)),
    ("tore", (97, 98)),
    ("range", (97,), (98,)),
]
UNARY = [
    ("star", lambda c: ("star", c)),
    ("plus", lambda c: ("plus", c)),
    ("opt", lambda c: ("opt", c)),
    ("comp", lambda c: ("comp", c)),
    ("^0", lambda c: ("power", c, 0)),
    ("^2", lambda c: ("power", c, 2)),
    ("loop01", lambda c: ("loop", c, 0, 1)),
    ("loop12", lambda c: ("loop", c, 1, 2)),
    ("loop21", lambda c: ("loop", c, 2, 1)),
]
BINARY = [
    ("union", lambda a, b: ("union", a, b)),
    ("++", lambda a, b: ("concat", a, b)),
    ("inter", lambda a, b: ("inter", a, b)),
    ("diff", lambda a, b: ("diff", a, b)),
]

def _depth1():
    out = []
    seen = set(ATOMS)
    for _, f in UNARY:
        for a in ATOMS:
            if f(a) not in seen:
                seen.add(f(a)); out.append(f(a))
    for _, f in BINARY:
        for a in ATOMS:
            for b in ATOMS:
                if f(a, b) not in seen:
                    seen.add(f(a, b)); out.append(f(a, b))
    return out

def gen_universe():
    d1 = _depth1()
    c1 = ATOMS + d1
    out = list(c1)
    seen = set(c1)
    for _, f in UNARY:
        for c in c1:
            if f(c) not in seen:
                seen.add(f(c)); out.append(f(c))
    for _, f in BINARY:
        for c in c1:
            for d in c1:
                if f(c, d) not in seen:
                    seen.add(f(c, d)); out.append(f(c, d))
    return out

def variant_key(r):
    t = r[0]
    if t in ("none", "all", "allchar", "tore", "range"):
        return t
    if t == "power":
        return "^%d" % r[2]
    if t == "loop":
        return "loop%d_%d" % (r[2], r[3])
    return {"union": "union", "concat": "++", "star": "*", "plus": "+",
            "opt": "opt", "inter": "inter", "comp": "comp", "diff": "diff"}[t]

def root_op(r):
    v = variant_key(r)
    if v.startswith("^"):
        return "^"
    if v.startswith("loop"):
        return "loop"
    return v

def sample_corpus(universe):
    rng = random.Random(CORPUS_SEED)
    chosen = list(ATOMS)
    chosen_set = set(chosen)
    by_variant = {}
    for e in universe:
        if variant_key(e) in ("none", "all", "allchar", "tore", "range"):
            continue
        by_variant.setdefault(variant_key(e), []).append(e)
    for v in sorted(by_variant):
        members = by_variant[v]
        rng.shuffle(members)
        for e in members[:50]:
            if e not in chosen_set:
                chosen.append(e); chosen_set.add(e)
    rest = [e for e in universe if e not in chosen_set]
    rng.shuffle(rest)
    for e in rest[:SAMPLE_N - len(chosen)]:
        chosen.append(e); chosen_set.add(e)
    chosen.sort(key=smte)
    return chosen

def gen_unicode():
    cp = A_UNICODE
    T = lambda p: ("tore", (p,))
    R = lambda lo, hi: ("range", (lo,), (hi,))
    return [
        T(cp[0]), T(cp[1]), T(cp[2]), T(cp[3]),
        T(cp[4]), T(cp[5]), T(cp[6]), T(cp[7]),
        R(0, 0),
        R(cp[1], cp[2]),
        R(cp[2], cp[3]),
        R(cp[4], cp[5]),
        R(cp[5], cp[6]),
        R(cp[6], cp[7]),
        ("comp", T(cp[6])),
        ("comp", T(cp[0])),
        ("comp", R(cp[2], cp[3])),
        ("union", T(cp[1]), T(cp[2])),
        ("inter", R(cp[2], cp[3]), ("allchar",)),
        ("star", T(cp[2])),
        ("diff", ("allchar",), T(cp[6])),
        ("opt", T(cp[5])),
        ("concat", T(cp[5]), T(cp[6])),
        ("comp", ("all",)),
    ]
# --- words ---

def ascii_words():
    """Every word over {0, a, b} of length 0..4, ordered by length then code."""
    out = []
    for length in range(5):
        for tup in itertools.product(A_ASCII, repeat=length):
            out.append(tuple(tup))
    return out

def sample_ascii_words():
    """A seeded 40-word subset used for every ASCII expression, always
    including the empty word; every word of length <= 2 is kept whole."""
    rng = random.Random(WORD_SEED)
    by_len = {}
    for w in ascii_words():
        by_len.setdefault(len(w), []).append(w)
    pick = []
    for length in (0, 1, 2):
        pick.extend(by_len[length])
    rng.shuffle(by_len[3]); pick.extend(by_len[3][:12])
    rng.shuffle(by_len[4]); pick.extend(by_len[4][:15])
    pick.sort(key=lambda w: (len(w), w))
    assert len(pick) == WORDS_PER_EXPR
    return pick

def unicode_words():
    words = [(cp,) for cp in A_UNICODE]
    words += [(0xD7FF, 0xD800), (0xDFFF, 0xE000), (0xFFFF, 0x10000)]
    return words
# --- fixture generation ---

def word_field(w):
    return "[" + ",".join(str(c) for c in w) + "]"

def member_row(r, w):
    return {"kind": "member", "expr": smte(r), "word": word_field(w),
            "expected": "true" if mem(r, w) else "false", "cvc5": "", "z3": ""}

def empty_row(r, words):
    return {"kind": "empty", "expr": smte(r), "word": "",
            "expected": expected_emptiness(r, words), "cvc5": "", "z3": ""}

def build_rows(corpus, unilist, ascii_sample, uni_words, full_ascii):
    rows = []
    for r in corpus:
        for w in ascii_sample:
            rows.append(member_row(r, w))
        rows.append(empty_row(r, full_ascii))
    for r in unilist:
        for w in uni_words:
            rows.append(member_row(r, w))
        rows.append(empty_row(r, full_ascii))
    return rows

def tool_sha256():
    return hashlib.sha256(TOOL_PATH.read_bytes()).hexdigest()

def header_lines(rows, solver_info):
    n_expr = sum(1 for r in rows if r["kind"] == "empty")
    n_member = sum(1 for r in rows if r["kind"] == "member")
    cv5 = solver_info["cvc5"]
    z3 = solver_info["z3"]
    out = [
        "# schema nfa-reference-vectors v1",
        "# tool_sha256 %s" % tool_sha256(),
        "# corpus_seed %d" % CORPUS_SEED,
        "# word_seed %d" % WORD_SEED,
        "# cvc5_version %s" % cv5[0],
        "# cvc5_bin_sha256 %s" % cv5[1],
        "# cvc5_flags %s" % " ".join(CVC5_FLAGS),
        "# z3_version %s" % z3[0],
        "# z3_bin_sha256 %s" % z3[1],
        "# z3_flags %s" % (" ".join(Z3_FLAGS) or "(none)"),
        "# expressions %d" % n_expr,
        "# membership_rows %d" % n_member,
        "# emptiness_rows %d" % n_expr,
        "# word_format json array of decimal code points; [] is the empty word; "
        "empty rows leave word blank",
    ]
    return out


def write_fixture(path, rows, solver_info=DEFAULT_SOLVER_INFO):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    lines = header_lines(rows, solver_info) + ["\t".join(COLUMNS)]
    for row in rows:
        lines.append("\t".join(row[c] for c in COLUMNS))
    path.write_text("\n".join(lines) + "\n")


def generate(path=FIXTURE, full=False, cvc5_arg=None, z3_arg=None):
    corpus = sample_corpus(gen_universe())
    unilist = gen_unicode()
    rows = build_rows(corpus, unilist, sample_ascii_words(), unicode_words(),
                      ascii_words())
    if not full:
        rows = tracked_rows(rows)
    _MEMO.clear()
    runner = resolve_runner(None)
    cpu = resolve_cpu(None)
    solver_info = {
        "cvc5": solver_identity("cvc5", resolve_solver("cvc5", cvc5_arg,
                                                       required=False),
                                runner, cpu),
        "z3": solver_identity("z3", resolve_solver("z3", z3_arg,
                                                   required=False),
                              runner, cpu),
    }
    write_fixture(path, rows, solver_info)
    n_expr = len(corpus) + len(unilist)
    n_member = sum(1 for r in rows if r["kind"] == "member")
    return {"expressions": n_expr, "membership_rows": n_member,
            "emptiness_rows": n_expr, "full": full,
            "corpus": len(corpus), "unicode": len(unilist)}
# --- confirmation (pinned cvc5 and Z3) ---

def root_op_from_smt(s):
    s = s.strip()
    if s.startswith("((_ re.loop"):
        return "loop"
    if s.startswith("((_ re.^"):
        return "^"
    if s.startswith("(re.union"):
        return "union"
    if s.startswith("(re.++"):
        return "++"
    if s.startswith("(re.*"):
        return "*"
    if s.startswith("(re.+"):
        return "+"
    if s.startswith("(re.opt"):
        return "opt"
    if s.startswith("(re.inter"):
        return "inter"
    if s.startswith("(re.comp"):
        return "comp"
    if s.startswith("(re.diff"):
        return "diff"
    if s.startswith("(re.range"):
        return "range"
    if s.startswith("(str.to_re"):
        return "tore"
    if s == "re.none":
        return "none"
    if s == "re.all":
        return "all"
    if s == "re.allchar":
        return "allchar"
    return "?"

def select_confirm_sample(member_rows, sample=CONFIRM_SAMPLE):
    """Stratified membership sample: every non-empty (root, expected) cell is
    represented with a seeded floor, then a proportional fill to the requested
    size.  Every root operator and both expected values therefore appear."""
    rng = random.Random(CORPUS_SEED + 1)
    cells = {}
    for r in member_rows:
        cells.setdefault((root_op_from_smt(r["expr"]), r["expected"]), []).append(r)
    total = sum(len(v) for v in cells.values())
    if total <= sample:
        return list(member_rows)
    keys = sorted(cells)
    sizes = [len(cells[k]) for k in keys]
    floor = min(40, sample // len(keys))
    alloc = [min(floor, s) for s in sizes]
    remaining = sample - sum(alloc)
    raw = [remaining * s / total for s in sizes]
    for i in range(len(keys)):
        alloc[i] = min(sizes[i], alloc[i] + int(raw[i]))
    leftover = remaining - sum(int(raw[i]) for i in range(len(keys)))
    for i in sorted(range(len(keys)), key=lambda j: -(raw[j] - int(raw[j]))):
        if leftover <= 0:
            break
        if alloc[i] < sizes[i]:
            alloc[i] += 1
            leftover -= 1
    out = []
    for i, k in enumerate(keys):
        v = list(cells[k])
        rng.shuffle(v)
        out.extend(v[:alloc[i]])
    return out[:sample]


def tracked_rows(full_rows):
    """The seeded membership sample plus every emptiness row, original order.
    Uses the same seeded sample confirm uses, so generate and confirm agree
    on which membership rows exist."""
    member = [r for r in full_rows if r["kind"] == "member"]
    keep = set(id(r) for r in select_confirm_sample(member, CONFIRM_SAMPLE))
    return [r for r in full_rows
            if r["kind"] == "empty" or id(r) in keep]

def build_membership_smt(rows):
    lines = ["(set-logic QF_S)"]
    for r in rows:
        assert_f = "(str.in_re %s %s)" % (wordstr(_parse_word(r["word"])), r["expr"])
        lines += ["(push)", "(assert %s)" % assert_f, "(check-sat)", "(pop)"]
        lines += ["(push)", "(assert (not %s))" % assert_f, "(check-sat)", "(pop)"]
    return "\n".join(lines) + "\n"

def build_emptiness_smt(rows):
    lines = ["(set-logic QF_S)", "(declare-const x String)"]
    for r in rows:
        lines += ["(push)", "(assert (str.in_re x %s))" % r["expr"],
                  "(check-sat)", "(pop)"]
    return "\n".join(lines) + "\n"

def _parse_word(field):
    if field in ("", "[]"):
        return ()
    return tuple(int(x) for x in field.strip("[]").split(","))

def run_solver(solver, flags, smt_text, workdir, tag, runner, cpu_set):
    """Run one solver over an incremental push/pop file.  Returns the list of
    result tokens (sat/unsat/unknown) in check-sat order, plus whether it
    timed out."""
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
    return Path(tempfile.gettempdir()) / "nfa_reference_vectors"

def _membership_verdict(a, b):
    if a is None or b is None:
        return "unverified"
    if a == "unknown" or b == "unknown":
        return "unverified"
    if {a, b} == {"sat", "unsat"}:
        return "true" if a == "sat" else "false"
    return "unverified"  # inconsistent: both sat or both unsat

def _emptiness_verdict(token):
    if token is None or token == "unknown":
        return "unverified"
    return "nonempty" if token == "sat" else "empty"

def _run_batches(rows, solver, flags, kind, workdir, runner, cpu_set):
    chunk = MEMBERSHIP_CHUNK if kind == "member" else EMPTINESS_CHUNK
    build = build_membership_smt if kind == "member" else build_emptiness_smt
    for start in range(0, len(rows), chunk):
        batch = rows[start:start + chunk]
        tokens, timed_out = run_solver(solver, flags, build(batch),
                                       workdir, "%s_%d" % (kind, start),
                                       runner, cpu_set)
        if kind == "member":
            for i, r in enumerate(batch):
                a = tokens[2 * i] if 2 * i < len(tokens) else None
                b = tokens[2 * i + 1] if 2 * i + 1 < len(tokens) else None
                r["__verdict"] = _membership_verdict(a, b)
        else:
            for i, r in enumerate(batch):
                r["__verdict"] = _emptiness_verdict(tokens[i]
                                                    if i < len(tokens) else None)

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

def confirm(path=FIXTURE, workdir=None, sample=CONFIRM_SAMPLE,
            cvc5_arg=None, z3_arg=None, runner_arg=None, cpu_arg=None):
    path = Path(path)
    header, colheader, rows = read_fixture(path)
    workdir = Path(workdir) if workdir else default_workdir()
    runner = resolve_runner(runner_arg)
    cpu = resolve_cpu(cpu_arg)
    member_rows = [r for r in rows if r["kind"] == "member"]
    empty_rows = [r for r in rows if r["kind"] == "empty"]
    sample_rows = select_confirm_sample(member_rows, sample)
    sample_set = set(id(r) for r in sample_rows)
    solver_info = {}
    for name, binpath, flags in solver_specs(cvc5_arg, z3_arg):
        solver_info[name] = solver_identity(name, binpath, runner, cpu)
        _run_batches(sample_rows, binpath, flags, "member", workdir,
                    runner, cpu)
        for r in sample_rows:
            r[name] = r.pop("__verdict")
        _run_batches(empty_rows, binpath, flags, "empty", workdir, runner, cpu)
        for r in empty_rows:
            r[name] = r.pop("__verdict")
    write_fixture(path, rows, solver_info)
    return _confirm_summary(rows, sample_set)

def _confirm_summary(rows, sample_set):
    out = {"membership_confirmed": 0, "membership_cvc5_agree": 0,
           "membership_z3_agree": 0, "membership_unverified_cvc5": 0,
           "membership_unverified_z3": 0, "disagreements": [],
           "emptiness_confirmed": 0, "emptiness_cvc5_agree": 0,
           "emptiness_z3_agree": 0, "emptiness_unverified_cvc5": 0,
           "emptiness_unverified_z3": 0, "emptiness_expected_blank": 0}
    for r in rows:
        if r["kind"] == "member":
            if id(r) not in sample_set:
                continue
            out["membership_confirmed"] += 1
            for name in ("cvc5", "z3"):
                v = r[name]
                if v == "unverified":
                    out["membership_unverified_%s" % name] += 1
                elif v == r["expected"]:
                    out["membership_%s_agree" % name] += 1
                else:
                    out["disagreements"].append(
                        ("member", r["expr"], r["word"], r["expected"], name, v))
        elif r["kind"] == "empty":
            out["emptiness_confirmed"] += 1
            if r["expected"] == "":
                out["emptiness_expected_blank"] += 1
                continue
            for name in ("cvc5", "z3"):
                v = r[name]
                if v == "unverified":
                    out["emptiness_unverified_%s" % name] += 1
                elif v == r["expected"]:
                    out["emptiness_%s_agree" % name] += 1
                else:
                    out["disagreements"].append(
                        ("empty", r["expr"], "", r["expected"], name, v))
    return out
# --- offline check (recompute expected values and row-set integrity) ---

def canonical_rows(full=False):
    corpus = sample_corpus(gen_universe())
    unilist = gen_unicode()
    rows = build_rows(corpus, unilist, sample_ascii_words(), unicode_words(),
                      ascii_words())
    if not full:
        rows = tracked_rows(rows)
    _MEMO.clear()
    return rows

def check(path=FIXTURE, full=False):
    """No solver.  Regenerates the expected rows and compares them to the
    fixture: every stored expected value must match the evaluator, and the row
    set must have no missing or duplicated (kind, expr, word) entries."""
    canon = {}
    for r in canonical_rows(full=full):
        canon[(r["kind"], r["expr"], r["word"])] = r["expected"]
    _, _, rows = read_fixture(path)
    errors = []
    seen = set()
    for r in rows:
        key = (r["kind"], r["expr"], r["word"])
        if key in seen:
            errors.append(("duplicate", key))
        seen.add(key)
        if key not in canon:
            errors.append(("unexpected", key))
        elif canon[key] != r["expected"]:
            errors.append(("mismatch", key, "stored=%s recomputed=%s"
                           % (r["expected"], canon[key])))
    for key in canon:
        if key not in seen:
            errors.append(("missing", key))
    return errors

# --- flip check: prove a wrong expected value would be caught ---

def flip_check(path=FIXTURE, workdir=None, cvc5_arg=None, z3_arg=None,
               runner_arg=None, cpu_arg=None):
    path = Path(path)
    _, _, rows = read_fixture(path)
    member = [r for r in rows if r["kind"] == "member"
              and r.get("cvc5") in ("true", "false")]
    rng = random.Random(CORPUS_SEED + 7)
    picked = rng.sample(member, 3)
    for r in picked:
        r["expected"] = "false" if r["expected"] == "true" else "true"
    workdir = Path(workdir) if workdir else default_workdir()
    runner = resolve_runner(runner_arg)
    cpu = resolve_cpu(cpu_arg)
    detected = {}
    for name, binpath, flags in solver_specs(cvc5_arg, z3_arg):
        _run_batches(picked, binpath, flags, "member", workdir, runner, cpu)
        for r in picked:
            r[name] = r.pop("__verdict")
        detected[name] = sum(1 for r in picked if r[name] != r["expected"])
    return {"flipped": 3, "detected": detected,
            "rows": [[r["expr"], r["word"]] for r in picked]}

def main(argv=None):
    parser = argparse.ArgumentParser(
        description=__doc__.splitlines()[0])
    sub = parser.add_subparsers(dest="cmd", required=True)
    g = sub.add_parser("generate",
                       help="write the tracked fixture without solvers")
    g.add_argument("--out", default=str(FIXTURE))
    g.add_argument("--full", action="store_true",
                   help="write the full membership table (path outside the repo)")
    g.add_argument("--cvc5")
    g.add_argument("--z3")
    c = sub.add_parser("confirm", help="run cvc5 and Z3, fill/verify columns")
    c.add_argument("--in", dest="path", default=str(FIXTURE))
    c.add_argument("--workdir")
    c.add_argument("--sample", type=int, default=CONFIRM_SAMPLE)
    c.add_argument("--cvc5")
    c.add_argument("--z3")
    c.add_argument("--runner")
    c.add_argument("--cpu-set")
    k = sub.add_parser("check", help="offline recompute and row-set integrity")
    k.add_argument("--in", dest="path", default=str(FIXTURE))
    k.add_argument("--full", action="store_true")
    f = sub.add_parser("flip-check", help="flip 3 expected values, detect them")
    f.add_argument("--in", dest="path", default=str(FIXTURE))
    f.add_argument("--workdir")
    f.add_argument("--cvc5")
    f.add_argument("--z3")
    f.add_argument("--runner")
    f.add_argument("--cpu-set")
    args = parser.parse_args(argv)
    if args.cmd == "generate":
        print(json.dumps(generate(args.out, args.full, args.cvc5, args.z3),
                         indent=2, sort_keys=True))
    elif args.cmd == "confirm":
        print(json.dumps(confirm(args.path, args.workdir, args.sample,
                                 args.cvc5, args.z3, args.runner, args.cpu_set),
                         indent=2, sort_keys=True))
    elif args.cmd == "check":
        errors = check(args.path, args.full)
        if errors:
            print("CHECK FAILED: %d problem(s)" % len(errors))
            for e in errors[:20]:
                print("  %s %s" % (e[0], e[1]))
            sys.exit(1)
        print("CHECK OK (%d rows verified)" % _row_count(args.path))
    elif args.cmd == "flip-check":
        print(json.dumps(flip_check(args.path, args.workdir, args.cvc5,
                                    args.z3, args.runner, args.cpu_set),
                         indent=2, sort_keys=True))

def _row_count(path):
    _, _, rows = read_fixture(path)
    return len(rows)

if __name__ == "__main__":
    main()
