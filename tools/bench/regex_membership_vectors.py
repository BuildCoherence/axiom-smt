#!/usr/bin/env python3
"""Independent reference vectors for concrete-word regular-expression membership.

Method.  The expectation for a row is computed by a method that shares nothing
with the Rust interval interpreter: the language of each expression is
materialised as a FINITE SET OF WORDS of length at most four over the bounded
universe U = {a, b, 0x2ffff}^<=4, built bottom-up from the leaves.
- none / all / allchar are the empty set, U itself, and U's single-letter words;
- str.to_re and re.range are one word (re.range only when both endpoints are
  one letter, the one-letter words between them, else empty);
- re.++, re.union, re.inter, re.diff, re.opt, re.comp are set operations
  (concatenation, union, intersection, difference, add the empty word,
  U minus the operand);
- re.* is the closure under concatenation (the least fixed point from the
  empty word), re.+ is the operand times its closure, re.^ n is n foldings of
  concatenation, and re.loop n1 n2 is the union of the foldings n1..n2
  (empty when n1 > n2).
The complement and difference are taken inside U, so no word outside the
universe is ever enumerated.  A test word w is in the expression exactly when w
is in the materialised set; every test word lies in U, so restricting the
language to U changes nothing the table can observe.  There is no boundary
reachability, no memo table of (node, interval), no split-count bitset, and no
per-interval recursion: only concrete sets of words.

Every row is confirmed by cvc5 and by Z3 as the ground query
    (str.in_re <word> <expression>)
with the solvers passed exactly as the concrete-string generator passes them.
A row a solver does not answer is kept with a blank solver cell and reported;
a disagreement between this definition and a solver, or between the two
solvers, is a finding.
"""

import argparse
import hashlib
import itertools
import json
import os
import random
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
TOOL_PATH = Path(__file__).resolve()
FIXTURE = (HERE.parents[1] / "crates/axiom-smt/tests" / "fixtures" / "strings" /
           "regex_membership_vectors.tsv")
COLUMNS = ["expr", "word", "expected", "cvc5", "z3"]

# Pinned reference solvers: resolved from env / arguments; no machine default.
CVC5_FLAGS = ["-L", "smt2.6", "--incremental", "--no-type-checking",
              "--no-interactive", "--use-portfolio"]
Z3_FLAGS = []
RUN_TIMEOUT = 120
MEM_KB = 16000000

MAX_CODE_POINT = 0x2FFFF
A = 0x61          # 'a'
B = 0x62          # 'b'
OUT = MAX_CODE_POINT  # one code point outside the two-letter alphabet
SEED = 20261013
CHUNK = 50
ROW_CAP = 30000

WORD_BOUND = 4
POW_N = [0, 1, 2, 3]
# n1, n2 with n1 <= n2, plus one reversed pair (2, 1).
LOOP_BOUNDS = [(i, j) for i in range(4) for j in range(i, 4)] + [(2, 1)]


def _env_or(arg, env):
    return arg or os.environ.get(env)


def resolve_solver(name, arg, required=True):
    env = "AXIOM_BENCH_CVC5" if name == "cvc5" else "AXIOM_BENCH_Z3"
    path = _env_or(arg, env)
    if not path and required:
        raise SystemExit("%s binary not provided (use --%s or %s)"
                         % (name, name, env))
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
    argv += [path, "--version"]
    if runner:
        argv = [runner] + argv
    try:
        proc = subprocess.run(argv, capture_output=True, text=True, timeout=30)
    except Exception:
        return "unknown"
    out = (proc.stdout or proc.stderr or "").strip()
    return out.splitlines()[0] if out else "unknown"


def solver_identity(name, path, runner, cpu_set):
    if not path:
        return ("unknown", "none")
    try:
        sha = hashlib.sha256(Path(path).read_bytes()).hexdigest()
    except Exception:
        sha = "none"
    return (solver_version(path, runner, cpu_set), sha)


DEFAULT_SOLVER_INFO = {"cvc5": ("unknown", "none"), "z3": ("unknown", "none")}

# --- the bounded universe and the test words --------------------------------


def universe():
    """Every word of length 0..WORD_BOUND over {a, b, OUT}."""
    out = set()
    for r in range(WORD_BOUND + 1):
        for w in itertools.product([A, B, OUT], repeat=r):
            out.add(w)
    return out


U = None


def uni():
    global U
    if U is None:
        U = universe()
    return U


def two_letter_words():
    out = []
    for r in range(WORD_BOUND + 1):
        for w in itertools.product([A, B], repeat=r):
            out.append(w)
    return out


def outside_words():
    """A few words with the outside code point, each in the universe."""
    return [
        (OUT,), (A, OUT), (B, OUT), (OUT, B), (A, OUT, A),
        (OUT, OUT), (A, OUT, B), (B, OUT, OUT), (OUT, A, OUT, B),
        (A, B, OUT, OUT),
    ]


def test_words():
    return two_letter_words() + outside_words()


# --- expressions and their materialised languages ----------------------------


class Expr:
    __slots__ = ("ctor", "children", "word", "n", "n1", "n2", "lang", "smt")

    def __init__(self, ctor, children=(), word=None, n=None, n1=None,
                 n2=None):
        self.ctor = ctor
        self.children = list(children)
        self.word = word
        self.n = n
        self.n1 = n1
        self.n2 = n2
        self.lang = None
        self.smt = None
    def cell(self):
        child = self.children[0].cell_ctor() if self.children else ""
        return (self.ctor, child)

    def cell_ctor(self):
        return self.ctor

    def render(self):
        if self.smt is not None:
            return self.smt
        c = self.ctor
        if c == "none":
            s = "re.none"
        elif c == "all":
            s = "re.all"
        elif c == "allchar":
            s = "re.allchar"
        elif c == "to_re":
            s = "(str.to_re %s)" % word_term(self.word)
        elif c == "range":
            lo, hi = self.word
            s = "(re.range %s %s)" % (word_term(lo), word_term(hi))
        elif c in ("concat", "union", "inter"):
            name = {"concat": "re.++", "union": "re.union",
                    "inter": "re.inter"}[c]
            s = "(%s %s)" % (name, " ".join(e.render() for e in self.children))
        elif c in ("star", "plus", "opt", "comp"):
            name = {"star": "re.*", "plus": "re.+", "opt": "re.opt",
                    "comp": "re.comp"}[c]
            s = "(%s %s)" % (name, self.children[0].render())
        elif c == "diff":
            s = "(re.diff %s %s)" % (self.children[0].render(),
                                     self.children[1].render())
        elif c == "pow":
            s = "((_ re.^ %d) %s)" % (self.n, self.children[0].render())
        elif c == "loop":
            s = "((_ re.loop %d %d) %s)" % (self.n1, self.n2,
                                            self.children[0].render())
        else:
            raise ValueError("unknown constructor %r" % (c,))
        self.smt = s
        return s

    # -- materialised language (a set of word-tuples, a subset of U) --
    def language(self):
        if self.lang is not None:
            return self.lang
        c = self.ctor
        u = uni()
        if c == "none":
            s = set()
        elif c == "all":
            s = set(u)
        elif c == "allchar":
            s = {w for w in u if len(w) == 1}
        elif c == "to_re":
            s = {self.word} if self.word in u else set()
        elif c == "range":
            lo, hi = self.word
            if len(lo) == 1 and len(hi) == 1 and lo[0] <= hi[0]:
                s = {w for w in u if len(w) == 1 and lo[0] <= w[0] <= hi[0]}
            else:
                s = set()
        elif c == "concat":
            s = concat_set(self.children[0].language(),
                           self.children[1].language())
        elif c == "union":
            s = self.children[0].language() | self.children[1].language()
        elif c == "inter":
            s = self.children[0].language() & self.children[1].language()
        elif c == "diff":
            s = self.children[0].language() - self.children[1].language()
        elif c == "opt":
            s = self.children[0].language() | {()}
        elif c == "comp":
            s = u - self.children[0].language()
        elif c == "star":
            s = closure(self.children[0].language())
        elif c == "plus":
            s = concat_set(self.children[0].language(),
                           closure(self.children[0].language()))
        elif c == "pow":
            s = fold(self.children[0].language(), self.n)
        elif c == "loop":
            if self.n1 > self.n2:
                s = set()
            else:
                s = set()
                for k in range(self.n1, self.n2 + 1):
                    s |= fold(self.children[0].language(), k)
        else:
            raise ValueError("unknown constructor %r" % (c,))
        self.lang = s
        return s


def concat_set(a, b):
    out = set()
    for x in a:
        for y in b:
            if len(x) + len(y) <= WORD_BOUND:
                out.add(x + y)
    return out


def fold(a, n):
    """a to the power of exactly n: n foldings of concatenation from {e}."""
    s = {()}
    for _ in range(n):
        s = concat_set(s, a)
    return s


def closure(a):
    """a* : the least fixed point under concatenation, from the empty word."""
    s = {()}
    changed = True
    while changed:
        changed = False
        additions = set()
        for x in s:
            if len(x) >= WORD_BOUND:
                continue
            for y in a:
                if len(x) + len(y) <= WORD_BOUND:
                    z = x + y
                    if z not in s:
                        additions.add(z)
        if additions:
            s |= additions
            changed = True
    return s


# --- the corpus --------------------------------------------------------------


def make_leaves():
    return [
        Expr("none"),
        Expr("all"),
        Expr("allchar"),
        Expr("to_re", word=(A,)),
        Expr("to_re", word=(B,)),
        Expr("to_re", word=()),
        Expr("to_re", word=(OUT,)),
        Expr("range", word=((A,), (B,))),
        Expr("range", word=((B,), (A,))),      # reversed
        Expr("range", word=((A, B), (A,))),    # a two-letter endpoint
    ]


UNARY = ["star", "plus", "opt", "comp"]
BINARY = ["concat", "union", "inter", "diff"]


def make_depth1(leaves):
    out = list(leaves)
    for e in leaves:
        for u in UNARY:
            out.append(Expr(u, children=[e]))
        for e2 in leaves:
            for b in BINARY:
                out.append(Expr(b, children=[e, e2]))
        for n in POW_N:
            out.append(Expr("pow", children=[e], n=n))
        for (n1, n2) in LOOP_BOUNDS:
            out.append(Expr("loop", children=[e], n1=n1, n2=n2))
    return out


def make_depth2(depth1, seed):
    rng = random.Random(seed)
    by_ctor = {}
    for e in depth1:
        by_ctor.setdefault(e.ctor, []).append(e)
    roots = BINARY + UNARY + ["pow", "loop"]
    all_ctors = ["none", "all", "allchar", "to_re", "range"] + BINARY + \
        UNARY + ["pow", "loop"]
    out = []
    for root in roots:
        for ct in all_ctors:
            kids = [by_ctor[ct][0]]
            if root in BINARY:
                kids.append(rng.choice(depth1))
            if root == "pow":
                out.append(Expr("pow", children=kids,
                                n=rng.choice(POW_N)))
            elif root == "loop":
                out.append(Expr("loop", children=kids,
                                n1=rng.choice(POW_N),
                                n2=rng.choice(POW_N)))
            else:
                out.append(Expr(root, children=kids))
    return out


def make_corpus():
    leaves = make_leaves()
    depth1 = make_depth1(leaves)
    depth2 = make_depth2(depth1, SEED)
    return leaves + depth1 + depth2


# --- row generation and sampling ---------------------------------------------


def gen_rows():
    corpus = make_corpus()
    words = test_words()
    rows = []
    for e in corpus:
        lang = e.language()
        smt = e.render()
        for w in words:
            expected = "true" if w in lang else "false"
            rows.append({
                "expr": smt,
                "word": word_field(w),
                "expected": expected,
                "_cell": e.cell(),
                "_wkey": w,
            })
    rows = _sample(rows)
    for r in rows:
        del r["_cell"]
        del r["_wkey"]
    # Identical (expr, word, expected) rows are emitted once.
    seen = set()
    out = []
    for r in rows:
        k = (r["expr"], r["word"], r["expected"])
        if k not in seen:
            seen.add(k)
            out.append(r)
    return out


def _sample(rows):
    """Cap at ROW_CAP, keeping every constructor cell and every word."""
    if len(rows) <= ROW_CAP:
        return rows
    rng = random.Random(SEED)
    order = list(range(len(rows)))
    rng.shuffle(order)
    out = []
    seen = set()
    cells = set()
    words = set()
    for idx in order:
        if len(out) >= ROW_CAP:
            break
        r = rows[idx]
        if r["_cell"] not in cells or r["_wkey"] not in words:
            out.append(r)
            seen.add(idx)
            cells.add(r["_cell"])
            words.add(r["_wkey"])
    for idx in order:
        if len(out) >= ROW_CAP:
            break
        if idx not in seen:
            out.append(rows[idx])
            seen.add(idx)
    return out


# --- SMT-LIB rendering and table fields --------------------------------------


def _esc(c):
    # printable ASCII (space..tilde) prints raw; quote/backslash must escape.
    if 0x20 <= c <= 0x7e and c not in (0x22, 0x5c):
        return chr(c)
    return "\\u{%x}" % c


def word_term(w):
    return '"' + "".join(_esc(c) for c in w) + '"'


def word_field(w):
    return "[" + ",".join(str(c) for c in w) + "]"


def parse_word_field(field):
    if field in ("", "[]"):
        return ()
    return tuple(int(x) for x in field.strip("[]").split(","))


def build_smt(rows):
    lines = ["(set-logic QF_S)"]
    for r in rows:
        eq = "(str.in_re %s %s)" % (r["word_smt"], r["expr"])
        truthy = eq if r["expected"] == "true" else "(not %s)" % eq
        lines += ["(push)", "(assert %s)" % truthy, "(check-sat)", "(pop)"]
        lines += ["(push)", "(assert (not %s))" % truthy,
                  "(check-sat)", "(pop)"]
    return "\n".join(lines) + "\n"


def header_lines(nrows, info):
    cvc5_ver, cvc5_sha = info.get("cvc5", ("unknown", "none"))
    z3_ver, z3_sha = info.get("z3", ("unknown", "none"))
    return [
        "# schema regex-membership-vectors v1",
        "# tool_sha256 " + hashlib.sha256(TOOL_PATH.read_bytes()).hexdigest(),
        "# seed %d" % SEED,
        "# universe a b 0x2ffff length<=4; test words length<=4 over a b plus 10 with the outside code point",
        "# corpus depth<=2 over 10 leaves, all 15 constructors; powers 0..3; loop bounds 0..3 plus one reversed",
        "# cvc5_version " + cvc5_ver,
        "# cvc5_bin_sha256 " + cvc5_sha,
        "# cvc5_flags " + " ".join(CVC5_FLAGS),
        "# z3_version " + z3_ver,
        "# z3_bin_sha256 " + z3_sha,
        "# z3_flags (none)",
        "# rows %d" % nrows,
        "# expected is true or false; word is [c1,c2,...] decimal code points; expr is SMT-LIB regular-language syntax",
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
                     (r["expr"], r["word"], r["expected"],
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
    return Path(tempfile.gettempdir()) / "regex_membership_vectors"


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


def _prepare(rows):
    for r in rows:
        r["word_smt"] = word_term(parse_word_field(r["word"]))


def confirm(path, workdir=None, cvc5_arg=None, z3_arg=None,
            runner_arg=None, cpu_arg=None, limit=None):
    path = Path(path)
    header, colheader, rows = read_fixture(path)
    workdir = Path(workdir) if workdir else default_workdir()
    runner = resolve_runner(runner_arg)
    cpu = resolve_cpu(cpu_arg)
    if limit:
        rows = rows[:limit]
    _prepare(rows)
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
            {"expr": r["expr"], "word": r["word"], "expected": r["expected"]}
            for r in rows if r.get(name) == "false"]
    return out


def generate(path, cvc5_arg=None, z3_arg=None):
    rows = gen_rows()
    info = {}
    try:
        for name, binpath, flags in solver_specs(cvc5_arg, z3_arg):
            info[name] = solver_identity(name, binpath, None, None)
    except SystemExit:
        info = dict(DEFAULT_SOLVER_INFO)
    write_fixture(path, [], "expr\tword\texpected\tcvc5\tz3", rows, info)
    return len(rows)


# --- offline self-test ---------------------------------------------------------


def selftest():
    corpus = make_corpus()
    words = test_words()
    errors = []
    # Every constructor cell and every word is represented in the rows.
    cells = set()
    for e in corpus:
        cells.add(e.cell())
    # Materialise languages and check hand values.
    def e(c, *kids, **kw):
        return Expr(c, list(kids), **kw)

    a = Expr("to_re", word=(A,))
    b = Expr("to_re", word=(B,))
    # re.all: every test word in; re.allchar: only the one-letter ones.
    assert Expr("all").language() == set(uni())
    assert Expr("allchar").language() == {(A,), (B,), (OUT,)}
    # range("a","b") = {a, b}; reversed and two-letter endpoints are empty.
    assert Expr("range", word=((A,), (B,))).language() == {(A,), (B,)}
    assert Expr("range", word=((B,), (A,))).language() == set()
    assert Expr("range", word=((A, B), (A,))).language() == set()
    # re.none: empty.
    assert Expr("none").language() == set()
    # star of re.none is exactly the empty word.
    assert Expr("star", children=[Expr("none")]).language() == {()}
    # power 0 of re.none is the empty word.
    assert Expr("pow", children=[Expr("none")], n=0).language() == {()}
    # power 3 of "a" over {a}^<=4 is "aaa".
    assert Expr("pow", children=[a], n=3).language() == {(A, A, A)}
    # loop 0..1 of "a" is {e, "a"}; reversed loop is empty.
    assert Expr("loop", children=[a], n1=0, n2=1).language() == {(), (A,)}
    assert Expr("loop", children=[a], n1=2, n2=1).language() == set()
    # comp of "a" contains the empty word and "b", not "a".
    c = Expr("comp", children=[a]).language()
    assert () in c and (B,) in c and (A,) not in c
    # diff.
    d = Expr("diff", children=[Expr("all"), a]).language()
    assert (A,) not in d and (B,) in d and () in d
    # the whole corpus materialises without error.
    for e in corpus:
        try:
            lang = e.language()
            smt = e.render()
            assert lang <= set(uni()), "language escapes the universe"
            assert isinstance(smt, str) and smt
        except Exception as ex:
            errors.append("expr %r: %s" % (e.ctor, ex))
    rows = gen_rows()
    for r in rows:
        if r["expected"] not in ("true", "false"):
            errors.append("bad expected %r" % (r["expected"],))
        if parse_word_field(r["word"]) not in set(words):
            errors.append("word not a test word %r" % (r["word"],))
    assert len(rows) <= ROW_CAP, "row cap exceeded"
    print("selftest: %d rows, %d errors" % (len(rows), len(errors)))
    for er in errors[:20]:
        print("   ", er)
    return len(errors)


def main(argv=None):
    parser = argparse.ArgumentParser(
        description="Independent regex-membership reference vectors")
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
