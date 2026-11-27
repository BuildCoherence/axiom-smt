#!/usr/bin/env python3
"""Two-solver Farkas-conflict vectors for the linear-arithmetic certificate checker.

The tool builds certificates with exact Fraction arithmetic. Valid ones are chosen so
the multiplier-weighted left sides cancel on every problem variable and the weighted
right side is negative, or zero with a strict premise. Altered ones change a single
piece so the certificate no longer holds. Every row's expected verdict is decided by
this tool's own checker; for every row the tool also asks cvc5 and Z3 whether the
premise set is unsatisfiable in QF_LRA. Valid rows are kept only when both solvers
answer unsat, otherwise they are dropped and counted.

Solver paths come from AXIOM_BENCH_CVC5 / AXIOM_BENCH_Z3 or --cvc5 / --z3, never from
a tracked file.
"""
import argparse
import concurrent.futures
import os
import random
import subprocess
import sys
import tempfile
from collections import Counter
from fractions import Fraction

COLUMNS = ["family", "rows", "bounds", "conflict", "expected", "reason", "cvc5", "z3"]
SEED = 20261013
# per-family targets; the header records the realized counts
FAMILIES = {
    "valid": 620,
    "alt-coeff": 200,
    "alt-mult": 200,
    "alt-drop-premise": 130,
    "alt-swap-tag": 130,
    "alt-flip-side": 130,
    "alt-drop-strict": 110,
    "alt-const-pos": 110,
}


class ToolError(Exception):
    """Malformed input this tool refuses."""


# --- exact rational cells ---------------------------------------------------
def rat_to_str(r):
    if r.denominator == 1:
        return str(int(r))
    return "{}/{}".format(r.numerator, r.denominator)


def str_to_rat(s):
    if "/" in s:
        n, d = s.split("/")
        return Fraction(int(n), int(d))
    return Fraction(int(s))


# --- SMT-LIB encoding (division form, the one both solvers parse) -----------
def rat_to_smt2(r):
    if r.denominator == 1:
        return str(int(r))
    return "(/ {} {})".format(r.numerator, r.denominator)


def term_to_smt2(var, coeff):
    if coeff == 1:
        return "x{}".format(var)
    if coeff == -1:
        return "(- x{})".format(var)
    if coeff.denominator == 1:
        return "(* {} x{})".format(int(coeff.numerator), var)
    return "(/ (* {} x{}) {})".format(coeff.numerator, var, coeff.denominator)


def to_smt2(rows, bounds, conflict):
    var_ids = set()
    for slack, terms in rows:
        var_ids.add(slack)
        for var, _ in terms:
            var_ids.add(var)
    used_tags = [tag for tag, _ in conflict]
    for tag in used_tags:
        for b in bounds:
            if b[0] == tag:
                var_ids.add(b[1])
                break
    lines = ["(set-logic QF_LRA)"]
    for v in sorted(var_ids):
        lines.append("(declare-fun x{} () Real)".format(v))
    for slack, terms in rows:
        if terms:
            if len(terms) == 1:
                rhs = term_to_smt2(terms[0][0], terms[0][1])
            else:
                rhs = "(+ {})".format(" ".join(term_to_smt2(v, c) for v, c in terms))
        else:
            rhs = "0"
        lines.append("(assert (= x{} {}))".format(slack, rhs))
    seen = set()
    for tag in used_tags:
        if tag in seen:
            continue
        seen.add(tag)
        for b in bounds:
            if b[0] == tag:
                var, side, value, strict = b[1], b[2], b[3], b[4]
                vname = "x{}".format(var)
                c = rat_to_smt2(value)
                if side == "U":
                    op = "<" if strict else "<="
                else:
                    op = ">" if strict else ">="
                lines.append("(assert ({} {} {}))".format(op, vname, c))
                break
    lines.append("(check-sat)")
    return "\n".join(lines) + "\n"


# --- the checker: mirrors the Rust kernel's precedence and exact arithmetic -
def checker_check(rows, bounds, conflict, budget=10 ** 9):
    if not conflict:
        return ("refused", "empty_conflict")
    for tag, mult in conflict:
        if mult <= 0:
            return ("refused", "non_positive_multiplier")
    tag_index = {}
    for idx, b in enumerate(bounds):
        tag_index.setdefault(b[0], []).append(idx)
    for tag in sorted(tag_index):
        if len(tag_index[tag]) > 1:
            return ("refused", "ambiguous_tag")
    premise_index = []
    seen = set()
    for tag, mult in conflict:
        if tag not in tag_index:
            return ("refused", "unknown_tag")
        if tag in seen:
            return ("refused", "duplicate_tag")
        seen.add(tag)
        premise_index.append(tag_index[tag][0])
    slack_rows = {}
    for idx, r in enumerate(rows):
        slack_rows.setdefault(r[0], []).append(idx)
    for slack in sorted(slack_rows):
        if len(slack_rows[slack]) > 1:
            return ("refused", "duplicate_slack")
    slack_row = {s: idxs[0] for s, idxs in slack_rows.items()}
    row_names_slack = None
    for r in rows:
        for var, _ in r[1]:
            if var in slack_rows and (row_names_slack is None or var < row_names_slack):
                row_names_slack = var
    if row_names_slack is not None:
        return ("refused", "slack_in_row")
    coeff = {}
    right = Fraction(0)
    any_strict = False
    visited = 0
    for (tag, mult), bound_index in zip(conflict, premise_index):
        var, side, value, strict = (
            bounds[bound_index][1],
            bounds[bound_index][2],
            bounds[bound_index][3],
            bounds[bound_index][4],
        )
        polarity = 1 if side == "U" else -1
        if var in slack_row:
            left_terms = rows[slack_row[var]][1]
        else:
            left_terms = [(var, Fraction(1))]
        for lvar, base in left_terms:
            visited += 1
            if visited > budget:
                return ("incomplete", None)
            coeff[lvar] = coeff.get(lvar, Fraction(0)) + polarity * mult * base
        right += polarity * mult * value
        any_strict = any_strict or strict
    for var in sorted(coeff):
        if coeff[var] != 0:
            return ("refused", "residual_coefficient")
    if right < 0:
        return ("accepted", None)
    if right == 0 and any_strict:
        return ("accepted", None)
    if right == 0:
        return ("refused", "right_side_zero_no_strict")
    return ("refused", "right_side_positive")


# --- serialization ----------------------------------------------------------
def rows_to_str(rows):
    return "|".join(
        "{}={}".format(slack, ";".join("{}:{}".format(v, rat_to_str(c)) for v, c in terms))
        for slack, terms in rows
    )


def bounds_to_str(bounds):
    return "|".join(
        "{}:{}:{}:{}:{}".format(b[0], b[1], b[2], rat_to_str(b[3]), "1" if b[4] else "0")
        for b in bounds
    )


def conflict_to_str(conflict):
    return "|".join("{}:{}".format(tag, rat_to_str(mult)) for tag, mult in conflict)


def rows_from_str(s):
    if s == "":
        return []
    rows = []
    for cell in s.split("|"):
        slack, _, termstr = cell.partition("=")
        terms = []
        if termstr != "":
            for part in termstr.split(";"):
                var, _, c = part.partition(":")
                terms.append((int(var), str_to_rat(c)))
        rows.append((int(slack), terms))
    return rows


def bounds_from_str(s):
    if s == "":
        return []
    bounds = []
    for cell in s.split("|"):
        parts = cell.split(":")
        bounds.append(
            (int(parts[0]), int(parts[1]), parts[2], str_to_rat(parts[3]), parts[4] == "1")
        )
    return bounds


def conflict_from_str(s):
    if s == "":
        return []
    return [(int(p.split(":")[0]), str_to_rat(p.split(":")[1])) for p in s.split("|")]


# --- generators -------------------------------------------------------------
def gen_valid(rng, zero_rhs):
    """A valid certificate: each active variable gets an upper and a lower bound with
    equal multipliers, so the weighted left sides cancel. Values make the right side
    negative, or zero with a strict upper bound."""
    n_var = rng.choice([1, 2])
    var_ids = list(range(1, n_var + 1))
    n_slack = rng.choice([0, 1, 2])
    rows = []
    slacks = []
    for k in range(n_slack):
        s = n_var + 1 + k
        terms = [(v, rng.choice([-1, 1])) for v in var_ids if rng.random() < 0.7]
        if not terms:
            terms = [(var_ids[0], 1)]
        rows.append((s, terms))
        slacks.append(s)
    candidates = var_ids + slacks
    n_active = rng.randint(1, min(3, len(candidates)))
    active = rng.sample(candidates, n_active)
    bounds = []
    conflict = []
    tag = 1
    value_set = [-1, Fraction(-1, 2), 0, Fraction(1, 2), 1]
    for a in active:
        mult = Fraction(rng.choice([1, 2]))
        if zero_rhs:
            u = rng.choice(value_set)
            bounds.append([tag, a, "U", Fraction(u), True])
            conflict.append([tag, mult])
            tag += 1
            bounds.append([tag, a, "L", Fraction(u), False])
            conflict.append([tag, mult])
            tag += 1
        else:
            while True:
                u, l = rng.choice(value_set), rng.choice(value_set)
                if u < l:
                    break
            bounds.append([tag, a, "U", Fraction(u), False])
            conflict.append([tag, mult])
            tag += 1
            bounds.append([tag, a, "L", Fraction(l), False])
            conflict.append([tag, mult])
            tag += 1
    return rows, bounds, conflict


def apply_alteration(kind, rows, bounds, conflict, rng):
    bounds = [list(b) for b in bounds]
    conflict = [list(c) for c in conflict]
    if kind == "alt-coeff":
        i = rng.randrange(len(conflict))
        conflict[i][1] = conflict[i][1] + Fraction(1)  # a different positive multiplier
    elif kind == "alt-mult":
        i = rng.randrange(len(conflict))
        conflict[i][1] = rng.choice([Fraction(0), Fraction(-1), Fraction(-2)])
    elif kind == "alt-drop-premise":
        conflict.pop(rng.randrange(len(conflict)))
    elif kind == "alt-swap-tag":
        i = rng.randrange(len(conflict))
        newtag = rng.choice([b[0] for b in bounds if b[0] != conflict[i][0]])
        conflict[i][0] = newtag
    elif kind == "alt-flip-side":
        i = rng.randrange(len(bounds))
        bounds[i][2] = "U" if bounds[i][2] == "L" else "L"
    elif kind == "alt-drop-strict":
        for b in bounds:
            if b[4]:
                b[4] = False
    elif kind == "alt-const-pos":
        uppers = [i for i, b in enumerate(bounds) if b[2] == "U"]
        i = rng.choice(uppers)
        bounds[i][3] = bounds[i][3] + 1000  # push the weighted right side clearly positive
    else:
        raise ToolError("unknown family {}".format(kind))
    return rows, bounds, conflict


# --- solvers ----------------------------------------------------------------
def run_solver(kind, path, smt2, tmpdir, idx, timeout=15):
    path_in = os.path.join(tmpdir, "{}.smt2".format(idx))
    with open(path_in, "w") as fh:
        fh.write(smt2)
    try:
        if kind == "cvc5":
            proc = subprocess.run([path, path_in], capture_output=True, timeout=timeout)
        else:
            with open(path_in) as fh:
                proc = subprocess.run([path, "-in"], stdin=fh, capture_output=True, timeout=timeout)
        text = proc.stdout.decode("utf-8", "replace") + "\n" + proc.stderr.decode("utf-8", "replace")
    except subprocess.TimeoutExpired:
        return "unknown"
    finally:
        try:
            os.remove(path_in)
        except OSError:
            pass
    for line in text.splitlines():
        token = line.strip().lower()
        if token in ("sat", "unsat", "unknown"):
            return token
    return "unknown"


def generate_rows(rng):
    out = []
    for family, count in FAMILIES.items():
        for _ in range(count):
            if family == "valid":
                zero_rhs = rng.random() < 0.35
                rows, bounds, conflict = gen_valid(rng, zero_rhs)
            else:
                zero_rhs = family == "alt-drop-strict"
                rows, bounds, conflict = gen_valid(rng, zero_rhs)
                rows, bounds, conflict = apply_alteration(family, rows, bounds, conflict, rng)
            verdict, reason = checker_check(rows, bounds, conflict)
            out.append((family, rows, bounds, conflict, verdict, reason, "", ""))
    return out


def solver_paths(args):
    cvc5 = args.cvc5 or os.environ.get("AXIOM_BENCH_CVC5")
    z3 = args.z3 or os.environ.get("AXIOM_BENCH_Z3")
    if not cvc5 or not z3:
        raise ToolError("set --cvc5/--z3 or AXIOM_BENCH_CVC5/AXIOM_BENCH_Z3")
    return cvc5, z3


def write_fixture(path, rows, dropped):
    counts = Counter(family for family, _, _, _, _, _, _, _ in rows)
    header = "# rows {}\n".format(len(rows))
    for family in FAMILIES:
        header += "# family {} {}\n".format(family, counts.get(family, 0))
    with open(path, "w") as fh:
        fh.write(header)
        fh.write("\t".join(COLUMNS) + "\n")
        for family, r, b, c, verdict, reason, cvc5, z3 in rows:
            cells = [
                family,
                rows_to_str(r),
                bounds_to_str(b),
                conflict_to_str(c),
                verdict,
                reason or "",
                cvc5,
                z3,
            ]
            fh.write("\t".join(cells) + "\n")
    return counts, dropped


def read_fixture(path):
    rows = []
    meta = {}
    with open(path) as fh:
        for line in fh:
            line = line.rstrip("\n")
            if line.startswith("#"):
                parts = line.split()
                if parts[1] == "rows":
                    meta["rows"] = int(parts[2])
                elif parts[1] == "family":
                    meta["family " + parts[2]] = int(parts[3])
                continue
            if not line.strip():
                continue
            cells = line.split("\t")
            if cells == COLUMNS:
                continue
            if len(cells) != len(COLUMNS):
                raise ToolError("bad column count in line: {}".format(line))
            rows.append(cells)
    return meta, rows


def cmd_generate(args):
    cvc5, z3 = solver_paths(args)
    rng = random.Random(SEED)
    gen = generate_rows(rng)
    smt2s = [to_smt2(r, b, c) for (_, r, b, c, _, _, _, _) in gen]
    cvc5_ans = [""] * len(gen)
    z3_ans = [""] * len(gen)
    tmpdir = tempfile.mkdtemp(prefix="farkas_")

    def work(i):
        cvc5_ans[i] = run_solver("cvc5", cvc5, smt2s[i], tmpdir, i)
        z3_ans[i] = run_solver("z3", z3, smt2s[i], tmpdir, i + 100000)

    with concurrent.futures.ThreadPoolExecutor(max_workers=args.workers) as ex:
        list(ex.map(work, range(len(gen))))
    try:
        os.rmdir(tmpdir)
    except OSError:
        pass
    kept = []
    dropped = 0
    for i, (family, r, b, c, verdict, reason, _, _) in enumerate(gen):
        if family == "valid" and not (cvc5_ans[i] == "unsat" and z3_ans[i] == "unsat"):
            dropped += 1
            continue
        kept.append((family, r, b, c, verdict, reason, cvc5_ans[i], z3_ans[i]))
    counts, dropped = write_fixture(args.out, kept, dropped)
    valid_kept = counts.get("valid", 0)
    altered_kept = len(kept) - valid_kept
    still_unsat = 0
    refused_altered = 0
    for family, _, _, _, verdict, reason, cv5, z3 in kept:
        if family != "valid":
            if verdict == "refused":
                refused_altered += 1
            if cv5 == "unsat" and z3 == "unsat":
                still_unsat += 1
    bad = [f for f, _, _, _, v, _, _, _ in kept if f != "valid" and v != "refused"]
    print("family counts: {}".format(dict(counts)))
    print("total kept: {}".format(len(kept)))
    print("valid kept: {}".format(valid_kept))
    print("altered kept: {}".format(altered_kept))
    print("dropped (valid not confirmed by both): {}".format(dropped))
    print("altered still unsat by both: {}".format(still_unsat))
    print("altered refused by checker: {}".format(refused_altered))
    print("altered NOT refused (should be 0): {}".format(len(bad)))
    return 0


def cmd_check(args):
    meta, rows = read_fixture(args.out)
    total = int(meta.get("rows", -1))
    if total != len(rows):
        raise ToolError("header row count {} != actual {}".format(total, len(rows)))
    per_family = Counter(row[0] for row in rows)
    for family in FAMILIES:
        if meta.get("family " + family, -1) != per_family.get(family, 0):
            raise ToolError(
                "header family {} count {} != actual {}".format(
                    family, meta.get("family " + family), per_family.get(family, 0)
                )
            )
    rng = random.Random(SEED)
    gen = generate_rows(rng)
    gen_set = set()
    for family, r, b, c, verdict, reason, _, _ in gen:
        gen_set.add(
            (family, rows_to_str(r), bounds_to_str(b), conflict_to_str(c), verdict, reason or "")
        )
    for row in rows:
        key = (row[0], row[1], row[2], row[3], row[4], row[5])
        if key not in gen_set:
            raise ToolError("row not produced by the seed: {}".format(row[0]))
        if row[0] == "valid" and not (row[6] == "unsat" and row[7] == "unsat"):
            raise ToolError("valid row not confirmed by both solvers")
        if row[4] == "refused" and not row[5]:
            raise ToolError("refused row missing a reason")
    print("checked {} rows against the seed; all match".format(len(rows)))
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cvc5", default=None, help="cvc5 binary")
    parser.add_argument("--z3", default=None, help="Z3 binary")
    parser.add_argument("--workers", type=int, default=8)
    parser.add_argument("--out", required=True, help="fixture path")
    sub = parser.add_subparsers(dest="cmd")
    sub.add_parser("generate", help="build and confirm the fixture")
    sub.add_parser("check", help="verify the fixture against the seed")
    args = parser.parse_args()
    if args.cmd == "generate":
        return cmd_generate(args)
    if args.cmd == "check":
        return cmd_check(args)
    parser.print_help()
    return 2


if __name__ == "__main__":
    sys.exit(main())
