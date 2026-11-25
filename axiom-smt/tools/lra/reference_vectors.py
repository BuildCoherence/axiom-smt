#!/usr/bin/env python3
"""Deterministic LRA systems, exact elimination, and two-solver confirmation."""
import argparse
from collections import Counter
from fractions import Fraction
import hashlib
import os
from pathlib import Path
import random
import subprocess
import sys

FAMILIES = ("sparse", "dense", "strict_mix", "equalities", "degenerate", "unbounded", "large", "difference", "strict_only")
PER_FAMILY = 256
COLUMNS = "id\tfamily\tvariables\trows\tbounds\tstatus"


class ToolError(Exception):
    """Invalid or unverified evidence."""


def reduce_constraints(constraints):
    strongest = {}
    for coefficients, rhs, strict in constraints:
        first = next((abs(c) for c in coefficients if c), None)
        if first is None:
            if rhs < 0 or (rhs == 0 and strict):
                return None
            continue
        key = tuple(c / first for c in coefficients)
        value = (rhs / first, strict)
        old = strongest.get(key)
        if old is None or value[0] < old[0] or (value[0] == old[0] and strict):
            strongest[key] = value
    return [(key, rhs, strict) for key, (rhs, strict) in strongest.items()]


def eliminate(n, rows, bounds):
    constraints = []
    for variable, side, value, strict, _tag in bounds:
        coefficients = [Fraction(0)] * n
        if variable < n:
            coefficients[variable] = Fraction(1)
        else:
            coefficients = list(rows[variable - n])
        if side == "L":
            coefficients = [-c for c in coefficients]
            value = -value
        constraints.append((coefficients, value, strict))
    remaining = list(range(n))
    constraints = reduce_constraints(constraints)
    while constraints is not None and remaining:
        variable = min(remaining, key=lambda v: sum(c[v] > 0 for c, _, _ in constraints) * sum(c[v] < 0 for c, _, _ in constraints))
        remaining.remove(variable)
        positive = [r for r in constraints if r[0][variable] > 0]
        negative = [r for r in constraints if r[0][variable] < 0]
        output = [r for r in constraints if r[0][variable] == 0]
        for a, ar, astrict in positive:
            for b, br, bstrict in negative:
                p, q = -b[variable], a[variable]
                output.append(([p*x + q*y for x, y in zip(a, b)], p*ar + q*br, astrict or bstrict))
        constraints = reduce_constraints(output)
    return "unsat" if constraints is None else "sat"


def encode(system):
    identity, family, n, rows, bounds, status = system
    row_cell = ";".join(",".join(str(c) for c in row) for row in rows) or "-"
    bound_cell = ";".join(f"{v},{side},{rhs},{int(strict)},{tag}" for v, side, rhs, strict, tag in bounds) or "-"
    return "\t".join((identity, family, str(n), row_cell, bound_cell, status))


def decode(line):
    try:
        identity, family, count, row_cell, bound_cell, status = line.split("\t")
        n = int(count)
        rows = [] if row_cell == "-" else [tuple(Fraction(c) for c in row.split(",")) for row in row_cell.split(";")]
        bounds = []
        for cell in ([] if bound_cell == "-" else bound_cell.split(";")):
            v, side, rhs, strict, tag = cell.split(",")
            if side not in ("L", "U") or strict not in ("0", "1"):
                raise ToolError("invalid bound")
            bounds.append((int(v), side, Fraction(rhs), strict == "1", int(tag)))
        if n < 1 or family not in FAMILIES or status not in ("sat", "unsat") or any(len(row) != n for row in rows):
            raise ToolError("invalid system")
        if any(v < 0 or v >= n+len(rows) or tag < 0 or tag >= 2**32 for v, _, _, _, tag in bounds):
            raise ToolError("invalid variable or tag")
        if len({tag for _, _, _, _, tag in bounds}) != len(bounds):
            raise ToolError("duplicate bound tag")
        result = (identity, family, n, rows, bounds, status)
        if encode(result) != line:
            raise ToolError("noncanonical row")
        return result
    except (ValueError, ZeroDivisionError) as error:
        raise ToolError("malformed row") from error


def generate(seed, statistics=None):
    rng = random.Random(seed)
    systems = []
    seen = set()
    duplicates = 0
    for family in FAMILIES:
        family_count = 0
        candidate = 0
        while family_count < PER_FAMILY:
            k = candidate
            candidate += 1
            n = 1 + k % 4
            if family == "difference":
                n = 2 + k % 5
            if family == "unbounded":
                n = 2 + k % 4
            row_count = n + 2
            rows = []
            for j in range(row_count):
                row = [Fraction(rng.randint(-3, 3), rng.randint(1, 3)) for _ in range(n)]
                if family == "sparse":
                    row = [c if rng.randrange(3) == 0 else Fraction(0) for c in row]
                if family == "degenerate":
                    row = [Fraction(rng.choice((-1, 0, 1))) for _ in range(n)]
                if family == "unbounded":
                    row[-1] = Fraction(0)
                if family == "large":
                    row = [c * (2**(80 + k % 41) + 17) for c in row]
                if family == "difference":
                    row = [Fraction(0)] * n
                    row[j % n], row[(j+1) % n] = Fraction(1), Fraction(-1)
                rows.append(tuple(row))
            bounds = []
            def add(v, side, value, strict=False):
                bounds.append((v, side, Fraction(value), strict, len(bounds)))
            if family == "strict_only":
                for j in range(row_count):
                    rows[j] = tuple(Fraction(int(v == j % n)) for v in range(n))
                point = Fraction(k - 128, 7)
                add(0, "L", point, k % 2 == 0)
                add(n, "U", point, k % 2 == 0)
            elif family == "unbounded":
                for j in range(row_count):
                    add(n+j, rng.choice(("L", "U")), rng.randint(-5, 5), bool(k % 2))
            elif family == "equalities":
                for j in range(row_count):
                    value = rng.randint(-2, 2)
                    add(n+j, "L", value)
                    add(n+j, "U", value)
            else:
                for v in range(n):
                    add(v, "L", 1 if family == "degenerate" and v == 0 else -2, family == "strict_mix" and bool(rng.randrange(2)))
                    add(v, "U", 2, family == "strict_mix" and bool(rng.randrange(2)))
                for j in range(row_count):
                    value = Fraction(rng.randint(-4, 4), rng.randint(1, 3))
                    if family == "degenerate": value = Fraction(0)
                    if family == "large": value *= 2**(96 + k % 33) + 31
                    add(n+j, rng.choice(("L", "U")), value, family == "strict_mix" and bool(rng.randrange(2)))
            key = (n, tuple(rows), tuple(bounds))
            if key in seen:
                duplicates += 1
                continue
            seen.add(key)
            family_count += 1
            status = eliminate(n, rows, bounds)
            systems.append((f"{family}-{k:04d}", family, n, rows, bounds, status))
    if statistics is not None:
        statistics["duplicate_candidates"] = duplicates
    return systems


def write_fixture(path, systems, seed, confirmed, dropped):
    counts = Counter(s[1] for s in systems)
    body = "\n".join(encode(s) for s in systems) + "\n"
    header = f"# lra-reference-vectors-v1 rows={len(systems)} families={len(counts)} seed={seed} confirmed={confirmed} dropped={dropped} sha256={hashlib.sha256(body.encode()).hexdigest()}\n"
    header += "# counts " + " ".join(f"{family}={counts[family]}" for family in FAMILIES) + "\n"
    Path(path).write_text(header + COLUMNS + "\n" + body)


def read_fixture(path):
    lines = Path(path).read_text().splitlines()
    if len(lines) < 4 or not lines[0].startswith("# lra-reference-vectors-v1 ") or not lines[1].startswith("# counts ") or lines[2] != COLUMNS:
        raise ToolError("invalid header")
    header = dict(cell.split("=", 1) for cell in lines[0].split()[2:])
    counts = dict((family, int(count)) for family, count in (cell.split("=") for cell in lines[1].split()[2:]))
    systems = [decode(line) for line in lines[3:]]
    if len({s[0] for s in systems}) != len(systems): raise ToolError("duplicate identity")
    if len({(s[2], tuple(s[3]), tuple(s[4])) for s in systems}) != len(systems): raise ToolError("duplicate system")
    content = "\n".join(lines[3:]) + "\n"
    observed = Counter(s[1] for s in systems)
    if int(header["rows"]) != len(systems) or int(header["families"]) != len(observed) or counts != {f: observed[f] for f in FAMILIES} or header["sha256"] != hashlib.sha256(content.encode()).hexdigest():
        raise ToolError("header counts or digest disagree")
    return header, systems


def smt_rational(value):
    n = str(abs(value.numerator))
    if value.numerator < 0: n = f"(- {n})"
    return n if value.denominator == 1 else f"(/ {n} {value.denominator})"


def smt_script(system):
    _identity, _family, n, rows, bounds, _status = system
    lines = ["(set-logic QF_LRA)"] + [f"(declare-fun x{i} () Real)" for i in range(n)]
    for v, side, value, strict, _tag in bounds:
        terms = [(v, Fraction(1))] if v < n else list(enumerate(rows[v-n]))
        pieces = [f"(* {smt_rational(c)} x{i})" for i, c in terms if c]
        lhs = "0" if not pieces else (pieces[0] if len(pieces) == 1 else "(+ " + " ".join(pieces) + ")")
        op = (">" if strict else ">=") if side == "L" else ("<" if strict else "<=")
        lines.append(f"(assert ({op} {lhs} {smt_rational(value)}))")
    return "\n".join(lines + ["(check-sat)", "(exit)", ""])


def solver_status(path, script, z3=False):
    command = [path, "-in"] if z3 else [path, "--lang=smt2"]
    try:
        result = subprocess.run(command, input=script, text=True, capture_output=True, timeout=20, check=False)
    except (OSError, subprocess.TimeoutExpired) as error:
        raise ToolError("reference solver unavailable or timed out") from error
    answers = [line.strip() for line in result.stdout.splitlines() if line.strip() in ("sat", "unsat", "unknown")]
    if result.returncode or len(answers) != 1 or answers[0] == "unknown" or result.stdout.strip() not in ("sat", "unsat"):
        raise ToolError("reference solver did not decide QF_LRA cleanly")
    return answers[0]


def confirm(systems, cvc5, z3):
    kept, dropped = [], []
    for system in systems:
        expected = eliminate(system[2], system[3], system[4])
        script = smt_script(system)
        a, b = solver_status(cvc5, script), solver_status(z3, script, True)
        if expected == system[5] == a == b: kept.append(system)
        else: dropped.append(system[0])
    return kept, dropped


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="mode", required=True)
    generate_parser = commands.add_parser("generate")
    generate_parser.add_argument("--out", required=True)
    generate_parser.add_argument("--seed", type=int, default=20261013)
    for name in ("check", "confirm"):
        command = commands.add_parser(name)
        command.add_argument("--fixture", required=True)
        if name == "confirm":
            command.add_argument("--out", required=True)
            command.add_argument("--cvc5", default=os.environ.get("AXIOM_BENCH_CVC5"))
            command.add_argument("--z3", default=os.environ.get("AXIOM_BENCH_Z3"))
    args = parser.parse_args(argv)
    try:
        if args.mode == "generate":
            statistics = {}
            systems = generate(args.seed, statistics)
            write_fixture(args.out, systems, args.seed, "no", 0)
            print(f"generated={len(systems)} families={len(FAMILIES)} duplicates_skipped={statistics['duplicate_candidates']}")
        else:
            header, systems = read_fixture(args.fixture)
            if args.mode == "check":
                for system in systems:
                    if eliminate(system[2], system[3], system[4]) != system[5]: raise ToolError("elimination disagrees: " + system[0])
                print(f"checked={len(systems)} families={header['families']} confirmed={header['confirmed']}")
            else:
                if not args.cvc5 or not args.z3: raise ToolError("supply both solver paths or AXIOM_BENCH_CVC5 and AXIOM_BENCH_Z3")
                kept, dropped = confirm(systems, args.cvc5, args.z3)
                write_fixture(args.out, kept, header["seed"], "three-way", len(dropped))
                print(f"agreed={len(kept)} dropped={len(dropped)} families={len(set(s[1] for s in kept))}")
                if dropped: return 1
    except (ToolError, KeyError, ValueError) as error:
        print(str(error), file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
