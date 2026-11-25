#!/usr/bin/env python3
"""Seeded affine Boolean problems and independent solver agreement."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import random
import subprocess
import sys

GROUPS = ("conjunctions", "clauses", "equalities", "strict_chains", "boolean", "shared_rows", "unbounded", "large_rationals")
PER_GROUP = 625
COLUMNS = "id\tgroup\tvariables\tatoms\tnodes\tassertions\tstatus"
RELATIONS = {"L": "<=", "l": "<", "G": ">=", "g": ">", "E": "=", "D": "distinct"}


class ToolError(Exception):
    """Malformed input or insufficient independent evidence."""


def truth(atom, point):
    relation, left, lc, right, rc = atom
    a = sum(c*x for c, x in zip(left, point)) + lc
    b = sum(c*x for c, x in zip(right, point)) + rc
    return {"L": a <= b, "l": a < b, "G": a >= b, "g": a > b, "E": a == b, "D": a != b}[relation]


def evaluate(problem, point):
    _, _, _, atoms, nodes, assertions, _ = problem
    values = []
    for node in nodes:
        op, *args = node
        if op == "a":
            value = truth(atoms[args[0]], point)
        elif op == "n":
            value = not values[args[0]]
        else:
            a, b = (values[i] for i in args)
            value = {"&": a and b, "|": a or b, ">": not a or b, "^": a != b}[op]
        values.append(value)
    return all(values[i] for i in assertions)


def generate(seed):
    rng = random.Random(seed)
    for group in GROUPS:
        for number in range(PER_GROUP):
            n = rng.randrange(3 if group == "strict_chains" else 2, 7)
            point = tuple(Fraction(rng.randrange(-3, 4), rng.randrange(1, 5)) for _ in range(n))
            atoms, nodes, assertions = [], [], []

            def atom(relation, coefficients, value, constant=Fraction(0), right=None):
                left = tuple(Fraction(c) for c in coefficients)
                right = tuple(Fraction(0) for _ in range(n)) if right is None else tuple(right)
                atoms.append((relation, left, constant, right, Fraction(value)))
                nodes.append(("a", len(atoms)-1))
                return len(nodes)-1

            def unary(child):
                nodes.append(("n", child))
                return len(nodes)-1

            def binary(op, a, b):
                nodes.append((op, a, b))
                return len(nodes)-1

            def coefficients():
                row = [Fraction(rng.randrange(-3, 4), rng.randrange(1, 5)) for _ in range(n)]
                if not any(row):
                    row[0] = Fraction(1)
                if group == "large_rationals":
                    row = [c * Fraction(2**(75+rng.randrange(45))+rng.randrange(1, 200), 2**67+3) for c in row]
                if group == "unbounded":
                    row[-1] = Fraction(0)
                    if not any(row):
                        row[0] = Fraction(1)
                return row

            shared = coefficients()
            for _ in range(rng.randrange(2, 38)):
                row = shared if group == "shared_rows" else coefficients()
                value = sum(c*x for c, x in zip(row, point))
                relation = rng.choice(("L", "l", "G", "g", "E", "D") if group == "equalities" else ("L", "l", "G", "g"))
                gap = Fraction(rng.randrange(1, 5), rng.randrange(1, 7))
                rhs = value + gap if relation in ("L", "l", "D") else value - gap if relation in ("G", "g") else value
                original_constant = Fraction(rng.randrange(-4, 5), rng.randrange(1, 7))
                base = atom(relation, row, rhs+original_constant, original_constant)
                if group in ("clauses", "boolean"):
                    other = rng.randrange(len(nodes))
                    op = rng.choice(("|", "&", ">", "^")) if group == "boolean" else "|"
                    candidate = binary(op, base, other)
                    probe = ("", group, n, atoms, nodes, [candidate], "pending")
                    assertions.append(candidate if evaluate(probe, point) else unary(candidate))
                else:
                    assertions.append(base)

            unsat = number % 2 == 1
            if group == "equalities":
                if unsat:
                    row = [Fraction(0)]*n
                    row[0], row[1] = Fraction(1), Fraction(1)
                    assertions.append(atom("E", row, point[0]+point[1]))
                    row = [Fraction(0)]*n
                    row[1] = Fraction(1)
                    assertions.append(atom("E", row, point[1]))
                    row = [Fraction(0)]*n
                    row[0] = Fraction(1)
                    assertions.append(atom("D", row, point[0]))
                else:
                    value = sum(c*x for c, x in zip(shared, point))
                    assertions.append(atom("D", shared, value+1))
            elif group == "strict_chains":
                for first, second, strict in ((0, 1, True), (1, 2, False), (2, 0, False)):
                    row = [Fraction(0)]*n
                    row[first], row[second] = Fraction(1), Fraction(-1)
                    value = point[first]-point[second]
                    assertions.append(atom("l" if strict else "L", row, value+(0 if unsat or not strict else 1)))
            elif unsat:
                row = [Fraction(0)]*n
                row[0], row[1] = Fraction(1), Fraction(1)
                assertions.append(atom("G", row, 1))
                for variable in (0, 1):
                    row = [Fraction(0)]*n
                    row[variable] = Fraction(1)
                    assertions.append(atom("L", row, 0))
            yield (f"{group}-{number:04d}", group, n, atoms, nodes, assertions, "pending")


def encode(problem):
    identity, group, n, atoms, nodes, assertions, status = problem
    atom_cells = []
    for relation, left, lc, right, rc in atoms:
        atom_cells.append(":".join((relation, ",".join(map(str, left)), str(lc), ",".join(map(str, right)), str(rc))))
    return "\t".join((identity, group, str(n), ";".join(atom_cells), ";".join(",".join(map(str, node)) for node in nodes), ",".join(map(str, assertions)), status))


def decode(line):
    try:
        identity, group, n, atom_cell, node_cell, assertion_cell, status = line.split("\t")
        n = int(n)
        atoms = []
        for cell in atom_cell.split(";"):
            relation, left, lc, right, rc = cell.split(":")
            if relation not in RELATIONS:
                raise ToolError("unknown relation")
            left, right = tuple(map(Fraction, left.split(","))), tuple(map(Fraction, right.split(",")))
            if len(left) != n or len(right) != n:
                raise ToolError("coefficient count")
            atoms.append((relation, left, Fraction(lc), right, Fraction(rc)))
        nodes = []
        for cell in node_cell.split(";"):
            op, *indices = cell.split(",")
            indices = list(map(int, indices))
            if op not in ("a", "n", "&", "|", ">", "^") or len(indices) != (1 if op in ("a", "n") else 2):
                raise ToolError("invalid node")
            limit = len(atoms) if op == "a" else len(nodes)
            if any(i < 0 or i >= limit for i in indices):
                raise ToolError("invalid or forward reference")
            nodes.append((op, *indices))
        assertions = list(map(int, assertion_cell.split(",")))
        if group not in GROUPS or not 2 <= n <= 40 or not 2 <= len(assertions) <= 40 or status not in ("pending", "sat", "unsat"):
            raise ToolError("invalid problem metadata")
        if any(i < 0 or i >= len(nodes) for i in assertions):
            raise ToolError("unknown assertion")
        problem = (identity, group, n, atoms, nodes, assertions, status)
        if encode(problem) != line:
            raise ToolError("noncanonical problem encoding")
        return problem
    except (ValueError, ZeroDivisionError) as error:
        raise ToolError("malformed problem") from error


def numeral(value):
    value = Fraction(value)
    if value < 0:
        return f"(- {numeral(-value)})"
    return str(value.numerator) if value.denominator == 1 else f"(/ {value.numerator} {value.denominator})"


def expression(coefficients, constant):
    terms = [f"(* {numeral(c)} x{i})" for i, c in enumerate(coefficients) if c]
    if constant or not terms:
        terms.append(numeral(constant))
    return terms[0] if len(terms) == 1 else f"(+ {' '.join(terms)})"


def smt(problem):
    _, _, n, atoms, nodes, assertions, _ = problem
    lines = ["(set-logic QF_LRA)"] + [f"(declare-fun x{i} () Real)" for i in range(n)]
    for i, (relation, left, lc, right, rc) in enumerate(atoms):
        lines.append(f"(define-fun a{i} () Bool ({RELATIONS[relation]} {expression(left, lc)} {expression(right, rc)}))")
    names = {"n": "not", "&": "and", "|": "or", ">": "=>", "^": "xor"}
    for i, (op, *indices) in enumerate(nodes):
        body = f"a{indices[0]}" if op == "a" else f"({names[op]} {' '.join(f'n{j}' for j in indices)})"
        lines.append(f"(define-fun n{i} () Bool {body})")
    lines.extend(f"(assert n{i})" for i in assertions)
    return "\n".join(lines + ["(check-sat)", "(exit)", ""])


def load(path):
    lines = Path(path).read_text().splitlines()
    if len(lines) < 2 or not lines[0].startswith("# ") or lines[1] != COLUMNS:
        raise ToolError("missing header")
    problems = [decode(line) for line in lines[2:]]
    counts = Counter(p[1] for p in problems)
    header = f"# problems={len(problems)} groups={len(counts)} counts=" + ",".join(f"{g}:{counts[g]}" for g in GROUPS if counts[g])
    if lines[0] != header or len({p[0] for p in problems}) != len(problems):
        raise ToolError("header mismatch or duplicate identity")
    return problems


def write(path, problems):
    counts = Counter(p[1] for p in problems)
    header = f"# problems={len(problems)} groups={len(counts)} counts=" + ",".join(f"{g}:{counts[g]}" for g in GROUPS if counts[g])
    Path(path).write_text("\n".join([header, COLUMNS] + [encode(p) for p in problems]) + "\n")


def solver_status(path, kind, script, timeout):
    arguments = [path, "--lang=smt2"] if kind == "cvc5" else [path, "-in"]
    try:
        completed = subprocess.run(arguments, input=script, text=True, capture_output=True, timeout=timeout, check=False)
    except (OSError, subprocess.TimeoutExpired) as error:
        raise ToolError(f"{kind} did not answer QF_LRA: {type(error).__name__}") from error
    statuses = [line.strip() for line in completed.stdout.splitlines() if line.strip() in ("sat", "unsat", "unknown")]
    if completed.returncode or len(statuses) != 1 or statuses[0] == "unknown":
        raise ToolError(f"{kind} did not answer QF_LRA (exit={completed.returncode}, statuses={statuses})")
    return statuses[0]


def confirm(problems, cvc5, z3, timeout, jobs):
    if not cvc5 or not z3:
        raise ToolError("both solver paths are required")

    def decide(problem):
        script = smt(problem)
        first = solver_status(cvc5, "cvc5", script, timeout)
        second = solver_status(z3, "z3", script, timeout)
        return problem, first, second

    kept, apart = [], []
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for problem, first, second in pool.map(decide, problems):
            if first == second:
                kept.append((*problem[:-1], first))
            else:
                apart.append({"id": problem[0], "cvc5": first, "z3": second, "problem": encode(problem)})
    return kept, apart


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=("generate", "confirm", "check"))
    parser.add_argument("--output", type=Path)
    parser.add_argument("--input", type=Path)
    parser.add_argument("--scripts", type=Path)
    parser.add_argument("--apart", type=Path)
    parser.add_argument("--cvc5", default=os.environ.get("AXIOM_BENCH_CVC5"))
    parser.add_argument("--z3", default=os.environ.get("AXIOM_BENCH_Z3"))
    parser.add_argument("--seed", type=int, default=20261014)
    parser.add_argument("--timeout", type=int, default=20)
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    if args.command == "generate":
        problems = list(generate(args.seed))
        if args.output is None:
            raise ToolError("--output is required")
        write(args.output, problems)
    else:
        if args.input is None:
            raise ToolError("--input is required")
        problems = load(args.input)
        if args.command == "confirm":
            if args.output is None or args.apart is None:
                raise ToolError("--output and --apart are required")
            kept, apart = confirm(problems, args.cvc5, args.z3, args.timeout, args.jobs)
            write(args.output, kept)
            args.apart.write_text(json.dumps(apart, indent=2) + "\n")
            problems = kept
            print(json.dumps({"kept": len(kept), "apart": len(apart), "groups": len(Counter(p[1] for p in kept))}, sort_keys=True))
        else:
            if any(p[-1] not in ("sat", "unsat") for p in problems):
                raise ToolError("unconfirmed status")
            for group in GROUPS:
                if {p[-1] for p in problems if p[1] == group} != {"sat", "unsat"}:
                    raise ToolError("each group requires both statuses")
            print(json.dumps({"problems": len(problems), "groups": len(Counter(p[1] for p in problems)), "sha256": hashlib.sha256(args.input.read_bytes()).hexdigest()}, sort_keys=True))
    if args.scripts:
        args.scripts.mkdir(parents=True, exist_ok=True)
        for problem in problems:
            (args.scripts / (problem[0] + ".smt2")).write_text(smt(problem))
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except ToolError as error:
        print(f"error: {error}", file=sys.stderr)
        sys.exit(1)
