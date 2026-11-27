#!/usr/bin/env python3
"""Seeded bounded integer problems and independent solver agreement.

Each variable is Int or Real, so mixed problems are possible. Problems are
asked of two independent solvers (QF_LIA, QF_LIRA for mixed problems,
QF_IDL for the difference group); a row is kept only when both answer and
agree. For a sat row, the cvc5 model is checked by this tool's own exact
evaluator on the original atoms and kept as the row's witness. A row whose
model does not check is a finding and is dropped.
"""
import argparse
import math
import re
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
import hashlib
import json
import os
import random
import resource
import subprocess
import sys
from pathlib import Path

GROUPS = ("boxes", "gcd", "parity", "unbounded", "difference", "large", "rounding", "mixed", "clauses")
PER_GROUP = 400
COLUMNS = "id\tgroup\tvariables\tsorts\tatoms\tnodes\tassertions\tstatus\twitness"
RELATIONS = {"L": "<=", "l": "<", "G": ">=", "g": ">", "E": "=", "D": "distinct"}
SORTS = ("Int", "Real")
MEMORY_LIMIT_KB = 16_000_000
COLUMNS_LEGACY = "id\tgroup\tvariables\tatoms\tnodes\tassertions\tstatus"
MODEL_FUN = re.compile(r"^\s*\(\s*define-fun\s+(x\d+)\s*\(\s*\)\s*(?:Int|Real)\s+(.+?)\s*\)\s*$")


class ToolError(Exception):
    """Malformed input or insufficient independent evidence."""


def truth(atom, point):
    relation, left, lc, right, rc = atom
    a = sum(c*x for c, x in zip(left, point)) + lc
    b = sum(c*x for c, x in zip(right, point)) + rc
    return {"L": a <= b, "l": a < b, "G": a >= b, "g": a > b, "E": a == b, "D": a != b}[relation]


def evaluate(problem, point):
    _, _, n, _, atoms, nodes, assertions, _, _ = problem
    if len(point) != n:
        raise ToolError("witness width")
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


def check_witness(problem, point):
    _, _, n, sorts, _, _, _, _, _ = problem
    if len(point) != n:
        return False
    for sort, value in zip(sorts, point):
        if sort == "Int" and value.denominator != 1:
            return False
    try:
        return evaluate(problem, point)
    except ToolError:
        return False


def generate(seed):
    rng = random.Random(seed)
    for group in GROUPS:
        for number in range(PER_GROUP):
            identity, sorts, atoms, nodes, assertions = build_problem(group, number, rng)
            yield (identity, group, len(sorts), sorts, atoms, nodes, assertions, "pending", ())


def build_problem(group, number, rng):
    if group == "boxes":
        return boxes(rng, number)
    if group == "gcd":
        return gcd(rng, number)
    if group == "parity":
        return parity(rng, number)
    if group == "unbounded":
        return unbounded(rng, number)
    if group == "difference":
        return difference(rng, number)
    if group == "large":
        return large(rng, number)
    if group == "rounding":
        return rounding(rng, number)
    if group == "mixed":
        return mixed(rng, number)
    return clauses(rng, number)


def frame(n, sorts, atoms, nodes, assertions, group, number):
    identity = f"{group}-{number:04d}"
    return (identity, tuple(sorts), atoms, nodes, assertions)



def point_holds(sorts, atoms, nodes, assertions, point):
    probe = (None, None, len(sorts), tuple(sorts), atoms, nodes, assertions, "pending", ())
    return evaluate(probe, point)

def atom_of(sorts, relation, coefficients, value, atoms, nodes, left_constant=Fraction(0)):
    left = tuple(Fraction(c) for c in coefficients)
    right = tuple(Fraction(0) for _ in sorts)
    atoms.append((relation, left, Fraction(left_constant), right, Fraction(value)))
    nodes.append(("a", len(atoms) - 1))
    return len(nodes) - 1


def boxes(rng, number):
    n = rng.randrange(2, 6)
    sorts = ["Int"] * n
    point = [rng.randrange(-10, 11) for _ in range(n)]
    atoms, nodes = [], []
    for i in range(n):
        atom_of(sorts, "G", [0 if j != i else 1 for j in range(n)], point[i] - rng.randrange(0, 4), atoms, nodes)
        atom_of(sorts, "L", [0 if j != i else 1 for j in range(n)], point[i] + rng.randrange(0, 4), atoms, nodes)
    if number % 2:
        k = rng.randrange(n)
        atom_of(sorts, "G", [0 if j != k else 1 for j in range(n)], point[k] + 2, atoms, nodes)
        atom_of(sorts, "L", [0 if j != k else 1 for j in range(n)], point[k] + 1, atoms, nodes)
    else:
        for _ in range(rng.randrange(1, 5)):
            row = [rng.randrange(-3, 4) for _ in range(n)]
            if not any(row):
                row[0] = 1
            value = sum(c*x for c, x in zip(row, point))
            if rng.randrange(2):
                atom_of(sorts, "L", row, value + rng.randrange(1, 5), atoms, nodes)
            else:
                atom_of(sorts, "G", row, value - rng.randrange(1, 5), atoms, nodes)
    assertions = list(range(len(nodes)))
    if not number % 2 and not point_holds(sorts, atoms, nodes, assertions, point):
        raise ToolError("boxes sat point")
    return frame(n, sorts, atoms, nodes, assertions, "boxes", number)


def gcd(rng, number):
    n = rng.randrange(2, 6)
    sorts = ["Int"] * n
    g = rng.choice((2, 3, 4, 5, 6, 7))
    row = [g * rng.randrange(-4, 5) for _ in range(n)]
    if not any(row):
        row[0] = g
    constant = g * rng.randrange(-8, 9) + rng.randrange(1, g)
    atoms, nodes = [], []
    atom_of(sorts, "E", row, constant, atoms, nodes)
    assertions = [len(nodes) - 1]
    for multiple in range(2, 2 + rng.randrange(1, 4)):
        atom_of(sorts, "E", [c * multiple for c in row], constant * multiple, atoms, nodes)
        assertions.append(len(nodes) - 1)
    return frame(n, sorts, atoms, nodes, assertions, "gcd", number)


def row_gcd(coefficients):
    value = 0
    for coefficient in coefficients:
        value = math.gcd(value, abs(coefficient))
    return value


def parity(rng, number):
    n = rng.randrange(2, 6)
    sorts = ["Int"] * n
    point = [rng.randrange(-10, 11) for _ in range(n)]
    atoms, nodes, assertions = [], [], []
    for _ in range(rng.randrange(2, 4)):
        g = rng.choice((2, 3, 4, 6))
        row = [g * rng.choice((-1, -2, 1, 2)) for _ in range(n)]
        if sum(c != 0 for c in row) < 2:
            row[rng.randrange(n)] = g
        constant = rng.randrange(-12, 13)
        while constant % row_gcd(row) == 0:
            constant += 1
        atom_of(sorts, "L", row, constant, atoms, nodes)
        atom_of(sorts, "G", row, constant, atoms, nodes)
        assertions += [len(nodes) - 2, len(nodes) - 1]
    for i in range(n):
        atom_of(sorts, "G", [0 if j != i else 1 for j in range(n)], point[i] - rng.randrange(0, 4), atoms, nodes)
        atom_of(sorts, "L", [0 if j != i else 1 for j in range(n)], point[i] + rng.randrange(0, 4), atoms, nodes)
        assertions += [len(nodes) - 2, len(nodes) - 1]
    return frame(n, sorts, atoms, nodes, assertions, "parity", number)


def unbounded(rng, number):
    n = rng.randrange(2, 6)
    sorts = ["Int"] * n
    free = set(rng.sample(range(n), rng.randrange(1, n)))
    point = [rng.randrange(-10, 11) for _ in range(n)]
    free_point = [0] * n
    atoms, nodes, assertions = [], [], []
    for i in range(n):
        if i in free:
            kind = rng.choice(("none", "lo", "hi"))
            if kind == "lo":
                threshold = rng.randrange(-20, 21)
                free_point[i] = threshold
                atom_of(sorts, "G", [0 if j != i else 1 for j in range(n)], threshold, atoms, nodes)
            elif kind == "hi":
                threshold = rng.randrange(-20, 21)
                free_point[i] = threshold
                atom_of(sorts, "L", [0 if j != i else 1 for j in range(n)], threshold, atoms, nodes)
            if kind != "none":
                assertions.append(len(nodes) - 1)
        else:
            atom_of(sorts, "G", [0 if j != i else 1 for j in range(n)], point[i] - rng.randrange(0, 4), atoms, nodes)
            atom_of(sorts, "L", [0 if j != i else 1 for j in range(n)], point[i] + rng.randrange(0, 4), atoms, nodes)
            assertions += [len(nodes) - 2, len(nodes) - 1]
    if number % 2:
        bounded = [i for i in range(n) if i not in free]
        k = rng.randrange(len(bounded))
        atom_of(sorts, "G", [0 if j != k else 1 for j in range(n)], point[k] + 2, atoms, nodes)
        atom_of(sorts, "L", [0 if j != k else 1 for j in range(n)], point[k] + 1, atoms, nodes)
        assertions += [len(nodes) - 2, len(nodes) - 1]
    if not number % 2:
        witness = [free_point[i] if i in free else point[i] for i in range(n)]
        if not point_holds(sorts, atoms, nodes, assertions, witness):
            raise ToolError("unbounded sat point")
    return frame(n, sorts, atoms, nodes, assertions, "unbounded", number)


def difference(rng, number):
    n = rng.randrange(2, 6)
    sorts = ["Int"] * n
    point = [rng.randrange(-12, 13) for _ in range(n)]
    pairs = [(i, j) for i in range(n) for j in range(n) if i != j]
    rng.shuffle(pairs)
    edges = pairs[: rng.randrange(2, min(len(pairs), 12) + 1)]
    atoms, nodes, assertions = [], [], []
    for i, j in edges:
        slack = rng.choice((0, 1, 2))
        atom_of(sorts, "L", [0 if k not in (i, j) else (1 if k == i else -1) for k in range(n)], point[i] - point[j] + slack, atoms, nodes)
        assertions.append(len(nodes) - 1)
    if number % 2:
        cycle = rng.sample(range(n), rng.randrange(2, n + 1))
        for position, (i, j) in enumerate(list(zip(cycle, cycle[1:])) + [(cycle[-1], cycle[0])]):
            slack = -1 if position == 0 else 0
            atom_of(sorts, "L", [0 if k not in (i, j) else (1 if k == i else -1) for k in range(n)], point[i] - point[j] + slack, atoms, nodes)
            assertions.append(len(nodes) - 1)
    if not number % 2 and not point_holds(sorts, atoms, nodes, assertions, point):
        raise ToolError("difference sat point")
    return frame(n, sorts, atoms, nodes, assertions, "difference", number)


def large(rng, number):
    n = rng.randrange(2, 5)
    sorts = ["Int"] * n
    point = [rng.randrange(-5, 6) for _ in range(n)]
    atoms, nodes, assertions = [], [], []
    for i in range(n):
        atom_of(sorts, "G", [0 if j != i else 1 for j in range(n)], point[i] - rng.randrange(0, 3), atoms, nodes)
        atom_of(sorts, "L", [0 if j != i else 1 for j in range(n)], point[i] + rng.randrange(0, 3), atoms, nodes)
        assertions += [len(nodes) - 2, len(nodes) - 1]
    for _ in range(rng.randrange(1, 4)):
        row = [Fraction(0) for _ in range(n)]
        for i in rng.sample(range(n), rng.randrange(1, min(3, n) + 1)):
            row[i] = Fraction(rng.choice((-1, 1)) * rng.randrange(2**65, 2**130))
        value = sum(c*x for c, x in zip(row, point))
        if number % 2:
            gap = Fraction(rng.randrange(2**40, 2**80))
            atom_of(sorts, "G", row, value + gap, atoms, nodes)
            atom_of(sorts, "L", row, value - gap, atoms, nodes)
        else:
            atom_of(sorts, "L", row, value + rng.randrange(1, 10), atoms, nodes)
            if rng.randrange(2):
                atom_of(sorts, "G", row, value - rng.randrange(1, 10), atoms, nodes)
        assertions.extend([len(nodes) - 2, len(nodes) - 1])
    magnitude = rng.randrange(2**80, 2**120)
    atom_of(sorts, "G" if number % 2 == 0 else "L", [Fraction(0)] * n, Fraction(0), atoms, nodes, left_constant=Fraction(magnitude))
    assertions.append(len(nodes) - 1)
    if not number % 2 and not point_holds(sorts, atoms, nodes, assertions, point):
        raise ToolError("large sat point")
    return frame(n, sorts, atoms, nodes, assertions, "large", number)


def rounding(rng, number):
    n = rng.randrange(2, 6)
    sorts = ["Int"] * n
    point = [rng.randrange(-6, 7) for _ in range(n)]
    atoms, nodes, assertions = [], [], []
    for i in range(n):
        den = rng.choice((2, 3, 4, 5))
        row = [0 if j != i else den for j in range(n)]
        atom_of(sorts, "G", row, den * point[i] - rng.randrange(1, den), atoms, nodes)
        atom_of(sorts, "l", row, den * point[i] + rng.randrange(1, den), atoms, nodes)
        assertions += [len(nodes) - 2, len(nodes) - 1]
    for _ in range(rng.randrange(1, 5)):
        row = [rng.randrange(-2, 3) for _ in range(n)]
        if not any(row):
            row[rng.randrange(n)] = 1
        value = sum(c * x for c, x in zip(row, point))
        if rng.randrange(2):
            atom_of(sorts, "l", row, value + rng.randrange(1, 3), atoms, nodes)
        else:
            atom_of(sorts, "g", row, value - rng.randrange(1, 3), atoms, nodes)
        assertions.append(len(nodes) - 1)
    if number % 2:
        k = rng.randrange(n)
        den = rng.choice((2, 3))
        row = [0 if j != k else den for j in range(n)]
        if rng.randrange(2):
            threshold = den * rng.randrange(-4, 5)
            atom_of(sorts, "G", row, threshold, atoms, nodes)
            atom_of(sorts, "l", row, threshold, atoms, nodes)
        else:
            threshold = den * rng.randrange(-4, 5) + 1
            atom_of(sorts, "G", row, threshold, atoms, nodes)
            atom_of(sorts, "L", row, threshold, atoms, nodes)
        assertions += [len(nodes) - 2, len(nodes) - 1]
    if not number % 2 and not point_holds(sorts, atoms, nodes, assertions, point):
        raise ToolError("rounding sat point")
    return frame(n, sorts, atoms, nodes, assertions, "rounding", number)


def mixed(rng, number):
    n = rng.randrange(3, 7)
    integer = rng.randrange(1, n)
    sorts = rng.sample(["Int"] * integer + ["Real"] * (n - integer), n)
    integer_at = [i for i, sort in enumerate(sorts) if sort == "Int"]
    real_at = [i for i, sort in enumerate(sorts) if sort == "Real"]
    point = [Fraction(0) for _ in range(n)]
    for i in integer_at:
        point[i] = Fraction(rng.randrange(-8, 9))
    for i in real_at:
        point[i] = Fraction(rng.randrange(-8, 9), rng.choice((1, 2, 3, 4)))
    atoms, nodes, assertions = [], [], []
    if number % 2:
        g = rng.choice((2, 3, 4, 5))
        for _ in range(rng.randrange(1, 3)):
            row = [Fraction(0) for _ in range(n)]
            for i in integer_at:
                row[i] = Fraction(g * rng.randrange(-3, 4))
            if not any(row):
                row[integer_at[0]] = Fraction(g)
            constant = g * rng.randrange(-6, 7) + rng.randrange(1, g)
            atom_of(sorts, "E", row, constant, atoms, nodes)
            assertions.append(len(nodes) - 1)
    else:
        partners = {}
        for _ in range(rng.randrange(1, 3)):
            j = rng.choice(real_at)
            if j not in partners:
                partners[j] = rng.choice(integer_at)
            i = partners[j]
            point[j] = point[i]
            row = [Fraction(0) for _ in range(n)]
            row[i] = Fraction(1)
            row[j] = Fraction(-1)
            atom_of(sorts, "E", row, Fraction(0), atoms, nodes)
            assertions.append(len(nodes) - 1)
    for _ in range(rng.randrange(1, 4)):
        row = [Fraction(0) for _ in range(n)]
        for i in integer_at:
            row[i] = Fraction(rng.randrange(-4, 5))
        if not any(row):
            row[integer_at[0]] = Fraction(1)
        value = sum(c * x for c, x in zip(row, point))
        if rng.randrange(2):
            atom_of(sorts, "L", row, value + rng.randrange(1, 4), atoms, nodes)
        else:
            atom_of(sorts, "G", row, value - rng.randrange(1, 4), atoms, nodes)
        assertions.append(len(nodes) - 1)
    for _ in range(rng.randrange(1, 4)):
        row = [Fraction(0) for _ in range(n)]
        for i in real_at:
            row[i] = Fraction(rng.randrange(-4, 5), rng.choice((1, 2, 3)))
        if not any(row):
            row[real_at[0]] = Fraction(1)
        value = sum(c * x for c, x in zip(row, point))
        gap = Fraction(rng.randrange(1, 4), rng.choice((1, 2, 3)))
        if rng.randrange(2):
            atom_of(sorts, "L", row, value + gap, atoms, nodes)
        else:
            atom_of(sorts, "G", row, value - gap, atoms, nodes)
        assertions.append(len(nodes) - 1)
    if not number % 2 and not point_holds(sorts, atoms, nodes, assertions, point):
        raise ToolError("mixed sat point")
    return frame(n, sorts, atoms, nodes, assertions, "mixed", number)


def clauses(rng, number):
    n = rng.randrange(2, 6)
    sorts = ["Int"] * n
    point = [rng.randrange(-8, 9) for _ in range(n)]
    atoms, nodes, assertions = [], [], []
    for _ in range(rng.randrange(3, 11)):
        row = [rng.randrange(-3, 4) for _ in range(n)]
        if not any(row):
            row[0] = 1
        value = sum(c*x for c, x in zip(row, point))
        relation = rng.choice(("L", "l", "G", "g", "E", "D"))
        gap = rng.randrange(1, 4)
        rhs = value + gap if relation in ("L", "l", "D") else value - gap if relation in ("G", "g") else value
        atom_of(sorts, relation, row, rhs, atoms, nodes)
    atom_nodes = list(range(len(atoms)))
    literal_nodes = {}

    def literal():
        atom_index, negated = rng.choice(atom_nodes), rng.randrange(2)
        key = (atom_index, negated)
        if key not in literal_nodes:
            nodes.append(("a", atom_index))
            if negated:
                nodes.append(("n", len(nodes) - 1))
            literal_nodes[key] = len(nodes) - 1
        return literal_nodes[key]

    for _ in range(rng.randrange(2, 7)):
        literals = []
        for _ in range(rng.randrange(1, 4)):
            node = literal()
            if node not in literals:
                literals.append(node)
        clause = literals[0]
        for node in literals[1:]:
            nodes.append(("|", clause, node))
            clause = len(nodes) - 1
        assertions.append(clause)
    if number % 2:
        target = rng.choice(atom_nodes)
        nodes.append(("a", target))
        nodes.append(("n", len(nodes) - 1))
        assertions += [len(nodes) - 2, len(nodes) - 1]
    return frame(n, sorts, atoms, nodes, assertions, "clauses", number)


def encode(problem):
    identity, group, n, sorts, atoms, nodes, assertions, status, witness = problem
    atom_cells = []
    for relation, left, lc, right, rc in atoms:
        atom_cells.append(":".join((relation, ",".join(map(str, left)), str(lc), ",".join(map(str, right)), str(rc))))
    return "\t".join((identity, group, str(n), ",".join(sorts), ";".join(atom_cells), ";".join(",".join(map(str, node)) for node in nodes), ",".join(map(str, assertions)), status, ",".join(map(str, witness))))


def decode(line):
    try:
        cells = line.split("\t")
        if len(cells) == 7:
            identity, group, n, atom_cell, node_cell, assertion_cell, status = cells
            sorts = ["Real"] * int(n)
            witness = ()
        elif len(cells) == 9:
            identity, group, n, sort_cell, atom_cell, node_cell, assertion_cell, status, witness_cell = cells
            sorts = sort_cell.split(",")
            witness = tuple(Fraction(value) for value in witness_cell.split(",")) if witness_cell else ()
        else:
            raise ToolError("column count")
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
        if not group or len(group) > 32 or len(sorts) != n or any(sort not in SORTS for sort in sorts):
            raise ToolError("invalid problem metadata")
        if not 2 <= n <= 40 or not 2 <= len(assertions) <= 40 or status not in ("pending", "sat", "unsat"):
            raise ToolError("invalid problem metadata")
        if any(i < 0 or i >= len(nodes) for i in assertions):
            raise ToolError("unknown assertion")
        if status == "sat" and len(witness) != n:
            raise ToolError("witness width")
        if status == "unsat" and witness:
            raise ToolError("unsat witness")
        problem = (identity, group, n, tuple(sorts), atoms, nodes, assertions, status, witness)
        if len(cells) == 9 and encode(problem) != line:
            raise ToolError("noncanonical problem encoding")
        return problem
    except (ValueError, ZeroDivisionError) as error:
        raise ToolError("malformed problem") from error


def header_meta(line):
    match = re.fullmatch(r"# problems=(\d+) groups=(\d+) seed=(\d+) cvc5=([0-9a-f]{64}) z3=([0-9a-f]{64}) sat=(.*) unsat=(.*)", line)
    if match:
        pairs = (match.group(6), match.group(7))
        sat = {g: int(v) for g, v in (pair.rsplit(":", 1) for pair in pairs[0].split(",") if pair)}
        unsat = {g: int(v) for g, v in (pair.rsplit(":", 1) for pair in pairs[1].split(",") if pair)}
        return {"problems": int(match.group(1)), "groups": int(match.group(2)), "seed": int(match.group(3)), "cvc5": match.group(4), "z3": match.group(5), "sat": sat, "unsat": unsat}
    match = re.fullmatch(r"# problems=(\d+) groups=(\d+) counts=(.*)", line)
    if match:
        counts = {g: int(v) for g, v in (pair.rsplit(":", 1) for pair in match.group(3).split(",") if pair)}
        return {"problems": int(match.group(1)), "groups": int(match.group(2)), "counts": counts}
    raise ToolError("missing header")


def logic_for(group, sorts):
    if group == "difference":
        return "QF_IDL"
    if any(sort == "Int" for sort in sorts) and any(sort == "Real" for sort in sorts):
        return "QF_LIRA"
    return "QF_LIA"


def numeral(value):
    value = Fraction(value)
    return str(value.numerator) if value.denominator == 1 else f"(/ {value.numerator} {value.denominator})"


def expression(coefficients, constant):
    terms = [f"(* {numeral(c)} x{i})" for i, c in enumerate(coefficients) if c]
    if constant or not terms:
        terms.append(numeral(constant))
    return terms[0] if len(terms) == 1 else f"(+ {' '.join(terms)})"

def idl_body(relation, left, lc, right, rc):
    i = next(k for k, c in enumerate(left) if c == 1)
    j = next((k for k, c in enumerate(left) if c == -1), None)
    constant = rc - lc
    if j is None:
        rhs = numeral(constant)
    elif constant:
        rhs = f"(+ x{j} {numeral(constant)})"
    else:
        rhs = f"x{j}"
    return f"{RELATIONS[relation]} x{i} {rhs}"


def smt(problem, model=True):
    _, _, n, sorts, atoms, nodes, assertions, _, _ = problem
    logic = logic_for(problem[1], sorts)
    lines = [f"(set-logic {logic})"] + [f"(declare-fun x{i} () {sorts[i]})" for i in range(n)]
    for i, (relation, left, lc, right, rc) in enumerate(atoms):
        if logic == "QF_IDL":
            lines.append(f"(define-fun a{i} () Bool ({idl_body(relation, left, lc, right, rc)}))")
        else:
            lines.append(f"(define-fun a{i} () Bool ({RELATIONS[relation]} {expression(left, lc)} {expression(right, rc)}))")
    names = {"n": "not", "&": "and", "|": "or", ">": "=>", "^": "xor"}
    for i, (op, *indices) in enumerate(nodes):
        body = f"a{indices[0]}" if op == "a" else f"({names[op]} {' '.join(f'n{j}' for j in indices)})"
        lines.append(f"(define-fun n{i} () Bool {body})")
    lines.extend(f"(assert n{i})" for i in assertions)
    tail = ["(check-sat)", "(get-model)", "(exit)", ""] if model else ["(check-sat)", "(exit)", ""]
    return "\n".join(lines + tail)

def load(path):
    lines = Path(path).read_text().splitlines()
    if len(lines) < 2 or not lines[0].startswith("# ") or lines[1] not in (COLUMNS, COLUMNS_LEGACY):
        raise ToolError("missing header")
    problems = [decode(line) for line in lines[2:]]
    if not problems or len({p[0] for p in problems}) != len(problems):
        raise ToolError("duplicate identity")
    groups = Counter(p[1] for p in problems)
    sat = Counter(p[1] for p in problems if p[7] == "sat")
    unsat = Counter(p[1] for p in problems if p[7] == "unsat")
    meta = header_meta(lines[0])
    if meta["problems"] != len(problems) or meta["groups"] != len(groups):
        raise ToolError("header mismatch")
    if "sat" in meta:
        if {g: v for g, v in meta["sat"].items() if v} != dict(sat) or {g: v for g, v in meta["unsat"].items() if v} != dict(unsat):
            raise ToolError("header status mismatch")
    else:
        if {g: v for g, v in meta["counts"].items() if v} != dict(groups):
            raise ToolError("header mismatch")
    return problems


def write(path, problems, seed, cvc5_sha, z3_sha):
    groups = Counter(p[1] for p in problems)
    sat = Counter(p[1] for p in problems if p[7] == "sat")
    unsat = Counter(p[1] for p in problems if p[7] == "unsat")
    ordered = lambda counter: ",".join(f"{g}:{counter[g]}" for g in GROUPS if counter[g])
    header = f"# problems={len(problems)} groups={len(groups)} seed={seed} cvc5={cvc5_sha} z3={z3_sha} sat={ordered(sat)} unsat={ordered(unsat)}"
    Path(path).write_text("\n".join([header, COLUMNS] + [encode(p) for p in problems]) + "\n")


def limit_memory():
    limit_bytes = MEMORY_LIMIT_KB * 1024
    resource.setrlimit(resource.RLIMIT_AS, (limit_bytes, limit_bytes))


def solver_answer(binary, kind, script, timeout):
    arguments = ["timeout", "-s", "KILL", str(timeout), binary]
    arguments += ["--produce-models", "--lang=smt2"] if kind == "cvc5" else ["-in"]
    try:
        completed = subprocess.run(arguments, input=script, text=True, capture_output=True, timeout=timeout + 30, check=False, preexec_fn=limit_memory)
    except (OSError, subprocess.TimeoutExpired) as error:
        raise ToolError(f"{kind} did not answer ({type(error).__name__})") from error
    statuses = [line.strip() for line in completed.stdout.splitlines() if line.strip() in ("sat", "unsat", "unknown")]
    if completed.returncode or len(statuses) != 1 or statuses[0] == "unknown":
        raise ToolError(f"{kind} did not answer (exit={completed.returncode}, statuses={statuses})")
    model = None
    if statuses[0] == "sat" and kind == "cvc5":
        model = {}
        for line in completed.stdout.splitlines():
            match = MODEL_FUN.match(line)
            if match:
                model[int(match.group(1)[1:])] = parse_model_value(match.group(2))
    return statuses[0], model


def parse_model_value(token):
    token = token.strip()
    if token.startswith("(") and token.endswith(")"):
        inner = token[1:-1].strip()
        if inner.startswith("/"):
            rest = inner[1:].strip()
            depth, start, terms = 0, 0, []
            for index, char in enumerate(rest):
                if char == "(":
                    depth += 1
                elif char == ")":
                    depth -= 1
                elif char == " " and depth == 0:
                    terms.append(rest[start:index])
                    start = index + 1
            terms.append(rest[start:])
            return parse_model_value(terms[0]) / parse_model_value(terms[1])
        if inner.startswith("-"):
            return -parse_model_value(inner[1:].strip())
    return Fraction(token)


def decide(problem, cvc5, z3, timeout):
    script = smt(problem)
    try:
        first, model = solver_answer(cvc5, "cvc5", script, timeout)
    except ToolError as error:
        return problem, "cvc5", str(error), None
    if first == "sat":
        width = len(problem[3])
        if model is None or len(model) != width or any(i not in model for i in range(width)):
            return problem, "cvc5", "model-missing", None
        point = [model[i] for i in range(width)]
        if not check_witness(problem, point):
            return problem, "cvc5", f"model-did-not-check: {point}", None
    try:
        second, _ = solver_answer(z3, "z3", smt(problem, model=False), timeout)
    except ToolError as error:
        return problem, "z3", str(error), None
    if first != second:
        return problem, "disagreement", f"cvc5={first} z3={second}", None
    witness = [model[i] for i in range(len(problem[3]))] if first == "sat" else []
    return problem, None, None, (second, witness)


def confirm(problems, cvc5, z3, timeout, jobs):
    if not cvc5 or not z3:
        raise ToolError("both solver paths are required")
    if not os.path.isfile(cvc5) or not os.path.isfile(z3):
        raise ToolError("solver binary missing")
    cvc5_sha = hashlib.sha256(Path(cvc5).read_bytes()).hexdigest()
    z3_sha = hashlib.sha256(Path(z3).read_bytes()).hexdigest()
    kept, dropped = [], []
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for problem, reason, detail, outcome in pool.map(lambda problem: decide(problem, cvc5, z3, timeout), problems):
            if outcome is None:
                dropped.append({"id": problem[0], "group": problem[1], "reason": reason, "detail": detail})
            else:
                status, witness = outcome
                kept.append((*problem[:-2], status, tuple(witness)))
    return kept, dropped, cvc5_sha, z3_sha


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=("generate", "confirm", "check"))
    parser.add_argument("--output", type=Path)
    parser.add_argument("--input", type=Path)
    parser.add_argument("--dropped", type=Path)
    parser.add_argument("--cvc5", default=os.environ.get("AXIOM_BENCH_CVC5"))
    parser.add_argument("--z3", default=os.environ.get("AXIOM_BENCH_Z3"))
    parser.add_argument("--seed", type=int, default=20261013)
    parser.add_argument("--timeout", type=int, default=60)
    parser.add_argument("--jobs", type=int, default=8)
    args = parser.parse_args()
    if args.command == "generate":
        problems = list(generate(args.seed))
        if args.output is None:
            raise ToolError("--output is required")
        write_problems(args.output, problems, args.seed)
        print(json.dumps({"problems": len(problems), "groups": len(GROUPS), "per_group": PER_GROUP}, sort_keys=True))
    else:
        if args.input is None:
            raise ToolError("--input is required")
        problems = load(args.input)
        if args.command == "confirm":
            if args.output is None or args.dropped is None:
                raise ToolError("--output and --dropped are required")
            kept, dropped, cvc5_sha, z3_sha = confirm(problems, args.cvc5, args.z3, args.timeout, args.jobs)
            write(args.output, kept, args.seed, cvc5_sha, z3_sha)
            args.dropped.write_text(json.dumps(dropped, indent=2) + "\n")
            reasons = Counter((d["group"], d["reason"]) for d in dropped)
            print(json.dumps({"kept": len(kept), "dropped": len(dropped), "groups": len(Counter(p[1] for p in kept)), "dropped_by_group": {f"{group}:{reason}": count for (group, reason), count in sorted(reasons.items())}, "cvc5": cvc5_sha, "z3": z3_sha}, sort_keys=True))
        else:
            if any(p[7] not in ("sat", "unsat") for p in problems):
                raise ToolError("unconfirmed status")
            bad = [p[0] for p in problems if p[7] == "sat" and not check_witness(p, list(p[8]))]
            if bad:
                raise ToolError(f"model that did not check: {bad[:8]}")
            meta = header_meta(args.input.read_text().splitlines()[0])
            sat = Counter(p[1] for p in problems if p[7] == "sat")
            unsat = Counter(p[1] for p in problems if p[7] == "unsat")
            print(json.dumps({"problems": len(problems), "groups": len(Counter(p[1] for p in problems)), "sat": dict(sat), "unsat": dict(unsat), "seed": meta.get("seed"), "sha256": hashlib.sha256(args.input.read_bytes()).hexdigest()}, sort_keys=True))
    return 0



if __name__ == "__main__":
    try:
        sys.exit(main())
    except ToolError as error:
        print(f"error: {error}", file=sys.stderr)
        sys.exit(1)
