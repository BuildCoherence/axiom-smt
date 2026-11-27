#!/usr/bin/env python3
"""Generate QF_UFLRA, QF_UFLIA, QF_UFIDL, QF_AUFLIA and QF_ALIA scripts and replay every SAT model in a reference.

Extends `fuzz_qf_uflra.py` (its rational spelling and reserved names) to the five logics the script route answers
SAT only: uninterpreted functions over Int or Real, arrays from Int to Int and to arrays of Int, and Boolean
structure. Each script runs through the binary under test with `:produce-models` and `get-model`. A `sat` answer is
replayed: the script's declarations are replaced by the printed model's definitions and the reference must answer
`sat`. A `sat` the reference refutes on the original script, a model the reference does not accept, an `unsat`, or
an error is a disagreement. One JSON row per script in the ledger; the summary line counts answers and disagreements.

usage: fuzz_uf_arrays_arithmetic.py --binary B --reference CVC5 --cases N --seed S --ledger PATH [--jobs J]
       [--cpus 0,1,...] [--timeout SECONDS]
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
import json
from pathlib import Path
import random
import re
import subprocess
import threading

from fuzz_qf_uflra import render_rational

LOGICS = ("QF_UFLRA", "QF_UFLIA", "QF_UFIDL", "QF_AUFLIA", "QF_ALIA")
DEFAULT_TIMEOUT_SECONDS = 10.0
MEMORY_LIMIT_KB = 16_000_000
MAX_CONSTANT = 6
STATUS = re.compile(r"^(sat|unsat|unknown)\s*$", re.MULTILINE)


def render_real(value):
    """An exact rational as a strictly Real-sorted term: decimals, never integer numerals."""
    magnitude = abs(value)
    text = f"{magnitude.numerator}.0"
    if magnitude.denominator != 1:
        text = f"(/ {text} {magnitude.denominator}.0)"
    return f"(- {text})" if value < 0 else text


class Script:
    """One random script of one logic: declarations, assertions, and the rendering of both."""

    def __init__(self, rng, logic):
        self.rng = rng
        self.logic = logic
        self.number = "Real" if logic == "QF_UFLRA" else "Int"
        self.arrays = logic in ("QF_AUFLIA", "QF_ALIA")
        self.functions = logic != "QF_ALIA"
        self.difference = logic == "QF_UFIDL"
        self.constants = [f"x{i}" for i in range(rng.randint(2, 4))]
        self.booleans = [f"p{i}" for i in range(rng.randint(0, 2))]
        self.function_table = []
        if self.functions:
            for i in range(rng.randint(1, 3)):
                arity = rng.randint(1, 2)
                result = "Bool" if rng.random() < 0.2 else self.number
                self.function_table.append((f"f{i}", arity, result))
        self.array_names = [f"a{i}" for i in range(rng.randint(1, 3))] if self.arrays else []
        self.nested = ["m0"] if self.arrays and rng.random() < 0.3 else []

    def literal(self):
        value = Fraction(self.rng.randint(-MAX_CONSTANT, MAX_CONSTANT))
        if self.number == "Real":
            if self.rng.random() < 0.3:
                value /= self.rng.randint(1, 4)
            return render_real(value)
        return render_rational(value)

    def array(self, depth):
        """An array term of sort (Array Int Int)."""
        choices = ["name"] * 3
        if depth > 0:
            choices += ["store", "nested"] if self.nested else ["store"]
        kind = self.rng.choice(choices)
        if kind == "store":
            return f"(store {self.array(depth - 1)} {self.integer(depth - 1)} {self.integer(depth - 1)})"
        if kind == "nested":
            return f"(select {self.nested[0]} {self.integer(depth - 1)})"
        return self.rng.choice(self.array_names)

    def integer(self, depth):
        """A term of the number sort (Int in the array logics)."""
        choices = ["constant", "constant", "literal"]
        if depth > 0:
            if self.functions and any(r == self.number for _, _, r in self.function_table):
                choices += ["apply", "apply"]
            if self.arrays:
                choices += ["select", "select"]
            if not self.difference:
                choices += ["sum", "scale"]
        kind = self.rng.choice(choices)
        if kind == "constant":
            return self.rng.choice(self.constants)
        if kind == "literal":
            return self.literal()
        if kind == "apply":
            name, arity, _ = self.rng.choice([f for f in self.function_table if f[2] == self.number])
            return f"({name} {' '.join(self.integer(depth - 1) for _ in range(arity))})"
        if kind == "select":
            return f"(select {self.array(depth - 1)} {self.integer(depth - 1)})"
        if kind == "sum":
            return f"(+ {self.integer(depth - 1)} {self.integer(depth - 1)})"
        coefficient = Fraction(self.rng.choice([-2, -1, 2, 3]))
        coefficient = render_real(coefficient) if self.number == "Real" else render_rational(coefficient)
        return f"(* {coefficient} {self.integer(depth - 1)})"

    def atom(self, depth):
        choices = ["compare", "compare", "equal"]
        if self.booleans:
            choices.append("boolean")
        if any(r == "Bool" for _, _, r in self.function_table):
            choices.append("predicate")
        if self.arrays:
            choices.append("array-equal")
        kind = self.rng.choice(choices)
        if kind == "boolean":
            return self.rng.choice(self.booleans)
        if kind == "predicate":
            name, arity, _ = self.rng.choice([f for f in self.function_table if f[2] == "Bool"])
            return f"({name} {' '.join(self.integer(depth) for _ in range(arity))})"
        if kind == "array-equal":
            return f"(= {self.array(depth)} {self.array(depth)})"
        operator = self.rng.choice(["<=", "<", ">=", ">", "="] if kind == "compare" else ["=", "distinct"])
        if self.difference and operator not in ("=", "distinct"):
            # Difference logic: (op (- t u) c).
            return f"({operator} (- {self.integer(depth)} {self.integer(depth)}) {self.literal()})"
        return f"({operator} {self.integer(depth)} {self.integer(depth)})"

    def formula(self, depth):
        if depth <= 0 or self.rng.random() < 0.5:
            atom = self.atom(2)
            return f"(not {atom})" if self.rng.random() < 0.3 else atom
        kind = self.rng.choice(["and", "or", "or", "=>", "ite"])
        if kind == "ite":
            return f"(ite {self.formula(depth - 1)} {self.formula(depth - 1)} {self.formula(depth - 1)})"
        return f"({kind} {self.formula(depth - 1)} {self.formula(depth - 1)})"

    def declarations(self):
        lines = [f"(declare-fun {name} () {self.number})" for name in self.constants]
        lines += [f"(declare-fun {name} () Bool)" for name in self.booleans]
        for name, arity, result in self.function_table:
            lines.append(f"(declare-fun {name} ({' '.join([self.number] * arity)}) {result})")
        lines += [f"(declare-fun {name} () (Array Int Int))" for name in self.array_names]
        lines += [f"(declare-fun {name} () (Array Int (Array Int Int)))" for name in self.nested]
        return lines

    def assertions(self):
        return [f"(assert {self.formula(2)})" for _ in range(self.rng.randint(1, 5))]


def generate(seed, index):
    """The script of case `index` under `seed`: its logic, declarations and assertions."""
    rng = random.Random(f"{seed}:{index}")
    logic = LOGICS[index % len(LOGICS)]
    script = Script(rng, logic)
    return logic, script.declarations(), script.assertions()


def run(command, text, cpu, timeout):
    limited = ["bash", "-c", f'ulimit -v {MEMORY_LIMIT_KB}; exec taskset -c {cpu} timeout -s 9 {timeout} "$@"',
               "run", *command]
    return subprocess.run(limited, input=text, capture_output=True, text=True, errors="replace")


def status(process):
    """The first status line, `timeout` for a run its limit killed, or `error`."""
    match = STATUS.search(process.stdout)
    if match:
        return match.group(1)
    return "timeout" if process.returncode in (-9, 137) else "error"


def model_definitions(response):
    """The `define-fun` lines of a printed model, which lists one definition per line."""
    return [line.strip() for line in response.splitlines() if line.strip().startswith("(define-fun ")]


def check(arguments, index, cpu):
    logic, declarations, assertions = generate(arguments.seed, index)
    body = "\n".join(declarations + assertions)
    script = f"(set-option :produce-models true)\n(set-logic {logic})\n{body}\n(check-sat)\n(get-model)\n(exit)\n"
    ours = run([arguments.binary], script, cpu, arguments.timeout)
    answer = status(ours)
    reference_options = ["--arrays-exp"] if "Array" in body else []
    plain = f"(set-logic {logic})\n{body}\n(check-sat)\n(exit)\n"
    reference = status(run([arguments.reference, *reference_options], plain, cpu, arguments.timeout))
    row = {"case": index, "logic": logic, "ours": answer, "reference": reference}
    if answer == "sat":
        definitions = model_definitions(ours.stdout)
        replay = f"(set-logic {logic})\n" + "\n".join(definitions + assertions) + "\n(check-sat)\n(exit)\n"
        row["replay"] = status(run([arguments.reference, *reference_options], replay, cpu, arguments.timeout))
        row["disagreement"] = row["replay"] != "sat" or reference == "unsat"
    else:
        row["disagreement"] = answer not in ("unknown", "timeout")
    if row["disagreement"]:
        row["script"] = script
        row["response"] = ours.stdout[-4000:]
    return row


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--binary", required=True)
    parser.add_argument("--reference", required=True)
    parser.add_argument("--cases", type=int, required=True)
    parser.add_argument("--seed", type=int, required=True)
    parser.add_argument("--ledger", type=Path, required=True)
    parser.add_argument("--cpus", default="0")
    parser.add_argument("--timeout", type=float, default=DEFAULT_TIMEOUT_SECONDS)
    arguments = parser.parse_args()
    cpus = arguments.cpus.split(",")
    lock = threading.Lock()
    rows = []

    def one(index):
        row = check(arguments, index, cpus[index % len(cpus)])
        with lock, arguments.ledger.open("a") as ledger:
            ledger.write(json.dumps(row) + "\n")
            rows.append(row)

    with ThreadPoolExecutor(max_workers=len(cpus)) as pool:
        list(pool.map(one, range(arguments.cases)))
    counts = {}
    for row in rows:
        key = f"{row['logic']} ours={row['ours']} reference={row['reference']}"
        counts[key] = counts.get(key, 0) + 1
    for key in sorted(counts):
        print(key, counts[key])
    replayed = sum(1 for row in rows if row["ours"] == "sat")
    print(f"scripts {len(rows)} sat {replayed} disagreements {sum(row['disagreement'] for row in rows)}")


if __name__ == "__main__":
    main()
