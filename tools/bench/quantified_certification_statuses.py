#!/usr/bin/env python3
"""Reference statuses of the quantified-certificate checker fixtures.

Each checker fixture ("check-*.smt2") under
tests/fixtures/quantified-certification/ states its expected status in a
"(set-info :status ...)" line; the evaluator's fixtures beside them have their
own manifest. This tool runs cvc5 and Z3 on the exact bytes of every checker
fixture and writes check-statuses.tsv beside them: the file, its sha256, the
expected status and each solver's answer, under a header naming each solver
binary's sha256 and the options used.

A row counts only when both solvers answer the expected status; an unknown, a
timeout or a disagreement is unresolved evidence and fails the run. A sat
answer is an oracle for the fixture's status only: it verifies no model and no
certificate.

The solvers are located by AXIOM_BENCH_CVC5 / AXIOM_BENCH_Z3 (or --cvc5 /
--z3). "--check" recomputes every row and compares it with the file instead of
writing it. Without solvers, "--offline" checks the file against the fixture
bytes only.
"""

import argparse
import hashlib
import os
import re
import subprocess
import sys
from pathlib import Path

FIXTURES = Path(__file__).resolve().parents[2] / "crates/axiom-smt/tests" / "fixtures" / "quantified-certification"
TABLE = FIXTURES / "check-statuses.tsv"
COLUMNS = ["file", "sha256", "expected_status", "cvc5", "z3"]
CVC5_OPTIONS = ["--finite-model-find"]
Z3_OPTIONS = ["-in"]
TIMEOUT_SECONDS = 60
STATUSES = ("sat", "unsat")


def sha256(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def expected_status(text):
    found = re.findall(r"\(set-info :status (sat|unsat)\)", text)
    if len(found) != 1:
        raise ValueError("a fixture states exactly one status")
    return found[0]


def fixture_rows():
    """The fixture-side columns of every row, in file-name order."""
    rows = []
    for path in sorted(FIXTURES.glob("check-*.smt2")):
        rows.append({"file": path.name, "sha256": sha256(path),
                     "expected_status": expected_status(path.read_text())})
    return rows


def answer(command, stdin=None):
    try:
        result = subprocess.run(command, stdin=stdin, capture_output=True, text=True,
                                timeout=TIMEOUT_SECONDS)
    except subprocess.TimeoutExpired:
        return "timeout"
    lines = result.stdout.split()
    return lines[0] if lines else "error"


def solve(row, cvc5, z3):
    path = FIXTURES / row["file"]
    row["cvc5"] = answer([cvc5, *CVC5_OPTIONS, str(path)])
    with open(path) as script:
        row["z3"] = answer([z3, *Z3_OPTIONS], stdin=script)
    return row


def header(cvc5, z3):
    return [
        "# cvc5 sha256 %s options %s" % (sha256(cvc5), " ".join(CVC5_OPTIONS)),
        "# z3 sha256 %s options %s" % (sha256(z3), " ".join(Z3_OPTIONS)),
        "\t".join(COLUMNS),
    ]


def render(lines, rows):
    body = ["\t".join(row[column] for column in COLUMNS) for row in rows]
    return "\n".join(lines + body) + "\n"


def read_table(text):
    """The header comments and the rows of a statuses table."""
    lines = text.splitlines()
    comments = [line for line in lines if line.startswith("#")]
    body = [line for line in lines if not line.startswith("#")]
    if not body or body[0].split("\t") != COLUMNS:
        raise ValueError("the column line is missing or wrong")
    if any(len(line.split("\t")) != len(COLUMNS) for line in body[1:]):
        raise ValueError("a row has the wrong number of cells")
    rows = [dict(zip(COLUMNS, line.split("\t"))) for line in body[1:]]
    return comments, rows


def problems(rows, fixtures):
    """Every way the table fails: a fixture missing, changed bytes, or a
    solver answer that is not the expected status."""
    found = []
    if [row["file"] for row in rows] != [row["file"] for row in fixtures]:
        found.append("the rows are not one per fixture, in file-name order")
    for row, fixture in zip(rows, fixtures):
        for column in ("sha256", "expected_status"):
            if row[column] != fixture[column]:
                found.append("%s: %s differs from the fixture" % (row["file"], column))
        if row["expected_status"] not in STATUSES:
            found.append("%s: expected status %r" % (row["file"], row["expected_status"]))
        for solver in ("cvc5", "z3"):
            if row[solver] != row["expected_status"]:
                found.append("%s: %s answered %r" % (row["file"], solver, row[solver]))
    return found


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--cvc5", default=os.environ.get("AXIOM_BENCH_CVC5"))
    parser.add_argument("--z3", default=os.environ.get("AXIOM_BENCH_Z3"))
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--offline", action="store_true")
    args = parser.parse_args()
    fixtures = fixture_rows()
    if args.offline:
        _, rows = read_table(TABLE.read_text())
        found = problems(rows, fixtures)
    else:
        if not args.cvc5 or not args.z3:
            parser.error("cvc5 and Z3 are needed: AXIOM_BENCH_CVC5 / AXIOM_BENCH_Z3 or --cvc5 / --z3")
        rows = [solve(dict(row), args.cvc5, args.z3) for row in fixtures]
        text = render(header(args.cvc5, args.z3), rows)
        print(text, end="")
        found = problems(rows, fixtures)
        if args.check:
            if text != TABLE.read_text():
                found.append("the table differs from a fresh run")
        elif not found:
            TABLE.write_text(text)
    for problem in found:
        print(problem, file=sys.stderr)
    return 1 if found else 0


if __name__ == "__main__":
    sys.exit(main())
