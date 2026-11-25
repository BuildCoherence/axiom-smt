#!/usr/bin/env python3
"""Stale check-context comparison.

Runs one session with the caller's environment (the fault is planted by
setting AXIOM_SMT_TEST_STALE_UNSAT_DEPTH in it) over a fixed trace, then runs
a fresh session (that variable removed) for each check and compares the
answers. Exits non-zero with the failing check named when the planted answer
diverges from the fresh answer; with the variable unset both sessions agree
and the run passes.
"""
import os
import subprocess
import sys
import tempfile
from pathlib import Path

ENV_VAR = "AXIOM_SMT_TEST_STALE_UNSAT_DEPTH"


def run_session(binary: Path, commands: list[str], planted: bool) -> list[str]:
    with tempfile.NamedTemporaryFile(mode="w", suffix=".smt2", delete=False) as f:
        f.write("\n".join(commands) + "\n(exit)\n")
        path = f.name
    try:
        env = os.environ.copy()
        if not planted:
            env.pop(ENV_VAR, None)
        result = subprocess.run(
            [str(binary), path],
            env=env,
            capture_output=True,
            text=True,
            timeout=120,
        )
        if result.returncode != 0:
            print(
                f"FAIL: solver exited {result.returncode}: {result.stderr.strip()}",
                file=sys.stderr,
            )
            sys.exit(2)
        answers = []
        for line in result.stdout.splitlines():
            line = line.strip()
            if line in ("sat", "unsat", "unknown"):
                answers.append(line)
        return answers
    finally:
        Path(path).unlink(missing_ok=True)


def main() -> None:
    if len(sys.argv) != 3:
        print(f"usage: {sys.argv[0]} <binary> <trace.smt2>", file=sys.stderr)
        sys.exit(2)
    binary = Path(sys.argv[1])
    trace = Path(sys.argv[2])
    commands = [line for line in trace.read_text().splitlines() if line.strip()]
    check_indices = [
        i for i, c in enumerate(commands) if c.lower().startswith("(check-sat")
    ]
    if not check_indices:
        print("FAIL: no check-sat in trace", file=sys.stderr)
        sys.exit(2)
    planted = run_session(binary, commands, True)
    if len(planted) != len(check_indices):
        print(
            f"FAIL: planted session returned {len(planted)} answers, "
            f"expected {len(check_indices)}",
            file=sys.stderr,
        )
        sys.exit(2)
    for idx, check_index in enumerate(check_indices):
        fresh = run_session(binary, commands[: check_index + 1], False)
        if not fresh:
            print(
                f"FAIL: fresh session for check {idx + 1} returned no answer",
                file=sys.stderr,
            )
            sys.exit(2)
        fresh_answer = fresh[-1]
        if planted[idx] != fresh_answer:
            print(
                f"FAIL: check {idx + 1} planted={planted[idx]} fresh={fresh_answer}",
                file=sys.stderr,
            )
            sys.exit(1)
    print("PASS")
    sys.exit(0)


if __name__ == "__main__":
    main()
