#!/usr/bin/env python3
"""Assumption variant of an SMT-LIB script.

Every second (check-sat) becomes a (check-sat-assuming): the (assert ...)
command on the line immediately before it is named (zz_assume_<k>, k the
0-based index of that check-sat) by a nullary Boolean define-fun, and the
check asks for the answer assuming that name. Checks with no assert line
directly before them stay (check-sat), as do the first, third, fifth...
checks. Everything else is unchanged.

Deterministic: the same input gives the same output bytes.

Usage:
  assume_variant.py --in FILE --out DIR [--name NAME]
writes DIR/NAME (default NAME = the base name of FILE).
"""
import argparse
from pathlib import Path


def assume_variant(text):
    """The assertion on the line before a (check-sat) becomes an assumption
    (every second check)."""
    lines = text.splitlines()
    out = []
    counter = 0
    for line in lines:
        if (line.strip() == "(check-sat)" and out
                and out[-1].startswith("(assert ") and counter % 2 == 0):
            body = out.pop()[len("(assert "):-1]
            name = f"zz_assume_{counter}"
            out.append(f"(define-fun {name} () Bool {body})")
            out.append(f"(check-sat-assuming ({name}))")
        else:
            out.append(line)
        if line.strip() == "(check-sat)":
            counter += 1
    return "\n".join(out) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--in", dest="src", required=True,
                        help="the script to transform")
    parser.add_argument("--out", required=True, help="output directory")
    parser.add_argument("--name",
                        help="output file name (default: the input's)")
    args = parser.parse_args()
    name = args.name or Path(args.src).name
    out = Path(args.out)
    out.mkdir(parents=True, exist_ok=True)
    (out / name).write_text(assume_variant(Path(args.src).read_text()))
    print(f"{out / name}")


if __name__ == "__main__":
    main()
