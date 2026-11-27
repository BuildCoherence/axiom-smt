#!/usr/bin/env python3
"""Compare gate results and select a repeatable worker test sample."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import xml.etree.ElementTree as ET


NESTED_CHILD = (
    "axiom-smt",
    "engine::worker::scoped::tests::cleanup_regressions::parent_unwinding_forgets_worker_payload_without_aborting",
)


def listed_cases(listing):
    cases = {}
    for suite in listing["rust-suites"].values():
        if suite["status"] != "listed":
            raise ValueError(f"unlisted test binary: {suite['binary-id']}")
        for name, case in suite["testcases"].items():
            key = (suite["binary-id"], name)
            if key in cases:
                raise ValueError(f"duplicate test: {key}")
            mismatch = case["filter-match"]
            if mismatch["status"] != "matches" and not (
                case["ignored"] and mismatch.get("reason") == "ignored"
            ):
                raise ValueError(f"unexpected test filter: {key}: {mismatch}")
            cases[key] = "ignored" if case["ignored"] else "pending"
    if len(cases) != listing["test-count"]:
        raise ValueError("listed test count differs from inventory")
    return cases


def junit_cases(path):
    cases = {}
    for case in ET.parse(path).iter("testcase"):
        key = (case.attrib["classname"], case.attrib["name"])
        if key in cases:
            raise ValueError(f"duplicate result: {key}")
        failed = case.find("failure") is not None or case.find("error") is not None
        if case.find("skipped") is not None:
            raise ValueError(f"unexpected skipped result: {key}")
        cases[key] = "failed" if failed else "passed"
    return cases


def summarize(listing, results):
    cases = listed_cases(listing)
    for key, result in results.items():
        if cases.get(key) != "pending":
            raise ValueError(f"unexpected result: {key}")
        cases[key] = result
    counts = {state: sum(value == state for value in cases.values())
              for state in ("passed", "failed", "ignored", "pending")}
    return counts, cases


def libtest_cases(text, listing):
    binaries = {}
    for suite in listing["rust-suites"].values():
        binaries[Path(suite["binary-path"]).name] = suite["binary-id"]
    cases = {}
    duplicate = False
    nested = 0
    current = None
    for line in text.splitlines():
        if match := re.search(r"Running .*\(([^()]+)\)$", line):
            current = binaries.get(Path(match[1]).name)
        if match := re.match(r"test (\S+)(?: - should panic)? \.\.\. (ok|FAILED|ignored)(?:,.*)?$", line):
            if current is None:
                raise ValueError(f"result without a recognized binary: {line}")
            key = (current, match[1])
            state = {"ok": "passed", "FAILED": "failed", "ignored": "ignored"}[match[2]]
            if key in cases:
                if key != NESTED_CHILD or state != "passed" or cases[key] != state or duplicate:
                    raise ValueError(f"unexpected duplicate libtest result: {key}")
                duplicate = True
            cases[key] = state
        if match := re.match(
            r"test result: \S+ (\d+) passed; (\d+) failed; (\d+) ignored; .*? (\d+) filtered out;", line
        ):
            if int(match[4]):
                if match.groups()[:3] != ("1", "0", "0"):
                    raise ValueError("unexpected nested libtest totals")
                nested += 1
    if int(duplicate) != nested:
        raise ValueError("repeated results do not match nested libtest totals")
    return cases


def filter_value(value):
    escapes = {"\\": "\\\\", "\n": "\\n", "\r": "\\r", "\t": "\\t",
               "/": "\\/", ")": "\\)", ",": "\\,"}
    return "".join(escapes.get(char, char) for char in value)


def filter_union(parts):
    # Balanced exact selectors avoid regex limits and deep expression trees.
    while len(parts) > 1:
        parts = [f"({parts[index]} | {parts[index + 1]})"
                 if index + 1 < len(parts) else parts[index]
                 for index in range(0, len(parts), 2)]
    return parts[0]


def smoke_filter(listing, fraction):
    if not 0 < fraction <= 1:
        raise ValueError("smoke fraction must be in (0, 1]")
    available = {}
    for (binary, name), state in listed_cases(listing).items():
        if state == "pending":
            available.setdefault(binary, []).append(name)
    filters = []
    selected = 0
    for binary, names in sorted(available.items()):
        ranked = sorted(names, key=lambda name: hashlib.sha256(
            f"worker-smoke-v1\0{binary}\0{name}".encode()).digest())
        chosen = ranked[:max(1, round(len(ranked) * fraction))]
        selected += len(chosen)
        tests = filter_union([f"test(={filter_value(name)})" for name in sorted(chosen)])
        filters.append(f"(binary_id(={filter_value(binary)}) & {tests})")
    if not filters:
        raise ValueError("no non-ignored tests available")
    return filter_union(filters), selected, len(available)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    summary = commands.add_parser("summary")
    summary.add_argument("listing", type=Path)
    summary.add_argument("junit", type=Path)
    summary.add_argument("--libtest", type=Path)
    summary.add_argument("--output", type=Path, required=True)
    sample = commands.add_parser("smoke-config")
    sample.add_argument("listing", type=Path)
    sample.add_argument("config", type=Path)
    sample.add_argument("output", type=Path)
    sample.add_argument("--fraction", type=float, default=0.25)
    args = parser.parse_args()
    listing = json.loads(args.listing.read_text())
    if args.command == "summary":
        counts, cases = summarize(listing, junit_cases(args.junit))
        if args.libtest:
            before = libtest_cases(args.libtest.read_text(), listing)
            if before != cases:
                raise ValueError("libtest and nextest result sets differ")
        record = {"counts": counts, "results": [
            {"binary": binary, "test": name, "status": state}
            for (binary, name), state in sorted(cases.items())
        ]}
        args.output.write_text(json.dumps(record, indent=2) + "\n")
        print(" ".join(f"{state}={count}" for state, count in counts.items()))
        if counts["failed"] or counts["pending"]:
            raise SystemExit(1)
    else:
        expression, selected, binaries = smoke_filter(listing, args.fraction)
        config = args.config.read_text()
        config += "\n[profile.smoke]\ndefault-filter = " + json.dumps(expression) + "\n"
        args.output.write_text(config)
        print(f"selected={selected} binaries={binaries} fraction={args.fraction}")


if __name__ == "__main__":
    main()
