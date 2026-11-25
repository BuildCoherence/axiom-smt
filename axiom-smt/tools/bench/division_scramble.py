#!/usr/bin/env python3
"""Validate the official scrambler against the retained scrambled inputs, then scramble the rows that lack them.

The scrambler is SMT-COMP's own (github.com/SMT-COMP/scrambler). Its Single Query wrapper,
`process.single-query-challenge-track`, raises the stack limit to 1 GiB and runs
`scrambler -term_annot pattern -seed SEED` with the benchmark on standard input.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import resource
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import division_gate as gate  # noqa: E402
import division_pilot as pilot  # noqa: E402
import materialize_2026_selection as selection  # noqa: E402

SCHEMA = "axiom-division-scramble-v1"
SCRAMBLER_ARGS = ("-term_annot", "pattern")
STACK_BYTES = 1 << 30
SCRAMBLE_SECONDS = 600


def _stack():
    hard = resource.getrlimit(resource.RLIMIT_STACK)[1]
    if hard != resource.RLIM_INFINITY and hard < STACK_BYTES:
        raise OSError(f"stack hard limit {hard} is below {STACK_BYTES}")
    resource.setrlimit(resource.RLIMIT_STACK, (STACK_BYTES, hard))


def scramble(scrambler, original, seed, incremental=False):
    """The scrambled bytes, or None and the reason the scrambler refused."""
    if not Path(original).is_file():
        return None, "original missing"
    try:
        with open(original, "rb") as stdin:
            options = [*SCRAMBLER_ARGS, "-seed", str(seed)]
            if incremental:
                options += ["-incremental", "true"]
            done = subprocess.run([str(scrambler), *options], stdin=stdin,
                                  capture_output=True, timeout=SCRAMBLE_SECONDS, preexec_fn=_stack)
    except subprocess.TimeoutExpired:
        return None, f"no output within {SCRAMBLE_SECONDS} s"
    if done.returncode != 0 or not done.stdout:
        detail = done.stderr.decode("utf-8", "replace").strip().splitlines()[-1:]
        return None, f"exit {done.returncode}" + "".join(f": {line[:300]}" for line in detail)
    prefix = b"(set-option :print-success true)\n" if incremental else b""
    return prefix + done.stdout, None


def pin(scrambler):
    return {"path": str(scrambler), "sha256": selection.digest(scrambler),
            "argv": [*SCRAMBLER_ARGS, "-seed", "{seed}"], "stack_bytes": STACK_BYTES}


def _parallel(work, items):
    with ThreadPoolExecutor(max_workers=len(os.sched_getaffinity(0))) as pool:
        return list(pool.map(work, items))


def validate(scrambler, originals, scrambled, output):
    """Re-scramble every retained scrambled file from its original and seed, and compare the bytes."""
    items = [(seed, path.relative_to(root)) for seed, root in sorted(scrambled.items())
             for path in sorted(Path(root).rglob("*")) if path.is_file()]

    def work(item):
        seed, relative = item
        retained = (Path(scrambled[seed]) / relative).read_bytes()
        produced, reason = scramble(scrambler, originals / relative, seed)
        problem = reason or (None if produced == retained else "bytes differ")
        return {"seed": seed, "file": str(relative), "sha256": pilot.sha(retained), "problem": problem}

    rows = _parallel(work, items)
    mismatches = [row for row in rows if row["problem"]]
    receipt = {"schema": SCHEMA + "-validation", "scrambler": pin(scrambler), "originals": str(originals),
               "scrambled": {str(seed): str(root) for seed, root in sorted(scrambled.items())},
               "files": len(rows), "reproduced": len(rows) - len(mismatches), "mismatches": mismatches,
               "listing": [[row["seed"], row["file"], row["sha256"]] for row in rows], "finished_at": pilot.now()}
    pilot.write_new(output, receipt)
    return receipt


def clean_validation(path, scrambler):
    """The validation receipt, refused unless it covers this scrambler and reproduced every file."""
    receipt = json.loads(Path(path).read_bytes())
    if receipt.get("schema") != SCHEMA + "-validation" or receipt["scrambler"] != pin(scrambler):
        raise ValueError("scrambler validation covers another scrambler binary or protocol")
    if receipt["mismatches"] or receipt["reproduced"] != receipt["files"] or not receipt["files"]:
        raise ValueError("scrambler validation did not reproduce every retained scrambled file")
    return receipt


def scramble_rows(scrambler, originals, scrambled, inventory, validation, output):
    """Scramble every row of the logic at every seed into its seed root; a refusal stays a row of the receipt."""
    validated = {(seed, name): digest for seed, name, digest in clean_validation(validation, scrambler)["listing"]}
    population = gate.inventory_population(inventory, pilot.TRACK)
    items = [(row["id"], seed) for row in sorted(population, key=lambda row: row["id"])
             if row["logic"] == pilot.LOGIC for seed in gate.SEEDS]

    def work(item):
        identity, seed = item
        target = Path(scrambled[seed]) / identity
        if (seed, identity) in validated:
            return {"id": identity, "seed": seed, "state": "validated", "sha256": validated[(seed, identity)]}
        produced, reason = scramble(scrambler, originals / identity, seed)
        if produced is None:
            return {"id": identity, "seed": seed, "state": "refused", "reason": reason}
        if target.exists():
            if target.read_bytes() != produced:
                return {"id": identity, "seed": seed, "state": "differs"}
        else:
            target.parent.mkdir(parents=True, exist_ok=True)
            partial = target.with_name(f".{target.name}.{os.getpid()}.partial")
            partial.write_bytes(produced)
            os.replace(partial, target)
        return {"id": identity, "seed": seed, "state": "scrambled", "sha256": pilot.sha(produced)}

    rows = _parallel(work, items)
    counts = {state: sum(row["state"] == state for row in rows) for state in ("validated", "scrambled", "refused",
                                                                             "differs")}
    receipt = {"schema": SCHEMA + "-run", "scrambler": pin(scrambler),
               "validation_sha256": selection.digest(Path(validation)), "counts": counts, "rows": rows,
               "finished_at": pilot.now()}
    pilot.write_new(output, receipt)
    return receipt


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    for name in ("validate", "scramble"):
        command = commands.add_parser(name)
        command.add_argument("--scrambler", type=Path, required=True)
        command.add_argument("--originals", type=Path, required=True, help="root holding each row's original file")
        command.add_argument("--scrambled", action="append", required=True, help="SEED=ROOT, once per seed")
        command.add_argument("--output", type=Path, required=True, help="new receipt file")
    commands.choices["scramble"].add_argument("--inventory", type=Path, required=True)
    commands.choices["scramble"].add_argument("--validation", type=Path, required=True)
    args = parser.parse_args()
    scrambled = {int(item.split("=", 1)[0]): Path(item.split("=", 1)[1]).resolve() for item in args.scrambled}
    scrambler, originals = args.scrambler.resolve(), args.originals.resolve()
    if args.command == "validate":
        receipt = validate(scrambler, originals, scrambled, args.output)
        print(json.dumps({key: receipt[key] for key in ("files", "reproduced")} | {
            "mismatches": [row["file"] for row in receipt["mismatches"]][:20]}))
        raise SystemExit(1 if receipt["mismatches"] else 0)
    receipt = scramble_rows(scrambler, originals, scrambled, args.inventory.resolve(), args.validation, args.output)
    print(json.dumps(receipt["counts"]))
    raise SystemExit(1 if receipt["counts"]["differs"] else 0)


if __name__ == "__main__":
    main()
