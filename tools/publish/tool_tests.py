#!/usr/bin/env python3
"""Run each tool test module in isolation and enforce the skip ceiling."""

import argparse
import importlib
import json
import os
import re
from pathlib import Path
import subprocess
import sys
import tempfile
import time
import unittest


ROOT = Path(__file__).resolve().parents[2]


def modules(root):
    return sorted(path for path in (root / "tools").rglob("test_*.py")
                  if not any(part in ("target", "__pycache__") for part in path.relative_to(root).parts))


def run_module(path, output):
    started = time.monotonic()
    sys.path.insert(0, str(path.parent))
    os.chdir(path.parent)
    module = importlib.import_module(path.stem)
    suite = unittest.defaultTestLoader.loadTestsFromModule(module)
    result = unittest.TextTestRunner(verbosity=1).run(suite)
    record = {"module": str(path), "tests": result.testsRun,
              "failures": len(result.failures), "errors": len(result.errors),
              "skipped": [{"test": test.id(), "reason": reason} for test, reason in result.skipped],
              "elapsed_seconds": time.monotonic() - started}
    output.write_text(json.dumps(record, indent=2) + "\n")
    return not result.wasSuccessful()


def check_ceiling(records, ceiling):
    skipped = sum(len(record["skipped"]) for record in records)
    limit = ceiling["max_skipped"]
    if isinstance(limit, bool) or not isinstance(limit, int) or limit < 0:
        raise ValueError("invalid Python skip ceiling")
    return skipped, skipped <= limit


def unique_fields(pairs: list[tuple[str, object]]) -> dict:
    result = {}
    for name, value in pairs:
        if name in result:
            raise ValueError(f"duplicate Python tier field: {name}")
        result[name] = value
    return result


def load_tiers(path: Path, discovered: dict[str, Path]) -> dict:
    registry = json.loads(path.read_text(), object_pairs_hook=unique_fields)
    if (not isinstance(registry, dict) or set(registry) != {"schema", "fast_max_skipped", "modules", "full_inputs"}
            or type(registry["schema"]) is not int or registry["schema"] != 1):
        raise ValueError("invalid Python tier registry schema")
    check_ceiling([], {"max_skipped": registry["fast_max_skipped"]})
    classified = registry["modules"]
    if not isinstance(classified, dict) or any(tier not in ("fast", "full") for tier in classified.values()):
        raise ValueError("invalid Python tier classification")
    full_inputs = registry["full_inputs"]
    if (not isinstance(full_inputs, list)
            or any(not isinstance(name, str) or "\\" in name
                   or any(part in ("", ".", "..") for part in name.split("/")) for name in full_inputs)
            or len(set(full_inputs)) != len(full_inputs)
            or not {name for name, tier in classified.items() if tier == "full"} <= set(full_inputs)):
        raise ValueError("invalid Python full-tier inputs")
    unknown = discovered.keys() - classified.keys()
    stale = classified.keys() - discovered.keys()
    if unknown or stale:
        raise ValueError("Python tier registry differs from discovery; unclassified: "
                         + ", ".join(sorted(unknown)) + "; stale: " + ", ".join(sorted(stale)))
    return registry


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=ROOT)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--ceiling", type=Path, default=ROOT / "tools/publish/python-skips.json")
    parser.add_argument("--module", type=Path)
    parser.add_argument("--tiers", type=Path, help="complete Python module tier registry")
    parser.add_argument("--tier", choices=("fast", "full"), help="default: full")
    parser.add_argument("--reused-from", metavar="SHA", help="original full verification commit for omitted modules")
    parser.add_argument("--exclude-module", action="append", default=[], metavar="RELATIVE_PATH",
                        help="exclude an exact repository-relative tool module from discovery")
    args = parser.parse_args()
    if args.module:
        if args.exclude_module:
            parser.error("--exclude-module cannot be combined with --module")
        if args.tier or args.tiers or args.reused_from:
            parser.error("tier selection cannot be combined with --module")
        return run_module(args.module.resolve(), args.out.resolve())
    root = args.root.resolve()
    discovered = {path.relative_to(root).as_posix(): path for path in modules(root)}
    excluded = sorted(set(args.exclude_module))
    unknown = set(excluded) - discovered.keys()
    if unknown:
        parser.error("unknown excluded tool module: " + ", ".join(sorted(unknown)))
    try:
        registry = load_tiers(args.tiers or ROOT / "tools/publish/python-tiers.json", discovered)
        ceiling = json.loads(args.ceiling.read_text())
        check_ceiling([], ceiling)
        if registry["fast_max_skipped"] > ceiling["max_skipped"]:
            raise ValueError("fast Python skip ceiling exceeds full ceiling")
    except (OSError, ValueError, KeyError, TypeError) as error:
        parser.error(str(error))
    tier = args.tier or "full"
    reused = [name for name in discovered if name not in excluded
              and tier == "fast" and registry["modules"][name] == "full"]
    if args.reused_from and (tier != "fast" or not re.fullmatch(r"[0-9a-f]{40}", args.reused_from)):
        parser.error("--reused-from requires --tier fast and a full lowercase commit SHA")
    if reused and not args.reused_from:
        parser.error("--tier fast requires --reused-from for full-tier modules")
    selected = [path for name, path in discovered.items() if name not in excluded and name not in reused]
    if tier == "fast":
        ceiling = {"max_skipped": registry["fast_max_skipped"]}
    args.out.mkdir(parents=True, exist_ok=True)
    records = []
    failed = False
    with tempfile.TemporaryDirectory(prefix="axiom-tool-tests-") as temporary:
        state = Path(temporary)
        env = os.environ.copy()
        env.update(AXIOM_SMT_DATA=str(state / "data"), AXIOM_SMT_STATE=str(state / "state"))
        for name in ("data", "state"):
            (state / name).mkdir(mode=0o700)
        for index, path in enumerate(selected):
            result_path = args.out / f"module-{index:03d}.json"
            result_path.unlink(missing_ok=True)
            print(f"tool module: {path.relative_to(root)}", flush=True)
            started = time.monotonic()
            completed = subprocess.run([sys.executable, str(Path(__file__).resolve()), "--module", str(path),
                                        "--out", str(result_path)], env=env)
            failed |= completed.returncode != 0
            if result_path.exists():
                record = json.loads(result_path.read_text())
            else:
                failed = True
                record = {"tests": 0, "failures": 0, "errors": 1, "skipped": [],
                          "elapsed_seconds": time.monotonic() - started,
                          "runner_returncode": completed.returncode}
            record["module"] = str(path.relative_to(root))
            result_path.write_text(json.dumps(record, indent=2) + "\n")
            records.append(record)
    skipped, within = check_ceiling(records, ceiling)
    summary = {"modules": len(records), "tests": sum(record["tests"] for record in records),
               "skipped": skipped, "skip_ceiling": within, "passed": not failed and within,
               "records": records, "excluded_modules": excluded, "tier": tier,
               "reused_modules": reused, "reused_from": args.reused_from,
               "max_skipped": ceiling["max_skipped"]}
    (args.out / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    if reused:
        print(f"Python full tier reused from {args.reused_from}: {len(reused)} modules", flush=True)
    print(f"Python tools: modules {summary['modules']} tests {summary['tests']} skipped {skipped} ceiling {within}")
    return not summary["passed"]


if __name__ == "__main__":
    raise SystemExit(main())
