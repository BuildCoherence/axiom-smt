#!/usr/bin/env python3
"""Run each tool test module in isolation and enforce the skip ceiling."""

import argparse
import importlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[2]


def modules(root):
    paths = []
    for directory in (root / "axiom-smt/tools", root / "tools/publish"):
        paths.extend(path for path in directory.rglob("test_*.py")
                     if not any(part in ("target", "__pycache__") for part in path.parts))
    return sorted(paths)


def run_module(path, output):
    sys.path.insert(0, str(path.parent))
    os.chdir(path.parent)
    module = importlib.import_module(path.stem)
    suite = unittest.defaultTestLoader.loadTestsFromModule(module)
    result = unittest.TextTestRunner(verbosity=1).run(suite)
    record = {"module": str(path), "tests": result.testsRun,
              "failures": len(result.failures), "errors": len(result.errors),
              "skipped": [{"test": test.id(), "reason": reason} for test, reason in result.skipped]}
    output.write_text(json.dumps(record, indent=2) + "\n")
    return not result.wasSuccessful()


def check_ceiling(records, ceiling):
    skipped = sum(len(record["skipped"]) for record in records)
    limit = ceiling["max_skipped"]
    if isinstance(limit, bool) or not isinstance(limit, int) or limit < 0:
        raise ValueError("invalid Python skip ceiling")
    return skipped, skipped <= limit


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=ROOT)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--ceiling", type=Path, default=ROOT / "tools/publish/python-skips.json")
    parser.add_argument("--module", type=Path)
    parser.add_argument("--exclude-module", action="append", default=[], metavar="RELATIVE_PATH",
                        help="exclude an exact repository-relative tool module from discovery")
    args = parser.parse_args()
    if args.module:
        if args.exclude_module:
            parser.error("--exclude-module cannot be combined with --module")
        return run_module(args.module.resolve(), args.out.resolve())
    root = args.root.resolve()
    discovered = {path.relative_to(root).as_posix(): path for path in modules(root)}
    excluded = sorted(set(args.exclude_module))
    unknown = set(excluded) - discovered.keys()
    if unknown:
        parser.error("unknown excluded tool module: " + ", ".join(sorted(unknown)))
    selected = [path for name, path in discovered.items() if name not in excluded]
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
            print(f"tool module: {path.relative_to(root)}", flush=True)
            completed = subprocess.run([sys.executable, str(Path(__file__).resolve()), "--module", str(path),
                                        "--out", str(result_path)], env=env)
            failed |= completed.returncode != 0
            if result_path.exists():
                record = json.loads(result_path.read_text())
                record["module"] = str(path.relative_to(root))
                result_path.write_text(json.dumps(record, indent=2) + "\n")
                records.append(record)
            else:
                failed = True
    skipped, within = check_ceiling(records, json.loads(args.ceiling.read_text()))
    summary = {"modules": len(records), "tests": sum(record["tests"] for record in records),
               "skipped": skipped, "skip_ceiling": within, "passed": not failed and within,
               "records": records, "excluded_modules": excluded}
    (args.out / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(f"Python tools: modules {summary['modules']} tests {summary['tests']} skipped {skipped} ceiling {within}")
    return not summary["passed"]


if __name__ == "__main__":
    raise SystemExit(main())
