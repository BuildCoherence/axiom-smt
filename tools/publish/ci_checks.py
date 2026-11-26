#!/usr/bin/env python3
"""Run shared hosted CI commands with complete test accounting."""

import argparse
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tomllib


ROOT = Path(__file__).resolve().parents[2]
FEATURES = {"plain": ["--no-default-features"], "proofs": ["--features", "proofs"],
            "certify": ["--no-default-features", "--features", "certify"],
            "proofs-certify": ["--features", "proofs,certify"], "all": ["--all-features"]}


def run(command, **kwargs):
    subprocess.run(command, cwd=ROOT / "axiom-smt", check=True, **kwargs)


def aggregate(needs):
    if not isinstance(needs, dict) or not needs or any(
            not isinstance(value, dict) or value.get("result") != "success" for value in needs.values()):
        raise ValueError("a required job failed, was cancelled, or was skipped")
    print(f"aggregate: {len(needs)} jobs succeeded")


def account(listing, results):
    path = ROOT / "axiom-smt/tools/bench/nextest_gate.py"
    spec = importlib.util.spec_from_file_location("axiom_nextest_gate", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    combined = {}
    if len(results) != 4:
        raise ValueError("four shard result files are required")
    for result in results:
        shard = module.junit_cases(result)
        if set(shard) & set(combined):
            raise ValueError("duplicate test across shards")
        combined.update(shard)
    counts, _ = module.summarize(json.loads(listing.read_text()), combined)
    print("test accounting: " + json.dumps(counts, sort_keys=True))
    if counts["failed"] or counts["pending"]:
        raise ValueError("shards did not pass every selected test")
    return counts


def scan():
    fork = False
    if os.environ.get("GITHUB_EVENT_NAME") == "pull_request":
        event = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_text())
        head = event["pull_request"]["head"]["repo"]
        base = event["pull_request"]["base"]["repo"]
        fork = head["full_name"] != base["full_name"]
    command = [sys.executable, str(ROOT / "tools/publish/scan.py"), "full", "--repo", str(ROOT)]
    if fork:
        command.append("--generic-only")
    subprocess.run(command, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    for name in ("clippy", "archive", "shard"):
        item = commands.add_parser(name)
        item.add_argument("feature", choices=FEATURES)
        if name == "archive":
            item.add_argument("--out", type=Path, required=True)
        if name == "shard":
            item.add_argument("--archive", type=Path, required=True)
            item.add_argument("--index", type=int, choices=range(1, 5), required=True)
            item.add_argument("--out", type=Path, required=True)
    item = commands.add_parser("account")
    item.add_argument("listing", type=Path)
    item.add_argument("results", type=Path, nargs="+")
    item = commands.add_parser("account-all")
    item.add_argument("--inventories", type=Path, required=True)
    item.add_argument("--results", type=Path, required=True)
    commands.add_parser("fetch")
    commands.add_parser("aggregate")
    commands.add_parser("toolchain")
    commands.add_parser("scan")
    args = parser.parse_args()
    if args.command == "fetch":
        for manifest in ("Cargo.toml", "tools/bench/native_consumer/Cargo.toml"):
            run(["cargo", "fetch", "--locked", "--manifest-path", manifest])
    elif args.command == "clippy":
        run(["cargo", "clippy", *FEATURES[args.feature], "--all-targets", "--", "-D", "warnings"])
    elif args.command == "archive":
        args.out = args.out.resolve()
        args.out.mkdir(parents=True, exist_ok=True)
        archive = args.out / "tests.tar.zst"
        run(["cargo", "nextest", "archive", "--locked", *FEATURES[args.feature], "--archive-file", str(archive)])
        with (args.out / "listing.json").open("w") as output:
            run(["cargo", "nextest", "list", "--archive-file", str(archive), "--message-format", "json"], stdout=output)
        run(["cargo", "test", "--locked", "--doc", *FEATURES[args.feature]])
    elif args.command == "shard":
        args.out = args.out.resolve()
        args.out.mkdir(parents=True, exist_ok=True)
        store = args.out / "nextest"
        config = args.out / "store.toml"
        config.write_text("[store]\ndir = " + json.dumps(str(store)) + "\n")
        command = ["cargo", "nextest", "run", "--archive-file", str(args.archive.resolve()),
                   "--tool-config-file", "ci:" + str(config),
                   "--workspace-remap", str(ROOT / "axiom-smt"), "--profile", "gate",
                   "--partition", f"slice:{args.index}/4", "--test-threads", "2"]
        completed = subprocess.run(command, cwd=ROOT / "axiom-smt")
        junit = store / "gate/junit.xml"
        if junit.exists():
            shutil.copy2(junit, args.out / "junit.xml")
        completed.check_returncode()
    elif args.command == "account":
        account(args.listing, args.results)
    elif args.command == "account-all":
        features = ("plain", "proofs", "certify", "proofs-certify")
        expected = {f"shard-{feature}-{index}" for feature in features for index in range(1, 5)}
        actual = {path.name for path in args.results.iterdir() if path.name.startswith("shard-")}
        if actual != expected:
            raise ValueError("missing or unexpected shard result artifact")
        for feature in features:
            listing = args.inventories / ("inventory-" + feature) / "listing.json"
            results = [args.results / f"shard-{feature}-{index}" / "junit.xml" for index in range(1, 5)]
            account(listing, results)
    elif args.command == "aggregate":
        aggregate(json.loads(os.environ["NEEDS_JSON"]))
    elif args.command == "toolchain":
        expected = tomllib.loads((ROOT / "rust-toolchain.toml").read_text())["toolchain"]["channel"]
        actual = subprocess.check_output(["rustc", "--version"], text=True).split()[1]
        if actual != expected:
            raise ValueError("rust-toolchain.toml differs from the flake compiler")
        print(f"toolchain agreement: {actual}")
    else:
        scan()


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as error:
        print(f"CI check failed: {error}", file=sys.stderr)
        raise SystemExit(1)
