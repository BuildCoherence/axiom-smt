#!/usr/bin/env python3
"""Run shared hosted CI commands with complete test accounting."""

import argparse
from contextlib import contextmanager, nullcontext
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time
import tomllib
import xml.etree.ElementTree as ET

import ci_test_source


ROOT = Path(__file__).resolve().parents[2]
FEATURES = {"plain": ["--no-default-features"], "proofs": ["--features", "proofs"],
            "certify": ["--no-default-features", "--features", "certify"],
            "proofs-certify": ["--features", "proofs,certify"], "all": ["--all-features"]}
MATRIX_FEATURES = tuple(feature for feature in FEATURES if feature != "all")
PARTS = (*ci_test_source.ROLES, "other")
SHARDS = range(1, 5)
SHARD_SECONDS = 1800
ARCHIVE_CARGO_OPTIONS = ("--config", "profile.test.package.axiom-smt.codegen-units=16")
FAULT_FEATURES = "certify,proofs,test-panic-injection"
# These two tests plant their fault in their own process, so each run selects one and sets its variable.
IN_PROCESS_FAULTS = (
    ("replay::deep_tests::internal_recovery_keeps_original_context_handles",
     {"AXIOM_SMT_TEST_CERTIFICATE": "sat-model"}),
    ("replay::deep_tests::incomplete_recovery_keeps_original_context_handles",
     {"AXIOM_SMT_TEST_PANIC": "check"}),
)
WEEKLY_FEATURES = "certify,two-worker"
# Each group selects library tests by name; the flag selects ignored tests instead of ordinary ones.
WEEKLY_GROUPS = (
    ("two-worker engine", r"^engine::worker::", False),
    ("two-worker encoding", r"^engine::encode::(.*::)?worker_check", False),
    ("two-worker sessions", r"^session::tests::(.*::)?two_worker", False),
    ("long checks", r"(^|::)weekly_", True),
)
WEEKLY_MODULES = (
    ("tools/bench/full_corpus", "check_admission_binaries"),
    ("tools/bench/checkpoint", "check_all_builds"),
)


def run(command, cwd=None, **kwargs):
    subprocess.run(command, cwd=ROOT if cwd is None else cwd, check=True, **kwargs)


def nextest_gate():
    path = ROOT / "tools/bench/nextest_gate.py"
    spec = importlib.util.spec_from_file_location("axiom_nextest_gate", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"duplicate JSON key: {key}")
        result[key] = value
    return result


def read_json(path):
    return json.loads(path.read_text(), object_pairs_hook=unique_object)


def digest(path):
    with path.open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()


def atomic_json(path, value):
    temporary = path.with_suffix(path.suffix + ".tmp")
    temporary.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")
    temporary.replace(path)


def exact_fields(value, fields):
    if not isinstance(value, dict) or set(value) != set(fields):
        raise ValueError(f"expected fields: {', '.join(fields)}")


def exact_children(path, names):
    if path.is_symlink() or not path.is_dir() or {child.name for child in path.iterdir()} != set(names):
        raise ValueError(f"missing or unexpected contents: {path}")


def checked_file(root, relative, expected):
    if relative != expected:
        raise ValueError(f"unexpected artifact path: {relative}")
    path = root
    for component in Path(expected).parts:
        path = path / component
        if path.is_symlink():
            raise ValueError(f"symlink artifact path: {path}")
    if not path.is_file():
        raise ValueError(f"missing artifact file: {path}")
    return path


def verify_file(root, record, name, expected):
    path = checked_file(root, record[name], expected)
    if digest(path) != record[name + "_sha256"]:
        raise ValueError(f"artifact digest mismatch: {path}")
    return path


def feature_inventory(directory, feature, archives=False, manifest=None):
    names = {"listings"}
    if manifest is None:
        names.add("manifest.json")
    if archives:
        names.add("archives")
    exact_children(directory, names)
    exact_children(directory / "listings", [part + ".json" for part in PARTS])
    if archives:
        exact_children(directory / "archives", [part + ".tar.zst" for part in PARTS])
    if manifest is None:
        manifest = read_json(checked_file(directory, "manifest.json", "manifest.json"))
    exact_fields(manifest, ("version", "feature", "parts"))
    if type(manifest["version"]) is not int or manifest["version"] != 1 or manifest["feature"] != feature:
        raise ValueError("wrong manifest version or feature")
    if not isinstance(manifest["parts"], list) or len(manifest["parts"]) != len(PARTS):
        raise ValueError("all fixed archive parts are required")
    gate = nextest_gate()
    combined = {}
    listings = {}
    seen_cases = set()
    for role, record in zip(PARTS, manifest["parts"]):
        exact_fields(record, ("role", "archive", "archive_sha256", "listing", "listing_sha256"))
        if record["role"] != role or record["archive"] != f"archives/{role}.tar.zst":
            raise ValueError("wrong archive role or path")
        for name in ("archive_sha256", "listing_sha256"):
            value = record[name]
            if not isinstance(value, str) or len(value) != 64 or any(c not in "0123456789abcdef" for c in value):
                raise ValueError("invalid artifact digest")
        if archives:
            verify_file(directory, record, "archive", f"archives/{role}.tar.zst")
        listing_path = verify_file(directory, record, "listing", f"listings/{role}.json")
        listing = read_json(listing_path)
        cases = gate.listed_cases(listing)
        if seen_cases & set(cases):
            raise ValueError("duplicate test across archive parts")
        seen_cases.update(cases)
        suites = listing["rust-suites"]
        if not isinstance(suites, dict) or not suites:
            raise ValueError("archive part has no suites")
        if role != "other" and set(suites) != {"axiom-smt"}:
            raise ValueError("library part must contain only the original library suite")
        for binary, suite in suites.items():
            if binary != suite["binary-id"]:
                raise ValueError("suite key differs from binary identity")
            if any(type(case["ignored"]) is not bool for case in suite["testcases"].values()):
                raise ValueError("ignored state must be boolean")
            if role == "other":
                if suite["kind"] not in ("bin", "test") or binary in combined:
                    raise ValueError("non-library suite must occur exactly once")
                combined[binary] = suite
            else:
                if suite["kind"] != "lib" or suite["binary-name"] != "axiom_smt":
                    raise ValueError("library suite identity changed")
                if binary not in combined:
                    combined[binary] = dict(suite, testcases={})
                combined[binary]["testcases"].update(suite["testcases"])
        listings[role] = listing
    for name in ("axiom-sat", "axiom-smt"):
        suite = combined.get("axiom-smt::bin/" + name, {})
        if suite.get("kind") != "bin" or suite.get("binary-name") != name:
            raise ValueError("missing original binary suite: " + name)
    union = {"rust-suites": combined, "test-count": len(seen_cases)}
    gate.listed_cases(union)
    return manifest, listings, union


def empty_output(directory):
    if directory.is_symlink() or (directory.exists() and any(directory.iterdir())):
        raise ValueError("output directory must be empty: " + str(directory))
    directory.mkdir(parents=True, exist_ok=True)


@contextmanager
def owned_directory(directory):
    if any(path.is_symlink() for path in (directory, *directory.parents)):
        raise ValueError("owned output must not traverse a symlink: " + str(directory))
    directory.parent.mkdir(parents=True, exist_ok=True)
    directory.mkdir()
    try:
        yield directory
    finally:
        shutil.rmtree(directory)


def other_directory(feature):
    return ROOT / "target/ci-archive" / feature / "other"


def archive_part(feature, role, directory, env, cwd, targets):
    archive_name = f"archives/{role}.tar.zst"
    listing_name = f"listings/{role}.json"
    run(["cargo", "nextest", "archive", "--locked", "--package", "axiom-smt", *FEATURES[feature],
         *ARCHIVE_CARGO_OPTIONS, *targets, "--archive-file", str(directory / archive_name)], env=env, cwd=cwd)
    with owned_directory(Path(env["CARGO_TARGET_DIR"]).parent / "listing-extract") as extraction:
        with (directory / listing_name).open("w") as output:
            run(["cargo", "nextest", "list", "--archive-file", str(directory / archive_name),
                 "--extract-to", str(extraction), "--message-format", "json"], stdout=output, env=env, cwd=cwd)
    return {"role": role, "archive": archive_name,
            "archive_sha256": digest(directory / archive_name),
            "listing": listing_name, "listing_sha256": digest(directory / listing_name)}


def archive(feature, directory):
    if any(os.environ.get(name) for name in ci_test_source.AMBIENT_COMPILER):
        raise ValueError("archive requires no inherited compiler flags or wrappers")
    empty_output(directory)
    (directory / "archives").mkdir()
    (directory / "listings").mkdir()
    target = Path(os.environ.get("CARGO_TARGET_DIR", ROOT / "target")).resolve()
    manifest = {"version": 1, "feature": feature, "parts": []}
    for role in ci_test_source.ROLES:
        with ci_test_source.prepare(ROOT, target / "ci-parts" / feature / role, role) as prepared:
            manifest["parts"].append(archive_part(feature, role, directory, prepared.environment(),
                                                  prepared.root, ["--lib"]))
    with owned_directory(other_directory(feature)) as other:
        env = dict(os.environ, CARGO_TARGET_DIR=str(other / "target"))
        manifest["parts"].append(archive_part(feature, "other", directory, env,
                                              ROOT, ["--bins", "--test", "*"]))
        run(["cargo", "test", "--locked", "--package", "axiom-smt", "--doc", *FEATURES[feature],
             *ARCHIVE_CARGO_OPTIONS], env=env)
    feature_inventory(directory, feature, archives=True, manifest=manifest)
    atomic_json(directory / "manifest.json", manifest)


def shard(feature, archive_directory, index, directory):
    started = time.monotonic()
    manifest, listings, _ = feature_inventory(archive_directory, feature, archives=True)
    identity = digest(archive_directory / "manifest.json")
    empty_output(directory)
    (directory / "parts").mkdir()
    receipt = {"version": 1, "feature": feature, "index": index, "inventory_sha256": identity, "parts": []}
    gate = nextest_gate()
    for role, record in zip(PARTS, manifest["parts"]):
        part = directory / "parts" / role
        part.mkdir()
        store = part / "nextest"
        config = part / "store.toml"
        config.write_text("[store]\ndir = " + json.dumps(str(store)) + "\n")
        command = ["cargo", "nextest", "run", "--archive-file", str(archive_directory / record["archive"]),
                   "--tool-config-file", "ci:" + str(config), "--workspace-remap", str(ROOT),
                   "--profile", "gate", "--partition", f"slice:{index}/4", "--test-threads", "2"]
        remaining = SHARD_SECONDS - (time.monotonic() - started)
        if remaining <= 0:
            raise ValueError("logical shard exceeded thirty minutes")
        context = owned_directory(other_directory(feature)) if role == "other" else nullcontext()
        with context as extraction:
            if extraction is not None:
                command.extend(("--extract-to", str(extraction)))
            try:
                completed = subprocess.run(command, cwd=ROOT, timeout=remaining)
            finally:
                junit = store / "gate/junit.xml"
                if junit.exists():
                    shutil.copy2(junit, part / "junit.xml")
        completed.check_returncode()
        result = part / "junit.xml"
        cases = gate.junit_cases(result)
        counts, _ = gate.summarize(listings[role], cases)
        if counts["failed"]:
            raise ValueError("archive part has failed cases")
        receipt["parts"].append({"role": role, "junit": f"parts/{role}/junit.xml", "junit_sha256": digest(result)})
    if time.monotonic() - started >= SHARD_SECONDS:
        raise ValueError("logical shard exceeded thirty minutes")
    atomic_json(directory / "complete.json", receipt)


def account(feature, inventory, results):
    _, listings, union = feature_inventory(inventory, feature)
    if len(results) != len(SHARDS):
        raise ValueError("four shard result directories are required")
    gate = nextest_gate()
    combined = {}
    per_part = {role: {} for role in PARTS}
    for index, result in zip(SHARDS, results):
        receipt = read_json(checked_file(result, "complete.json", "complete.json"))
        exact_fields(receipt, ("version", "feature", "index", "inventory_sha256", "parts"))
        if (type(receipt["version"]) is not int or receipt["version"] != 1
                or receipt["feature"] != feature or type(receipt["index"]) is not int or receipt["index"] != index
                or receipt["inventory_sha256"] != digest(inventory / "manifest.json")):
            raise ValueError("shard completion identity mismatch")
        if not isinstance(receipt["parts"], list) or len(receipt["parts"]) != len(PARTS):
            raise ValueError("incomplete logical shard")
        exact_children(result / "parts", PARTS)
        for role, record in zip(PARTS, receipt["parts"]):
            exact_fields(record, ("role", "junit", "junit_sha256"))
            if record["role"] != role:
                raise ValueError("wrong shard part role")
            path = verify_file(result, record, "junit", f"parts/{role}/junit.xml")
            cases = gate.junit_cases(path)
            if set(cases) & set(combined):
                raise ValueError("duplicate test across shards")
            gate.summarize(listings[role], cases)
            per_part[role].update(cases)
            combined.update(cases)
    for role in PARTS:
        counts, _ = gate.summarize(listings[role], per_part[role])
        if counts["failed"] or counts["pending"]:
            raise ValueError("shards did not pass every selected test")
    counts, _ = gate.summarize(union, combined)
    print("test accounting: " + json.dumps(counts, sort_keys=True))
    return counts


def aggregate(needs):
    if not isinstance(needs, dict) or not needs or any(
            not isinstance(value, dict) or value.get("result") != "success" for value in needs.values()):
        raise ValueError("a required job failed, was cancelled, or was skipped")
    print(f"aggregate: {len(needs)} jobs succeeded")


def smoke(output=None):
    if output is not None and (output.exists() or output.is_symlink()):
        raise ValueError("solver smoke receipt must be a new file")
    command = ["cargo", "build", "--locked", "--package", "axiom-smt", "--bin", "axiom-smt",
               "--no-default-features"]
    run(command)
    target = ROOT / os.environ.get("CARGO_TARGET_DIR", "target")
    binary = target / "debug/axiom-smt"
    prefix = ("(set-logic QF_UF)\n(declare-sort U 0)\n(declare-const a U)\n(declare-const b U)\n"
              "(declare-fun f (U) U)\n(assert (= a b))\n")
    cases = (("sat", "(assert (= (f a) (f b)))\n"),
             ("unsat", "(assert (distinct (f a) (f b)))\n"))
    results = []
    for expected, assertion in cases:
        source = prefix + assertion + "(check-sat)\n"
        result = subprocess.run([str(binary)], input=source, text=True, cwd=ROOT,
                                capture_output=True, timeout=30)
        observed = result.stdout.strip()
        if result.returncode != 0 or observed != expected:
            raise ValueError(f"solver smoke expected {expected}, received {observed!r}, exit {result.returncode}")
        results.append({"expected": expected, "observed": observed,
                        "input_sha256": hashlib.sha256(source.encode()).hexdigest()})
    receipt = {"schema": "axiom-smt-smoke/1", "profile": "dev", "feature": "plain",
               "command": command, "results": results}
    if output is not None:
        atomic_json(output, receipt)
    print("solver smoke: sat and unsat passed")
    return receipt


def nextest(package, *arguments, env=None, cwd=None):
    """Run one selection; an empty selection fails instead of passing."""
    run(["cargo", "nextest", "run", "--locked", "--package", package, "--profile", "gate",
         "--no-tests", "fail", *arguments], env=env, cwd=cwd)


def faults():
    """Run every process-boundary test with fault injection compiled in."""
    nextest("axiom-smt", "--no-default-features", "--features", FAULT_FEATURES, "--test", "*")
    native = ["--no-default-features", "--features", "certify,proofs,axiom-smt/test-panic-injection",
              "--run-ignored", "all"]
    exact = [f"test(={name})" for name, _ in IN_PROCESS_FAULTS]
    nextest("axiom-native-consumer", *native, "-E", f"not ({' | '.join(exact)})")
    for selection, (_, env) in zip(exact, IN_PROCESS_FAULTS):
        nextest("axiom-native-consumer", *native, "-E", selection, env=dict(os.environ, **env))


def weekly_library():
    """Build library tests in the archive roles, because one whole build exceeds a hosted runner's memory."""
    options = ["--no-default-features", "--features", WEEKLY_FEATURES, "--lib", *ARCHIVE_CARGO_OPTIONS]
    target = Path(os.environ.get("CARGO_TARGET_DIR", ROOT / "target")).resolve()
    empty = {group for group, _, _ in WEEKLY_GROUPS}
    parts = target / "ci-parts"
    parts.mkdir(parents=True, exist_ok=True)
    for role in ci_test_source.ROLES:
        # A fresh parent per run: a killed run leaves its copy behind, and prepare refuses an existing directory.
        with (tempfile.TemporaryDirectory(prefix="weekly-", dir=parts) as parent,
              ci_test_source.prepare(ROOT, Path(parent) / role, role) as prepared):
            place = {"env": prepared.environment(), "cwd": prepared.root}
            with tempfile.TemporaryFile() as output:
                run(["cargo", "nextest", "list", "--locked", "--package", "axiom-smt", *options,
                     "--message-format", "json"], stdout=output, **place)
                output.seek(0)
                suites = json.load(output)["rust-suites"].values()
            cases = [(name, case["ignored"]) for suite in suites for name, case in suite["testcases"].items()]
            for group, pattern, ignored in WEEKLY_GROUPS:
                if any(state == ignored and re.search(pattern, name) for name, state in cases):
                    print(f"weekly: {group}, library part {role}", flush=True)
                    nextest("axiom-smt", *options, "--run-ignored", "only" if ignored else "default",
                            "-E", f"test(/{pattern}/)", **place)
                    empty.discard(group)
    if empty:
        raise ValueError("no weekly test matches: " + ", ".join(sorted(empty)))


def weekly():
    """Run the checks that are too slow or too remote from shipped code for every landing."""
    weekly_library()
    for directory, module in WEEKLY_MODULES:
        print(f"weekly: {module}", flush=True)
        run([sys.executable, "-m", "unittest", module], cwd=ROOT / directory)


def scan(fork: bool = False) -> None:
    command = [sys.executable, str(ROOT / "tools/publish/scan.py"), "full", "--repo", str(ROOT)]
    if fork:
        command.append("--generic-only")
    subprocess.run(command, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    for name in ("clippy", "archive", "shard"):
        item = commands.add_parser(name)
        item.add_argument("feature", choices=FEATURES if name == "clippy" else MATRIX_FEATURES)
        if name == "archive":
            item.add_argument("--out", type=Path, required=True)
        if name == "shard":
            item.add_argument("--archive", type=Path, required=True)
            item.add_argument("--index", type=int, choices=SHARDS, required=True)
            item.add_argument("--out", type=Path, required=True)
    item = commands.add_parser("account")
    item.add_argument("feature", choices=MATRIX_FEATURES)
    item.add_argument("inventory", type=Path)
    item.add_argument("results", type=Path, nargs="+")
    item = commands.add_parser("account-all")
    item.add_argument("--inventories", type=Path, required=True)
    item.add_argument("--results", type=Path, required=True)
    item = commands.add_parser("aggregate")
    item.add_argument("--tiered", action="store_true")
    item = commands.add_parser("smoke")
    item.add_argument("--out", type=Path)
    for name in ("fetch", "toolchain", "scan", "faults", "weekly"):
        commands.add_parser(name)
    args = parser.parse_args()
    if args.command == "fetch":
        run(["cargo", "fetch", "--locked"])
    elif args.command == "clippy":
        run(["cargo", "clippy", "--package", "axiom-smt", *FEATURES[args.feature],
             "--all-targets", "--", "-D", "warnings"])
    elif args.command == "faults":
        faults()
    elif args.command == "weekly":
        weekly()
    elif args.command == "archive":
        archive(args.feature, args.out.resolve())
    elif args.command == "shard":
        shard(args.feature, args.archive.resolve(), args.index, args.out.resolve())
    elif args.command == "account":
        account(args.feature, args.inventory, args.results)
    elif args.command == "account-all":
        exact_children(args.inventories, ["inventory-" + feature for feature in MATRIX_FEATURES])
        exact_children(args.results, [f"shard-{feature}-{index}" for feature in MATRIX_FEATURES for index in SHARDS])
        for feature in MATRIX_FEATURES:
            inventory = args.inventories / ("inventory-" + feature)
            results = [args.results / f"shard-{feature}-{index}" for index in SHARDS]
            account(feature, inventory, results)
    elif args.command == "aggregate":
        needs = json.loads(os.environ["NEEDS_JSON"])
        if args.tiered:
            import verification
            decision = json.loads(needs["decision"]["outputs"]["decision"])
            verification.validate_ci_needs(ROOT, os.environ["GITHUB_SHA"], needs, decision,
                                           branch=os.environ.get("GITHUB_REF_NAME", ""))
            if decision["mode"] == "reuse":
                print("reused from " + decision["proof"]["sha"])
            else:
                print("full verification passed")
        else:
            aggregate(needs)
    elif args.command == "smoke":
        smoke(args.out)
    elif args.command == "toolchain":
        expected = tomllib.loads((ROOT / "rust-toolchain.toml").read_text())["toolchain"]["channel"]
        actual = subprocess.check_output(["rustc", "--version"], text=True).split()[1]
        if actual != expected:
            raise ValueError("rust-toolchain.toml differs from the flake compiler")
        print(f"toolchain agreement: {actual}")
    else:
        fork = False
        if os.environ.get("GITHUB_EVENT_NAME") == "pull_request":
            event = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_text())
            head = event["pull_request"]["head"]["repo"]
            base = event["pull_request"]["base"]["repo"]
            fork = head["full_name"] != base["full_name"]
        scan(fork=fork)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, TypeError, ET.ParseError, subprocess.SubprocessError) as error:
        print(f"CI check failed: {error}", file=sys.stderr)
        raise SystemExit(1)
