#!/usr/bin/env python3
"""Run the worker delivery gate in the caller's development environment."""

import argparse
import ast
from dataclasses import asdict
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

from common import (DEFAULT_TIMEOUT, Interrupted, command_env, digest, parse_tests,
                    run_command, set_cpus, signal_handlers)
import sections


FEATURE_SETS = (
    ("--no-default-features",),
    ("--features", "proofs"),
    ("--no-default-features", "--features", "certify"),
    ("--features", "proofs,certify"),
)
DIGEST = re.compile(r"[0-9a-fA-F]{64}\Z")
PIN_FILE = "axiom-smt/tools/bench/checkpoint/candidate_supplemental.py"


def reviewed_sources(tree: Path, extra: Path | None) -> tuple[bool, str]:
    module = ast.parse((tree / PIN_FILE).read_text())
    definitions = [node.value for node in module.body if isinstance(node, ast.Assign)
                   and any(isinstance(target, ast.Name) and target.id == "REVIEWED_STATUS_SOURCES"
                           for target in node.targets)]
    if len(definitions) != 1:
        raise ValueError("expected one literal REVIEWED_STATUS_SOURCES pin map")
    pins = ast.literal_eval(definitions[0])
    allowed = json.loads(extra.read_text()) if extra else {}
    if not isinstance(pins, dict) or not pins or not isinstance(allowed, dict):
        raise ValueError("reviewed digests must be path-to-digest maps")
    for mapping in (pins, allowed):
        for relative, values in mapping.items():
            if not isinstance(relative, str) or Path(relative).is_absolute() or ".." in Path(relative).parts:
                raise ValueError("reviewed source paths must be repository relative")
            values = [values] if isinstance(values, str) else values
            if (not isinstance(values, list) or not values
                    or any(not isinstance(value, str) or not DIGEST.fullmatch(value) for value in values)):
                raise ValueError(f"{relative}: expected SHA-256 digest or nonempty digest list")
    changed = []
    for relative, pin in sorted(pins.items()):
        accepted = [pin] if isinstance(pin, str) else pin
        additional = allowed.get(relative, [])
        if isinstance(additional, str):
            additional = [additional]
        found = digest(tree / relative)
        if found.lower() not in {value.lower() for value in accepted + additional}:
            changed.append(f"{relative}: tree {found} reviewed {','.join(accepted)}")
    for relative, values in sorted(allowed.items()):
        if relative not in pins:
            accepted = [values] if isinstance(values, str) else values
            found = digest(tree / relative)
            if found.lower() not in {value.lower() for value in accepted}:
                changed.append(f"{relative}: tree {found} reviewed {','.join(accepted)}")
    return not changed, (" ; ".join(changed) if changed else f"{len(pins.keys() | allowed.keys())} sources match")


def parse_changed(data: bytes) -> list[str]:
    fields = iter(data.split(b"\0"))
    paths = []
    for field in fields:
        if not field:
            continue
        if len(field) < 4 or field[2:3] != b" ":
            raise ValueError("invalid git status record")
        status = field[:2]
        if b"R" in status or b"C" in status:
            next(fields)
        if b"D" not in status:
            paths.append(field[3:].decode(errors="surrogateescape"))
    return paths


def changed_paths(tree: Path) -> list[str]:
    result = subprocess.run(["git", "status", "--porcelain=v1", "-z", "--untracked-files=all"],
                            cwd=tree, capture_output=True, check=True, timeout=DEFAULT_TIMEOUT,
                            env=dict(os.environ, GIT_OPTIONAL_LOCKS="0"))
    return parse_changed(result.stdout)


def reference(value: str | None) -> tuple[str | None, Path | None]:
    if value is None:
        return None, None
    if DIGEST.fullmatch(value):
        return value.lower(), None
    path = Path(value).resolve()
    return digest(path), path


class Gate:
    def __init__(self, args: argparse.Namespace):
        self.args = args
        self.tree = args.tree.resolve()
        self.crate = self.tree / "axiom-smt"
        self.out = args.out.resolve()
        self.out.mkdir(parents=True, exist_ok=True)
        self.env = command_env(self.out)
        self.rows: list[dict] = []
        self.references: dict[str, tuple[str | None, Path | None] | Exception] = {}

    def freeze_references(self) -> None:
        snapshots: Path | None = None
        for name, value in (("default", self.args.reference_default),
                            ("certify", self.args.reference_certify)):
            try:
                expected, binary = reference(value)
                if binary:
                    if snapshots is None:
                        snapshots = Path(tempfile.mkdtemp(prefix="references-", dir=self.out))
                    snapshot = snapshots / name
                    shutil.copy2(binary, snapshot)
                    binary = snapshot
                    expected = digest(snapshot)
                self.references[name] = expected, binary
            except (OSError, ValueError) as error:
                self.references[name] = error

    def record(self, name: str, ok: bool, detail: str = "", **fields) -> None:
        self.rows.append({"step": name, "ok": ok, "detail": detail, **fields})
        (self.out / "summary.json").write_text(json.dumps(self.rows, indent=2) + "\n")
        print(f"{name} {'OK' if ok else 'FAILED'}" + (f" {detail}" if detail else ""), flush=True)

    def command(self, name: str, command: list[str], *, root: bool = False) -> tuple[int, str]:
        return run_command(command, self.tree if root else self.crate,
                           self.out / f"{name}.log", self.env, self.args.timeout)

    def simple(self, name: str, command: list[str], *, root: bool = False) -> None:
        code, _ = self.command(name, command, root=root)
        self.record(name, code == 0, f"rc={code}", rc=code)

    def build(self, name: str, features: tuple[str, ...]) -> None:
        step = f"release-{name}"
        code, _ = self.command(step, ["cargo", "build", "--release", *features, "--bin", "axiom-smt"])
        if code:
            self.record(step, False, f"rc={code}", rc=code)
            return
        try:
            binary = self.out / f"axiom-{name}"
            shutil.copy2(self.out / "target/release/axiom-smt", binary)
            found = digest(binary)
            ref = self.references[name]
            if isinstance(ref, Exception):
                raise ref
            expected, ref_binary = ref
            equal = expected is None or found == expected
            detail = found + (" reference=not-supplied" if expected is None else f" reference={expected}")
            if not equal:
                if ref_binary:
                    difference = "\n".join(sections.compare(ref_binary, binary)) + "\n"
                else:
                    difference = "section comparison unavailable: reference is a SHA-256 digest, not a binary\n"
                (self.out / f"{step}-sections.log").write_text(difference)
            self.record(step, equal, detail, sha256=found, reference=expected, rc=code)
        except (OSError, ValueError) as error:
            self.record(step, False, str(error), rc=code)

    def suite(self, name: str, features: tuple[str, ...]) -> None:
        code, text = self.command(name, ["cargo", "test", *features, "--no-fail-fast"])
        results = parse_tests(text)
        ok = code == 0 and results.ran_tests and not results.failed and not results.names
        detail = (f"passed={results.passed} failed={results.failed} ignored={results.ignored} rc={code}"
                  + (" failing=" + ",".join(results.names) if results.names else ""))
        self.record(name, ok, detail, rc=code, **asdict(results))

    def run(self) -> int:
        if not (self.crate / "Cargo.toml").is_file():
            raise ValueError("tree must contain axiom-smt/Cargo.toml")
        self.freeze_references()
        self.simple("fmt", ["cargo", "fmt", "--check"])
        self.build("default", FEATURE_SETS[0])
        self.build("certify", FEATURE_SETS[2])
        for index, features in enumerate(FEATURE_SETS, 1):
            self.suite(f"test-{index}", features)
        for index, feature in enumerate(self.args.feature_set, 1):
            self.suite(f"test-extra-{index}", ("--features", feature))
        for index, features in enumerate((*FEATURE_SETS, ("--all-features",)), 1):
            self.simple(f"clippy-{index}", ["cargo", "clippy", *features, "--all-targets", "--", "-D", "warnings"])
        for checker in ("document-contract-check", "architecture-doc-check"):
            self.simple(checker, [sys.executable, f".github/workflows/scripts/{checker}.py"], root=True)
        try:
            paths = changed_paths(self.tree)
            for step, suffix, command in (
                ("prettier", ".md", ["prettier", "--check"]),
                ("rustfmt-tests", "_tests.rs", ["rustfmt", "--check", "--edition", "2021"]),
            ):
                selected = [path for path in paths if path.endswith(suffix) and (self.tree / path).is_file()]
                if selected:
                    self.simple(step, [*command, *selected], root=True)
                else:
                    self.record(step, True, "no changed files")
        except (OSError, ValueError, subprocess.SubprocessError, StopIteration) as error:
            self.record("changed-files", False, str(error))
        try:
            ok, detail = reviewed_sources(self.tree, self.args.reviewed_digests)
            self.record("reviewed-sources", ok, detail)
        except (OSError, ValueError, SyntaxError) as error:
            self.record("reviewed-sources", False, str(error))
        return int(any(not row["ok"] for row in self.rows))


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tree", type=Path)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--cpus")
    parser.add_argument("--reference-default")
    parser.add_argument("--reference-certify")
    parser.add_argument("--reviewed-digests", type=Path,
                        help="extra reviewed digests: JSON map of repo-relative paths to digest(s)")
    parser.add_argument("--feature-set", action="append", default=[],
                        help="add a whole-suite cargo test --features NAME run (repeatable)")
    parser.add_argument("--timeout", type=float, default=DEFAULT_TIMEOUT)
    args = parser.parse_args()
    try:
        set_cpus(args.cpus)
        with signal_handlers():
            return Gate(args).run()
    except Interrupted as error:
        print(f"gate: interrupted by signal {error.signum}", file=sys.stderr)
        return 128 + error.signum
    except (OSError, ValueError) as error:
        print(f"gate: {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
