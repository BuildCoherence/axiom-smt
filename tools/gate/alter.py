#!/usr/bin/env python3
"""Run independent line alterations, restoring source bytes after each run.

Spec: {"feature_args": "--no-default-features --lib", "baseline_filter": "tests",
"mutants": [{"name": "example", "file": "src/example.rs", "line": 1,
"expect": "old text", "replace": "whole new line, or empty to delete", "filter": "tests"}]}.
Paths are relative to axiom-smt. skip_baseline is optional. Non-red rows exit nonzero.
"""

import argparse
from dataclasses import asdict, dataclass
import hashlib
import json
import os
from pathlib import Path
import re
import shlex
import sys
import tempfile

from common import (DEFAULT_TIMEOUT, Interrupted, command_env, digest, parse_tests,
                    restoring, run_command, set_cpus, signal_handlers)


MARKER = "MUTANT-APPLIED-DO-NOT-COPY"
COMPILE_ERROR = re.compile(r"^error(?:\[E\d+\]|: could not compile)", re.MULTILINE)


@dataclass(frozen=True)
class Alteration:
    name: str
    relative: str
    path: Path
    line: int
    original: bytes
    changed: bytes
    filter: str


def source_path(crate: Path, relative: str) -> Path:
    candidate = Path(relative)
    path = crate / candidate
    if candidate.is_absolute() or ".." in candidate.parts or not candidate.parts:
        raise ValueError(f"source must be relative to axiom-smt: {relative}")
    if path.resolve() != path.absolute():
        raise ValueError(f"symbolic source path refused: {relative}")
    return path


def prepare(crate: Path, spec: dict) -> tuple[list[Alteration], list[dict]]:
    rows: list[dict] = []
    alterations: list[Alteration] = []
    names: set[str] = set()
    mutants = spec["mutants"]
    if not isinstance(mutants, list) or not mutants:
        raise ValueError("mutants must be a nonempty list")
    for item in mutants:
        name, relative, number = item["name"], item["file"], item["line"]
        expected, replacement = item["expect"], item["replace"]
        if not isinstance(name, str) or not name or name in names:
            raise ValueError("alteration names must be nonempty and unique")
        names.add(name)
        if (type(number) is not int or number < 1 or not isinstance(relative, str)
                or not isinstance(expected, str) or not expected or not isinstance(replacement, str)):
            raise ValueError(f"{name}: invalid line, file, expect, or replace")
        path = source_path(crate, relative)
        original = path.read_bytes()
        lines = original.split(b"\n")
        index = number - 1
        if index >= len(lines) or expected.encode() not in lines[index]:
            rows.append({"name": name, "status": "text-mismatch", "file": relative, "line": number})
            continue
        changed = lines.copy()
        if replacement == "":
            del changed[index]
        else:
            changed[index] = replacement.encode()
        if b"\n".join(changed) == original:
            raise ValueError(f"{name}: alteration does not change the source")
        filter_words = item.get("filter", "")
        shlex.split(filter_words)
        alterations.append(Alteration(name, relative, path, number, original,
                                      b"\n".join(changed), filter_words))
    return alterations, rows


def write_bytes(path: Path, data: bytes) -> None:
    with path.open("wb") as target:
        target.write(data)
        target.flush()
        os.fsync(target.fileno())


def restore(crate: Path) -> None:
    marker = crate / MARKER
    record = json.loads(marker.read_text())
    path = source_path(crate, record["file"])
    backup_name = record["backup"]
    if Path(backup_name).name != backup_name or not backup_name.startswith(MARKER + "."):
        raise ValueError("marker backup must be saved beside the marker")
    backup = crate / backup_name
    if backup.is_symlink() or digest(backup) != record["sha256"]:
        raise ValueError("saved original differs from the marker digest")
    original = backup.read_bytes()
    with restoring():
        write_bytes(path, original)
        if path.read_bytes() != original:
            raise ValueError("restored source differs byte for byte")
        marker.unlink()
        backup.unlink()


def apply_one(crate: Path, item: Alteration, run) -> tuple[int, str]:
    if item.path.read_bytes() != item.original:
        raise ValueError(f"{item.name}: source changed since preflight")
    marker = crate / MARKER
    backup: Path | None = None
    acquired = False
    try:
        with marker.open("x") as stream:
            acquired = True
            with tempfile.NamedTemporaryFile(dir=crate, prefix=MARKER + ".", delete=False) as saved:
                backup = Path(saved.name)
                saved.write(item.original)
                saved.flush()
                os.fsync(saved.fileno())
            json.dump({"file": item.relative, "backup": backup.name,
                       "sha256": hashlib.sha256(item.original).hexdigest()}, stream)
            stream.flush()
            os.fsync(stream.fileno())
        write_bytes(item.path, item.changed)
        return run()
    finally:
        if acquired:
            with restoring():
                if item.path.read_bytes() != item.original:
                    write_bytes(item.path, item.original)
                if item.path.read_bytes() != item.original:
                    raise ValueError(f"{item.name}: restoration is not byte-equal; keep marker and backup")
                marker.unlink()
                if backup is not None:
                    backup.unlink()


def test_command(spec: dict, filter_words: str) -> list[str]:
    return ["cargo", "test", "--package", "axiom-smt", *shlex.split(spec["feature_args"]), "--no-fail-fast", "--",
            *shlex.split(filter_words)]


def classify(code: int, text: str) -> tuple[str, dict]:
    results = parse_tests(text)
    details = asdict(results) | {"rc": code}
    if code and COMPILE_ERROR.search(text):
        return "does-not-compile", details
    if results.failed and results.names and code:
        return "red", details
    if code == 0 and results.ran_tests and not results.failed and not results.names:
        return "survives", details
    raise ValueError(f"test command did not produce a test verdict (rc={code})")


def execute(args: argparse.Namespace) -> int:
    crate = args.tree.resolve() / "crates/axiom-smt"
    marker = crate / MARKER
    if args.restore:
        with restoring():
            restore(crate)
        print("restored: saved original is byte-equal; marker removed", flush=True)
        return 0
    if marker.exists() or marker.is_symlink():
        raise ValueError(f"stale {MARKER}; run --restore before starting")
    if args.spec is None:
        raise ValueError("spec.json is required unless --restore is used")
    spec = json.loads(args.spec.read_text())
    shlex.split(spec["feature_args"])
    shlex.split(spec.get("baseline_filter", ""))
    alterations, rows = prepare(crate, spec)
    out = args.out.resolve() if args.out else Path(tempfile.mkdtemp(prefix="gate-alter-"))
    out.mkdir(parents=True, exist_ok=True)
    env = command_env(out)

    def save() -> None:
        (out / "summary.json").write_text(json.dumps(rows, indent=2) + "\n")

    save()
    if rows:
        for row in rows:
            print(f"{row['name']}: text-mismatch @ {row['file']}:{row['line']}", flush=True)
        save()
        return 1
    if not spec.get("skip_baseline", False):
        code, text = run_command(test_command(spec, spec.get("baseline_filter", "")), crate,
                                 out / "baseline.log", env, args.timeout)
        results = parse_tests(text)
        print(f"baseline rc={code} passed={results.passed} failed={results.failed} "
              f"ignored={results.ignored}", flush=True)
        if code or not results.ran_tests or results.failed or results.names:
            raise ValueError("baseline is not green or ran no tests; stop")
    for index, item in enumerate(alterations, 1):
        log = out / f"alter-{index}.log"
        code, text = apply_one(crate, item, lambda: run_command(
            test_command(spec, item.filter), crate, log, env, args.timeout))
        status, details = classify(code, text)
        row = {"name": item.name, "file": item.relative, "line": item.line,
               "status": status, "log": str(log), **details}
        rows.append(row)
        save()
        suffix = ", ".join(details["names"])
        print(f"{item.name}: {status}" + (f" ({suffix})" if suffix else ""), flush=True)
    print("restored: all files byte-equal to their originals", flush=True)
    return int(any(row["status"] != "red" for row in rows))


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tree", type=Path)
    parser.add_argument("spec", type=Path, nargs="?")
    parser.add_argument("--cpus")
    parser.add_argument("--out", type=Path)
    parser.add_argument("--restore", action="store_true")
    parser.add_argument("--timeout", type=float, default=DEFAULT_TIMEOUT)
    args = parser.parse_args()
    try:
        set_cpus(args.cpus)
        with signal_handlers():
            return execute(args)
    except Interrupted as error:
        print(f"alter: interrupted by signal {error.signum}; restoration attempted", file=sys.stderr)
        return 128 + error.signum
    except (OSError, ValueError, KeyError, TypeError) as error:
        print(f"alter: {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
