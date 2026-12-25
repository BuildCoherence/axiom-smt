#!/usr/bin/env python3
"""Run the worker delivery gate in the caller's development environment."""

import argparse
from dataclasses import asdict
import json
from datetime import datetime, timezone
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
from landing import runtime, source_tree


FEATURES = {
    "plain": ("--no-default-features",),
    "proofs": ("--features", "proofs"),
    "certify": ("--no-default-features", "--features", "certify"),
    "proofs-certify": ("--features", "proofs,certify"),
    "all": ("--all-features",),
}
# Hosted CI runs every feature row. The local gate runs these, and every row under --full-matrix.
CLIPPY = ("certify", "all")
SUITES = ("certify", "proofs-certify")
DIGEST = re.compile(r"[0-9a-fA-F]{64}\Z")
PIN_FILE = "tools/gate/landing/reviewed-sources.json"
FIXTURE_CHECKS = tuple((name, ("check",)) for name in (
    "array_reference_vectors", "bv_formula_vectors", "bv_reference_vectors", "bv_shape_vectors",
    "bv_shift_division_vectors", "bv_wide_reference_vectors", "bv_wide_vectors",
    "int_reference_vectors", "real_reference_vectors", "nfa_reference_vectors")) + tuple(
    (name, ("--selftest",)) for name in (
        "string_reference_vectors", "regex_membership_vectors", "string_formula_vectors")) + tuple(
    (name, ()) for name in ("test_string_reference_vectors", "test_regex_membership_vectors",
        "test_string_formula_vectors", "test_quantified_instance_vectors", "test_quantified_skolem_vectors"))


def reviewed_sources(tree: Path, extra: Path | None) -> tuple[bool, str]:
    pins = json.loads((tree / PIN_FILE).read_text())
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
    environment = dict(os.environ, GIT_OPTIONAL_LOCKS="0")
    committed = subprocess.run(["git", "diff", "--name-only", "--diff-filter=d", "-z", "HEAD^", "HEAD"],
                               cwd=tree, capture_output=True, check=True, timeout=DEFAULT_TIMEOUT,
                               env=environment).stdout
    working = subprocess.run(["git", "status", "--porcelain=v1", "-z", "--untracked-files=all"],
                             cwd=tree, capture_output=True, check=True, timeout=DEFAULT_TIMEOUT,
                             env=environment).stdout
    return sorted(set(path.decode(errors="surrogateescape") for path in committed.split(b"\0") if path)
                  | set(parse_changed(working)))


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
        self.crate = self.tree / "crates/axiom-smt"
        locations = runtime.load()
        self.out = (args.out or locations.state / "gates" / f"run-{os.getpid()}").resolve()
        self.out.mkdir(parents=True, exist_ok=True)
        self.env = command_env(self.out)
        self.env.update(runtime.build_env(self.tree))
        self.env.setdefault("CARGO_PROFILE_TEST_OPT_LEVEL", "1")
        self.env.setdefault("CARGO_PROFILE_TEST_INCREMENTAL", "false")
        self.threads = min(getattr(args, "cores", 4), len(os.sched_getaffinity(0)))
        self.env["CARGO_BUILD_JOBS"] = self.env["NEXTEST_TEST_THREADS"] = str(self.threads)
        self.cpus = ",".join(map(str, sorted(os.sched_getaffinity(0))))
        self.rows: list[dict] = []
        self.completed = False
        self.proof_inputs: str | None = None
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
        if getattr(self.args, "precheck_only", False):
            if not ok or name.startswith("clippy ["):
                print(f"{name} {'OK' if ok else 'FAILED'}", flush=True)
        else:
            print(f"{name} {'OK' if ok else 'FAILED'}" + (f" {detail}" if detail else ""), flush=True)

    def command(self, name: str, command: list[str], *, root: bool = False,
                stdout: Path | None = None) -> tuple[int, str]:
        options = {"stdout": stdout} if stdout else {}
        return run_command(command, self.tree,
                           self.out / f"{name}.log", self.env, self.args.timeout, **options)

    def simple(self, name: str, command: list[str], *, root: bool = False) -> None:
        code, output = self.command(name, command, root=root)
        self.record(name, code == 0, f"rc={code}", rc=code)
        if code and getattr(self.args, "precheck_only", False):
            lines = output.splitlines()
            if name.startswith("clippy ["):
                selected = set()
                for index, line in enumerate(lines):
                    if line.startswith(("error", "warning")):
                        selected.update(range(index, min(index + 9, len(lines))))
                diagnostics = []
                previous = None
                for index in sorted(selected):
                    if previous is not None and index > previous + 1:
                        diagnostics.append("--")
                    diagnostics.append(lines[index])
                    previous = index
                diagnostics = diagnostics[:30]
            else:
                diagnostics = lines[:20]
            if diagnostics:
                print("\n".join(diagnostics), flush=True)

    def build(self, name: str, features: tuple[str, ...]) -> None:
        step = f"release-{name}"
        code, _ = self.command(step, ["cargo", "build", "--package", "axiom-smt", "--release", *features, "--bin", "axiom-smt"])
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
        metadata, binaries, listing = [self.out / f"{name}-{label}.json"
                                       for label in ("cargo", "binaries", "list")]
        store = self.out / "nextest"
        config = self.out / "nextest-store.toml"
        config.write_text("[store]\ndir = " + json.dumps(str(store)) + "\n")
        config_args = ["--tool-config-file", "landing:" + str(config)]
        commands = (
            ("metadata", ["cargo", "metadata", "--offline", *features, "--format-version", "1"], metadata),
            ("build", ["cargo", "nextest", "list", "--package", "axiom-smt", *config_args, "--offline", *features, "--list-type", "binaries-only",
                       "--message-format", "json"], binaries),
            ("list", ["cargo", "nextest", "list", *config_args, "--cargo-metadata", str(metadata),
                      "--binaries-metadata", str(binaries), "--profile", "gate", "--message-format", "json"], listing),
        )
        for label, command, output in commands:
            code, _ = self.command(f"{name}-{label}", command, stdout=output)
            if code:
                self.record(name, False, f"{label} rc={code}", rc=code)
                return
        code, _ = self.command(name, ["cargo", "nextest", "run", *config_args, "--cargo-metadata", str(metadata),
                                     "--binaries-metadata", str(binaries), "--profile", "gate",
                                     "--test-threads", str(self.threads)])
        doc_code, doc_text = self.command(f"{name}-doc", ["cargo", "test", "--package", "axiom-smt", "--offline", *features,
                                                        "--doc", "--no-fail-fast"])
        docs = parse_tests(doc_text)
        try:
            junit = self.out / f"{name}-junit.xml"
            shutil.copy2(store / "gate/junit.xml", junit)
            result = self.out / f"{name}-results.json"
            account_code, _ = self.command(f"{name}-account", [sys.executable,
                str(self.tree / "tools/bench/nextest_gate.py"), "summary", str(listing), str(junit),
                "--output", str(result)])
            counts = json.loads(result.read_text())["counts"]
            ok = (code == doc_code == account_code == 0 and counts["passed"] > 0
                  and counts["failed"] == counts["pending"] == docs.failed == 0 and docs.suites > 0)
            self.record(name, ok,
                        f"passed={counts['passed'] + docs.passed} failed={counts['failed'] + docs.failed} "
                        f"ignored={counts['ignored'] + docs.ignored} pending={counts['pending']} rc={code}",
                        rc=code, counts=counts, doctests=asdict(docs))
        except (OSError, ValueError, KeyError) as error:
            self.record(name, False, str(error), rc=code)

    def landing_checks(self) -> None:
        if any(not row["ok"] for row in self.rows):
            self.record("landing-comparisons", False, "prerequisite gate step failed")
            return
        self.simple("head-binaries", [sys.executable, str(self.tree / "tools/bench/head_binary.py"),
            "--root", str(self.tree), "publish", "--default-binary", str(self.out / "axiom-default"),
            "--certify-binary", str(self.out / "axiom-certify")])
        landing = self.tree / "tools/gate/landing"
        code, output = self.command("cross-logic", [sys.executable, str(landing / "xlogic/check.py"),
                                                  str(self.out / "axiom-certify"), self.cpus])
        self.record("cross-logic", code == 0, output.strip().splitlines()[-1] if output.strip() else f"rc={code}")
        if getattr(self.args, "qfuf_instructions", False):
            for name in ("default", "certify"):
                step = f"instructions-{name}"
                code, output = self.command(f"parent-{name}", [sys.executable,
                    str(self.tree / "tools/bench/head_binary.py"), "--root", str(self.tree),
                    "--commit", "HEAD^", "--mode", name, "build", "--cores", self.cpus])
                if code:
                    self.record(step, False, f"parent build rc={code}")
                    continue
                parent = output.strip().splitlines()[-1]
                code, output = self.command(step, [sys.executable, str(landing / "n26l-instr.py"),
                    parent, str(self.out / f"axiom-{name}"), "scr22731074", str(landing / "gate1104.txt"), self.cpus])
                summary = "; ".join(line.strip() for line in output.splitlines() if not line.startswith("    "))
                self.record(step, code == 0, summary or f"rc={code}")
        else:
            self.record("qfuf-instructions", True, "skipped: --qfuf-instructions not selected", skipped=True)

    def write_landing_record(self, *, pending=False) -> None:
        locations = runtime.load()
        source = source_tree.from_directory(self.tree)
        committed = source_tree.from_commit(self.tree, "HEAD")
        commit = source_tree.Git(self.tree).run("rev-parse", "--verify", "HEAD").decode().strip()
        if not pending:
            runtime.gate_memory_bounded(self.tree, getattr(self.args, "memory_max", runtime.GATE_MEMORY_MAX),
                                        require=True, check_oom=True)
            self.record("tree-inputs", source == committed, "build inputs match committed tree" if source == committed
                        else "build inputs differ from committed tree")
            if self.proof_inputs is not None and (
                    runtime.verification_inputs(self.tree) != self.proof_inputs
                    or runtime.verification_inputs(self.tree, directory=True) != self.proof_inputs):
                self.record("proof-inputs", False, "verification inputs changed during the gate")
        record = {"schema": "axiom-smt-landing-gates/1", "source_tree": source, "commit": commit,
                  "finished": datetime.now(timezone.utc).isoformat().replace("+00:00", "Z"),
                  "passed": not pending and self.completed and all(row["ok"] for row in self.rows),
                  "gates": [{"name": row["step"], "passed": row["ok"],
                             "summary": f"{row['step']} {'OK' if row['ok'] else 'FAILED'} "
                                        + row["detail"].replace("\r", " ").replace("\n", "; ")}
                            for row in self.rows]}
        if self.proof_inputs is not None:
            record["proof_inputs"] = self.proof_inputs
        directory = locations.state / "landing-gates"
        directory.mkdir(parents=True, exist_ok=True)
        destination = directory / (source.replace(":", "-") + ".json")
        temporary = directory / (destination.name + f".{os.getpid()}.tmp")
        temporary.write_text(json.dumps(record, indent=2) + "\n")
        temporary.replace(destination)
        print(f"landing record {destination}", flush=True)

    def run(self) -> int:
        result = 1
        runtime.gate_memory_bounded(self.tree, getattr(self.args, "memory_max", runtime.GATE_MEMORY_MAX),
                                    require=True, check_oom=True)
        if not getattr(self.args, "precheck_only", False):
            self.proof_inputs = runtime.verification_inputs(self.tree)
            if (self.proof_inputs is not None
                    and runtime.verification_inputs(self.tree, directory=True) != self.proof_inputs):
                raise ValueError("verification inputs must match the committed tree before the gate")
            self.write_landing_record(pending=True)
        try:
            result = self._run()
            self.completed = result == 0
        except BaseException as error:
            self.record("gate-error", False, str(error) or type(error).__name__)
            raise
        finally:
            if not getattr(self.args, "precheck_only", False):
                self.write_landing_record()
        return max(result, int(any(not row["ok"] for row in self.rows)))

    def input_checks(self) -> tuple[bool, str]:
        ok, detail = reviewed_sources(self.tree, self.args.reviewed_digests)
        if not ok:
            return ok, detail
        metadata = self.out / "manifest-targets.json"
        code, _ = self.command("manifest-targets", ["cargo", "metadata", "--locked", "--offline", "--no-deps",
                                                  "--format-version", "1"], stdout=metadata)
        if code:
            return False, f"manifest metadata rc={code}"
        packages = [package for package in json.loads(metadata.read_text())["packages"]
                    if package["name"] == "axiom-smt"]
        examples = [target for package in packages for target in package["targets"]
                    if target["name"] == "bv_product" and "example" in target["kind"]]
        expected = self.tree / "tools/bench/bv_product.rs"
        if (len(packages) != 1 or len(examples) != 1
                or Path(examples[0]["src_path"]).resolve() != expected.resolve() or not expected.is_file()):
            return False, "manifest must resolve the existing BV example target"
        for name, arguments in FIXTURE_CHECKS:
            code, _ = self.command("fixture-" + name, [sys.executable, str(self.tree / "tools/bench" / (name + ".py")), *arguments])
            if code:
                return False, f"canonical fixture check {name} rc={code}"
        return True, detail + "; manifest target and canonical fixture checks passed"

    def cheap_checks(self) -> bool:
        self.simple("fmt", ["cargo", "fmt", "--check"])
        if not self.rows[-1]["ok"]:
            return False
        try:
            paths = changed_paths(self.tree)
            for step, suffix, command in (
                ("prettier", ".md", ["prettier", "--check"]),
                ("rustfmt-tests", "_tests.rs", ["rustfmt", "--check", "--edition", "2021"]),
            ):
                selected = [path for path in paths if path.endswith(suffix) and (self.tree / path).is_file()]
                if step == "prettier" and not shutil.which("prettier"):
                    self.record(step, True, "skipped: prettier is unavailable", skipped=True)
                elif selected:
                    self.simple(step, [*command, *selected], root=True)
                else:
                    self.record(step, True, "no changed files")
        except (OSError, ValueError, subprocess.SubprocessError, StopIteration) as error:
            self.record("changed-files", False, str(error))
        if any(not row["ok"] for row in self.rows):
            return False
        try:
            ok, detail = self.input_checks()
            self.record("reviewed-sources", ok, detail)
        except (OSError, ValueError, SyntaxError, KeyError, TypeError) as error:
            self.record("reviewed-sources", False, str(error))
        return all(row["ok"] for row in self.rows)

    def _run(self) -> int:
        if not (self.crate / "Cargo.toml").is_file():
            raise ValueError("tree must contain crates/axiom-smt/Cargo.toml")
        self.freeze_references()
        precheck = getattr(self.args, "precheck_only", False)
        if not self.cheap_checks():
            return 1
        if not precheck:
            self.simple("fetch", ["cargo", "fetch", "--locked"])
            if not self.rows[-1]["ok"]:
                return 1
        full = getattr(self.args, "full_matrix", False)
        for row in FEATURES if full else CLIPPY:
            features = FEATURES[row]
            name = f"clippy [{' '.join(features)}]" if precheck else f"clippy-{row}"
            self.simple(name, ["cargo", "clippy", "--package", "axiom-smt", "--offline", *features, "--all-targets", "--", "-D", "warnings"])
            if precheck and not self.rows[-1]["ok"]:
                return 1
        if any(not row["ok"] for row in self.rows):
            return 1
        if precheck:
            print("PRECHECK-OK", flush=True)
            return 0
        self.simple("nextest-tool-tests", [sys.executable, "-m", "unittest", "discover", "-s", "tools/bench",
                                            "-p", "test_nextest_gate.py"])
        for row in [row for row in FEATURES if row != "all"] if full else SUITES:
            self.suite(f"test-{row}", FEATURES[row])
        self.simple("fault-injection", [sys.executable, str(self.tree / "tools/publish/ci_checks.py"), "faults"])
        for index, feature in enumerate(self.args.feature_set, 1):
            self.suite(f"test-extra-{index}", ("--features", feature))
        self.build("default", FEATURES["plain"])
        self.build("certify", FEATURES["certify"])
        self.landing_checks()
        return int(any(not row["ok"] for row in self.rows))



def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tree", type=Path)
    parser.add_argument("--out", type=Path)
    parser.add_argument("--cpus", help="optional subset of the leased CPUs")
    parser.add_argument("--cores", type=int, default=4, help="untimed lease thread count")
    parser.add_argument("--precheck-only", action="store_true")
    parser.add_argument("--full-matrix", action="store_true",
                        help="run every feature row locally, for use while hosted CI is unavailable")
    parser.add_argument("--qfuf-instructions", action="store_true")
    parser.add_argument("--reference-default")
    parser.add_argument("--reference-certify")
    parser.add_argument("--reviewed-digests", type=Path,
                        default=Path(__file__).resolve().parent / "landing/reviewed-digests.json",
                        help="extra reviewed digests: JSON map of repo-relative paths to digest(s)")
    parser.add_argument("--feature-set", action="append", default=[],
                        help="add a whole-suite cargo test --features NAME run (repeatable)")
    parser.add_argument("--timeout", type=float, default=DEFAULT_TIMEOUT)
    parser.add_argument("--memory-max", type=int, default=runtime.GATE_MEMORY_MAX,
                        help="local workload ceiling in bytes (default: 16 GiB), with swap disabled")
    args = parser.parse_args()
    try:
        runtime.load()
        if args.memory_max <= 0:
            raise ValueError("memory ceiling must be a positive byte count")
        if not os.environ.get("_AXIOM_SMT_GATE_LEASE"):
            command = runtime.lease_command(args.tree.resolve(), [str(Path(__file__).resolve()), *sys.argv[1:]],
                                            args.cores, memory_max=args.memory_max)
            os.execvpe(command[0], command, runtime.lease_environment())
        if not runtime.gate_memory_bounded(args.tree.resolve(), args.memory_max):
            output = (args.out or runtime.load().state / "gates" / f"run-{os.getpid()}").resolve()
            argv = [str(Path(__file__).resolve()), *sys.argv[1:]]
            if args.out is None:
                argv += ["--out", str(output)]
            command = runtime.memory_command(args.tree.resolve(), argv, output / "resources.json", args.memory_max)
            os.execvpe(command[0], command, runtime.lease_environment())
        allowed = os.sched_getaffinity(0)
        set_cpus(args.cpus)
        if not os.sched_getaffinity(0) <= allowed:
            raise ValueError("--cpus must be within the untimed lease")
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
