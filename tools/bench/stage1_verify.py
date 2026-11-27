#!/usr/bin/env python3
"""Run the available stage-1 Axiom-SMT verification lanes."""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import time
import tomllib
from typing import Protocol


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
AXIOM = ROOT / "crates/axiom-smt"
FIXTURES = HERE / "fixtures/stage1-verification"
NATIVE = ROOT / "crates/native-consumer"
CHECKPOINT_FIXTURES = HERE / "checkpoint/comparator_fixtures"
RECEIPT = HERE / "checkpoint" / "build_receipt.py"
TOOLCHAIN = HERE / "stage1-toolchain.json"
REPORT_SCHEMA = "axiom-stage1-verification-v1"
CAPABILITY = "available-rules/pre-LRAT"
DEFAULT_TIMEOUT_SECONDS = 1_200
STREAM_PREVIEW_BYTES = 1_024
EXPECTED_TRACE_REVISION = "6a38c2aeaaf0e53db7fe9342587ddc8b66099573"
EXPECTED_TRACE_ARCHIVE_SHA256 = "39171eb5d6ad0249fac05e9e0d0a47209111ce658615ad392e758c79ee7546cc"
LANE_ID = re.compile(r"[a-z0-9][a-z0-9.-]*\Z")
INVENTORY_IGNORED_DIRECTORIES = frozenset(
    {
        ".mypy_cache",
        ".pytest_cache",
        ".ruff_cache",
        ".tox",
        ".venv",
        "__pycache__",
        "node_modules",
        "target",
        "venv",
    }
)


@dataclass(frozen=True)
class InputPin:
    label: str
    path: Path
    expected_sha256: str | None = None


@dataclass(frozen=True)
class Lane:
    id: str
    category: str
    argv: tuple[str, ...]
    cwd: Path
    features: tuple[str, ...] = ()
    environment: tuple[tuple[str, str], ...] = ()
    required_tools: tuple[str, ...] = ()
    artifact_tools: tuple[tuple[str, Path], ...] = ()
    inputs: tuple[InputPin, ...] = ()
    expected_exits: tuple[int, ...] = (0,)
    expected_stdout: bytes | None = None
    expected_stderr: bytes | None = None
    timeout_seconds: int = DEFAULT_TIMEOUT_SECONDS
    not_run_reason: str | None = None

    def __post_init__(self) -> None:
        if not LANE_ID.fullmatch(self.id):
            raise ValueError(f"unsafe lane id: {self.id}")


class LaneRunner(Protocol):
    def run(self, lane: Lane) -> dict:
        pass


def sha256_bytes(payload: bytes) -> str:
    return hashlib.sha256(payload).hexdigest()


def sha256_file(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


def file_identity(path: Path) -> dict:
    resolved = path.resolve(strict=True)
    if not resolved.is_file():
        raise ValueError(f"not a file: {resolved}")
    return {
        "path": str(resolved),
        "bytes": resolved.stat().st_size,
        "sha256": sha256_file(resolved),
    }


def canonical_sha256(value: object) -> str:
    payload = json.dumps(value, sort_keys=True, separators=(",", ":")).encode()
    return sha256_bytes(payload)


def utc_now() -> str:
    return datetime.now(timezone.utc).isoformat()


def write_json(path: Path, value: object) -> None:
    temporary = path.with_suffix(path.suffix + ".tmp")
    payload = json.dumps(value, indent=2, sort_keys=True).encode() + b"\n"
    with temporary.open("wb") as stream:
        stream.write(payload)
        stream.flush()
        os.fsync(stream.fileno())
    os.replace(temporary, path)


def artifact(path: Path, output: Path) -> dict:
    payload = path.read_bytes()
    return {
        "path": path.relative_to(output).as_posix(),
        "bytes": len(payload),
        "sha256": sha256_bytes(payload),
        "preview": payload[:STREAM_PREVIEW_BYTES].decode("utf-8", "backslashreplace"),
        "preview_truncated": len(payload) > STREAM_PREVIEW_BYTES,
    }


def collect_lanes(lanes: list[Lane], runner: LaneRunner) -> tuple[list[dict], bool]:
    results = []
    for ordinal, lane in enumerate(lanes, start=1):
        try:
            result = runner.run(lane)
        except Exception as error:
            result = {
                "id": lane.id,
                "category": lane.category,
                "state": "FAIL",
                "failure": f"runner-{type(error).__name__}",
                "diagnostic": f"lanes/{lane.id}/result.json",
                "features": list(lane.features),
            }
        results.append(result)
        state = "PASS" if result.get("state") == "PASS" else "FAIL"
        print(
            f"{state:<4}  [{ordinal}/{len(lanes)}]  {lane.id}  {result.get('failure') or '-'}",
            flush=True,
        )
    return results, all(row.get("state") == "PASS" for row in results)


class CommandRunner:
    def __init__(self, output: Path, tools: dict[str, dict], source_sha256: str):
        self.output = output
        self.tools = tools
        self.source_sha256 = source_sha256

    def _failed_preflight(
        self,
        lane: Lane,
        lane_dir: Path,
        stdout: Path,
        stderr: Path,
        reason: str,
        tools: dict,
        inputs: list[dict],
        started_at: str,
        started: float,
    ) -> dict:
        stdout.write_bytes(b"")
        stderr.write_text(reason + "\n")
        return self._finish(
            lane,
            lane_dir,
            stdout,
            stderr,
            tools,
            inputs,
            started_at,
            started,
            None,
            False,
            "unexecutable",
        )

    def _finish(
        self,
        lane: Lane,
        lane_dir: Path,
        stdout: Path,
        stderr: Path,
        tools: dict,
        inputs: list[dict],
        started_at: str,
        started: float,
        exit_code: int | None,
        timed_out: bool,
        failure: str | None,
    ) -> dict:
        result_path = lane_dir / "result.json"
        result = {
            "id": lane.id,
            "category": lane.category,
            "state": "PASS" if failure is None else "FAIL",
            "failure": failure,
            "diagnostic": result_path.relative_to(self.output).as_posix(),
            "argv": list(lane.argv),
            "cwd": str(lane.cwd),
            "environment": {**dict(lane.environment), "TMPDIR": str(lane_dir / "work")},
            "features": list(lane.features),
            "default_features": False,
            "build_source_sha256": self.source_sha256,
            "tools": tools,
            "inputs": inputs,
            "expected_exits": list(lane.expected_exits),
            "exit": exit_code,
            "timed_out": timed_out,
            "started_at": started_at,
            "finished_at": utc_now(),
            "duration_seconds": round(time.monotonic() - started, 6),
            "stdout": artifact(stdout, self.output),
            "stderr": artifact(stderr, self.output),
        }
        if lane.not_run_reason is not None:
            result["not_run_reason"] = lane.not_run_reason
        write_json(result_path, result)
        return result

    def run(self, lane: Lane) -> dict:
        lane_dir = self.output / "lanes" / lane.id
        lane_dir.mkdir(parents=True, exist_ok=False)
        work = lane_dir / "work"
        work.mkdir()
        stdout = lane_dir / "stdout.raw"
        stderr = lane_dir / "stderr.raw"
        started_at = utc_now()
        started = time.monotonic()
        if lane.not_run_reason is not None:
            stdout.write_bytes(b"")
            stderr.write_text(lane.not_run_reason + "\n")
            return self._finish(
                lane,
                lane_dir,
                stdout,
                stderr,
                {},
                [],
                started_at,
                started,
                None,
                False,
                "not-run",
            )
        tools = {}
        for name in lane.required_tools:
            record = self.tools.get(name, {"state": "unavailable"})
            tools[name] = record
            if record.get("state") != "available":
                return self._failed_preflight(
                    lane,
                    lane_dir,
                    stdout,
                    stderr,
                    f"required tool unavailable; see preflight/{name}.txt",
                    tools,
                    [],
                    started_at,
                    started,
                )
        for name, path in lane.artifact_tools:
            try:
                tools[name] = {"state": "available", **file_identity(path)}
            except (OSError, ValueError) as error:
                tools[name] = {"state": "unavailable", "path": str(path)}
                return self._failed_preflight(
                    lane,
                    lane_dir,
                    stdout,
                    stderr,
                    f"artifact tool unavailable: {path}: {type(error).__name__}",
                    tools,
                    [],
                    started_at,
                    started,
                )
        inputs = []
        for item in lane.inputs:
            try:
                identity = file_identity(item.path)
            except (OSError, ValueError) as error:
                return self._failed_preflight(
                    lane,
                    lane_dir,
                    stdout,
                    stderr,
                    f"input unavailable: {item.path}: {type(error).__name__}",
                    tools,
                    inputs,
                    started_at,
                    started,
                )
            identity["label"] = item.label
            identity["expected_sha256"] = item.expected_sha256
            inputs.append(identity)
            if item.expected_sha256 is not None and identity["sha256"] != item.expected_sha256:
                return self._failed_preflight(
                    lane,
                    lane_dir,
                    stdout,
                    stderr,
                    f"input pin differs: {item.path}",
                    tools,
                    inputs,
                    started_at,
                    started,
                )
        environment = os.environ.copy()
        environment.update(dict(lane.environment))
        environment["TMPDIR"] = str(work)
        exit_code = None
        timed_out = False
        failure = None
        with stdout.open("wb") as out_stream, stderr.open("wb") as err_stream:
            try:
                child = subprocess.Popen(
                    lane.argv,
                    cwd=lane.cwd,
                    env=environment,
                    stdin=subprocess.DEVNULL,
                    stdout=out_stream,
                    stderr=err_stream,
                    start_new_session=True,
                )
            except OSError as error:
                err_stream.write(f"launch failed: {type(error).__name__}: {error}\n".encode())
                failure = "unexecutable"
            else:
                try:
                    exit_code = child.wait(timeout=lane.timeout_seconds)
                except subprocess.TimeoutExpired:
                    timed_out = True
                    failure = "timeout"
                    os.killpg(child.pid, signal.SIGKILL)
                    exit_code = child.wait()
        if failure is None and exit_code not in lane.expected_exits:
            failure = "unexpected-exit"
        if failure is None and lane.expected_stdout is not None and stdout.read_bytes() != lane.expected_stdout:
            failure = "unexpected-stdout"
        if failure is None and lane.expected_stderr is not None and stderr.read_bytes() != lane.expected_stderr:
            failure = "unexpected-stderr"
        return self._finish(
            lane,
            lane_dir,
            stdout,
            stderr,
            tools,
            inputs,
            started_at,
            started,
            exit_code,
            timed_out,
            failure,
        )


def tool_probe(name: str, executable: str, version_argv: list[str]) -> dict:
    located = shutil.which(executable)
    if located is None:
        raise ValueError(f"executable unavailable: {executable}")
    identity = file_identity(Path(located))
    version = subprocess.run(
        [identity["path"], *version_argv],
        stdin=subprocess.DEVNULL,
        capture_output=True,
        timeout=10,
        check=False,
    )
    if version.returncode != 0:
        raise ValueError(f"version probe failed: {identity['path']}")
    return {
        "state": "available",
        "name": name,
        **identity,
        "version_stdout": version.stdout.decode("utf-8", "replace"),
        "version_stderr": version.stderr.decode("utf-8", "replace"),
    }


def load_toolchain_manifest() -> dict:
    data = json.loads(TOOLCHAIN.read_bytes())
    trace = data.get("trace_executor", {})
    source = trace.get("source", {})
    protocol = trace.get("protocol", {})
    if (
        data.get("schema") != "axiom-stage1-toolchain-v1"
        or data.get("model_validator_manifest") != "full_corpus/model-validator-toolchain.json"
        or source.get("revision") != EXPECTED_TRACE_REVISION
        or source.get("sha256") != EXPECTED_TRACE_ARCHIVE_SHA256
        or trace.get("executable") != "smtlib2_trace_executor"
        or protocol
        != {
            "argv": ["{solver}", "{trace}"],
            "success_exit": 0,
            "wrong_status_exit": 2,
            "child_stderr_observable": False,
        }
    ):
        raise ValueError(f"stage-1 toolchain manifest differs: {TOOLCHAIN}")
    return data


def probe_tools(output: Path) -> tuple[dict[str, dict], dict | None]:
    preflight = output / "preflight"
    preflight.mkdir()
    tools = {}
    for name, executable, version in (
        ("python", sys.executable, ["--version"]),
        ("cargo", "cargo", ["--version"]),
        ("rustc", "rustc", ["-vV"]),
        ("rustfmt", "rustfmt", ["--version"]),
    ):
        try:
            tools[name] = tool_probe(name, executable, version)
        except Exception as error:
            tools[name] = {"state": "unavailable", "name": name}
            (preflight / f"{name}.txt").write_text(f"{type(error).__name__}: {error}\n")
    manifest = None
    try:
        manifest = load_toolchain_manifest()
    except Exception as error:
        (preflight / "stage1-toolchain.txt").write_text(f"{type(error).__name__}: {error}\n")
    try:
        sys.path.insert(0, str(HERE))
        from full_corpus import model_validation

        dolmen_manifest, dolmen_actual = model_validation.toolchain()
        tools["dolmen"] = {
            "state": "available",
            "name": "dolmen",
            "manifest_sha256": sha256_file(model_validation.TOOLCHAIN),
            "source": dolmen_manifest["source"],
            "version": dolmen_manifest["version"],
            **dolmen_actual["binary"],
            "source_identity": dolmen_actual["source_identity"],
        }
    except Exception as error:
        tools["dolmen"] = {"state": "unavailable", "name": "dolmen"}
        (preflight / "dolmen.txt").write_text(f"{type(error).__name__}: {error}\n")
    try:
        if manifest is None:
            raise ValueError("stage-1 toolchain manifest unavailable")
        logical = manifest["trace_executor"]["executable"]
        located = shutil.which(logical)
        if located is None:
            raise ValueError(f"executable unavailable: {logical}")
        trace = {
            "state": "available",
            "name": "trace_executor",
            **file_identity(Path(located)),
        }
        trace["source"] = manifest["trace_executor"]["source"]
        trace["version"] = manifest["trace_executor"]["version"]
        trace["manifest_sha256"] = sha256_file(TOOLCHAIN)
        tools["trace_executor"] = trace
    except Exception as error:
        tools["trace_executor"] = {"state": "unavailable", "name": "trace_executor"}
        (preflight / "trace_executor.txt").write_text(f"{type(error).__name__}: {error}\n")
    return tools, manifest


def source_inventory_roots() -> tuple[Path, ...]:
    return tuple(
        path
        for path in (
            AXIOM / "src",
            AXIOM / "tests",
            AXIOM / "benches",
            HERE,
            ROOT / "nix",
            ROOT / ".cargo",
            NATIVE / "src",
            NATIVE / "tests",
        )
        if path.is_dir()
    )


def source_inventory_fixed_files() -> tuple[Path, ...]:
    files = [
        AXIOM / "Cargo.toml",
        NATIVE / "Cargo.toml",
        ROOT / "Cargo.toml",
        ROOT / "Cargo.lock",
        ROOT / "flake.nix",
        ROOT / "flake.lock",
    ]
    for path in (AXIOM / "build.rs", AXIOM / "hot-text.ld", NATIVE / "build.rs"):
        if path.exists():
            files.append(path)
    return tuple(files)


def lane_source_references(lanes: list[Lane]) -> set[Path]:
    references = set()
    for lane in lanes:
        for item in lane.inputs:
            path = item.path if item.path.is_absolute() else lane.cwd / item.path
            if path.is_relative_to(ROOT):
                references.add(path)
        for argument in lane.argv:
            path = Path(argument)
            if path.is_absolute() and path.is_relative_to(ROOT):
                references.add(path)
    return references


def source_files(lanes: list[Lane]) -> list[Path]:
    roots = source_inventory_roots()
    fixed = set(source_inventory_fixed_files())
    references = lane_source_references(lanes)
    for path in references:
        if path not in fixed and not any(path == root or root in path.parents for root in roots):
            raise ValueError(f"lane source outside inventory roots: {path}")
    files = set(fixed)
    files.update(references)
    for root in roots:
        files.update(
            path
            for path in root.rglob("*")
            if path.is_file()
            and not INVENTORY_IGNORED_DIRECTORIES.intersection(path.relative_to(root).parts)
        )
    return sorted(files)


def source_identity(lanes: list[Lane], vcs_dirty: str) -> dict:
    inventory = []
    for path in source_files(lanes):
        if path.is_symlink() or not path.resolve().is_relative_to(ROOT.resolve()):
            raise ValueError(f"unsafe build source: {path}")
        identity = file_identity(path)
        identity["path"] = path.relative_to(ROOT).as_posix()
        inventory.append(identity)
    vcs = read_head(ROOT)
    return {
        "vcs": {**vcs, "dirty": vcs_dirty},
        "inventory": inventory,
        "inventory_sha256": canonical_sha256(inventory),
    }


def read_head(root: Path) -> dict:
    marker = root / ".git"
    if marker.is_file():
        line = marker.read_text().strip()
        if not line.startswith("gitdir: "):
            raise ValueError(f"malformed gitdir marker: {marker}")
        gitdir = Path(line.removeprefix("gitdir: "))
        if not gitdir.is_absolute():
            gitdir = marker.parent / gitdir
    elif marker.is_dir():
        gitdir = marker
    else:
        raise ValueError(f"git metadata unavailable: {marker}")
    gitdir = gitdir.resolve(strict=True)
    common = gitdir
    commondir = gitdir / "commondir"
    if commondir.is_file():
        common = (gitdir / commondir.read_text().strip()).resolve(strict=True)
    head = (gitdir / "HEAD").read_text().strip()
    if not head.startswith("ref: "):
        return {"revision": head, "ref": None}
    ref = head.removeprefix("ref: ")
    for base in (gitdir, common):
        path = base / ref
        if path.is_file():
            return {"revision": path.read_text().strip(), "ref": ref}
    packed = common / "packed-refs"
    if packed.is_file():
        for line in packed.read_text().splitlines():
            if line.startswith(("#", "^")):
                continue
            parts = line.split(" ", 1)
            if len(parts) == 2 and parts[1] == ref:
                return {"revision": parts[0], "ref": ref}
    raise ValueError(f"HEAD reference unavailable: {ref}")


def load_features(lanes: list[Lane]) -> dict:
    root_manifest = tomllib.loads((AXIOM / "Cargo.toml").read_text())
    native_manifest = tomllib.loads((NATIVE / "Cargo.toml").read_text())
    root_features = root_manifest.get("features", {})
    native_features = native_manifest.get("features", {})
    covered = set()
    for lane in lanes:
        covered.update(lane.features)
    def mode_status(name: str) -> str:
        declared = name in root_features and name in native_features
        if declared and name in covered:
            return "covered"
        return "available-uncovered" if declared else "not-yet-available"
    return {
        "default": {
            "status": "available",
            "features": list(root_features.get("default", [])),
        },
        "proofs": {"status": mode_status("proofs"), "features": ["proofs"]},
        "certify": {"status": mode_status("certify"), "features": ["certify"]},
    }


def load_fixture_pins() -> dict[str, InputPin]:
    manifest_path = FIXTURES / "manifest.json"
    data = json.loads(manifest_path.read_bytes())
    if data.get("schema") != "axiom-stage1-verification-fixtures-v1":
        raise ValueError(f"fixture manifest differs: {manifest_path}")
    pins = {"manifest": InputPin("manifest", manifest_path, sha256_file(manifest_path))}
    for group in ("dolmen", "trace_executor", "injection", "stale_check_context"):
        for name, item in data[group].items():
            relative = Path(item["path"])
            if relative.is_absolute() or ".." in relative.parts:
                raise ValueError(f"unsafe fixture path: {relative}")
            pins[f"{group}.{name}"] = InputPin(
                f"{group}.{name}", FIXTURES / relative, item["sha256"]
            )
    return pins


def native_fixture_inputs() -> tuple[InputPin, ...]:
    paths = [NATIVE / "tests/fixture_cli.py"]
    for name in (
        "value_shape_with_queries.smt2",
        "value_shape.smt2",
        "value_shape.capture.tsv",
        "unsat_shape.smt2",
        "unsat_shape.capture.tsv",
    ):
        paths.append(NATIVE / "tests/fixtures" / name)
    return tuple(InputPin(path.name, path) for path in paths)


def lane_catalog(output: Path, tools: dict[str, dict], manifest: dict, pins: dict[str, InputPin]) -> list[Lane]:
    cargo = tools.get("cargo", {}).get("path", "cargo")
    python = tools.get("python", {}).get("path", sys.executable)
    dolmen = tools.get("dolmen", {}).get("path", "dolmen")
    trace = tools.get("trace_executor", {}).get("path", "smtlib2_trace_executor")
    default_target = output / "artifacts/default"
    proofs_target = output / "artifacts/proofs"
    certify_target = output / "artifacts/certify"
    proofs_certify_target = output / "artifacts/proofs-certify"
    injection_target = output / "artifacts/injection"
    stale_injection_target = output / "artifacts/stale-injection"
    receipts_root = output / "artifacts/receipts"
    cli_default = default_target / "debug/axiom-smt"
    cli_proofs = proofs_target / "debug/axiom-smt"
    native_default = default_target / "debug/axiom-native-consumer"
    native_proofs = proofs_target / "debug/axiom-native-consumer"
    cli_injection = injection_target / "debug/axiom-smt"
    cli_stale_injection = stale_injection_target / "debug/axiom-smt"
    cargo_env = (("CARGO_TERM_COLOR", "never"),)

    def cargo_lane(
        lane_id: str,
        category: str,
        command: list[str],
        target: Path,
        features: tuple[str, ...],
        cwd: Path = ROOT,
        inputs: tuple[InputPin, ...] = (),
        required_tools: tuple[str, ...] = ("cargo", "rustc"),
    ) -> Lane:
        if command[0] in ("build", "test", "clippy"):
            package = "axiom-native-consumer" if str(NATIVE / "Cargo.toml") in command else "axiom-smt"
            command = [command[0], "--package", package, *command[1:]]
        return Lane(
            lane_id,
            category,
            tuple([cargo, *command]),
            cwd,
            features=features,
            environment=((*cargo_env, ("CARGO_TARGET_DIR", str(target)))),
            required_tools=required_tools,
            inputs=inputs,
        )

    def planted_environment(name: str) -> tuple[tuple[str, str], ...]:
        value = os.environ.get(name)
        return ((name, value),) if value else ()

    certificate_env = planted_environment("AXIOM_SMT_TEST_CERTIFICATE")
    panic_env = planted_environment("AXIOM_SMT_TEST_PANIC")
    stale_env = planted_environment("AXIOM_SMT_TEST_STALE_UNSAT_DEPTH")

    lanes = [
        cargo_lane(
            "rustfmt",
            "format",
            ["fmt", "--check"],
            default_target,
            (),
            required_tools=("cargo", "rustc", "rustfmt"),
        ),
        cargo_lane(
            "build.cli.default",
            "build",
            ["build", "--frozen", "--no-default-features", "--bin", "axiom-smt"],
            default_target,
            (),
        ),
        cargo_lane(
            "build.native.default",
            "build",
            [
                "build",
                "--frozen",
                "--manifest-path",
                str(NATIVE / "Cargo.toml"),
                "--no-default-features",
                "--bin",
                "axiom-native-consumer",
            ],
            default_target,
            (),
        ),
        cargo_lane(
            "build.cli.proofs",
            "build",
            [
                "build",
                "--frozen",
                "--no-default-features",
                "--features",
                "proofs",
                "--bin",
                "axiom-smt",
            ],
            proofs_target,
            ("proofs",),
        ),
        cargo_lane(
            "build.native.proofs",
            "build",
            [
                "build",
                "--frozen",
                "--manifest-path",
                str(NATIVE / "Cargo.toml"),
                "--no-default-features",
                "--features",
                "proofs",
                "--bin",
                "axiom-native-consumer",
            ],
            proofs_target,
            ("proofs",),
        ),
        cargo_lane(
            "build.cli.certify",
            "build",
            [
                "build",
                "--frozen",
                "--no-default-features",
                "--features",
                "certify",
                "--bin",
                "axiom-smt",
            ],
            certify_target,
            ("certify",),
        ),
        cargo_lane(
            "build.native.certify",
            "build",
            [
                "build",
                "--frozen",
                "--manifest-path",
                str(NATIVE / "Cargo.toml"),
                "--no-default-features",
                "--features",
                "certify",
                "--bin",
                "axiom-native-consumer",
            ],
            certify_target,
            ("certify",),
        ),
        cargo_lane(
            "build.cli.proofs-certify",
            "build",
            [
                "build",
                "--frozen",
                "--no-default-features",
                "--features",
                "proofs,certify",
                "--bin",
                "axiom-smt",
            ],
            proofs_certify_target,
            ("proofs", "certify"),
        ),
        cargo_lane(
            "build.native.proofs-certify",
            "build",
            [
                "build",
                "--frozen",
                "--manifest-path",
                str(NATIVE / "Cargo.toml"),
                "--no-default-features",
                "--features",
                "proofs,certify",
                "--bin",
                "axiom-native-consumer",
            ],
            proofs_certify_target,
            ("proofs", "certify"),
        ),
        cargo_lane(
            "build.cli.injection",
            "build",
            [
                "build",
                "--frozen",
                "--no-default-features",
                "--features",
                "certify,test-panic-injection",
                "--bin",
                "axiom-smt",
            ],
            injection_target,
            ("certify", "test-panic-injection"),
        ),
        cargo_lane(
            "build.cli.stale-injection",
            "build",
            [
                "build",
                "--frozen",
                "--no-default-features",
                "--features",
                "test-panic-injection",
                "--bin",
                "axiom-smt",
            ],
            stale_injection_target,
            ("test-panic-injection",),
        ),
        Lane(
            "fault.qf-uf-certificate",
            "fault",
            (str(cli_injection), str(pins["injection.bad_certificate"].path)),
            AXIOM,
            environment=certificate_env,
            artifact_tools=(("axiom-smt", cli_injection),),
            inputs=(pins["manifest"], pins["injection.bad_certificate"]),
            expected_stdout=b"unsat\n",
            expected_stderr=b"",
        ),
        Lane(
            "fault.sat-model",
            "fault",
            (str(cli_injection), str(pins["injection.bad_sat_model"].path)),
            AXIOM,
            environment=certificate_env,
            artifact_tools=(("axiom-smt", cli_injection),),
            inputs=(pins["manifest"], pins["injection.bad_sat_model"]),
            expected_stdout=b"sat\n",
            expected_stderr=b"",
        ),
        Lane(
            "fault.caught-panic",
            "fault",
            (str(cli_injection), "--competition", str(pins["injection.caught_panic"].path)),
            AXIOM,
            environment=panic_env,
            artifact_tools=(("axiom-smt", cli_injection),),
            inputs=(pins["manifest"], pins["injection.caught_panic"]),
            expected_stdout=b"unsat\n",
            expected_stderr=b"",
        ),
        Lane(
            "fault.stale-check-context",
            "fault",
            (
                python,
                str(HERE / "stale_compare.py"),
                str(cli_stale_injection),
                str(pins["stale_check_context.trace"].path),
            ),
            AXIOM,
            environment=stale_env,
            artifact_tools=(("axiom-smt", cli_stale_injection),),
            inputs=(pins["manifest"], pins["stale_check_context.trace"]),
            required_tools=("python",),
            expected_stdout=b"PASS\n",
            expected_stderr=b"",
        ),
        cargo_lane(
            "test.cli.default",
            "test",
            ["test", "--frozen", "--no-default-features"],
            default_target,
            (),
        ),
        cargo_lane(
            "test.native.default",
            "test",
            [
                "test",
                "--frozen",
                "--manifest-path",
                str(NATIVE / "Cargo.toml"),
                "--no-default-features",
            ],
            default_target,
            (),
        ),
        cargo_lane(
            "test.cli.proofs",
            "test",
            ["test", "--frozen", "--no-default-features", "--features", "proofs"],
            proofs_target,
            ("proofs",),
        ),
        cargo_lane(
            "test.native.proofs",
            "test",
            [
                "test",
                "--frozen",
                "--manifest-path",
                str(NATIVE / "Cargo.toml"),
                "--no-default-features",
                "--features",
                "proofs",
            ],
            proofs_target,
            ("proofs",),
        ),
        cargo_lane(
            "test.cli.certify",
            "test",
            ["test", "--frozen", "--no-default-features", "--features", "certify"],
            certify_target,
            ("certify",),
        ),
        cargo_lane(
            "test.native.certify",
            "test",
            [
                "test",
                "--frozen",
                "--manifest-path",
                str(NATIVE / "Cargo.toml"),
                "--no-default-features",
                "--features",
                "certify",
            ],
            certify_target,
            ("certify",),
        ),
        cargo_lane(
            "test.cli.proofs-certify",
            "test",
            [
                "test",
                "--frozen",
                "--no-default-features",
                "--features",
                "proofs,certify",
            ],
            proofs_certify_target,
            ("proofs", "certify"),
        ),
        cargo_lane(
            "test.native.proofs-certify",
            "test",
            [
                "test",
                "--frozen",
                "--manifest-path",
                str(NATIVE / "Cargo.toml"),
                "--no-default-features",
                "--features",
                "proofs,certify",
            ],
            proofs_certify_target,
            ("proofs", "certify"),
        ),
        cargo_lane(
            "checker.qf-uf.available-rules",
            "semantic",
            [
                "test",
                "--frozen",
                "--no-default-features",
                "certify::unsat_tests::",
            ],
            default_target,
            (),
            inputs=(InputPin("checker tests", AXIOM / "src/certify/unsat_tests.rs"),),
        ),
    ]
    dolmen_protocol = manifest["trace_executor"] if manifest else None
    if dolmen_protocol is None:
        trace_success = 0
        trace_wrong = 2
    else:
        trace_success = dolmen_protocol["protocol"]["success_exit"]
        trace_wrong = dolmen_protocol["protocol"]["wrong_status_exit"]
    from full_corpus import model_validation

    model_protocol = model_validation.EXPECTED_TOOLCHAIN["protocol"]
    original = pins["dolmen.original"]
    valid_model = pins["dolmen.valid_model"]
    invalid_model = pins["dolmen.invalid_model"]
    lanes.extend(
        [
            Lane(
                "model.valid",
                "semantic",
                tuple(
                    [dolmen]
                    + [
                        argument.format(response=valid_model.path, original=original.path)
                        for argument in model_protocol["argv"]
                    ]
                ),
                AXIOM,
                required_tools=("dolmen",),
                inputs=(pins["manifest"], original, valid_model),
                expected_exits=(model_protocol["valid_exit"],),
                expected_stdout=b"",
                expected_stderr=b"",
            ),
            Lane(
                "model.invalid-rejected",
                "semantic",
                tuple(
                    [dolmen]
                    + [
                        argument.format(response=invalid_model.path, original=original.path)
                        for argument in model_protocol["argv"]
                    ]
                ),
                AXIOM,
                required_tools=("dolmen",),
                inputs=(pins["manifest"], original, invalid_model),
                expected_exits=(model_protocol["invalid_exit"],),
            ),
            Lane(
                "trace.incremental",
                "semantic",
                (trace, str(cli_default), str(pins["trace_executor.passing"].path)),
                AXIOM,
                required_tools=("trace_executor",),
                artifact_tools=(("axiom-smt", cli_default),),
                inputs=(pins["manifest"], pins["trace_executor.passing"]),
                expected_exits=(trace_success,),
            ),
            Lane(
                "trace.wrong-status-rejected",
                "semantic",
                (trace, str(cli_default), str(pins["trace_executor.wrong_status"].path)),
                AXIOM,
                required_tools=("trace_executor",),
                artifact_tools=(("axiom-smt", cli_default),),
                inputs=(pins["manifest"], pins["trace_executor.wrong_status"]),
                expected_exits=(trace_wrong,),
            ),
        ]
    )
    for mode, cli, native_binary, features, proof_argument in (
        ("default", cli_default, native_default, (), ()),
        ("proofs", cli_proofs, native_proofs, ("proofs",), ("--proofs",)),
    ):
        for status in ("sat", "unsat"):
            fixture = CHECKPOINT_FIXTURES / f"{status}.smt2"
            lanes.append(
                Lane(
                    f"checkpoint.cli.{mode}.{status}",
                    "semantic",
                    tuple([str(cli), *proof_argument, str(fixture)]),
                    AXIOM,
                    features=features,
                    artifact_tools=(("axiom-smt", cli),),
                    inputs=(InputPin(f"CLI {status}", fixture),),
                    expected_stdout=f"{status}\n".encode(),
                    expected_stderr=b"",
                )
            )
        lanes.append(
            Lane(
                f"checkpoint.native.{mode}",
                "semantic",
                (
                    python,
                    str(NATIVE / "tests/fixture_cli.py"),
                    "--cli",
                    str(cli),
                    "--native",
                    str(native_binary),
                    "--proof-mode",
                    "enabled" if mode == "proofs" else "disabled",
                ),
                AXIOM,
                features=features,
                required_tools=("python",),
                artifact_tools=(("axiom-smt", cli), ("axiom-native-consumer", native_binary)),
                inputs=native_fixture_inputs(),
            )
        )
    for interface, proofs_mode, certify_mode in (
        ("cli", "out", "out"),
        ("cli", "out", "in"),
        ("cli", "in", "out"),
        ("cli", "in", "in"),
        ("native", "out", "out"),
        ("native", "out", "in"),
        ("native", "in", "out"),
        ("native", "in", "in"),
    ):
        if proofs_mode == "in" and certify_mode == "in":
            mode = "proofs-certify"
        elif proofs_mode == "in":
            mode = "proofs"
        elif certify_mode == "in":
            mode = "certify"
        else:
            mode = "default"
        receipt_mode = f"{interface}-{mode}"
        target = receipts_root / receipt_mode
        binary = target / "release" / ("axiom-smt" if interface == "cli" else "axiom-native-consumer")
        receipt = target / "receipt.json"
        lanes.append(
            Lane(
                f"receipt.{interface}.{mode}",
                "build",
                (
                    python,
                    str(RECEIPT),
                    "produce",
                    "--interface",
                    interface,
                    "--proofs",
                    proofs_mode,
                    "--certify",
                    certify_mode,
                    "--binary",
                    str(binary),
                    "--receipt",
                    str(receipt),
                ),
                HERE,
                required_tools=("python", "cargo", "rustc"),
            )
        )
    return lanes


def print_summary(results: list[dict], report: Path, overall: bool) -> None:
    width = max(len(row["id"]) for row in results)
    for row in results:
        diagnostic = "-" if row["state"] == "PASS" else row["diagnostic"]
        print(f"{row['state']:<4}  {row['id']:<{width}}  {diagnostic}")
    passed = sum(row["state"] == "PASS" for row in results)
    print(f"OVERALL {'PASS' if overall else 'FAIL'}  {passed}/{len(results)} lanes")
    print(f"REPORT {report}")


def run(output: Path, vcs_dirty: str) -> int:
    if not output.is_absolute() or output.exists():
        raise ValueError("--out must be a new absolute path")
    output.mkdir(parents=True)
    started_at = utc_now()
    started = time.monotonic()
    tools, manifest = probe_tools(output)
    pins = load_fixture_pins()
    lanes = lane_catalog(output, tools, manifest or {}, pins)
    features = load_features(lanes)
    source = source_identity(lanes, vcs_dirty)
    runner = CommandRunner(output, tools, source["inventory_sha256"])
    results, lanes_passed = collect_lanes(lanes, runner)
    preflight_failures = []
    if features["proofs"]["status"] != "covered":
        preflight_failures.append("preflight/features.json")
    if features["certify"]["status"] != "covered":
        preflight_failures.append("preflight/features.json")
    write_json(output / "preflight/features.json", features)
    overall = lanes_passed and not preflight_failures
    report = {
        "schema": REPORT_SCHEMA,
        "capability": CAPABILITY,
        "matrix": "current-available-modes",
        "source": source,
        "verifier": file_identity(Path(__file__)),
        "feature_availability": features,
        "toolchain_manifest": {
            "path": str(TOOLCHAIN),
            "sha256": sha256_file(TOOLCHAIN),
            "record": manifest,
        },
        "tools": tools,
        "started_at": started_at,
        "finished_at": utc_now(),
        "duration_seconds": round(time.monotonic() - started, 6),
        "preflight_failures": preflight_failures,
        "counts": {
            "lanes": len(results),
            "passed": sum(row["state"] == "PASS" for row in results),
            "failed": sum(row["state"] == "FAIL" for row in results),
        },
        "overall": "PASS" if overall else "FAIL",
        "lanes": results,
    }
    report_path = output / "report.json"
    write_json(report_path, report)
    print_summary(results, report_path, overall)
    return 0 if overall else 1


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument(
        "--vcs-dirty",
        choices=("clean", "dirty", "not-inferred"),
        default="not-inferred",
    )
    args = parser.parse_args()
    try:
        status = run(args.out, args.vcs_dirty)
    except (OSError, ValueError, json.JSONDecodeError) as error:
        print(f"stage1 verification setup failed: {type(error).__name__}: {error}", file=sys.stderr)
        status = 2
    raise SystemExit(status)


if __name__ == "__main__":
    main()
