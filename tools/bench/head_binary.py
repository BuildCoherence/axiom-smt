#!/usr/bin/env python3
"""Find, build or publish a release binary identified by its source inputs.

key/path accept --root and optionally --commit. Tree inputs include uncommitted
source changes; commit inputs come from a read-only archive. Documentation is
excluded. Each mode has its own key. build requires --cores and uses the pinned
dev wrapper and gate release flags; publish accepts both gate release binaries.
"""

import argparse
from contextlib import contextmanager
import fcntl
import hashlib
import io
import json
import os
from pathlib import Path
import subprocess
import tarfile
import tempfile


def environment_path(name: str, value: Path | str | None = None, *, optional: bool = False) -> Path | None:
    """Read an absolute path from the shared benchmark environment."""
    variable = f"AXIOM_BENCH_{name}"
    value = value if value is not None else os.environ.get(variable)
    if not value:
        if optional:
            return None
        raise SystemExit(f"Set {variable} to an absolute path")
    path = Path(value).expanduser()
    if not path.is_absolute():
        raise SystemExit(f"{variable} must be an absolute path")
    return path


CACHE = environment_path("HEAD_CACHE", optional=True)
RUN = environment_path("RUN", optional=True)
INPUTS = (
    "Cargo.toml", "Cargo.lock", "crates/axiom-smt/Cargo.toml", "crates/native-consumer/Cargo.toml",
    "crates/axiom-smt/build.rs", "crates/axiom-smt/hot-text.ld", "flake.lock",
)
OPTIONAL_INPUTS = (".cargo/config.toml", "tools/bench/rustc_repro.py")
LEGACY_INPUTS = (
    "axiom-smt/Cargo.toml", "axiom-smt/Cargo.lock", "axiom-smt/build.rs",
    "axiom-smt/hot-text.ld", "flake.lock",
)
LEGACY_OPTIONAL_INPUTS = ("axiom-smt/.cargo/config.toml", "axiom-smt/tools/bench/rustc_repro.py")
SOURCE_DIRECTORIES = ("axiom-smt/src", "crates/axiom-smt/src", "crates/native-consumer/src")
FLAGS = ("build", "--release", "--no-default-features", "--bin", "axiom-smt", "--offline")


def selected(path: str) -> bool:
    return (any(path.startswith(directory + "/") for directory in SOURCE_DIRECTORIES)
            or path in (*INPUTS, *OPTIONAL_INPUTS, *LEGACY_INPUTS, *LEGACY_OPTIONAL_INPUTS))


def workspace(inputs: dict[str, bytes]) -> bool:
    return "Cargo.toml" in inputs or any(name.startswith("crates/") for name in inputs)


def source_inputs(root: Path, commit: str | None = None) -> dict[str, bytes]:
    if commit is None:
        paths = [root / name for name in (*INPUTS, *OPTIONAL_INPUTS, *LEGACY_INPUTS, *LEGACY_OPTIONAL_INPUTS)]
        for directory in SOURCE_DIRECTORIES:
            if (root / directory).is_symlink():
                raise ValueError(f"build input is a symlink: {directory}")
            paths.extend((root / directory).rglob("*"))
        result = {}
        for path in paths:
            if any(parent.is_symlink() for parent in (path, *path.parents) if parent != root):
                raise ValueError(f"build input is a symlink: {path}")
            if path.is_file():
                result[path.relative_to(root).as_posix()] = path.read_bytes()
    else:
        revision = subprocess.run(
            ["git", "rev-parse", "--verify", "--end-of-options", f"{commit}^{{commit}}"],
            cwd=root, check=True, capture_output=True, text=True, timeout=30,
        ).stdout.strip()
        entries = subprocess.run(
            ["git", "ls-tree", "--full-tree", "-z", "--name-only", revision],
            cwd=root, check=True, capture_output=True, timeout=30,
        ).stdout.split(b"\0")
        roots = [name for name in ("axiom-smt", "crates", "Cargo.toml", "Cargo.lock", ".cargo", "tools", "flake.lock")
                 if name.encode() in entries]
        if not roots:
            raise ValueError("incomplete build inputs: no selected roots")
        archive = subprocess.run(
            ["git", "archive", "--format=tar", revision, "--", *roots],
            cwd=root, check=True, capture_output=True, timeout=120,
        ).stdout
        result = {}
        with tarfile.open(fileobj=io.BytesIO(archive)) as contents:
            for member in contents:
                if (not member.isdir() and not member.isfile()
                        and any(name.startswith(member.name + "/") for name in (
                            *INPUTS, *OPTIONAL_INPUTS, *LEGACY_INPUTS, *LEGACY_OPTIONAL_INPUTS,
                            *SOURCE_DIRECTORIES))):
                    raise ValueError(f"build input parent is not a regular directory: {member.name}")
                if not selected(member.name) or member.isdir():
                    continue
                if not member.isfile():
                    raise ValueError(f"build input is not a regular file: {member.name}")
                with contents.extractfile(member) as payload:
                    result[member.name] = payload.read()
    modern = workspace(result)
    missing = set((*INPUTS, *OPTIONAL_INPUTS) if modern else LEGACY_INPUTS) - result.keys()
    directories = SOURCE_DIRECTORIES[1:] if modern else SOURCE_DIRECTORIES[:1]
    if (missing or any(not any(name.startswith(directory + "/") for name in result) for directory in directories)
            or (modern and any(name.startswith("axiom-smt/") for name in result))):
        raise ValueError(f"incomplete build inputs: {sorted(missing)}")
    return result


def flags(mode: str, modern: bool = False) -> list[str]:
    if mode not in ("default", "certify"):
        raise ValueError(f"unsupported release mode: {mode}")
    return [*FLAGS, *(["--package", "axiom-smt"] if modern else []),
            *(["--features", "certify"] if mode == "certify" else [])]


def source_key(inputs: dict[str, bytes], mode: str) -> str:
    digest = hashlib.sha256(b"axiom-head-binary-v1\0")
    for name, data in [("flags", json.dumps(flags(mode, workspace(inputs))).encode()), *sorted(inputs.items())]:
        for part in (name.encode(), data):
            digest.update(len(part).to_bytes(8, "big"))
            digest.update(part)
    return digest.hexdigest()


def binary_path(cache: Path, key: str) -> Path:
    return cache / key / "axiom-smt"


@contextmanager
def locked(cache: Path, key: str):
    cache.mkdir(parents=True, exist_ok=True)
    with (cache / f"{key}.lock").open("a+b") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        yield


def verified_binary(cache: Path, key: str) -> Path | None:
    binary = binary_path(cache, key)
    if not binary.parent.exists():
        return None
    record = json.loads((binary.parent / "binary.json").read_text())
    if (binary.is_symlink() or not binary.is_file() or not os.access(binary, os.X_OK)
            or record != {"key": key, "sha256": hashlib.sha256(binary.read_bytes()).hexdigest()}):
        raise ValueError(f"cached binary does not match its record: {binary}")
    return binary


def deposit(cache: Path, key: str, source: Path) -> Path:
    payload = source.read_bytes()
    existing = verified_binary(cache, key)
    if existing is not None:
        if existing.read_bytes() != payload:
            raise ValueError(f"different binary already published for {key}")
        return existing
    with tempfile.TemporaryDirectory(prefix=f".{key}-", dir=cache) as temporary:
        stage = Path(temporary) / "entry"
        stage.mkdir()
        binary = stage / "axiom-smt"
        binary.write_bytes(payload)
        binary.chmod(0o755)
        (stage / "binary.json").write_text(json.dumps({
            "key": key, "sha256": hashlib.sha256(payload).hexdigest(),
        }, sort_keys=True) + "\n")
        stage.rename(cache / key)
    return binary_path(cache, key)


def publish(cache: Path, inputs: dict[str, bytes], mode: str, source: Path) -> Path:
    key = source_key(inputs, mode)
    with locked(cache, key):
        return deposit(cache, key, source)


def build(cache: Path, inputs: dict[str, bytes], mode: str, cores: str,
          seconds: int, memory_kib: int) -> Path:
    key = source_key(inputs, mode)
    with locked(cache, key):
        existing = verified_binary(cache, key)
        if existing is not None:
            return existing
        runner = environment_path("RUN", RUN)
        with tempfile.TemporaryDirectory(prefix=f".build-{key}-", dir=cache) as temporary:
            checkout = Path(temporary) / "checkout"
            for name, payload in inputs.items():
                path = checkout / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(payload)
            modern = workspace(inputs)
            wrapper = checkout / (OPTIONAL_INPUTS if modern else LEGACY_OPTIONAL_INPUTS)[1]
            if wrapper.is_file():
                wrapper.chmod(0o755)
            environment = os.environ.copy()
            # Only the gate flags identify this cache; caller compiler overrides do not.
            for name in list(environment):
                if name in ("AXIOM_SMT_WORKSPACE_ROOT", "RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS", "RUSTC", "RUSTC_WRAPPER",
                            "RUSTC_WORKSPACE_WRAPPER") or name.startswith((
                                "CARGO_BUILD_", "CARGO_PROFILE_", "CARGO_TARGET_")):
                    environment.pop(name)
            environment["CARGO_TARGET_DIR"] = str(Path(temporary) / "target")
            command = [
                "timeout", "-s", "9", str(seconds), str(runner), "bash", "-c",
                'ulimit -v "$1" && shift && cd "$1" && shift && exec taskset -c "$@"',
                "head-binary", str(memory_kib), str(checkout if modern else checkout / "axiom-smt"), cores,
                "cargo", *flags(mode, modern),
            ]
            with (cache / f"{key}.build.log").open("w") as log:
                subprocess.run(command, env=environment, stdout=log, stderr=subprocess.STDOUT,
                               check=True, timeout=seconds + 30)
            return deposit(cache, key, Path(environment["CARGO_TARGET_DIR"]) / "release/axiom-smt")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("key", "path", "build", "publish"))
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[2])
    parser.add_argument("--commit", help="Read an immutable commit using read-only Git commands")
    parser.add_argument("--cache", type=Path, default=CACHE)
    parser.add_argument("--mode", choices=("default", "certify"), default="certify")
    parser.add_argument("--cores", help="CPU set leased to this build (required for build)")
    parser.add_argument("--seconds", type=int, default=1800)
    parser.add_argument("--memory-kib", type=int, default=16000000)
    parser.add_argument("--default-binary", type=Path)
    parser.add_argument("--certify-binary", type=Path)
    args = parser.parse_args()
    inputs = source_inputs(args.root.resolve(), args.commit)
    key = source_key(inputs, args.mode)
    if args.action == "key":
        print(key)
    elif args.action == "path":
        print(binary_path(environment_path("HEAD_CACHE", args.cache).resolve(), key))
    elif args.action == "build":
        if not args.cores or args.seconds <= 0 or args.memory_kib <= 0:
            parser.error("build needs --cores and positive resource limits")
        print(build(environment_path("HEAD_CACHE", args.cache).resolve(), inputs, args.mode, args.cores,
                    args.seconds, args.memory_kib))
    else:
        if args.default_binary is None or args.certify_binary is None:
            parser.error("publish needs --default-binary and --certify-binary")
        for mode, binary in (("default", args.default_binary), ("certify", args.certify_binary)):
            print(publish(environment_path("HEAD_CACHE", args.cache).resolve(), inputs, mode, binary.resolve()))


if __name__ == "__main__":
    main()
