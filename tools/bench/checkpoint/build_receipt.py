#!/usr/bin/env python3
"""Produce and independently verify Axiom-SMT release build receipts."""

import argparse
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tomllib

import runtime_elf_closure


SCHEMA = "axiom-smt-build-receipt-v2"
REPO = Path(__file__).resolve().parents[3]
SCRATCH = Path(__file__).resolve().parents[3] / "target/axiom-smt-build-receipt-v2"
MARKER = ".axiom-build-receipt-owned"
BUILD_SCRIPT = "crates/axiom-smt/build.rs"
LINKER_SCRIPT = "crates/axiom-smt/hot-text.ld"
CARGO_CONFIG = ".cargo/config.toml"
RUSTC_WRAPPER = "tools/bench/rustc_repro.py"
RUST_INPUTS = (
    "Cargo.toml",
    "crates/axiom-smt/Cargo.toml",
    "Cargo.lock",
    BUILD_SCRIPT,
    LINKER_SCRIPT,
    CARGO_CONFIG,
    RUSTC_WRAPPER,
    "crates/native-consumer/Cargo.toml",
)
BUILD_ENV_NAMES = frozenset({
    "CC", "NIX_BINTOOLS", "NIX_CC", "NIX_CFLAGS_COMPILE", "NIX_ENFORCE_NO_NATIVE",
    "NIX_HARDENING_ENABLE", "NIX_LDFLAGS", "SOURCE_DATE_EPOCH",
})
COMPILE_ENV_NAMES = frozenset({"CARGO_PKG_VERSION"})


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def checked_file(root: Path, relative: str) -> Path:
    path = root / relative
    if not path.is_file() or path.is_symlink() or not path.resolve().is_relative_to(root.resolve()):
        raise ValueError(f"missing or unsafe build input: {relative}")
    return path


def source_paths(root: Path) -> list[str]:
    paths = {"flake.nix", "flake.lock", "nix/default-dev-shell.nix", *RUST_INPUTS}
    for directory in ("crates/axiom-smt/src", "crates/native-consumer/src"):
        base = root / directory
        if not base.is_dir() or base.is_symlink():
            raise ValueError(f"missing or unsafe source directory: {directory}")
        paths.update(path.relative_to(root).as_posix() for path in base.rglob("*") if path.is_file() or path.is_symlink())
    for directory in ("tools/bench", "tools/bench/checkpoint",
                      "tools/bench/native_consumer"):
        paths.update(path.relative_to(root).as_posix() for path in (root / directory).glob("*.py")
                     if not path.name.startswith("test_"))
    for relative in ("crates/axiom-smt/build.rs", "crates/native-consumer/build.rs"):
        if (root / relative).exists() or (root / relative).is_symlink():
            paths.add(relative)
    for directory in (".cargo", "crates/axiom-smt/.cargo", "crates/native-consumer/.cargo"):
        base = root / directory
        if base.exists() or base.is_symlink():
            if not base.is_dir() or base.is_symlink():
                raise ValueError(f"unsafe Cargo config directory: {directory}")
            paths.update(path.relative_to(root).as_posix() for path in base.rglob("*") if path.is_file() or path.is_symlink())
    return sorted(paths)


def source_inventory(root: Path) -> list[dict]:
    paths = source_paths(root)
    for relative in RUST_INPUTS:
        checked_file(root, relative)
    rust_sources = [name for name in paths if name.startswith("crates/axiom-smt/src/")]
    native_sources = [name for name in paths if name.startswith("crates/native-consumer/src/")]
    if not rust_sources or not native_sources:
        raise ValueError("both Rust source trees must be present")
    for manifest, expected in (("crates/axiom-smt/Cargo.toml", "axiom-smt"),
                               ("crates/native-consumer/Cargo.toml", "axiom-native-consumer")):
        payload = tomllib.loads(checked_file(root, manifest).read_text())
        if payload.get("package", {}).get("name") != expected:
            raise ValueError(f"unexpected Cargo package: {manifest}")
        if payload.get("build-dependencies") or payload.get("package", {}).get("build"):
            raise ValueError(f"undeclared generated build inputs: {manifest}")
        if "profile" in payload or "workspace" in payload:
            raise ValueError(f"member configuration needs renewed workspace review: {manifest}")
        if "lib" in payload or "bin" in payload or any(
            key in payload.get("package", {}) for key in ("autolib", "autobins")
        ):
            raise ValueError(f"explicit Cargo target mapping needs renewed status-path review: {manifest}")
    if "crates/native-consumer/build.rs" in paths:
        raise ValueError("build scripts need an explicit generated-input declaration before receipt")
    cargo_configs = {name for name in paths if "/.cargo/" in name or name.startswith(".cargo/")}
    if cargo_configs != {CARGO_CONFIG} or tomllib.loads(checked_file(root, CARGO_CONFIG).read_text()) != {
        "build": {"rustc-wrapper": "tools/bench/rustc_repro.py"},
        "env": {"AXIOM_SMT_WORKSPACE_ROOT": {"value": ".", "relative": True}},
    }:
        raise ValueError("Cargo config needs renewed build-closure review")
    workspace = tomllib.loads(checked_file(root, "Cargo.toml").read_text())
    if workspace != {
        "workspace": {"members": ["crates/axiom-smt", "crates/native-consumer"], "resolver": "2"},
        "profile": {
            "release": {"lto": "fat", "codegen-units": 1},
            "test": {"debug-assertions": True, "overflow-checks": True, "debug": "line-tables-only",
                     "package": {"axiom-smt": {"codegen-units": 256}, "*": {"opt-level": 2}}},
            "profiling": {"inherits": "release", "debug": "line-tables-only", "strip": False},
        },
    }:
        raise ValueError("workspace or profile graph needs renewed build-closure review")
    root_manifest = tomllib.loads((root / "crates/axiom-smt/Cargo.toml").read_text())
    native_manifest = tomllib.loads((root / "crates/native-consumer/Cargo.toml").read_text())
    if root_manifest.get("dependencies") != {
        "num-bigint": {"version": "=0.5.1", "default-features": False},
        "rug": {"version": "=1.27.0", "default-features": False,
                "features": ["integer", "rational"]}
    } or native_manifest.get("dependencies") != {
        "axiom-smt": {"path": "../axiom-smt", "version": "=0.1.0"}
    } or root_manifest.get("features") != {
        "default": [], "proofs": [], "certify": [], "test-panic-injection": [], "two-worker": []
    } or native_manifest.get("features") != {
        "default": [], "proofs": ["axiom-smt/proofs"], "certify": ["axiom-smt/certify"]
    }:
        raise ValueError("dependency or feature graph needs renewed build-closure review")
    inventory = []
    for name in paths:
        payload = checked_file(root, name).read_bytes()
        inventory.append({"path": name, "bytes": len(payload), "sha256": sha(payload)})
    return inventory


def tool(path: str, version_args: list[str]) -> dict:
    located = shutil.which(path)
    if located is None:
        raise ValueError(f"missing build tool: {path}")
    resolved = Path(located).resolve()
    result = subprocess.run([str(resolved), *version_args], capture_output=True, text=True, check=True)
    return {"path": str(resolved), "sha256": sha(resolved.read_bytes()), "version": result.stdout.strip()}


def toolchain() -> dict:
    cargo = tool("cargo", ["--version"])
    rustc = tool("rustc", ["-vV"])
    cc = tool(os.environ.get("CC", "cc"), ["--version"])
    sysroot = subprocess.run([rustc["path"], "--print", "sysroot"], capture_output=True,
                             text=True, check=True).stdout.strip()
    compiler = Path(sysroot) / "bin/rustc"
    if not compiler.is_file():
        raise ValueError("actual rustc executable is missing from sysroot")
    target_libdir = subprocess.run([rustc["path"], "--print", "target-libdir"], capture_output=True,
                                   text=True, check=True).stdout.strip()
    linker = tool("ld", ["--version"])
    target = subprocess.run([rustc["path"], "-vV"], capture_output=True,
                            text=True, check=True).stdout
    host = next((line.removeprefix("host: ") for line in target.splitlines() if line.startswith("host: ")), None)
    if not host:
        raise ValueError("rustc did not report a host target")
    return {"cargo": cargo, "rustc": rustc,
            "compiler": {"path": str(compiler.resolve()), "sha256": sha(compiler.read_bytes())},
            "linker": cc, "link_editor": linker, "sysroot": sysroot,
            "target_libdir": target_libdir, "target": host}


def dev_shell_rpath() -> str | None:
    if os.environ.get("IN_NIX_SHELL") not in {"pure", "impure"} or \
            os.environ.get("outputs", "").split() != ["out"]:
        return None
    roots = {REPO}
    git_file = REPO / ".git"
    if git_file.is_file() and not git_file.is_symlink():
        prefix, separator, location = git_file.read_text().strip().partition(": ")
        git_dir = Path(location)
        if (prefix == "gitdir" and separator and git_dir.is_absolute() and
                os.path.normpath(location) == location and
                git_dir.parent.name == "worktrees" and git_dir.parent.parent.name == ".git"):
            roots.add(git_dir.parents[2])
    shell_out = os.environ.get("out")
    if shell_out in {str(root / "outputs/out") for root in roots}:
        return str(Path(shell_out) / "lib")
    return None


def build_environment(tools: dict) -> dict[str, str]:
    env = {name: os.environ[name] for name in BUILD_ENV_NAMES if name in os.environ}
    env.update({name: value for name, value in os.environ.items()
                if name.startswith("NIX_") and name.endswith("_WRAPPER_TARGET_HOST_x86_64_unknown_linux_gnu")})
    if "NIX_LDFLAGS" in env:
        tokens = env["NIX_LDFLAGS"].split()
        retained = []
        shell_rpath = dev_shell_rpath()
        position = 0
        while position < len(tokens):
            token = tokens[position]
            if token != "-rpath":
                if token.startswith(("-rpath=", "--rpath", "-Wl,-rpath")):
                    raise ValueError(f"unsupported NIX_LDFLAGS -rpath form: {token}")
                retained.append(token)
                position += 1
                continue
            if position + 1 == len(tokens):
                raise ValueError("malformed NIX_LDFLAGS -rpath")
            directory = tokens[position + 1]
            if directory == shell_rpath:
                position += 2
                continue
            for component in directory.split(":"):
                path = Path(component)
                if (not path.is_absolute() or os.path.normpath(component) != component or
                        not path.is_relative_to(runtime_elf_closure.STORE)):
                    raise ValueError(f"non-store NIX_LDFLAGS -rpath: {directory}")
            retained.extend((token, directory))
            position += 2
        env["NIX_LDFLAGS"] = " ".join(retained)
    env["PATH"] = os.environ["PATH"]
    env["CC"] = tools["linker"]["path"]
    env["RUSTC"] = tools["rustc"]["path"]
    env["RUSTC_WRAPPER"] = str(SCRATCH / "checkout" / RUSTC_WRAPPER)
    env["AXIOM_SMT_WORKSPACE_ROOT"] = str(SCRATCH / "checkout")
    env["RUSTFLAGS"] = ""
    env["CARGO_INCREMENTAL"] = "0"
    env["CARGO_HOME"] = str(SCRATCH / "cargo-home")
    env["CARGO_TARGET_DIR"] = str(SCRATCH / "target")
    return dict(sorted(env.items()))


def build_features(interface: str, proofs: str, certify: str) -> list[str]:
    if (type(interface) is not str or interface not in {"cli", "native"} or
            any(type(mode) is not str or mode not in {"out", "in"}
                for mode in (proofs, certify))):
        raise ValueError("interface must be cli/native and proofs/certify must be out/in")
    return sorted(name for name, mode in (("proofs", proofs), ("certify", certify))
                  if mode == "in")


def build_spec(interface: str, proofs: str, certify: str, tools: dict, env: dict) -> dict:
    features = build_features(interface, proofs, certify)
    effective = {"axiom-smt": features}
    if interface == "native":
        effective = {"axiom-smt": sorted(["default", *features]),
                     "axiom-native-consumer": features}
    manifest = "crates/axiom-smt/Cargo.toml" if interface == "cli" else "crates/native-consumer/Cargo.toml"
    binary = "axiom-smt" if interface == "cli" else "axiom-native-consumer"
    command = [tools["cargo"]["path"], "build", "--frozen", "--release", "--no-default-features",
               "--message-format=json"]
    if features:
        command += ["--features", ",".join(features)]
    command += ["--package", binary, "--manifest-path", str(SCRATCH / "checkout" / manifest),
                "--target-dir", str(SCRATCH / "target")]
    return {"command": command, "cwd": str(SCRATCH / "checkout"), "environment": env,
            "input_tree": "checkout", "output": str(SCRATCH / "target/release" / binary),
            "profile": "release", "features": features, "effective_features": effective,
            "generated_inputs": []}


def rust_input(relative: str) -> bool:
    return relative in RUST_INPUTS or relative.startswith("crates/axiom-smt/src/") or relative.startswith(
        "crates/native-consumer/src/"
    ) or relative.startswith(".cargo/") or relative.startswith("crates/axiom-smt/.cargo/") or relative.startswith(
        "crates/native-consumer/.cargo/"
    )


def seed_registry_cache(root: Path, spec: dict) -> None:
    lock = tomllib.loads(checked_file(root, "Cargo.lock").read_text())
    cargo_home = Path(os.environ.get("CARGO_HOME", Path.home() / ".cargo"))
    source_registry = cargo_home / "registry"
    target_registry = Path(spec["environment"]["CARGO_HOME"]) / "registry"
    for package in lock["package"]:
        if not package.get("source", "").startswith("registry+"):
            continue
        archive = f'{package["name"]}-{package["version"]}.crate'
        for source in (source_registry / "cache").glob(f"*/{archive}"):
            if source.is_symlink() or sha(source.read_bytes()) != package["checksum"]:
                raise ValueError(f"unsafe or mismatched Cargo archive: {archive}")
            registry = source.parent.name
            target = target_registry / "cache" / registry / archive
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source, target)
            index = source_registry / "index" / registry
            if index.is_dir() and not index.is_symlink():
                shutil.copytree(index, target_registry / "index" / registry,
                                dirs_exist_ok=True)
            break


def dep_info_inputs(path: Path, cwd: Path) -> tuple[set[Path], set[str]]:
    payload = path.read_bytes().decode()
    if not payload:
        raise ValueError(f"empty release dep-info: {path}")
    if any(ord(character) < 32 and character != "\n" for character in payload):
        raise ValueError(f"unsupported control character in release dep-info: {path}")
    lines = payload.split("\n")
    _, separator, dependencies = lines[0].partition(": ")
    if not separator or not dependencies.strip():
        raise ValueError(f"missing release dep-info input rule: {path}")
    # rustc escapes spaces, preserving other backslashes in file names.
    files = {(cwd / name.replace("\\ ", " ")).resolve()
             for name in re.findall(r"(?:\\ |[^ ])+", dependencies)}
    fake_inputs = set()
    for line in lines:
        if not line or line.startswith("# env-dep:"):
            continue
        if line.endswith(":"):
            fake_inputs.add((cwd / line[:-1].replace("\\ ", " ")).resolve())
            continue
        output, separator, dependencies = line.partition(": ")
        inputs = {(cwd / name.replace("\\ ", " ")).resolve()
                  for name in re.findall(r"(?:\\ |[^ ])+", dependencies)}
        if (not separator or inputs != files or
                not (cwd / output.replace("\\ ", " ")).resolve().is_relative_to(path.parent.resolve())):
            raise ValueError(f"malformed release dep-info rule: {path}")
    if fake_inputs != files:
        raise ValueError(f"release dep-info input rules differ: {path}")
    names = {line.removeprefix("# env-dep:").split("=", 1)[0]
             for line in lines if line.startswith("# env-dep:")}
    return files, names


def build_script_output(checkout: Path) -> list[str]:
    """Everything the solver's build script may tell Cargo: its two inputs and the linker script for its binaries."""
    return ["cargo::rerun-if-changed=build.rs", "cargo::rerun-if-changed=hot-text.ld",
            f"cargo::rustc-link-arg-bins=-Wl,-T,{checkout / LINKER_SCRIPT}"]


def check_release_inputs(inventory: list[dict], spec: dict, cargo_output: str) -> None:
    checkout = Path(spec["cwd"])
    hashed = {(checkout / row["path"]).resolve() for row in inventory}
    manifests = {(checkout / name).resolve() for name in RUST_INPUTS if name.endswith("Cargo.toml")}
    deps = Path(spec["environment"]["CARGO_TARGET_DIR"]) / "release/deps"
    local_artifacts = 0
    script_runs = 0
    for line in cargo_output.splitlines():
        message = json.loads(line)
        if message.get("reason") == "build-script-executed":
            out_dir = Path(message["out_dir"])
            if re.fullmatch(r"axiom-smt-[0-9a-f]{16}", out_dir.parent.name):
                script_runs += 1
                if (any(message[key] for key in ("linked_libs", "linked_paths", "cfgs", "env")) or
                        any(out_dir.iterdir()) or
                        (out_dir.parent / "output").read_text().splitlines() != build_script_output(checkout)):
                    raise ValueError("undeclared build script output")
        if message.get("reason") != "compiler-artifact":
            continue
        manifest = Path(message["manifest_path"]).resolve()
        if manifest not in manifests:
            continue
        local_artifacts += 1
        package = ("axiom-smt" if manifest == (checkout / "crates/axiom-smt/Cargo.toml").resolve()
                   else "axiom-native-consumer")
        if message.get("features") != spec["effective_features"].get(package):
            raise ValueError(f"release effective features differ for local package: {package}")
        target = message["target"]
        crate = target["name"].replace("-", "_")
        if target.get("kind") == ["custom-build"]:
            dep_files = sorted(Path(message["filenames"][0]).parent.glob(f"{crate}-*.d"))
        else:
            dep_files = sorted({*deps.glob(f"{crate}-*.d"), *deps.glob(f"{crate}.d")})
        if not dep_files:
            raise ValueError(f"missing release dep-info for local target: {target['name']}")
        loaded = set()
        for path in dep_files:
            files, names = dep_info_inputs(path, checkout)
            missing = files - hashed
            if missing:
                raise ValueError(f"unhashed release dep-info inputs: {sorted(map(str, missing))}")
            undeclared = names - COMPILE_ENV_NAMES
            if undeclared:
                raise ValueError(f"undeclared release dep-info environment inputs: {sorted(undeclared)}")
            loaded.update(files)
        if Path(target["src_path"]).resolve() not in loaded:
            raise ValueError(f"release dep-info omits local target source: {target['src_path']}")
    if not local_artifacts:
        raise ValueError("missing local release compiler artifacts")
    if script_runs != 1:
        raise ValueError(f"release build ran the solver's build script {script_runs} times")


def clean_build(root: Path, inventory: list[dict], spec: dict) -> bytes:
    SCRATCH.parent.mkdir(parents=True, exist_ok=True)
    lock_path = SCRATCH.with_suffix(".lock")
    with lock_path.open("a+b") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if SCRATCH.exists() or SCRATCH.is_symlink():
            if SCRATCH.is_symlink() or not SCRATCH.is_dir() or (SCRATCH / MARKER).read_text() != SCHEMA:
                raise ValueError(f"unowned canonical build path: {SCRATCH}")
            shutil.rmtree(SCRATCH)
        SCRATCH.mkdir(mode=0o700)
        (SCRATCH / MARKER).write_text(SCHEMA)
        try:
            checkout = SCRATCH / "checkout"
            for row in inventory:
                relative = row["path"]
                if rust_input(relative):
                    payload = checked_file(root, relative).read_bytes()
                    if len(payload) != row["bytes"] or sha(payload) != row["sha256"]:
                        raise ValueError(f"build source changed after inventory: {relative}")
                    target = checkout / relative
                    target.parent.mkdir(parents=True, exist_ok=True)
                    target.write_bytes(payload)
                    if relative == RUSTC_WRAPPER:
                        target.chmod(0o755)
            if source_inventory(root) != inventory:
                raise ValueError("build inputs changed after inventory")
            env = spec["environment"]
            (SCRATCH / "cargo-home").mkdir()
            seed_registry_cache(root, spec)
            result = subprocess.run(spec["command"], cwd=spec["cwd"], env=env,
                                    capture_output=True, text=True, check=False)
            if result.returncode:
                raise RuntimeError(f"clean Cargo build failed ({result.returncode}): "
                                   f"{result.stdout[-2000:]}{result.stderr[-2000:]}")
            check_release_inputs(inventory, spec, result.stdout)
            binary = Path(spec["output"])
            if not binary.is_file() or binary.is_symlink():
                raise ValueError("clean Cargo output missing or symlinked")
            if source_inventory(root) != inventory:
                raise ValueError("build inputs changed during clean rebuild")
            return binary.read_bytes()
        finally:
            shutil.rmtree(SCRATCH)


def expected(root: Path, interface: str, proofs: str, certify: str) -> dict:
    build_features(interface, proofs, certify)
    tools = toolchain()
    return {"schema": SCHEMA, "interface": interface, "proofs": proofs, "certify": certify,
            "source": source_inventory(root), "toolchain": tools,
            "build": build_spec(interface, proofs, certify, tools, build_environment(tools))}


def produce(root: Path, interface: str, proofs: str, certify: str, binary: Path, receipt: Path) -> dict:
    if binary.is_symlink() or receipt.is_symlink():
        raise ValueError("receipt or binary output is symlinked")
    record = expected(root, interface, proofs, certify)
    payload = clean_build(root, record["source"], record["build"])
    binary.parent.mkdir(parents=True, exist_ok=True)
    binary.write_bytes(payload)
    binary.chmod(0o755)
    record["binary"] = {"path": str(binary.resolve()), "bytes": len(payload), "sha256": sha(payload)}
    receipt.parent.mkdir(parents=True, exist_ok=True)
    receipt.write_text(json.dumps(record, indent=2, sort_keys=True) + "\n")
    return record


def receipt_record(raw: bytes) -> dict:
    def unique_fields(pairs):
        result = {}
        for key, value in pairs:
            if key in result:
                raise ValueError(f"duplicate receipt field: {key}")
            result[key] = value
        return result

    record = json.loads(raw, object_pairs_hook=unique_fields)
    if (type(record) is not dict or set(record) != {
            "schema", "interface", "proofs", "certify", "source", "toolchain", "build", "binary"} or
            record["schema"] != SCHEMA):
        raise ValueError("receipt schema or fields differ")
    build_features(record["interface"], record["proofs"], record["certify"])
    if type(record["binary"]) is not dict or set(record["binary"]) != {"path", "bytes", "sha256"}:
        raise ValueError("receipt binary fields differ")
    return record


def verify(root: Path, binary: Path, receipt: Path, expected_sha256: str | None = None) -> dict:
    if receipt.is_symlink() or binary.is_symlink():
        raise ValueError("receipt or binary is symlinked")
    raw = receipt.read_bytes()
    if expected_sha256 is not None and sha(raw) != expected_sha256:
        raise ValueError("receipt SHA256 differs from external pin")
    record = receipt_record(raw)
    rebuilt = expected(root, record["interface"], record["proofs"], record["certify"])
    if {key: record.get(key) for key in rebuilt} != rebuilt:
        raise ValueError("source, toolchain, features, flags, or build environment differ")
    if set(record) != set(rebuilt) | {"binary"} or record["binary"]["path"] != str(binary.resolve()):
        raise ValueError("binary path or receipt schema differs")
    actual = binary.read_bytes()
    if record["binary"] != {"path": str(binary.resolve()), "bytes": len(actual), "sha256": sha(actual)}:
        raise ValueError("binary bytes differ from receipt")
    if sha(clean_build(root, rebuilt["source"], rebuilt["build"])) != sha(actual):
        raise ValueError("clean rebuild is not byte-identical to binary")
    return record


def verify_runtime(root: Path, binary: Path, receipt: Path, expected_sha256: str) -> dict:
    """Check a preverified receipt without consulting the timed process environment."""
    if receipt.is_symlink() or binary.is_symlink():
        raise ValueError("receipt or binary is symlinked")
    raw = receipt.read_bytes()
    if sha(raw) != expected_sha256:
        raise ValueError("receipt SHA256 differs from external pin")
    record = receipt_record(raw)
    if record["source"] != source_inventory(root):
        raise ValueError("runtime receipt source inventory differs")
    tools = record["toolchain"]
    if type(tools) is not dict or set(tools) != {
            "cargo", "rustc", "compiler", "linker", "link_editor", "sysroot",
            "target_libdir", "target"}:
        raise ValueError("runtime receipt toolchain shape differs")
    for name in ("cargo", "rustc", "compiler", "linker", "link_editor"):
        item = tools[name]
        fields = {"path", "sha256"} if name == "compiler" else {"path", "sha256", "version"}
        if type(item) is not dict or set(item) != fields or any(
                type(item[key]) is not str or not item[key] for key in fields):
            raise ValueError(f"runtime receipt {name} identity differs")
        path = Path(item["path"])
        if not path.is_absolute() or not path.is_file() or path.is_symlink() or \
                sha(path.read_bytes()) != item["sha256"]:
            raise ValueError(f"runtime receipt {name} bytes differ")
    if (any(type(tools[key]) is not str or not tools[key] for key in (
            "sysroot", "target_libdir", "target")) or
            not Path(tools["sysroot"]).is_dir() or
            not Path(tools["target_libdir"]).is_dir()):
        raise ValueError("runtime receipt toolchain directories differ")
    build = record["build"]
    if (type(build) is not dict or type(build.get("environment")) is not dict or
            any(type(key) is not str or type(value) is not str
                for key, value in build["environment"].items()) or
            build != build_spec(record["interface"], record["proofs"], record["certify"],
                                tools, build["environment"])):
        raise ValueError("runtime receipt recorded build specification differs")
    actual = binary.read_bytes()
    if (not binary.is_absolute() or type(record["binary"]) is not dict or
            record["binary"] != {"path": str(binary.resolve()), "bytes": len(actual),
                                 "sha256": sha(actual)}):
        raise ValueError("runtime binary differs from pinned receipt")
    return record


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("action", choices=("produce", "verify"))
    parser.add_argument("--root", type=Path, default=REPO)
    parser.add_argument("--interface", choices=("cli", "native"))
    parser.add_argument("--proofs", choices=("out", "in"))
    parser.add_argument("--certify", choices=("out", "in"))
    parser.add_argument("--binary", type=Path, required=True)
    parser.add_argument("--receipt", type=Path, required=True)
    parser.add_argument("--receipt-sha256")
    args = parser.parse_args()
    if args.action == "produce":
        if args.interface is None or args.proofs is None or args.certify is None:
            parser.error("produce requires --interface, --proofs, and --certify")
        produce(args.root.resolve(), args.interface, args.proofs, args.certify, args.binary, args.receipt)
    else:
        verify(args.root.resolve(), args.binary, args.receipt, args.receipt_sha256)
    print(f"{args.action}: {args.binary.resolve()}")


if __name__ == "__main__":
    main()
