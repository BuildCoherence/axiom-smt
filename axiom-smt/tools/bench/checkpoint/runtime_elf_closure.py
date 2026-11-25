#!/usr/bin/env python3
"""Derive the startup ELF loader closure for a pinned benchmark binary."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess


REPO = Path(__file__).resolve().parents[4]
STORE = Path("/nix/store")
MUTABLE_RUNPATH = REPO / "outputs/out/lib"
SYSTEM_PRELOAD = Path("/etc/ld.so.preload")
INSPECT_TIMEOUT_SECONDS = 10
INTERPRETER_RE = re.compile(r"\[Requesting program interpreter: ([^\]]+)\]")
DYNAMIC_RE = re.compile(r"^\s*0x[0-9a-fA-F]+\s+\(([A-Z0-9_]+)\)\s+(.+)$")
BRACKET_RE = re.compile(r"\[([^\]]*)\]")
LOADED_RE = re.compile(r"^\s*(?:(\S+)\s+=>\s+)?(/\S+)\s+\(0x[0-9a-fA-F]+\)\s*$")
VDSO_RE = re.compile(r"^\s*linux-vdso\.so\.1\s+\(0x[0-9a-fA-F]+\)\s*$")
FORBIDDEN_TAGS = frozenset({"AUDIT", "DEPAUDIT", "FILTER", "AUXILIARY"})


def _store_file(path: Path) -> Path:
    if not path.is_absolute() or not path.is_relative_to(STORE):
        raise ValueError(f"ELF dependency is outside the Nix store: {path}")
    real = path.resolve(strict=True)
    if not real.is_relative_to(STORE) or not real.is_file() or real.is_symlink():
        raise ValueError(f"ELF dependency does not resolve to a store file: {path}")
    return real


def readelf_tool() -> Path:
    located = shutil.which("readelf")
    if located is None:
        raise ValueError("readelf is missing from the development shell")
    return _store_file(Path(located))


def _clean_environment(env: dict[str, str]) -> None:
    if type(env) is not dict or any(type(key) is not str or type(value) is not str
                                    for key, value in env.items()):
        raise ValueError("ELF probe environment must contain only string pairs")
    if any(key.startswith("LD_") or key == "GLIBC_TUNABLES" for key in env):
        raise ValueError("loader-changing environment variable is present")


def _absent_paths() -> None:
    if os.path.lexists(MUTABLE_RUNPATH):
        raise ValueError(f"mutable runtime library directory exists: {MUTABLE_RUNPATH}")
    if any(path.is_symlink() for path in MUTABLE_RUNPATH.parents):
        raise ValueError("mutable runtime library directory has a symlinked ancestor")
    if os.path.lexists(SYSTEM_PRELOAD):
        raise ValueError(f"system ELF preload file exists: {SYSTEM_PRELOAD}")


def _readelf(tool: Path, binary: Path, option: str) -> str:
    result = subprocess.run([str(tool), "-W", option, str(binary)],
                            env={"LC_ALL": "C"}, stdin=subprocess.DEVNULL,
                            capture_output=True, text=True,
                            timeout=INSPECT_TIMEOUT_SECONDS, check=False)
    if result.returncode or result.stderr:
        raise ValueError(f"readelf rejected {binary}: {result.stderr.strip()}")
    return result.stdout


def _interpreter(tool: Path, binary: Path) -> tuple[Path, Path]:
    result = INTERPRETER_RE.findall(_readelf(tool, binary, "-l"))
    if len(result) != 1:
        raise ValueError(f"ELF must have one PT_INTERP: {binary}")
    path = Path(result[0])
    return path, _store_file(path)


def _dynamic(tool: Path, binary: Path) -> dict:
    needed = []
    search = {"rpath": None, "runpath": None}
    for line in _readelf(tool, binary, "-d").splitlines():
        match = DYNAMIC_RE.match(line)
        if match is None:
            continue
        tag, value = match.groups()
        if tag in FORBIDDEN_TAGS:
            raise ValueError(f"unsupported dynamic loader tag {tag}: {binary}")
        if tag not in {"NEEDED", "RPATH", "RUNPATH"}:
            continue
        bracket = BRACKET_RE.search(value)
        if bracket is None:
            raise ValueError(f"unreadable ELF dynamic tag {tag}: {binary}")
        raw = bracket.group(1)
        if tag == "NEEDED":
            if not raw or "/" in raw:
                raise ValueError(f"path-bearing ELF dependency is unsupported: {binary}")
            needed.append(raw)
        else:
            key = tag.lower()
            if search[key] is not None:
                raise ValueError(f"duplicate ELF search path tag: {binary}")
            search[key] = raw
            for entry in raw.split(":") if raw else ():
                path = Path(entry)
                if (not entry or not path.is_absolute() or os.path.normpath(entry) != entry or
                        not path.is_relative_to(STORE)):
                    raise ValueError(f"non-store ELF search path: {entry!r}")
    return {"needed": needed, **search}


def _alias(path: Path, name: str | None) -> dict:
    links = []
    current = path
    seen = set()
    while current.is_symlink():
        if current in seen:
            raise ValueError(f"cyclic ELF loader alias: {path}")
        seen.add(current)
        target = os.readlink(current)
        links.append({"path": str(current), "target": target})
        current = Path(target) if target.startswith("/") else current.parent / target
        current = Path(os.path.normpath(current))
    real = _store_file(path)
    return {"name": name, "path": str(path), "realpath": str(real), "links": links}


def _loaded(interpreter_path: Path, interpreter: Path, binary: Path,
            env: dict[str, str]) -> tuple[dict[Path, list[dict]], set[str]]:
    result = subprocess.run([str(interpreter), "--list", str(binary)], env=env,
                            stdin=subprocess.DEVNULL, capture_output=True,
                            text=True, timeout=INSPECT_TIMEOUT_SECONDS, check=False)
    if result.returncode or result.stderr:
        raise ValueError(f"dynamic linker cannot list {binary}: {result.stderr.strip()}")
    aliases = {interpreter: [_alias(interpreter_path, interpreter_path.name)]}
    names = {interpreter.name}
    seen = set()
    for line in result.stdout.splitlines():
        if VDSO_RE.fullmatch(line):
            continue
        match = LOADED_RE.fullmatch(line)
        if match is None:
            raise ValueError(f"unresolved or unexpected dynamic-linker row: {line}")
        name, path = match.groups()
        if name is not None:
            if name in seen:
                raise ValueError(f"duplicate dynamic-linker name: {name}")
            seen.add(name)
            names.add(name)
        real = _store_file(Path(path))
        if name is None and real != interpreter:
            raise ValueError(f"unexpected bare dynamic-linker path: {path}")
        alias = _alias(Path(path), name)
        if alias not in aliases.setdefault(real, []):
            aliases[real].append(alias)
    if interpreter not in aliases or not result.stdout.strip():
        raise ValueError("dynamic linker returned an empty closure")
    return aliases, names


def inspect(binary: Path, env: dict[str, str], readelf: Path) -> list[dict]:
    _clean_environment(env)
    _absent_paths()
    if not binary.is_absolute() or not binary.is_file() or binary.is_symlink():
        raise ValueError(f"unsafe benchmark ELF binary: {binary}")
    tool = _store_file(readelf)
    interpreter_path, interpreter = _interpreter(tool, binary)
    binary_dynamic = _dynamic(tool, binary)
    aliases, names = _loaded(interpreter_path, interpreter, binary, env)
    metadata = {binary: {"pt_interp": str(interpreter_path), **binary_dynamic}}
    for path in aliases:
        metadata[path] = {"pt_interp": None, **_dynamic(tool, path)}
    for path, info in metadata.items():
        missing = set(info["needed"]) - names
        if missing:
            raise ValueError(f"DT_NEEDED is missing from resolved loader closure: {path}: {missing}")
    _absent_paths()
    rows = []
    for path in [binary, *sorted(aliases)]:
        payload = path.read_bytes()
        rows.append({"path": str(path), "bytes": len(payload),
                     "sha256": hashlib.sha256(payload).hexdigest(),
                     "role": "binary" if path == binary else
                     "interpreter" if path == interpreter else "library",
                     "elf": metadata[path],
                     "aliases": sorted(aliases.get(path, []), key=lambda alias: (
                         alias["path"], alias["name"] or ""))})
    return rows


def verify(binary: Path, expected: list[dict], env: dict[str, str], readelf: Path) -> None:
    if type(expected) is not list or not expected or any(
            type(row) is not dict or set(row) != {
                "path", "bytes", "sha256", "role", "elf", "aliases"}
            for row in expected):
        raise ValueError("runtime ELF closure has invalid pin shape")
    actual = inspect(binary, env, readelf)
    if actual != expected:
        raise ValueError("runtime ELF closure differs from binary-derived startup dependencies")


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("binary", type=Path)
    args = parser.parse_args()
    print(json.dumps(inspect(args.binary.resolve(), {"LC_ALL": "C"}, readelf_tool()),
                     indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
