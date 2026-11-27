#!/usr/bin/env python3
"""Normalize source paths without changing Cargo's compiler or linker arguments."""

import os
from pathlib import Path
import sys
import tomllib
from typing import Mapping


def remap_flags(root: Path, cargo_home: Path, env: Mapping[str, str] | None = None) -> list[str]:
    env = os.environ if env is None else env
    flags = []
    # More specific prefixes come last: a registry can live inside the checkout.
    for source, destination in ((root, "/axiom"), (cargo_home, "/cargo-home")):
        for prefix in dict.fromkeys((source.absolute(), source.resolve())):
            flags.append(f"--remap-path-prefix={prefix}={destination}")
    manifest = env.get("CARGO_MANIFEST_DIR")
    if manifest:
        workspace = tomllib.loads((root / "Cargo.toml").read_text())["workspace"]
        members = {(root / member).resolve() for member in workspace["members"]}
        if Path(manifest).resolve() not in members:
            name, version = env["CARGO_PKG_NAME"], env["CARGO_PKG_VERSION"]
            for prefix in dict.fromkeys((Path(manifest).absolute(), Path(manifest).resolve())):
                flags.append(f"--remap-path-prefix={prefix}=/cargo-home/registry/src/{name}-{version}")
    return flags


def main() -> None:
    root = Path(os.environ["AXIOM_SMT_WORKSPACE_ROOT"])
    if not root.is_absolute():
        raise ValueError("AXIOM_SMT_WORKSPACE_ROOT must be absolute")
    cargo_home = Path(os.environ.get("CARGO_HOME", Path.home() / ".cargo"))
    compiler, *arguments = sys.argv[1:]
    os.execvp(compiler, [compiler, *arguments, *remap_flags(root, cargo_home)])


if __name__ == "__main__":
    main()
