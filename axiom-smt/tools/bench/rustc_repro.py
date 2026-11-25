#!/usr/bin/env python3
"""Normalize source paths without changing Cargo's compiler or linker arguments."""

import os
from pathlib import Path
import sys


def remap_flags(root: Path, cargo_home: Path) -> list[str]:
    flags = []
    # More specific prefixes come last: a registry can live inside the checkout.
    for source, destination in ((root, "/axiom"), (cargo_home, "/cargo-home")):
        for prefix in dict.fromkeys((source.absolute(), source.resolve())):
            flags.append(f"--remap-path-prefix={prefix}={destination}")
    return flags


def main() -> None:
    root = Path(__file__).absolute().parents[3]
    cargo_home = Path(os.environ.get("CARGO_HOME", Path.home() / ".cargo"))
    compiler, *arguments = sys.argv[1:]
    os.execvp(compiler, [compiler, *arguments, *remap_flags(root, cargo_home)])


if __name__ == "__main__":
    main()
