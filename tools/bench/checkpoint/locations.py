"""Resolve configured roots and portable checkpoint record paths."""

import os
from pathlib import Path
import shutil
from typing import Any


ROOT = Path(__file__).resolve().parents[3]


def required_root(variable: str) -> Path:
    value = os.environ.get(variable)
    if not value:
        raise SystemExit(f"{variable} is not set: point it at the required root")
    return Path(value)


def path(value: str | Path) -> Path:
    return Path(resolve_paths(str(value)))


def resolve_paths(value: Any) -> Any:
    if isinstance(value, dict):
        return {resolve_paths(key): resolve_paths(child) for key, child in value.items()}
    if isinstance(value, list):
        return [resolve_paths(child) for child in value]
    if isinstance(value, str):
        for variable in ("AXIOM_SMT_DATA", "AXIOM_SMT_STATE"):
            marker = "${" + variable + "}"
            if marker in value:
                value = value.replace(marker, str(required_root(variable)))
        for variable, command in (("AXIOM_BENCH_ETHOS", "ethos"),
                                  ("AXIOM_BENCH_CVC5_STATIC", "cvc5-static")):
            marker = "${" + variable + "}"
            if marker in value:
                value = value.replace(marker, executable(command, variable))
        if value.startswith("axiom-smt/tools/bench/native_consumer/"):
            suffix = value.removeprefix("axiom-smt/tools/bench/native_consumer/")
            if suffix == "Cargo.lock":
                value = suffix
            elif suffix == "Cargo.toml" or suffix.startswith(("src/", "tests/")):
                value = "crates/native-consumer/" + suffix
            else:
                value = "tools/bench/native_consumer/" + suffix
        elif value.startswith("axiom-smt/tools/"):
            value = value.removeprefix("axiom-smt/")
        elif value.startswith("axiom-smt/"):
            suffix = value.removeprefix("axiom-smt/")
            shared = suffix in ("Cargo.lock", ".cargo", ".config", "target") or suffix.startswith(
                (".cargo/", ".config/", "target/"))
            value = suffix if shared else "crates/axiom-smt/" + suffix
        if value.startswith(("crates/", "tools/", ".cargo/", ".config/", "target/")) or value in (
                "Cargo.toml", "Cargo.lock"):
            return str(ROOT / value)
    return value


def portable_paths(value: Any) -> Any:
    if isinstance(value, dict):
        return {portable_paths(key): portable_paths(child) for key, child in value.items()}
    if isinstance(value, list):
        return [portable_paths(child) for child in value]
    if isinstance(value, str):
        for variable in ("AXIOM_SMT_DATA", "AXIOM_SMT_STATE"):
            configured = os.environ.get(variable)
            if configured and value.startswith(configured.rstrip("/") + "/"):
                return "${" + variable + "}" + value[len(configured.rstrip("/")):]
        for variable, command in (("AXIOM_BENCH_ETHOS", "ethos"),
                                  ("AXIOM_BENCH_CVC5_STATIC", "cvc5-static")):
            if value == executable(command, variable):
                return "${" + variable + "}"
        prefix = str(ROOT) + "/"
        if value.startswith(prefix):
            return value[len(prefix):]
    return value


def executable(name: str, variable: str) -> str:
    value = os.environ.get(variable) or shutil.which(name)
    return str(Path(value).resolve()) if value else name



def missing_inputs(*inputs: str | Path,
                   executables: tuple[tuple[str, str], ...] = ()) -> tuple[str, ...]:
    missing = [str(portable_paths(str(value))) for value in inputs
               if not os.path.lexists(path(value))]
    for name, variable in executables:
        value = executable(name, variable)
        if not Path(value).is_absolute() or not os.path.lexists(value):
            missing.append(f"{name} ({variable} or PATH)")
    return tuple(missing)


def checked_executable(value: str) -> str:
    for name, variable in (("cvc5-static", "AXIOM_BENCH_CVC5_STATIC"),
                           ("ethos", "AXIOM_BENCH_ETHOS")):
        if value == name or value == executable(name, variable):
            resolved = executable(name, variable)
            if not Path(resolved).is_absolute() or not os.path.lexists(resolved):
                raise ValueError(f"{name} is unavailable: set {variable} or provide {name} on PATH")
            return resolved
    return value
