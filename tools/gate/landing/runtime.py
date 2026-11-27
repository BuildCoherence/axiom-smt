import os
import importlib.util
from pathlib import Path
import shutil
import stat
import sys
from dataclasses import dataclass


RUNTIME_ROOT = Path("/run/user")
GATE_MEMORY_MAX = 16 * 1024 ** 3


def memory_observer(tree: Path):
    spec = importlib.util.spec_from_file_location("axiom_gate_resources", tree / "tools/publish/measure.py")
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


def gate_memory_bounded(tree: Path, maximum: int, *, require=False, check_oom=False):
    return memory_observer(tree).memory_bounded(maximum, require=require, check_oom=check_oom)


def memory_command(tree: Path, argv: list[str], output: Path, maximum: int) -> list[str]:
    if type(maximum) is not int or maximum <= 0:
        raise ValueError("memory ceiling must be a positive byte count")
    return [sys.executable, str(tree / "tools/publish/measure.py"), "--out", str(output),
            "--memory-max", str(maximum), "--", sys.executable, *argv]


def verification_inputs(tree: Path, *, directory: bool = False) -> str | None:
    path = tree / "tools/publish/verification.py"
    if not path.is_file():
        return None
    previous = list(sys.path)
    try:
        sys.path.insert(0, str(path.parent))
        spec = importlib.util.spec_from_file_location("axiom_gate_verification", path)
        module = importlib.util.module_from_spec(spec)
        sys.modules[spec.name] = module
        spec.loader.exec_module(module)
        return module.proof_inputs_from_directory(tree) if directory else module.proof_inputs(tree, "HEAD")
    finally:
        sys.path[:] = previous


@dataclass(frozen=True)
class Locations:
    data: Path
    state: Path

    @property
    def cross_logic(self) -> Path:
        return self.data / "selection-2026/non-incremental"

    def instructions(self, variant: str) -> Path:
        if variant == "orig":
            return self.data / "extracted/non-incremental/QF_UF"
        if not variant.startswith("scr") or not variant[3:].isdigit():
            raise ValueError("instruction variant must be orig or scr followed by a seed")
        return self.data / f"extracted/scrambled-{variant[3:]}/non-incremental/QF_UF"


def load() -> Locations:
    paths = []
    for key in ("AXIOM_SMT_DATA", "AXIOM_SMT_STATE"):
        value = os.environ.get(key)
        if not value:
            raise ValueError(f"set {key} to an absolute path")
        path = Path(value)
        if not path.is_absolute():
            raise ValueError(f"{key} must be an absolute path")
        paths.append(path)
    return Locations(*paths)


def solver_env() -> dict[str, str]:
    return {key: value for key, value in os.environ.items()
            if not key.startswith(("AXIOM_SMT_", "AXIOM_BENCH_", "_AXIOM_SMT_"))}



def lease_environment(environment: dict[str, str] | None = None) -> dict[str, str]:
    result = dict(os.environ if environment is None else environment)
    uid = os.getuid()
    directory = Path(result.get("XDG_RUNTIME_DIR") or RUNTIME_ROOT / str(uid))
    try:
        info = directory.lstat()
        if (not directory.is_absolute() or not stat.S_ISDIR(info.st_mode)
                or info.st_uid != uid or stat.S_IMODE(info.st_mode) != 0o700):
            raise ValueError("user bus unavailable: runtime directory must be absolute, owned by this user and mode 0700")
        if not result.get("DBUS_SESSION_BUS_ADDRESS"):
            bus = directory / "bus"
            info = bus.lstat()
            if not stat.S_ISSOCK(info.st_mode) or info.st_uid != uid:
                raise ValueError("user bus unavailable: runtime bus must be a socket owned by this user")
            result["DBUS_SESSION_BUS_ADDRESS"] = "unix:path=" + str(bus)
    except OSError as error:
        raise ValueError("user bus unavailable: runtime directory or bus socket is missing or inaccessible") from error
    if not result.get("XDG_RUNTIME_DIR"):
        result["XDG_RUNTIME_DIR"] = str(directory)
    return result


def lease_command(tree: Path, argv: list[str], cores: int, *, memory_max: int | None = None) -> list[str]:
    locations = load()
    budget = []
    if memory_max is not None:
        if type(memory_max) is not int or memory_max <= 0:
            raise ValueError("memory ceiling must be a positive byte count")
        budget = ["--memory-max", str(memory_max)]
    return [sys.executable, str(tree / "tools/bench/core_lease.py"),
            "--root", str(locations.state / "core-leases"), "run", "--untimed",
            "--cores", str(cores), "--worker", f"landing-{os.getpid()}",
            *budget,
            "--perf", shutil.which("perf") or "perf", "--", "env",
            "_AXIOM_SMT_GATE_LEASE=1", sys.executable, *argv]


def build_env(tree: Path) -> dict[str, str]:
    locations = load()
    return {"AXIOM_BENCH_HEAD_CACHE": str(locations.state / "head-bins"),
            "AXIOM_BENCH_RUN": str(tree / "tools/gate/landing/dev-run.sh")}
