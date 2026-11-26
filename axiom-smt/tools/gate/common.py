"""Shared command execution and cargo test results for the delivery gate."""

from contextlib import contextmanager, nullcontext
from dataclasses import dataclass
import hashlib
import os
from pathlib import Path
import re
import signal
import subprocess
from typing import Iterator


DEFAULT_TIMEOUT = 1500
STOP_GRACE_SECONDS = 2
SIGNALS = (signal.SIGTERM, signal.SIGINT)
ANSI = re.compile(r"\x1b\[[0-?]*[ -/]*[@-~]")
RESULT = re.compile(
    r"^test result: (?:ok|FAILED)\. (\d+) passed; (\d+) failed; (\d+) ignored;",
    re.MULTILINE,
)
FAILURE = re.compile(r"^test (.+?) \.\.\. FAILED\s*$", re.MULTILINE)


class Interrupted(BaseException):
    def __init__(self, signum: int):
        self.signum = signum


@contextmanager
def signal_handlers() -> Iterator[None]:
    def interrupt(signum: int, frame: object) -> None:
        raise Interrupted(signum)

    previous = {signum: signal.signal(signum, interrupt) for signum in SIGNALS}
    try:
        yield
    finally:
        for signum, handler in previous.items():
            signal.signal(signum, handler)


@contextmanager
def restoring() -> Iterator[None]:
    previous = {signum: signal.signal(signum, signal.SIG_IGN) for signum in SIGNALS}
    try:
        yield
    finally:
        for signum, handler in previous.items():
            signal.signal(signum, handler)


def digest(path: Path) -> str:
    with path.open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()


@dataclass(frozen=True)
class TestResults:
    passed: int
    failed: int
    ignored: int
    names: tuple[str, ...]
    suites: int

    @property
    def ran_tests(self) -> bool:
        return self.suites > 0 and self.passed + self.failed > 0


def parse_tests(text: str) -> TestResults:
    clean = ANSI.sub("", text)
    rows = [tuple(map(int, row)) for row in RESULT.findall(clean)]
    totals = tuple(sum(row[index] for row in rows) for index in range(3))
    return TestResults(*totals, tuple(sorted(set(FAILURE.findall(clean)))), len(rows))


def stop_group(process: subprocess.Popen) -> None:
    # Cargo's descendants may still be writing even after cargo itself exits.
    try:
        os.killpg(process.pid, signal.SIGTERM)
    except ProcessLookupError:
        pass
    try:
        process.wait(timeout=STOP_GRACE_SECONDS)
    except subprocess.TimeoutExpired:
        pass
    try:
        os.killpg(process.pid, signal.SIGKILL)
    except ProcessLookupError:
        pass
    process.wait()


def run_command(command: list[str], cwd: Path, log: Path, env: dict[str, str],
                timeout: float = DEFAULT_TIMEOUT, *, stdout: Path | None = None) -> tuple[int, str]:
    log.parent.mkdir(parents=True, exist_ok=True)
    with log.open("w") as output:
        try:
            with (stdout.open("w") if stdout else nullcontext(output)) as destination:
                process = subprocess.Popen(command, cwd=cwd, env=env, stdout=destination,
                                           stderr=output, start_new_session=True)
        except OSError as error:
            output.write(f"{error}\n")
            return 127, str(error)
        try:
            code = process.wait(timeout=timeout)
        except subprocess.TimeoutExpired:
            with restoring():
                stop_group(process)
            output.write(f"\ncommand timed out after {timeout:g} seconds\n")
            code = 124
        except BaseException:
            with restoring():
                stop_group(process)
            raise
    return code, log.read_text(errors="replace")


def command_env(out: Path) -> dict[str, str]:
    return dict(os.environ, CARGO_TARGET_DIR=str(out / "target"),
                PYTHONDONTWRITEBYTECODE="1", CARGO_TERM_COLOR="never", GIT_OPTIONAL_LOCKS="0")


def set_cpus(cpus: str | None) -> None:
    if cpus is None:
        return
    selected: set[int] = set()
    for part in cpus.split(","):
        bounds = part.split("-")
        if len(bounds) == 1:
            selected.add(int(part))
        elif len(bounds) == 2:
            first, last = map(int, bounds)
            if first > last:
                raise ValueError("CPU range is reversed")
            selected.update(range(first, last + 1))
        else:
            raise ValueError("invalid CPU list")
    os.sched_setaffinity(0, selected)
