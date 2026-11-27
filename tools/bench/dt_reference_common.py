"""Paths, constants, the solver runner, and the model fixture reader shared by the datatype
reference tool's modules."""

import gzip
import hashlib
import json
import os
import re
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
FIXTURE = HERE / ".." / ".." / "crates/axiom-smt/tests" / "fixtures" / "dt"
TABLE = FIXTURE / "dt_rows.tsv"
MODELS_FILE = FIXTURE / "dt_models.jsonl.gz"
SCRIPTS_FILE = FIXTURE / "dt_scripts.tsv.gz"

SEED = 20261013
N_GROUPS = 40
N_PROBLEMS_TARGET = 2000
CVC5_FLAGS = ["--incremental", "--no-type-checking", "--no-interactive", "--produce-models"]
GROUP_SIZE = 54
Z3_FLAGS = ["-in"]
RUN_TIMEOUT = 60
MEM_KB = 16000000
SOLVER_WORKERS = 4


def tool_sha256():
    digest = hashlib.sha256()
    for path in sorted(HERE.glob("dt_reference_*.py")):
        digest.update(path.read_bytes())
    return digest.hexdigest()


def resolve_solver(name, arg, required=True):
    env = "AXIOM_BENCH_CVC5" if name == "cvc5" else "AXIOM_BENCH_Z3"
    path = arg or os.environ.get(env)
    if not path and required:
        raise SystemExit("%s not set and no %s given" % (env, name))
    return path


def _set_ulimit(kb):
    try:
        resource = __import__("resource")
        resource.setrlimit(resource.RLIMIT_AS, (kb * 1024, kb * 1024))
    except Exception:
        pass


def run_solver(solver, flags, stdin_text, timeout=RUN_TIMEOUT):
    if not solver:
        return None, "", "no solver"
    try:
        proc = subprocess.run(
            [solver] + flags, input=stdin_text, text=True,
            stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            timeout=timeout, preexec_fn=lambda: _set_ulimit(MEM_KB))
        return proc.returncode, proc.stdout, proc.stderr
    except subprocess.TimeoutExpired:
        return None, "", "timeout"
    except FileNotFoundError:
        return None, "", "missing binary"


def _run_one(solver, flags, text):
    rc, out, err = run_solver(solver, flags, text)
    if rc is None:
        return "unknown"
    low = out.lower()
    if "unsat" in low:
        return "unsat"
    if "sat" in low:
        return "sat"
    return "unknown"


def _with_logic(prefix, logic):
    return re.sub(r"^\(set-logic [A-Za-z_]+\)", "(set-logic %s)" % logic, prefix, count=1)


def _load_models():
    """The model docs keyed by (row, solver), from the single fixture file."""
    out = {}
    if not MODELS_FILE.exists():
        return out
    with gzip.open(MODELS_FILE, "rt") as fh:
        for line in fh:
            line = line.strip()
            if not line:
                continue
            doc = json.loads(line)
            out[(doc["row"], doc["solver"])] = doc
    return out
