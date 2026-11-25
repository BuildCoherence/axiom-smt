#!/usr/bin/env python3
"""Qualify the pinned 2026 QF_UF comparator binaries on tiny original files."""

import argparse
import hashlib
import io
import json
import locations
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
import zipfile


HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import run


PACKET = HERE / "comparator-qualification.json"
FIXTURES = HERE / "comparator_fixtures"
KINDS = ("sat", "unsat", "malformed", "sat-model")
ATOM = re.compile(r"[A-Za-z0-9@.!=_-]+\Z")


def digest(payload):
    return hashlib.sha256(payload).hexdigest()


def checked_bytes(path, expected_hash, expected_bytes=None):
    payload = Path(path).read_bytes()
    if digest(payload) != expected_hash or (expected_bytes is not None and len(payload) != expected_bytes):
        raise ValueError(f"pinned file differs: {path}")
    return payload


def archive_member(name, archive, expected):
    if name == "yices2":
        with zipfile.ZipFile(archive) as source:
            if set(source.namelist()) != {"LICENSE.txt", "yices_smt2", "yices2_parallel.py"}:
                raise ValueError("Yices2 archive member set differs")
            if digest(source.read("LICENSE.txt")) != "8ceb4b9ee5adedde47b31e975c1d90c73ad27b6b165a1dcd80c7c545eb65b903":
                raise ValueError("Yices2 license differs")
            return source.read(expected["archive_member"])
    with tarfile.open(archive, "r:bz2") as source:
        members = source.getmembers()
        if len(members) != 1 or members[0].name != "opensmt" or not members[0].isfile():
            raise ValueError("OpenSMT archive member set differs")
        return source.extractfile(members[0]).read()


def verify_source_license(name, payload, expected):
    with tarfile.open(fileobj=io.BytesIO(payload), mode="r:gz") as source:
        members = [item for item in source.getmembers() if item.name.count("/") == 1 and
                   item.name.rsplit("/", 1)[1] in ("LICENSE", "LICENSE.txt")]
        if len(members) != 1 or not members[0].isfile() or \
                digest(source.extractfile(members[0]).read()) != expected["license_file_sha256"]:
            raise ValueError(f"source license differs: {name}")


def static_elf(binary):
    readelf = shutil.which("readelf")
    if not readelf:
        raise RuntimeError("readelf unavailable")
    program = subprocess.run([readelf, "-l", str(binary)], capture_output=True, text=True, check=True)
    dynamic = subprocess.run([readelf, "-d", str(binary)], capture_output=True, text=True, check=True)
    if "INTERP" in program.stdout or "There is no dynamic section in this file." not in dynamic.stdout:
        raise ValueError(f"dynamic dependency closure changed: {binary}")
    return {"reader": str(Path(readelf).resolve()),
            "reader_sha256": digest(Path(readelf).resolve().read_bytes()),
            "elf_interpreter": None, "dynamic_dependencies": [],
            "readelf_dynamic": dynamic.stdout.strip()}


def verify_submission(name, path, expected):
    payload = json.loads(checked_bytes(path, expected["submission_sha256"]))
    if (payload["archive"]["url"] != expected["archive_url"] or
            payload["archive"]["h"]["sha256"] != expected["archive_sha256"] or
            payload.get("final") is not True):
        raise ValueError(f"official submission identity differs: {name}")
    entries = [entry for entry in payload["participations"]
               if "SingleQuery" in entry["tracks"] and "QF_UF" in entry["logics"]]
    if len(entries) != 1 or (entries[0].get("command", payload.get("command")) !=
                              ["./" + expected["archive_member"]]):
        raise ValueError(f"official QF_UF invocation differs: {name}")


def extract_binaries(packet, files, root):
    bin_dir = root / "bin"
    bin_dir.mkdir(mode=0o700)
    binaries = {}
    closure = {}
    for name, expected in packet["comparators"].items():
        verify_submission(name, files[name]["submission"], expected)
        source_payload = checked_bytes(files[name]["source"], expected["source_archive_sha256"])
        verify_source_license(name, source_payload, expected)
        checked_bytes(files[name]["archive"], expected["archive_sha256"], expected["archive_bytes"])
        payload = archive_member(name, files[name]["archive"], expected)
        if len(payload) != expected["executable_bytes"] or digest(payload) != expected["executable_sha256"]:
            raise ValueError(f"executable differs: {name}")
        target = bin_dir / name
        target.write_bytes(payload)
        target.chmod(0o700)
        binaries[name] = target
        closure[name] = static_elf(target)
    return binaries, closure


def response_body(job_dir):
    raw = (job_dir / "tool.output").read_bytes()
    if run.OUTPUT_SEPARATOR not in raw:
        raise ValueError("missing tool output separator")
    return raw.split(run.OUTPUT_SEPARATOR, 1)[1].decode("utf-8", "replace")


def parse_tiny_sexpr(payload):
    tokens = re.findall(r"\(|\)|[^\s()]+", payload)
    stack = []
    root = None
    for token in tokens:
        if token == "(":
            node = []
            if stack:
                stack[-1].append(node)
            elif root is None:
                root = node
            else:
                raise ValueError("multiple model expressions")
            stack.append(node)
        elif token == ")":
            if not stack:
                raise ValueError("unmatched model close")
            stack.pop()
        elif stack and ATOM.fullmatch(token):
            stack[-1].append(token)
        else:
            raise ValueError("invalid model atom")
    if stack or root is None:
        raise ValueError("incomplete model expression")
    return root


def validates_tiny_sat_model(body):
    status, separator, model = body.strip().partition("\n")
    if status != "sat" or not separator:
        return False
    try:
        definitions = parse_tiny_sexpr(model)
    except ValueError:
        return False
    if (not isinstance(definitions, list) or len(definitions) != 3 or
            any(not isinstance(item, list) or len(item) != 5 or item[0] != "define-fun"
                for item in definitions)):
        return False
    by_name = {item[1]: item for item in definitions}
    if set(by_name) != {"a", "f", "p"}:
        return False
    a, f, p = (by_name[name] for name in ("a", "f", "p"))
    a_value = a[4]
    if (a[2:4] != [[], "U"] or p[2:] != [[], "Bool", "true"] or
            not isinstance(a_value, list) or len(a_value) != 3 or
            a_value[0] != "as" or a_value[2] != "U" or
            not isinstance(a_value[1], str) or
            not re.fullmatch(r"@[A-Za-z0-9_]+", a_value[1]) or
            not isinstance(f[2], list) or len(f[2]) != 1 or f[3] != "U" or
            not isinstance(f[2][0], list) or len(f[2][0]) != 2 or f[2][0][1] != "U"):
        return False
    parameter = f[2][0][0]
    function = f[4]
    return function == a_value or (
        isinstance(function, list) and len(function) == 4 and function[0] == "ite" and
        function[1] == ["=", a_value, parameter] and function[2] == a_value and
        isinstance(function[3], list) and len(function[3]) == 3 and
        function[3][0] == "as" and function[3][2] == "U" and
        isinstance(function[3][1], str) and
        re.fullmatch(r"@[A-Za-z0-9_]+", function[3][1]) is not None)


def accepted(kind, result, body):
    outcome = result["outcome"]
    supervisor = result.get("supervisor", {})
    cleanup = supervisor.get("cgroup_after_cleanup", {})
    accounting = all(row["available"] for row in outcome.get("metrics", {}).values())
    envelope = (not supervisor.get("cleanup_failed") and not supervisor.get("supervisor_deadline_hit")
                and not supervisor.get("cleanup_intervened") and not supervisor.get("interrupted")
                and not supervisor.get("supervisor_error") and supervisor.get("owned_cgroup")
                and supervisor.get("runner_returncode") == 0
                and cleanup.get("populated") is False and cleanup.get("pids") == []
                and outcome.get("accounting_valid") is True and
                outcome.get("tool_output_header_valid") is True and accounting)
    if kind in ("sat", "unsat"):
        logical = kind
        return (envelope and outcome.get("valid_completed_run") is True and
                outcome.get("logical_result") == logical and body.strip() == logical)
    if kind == "sat-model":
        return (envelope and outcome.get("valid_completed_run") is False and
                outcome.get("execution_status") == "protocol_error" and
                validates_tiny_sat_model(body))
    return (envelope and outcome.get("valid_completed_run") is False and
            outcome.get("logical_result") is None and outcome.get("execution_status") == "protocol_error" and
            "(error" in body)


def run_probe(name, kind, binary, root, limits):
    run_id = f"{name}-{kind}"
    cwd = root / "work" / run_id
    cwd.mkdir(mode=0o700, parents=True)
    request = {"run_id": run_id, "probe_label": "malformed" if kind == "malformed" else "nominal",
               "argv": [str(binary), str((FIXTURES / f"{kind}.smt2").resolve())],
               "cwd": str(cwd), "output_dir": str(root / "runs"),
               "env": {"HOME": str(cwd), "LANG": "C", "LC_ALL": "C", "TMPDIR": str(cwd)},
               **limits}
    result = run.run_job(request)
    job_dir = root / "runs" / run_id
    body = response_body(job_dir) if (job_dir / "tool.output").exists() else None
    summarized = {key: value for key, value in result.items()
                  if key not in ("runner_env", "preflight")}
    return {"request": request, "result": summarized, "solver_output": body,
            "runner_stdout": (job_dir / "runner.stdout").read_text(errors="replace") if
            (job_dir / "runner.stdout").exists() else None,
            "runner_stderr": (job_dir / "runner.stderr").read_text(errors="replace") if
            (job_dir / "runner.stderr").exists() else None,
            "accepted": bool(accepted(kind, result, body)) if body is not None else False}


def execute(args):
    packet = locations.resolve_paths(json.loads(PACKET.read_text()))
    for kind, expected in packet["fixtures"].items():
        checked_bytes(FIXTURES / f"{kind}.smt2", expected)
    root = args.root.resolve()
    root.mkdir(mode=0o700)
    if any(root.iterdir()):
        raise ValueError("qualification root must be empty")
    files = {
        "yices2": {"archive": args.yices_archive, "source": args.yices_source,
                   "submission": args.yices_submission},
        "opensmt": {"archive": args.opensmt_archive, "source": args.opensmt_source,
                    "submission": args.opensmt_submission},
    }
    binaries, closure = extract_binaries(packet, files, root)
    observations = {}
    for name in packet["comparators"]:
        observations[name] = {}
        for kind in KINDS:
            observed = run_probe(name, kind, binaries[name], root, packet["adapter"]["limits"])
            observations[name][kind] = observed
            if observed["result"].get("supervisor", {}).get("cleanup_failed"):
                break
    execution = {"schema": "axiom-qf-uf-comparator-qualification-execution-v1",
                 "packet_sha256": digest(PACKET.read_bytes()),
                 "adapter_sha256": digest(Path(__file__).read_bytes()),
                 "bench_run_sha256": digest((HERE.parent / "run.py").read_bytes()),
                 "bench_shim_sha256": digest((HERE.parent / "exec_solver.py").read_bytes()),
                 "root": str(root), "closure": closure, "observations": observations,
                 "all_accepted": all(len(rows) == len(KINDS) and all(r["accepted"] for r in rows.values())
                                     for rows in observations.values())}
    args.output.write_text(json.dumps(execution, indent=2, sort_keys=True) + "\n")
    return 0 if execution["all_accepted"] else 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("yices", "opensmt"):
        for kind in ("archive", "source", "submission"):
            parser.add_argument(f"--{name}-{kind}", type=Path, required=True)
    parser.add_argument("--root", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    return execute(parser.parse_args())


if __name__ == "__main__":
    sys.exit(main())
