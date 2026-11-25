#!/usr/bin/env python3
"""Produce and independently check one exact-original QF_UF SAT model."""

import argparse
import base64
import hashlib
import json
import os
from pathlib import Path
import re
import selectors
import shutil
import subprocess
import sys
import time
from types import SimpleNamespace

HERE = Path(__file__).resolve().parent
CHECKPOINT = HERE.parent / "checkpoint"
IN_WORKER = len(sys.argv) > 1 and sys.argv[1] in ("_produce", "_check")
if not IN_WORKER:
    sys.path.insert(0, str(CHECKPOINT))
    import proof_scratch_limit as scratch
    import proof_supervision as supervision

TOOLCHAIN = HERE / "model-validator-toolchain.json"
DOLMEN_SOURCE = {
    "url": ("https://github.com/SMT-COMP/dolmen/archive/"
            "871b9de26643052dfcfa5b47ee23785f0b983219.tar.gz"),
    "revision": "871b9de26643052dfcfa5b47ee23785f0b983219",
    "sha256": "b6aff32797ec0809cdd7e5acd0923da68aae50dbec730dc0f70fce7646981214",
}
DOLMEN_IDENTITY = {
    "schema": "axiom-smt-tool-source-v1",
    "name": "dolmen",
    "version": "0.8.1",
    "source": DOLMEN_SOURCE,
}
# SMT-COMP's model validation (github.com/SMT-COMP/smt-comp.github.io at
# cd15cbedd4ef312d615448100797a80e922cf575): smtcomp/defs.py pins Dolmen 871b9de and these flags with the
# model on stdin; smtcomp/model_validation.py check_locally (lines 55-57) maps exit 0 to a valid model with
# stderr ignored, exit 2 to a validator timeout, and any other exit by the final stderr line: E:bad-model is
# an unsatisfying model, every other report a parsing error. Its check_result_locally (lines 97-103) adds
# --force-smtlib2-logic=ALL only when re-validating a cached E:forbidden-array-sort result, so QF_UF never takes it.
OFFICIAL_FLAGS = ["--time=1h", "--size=40G", "--strict=false", "--check-model=true",
                  "--report-style=minimal", "--warn=-all"]
OFFICIAL_TIMEOUT_EXIT = 2
OFFICIAL_INVALID_REPORT = "E:bad-model"
# Callers that hold the model in a file pass it with -r; Dolmen's exit and output match the stdin form.
DOLMEN_PROTOCOL = [*OFFICIAL_FLAGS, "-r", "{response}", "{original}"]
EXPECTED_TOOLCHAIN = {
    "schema": "axiom-qf-uf-dolmen-toolchain-v3",
    "source": DOLMEN_SOURCE,
    "executable": "dolmen",
    "identity_file": "share/axiom-smt-verification/dolmen-source.json",
    "version": {"argv": ["--version"], "exit": 0, "stdout": "0.8.1\n", "stderr": ""},
    "protocol": {"argv": DOLMEN_PROTOCOL, "stdin_argv": [*OFFICIAL_FLAGS, "{original}"],
                 "valid_exit": 0, "invalid_exit": 6, "timeout_exit": OFFICIAL_TIMEOUT_EXIT,
                 "invalid_report": OFFICIAL_INVALID_REPORT},
}
SOURCE_CAP = 16_000_000
MODEL_CAP = 4_000_000_000
RAW_CAP = 1_000_000
CHECKER_CAP = 4_000_000
CHECKER_RAW_CAP = 1_000_000
TOKEN_CAP = 1_000_000
SCRATCH_BYTES = (scratch.max_scratch_bytes(supervision.METADATA_CEILING_BYTES) -
                 scratch.PROOF_MOUNT_BYTES) if not IN_WORKER else None
SCRATCH_INODES = 8192
LIMITS = supervision.Limits() if not IN_WORKER else SimpleNamespace(wall_seconds=1200)
ENV = supervision.PROOF_PACKET_ENV if not IN_WORKER else None


class Unsupported(ValueError):
    pass


def digest(path):
    sha = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            sha.update(block)
    return sha.hexdigest()


def pin(path, expected_bytes, expected_sha):
    path = Path(path)
    if (not path.is_absolute() or path.is_symlink() or not path.is_file() or
            path.stat().st_size != expected_bytes or digest(path) != expected_sha):
        raise ValueError(f"pinned file differs: {path}")
    return path


def toolchain():
    try:
        data = json.loads(TOOLCHAIN.read_bytes())
    except (OSError, json.JSONDecodeError):
        raise ValueError(f"Dolmen manifest unavailable: {TOOLCHAIN}") from None
    if data != EXPECTED_TOOLCHAIN:
        raise ValueError(f"Dolmen manifest differs: {TOOLCHAIN}")
    logical = data["executable"]
    found = shutil.which(logical)
    if found is None:
        raise ValueError(f"Dolmen executable unavailable: {logical}")
    try:
        executable = Path(found).resolve(strict=True)
    except OSError:
        raise ValueError(f"Dolmen executable unavailable: {found}") from None
    if (executable.name != logical or executable.parent.name != "bin" or
            not executable.is_file() or not os.access(executable, os.X_OK)):
        raise ValueError(f"Dolmen executable path differs: {executable}")
    package_root = executable.parent.parent
    identity_path = package_root / data["identity_file"]
    try:
        identity_path = identity_path.resolve(strict=True)
        identity = json.loads(identity_path.read_bytes())
    except (OSError, json.JSONDecodeError):
        raise ValueError(f"Dolmen source identity unavailable: {identity_path}") from None
    if package_root not in identity_path.parents or identity != DOLMEN_IDENTITY:
        raise ValueError(f"Dolmen source identity differs: {identity_path}")
    environment = {key: value for key, value in os.environ.items()
                   if not key.startswith("LD_")}
    expected = data["version"]
    try:
        version = subprocess.run([str(executable), *expected["argv"]],
                                 stdin=subprocess.DEVNULL, capture_output=True,
                                 env=environment, timeout=10, check=False)
    except (OSError, subprocess.SubprocessError):
        raise ValueError(f"Dolmen version probe failed: {executable}") from None
    if (version.returncode != expected["exit"] or
            version.stdout != expected["stdout"].encode() or
            version.stderr != expected["stderr"].encode()):
        raise ValueError(f"Dolmen version differs: {executable}")
    actual = {
        "binary": {"path": str(executable), "bytes": executable.stat().st_size,
                   "sha256": digest(executable)},
        "source_identity": {"path": str(identity_path), "bytes": identity_path.stat().st_size,
                            "sha256": digest(identity_path)},
        "version_stdout": version.stdout.decode(),
    }
    return data, actual


def _symbol(token):
    return token[1:-1] if token.startswith(b"|") and token.endswith(b"|") else token


def _tokens(path, cap, visit):
    path = Path(path)
    if not path.is_file() or path.stat().st_size > cap:
        raise ValueError("SMT-LIB artifact byte cap")
    depth = 0
    state = "normal"
    atom = bytearray()
    string_end = False

    def flush():
        if atom:
            visit("atom", depth, bytes(atom))
            atom.clear()

    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            for char in block:
                if state == "comment":
                    if char == 10:
                        state = "normal"
                    continue
                if state == "bar":
                    if len(atom) >= TOKEN_CAP:
                        raise Unsupported("quoted symbol exceeds token cap")
                    atom.append(char)
                    if char == 124:
                        state = "normal"
                    continue
                if state == "string":
                    if string_end:
                        if char == 34:
                            string_end = False
                            continue
                        state = "normal"
                        string_end = False
                    elif char == 34:
                        string_end = True
                        continue
                    else:
                        continue
                if char in (9, 10, 13, 32):
                    flush()
                elif char == 59:
                    flush()
                    state = "comment"
                elif char == 40:
                    flush()
                    visit("open", depth, None)
                    depth += 1
                elif char == 41:
                    flush()
                    if depth == 0:
                        raise Unsupported("unmatched close parenthesis")
                    visit("close", depth, None)
                    depth -= 1
                elif char == 124 and not atom:
                    state = "bar"
                    atom.append(char)
                elif char == 34 and not atom:
                    state = "string"
                    string_end = False
                else:
                    if len(atom) >= TOKEN_CAP:
                        raise Unsupported("atom exceeds token cap")
                    atom.append(char)
    if state == "string" and string_end:
        state = "normal"
    if state not in ("normal", "comment") or depth:
        raise Unsupported("incomplete SMT-LIB artifact")
    flush()


def declared_symbols(original):
    declared = set()
    current = []
    checks = exits = 0
    after_exit = False

    def visit(kind, depth, value):
        nonlocal checks, exits, after_exit
        if kind == "open" and depth == 0:
            if after_exit:
                raise Unsupported("command after exit")
            current.clear()
        elif kind == "atom" and depth == 1 and len(current) < 2:
            current.append(_symbol(value))
        elif kind == "close" and depth == 1:
            if not current:
                raise Unsupported("empty source command")
            head = current[0]
            if head in (b"declare-fun", b"declare-const"):
                if len(current) != 2 or current[1] in declared:
                    raise Unsupported("unrecognized declaration")
                declared.add(current[1])
            elif head == b"check-sat":
                checks += 1
            elif head == b"exit":
                exits += 1
                after_exit = True
            elif head in (b"push", b"pop", b"reset", b"reset-assertions",
                          b"check-sat-assuming"):
                raise Unsupported("source scope or check form outside single-query profile")
        elif kind == "atom" and depth == 0:
            raise Unsupported("bare source atom")

    _tokens(original, SOURCE_CAP, visit)
    if checks != 1 or exits != 1:
        raise Unsupported("source lacks one check and terminal exit")
    return declared


def model_definitions(response):
    definitions = set()
    current = []
    status = None
    opened = closed = False

    def visit(kind, depth, value):
        nonlocal status, opened, closed
        if kind == "atom" and depth == 0:
            if status is not None or value != b"sat":
                raise Unsupported("model response is not exactly SAT")
            status = value
        elif kind == "open" and depth == 0:
            if status != b"sat" or opened:
                raise Unsupported("response needs one model list")
            opened = True
        elif kind == "open" and depth == 1:
            if closed:
                raise Unsupported("definition after model")
            current.clear()
        elif kind == "atom" and depth == 2 and len(current) < 2:
            current.append(_symbol(value))
        elif kind == "close" and depth == 2:
            if len(current) != 2 or current[0] != b"define-fun" or current[1] in definitions:
                raise Unsupported("model has invalid or duplicate definition")
            definitions.add(current[1])
        elif kind == "close" and depth == 1:
            closed = True
        elif kind == "atom" and depth <= 1:
            raise Unsupported("unexpected response atom")

    _tokens(response, MODEL_CAP, visit)
    if status != b"sat" or not opened or not closed:
        raise Unsupported("incomplete model response")
    return definitions


def model_request(original):
    raw = Path(original).read_bytes()
    if (raw.count(b"(check-sat)") != 1 or raw.count(b"(exit)") != 1 or
            raw.rfind(b"(check-sat)") > raw.rfind(b"(exit)") or
            raw[raw.rfind(b"(exit)") + len(b"(exit)"):].strip()):
        raise Unsupported("source cannot receive a model request without rewriting a command")
    return b"(set-option :produce-models true)\n" + raw.replace(
        b"(exit)", b"(get-model)\n(exit)")


def produce(original, candidate, output, size, sha):
    pin(original, size, sha)
    declared_symbols(original)
    payload = model_request(original)
    with Path(output).open("wb", buffering=0) as artifact:
        child = subprocess.run([str(candidate)], input=payload, stdout=artifact,
                               stderr=sys.stderr, timeout=LIMITS.wall_seconds)
        artifact.flush()
        os.fsync(artifact.fileno())
    if child.returncode:
        raise RuntimeError(f"Axiom model producer exit {child.returncode}")
    with Path(output).open("rb") as artifact:
        status = artifact.readline(16)
    if status not in (b"sat\n", b"unsat\n", b"unknown\n"):
        raise Unsupported("model producer emitted no single logical status")
    print(status.decode().strip(), flush=True)


def _bounded_checker(argv, wall_seconds, raw_cap, stdin_path):
    streams = {"stdout": bytearray(), "stderr": bytearray()}
    result = {"exit": None, "signal": None, "timeout": False, "over_cap": False,
              "launch_error": None}
    selector = selectors.DefaultSelector()
    child = None
    try:
        with open(stdin_path, "rb") as stdin:
            child = subprocess.Popen(argv, stdin=stdin,
                                     stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        for name, pipe in (("stdout", child.stdout), ("stderr", child.stderr)):
            os.set_blocking(pipe.fileno(), False)
            selector.register(pipe, selectors.EVENT_READ, name)
        deadline = time.monotonic() + wall_seconds
        while selector.get_map():
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                result["timeout"] = True
                child.kill()
                break
            for key, _ in selector.select(min(remaining, 0.05)):
                chunk = os.read(key.fileobj.fileno(), 65536)
                if not chunk:
                    selector.unregister(key.fileobj)
                    continue
                if sum(map(len, streams.values())) + len(chunk) > raw_cap:
                    result["over_cap"] = True
                    child.kill()
                    break
                streams[key.data].extend(chunk)
            if result["over_cap"]:
                break
        child.wait(timeout=10)
        if child.returncode < 0:
            result["signal"] = -child.returncode
        else:
            result["exit"] = child.returncode
    except (OSError, subprocess.SubprocessError) as exc:
        result["launch_error"] = f"{type(exc).__name__}:{exc}"[:500]
        if child is not None and child.poll() is None:
            child.kill()
            child.wait(timeout=10)
    finally:
        selector.close()
        if child is not None:
            child.stdout.close()
            child.stderr.close()
    result.update({key + "_base64": base64.b64encode(value).decode()
                   for key, value in streams.items()})
    return result


def check(dolmen, original, model):
    deadline = time.monotonic() + LIMITS.wall_seconds - 10
    precheck = {"state": "passed", "reason": "exact model inventory",
                "missing": [], "extra": []}
    try:
        names = declared_symbols(original)
    except Unsupported as exc:
        precheck.update(state="unsupported", reason=f"source: {exc}")
    else:
        try:
            definitions = model_definitions(model)
        except (Unsupported, ValueError) as exc:
            precheck.update(state="unknown", reason=f"model response: {exc}")
        else:
            if definitions != names:
                missing = names - definitions
                extra = definitions - names
                reason = ("partial model: missing declared definitions" if not extra else
                          "malformed model: unexpected definitions" if not missing else
                          "malformed model: missing and unexpected definitions")
                precheck.update(state="unknown", reason=reason,
                    missing=[name.decode("utf-8", "replace")
                             for name in sorted(missing)[:20]],
                    extra=[name.decode("utf-8", "replace")
                           for name in sorted(extra)[:20]])
    result = None
    remaining = deadline - time.monotonic()
    if precheck["state"] == "passed" and remaining <= 0:
        precheck.update(state="unknown", reason="model precheck exhausted wall limit")
    if precheck["state"] == "passed":
        argv = [dolmen, *OFFICIAL_FLAGS, original]
        result = _bounded_checker(argv, remaining, CHECKER_RAW_CAP, model)
    print(json.dumps({"precheck": precheck, "dolmen": result}, sort_keys=True), flush=True)


def _input(item, destination):
    return scratch.ReadOnlyInput(Path(item["path"]), Path(destination),
                                 item["bytes"], item["sha256"])


def _item(path):
    status = supervision.fingerprint(path)
    return {"path": str(path), "bytes": status["bytes"], "sha256": status["sha256"]}


def _stage(root, stage, tool, inputs, binding=None):
    return scratch.argv_for_stage(stage, tool_argv=tool,
        readonly_inputs=[_input(item, target) for item, target in inputs],
        setup_marker=root / f"{stage}.setup.json", job_root=root,
        scratch_bytes=SCRATCH_BYTES, inode_limit=SCRATCH_INODES,
        metadata_ceiling_bytes=supervision.METADATA_CEILING_BYTES,
        writable_proof=binding)


def _clean(root, label, record, identity):
    audit = supervision.audit(root / f"{label}.record",
                              supervision.LEDGER_ROOT / f"{identity}.json")
    cleanup = record.get("cleanup", {})
    state = cleanup.get("state", {})
    if (not audit["valid"] or record.get("failure_category") is not None or
            cleanup.get("failed") or state.get("populated") is not False or state.get("pids") or
            record.get("worker_error") is not None or record.get("tree_error") is not None):
        raise RuntimeError(f"{label} owned scope or record is unclean: {audit['failures']}")
    return audit


def _stage_evidence(root, label, record, identity):
    audit = _clean(root, label, record, identity)
    return {"audit": audit,
            "record": _item(root / f"{label}.record"),
            "stdout": _item(root / f"{label}.stdout"),
            "stderr": _item(root / f"{label}.stderr"),
            "started_monotonic": record["started_monotonic"],
            "finished_monotonic": record["finished_monotonic"],
            "accounting": record["tool"]}


def _raw(root, label, cap):
    out = root / f"{label}.stdout"
    err = root / f"{label}.stderr"
    if out.stat().st_size > cap or err.stat().st_size > cap:
        raise ValueError(f"{label} output cap")
    return out.read_bytes(), err.read_bytes()


def _checker_state(result, stdout, stderr):
    if result["timeout"] or result["over_cap"]:
        return "unknown", "Dolmen resource limit"
    if result["launch_error"] or result["signal"] is not None or type(result["exit"]) is not int:
        return "harness_failure", "Dolmen signal or missing exit"
    code = result["exit"]
    if code == 0:
        return "valid", "Dolmen exit 0"
    if code == OFFICIAL_TIMEOUT_EXIT:
        return "unknown", "validator timeout"
    lines = stderr.decode("utf-8", "replace").strip().splitlines()
    report = lines[-1].strip() if lines else ""
    if report == OFFICIAL_INVALID_REPORT:
        return "invalid", f"Dolmen {OFFICIAL_INVALID_REPORT}"
    return "unknown", f"model parsing error: {report or f'exit {code} without a report'}"


def _producer_state(stdout, stderr):
    if stderr:
        return "harness_failure", "model producer emitted stderr"
    if stdout == b"sat\n":
        return None, None
    if stdout == b"unsat\n":
        return "invalid", "validation-run UNSAT contradicts timed SAT"
    if stdout == b"unknown\n":
        return "unknown", "validation-run solver returned UNKNOWN"
    return "harness_failure", "model producer response is not a clean logical status"


def execute(identity, original, original_sha, candidate, candidate_sha):
    if not supervision.IDENTITY.fullmatch(identity):
        raise ValueError("unsafe validation identity")
    from full_protocol import required_root
    root = required_root("AXIOM_SMT_STATE") / "jobs/model-validation" / identity
    manifest, actual = toolchain()
    source = _item(original)
    if source["bytes"] > SOURCE_CAP or source["sha256"] != original_sha:
        raise ValueError("exact original pin differs")
    binary = _item(candidate)
    if binary["sha256"] != candidate_sha:
        raise ValueError("candidate binary pin differs")
    adapter = _item(Path(__file__).resolve())
    supervision.preflight(root, LIMITS)
    reservation = supervision.reserve(identity, root, LIMITS)
    deadline = reservation.created_monotonic + LIMITS.total_seconds
    report = {"schema": "axiom-qf-uf-model-validation-v1", "identity": identity,
              "state": "harness_failure", "reason": "unstarted", "original": source,
              "candidate": binary, "adapter": adapter, "toolchain_sha256": digest(TOOLCHAIN),
              "toolchain": {"manifest": manifest, "actual": actual},
              "model": None, "stages": {}}
    try:
        root.mkdir(mode=0o700)
        (root / "work").mkdir(mode=0o700)
        supervision.sync_dir(root.parent)
        local = root / "original.smt2"
        supervision.stage_original(reservation, original, local,
                                   source["bytes"], source["sha256"])
        model_request(local)
        binding = supervision.predeclare_writable_proof(reservation, MODEL_CAP + 1)
        producer = [sys.executable, "/tmp/model_validation.py", "_produce",
                    "/tmp/candidate-solver", "/tmp/original.smt2",
                    str(scratch.PROOF_DESTINATION), str(source["bytes"]), source["sha256"]]
        argv = _stage(root, "producer", producer,
            [(adapter, "/tmp/model_validation.py"), (binary, "/tmp/candidate-solver"),
             (_item(local), "/tmp/original.smt2")], binding)
        record = supervision.execute_tool(reservation, "producer", argv, ENV,
            root / "work", LIMITS, output_cap=RAW_CAP, deadline=deadline)
        report["stages"]["producer"] = _stage_evidence(root, "producer", record, identity)
        producer_out, producer_err = _raw(root, "producer", RAW_CAP)
        producer_state, producer_reason = _producer_state(producer_out, producer_err)
        if producer_state is not None:
            report.update(state=producer_state, reason=producer_reason)
            return report
        model = root / "producer.proof"
        model_pin = _item(model)
        report["model"] = model_pin
        if not 0 < model_pin["bytes"] <= MODEL_CAP or model_pin["bytes"] > supervision.proof_room(reservation):
            raise ValueError("missing or oversized model artifact")
        checker = [sys.executable, "/tmp/model_validation.py", "_check",
                   "/tmp/dolmen", "/tmp/original.smt2", "/tmp/model.rsmt2"]
        argv = _stage(root, "checker", checker,
            [(_item(local), "/tmp/original.smt2"),
             (model_pin, "/tmp/model.rsmt2"),
             (actual["binary"], "/tmp/dolmen"),
             (adapter, "/tmp/model_validation.py")])
        record = supervision.execute_tool(reservation, "checker", argv, ENV,
            root / "work", LIMITS, output_cap=CHECKER_CAP, deadline=deadline)
        report["stages"]["checker"] = _stage_evidence(root, "checker", record, identity)
        if (report["stages"]["producer"]["finished_monotonic"] >
                report["stages"]["checker"]["started_monotonic"]):
            raise ValueError("checker overlapped model producer")
        out, err = _raw(root, "checker", CHECKER_CAP)
        if err:
            raise ValueError("checker wrapper emitted stderr")
        wrapper = json.loads(out)
        if set(wrapper) != {"precheck", "dolmen"}:
            raise ValueError("checker wrapper record malformed")
        precheck = wrapper["precheck"]
        if (type(precheck) is not dict or
                set(precheck) != {"state", "reason", "missing", "extra"} or
                precheck["state"] not in ("passed", "unknown", "unsupported") or
                type(precheck["reason"]) is not str or
                type(precheck["missing"]) is not list or
                type(precheck["extra"]) is not list):
            raise ValueError("checker precheck record malformed")
        report["precheck"] = precheck
        result = wrapper["dolmen"]
        if precheck["state"] != "passed":
            if result is not None:
                raise ValueError("Dolmen ran after failed precheck")
            report.update(state=precheck["state"], reason=precheck["reason"])
        else:
            if (type(result) is not dict or
                    set(result) != {"exit", "signal", "timeout", "over_cap", "launch_error",
                                    "stdout_base64", "stderr_base64"}):
                raise ValueError("checker Dolmen record malformed")
            dolmen_out = base64.b64decode(result["stdout_base64"], validate=True)
            dolmen_err = base64.b64decode(result["stderr_base64"], validate=True)
            if len(dolmen_out) + len(dolmen_err) > CHECKER_RAW_CAP:
                raise ValueError("Dolmen raw output cap exceeded")
            report["dolmen"] = {"exit": result["exit"], "signal": result["signal"],
                "timeout": result["timeout"], "over_cap": result["over_cap"],
                "stdout_bytes": len(dolmen_out), "stderr_bytes": len(dolmen_err),
                "stdout_sha256": hashlib.sha256(dolmen_out).hexdigest(),
                "stderr_sha256": hashlib.sha256(dolmen_err).hexdigest()}
            report["state"], report["reason"] = _checker_state(result, dolmen_out, dolmen_err)
        if (_item(model) != model_pin or _item(original) != source or
                _item(candidate) != binary or _item(Path(__file__).resolve()) != adapter):
            raise ValueError("source, model, candidate or adapter changed after check")
        if (digest(TOOLCHAIN) != report["toolchain_sha256"] or
                toolchain() != (manifest, actual)):
            raise ValueError("Dolmen closure changed after check")
        if report["state"] == "valid" and time.monotonic() > deadline:
            raise TimeoutError("model validation outer deadline")
    except Unsupported as exc:
        report.update(state="unsupported", reason=str(exc)[:1000])
    except Exception as exc:
        report.update(state="harness_failure", reason=f"{type(exc).__name__}:{exc}"[:1000])
    finally:
        report["finished_monotonic"] = time.monotonic()
        supervision.durable_json(root.parent / f"{identity}.model-validation.json", report)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("preflight", "execute", "_produce", "_check"))
    parser.add_argument("arguments", nargs="*")
    parser.add_argument("--identity")
    parser.add_argument("--original", type=Path)
    parser.add_argument("--original-sha256")
    parser.add_argument("--candidate", type=Path)
    parser.add_argument("--candidate-sha256")
    args = parser.parse_args()
    if args.action == "_produce":
        if len(args.arguments) != 5:
            parser.error("_produce needs candidate, original, output, bytes, SHA")
        candidate, original, output, size, sha = args.arguments
        produce(original, candidate, output, int(size), sha)
        return
    if args.action == "_check":
        if len(args.arguments) != 3:
            parser.error("_check needs Dolmen, original and model")
        check(*args.arguments)
        return
    if args.arguments or not all((args.identity, args.original, args.original_sha256,
                                  args.candidate, args.candidate_sha256)):
        parser.error("identity, original and candidate pins are required")
    if args.action == "preflight":
        manifest, actual = toolchain()
        pin(args.original, args.original.stat().st_size, args.original_sha256)
        pin(args.candidate, args.candidate.stat().st_size, args.candidate_sha256)
        declared_symbols(args.original)
        model_request(args.original)
        result = {"toolchain": {"manifest": manifest, "actual": actual},
                  "toolchain_sha256": digest(TOOLCHAIN)}
    else:
        result = execute(args.identity, args.original, args.original_sha256,
                         args.candidate, args.candidate_sha256)
    print(json.dumps(result, sort_keys=True))
    if args.action == "execute" and result["state"] != "valid":
        raise SystemExit(1)


if __name__ == "__main__":
    main()
