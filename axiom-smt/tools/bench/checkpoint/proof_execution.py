#!/usr/bin/env python3
"""Run and independently audit the frozen synthetic CPC/Ethos attempt."""

import argparse
import hashlib
import json
import mmap
import os
from pathlib import Path
import locations
import re
import stat
import sys
import time

import proof_adjudication as gate
import proof_scratch_limit as scratch
import proof_supervision as supervision


GATE_SHA256 = "8d4f1be244cdb4a7de9a131ba83601b231349a1627820c615ae1331e417d7abb"
SYNTHETIC_IDENTITY = "checkpoint-028-cpc-ethos-synthetic-v1"
SCRATCH_BYTES = 896 * 1024**2
SCRATCH_INODES = 8192
REPORT_SUFFIX = ".audit.json"
REPORT_BYTES = 64 * 1024
SELECTION_PATH = Path(__file__).resolve().parent / "selection.json"
SELECTION_SHA256 = "5d36b3cfcd0cea0f080eddd4844ea0d886bface91136c14f62f930005aa613b2"
SELECTION_BYTES = 452250
REFERENCE_ROOT = locations.path("${AXIOM_SMT_STATE}/jobs/qf-uf-checkpoint-reference-v1")
TIMEOUT_ROWS = {
    "checkpoint-028-r1-cvc5": ("results-continuation", 12981,
        "9f27b990ad9df2b6a76581bd83dd855d469ef8b12fb91d6f948634e698db168d"),
    "checkpoint-028-r1-z3": ("results-continuation", 12872,
        "c734cdba66595f5953ccee4dfb8828443969a3972f4c0a9b4c3886e23f099765"),
    "checkpoint-028-r2-cvc5": ("results-continuation-3", 12985,
        "966e0b16f9218eacbc547fa38a60c49c991e49133e5336d8979fedd9ee32e747"),
    "checkpoint-028-r2-z3": ("results-continuation-3", 12880,
        "937ead875fe85e89dfb5b9aac8fd1c3c9a2a691e8b9a7acc7127a95846a9061c"),
}


def source_closure():
    files = (Path(__file__), Path(locations.__file__), Path(gate.__file__), Path(supervision.__file__),
             Path(supervision.proof_output_limit.__file__), Path(scratch.__file__),
             Path(supervision.run.__file__))
    for path in files:
        gate.no_link_components(path)
    return {str(path): gate.digest(path) for path in files}


def _source_anchor(reviewed_wrapper_sha256, reviewed_closure):
    actual = source_closure()
    if (not isinstance(reviewed_wrapper_sha256, str) or
            not re.fullmatch(r"[0-9a-f]{64}", reviewed_wrapper_sha256) or
            actual[str(Path(__file__))] != reviewed_wrapper_sha256 or
            actual[str(Path(gate.__file__))] != GATE_SHA256 or
            not isinstance(reviewed_closure, dict) or
            reviewed_closure != actual):
        raise ValueError("independently reviewed executable source closure changed")
    return actual


def _verified_packet(packet_path, reviewed_wrapper_sha256, reviewed_packet_sha256,
                     reviewed_closure):
    _source_anchor(reviewed_wrapper_sha256, reviewed_closure)
    packet_path = Path(packet_path)
    if packet_path not in (gate.PACKET, gate.SYNTHETIC_PACKET):
        raise ValueError("unreviewed proof packet path")
    gate.no_link_components(packet_path)
    before = gate.digest(packet_path)
    packet, closure = gate.verify_packet(packet_path, reviewed_driver_sha256=GATE_SHA256)
    if (not isinstance(reviewed_packet_sha256, str) or
            not re.fullmatch(r"[0-9a-f]{64}", reviewed_packet_sha256) or
            gate.digest(packet_path) != before or before != reviewed_packet_sha256):
        raise ValueError("proof packet differs from independently reviewed bytes")
    return packet, closure, before


def _limits(packet):
    limits = supervision.Limits()
    expected = packet["limits"]
    if (list(limits.physical_cores) != expected["physical_cores"] or
            limits.wall_seconds != expected["wall_seconds_each"] or
            limits.cpu_seconds != expected["cpu_seconds_each"] or
            limits.memory_bytes != expected["memory_bytes_each"] or
            limits.output_ceiling_bytes != expected["raw_and_proof_bytes"] or
            limits.tree_bytes != expected["method_tree_bytes"] or
            limits.total_seconds != expected["total_seconds"] or
            scratch.max_scratch_bytes(supervision.METADATA_CEILING_BYTES) != SCRATCH_BYTES):
        raise ValueError("proof supervisor resource contract changed")
    return limits


def report_path(job_root):
    root = Path(job_root)
    return root.with_name(root.name + REPORT_SUFFIX)


def selected_reference_evidence():
    gate.verify_pin({"path": str(SELECTION_PATH), "bytes": SELECTION_BYTES,
                     "sha256": SELECTION_SHA256})
    frozen = locations.resolve_paths(json.loads(SELECTION_PATH.read_text()))
    gate.verify_pin({"path": str(SELECTION_PATH), "bytes": SELECTION_BYTES,
                     "sha256": SELECTION_SHA256})
    cases = frozen["cases"]
    requests = frozen["reference_job"]["requests"]
    if (len(cases) != 68 or len({row["identity"] for row in cases}) != 68 or
            [row["case_id"] for row in cases] !=
            [f"checkpoint-{index:03d}" for index in range(1, 69)] or
            len(requests) != 272):
        raise ValueError("frozen reference population changed")
    expected_ids = {f"checkpoint-{index:03d}-r{repetition}-{solver}"
                    for index in range(1, 69) for repetition in (1, 2)
                    for solver in ("cvc5", "z3")}
    actual_ids = [row["request"]["run_id"] for row in requests]
    case = cases[27]
    case_rows = [row for row in requests if row["case_id"] == "checkpoint-028"]
    if (len(actual_ids) != len(set(actual_ids)) or set(actual_ids) != expected_ids or
            case["bytes"] != gate.EXPECTED_SOURCE_BYTES or
            case["sha256"] != gate.EXPECTED_SOURCE_SHA256 or
            [(row["request"]["run_id"], row["ordinal"], row["case_sha256"])
             for row in case_rows] != [
                ("checkpoint-028-r1-z3", 55, gate.EXPECTED_SOURCE_SHA256),
                ("checkpoint-028-r1-cvc5", 56, gate.EXPECTED_SOURCE_SHA256),
                ("checkpoint-028-r2-cvc5", 217, gate.EXPECTED_SOURCE_SHA256),
                ("checkpoint-028-r2-z3", 218, gate.EXPECTED_SOURCE_SHA256)]):
        raise ValueError("frozen reference identities or selected source changed")
    for identity, (part, size, sha) in TIMEOUT_ROWS.items():
        path = REFERENCE_ROOT / part / identity / "result.json"
        gate.verify_pin({"path": str(path), "bytes": size, "sha256": sha})
        result = locations.resolve_paths(json.loads(path.read_text()))
        gate.verify_pin({"path": str(path), "bytes": size, "sha256": sha})
        outcome = result["outcome"]
        if (result["run_id"] != identity or outcome["execution_status"] != "timeout" or
                outcome["logical_result"] is not None or
                outcome["termination_reason"] != "walltime" or
                outcome["accounting_valid"] is not True):
            raise ValueError(f"historical timeout row changed: {identity}")
    return {"selection_sha256": SELECTION_SHA256, "request_count": len(actual_ids),
            "checkpoint_028_result_sha256": {name: row[2]
                                               for name, row in TIMEOUT_ROWS.items()}}


def preflight_synthetic(reviewed_wrapper_sha256, reviewed_packet_sha256,
                        reviewed_closure):
    packet, closure, packet_sha = _verified_packet(gate.SYNTHETIC_PACKET,
                                                   reviewed_wrapper_sha256,
                                                   reviewed_packet_sha256,
                                                   reviewed_closure)
    if packet["identity"] != SYNTHETIC_IDENTITY:
        raise ValueError("only the frozen synthetic identity may execute")
    root = gate.check_unused_job_root(packet)
    if os.path.lexists(report_path(root)):
        raise ValueError("synthetic audit report already exists")
    limits = _limits(packet)
    supervision.preflight(root, limits)
    return {"packet": packet, "closure": closure, "packet_sha256": packet_sha,
            "limits": limits, "job_root": root,
            "source_closure": source_closure()}


def preflight_selected(reviewed_wrapper_sha256, reviewed_packet_sha256,
                       reviewed_closure):
    packet, closure, packet_sha = _verified_packet(gate.PACKET, reviewed_wrapper_sha256,
                                                   reviewed_packet_sha256,
                                                   reviewed_closure)
    gate.check_unused_job_root(packet)
    _limits(packet)
    evidence = selected_reference_evidence()
    return {"state": "selected_packet_preflight_passed_no_launch",
            "identity": packet["identity"], "packet_sha256": packet_sha,
            "signature_manifest_sha256": closure["manifest_sha256"],
            "source_closure": source_closure(), "historical_reference": evidence}


def _reverify_synthetic(reviewed_wrapper_sha256, reviewed_packet_sha256,
                        reviewed_closure, local=None, local_fingerprint=None):
    packet, closure, _ = _verified_packet(gate.SYNTHETIC_PACKET,
                                          reviewed_wrapper_sha256, reviewed_packet_sha256,
                                          reviewed_closure)
    if packet["identity"] != SYNTHETIC_IDENTITY:
        raise ValueError("synthetic proof identity changed")
    if local is not None:
        bound = gate.verify_bound_original(packet, packet["proof_path"])
        if Path(bound["path"]) != local or supervision.fingerprint(local) != local_fingerprint:
            raise ValueError("staged original identity changed")
    return packet, closure


def _input(path, expected_bytes, expected_sha256):
    path = Path(path)
    if Path("/tmp") not in path.parents:
        raise ValueError("proof tool input requires an exact /tmp binding")
    return scratch.ReadOnlyInput(path, path, expected_bytes, expected_sha256)


def _stage_inputs(packet, closure, stage, local):
    items = [_input(packet[stage]["path"], packet[stage]["bytes"],
                    packet[stage]["sha256"]),
             _input(local, packet["original"]["bytes"], packet["original"]["sha256"])]
    if stage == "checker":
        proof = supervision.fingerprint(packet["proof_path"])
        items.append(_input(packet["proof_path"], proof["bytes"], proof["sha256"]))
        items += [_input(pin["path"], pin["bytes"], pin["sha256"])
                  for pin in packet["signature"]["files"]]
        if [str(item.source) for item in items[3:]] != closure["resolved_files"]:
            raise ValueError("checker signature binding order changed")
    return items


def _stage_argv(packet, closure, stage, root, local):
    items = _stage_inputs(packet, closure, stage, local)
    return scratch.argv_for_stage(stage, tool_argv=packet[f"{stage}_argv"],
        readonly_inputs=items, setup_marker=root / f"{stage}.setup.json",
        job_root=root, scratch_bytes=SCRATCH_BYTES, inode_limit=SCRATCH_INODES,
        metadata_ceiling_bytes=supervision.METADATA_CEILING_BYTES)


def _stage_matches_packet(packet, closure, root, local, label, record):
    request = scratch.parse_stage_argv(record["argv"], allow_existing_marker=True)
    expected_inputs = _stage_inputs(packet, closure, label, local)
    cap = packet["limits"]["raw_and_proof_bytes" if label == "producer"
                           else "checker_output_bytes"]
    if (request.stage != label or Path(request.job_root) != root or
            Path(request.setup_marker) != root / f"{label}.setup.json" or
            request.tool_argv != packet[f"{label}_argv"] or
            request.inputs != expected_inputs or
            request.scratch_bytes != SCRATCH_BYTES or
            request.inode_limit != SCRATCH_INODES or
            request.metadata_ceiling != supervision.METADATA_CEILING_BYTES or
            record["env"] != packet["env"] or
            record["cwd"] != packet["cwd"] or record["output_cap"] != cap or
            record["local_original"] != str(local) or
            record["proof_path"] != (str(packet["proof_path"]) if label == "checker" else None)):
        raise ValueError(f"{label} executable request differs from frozen packet")


def _audit_stage(root, identity, label):
    record = root / f"{label}.record"
    reservation = supervision.LEDGER_ROOT / f"{identity}.json"
    return supervision.audit(record, reservation)


def _bounded_stage_bytes(path, limit):
    path = Path(path)
    parent = os.open(path.parent, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
    try:
        fd = os.open(path.name, os.O_RDONLY | os.O_NOFOLLOW, dir_fd=parent)
    finally:
        os.close(parent)
    with os.fdopen(fd, "rb") as stream:
        before = os.fstat(stream.fileno())
        if not stat.S_ISREG(before.st_mode) or before.st_uid != os.getuid():
            raise ValueError(f"unowned or nonregular stage evidence: {path}")
        if before.st_size > limit:
            raise ValueError(f"oversized retained stage evidence: {path}")
        data = stream.read(limit + 1)
        after = os.fstat(stream.fileno())
        if (len(data) > limit or len(data) != before.st_size or
                (before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns) !=
                (after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns)):
            raise ValueError(f"changed or oversized retained stage evidence: {path}")
    return data


def _stage_record(root, label):
    data = _bounded_stage_bytes(root / f"{label}.record",
                                supervision.METADATA_FILE_BYTES)
    value = json.loads(data)
    if not isinstance(value, dict):
        raise ValueError("malformed proof-stage record")
    return value


def _stage_clean(root, identity, label, execution_record):
    check = _audit_stage(root, identity, label)
    if execution_record["failure_category"] is not None or not check["valid"]:
        raise RuntimeError(f"{label} supervision failed: "
                           f"{execution_record['failure_category']}; {check['failures']}")


def _checker_evidence(record, stdout, stderr):
    exit_code = record.get("tool", {}).get("exit", {}).get("value")
    if not gate.checker_verdict(exit_code, stdout, stderr):
        raise ValueError("checker verdict is not exact correct with zero exit and empty stderr")


def _write_report(root, report):
    target = report_path(root)
    data = (json.dumps(report, sort_keys=True, indent=2) + "\n").encode()
    if len(data) > REPORT_BYTES:
        raise ValueError("audit report exceeds fixed metadata cap")
    parent = supervision.existing_owned_directory(target.parent)
    directory = os.open(parent, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
    try:
        fd = os.open(target.name, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW,
                     0o600, dir_fd=directory)
        identity = os.fstat(fd)
        try:
            with os.fdopen(fd, "wb") as output:
                output.write(data)
                output.flush()
                os.fsync(output.fileno())
            os.fsync(directory)
        except BaseException:
            current = None
            try:
                current = os.stat(target.name, dir_fd=directory, follow_symlinks=False)
            except FileNotFoundError:
                pass
            if current is not None and (current.st_dev, current.st_ino) == (
                    identity.st_dev, identity.st_ino):
                os.unlink(target.name, dir_fd=directory)
                try:
                    os.fsync(directory)
                except OSError:
                    pass
            raise
    finally:
        os.close(directory)
    return target


def _read_only_proof(packet, closure, raw_path, proof_path, deadline=None):
    original = gate.verify_bound_original(packet, proof_path)
    if packet["producer_argv"][-1] != original["path"]:
        raise ValueError("producer and proof reference use different originals")
    if gate.signature_closure(packet) != closure:
        raise ValueError("signature closure changed before proof audit")
    raw_path = Path(raw_path)
    proof_path = Path(proof_path)
    gate.no_link_components(raw_path)
    gate.no_link_components(proof_path)
    raw_before = supervision.fingerprint(raw_path)
    proof_before = supervision.fingerprint(proof_path)
    raw_size = raw_before["bytes"]
    if raw_size == 0 or raw_size > packet["limits"]["raw_and_proof_bytes"]:
        raise ValueError("raw output cap")
    prefix = b"".join(f'(include "{name}")\n'.encode()
                      for name in gate.EXPECTED_ENTRYPOINTS)
    prefix += f'(reference "{original["path"]}")\n'.encode()
    proof_hash = hashlib.sha256()
    proof_bytes = 0

    with raw_path.open("rb") as raw_file, proof_path.open("rb") as proof_file:
        for path, handle, pinned in ((raw_path, raw_file, raw_before),
                                     (proof_path, proof_file, proof_before)):
            state = os.fstat(handle.fileno())
            if (not stat.S_ISREG(state.st_mode) or state.st_uid != os.getuid() or
                    state.st_dev != pinned["device"] or state.st_ino != pinned["inode"]):
                raise ValueError(f"proof artifact changed before audit: {path}")
        with mmap.mmap(raw_file.fileno(), 0, access=mmap.ACCESS_READ) as raw:
            parser = gate.SExpressions(raw, deadline=deadline)
            status, _, _ = parser.expr()
            if status != "unsat":
                raise ValueError("expected one unsat status")
            parser.space()
            if parser.at >= len(raw) or raw[parser.at] != ord("("):
                raise ValueError("missing outer proof")
            parser.at += 1

            def compare(chunk):
                nonlocal proof_bytes
                proof_bytes += len(chunk)
                if raw_size + proof_bytes > packet["limits"]["raw_and_proof_bytes"]:
                    raise ValueError("combined raw and proof cap")
                if proof_file.read(len(chunk)) != chunk:
                    raise ValueError("extracted proof differs from validated raw commands")
                proof_hash.update(chunk)

            compare(prefix)
            defined = set()
            original_symbols = gate.original_symbols(original["path"])
            final = None
            steps = 0
            invoked_rules = set()
            invoked_symbols = set()
            while True:
                parser.space()
                if parser.at >= len(raw):
                    raise ValueError("truncated outer proof")
                if raw[parser.at] == ord(")"):
                    parser.at += 1
                    break
                start = parser.at
                command, _, end = parser.expr()
                if end - start > gate.MAX_COMMAND_BYTES:
                    raise ValueError("proof command byte cap")
                rule, symbols = gate.body_command(command, closure, defined, original_symbols)
                final = command
                if rule is not None:
                    invoked_rules.add(rule)
                invoked_symbols.update(symbols)
                if command[0] == "step":
                    steps += 1
                compare(raw[start:end] + b"\n")
            parser.space()
            if (parser.at != len(raw) or steps == 0 or final[0] != "step" or
                    final[2] != "false" or proof_file.read(1)):
                raise ValueError("trailing data or missing final false proof step")
            raw_hash = hashlib.sha256()
            for offset in range(0, raw_size, 1024 * 1024):
                parser.check_deadline()
                raw_hash.update(raw[offset:offset + 1024 * 1024])
        for path, handle, pinned in ((raw_path, raw_file, raw_before),
                                     (proof_path, proof_file, proof_before)):
            state = os.fstat(handle.fileno())
            if (state.st_dev, state.st_ino, state.st_size) != (
                    pinned["device"], pinned["inode"], pinned["bytes"]):
                raise ValueError(f"proof artifact changed during audit: {path}")
    if (supervision.fingerprint(raw_path) != raw_before or
            supervision.fingerprint(proof_path) != proof_before or
            proof_hash.hexdigest() != proof_before["sha256"] or
            raw_hash.hexdigest() != raw_before["sha256"]):
        raise ValueError("proof artifact changed during audit")
    gate.verify_bound_original(packet, proof_path)
    return {"raw_sha256": raw_hash.hexdigest(), "proof_sha256": proof_hash.hexdigest(),
            "proof_bytes": proof_bytes, "proof_steps": steps,
            "signature_manifest_sha256": closure["manifest_sha256"],
            "invoked_rules": sorted(invoked_rules),
            "invoked_signature_symbols": sorted(invoked_symbols),
            "retained_original_sha256": original["sha256"]}


def audit_synthetic(reviewed_wrapper_sha256, reviewed_packet_sha256,
                    reviewed_closure):
    packet, closure, packet_sha = _verified_packet(gate.SYNTHETIC_PACKET,
                                                   reviewed_wrapper_sha256,
                                                   reviewed_packet_sha256,
                                                   reviewed_closure)
    if packet["identity"] != SYNTHETIC_IDENTITY:
        raise ValueError("only the frozen synthetic identity may be audited")
    root = Path(packet["job_root"])
    reservation_path = supervision.LEDGER_ROOT / f"{packet['identity']}.json"
    result = {"identity": packet["identity"], "packet_sha256": packet_sha,
              "wrapper_sha256": reviewed_wrapper_sha256, "trust_gate_sha256": GATE_SHA256,
              "source_closure": source_closure(),
              "job_root": str(root), "reservation": str(reservation_path),
              "producer_record": str(root / "producer.record"),
              "checker_record": str(root / "checker.record"),
              "state": "inconclusive", "reason": None}
    if not root.is_dir() or not reservation_path.is_file():
        result["reason"] = "reservation_or_job_root_missing"
        return result
    try:
        original = gate.verify_bound_original(packet, packet["proof_path"])
        result["local_original"] = {**original,
            "identity": supervision.fingerprint(original["path"])}
    except (OSError, ValueError) as exc:
        result.update(state="negative", reason=f"original_binding:{type(exc).__name__}:{exc}")
        return result
    producer_path = root / "producer.record"
    if not producer_path.is_file():
        result["reason"] = "producer_record_missing_after_reservation"
        return result
    try:
        producer = _stage_record(root, "producer")
    except (OSError, ValueError, TypeError) as exc:
        result.update(state="negative", reason=f"producer_record:{type(exc).__name__}:{exc}")
        return result
    try:
        _stage_matches_packet(packet, closure, root, Path(original["path"]),
                              "producer", producer)
    except (OSError, ValueError, KeyError, TypeError) as exc:
        result.update(state="negative", reason=f"producer_request:{type(exc).__name__}:{exc}")
        return result
    result["producer_failure_category"] = producer.get("failure_category")
    if producer.get("failure_category") is not None:
        result["producer_audit"] = _audit_stage(root, packet["identity"], "producer")
        result.update(state="negative", reason=f"producer:{producer['failure_category']}")
        return result
    if (root / "checker.record").is_file():
        try:
            checker = _stage_record(root, "checker")
        except (OSError, ValueError, TypeError) as exc:
            result.update(state="negative", reason=f"checker_record:{type(exc).__name__}:{exc}")
            return result
        try:
            _stage_matches_packet(packet, closure, root, Path(original["path"]),
                                  "checker", checker)
        except (OSError, ValueError, KeyError, TypeError) as exc:
            result.update(state="negative", reason=f"checker_request:{type(exc).__name__}:{exc}")
            return result
        result["checker_failure_category"] = checker.get("failure_category")
        if checker.get("failure_category") is not None:
            result["checker_audit"] = _audit_stage(root, packet["identity"], "checker")
            result.update(state="negative", reason=f"checker:{checker['failure_category']}")
            return result
    producer_audit = _audit_stage(root, packet["identity"], "producer")
    result["producer_audit"] = producer_audit
    if not producer_audit["valid"]:
        result.update(state="negative", reason="producer_supervision_audit_failed")
        return result
    try:
        producer_stderr_bytes = (root / "producer.stderr").stat().st_size
    except OSError as exc:
        result.update(state="negative", reason=f"producer_stderr:{type(exc).__name__}:{exc}")
        return result
    if producer_stderr_bytes != 0:
        result.update(state="negative", reason="producer_stderr_nonempty")
        return result
    if not Path(packet["proof_path"]).is_file():
        result["reason"] = "proof_missing_after_clean_producer"
        return result
    try:
        proof = _read_only_proof(packet, closure, root / "producer.stdout",
                                 packet["proof_path"])
        result["proof"] = proof
    except (OSError, ValueError, TimeoutError) as exc:
        result.update(state="negative", reason=f"proof:{type(exc).__name__}:{exc}")
        return result
    checker_path = root / "checker.record"
    if not checker_path.is_file():
        result["reason"] = "checker_record_missing_after_valid_proof"
        return result
    checker_audit = _audit_stage(root, packet["identity"], "checker")
    result["checker_audit"] = checker_audit
    if not checker_audit["valid"]:
        result.update(state="negative", reason="checker_supervision_audit_failed")
        return result
    try:
        stdout = _bounded_stage_bytes(root / "checker.stdout",
                                      packet["limits"]["checker_output_bytes"])
        stderr = _bounded_stage_bytes(root / "checker.stderr",
                                      packet["limits"]["checker_output_bytes"])
        checker = _stage_record(root, "checker")
        _checker_evidence(checker, stdout, stderr)
    except (OSError, ValueError, TypeError, AttributeError) as exc:
        result.update(state="negative", reason=f"checker_evidence:{type(exc).__name__}:{exc}")
        return result
    for label in ("producer", "checker"):
        if not _audit_stage(root, packet["identity"], label)["valid"]:
            result.update(state="negative", reason="retained_evidence_changed_during_audit")
            return result
    try:
        _, final_closure, _ = _verified_packet(gate.SYNTHETIC_PACKET,
            reviewed_wrapper_sha256, reviewed_packet_sha256, reviewed_closure)
        if final_closure != closure:
            raise ValueError("signature closure changed during audit")
        gate.verify_bound_original(packet, packet["proof_path"])
    except (OSError, ValueError) as exc:
        result.update(state="negative", reason=f"final_pin:{type(exc).__name__}:{exc}")
        return result
    result.update(state="checked-certificate", reason=None,
                  checker_stdout_sha256=hashlib.sha256(stdout).hexdigest())
    return result


def execute_synthetic(reviewed_wrapper_sha256, reviewed_packet_sha256,
                      reviewed_closure):
    planned = preflight_synthetic(reviewed_wrapper_sha256, reviewed_packet_sha256,
                                  reviewed_closure)
    packet = planned["packet"]
    root = planned["job_root"]
    limits = planned["limits"]
    reservation = supervision.reserve(packet["identity"], root, limits)
    local = root / "original.smt2"
    deadline = reservation.created_monotonic + limits.total_seconds
    failure = None
    try:
        root.mkdir(mode=0o700)
        (root / "work").mkdir(mode=0o700)
        supervision.sync_dir(root.parent)
        supervision.sync_dir(root)
        packet, closure = _reverify_synthetic(reviewed_wrapper_sha256,
                                               reviewed_packet_sha256,
                                               reviewed_closure)
        local_fingerprint = supervision.stage_original(reservation,
            packet["original"]["path"], local, packet["original"]["bytes"],
            packet["original"]["sha256"])
        packet, closure = _reverify_synthetic(reviewed_wrapper_sha256,
            reviewed_packet_sha256, reviewed_closure, local, local_fingerprint)
        producer_argv = _stage_argv(packet, closure, "producer", root, local)
        producer = supervision.execute_tool(reservation, "producer", producer_argv,
            packet["env"], packet["cwd"], limits,
            output_cap=packet["limits"]["raw_and_proof_bytes"], deadline=deadline)
        _stage_clean(root, packet["identity"], "producer", producer)
        packet, closure = _reverify_synthetic(reviewed_wrapper_sha256,
            reviewed_packet_sha256, reviewed_closure, local, local_fingerprint)
        room = supervision.proof_room(reservation)
        extracted = gate.extract_proof(root / "producer.stdout", packet["proof_path"],
                                        packet, closure, deadline=deadline)
        if extracted["proof_bytes"] > room:
            raise ValueError("extracted certificate exceeds prechecked proof room")
        supervision.declare_proof(reservation, packet["proof_path"])
        packet, closure = _reverify_synthetic(reviewed_wrapper_sha256,
            reviewed_packet_sha256, reviewed_closure, local, local_fingerprint)
        checked = _read_only_proof(packet, closure, root / "producer.stdout",
                                   packet["proof_path"], deadline=deadline)
        if (checked["proof_sha256"] != extracted["proof_sha256"] or
                checked["raw_sha256"] != extracted["raw_sha256"]):
            raise ValueError("independent proof bytes differ after extraction")
        checker_argv = _stage_argv(packet, closure, "checker", root, local)
        checker = supervision.execute_tool(reservation, "checker", checker_argv,
            packet["env"], packet["cwd"], limits,
            output_cap=packet["limits"]["checker_output_bytes"], deadline=deadline)
        if checker["failure_category"] is not None:
            raise RuntimeError(f"checker supervision failed: {checker['failure_category']}")
        _reverify_synthetic(reviewed_wrapper_sha256, reviewed_packet_sha256,
                             reviewed_closure, local, local_fingerprint)
    except Exception as exc:
        failure = f"{type(exc).__name__}:{exc}"[:2048]
    try:
        report = audit_synthetic(reviewed_wrapper_sha256, reviewed_packet_sha256,
                                 reviewed_closure)
    except Exception as exc:
        report = {"identity": packet["identity"], "state": "negative",
                  "reason": f"audit_unavailable:{type(exc).__name__}:{exc}"[:2048],
                  "job_root": str(root), "packet_sha256": reviewed_packet_sha256,
                  "wrapper_sha256": reviewed_wrapper_sha256}
    if failure is not None:
        report["execution_failure"] = failure
        if report["state"] == "checked-certificate":
            report.update(state="negative", reason="execution_reported_failure")
    report["audit_report"] = str(report_path(root))
    _write_report(root, report)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("preflight-selected", "preflight-synthetic",
                                           "execute-synthetic", "audit-synthetic"))
    parser.add_argument("--reviewed-wrapper-sha256", required=True)
    parser.add_argument("--reviewed-packet-sha256", required=True)
    parser.add_argument("--reviewed-closure-json", required=True)
    args = parser.parse_args()
    closure = json.loads(args.reviewed_closure_json)
    if args.action == "preflight-selected":
        result = preflight_selected(args.reviewed_wrapper_sha256,
                                    args.reviewed_packet_sha256, closure)
    elif args.action == "preflight-synthetic":
        planned = preflight_synthetic(args.reviewed_wrapper_sha256,
                                      args.reviewed_packet_sha256, closure)
        result = {"state": "synthetic_preflight_passed_no_launch",
                  "identity": planned["packet"]["identity"],
                  "packet_sha256": planned["packet_sha256"],
                  "signature_manifest_sha256": planned["closure"]["manifest_sha256"],
                  "source_closure": planned["source_closure"]}
    elif args.action == "execute-synthetic":
        result = execute_synthetic(args.reviewed_wrapper_sha256,
                                   args.reviewed_packet_sha256, closure)
    else:
        result = audit_synthetic(args.reviewed_wrapper_sha256,
                                 args.reviewed_packet_sha256, closure)
    print(json.dumps(result, sort_keys=True))
    return 0 if result["state"] in ("checked-certificate",
                                     "synthetic_preflight_passed_no_launch",
                                     "selected_packet_preflight_passed_no_launch") else 1


if __name__ == "__main__":
    sys.exit(main())
