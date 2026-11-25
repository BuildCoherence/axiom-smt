#!/usr/bin/env python3
"""Supervise and independently audit one pinned veriT/Alethe proof attempt."""

import argparse
from dataclasses import asdict
import hashlib
import json
import math
import os
from pathlib import Path
import locations
import re
import sys
import time

import alethe_gate as gate
import proof_adjudication as cpc_gate
import proof_execution as previous
import proof_scratch_limit as scratch
import proof_supervision as supervision


HERE = Path(__file__).resolve().parent
TOOLCHAIN = locations.path("${AXIOM_SMT_STATE}/toolchains/verit-toolchain-v1")
MANIFEST = TOOLCHAIN / "manifest.json"
MANIFEST_SHA256 = "46235aba251490ed7c1810817810c363b78ddbe4408329b1023c26aba5fbe332"
POSITIVE_SMOKE_SHA256 = "e2fc55c21aa041d7bbc353dcd81f37460df3734b7213f33eb37a51123432f410"
ROOT = locations.path("${AXIOM_SMT_STATE}/jobs")
PACKETS = {kind: HERE / f"verit-{kind}-execution.json" for kind in ("synthetic", "selected")}
IDENTITIES = {kind: f"checkpoint-028-verit-carcara-{kind}-v1" for kind in PACKETS}
SYNTHETIC = HERE / "proof_fixtures/verit-synthetic-qf-uf-unsat.smt2"
SYNTHETIC_BYTES = 154
SYNTHETIC_SHA256 = "5d00e8b989f5fd058b1cdc4ac702c9858a234446b8c90fc303b3050192db759b"
ORIGINAL = {
    "path": locations.resolve_paths("${AXIOM_SMT_STATE}/jobs/qf-uf-checkpoint-reference-v1/payloads/non-incremental/QF_UF/NEQ/NEQ048_size8.smt2"),
    "bytes": 69_955,
    "sha256": gate.ORIGINAL_SHA256,
}
PRODUCER_FLAGS_PREFIX = ("--disable-banner", "--disable-print-success")
PRODUCER_FLAGS_SUFFIX = ("--proof-prune", "--proof-merge", "--proof-with-sharing")
CHECKER_FLAGS = ("--no-color", "check", "--strict-parsing")
ENV = {"LANG": "C", "LC_ALL": "C", "PATH": "/usr/bin:/bin"}
RAW_CAP_BYTES = 64 * 1024**2
PROOF_LIMIT_BYTES = supervision.PRODUCER_RAW_PROOF_BYTES - RAW_CAP_BYTES
SCRATCH_BYTES = scratch.max_scratch_bytes(supervision.METADATA_CEILING_BYTES) - scratch.PROOF_MOUNT_BYTES
SCRATCH_INODES = 8192
REPORT_BYTES = previous.REPORT_BYTES


def _sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def source_closure():
    files = (Path(__file__), Path(locations.__file__), Path(gate.__file__), Path(cpc_gate.__file__),
             Path(previous.__file__), Path(supervision.__file__),
             Path(supervision.proof_output_limit.__file__), Path(scratch.__file__),
             Path(supervision.run.__file__))
    for path in files:
        cpc_gate.no_link_components(path)
    return {str(path): _sha(path) for path in files}


def _pin(item):
    path = Path(item["path"])
    if "resolved_path" in item:
        resolved = Path(item["resolved_path"])
        if path.resolve(strict=True) != resolved:
            raise ValueError("toolchain dependency resolution changed")
        path = resolved
    return scratch.verify_pinned_input(scratch.ReadOnlyInput(
        path, path, item["bytes"], item["sha256"]))


def _manifest():
    cpc_gate.no_link_components(MANIFEST)
    if _sha(MANIFEST) != MANIFEST_SHA256:
        raise ValueError("pinned veriT toolchain manifest changed")
    manifest = locations.resolve_paths(json.loads(MANIFEST.read_bytes()))
    producer = manifest["producer"]
    checker = manifest["checker"]
    if (manifest.get("schema") != "axiom-verit-toolchain-v1" or
            producer["binary"]["sha256"] !=
            "349dc6419fcd64b21cd85d7741bcdcdc51f4bd753aaaf272408ba0dd44481746" or
            checker["binary"]["sha256"] !=
            "b8dbd7ae99fdef96c4c2ae57565ea2634d25b04c5f1420982781815244db69f8" or
            manifest["source"]["archive"]["sha256"] !=
            "c0d3754b599d02c0443590640ecefbd2ddf5603b7adcd8fbdfb31b84e59cc2f1" or
            producer["flags"] != ["--disable-banner", "--disable-print-success",
                                  "--proof=FILE", "--proof-prune", "--proof-merge",
                                  "--proof-with-sharing"] or
            checker["flags"] != [*CHECKER_FLAGS, "PROOF", "ORIGINAL"] or
            manifest["smoke"]["positive_report"]["sha256"] != POSITIVE_SMOKE_SHA256 or
            len(producer["runtime_closure"]) != 4 or
            len(checker["runtime_closure"]) != 5 or
            _sha(MANIFEST) != MANIFEST_SHA256):
        raise ValueError("pinned veriT toolchain policy changed")
    _pin(manifest["source"]["archive"])
    _pin(manifest["smoke"]["positive_report"])
    return manifest


def _expected_packet(kind, manifest):
    root = ROOT / IDENTITIES[kind]
    original = ({"path": str(SYNTHETIC), "bytes": SYNTHETIC_BYTES,
                 "sha256": SYNTHETIC_SHA256} if kind == "synthetic" else ORIGINAL)
    producer = manifest["producer"]["binary"]
    checker = manifest["checker"]["binary"]
    return {
        "schema": "axiom-verit-execution-v1", "kind": kind,
        "identity": IDENTITIES[kind], "job_root": str(root), "cwd": str(root / "work"),
        "original": original, "proof_path": str(root / "producer.proof"),
        "proof_destination": str(scratch.PROOF_DESTINATION),
        "producer": producer, "checker": checker,
        "producer_dependencies": [item["pin"] for item in manifest["producer"]["runtime_closure"]],
        "checker_dependencies": [
            {key: item[key] for key in ("path", "resolved_path", "bytes", "sha256")}
            for item in manifest["checker"]["runtime_closure"]
            if item["path"] != checker["path"]],
        "producer_revision": "veriT 2026.05", "checker_revision": manifest["checker"]["revision"],
        "toolchain_manifest_sha256": MANIFEST_SHA256,
        "positive_smoke_sha256": POSITIVE_SMOKE_SHA256,
        "producer_argv": [producer["path"], *PRODUCER_FLAGS_PREFIX,
                          f"--proof={scratch.PROOF_DESTINATION}",
                          *PRODUCER_FLAGS_SUFFIX, str(root / "original.smt2")],
        "checker_argv": [checker["path"], *CHECKER_FLAGS,
                         str(root / "producer.proof"), str(root / "original.smt2")],
        "env": ENV,
        "limits": {"physical_cores": [0, 1, 2, 3], "wall_seconds_each": 1200,
                   "cpu_seconds_each": 4800, "memory_bytes_each": 30_000_000_000,
                   "raw_stream_bytes": RAW_CAP_BYTES,
                   "proof_file_limit_bytes": PROOF_LIMIT_BYTES,
                   "raw_and_proof_bytes": 4 * 1024**3,
                   "checker_output_bytes": 64 * 1024**2,
                   "method_tree_bytes": 5 * 1024**3, "total_seconds": 2500,
                   "scratch_bytes": SCRATCH_BYTES, "scratch_inodes": SCRATCH_INODES},
        "reservation_rule": "fresh O_EXCL root, ledger and mode-0600 producer.proof; held inode bound at proof_destination",
        "cleanup_rule": "each owned scope empty and reaped before the next stage or final report",
        "failure_rule": "any source, stage, proof, cap, checker, identity, cleanup or audit mismatch yields a negative report",
    }


def _checked(kind, anchors):
    if kind not in PACKETS:
        raise ValueError("unapproved veriT attempt kind")
    driver_sha, packet_sha, reviewed_closure = anchors
    closure = source_closure()
    if (not isinstance(driver_sha, str) or not re.fullmatch(r"[0-9a-f]{64}", driver_sha) or
            closure[str(Path(__file__))] != driver_sha or reviewed_closure != closure):
        raise ValueError("veriT source closure differs from independent review")
    manifest = _manifest()
    path = PACKETS[kind]
    cpc_gate.no_link_components(path)
    before = _sha(path)
    packet = locations.resolve_paths(json.loads(path.read_bytes()))
    if (not isinstance(packet_sha, str) or not re.fullmatch(r"[0-9a-f]{64}", packet_sha) or
            before != packet_sha or _sha(path) != before or
            packet != _expected_packet(kind, manifest)):
        raise ValueError("veriT packet differs from independent review")
    pins = [packet["original"], packet["producer"], packet["checker"],
            *packet["producer_dependencies"], *packet["checker_dependencies"]]
    identities = [_pin(item) for item in pins]
    if (len(packet["producer_dependencies"]) != 4 or
            len(packet["checker_dependencies"]) != 4 or
            any(not item["path"].startswith("/nix/store/")
                for item in (*packet["producer_dependencies"],
                             *packet["checker_dependencies"]))):
        raise ValueError("unapproved veriT runtime closure")
    return packet, before, identities


def _recheck(kind, anchors, identities, local=None, proof=None, local_id=None, proof_id=None):
    packet, packet_sha, current = _checked(kind, anchors)
    if current != identities:
        raise ValueError("veriT source or tool identity changed")
    if local is not None:
        actual = _pin({**packet["original"], "path": str(local)})
        if local_id is not None and actual != local_id:
            raise ValueError("staged original identity changed")
    if proof is not None:
        actual = _pin(proof)
        if proof_id is not None and actual != proof_id:
            raise ValueError("producer proof inode changed")
    return packet, packet_sha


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
            expected["raw_stream_bytes"] + expected["proof_file_limit_bytes"] !=
            supervision.PRODUCER_RAW_PROOF_BYTES or
            expected["checker_output_bytes"] != supervision.CHECKER_OUTPUT_BYTES or
            expected["scratch_bytes"] + scratch.PROOF_MOUNT_BYTES !=
            scratch.max_scratch_bytes(supervision.METADATA_CEILING_BYTES)):
        raise ValueError("veriT resource policy changed")
    return limits


def _input(item):
    path = Path(item["path"])
    return scratch.ReadOnlyInput(path, path, item["bytes"], item["sha256"])


def _stage_inputs(packet, stage, local, proof=None):
    original = {**packet["original"], "path": str(local)}
    if stage == "producer":
        return [_input(packet["producer"]), _input(original)]
    if stage == "checker" and proof is not None:
        return [_input(packet["checker"]), _input(original), _input(proof)]
    raise ValueError("unapproved veriT stage")


def _stage_argv(packet, stage, local, proof=None, binding=None):
    root = Path(packet["job_root"])
    return scratch.argv_for_stage(stage, tool_argv=packet[f"{stage}_argv"],
        readonly_inputs=_stage_inputs(packet, stage, local, proof),
        setup_marker=root / f"{stage}.setup.json", job_root=root,
        scratch_bytes=SCRATCH_BYTES, inode_limit=SCRATCH_INODES,
        metadata_ceiling_bytes=supervision.METADATA_CEILING_BYTES,
        writable_proof=binding)


def _stage_matches(packet, stage, local, proof, record):
    request = scratch.parse_stage_argv(record["argv"], allow_existing_marker=True)
    root = Path(packet["job_root"])
    cap = (RAW_CAP_BYTES if stage == "producer" else
           packet["limits"]["checker_output_bytes"])
    binding = request.writable_proof
    if (request.stage != stage or Path(request.job_root) != root or
            Path(request.setup_marker) != root / f"{stage}.setup.json" or
            request.tool_argv != packet[f"{stage}_argv"] or
            request.inputs != _stage_inputs(packet, stage, local, proof) or
            request.scratch_bytes != SCRATCH_BYTES or
            request.inode_limit != SCRATCH_INODES or
            request.metadata_ceiling != supervision.METADATA_CEILING_BYTES or
            (stage == "producer" and (binding is None or
                binding.source != root / "producer.proof" or
                binding.destination != scratch.PROOF_DESTINATION or
                binding.limit != PROOF_LIMIT_BYTES)) or
            (stage == "checker" and binding is not None) or
            record["env"] != packet["env"] or record["cwd"] != packet["cwd"] or
            record["output_cap"] != cap or
            record["local_original"] != str(local) or
            record["proof_path"] != packet["proof_path"]):
        raise ValueError(f"{stage} request differs from reviewed veriT packet")


def _reservation_deadline(packet, path):
    reservation = json.loads(previous._bounded_stage_bytes(
        path, supervision.METADATA_FILE_BYTES))
    created = reservation.get("created_monotonic")
    if (reservation.get("identity") != packet["identity"] or
            reservation.get("job_root") != packet["job_root"] or
            reservation.get("limits") != json.loads(json.dumps(_limits(packet).__dict__)) or
            type(created) not in (int, float) or not math.isfinite(created) or created <= 0):
        raise ValueError("veriT reservation policy changed")
    return created, created + packet["limits"]["total_seconds"]


def _stage_time(record, created, deadline):
    started = record.get("started_monotonic")
    finished = record.get("finished_monotonic")
    if (any(type(value) not in (int, float) or not math.isfinite(value)
            for value in (started, finished)) or
            not created <= started <= finished <= deadline or
            record.get("deadline_monotonic") != deadline):
        raise ValueError("veriT stage crossed total deadline")
    return finished


def preflight(kind, anchors):
    packet, packet_sha, identities = _checked(kind, anchors)
    root = Path(packet["job_root"])
    report = previous.report_path(root)
    if (os.path.lexists(root) or os.path.lexists(report) or
            os.path.lexists(supervision.LEDGER_ROOT / f"{packet['identity']}.json")):
        raise ValueError("veriT attempt identity already spent")
    reference = previous.selected_reference_evidence()
    limits = _limits(packet)
    premises, _ = gate._source_premises(packet["original"]["path"],
        gate.SourcePin(packet["original"]["sha256"], packet["original"]["bytes"]),
        gate.GateLimits(), time.monotonic() + gate.GateLimits().seconds)
    supervision.preflight(root, limits)
    _recheck(kind, anchors, identities)
    return {"state": f"{kind}_preflight_passed_no_launch", "identity": packet["identity"],
            "packet_sha256": packet_sha, "source_closure": source_closure(),
            "source_premises": len(premises), "historical_reference": reference,
            "tool_identities": identities}


def _proof_pin(packet, evidence):
    return {"path": packet["proof_path"], "bytes": evidence.proof_bytes,
            "sha256": evidence.proof_sha256}


def _producer_output(root):
    raw = previous._bounded_stage_bytes(root / "producer.stdout", RAW_CAP_BYTES)
    previous._bounded_stage_bytes(root / "producer.stderr", 0)
    if raw != b"unsat\n":
        raise ValueError("producer status is not exact unsat")
    return raw


def _synthetic_guard(anchors, reviewed_report_sha):
    if not isinstance(reviewed_report_sha, str) or not re.fullmatch(r"[0-9a-f]{64}", reviewed_report_sha):
        raise ValueError("missing reviewed synthetic report hash")
    packet, _, _ = _checked("synthetic", anchors)
    path = previous.report_path(packet["job_root"])
    if not path.is_file():
        raise ValueError("synthetic certificate report is absent")
    cpc_gate.no_link_components(path)
    if _sha(path) != reviewed_report_sha:
        raise ValueError("synthetic report differs from independent review")
    retained = json.loads(previous._bounded_stage_bytes(path, REPORT_BYTES))
    independent = audit("synthetic", anchors)
    if (independent["state"] != "checked-certificate" or
            retained != {**independent, "audit_report": str(path)}):
        raise ValueError("synthetic certificate fails independent replay")
    return {"report_sha256": reviewed_report_sha,
            "proof_sha256": independent["gate_evidence"]["proof_sha256"]}


def audit(kind, anchors, evidence=None, synthetic_anchors=None, reviewed_report_sha=None):
    packet, packet_sha, identities = _checked(kind, anchors)
    root = Path(packet["job_root"])
    result = {"identity": packet["identity"], "packet_sha256": packet_sha,
              "source_closure": source_closure(), "job_root": str(root),
              "state": "inconclusive", "reason": None}
    reservation = supervision.LEDGER_ROOT / f"{packet['identity']}.json"
    if not root.is_dir() or not reservation.is_file():
        result["reason"] = "reservation_or_job_root_missing"
        return result
    try:
        created, deadline = _reservation_deadline(packet, reservation)
        prerequisite = (_synthetic_guard(synthetic_anchors, reviewed_report_sha)
                        if kind == "selected" else None)
        retained = None
        retained_bytes = None
        report_path = previous.report_path(root)
        if evidence is None:
            retained_bytes = previous._bounded_stage_bytes(report_path, REPORT_BYTES)
            retained = json.loads(retained_bytes)
            evidence = gate.FlatGateEvidence(**retained["gate_evidence"])
        local = root / "original.smt2"
        proof = _proof_pin(packet, evidence)
        local_id = _pin({**packet["original"], "path": str(local)})
        proof_id = _pin(proof)
        _recheck(kind, anchors, identities, local, proof, local_id, proof_id)
        producer = previous._stage_record(root, "producer")
        _stage_matches(packet, "producer", local, None, producer)
        producer_audit = previous._audit_stage(root, packet["identity"], "producer")
        result["producer_audit"] = producer_audit
        result["producer_failure_category"] = producer["failure_category"]
        if not producer_audit["valid"] or producer["failure_category"] is not None:
            raise ValueError("producer stage failed independent audit")
        producer_finished = _stage_time(producer, created, deadline)
        raw = _producer_output(root)
        gate.verify_file_evidence(packet["proof_path"], local, evidence,
            source_pin=gate.SourcePin(packet["original"]["sha256"],
                                      packet["original"]["bytes"]))
        checker = previous._stage_record(root, "checker")
        _stage_matches(packet, "checker", local, proof, checker)
        checker_audit = previous._audit_stage(root, packet["identity"], "checker")
        result["checker_audit"] = checker_audit
        result["checker_failure_category"] = checker["failure_category"]
        if not checker_audit["valid"] or checker["failure_category"] is not None:
            raise ValueError("checker stage failed independent audit")
        checker_finished = _stage_time(checker, created, deadline)
        if checker["started_monotonic"] < producer_finished:
            raise ValueError("checker started before producer cleanup")
        stdout = previous._bounded_stage_bytes(root / "checker.stdout",
            packet["limits"]["checker_output_bytes"])
        stderr = previous._bounded_stage_bytes(root / "checker.stderr",
            packet["limits"]["checker_output_bytes"])
        if (checker.get("tool", {}).get("exit", {}).get("value") != 0 or
                stdout != b"valid\n" or stderr):
            raise ValueError("strict Carcara verdict is not exact valid")
        gate.verify_file_evidence(packet["proof_path"], local, evidence,
            source_pin=gate.SourcePin(packet["original"]["sha256"],
                                      packet["original"]["bytes"]))
        for label in ("producer", "checker"):
            if not previous._audit_stage(root, packet["identity"], label)["valid"]:
                raise ValueError("retained stage changed during audit")
        _recheck(kind, anchors, identities, local, proof, local_id, proof_id)
        previous.selected_reference_evidence()
        if kind == "selected" and _synthetic_guard(
                synthetic_anchors, reviewed_report_sha) != prerequisite:
            raise ValueError("synthetic prerequisite changed during selected audit")
        if retained is None:
            adjudicated = time.monotonic()
            if adjudicated < checker_finished:
                raise ValueError("adjudication preceded checker cleanup")
        else:
            adjudicated = retained.get("adjudicated_monotonic")
            if (retained.get("state") != "checked-certificate" or
                    retained.get("attempt_deadline_monotonic") != deadline or
                    type(adjudicated) not in (int, float) or
                    not math.isfinite(adjudicated) or adjudicated < checker_finished or
                    previous._bounded_stage_bytes(report_path, REPORT_BYTES) != retained_bytes):
                raise ValueError("retained veriT adjudication contradicts stage evidence")
        result.update(state="checked-certificate", gate_evidence=asdict(evidence),
                      producer_stdout_sha256=hashlib.sha256(raw).hexdigest(),
                      checker_stdout_sha256=hashlib.sha256(stdout).hexdigest(),
                      attempt_deadline_monotonic=deadline,
                      adjudicated_monotonic=adjudicated)
    except Exception as exc:
        result.update(state="negative", reason=f"{type(exc).__name__}:{exc}"[:2048])
    return result


def execute(kind, anchors, synthetic_anchors=None, reviewed_report_sha=None):
    prerequisite = (_synthetic_guard(synthetic_anchors, reviewed_report_sha)
                    if kind == "selected" else None)
    preflight(kind, anchors)
    packet, _, identities = _checked(kind, anchors)
    root = Path(packet["job_root"])
    limits = _limits(packet)
    reservation = supervision.reserve(packet["identity"], root, limits)
    deadline = reservation.created_monotonic + limits.total_seconds
    local = root / "original.smt2"
    failure = None
    evidence = None
    try:
        root.mkdir(mode=0o700)
        (root / "work").mkdir(mode=0o700)
        supervision.sync_dir(root.parent)
        supervision.sync_dir(root)
        _recheck(kind, anchors, identities)
        supervision.stage_original(reservation, packet["original"]["path"], local,
            packet["original"]["bytes"], packet["original"]["sha256"])
        _recheck(kind, anchors, identities, local)
        binding = supervision.predeclare_writable_proof(reservation, PROOF_LIMIT_BYTES)
        producer = supervision.execute_tool(reservation, "producer",
            _stage_argv(packet, "producer", local, binding=binding),
            packet["env"], packet["cwd"], limits,
            output_cap=RAW_CAP_BYTES, deadline=deadline)
        previous._stage_clean(root, packet["identity"], "producer", producer)
        _stage_time(producer, reservation.created_monotonic, deadline)
        _recheck(kind, anchors, identities, local)
        _producer_output(root)
        evidence = gate.gate_file(packet["proof_path"], local,
            source_pin=gate.SourcePin(packet["original"]["sha256"],
                                      packet["original"]["bytes"]), deadline=deadline)
        if evidence.proof_bytes > supervision.proof_room(reservation):
            raise ValueError("producer proof exceeds remaining output allowance")
        proof = _proof_pin(packet, evidence)
        local_id = _pin({**packet["original"], "path": str(local)})
        proof_id = _pin(proof)
        _recheck(kind, anchors, identities, local, proof, local_id, proof_id)
        if time.monotonic() >= deadline:
            raise TimeoutError("veriT total deadline")
        checker = supervision.execute_tool(reservation, "checker",
            _stage_argv(packet, "checker", local, proof), packet["env"], packet["cwd"],
            limits, output_cap=packet["limits"]["checker_output_bytes"], deadline=deadline)
        previous._stage_clean(root, packet["identity"], "checker", checker)
        _stage_time(checker, reservation.created_monotonic, deadline)
        _recheck(kind, anchors, identities, local, proof, local_id, proof_id)
    except Exception as exc:
        failure = f"{type(exc).__name__}:{exc}"[:2048]
    report = audit(kind, anchors, evidence, synthetic_anchors, reviewed_report_sha) if evidence else {
        "identity": packet["identity"], "job_root": str(root), "state": "negative",
        "reason": failure or "proof evidence unavailable"}
    if failure is not None:
        report.update(state="negative", reason=failure)
    if kind == "selected" and report["state"] == "checked-certificate":
        if _synthetic_guard(synthetic_anchors, reviewed_report_sha) != prerequisite:
            report.update(state="negative", reason="synthetic prerequisite changed")
    report.setdefault("attempt_deadline_monotonic", deadline)
    report.setdefault("adjudicated_monotonic", time.monotonic())
    report["audit_report"] = str(previous.report_path(root))
    previous._write_report(root, report)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("preflight-synthetic", "preflight-selected",
                                           "execute-synthetic", "execute-selected",
                                           "audit-synthetic", "audit-selected"))
    parser.add_argument("--reviewed-driver-sha256", required=True)
    parser.add_argument("--reviewed-packet-sha256", required=True)
    parser.add_argument("--reviewed-closure-json", required=True)
    parser.add_argument("--reviewed-synthetic-packet-sha256")
    parser.add_argument("--reviewed-synthetic-report-sha256")
    args = parser.parse_args()
    kind = args.action.split("-")[1]
    closure = json.loads(args.reviewed_closure_json)
    anchors = (args.reviewed_driver_sha256, args.reviewed_packet_sha256, closure)
    synthetic_anchors = None
    if kind == "selected" and args.action != "preflight-selected":
        synthetic_anchors = (args.reviewed_driver_sha256,
                             args.reviewed_synthetic_packet_sha256, closure)
    if args.action.startswith("preflight"):
        result = preflight(kind, anchors)
    elif args.action.startswith("execute"):
        result = execute(kind, anchors, synthetic_anchors,
                         args.reviewed_synthetic_report_sha256)
    else:
        result = audit(kind, anchors, synthetic_anchors=synthetic_anchors,
                       reviewed_report_sha=args.reviewed_synthetic_report_sha256)
    print(json.dumps(result, sort_keys=True))
    return 0 if result["state"] in ("checked-certificate",
                                     "synthetic_preflight_passed_no_launch",
                                     "selected_preflight_passed_no_launch") else 1


if __name__ == "__main__":
    sys.exit(main())
