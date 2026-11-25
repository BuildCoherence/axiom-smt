#!/usr/bin/env python3
"""Reserve and audit source-bound veriT certificates without replaying a producer."""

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
import proof_adjudication as parser
import proof_execution as evidence_io
import proof_scratch_limit as scratch
import proof_supervision as supervision
import verit_execution as verit


HERE = Path(__file__).resolve().parent
ROOT = locations.path("${AXIOM_SMT_STATE}/jobs")
KINDS = ("synthetic-producer", "synthetic-certificate", "selected-certificate")
IDENTITIES = {
    "synthetic-producer": "checkpoint-028-verit-certificate-synthetic-producer-v3",
    "synthetic-certificate": "checkpoint-028-verit-certificate-synthetic-check-v2",
    "selected-certificate": "checkpoint-028-verit-certificate-selected-check-v1",
}
PACKETS = {kind: HERE / f"verit-certificate-{kind}.json" for kind in KINDS}
OLD_SYNTHETIC_PROOF = {"bytes": 888,
    "sha256": "2d9437c65f415805f39177558b5b3db576c65688ad01dc14b1239e27beb3ed05"}
SELECTED_ROOT = ROOT / "checkpoint-028-verit-carcara-selected-v1"
SELECTED_REPORT_SHA256 = "d607a1c55c1253cd7f7624d64584f33608332e1934de5a44387074460c7acc07"
SELECTED_PRODUCER_RECORD_SHA256 = "da32c15cb15879c83d200f33f111465708546882293296f72ac84b5b28e114c2"
SELECTED_PROOF = {"bytes": 1_714_324_256,
    "sha256": "03ad3df6ab532e254e41375243425dfec53b8f1464d1740868e67cc9965cc300",
    "device": 28, "inode": 1_595_280}
SOURCE = {"bytes": 69_955, "sha256": gate.ORIGINAL_SHA256,
          "device": 28, "inode": 1_591_069}
SOURCE_REFERENCE = verit.ORIGINAL["path"]


def _sha(path):
    digest = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


def source_closure():
    files = (Path(__file__), Path(locations.__file__), Path(gate.__file__), Path(parser.__file__),
             Path(evidence_io.__file__), Path(verit.__file__),
             Path(supervision.__file__), Path(supervision.proof_output_limit.__file__),
             Path(scratch.__file__), Path(supervision.run.__file__))
    for path in files:
        parser.no_link_components(path)
    return {str(path): _sha(path) for path in files}


def _root(kind):
    return ROOT / IDENTITIES[kind]


def _original(kind):
    if kind.startswith("synthetic"):
        return {"path": str(verit.SYNTHETIC), "bytes": verit.SYNTHETIC_BYTES,
                "sha256": verit.SYNTHETIC_SHA256}
    return {"path": str(SELECTED_ROOT / "original.smt2"), **SOURCE}


def _proof(kind):
    if kind.startswith("synthetic"):
        return {"path": str(_root("synthetic-producer") / "producer.proof"),
                **OLD_SYNTHETIC_PROOF}
    return {"path": str(SELECTED_ROOT / "producer.proof"), **SELECTED_PROOF}


def _expected_packet(kind, manifest):
    root = _root(kind)
    checker = manifest["checker"]["binary"]
    producer = manifest["producer"]["binary"]
    packet = {
        "schema": "axiom-verit-certificate-v1", "kind": kind,
        "identity": IDENTITIES[kind], "job_root": str(root), "cwd": str(root / "work"),
        "original": _original(kind), "proof": _proof(kind),
        "checker": checker,
        "checker_dependencies": [
            {key: item[key] for key in ("path", "resolved_path", "bytes", "sha256")}
            for item in manifest["checker"]["runtime_closure"]
            if item["path"] != checker["path"]],
        "checker_revision": manifest["checker"]["revision"],
        "toolchain_manifest_sha256": verit.MANIFEST_SHA256,
        "checker_argv": [checker["path"], *verit.CHECKER_FLAGS,
                         _proof(kind)["path"], str(root / "original.smt2")],
        "env": verit.ENV,
        "limits": {"physical_cores": [0, 1, 2, 3], "wall_seconds_each": 1200,
                   "cpu_seconds_each": 4800, "memory_bytes_each": 30_000_000_000,
                   "combined_input_proof_bytes": 4 * 1024**3,
                   "checker_output_bytes": supervision.CHECKER_OUTPUT_BYTES,
                   "method_tree_bytes": 5 * 1024**3, "total_seconds": 2500,
                   "scratch_bytes": verit.SCRATCH_BYTES,
                   "scratch_inodes": verit.SCRATCH_INODES},
        "reservation_rule": "fresh O_EXCL root, ledger and external report; checker reads pinned source and proof only",
        "cleanup_rule": "owned checker scope empty and reaped before report",
        "failure_rule": "any source, proof, stage, verdict, cap, identity, cleanup or audit mismatch is negative",
    }
    if kind == "synthetic-producer":
        packet.update(producer=producer,
            producer_dependencies=[item["pin"] for item in manifest["producer"]["runtime_closure"]],
            producer_revision="veriT 2026.05",
            proof_destination=str(scratch.PROOF_DESTINATION),
            producer_argv=[producer["path"], *verit.PRODUCER_FLAGS_PREFIX,
                           f"--proof={scratch.PROOF_DESTINATION}",
                           *verit.PRODUCER_FLAGS_SUFFIX, str(root / "original.smt2")],
            raw_stream_bytes=verit.RAW_CAP_BYTES,
            proof_file_limit_bytes=verit.PROOF_LIMIT_BYTES)
    if kind == "selected-certificate":
        packet["historical"] = {
            "negative_report": {"path": str(evidence_io.report_path(SELECTED_ROOT)),
                                "sha256": SELECTED_REPORT_SHA256},
            "producer_record": {"path": str(SELECTED_ROOT / "producer.record"),
                                "sha256": SELECTED_PRODUCER_RECORD_SHA256},
            "source_reference": SOURCE_REFERENCE,
            "original_producer_identity": "checkpoint-028-verit-carcara-selected-v1"}
    return packet


def _pin(item):
    return verit._pin(item)


def _historical(packet):
    if packet["kind"] != "selected-certificate":
        return None
    old = packet["historical"]
    for key in ("negative_report", "producer_record"):
        path = Path(old[key]["path"])
        parser.no_link_components(path)
        if _sha(path) != old[key]["sha256"]:
            raise ValueError("selected v1 evidence changed")
    report = locations.resolve_paths(json.loads(Path(old["negative_report"]["path"]).read_bytes()))
    if report.get("state") != "negative":
        raise ValueError("selected v1 negative report changed")
    producer = evidence_io._stage_record(SELECTED_ROOT, "producer")
    if (producer.get("identity") != old["original_producer_identity"] or
            producer.get("proof_stage") != "producer" or
            producer.get("failure_category") is not None or
            producer.get("worker_error") is not None or
            producer.get("tree_error") is not None or
            producer.get("tool", {}).get("exit", {}).get("value") != 0 or
            producer.get("cleanup", {}).get("failed") is not False or
            producer.get("cleanup", {}).get("state", {}).get("populated") is not False or
            producer.get("counted_output", {}).get("success") is not True or
            not producer.get("affinity_samples") or
            any(row.get("affinity") != [0, 1, 2, 3]
                for row in producer["affinity_samples"]) or
            producer.get("writable_proof", {}).get("device") != SELECTED_PROOF["device"] or
            producer.get("writable_proof", {}).get("inode") != SELECTED_PROOF["inode"] or
            producer.get("writable_proof", {}).get("bytes") != SELECTED_PROOF["bytes"] or
            evidence_io._bounded_stage_bytes(SELECTED_ROOT / "producer.stdout", 16) !=
                b"unsat\n" or
            evidence_io._bounded_stage_bytes(SELECTED_ROOT / "producer.stderr", 0) != b""):
        raise ValueError("selected v1 producer record changed or failed")
    reference = _pin({"path": old["source_reference"],
                      "bytes": SOURCE["bytes"], "sha256": SOURCE["sha256"]})
    return {"negative_report_sha256": SELECTED_REPORT_SHA256,
            "producer_record_sha256": SELECTED_PRODUCER_RECORD_SHA256,
            "producer_record_status": "pinned_clean_producer_record",
            "source_reference": reference}


def _checked(kind, anchors, *, require_proof=True):
    if kind not in KINDS:
        raise ValueError("unapproved certificate kind")
    driver_sha, packet_sha, reviewed_closure = anchors
    closure = source_closure()
    if (not isinstance(driver_sha, str) or not re.fullmatch(r"[0-9a-f]{64}", driver_sha) or
            closure[str(Path(__file__))] != driver_sha or closure != reviewed_closure):
        raise ValueError("certificate source closure differs from independent review")
    manifest = verit._manifest()
    path = PACKETS[kind]
    parser.no_link_components(path)
    before = _sha(path)
    packet = locations.resolve_paths(json.loads(path.read_bytes()))
    if (before != packet_sha or _sha(path) != before or
            packet != _expected_packet(kind, manifest)):
        raise ValueError("certificate packet differs from independent review")
    pins = [packet["original"], packet["checker"],
            *packet["checker_dependencies"]]
    if kind == "synthetic-producer":
        pins += [packet["producer"], *packet["producer_dependencies"]]
    if require_proof:
        pins.append(packet["proof"])
    identities = {item["path"]: _pin(item) for item in pins}
    for name in ("original", "proof"):
        item = packet[name]
        if kind == "selected-certificate" or name == "original":
            expected = {key: item[key] for key in ("device", "inode") if key in item}
            if any(identities[item["path"]][key] != value for key, value in expected.items()):
                raise ValueError(f"{name} inode changed")
    historical = _historical(packet)
    return packet, before, identities, historical


def _limits(packet):
    limits = supervision.Limits()
    value = packet["limits"]
    if (list(limits.physical_cores) != value["physical_cores"] or
            limits.wall_seconds != value["wall_seconds_each"] or
            limits.cpu_seconds != value["cpu_seconds_each"] or
            limits.memory_bytes != value["memory_bytes_each"] or
            limits.tree_bytes != value["method_tree_bytes"] or
            limits.total_seconds != value["total_seconds"] or
            value["checker_output_bytes"] != supervision.CHECKER_OUTPUT_BYTES or
            value["combined_input_proof_bytes"] != supervision.PRODUCER_RAW_PROOF_BYTES or
            value["scratch_bytes"] != verit.SCRATCH_BYTES or
            value["scratch_inodes"] != verit.SCRATCH_INODES or
            packet["original"]["bytes"] + packet["proof"]["bytes"] >
                value["combined_input_proof_bytes"]):
        raise ValueError("certificate resource policy changed")
    return limits


def _report_path(packet):
    return evidence_io.report_path(packet["job_root"])


def _recheck(kind, anchors, identities, *, require_proof=True):
    packet, _, current, _ = _checked(kind, anchors, require_proof=require_proof)
    if current != identities:
        raise ValueError("certificate input identity changed")
    return packet


def _unused(packet):
    root = Path(packet["job_root"])
    if (os.path.lexists(root) or os.path.lexists(_report_path(packet)) or
            os.path.lexists(supervision.LEDGER_ROOT / f"{packet['identity']}.json")):
        raise ValueError("certificate identity already spent")


def _synthetic_guard(anchors, reviewed_sha):
    packet, _, _, _ = _checked("synthetic-producer", anchors["producer"])
    report = _report_path(packet)
    if _sha(report) != reviewed_sha or audit_producer(anchors["producer"])["state"] != "qualified":
        raise ValueError("synthetic producer has no reviewed positive report")
    certificate, _, _, _ = _checked("synthetic-certificate", anchors["certificate"])
    report = _report_path(certificate)
    if (_sha(report) != anchors["reviewed_certificate_report_sha256"] or
            audit_certificate("synthetic-certificate", anchors["certificate"])["state"] !=
                "checked-certificate"):
        raise ValueError("synthetic certificate has no reviewed positive report")
    return {"producer_report_sha256": reviewed_sha,
            "certificate_report_sha256": anchors["reviewed_certificate_report_sha256"]}


def preflight(kind, anchors, synthetic=None):
    packet, packet_sha, identities, historical = _checked(
        kind, anchors, require_proof=kind != "synthetic-producer")
    _unused(packet)
    if kind == "selected-certificate":
        if synthetic is None:
            raise ValueError("selected certificate lacks synthetic qualification")
        qualification = _synthetic_guard(synthetic, synthetic["reviewed_producer_report_sha256"])
        reference = evidence_io.selected_reference_evidence()
    else:
        qualification = None
        reference = None
    limits = _limits(packet)
    source_pin = gate.SourcePin(packet["original"]["sha256"],
                                packet["original"]["bytes"])
    gate._source_premises(packet["original"]["path"], source_pin,
                          gate.GateLimits(), time.monotonic() + gate.GateLimits().seconds)
    host = supervision.preflight(packet["job_root"], limits)
    _recheck(kind, anchors, identities, require_proof=kind != "synthetic-producer")
    return {"state": f"{kind}_preflight_passed_no_launch", "identity": packet["identity"],
            "packet_sha256": packet_sha, "source_closure": source_closure(),
            "tool_identities": identities, "historical": historical,
            "synthetic": qualification, "historical_reference": reference,
            "host": host}


def _stage_argv(packet, stage, local, *, binding=None):
    root = Path(packet["job_root"])
    inputs = [verit._input(packet[stage]),
              verit._input({**packet["original"], "path": str(local)})]
    if stage == "checker":
        inputs.append(verit._input(packet["proof"]))
    return scratch.argv_for_stage(stage, tool_argv=packet[f"{stage}_argv"],
        readonly_inputs=inputs, setup_marker=root / f"{stage}.setup.json",
        job_root=root, scratch_bytes=verit.SCRATCH_BYTES,
        inode_limit=verit.SCRATCH_INODES,
        metadata_ceiling_bytes=supervision.METADATA_CEILING_BYTES,
        writable_proof=binding)


def _stage_matches(packet, record, stage):
    root = Path(packet["job_root"])
    local = root / "original.smt2"
    request = scratch.parse_stage_argv(record["argv"], allow_existing_marker=True)
    inputs = [verit._input(packet[stage]),
              verit._input({**packet["original"], "path": str(local)})]
    if stage == "checker":
        inputs.append(verit._input(packet["proof"]))
    if (request.stage != stage or Path(request.job_root) != root or
            Path(request.setup_marker) != root / f"{stage}.setup.json" or
            request.tool_argv != packet[f"{stage}_argv"] or
            request.inputs != inputs or
            request.scratch_bytes != verit.SCRATCH_BYTES or
            request.inode_limit != verit.SCRATCH_INODES or
            request.metadata_ceiling != supervision.METADATA_CEILING_BYTES or
            record["env"] != packet["env"] or
            record["cwd"] != packet["cwd"] or
            record["output_cap"] != (packet["raw_stream_bytes"] if stage == "producer"
                                     else packet["limits"]["checker_output_bytes"]) or
            record["local_original"] != str(local) or
            record["proof_path"] !=
                (str(root / "producer.proof") if stage == "producer" else None)):
        raise ValueError("certificate stage differs from reviewed packet")
    if stage == "producer":
        binding = request.writable_proof
        if (binding is None or binding.source != root / "producer.proof" or
                binding.destination != scratch.PROOF_DESTINATION or
                binding.limit != packet["proof_file_limit_bytes"]):
            raise ValueError("synthetic producer proof binding changed")
    elif request.writable_proof is not None:
        raise ValueError("certificate checker has writable proof binding")


def _reservation_deadline(packet):
    root = Path(packet["job_root"])
    path = supervision.LEDGER_ROOT / f"{packet['identity']}.json"
    reservation = json.loads(evidence_io._bounded_stage_bytes(
        path, supervision.METADATA_FILE_BYTES))
    created = reservation.get("created_monotonic")
    if (reservation.get("identity") != packet["identity"] or
            reservation.get("job_root") != str(root) or
            reservation.get("limits") != json.loads(json.dumps(_limits(packet).__dict__)) or
            type(created) not in (int, float) or not math.isfinite(created)):
        raise ValueError("certificate reservation changed")
    return created, created + packet["limits"]["total_seconds"]


def _stage_time(record, created, deadline):
    started, finished = record.get("started_monotonic"), record.get("finished_monotonic")
    if (any(type(value) not in (int, float) or not math.isfinite(value)
            for value in (started, finished)) or
            not created <= started <= finished <= deadline or
            record.get("deadline_monotonic") != deadline):
        raise ValueError("certificate stage crossed total deadline")
    return finished


def _gate(packet, local, deadline):
    return gate.gate_file(packet["proof"]["path"], local,
        source_pin=gate.SourcePin(packet["original"]["sha256"],
                                  packet["original"]["bytes"]), deadline=deadline)


def _audit(kind, anchors):
    packet, packet_sha, identities, historical = _checked(kind, anchors)
    root = Path(packet["job_root"])
    result = {"identity": packet["identity"], "packet_sha256": packet_sha,
              "source_closure": source_closure(), "job_root": str(root),
              "historical": historical, "state": "negative", "reason": None}
    try:
        created, deadline = _reservation_deadline(packet)
        local = root / "original.smt2"
        local_id = _pin({**packet["original"], "path": str(local)})
        record = evidence_io._stage_record(root, "producer" if kind ==
                                           "synthetic-producer" else "checker")
        stage = "producer" if kind == "synthetic-producer" else "checker"
        _stage_matches(packet, record, stage)
        stage_audit = evidence_io._audit_stage(root, packet["identity"], stage)
        if not stage_audit["valid"] or record["failure_category"] is not None:
            raise ValueError("certificate stage failed independent supervision audit")
        finished = _stage_time(record, created, deadline)
        if kind == "synthetic-producer":
            stdout = evidence_io._bounded_stage_bytes(root / "producer.stdout", 16)
            stderr = evidence_io._bounded_stage_bytes(root / "producer.stderr", 0)
            if stdout != b"unsat\n" or stderr != b"":
                raise ValueError("synthetic producer status differs from exact unsat")
        else:
            stdout = evidence_io._bounded_stage_bytes(root / "checker.stdout", 64)
            stderr = evidence_io._bounded_stage_bytes(root / "checker.stderr", 0)
            if (stdout != b"valid\n" or stderr != b"" or
                    record.get("tool", {}).get("exit", {}).get("value") != 0):
                raise ValueError("certificate checker verdict differs from exact valid")
        observed = _gate(packet, local, deadline)
        if ((observed.proof_bytes, observed.proof_sha256) !=
                (packet["proof"]["bytes"], packet["proof"]["sha256"])):
            raise ValueError("certificate structural proof pin differs")
        if (_pin({**packet["original"], "path": str(local)}) != local_id or
                _recheck(kind, anchors, identities) != packet):
            raise ValueError("certificate source or proof changed")
        retained_path = _report_path(packet)
        retained = None
        if retained_path.is_file():
            retained = json.loads(evidence_io._bounded_stage_bytes(
                retained_path, evidence_io.REPORT_BYTES))
        adjudicated = retained.get("adjudicated_monotonic") if retained else time.monotonic()
        if (type(adjudicated) not in (int, float) or
                not finished <= adjudicated <= deadline):
            raise ValueError("certificate adjudication time changed")
        result.update(state="qualified" if stage == "producer" else "checked-certificate",
            gate_evidence=asdict(observed), stage_audit=stage_audit,
            stage_record_sha256=_sha(root / f"{stage}.record"),
            stdout_sha256=hashlib.sha256(stdout).hexdigest(),
            attempt_deadline_monotonic=deadline,
            adjudicated_monotonic=adjudicated)
        if retained is not None:
            expected = {**result, "audit_report": str(retained_path)}
            if retained != expected:
                raise ValueError("retained certificate report contradicts evidence")
    except Exception as exc:
        result.update(state="negative", reason=f"{type(exc).__name__}:{exc}"[:2048])
    return result


def audit_producer(anchors):
    return _audit("synthetic-producer", anchors)


def audit_certificate(kind, anchors):
    if kind not in ("synthetic-certificate", "selected-certificate"):
        raise ValueError("checker-only audit requires certificate kind")
    return _audit(kind, anchors)


def execute(kind, anchors, synthetic=None):
    if kind == "selected-certificate":
        preflight(kind, anchors, synthetic)
    else:
        preflight(kind, anchors)
    packet, _, identities, _ = _checked(kind, anchors,
        require_proof=kind != "synthetic-producer")
    root = Path(packet["job_root"])
    limits = _limits(packet)
    reservation = supervision.reserve(packet["identity"], root, limits)
    deadline = reservation.created_monotonic + limits.total_seconds
    failure = None
    try:
        root.mkdir(mode=0o700)
        (root / "work").mkdir(mode=0o700)
        supervision.sync_dir(root.parent)
        supervision.sync_dir(root)
        _recheck(kind, anchors, identities, require_proof=kind != "synthetic-producer")
        local = root / "original.smt2"
        supervision.stage_original(reservation, packet["original"]["path"], local,
            packet["original"]["bytes"], packet["original"]["sha256"])
        _recheck(kind, anchors, identities, require_proof=kind != "synthetic-producer")
        stage = "producer" if kind == "synthetic-producer" else "checker"
        binding = (supervision.predeclare_writable_proof(
            reservation, packet["proof_file_limit_bytes"]) if stage == "producer" else None)
        record = supervision.execute_tool(reservation, stage,
            _stage_argv(packet, stage, local, binding=binding), packet["env"],
            packet["cwd"], limits,
            output_cap=(packet["raw_stream_bytes"] if stage == "producer" else
                        packet["limits"]["checker_output_bytes"]), deadline=deadline)
        evidence_io._stage_clean(root, packet["identity"], stage, record)
        _stage_time(record, reservation.created_monotonic, deadline)
        _checked(kind, anchors)
        _gate(packet, local, deadline)
    except Exception as exc:
        failure = f"{type(exc).__name__}:{exc}"[:2048]
    report = None
    if failure is None:
        try:
            report = _audit(kind, anchors)
        except Exception as exc:
            failure = f"{type(exc).__name__}:{exc}"[:2048]
    if report is None:
        report = {"identity": packet["identity"],
                  "packet_sha256": _sha(PACKETS[kind]),
                  "source_closure": source_closure(), "job_root": str(root),
                  "historical": None, "state": "negative", "reason": failure}
    if kind == "selected-certificate" and report["state"] == "checked-certificate":
        try:
            _synthetic_guard(synthetic, synthetic["reviewed_producer_report_sha256"])
        except Exception as exc:
            report.update(state="negative", reason=f"synthetic_changed:{exc}"[:2048])
    report.setdefault("attempt_deadline_monotonic", deadline)
    report.setdefault("adjudicated_monotonic", time.monotonic())
    report["audit_report"] = str(_report_path(packet))
    evidence_io._write_report(root, report)
    return report


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("action", choices=("preflight-synthetic-producer",
        "execute-synthetic-producer", "audit-synthetic-producer",
        "preflight-synthetic-certificate", "execute-synthetic-certificate",
        "audit-synthetic-certificate", "preflight-selected-certificate",
        "execute-selected-certificate", "audit-selected-certificate"))
    cli.add_argument("--reviewed-driver-sha256", required=True)
    cli.add_argument("--reviewed-packet-sha256", required=True)
    cli.add_argument("--reviewed-closure-json", required=True)
    cli.add_argument("--reviewed-synthetic-producer-packet-sha256")
    cli.add_argument("--reviewed-synthetic-producer-report-sha256")
    cli.add_argument("--reviewed-synthetic-certificate-packet-sha256")
    cli.add_argument("--reviewed-synthetic-certificate-report-sha256")
    args = cli.parse_args()
    verb, kind = args.action.split("-", 1)
    closure = json.loads(args.reviewed_closure_json)
    anchor = (args.reviewed_driver_sha256, args.reviewed_packet_sha256, closure)
    synthetic = {"producer": (args.reviewed_driver_sha256,
                               args.reviewed_synthetic_producer_packet_sha256, closure),
                 "certificate": (args.reviewed_driver_sha256,
                                 args.reviewed_synthetic_certificate_packet_sha256, closure),
                 "reviewed_producer_report_sha256":
                     args.reviewed_synthetic_producer_report_sha256,
                 "reviewed_certificate_report_sha256":
                     args.reviewed_synthetic_certificate_report_sha256}
    if verb == "preflight":
        result = preflight(kind, anchor, synthetic if kind == "selected-certificate" else None)
    elif verb == "execute":
        result = execute(kind, anchor, synthetic if kind == "selected-certificate" else None)
    elif kind == "synthetic-producer":
        result = audit_producer(anchor)
    else:
        result = audit_certificate(kind, anchor)
    print(json.dumps(result, sort_keys=True))
    return 0 if result["state"] in ("qualified", "checked-certificate") or result[
        "state"].endswith("_preflight_passed_no_launch") else 1


if __name__ == "__main__":
    sys.exit(main())
