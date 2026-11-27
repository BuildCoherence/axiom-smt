#!/usr/bin/env python3
"""Execute and audit one source-bound Axiom-SMT Alethe certificate attempt."""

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
import build_receipt
import proof_adjudication
import proof_output_limit
import proof_scratch_limit as scratch
import proof_supervision as supervision
import runtime_elf_closure as runtime


HERE = Path(__file__).resolve().parent
CHECKER_SHA256 = "b8dbd7ae99fdef96c4c2ae57565ea2634d25b04c5f1420982781815244db69f8"
CHECKER_FLAGS = ("--no-color", "check", "--strict-parsing")
CHECKER_MANIFEST = locations.path("${AXIOM_SMT_STATE}/toolchains/verit-toolchain-v1/manifest.json")
SOURCE_CAP = 16_000_000
PROOF_CAP = 4_000_000_000
RAW_CAP = 64 * 1024**2
GATE_OUTPUT_CAP = 1 * 1024**2
CHECKER_OUTPUT_CAP = 1 * 1024**2
SCRATCH_BYTES = scratch.max_scratch_bytes(supervision.METADATA_CEILING_BYTES) - scratch.PROOF_MOUNT_BYTES
SCRATCH_INODES = 8192
ENV = supervision.PROOF_PACKET_ENV
REPORT_BYTES = supervision.METADATA_FILE_BYTES
STAGE_LIMITS = {"gate": {"wall_seconds": 600, "cpu_seconds": 2400}}
LIMITS = supervision.Limits(total_seconds=3100)
GATE_CODE = """import json,sys,time
sys.path.insert(0,'/tmp')
import alethe_gate as gate
proof,source,sha,size=sys.argv[1:]
result=gate.gate_file(proof,source,source_pin=gate.SourcePin(sha,int(size)),limits=gate.FlatGateLimits(proof_bytes=4000000000,raw_and_proof_bytes=4000000000,seconds=590),deadline=time.monotonic()+590)
print(json.dumps(result.__dict__,sort_keys=True))
"""


def _sha(path):
    digest = hashlib.sha256()
    with Path(path).open("rb") as source:
        for block in iter(lambda: source.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


def source_closure():
    files = (Path(__file__), Path(locations.__file__), Path(sys.executable).resolve(), Path(gate.__file__),
             Path(proof_adjudication.__file__),
             Path(build_receipt.__file__),
             Path(runtime.__file__),
             Path(supervision.__file__), Path(proof_output_limit.__file__),
             Path(scratch.__file__), Path(supervision.run.__file__))
    return {str(path): _sha(path) for path in files}


def _pin(item):
    if type(item) is not dict or set(item) != {"path", "bytes", "sha256"}:
        raise ValueError("invalid pinned file")
    path = Path(item["path"])
    if (not path.is_absolute() or type(item["bytes"]) is not int or
            item["bytes"] < 0 or not isinstance(item["sha256"], str) or
            not re.fullmatch(r"[0-9a-f]{64}", item["sha256"])):
        raise ValueError("invalid pinned file")
    return scratch.verify_pinned_input(scratch.ReadOnlyInput(
        path, path, item["bytes"], item["sha256"]))


def _packet(path, packet_sha, driver_sha, reviewed_closure):
    if (not re.fullmatch(r"[0-9a-f]{64}", packet_sha) or
            not re.fullmatch(r"[0-9a-f]{64}", driver_sha) or
            _sha(path) != packet_sha or _sha(__file__) != driver_sha or
            source_closure() != reviewed_closure):
        raise ValueError("packet or driver closure differs from independent review")
    packet = locations.resolve_paths(json.loads(Path(path).read_bytes()))
    if (type(packet) is not dict or set(packet) != {
            "schema", "identity", "job_root", "original", "producer", "build_receipt",
            "source_root", "checker_manifest", "checker", "readelf",
            "producer_runtime_closure", "checker_runtime_closure",
            "producer_flags", "producer_features"} or
            packet["schema"] != "axiom-smt-certificate-v1" or
            packet["producer_features"] != ["proofs"] or
            packet["producer_flags"] != ["--proofs", "--proof-output"] or
            not isinstance(packet["identity"], str) or
            not supervision.IDENTITY.fullmatch(packet["identity"]) or
            Path(packet["job_root"]) != locations.path("${AXIOM_SMT_STATE}/jobs") / packet["identity"] or
            packet["checker_manifest"]["path"] != str(CHECKER_MANIFEST) or
            packet["checker"]["sha256"] != CHECKER_SHA256):
        raise ValueError("unapproved certificate packet")
    if packet["original"]["bytes"] > SOURCE_CAP:
        raise ValueError("original exceeds 16,000,000 bytes")
    if Path(packet["source_root"]) != HERE.parents[2]:
        raise ValueError("source root differs from repository")
    pins = [packet["original"], packet["producer"], packet["build_receipt"],
            packet["checker_manifest"], packet["checker"], packet["readelf"]]
    identities = [_pin(item) for item in pins]
    readelf = Path(packet["readelf"]["path"])
    if readelf != runtime.readelf_tool():
        raise ValueError("readelf identity differs from pinned tool")
    for name in ("producer", "checker"):
        runtime.verify(Path(packet[name]["path"]), packet[f"{name}_runtime_closure"],
                       {"LC_ALL": "C"}, readelf)
    if _sha(path) != packet_sha:
        raise ValueError("packet changed during admission")
    receipt = build_receipt.verify_runtime(Path(packet["source_root"]),
        Path(packet["producer"]["path"]), Path(packet["build_receipt"]["path"]),
        packet["build_receipt"]["sha256"])
    if (receipt["interface"] != "cli" or receipt["proofs"] != "in" or
            receipt["certify"] != "out"):
        raise ValueError("producer requires a proofs-enabled certify-out CLI build")
    manifest = locations.resolve_paths(json.loads(CHECKER_MANIFEST.read_bytes()))
    if (manifest["checker"]["binary"]["sha256"] != CHECKER_SHA256 or
            manifest["checker"]["binary"]["path"] != packet["checker"]["path"] or
            manifest["checker"]["flags"] != [*CHECKER_FLAGS, "PROOF", "ORIGINAL"] or
            manifest["checker"]["revision"] != "394edbb15ba95c47893f1d821fddde7e016af178" or
            {(item.get("resolved_path", item["path"]), item["bytes"], item["sha256"])
             for item in manifest["checker"]["runtime_closure"]} !=
            {(item["path"], item["bytes"], item["sha256"])
             for item in packet["checker_runtime_closure"]}):
        raise ValueError("Carcara 1.1.0 closure differs from pinned manifest")
    return packet, identities


def _input(item, destination=None):
    source = Path(item["path"])
    return scratch.ReadOnlyInput(source, destination or source, item["bytes"], item["sha256"])


def _stage_spec(packet, stage, local, proof=None):
    original = {**packet["original"], "path": str(local)}
    if stage == "producer":
        tool = [packet["producer"]["path"], "--proofs",
                f"--proof-output={scratch.PROOF_DESTINATION}", str(local)]
        inputs = [_input(packet["producer"]), _input(original)]
    elif stage == "gate":
        tool = [str(Path(sys.executable).resolve()), "-c", GATE_CODE, proof["path"],
                str(local), original["sha256"], str(original["bytes"])]
        module = {"path": str(Path(gate.__file__).resolve()),
                  "bytes": Path(gate.__file__).stat().st_size, "sha256": _sha(gate.__file__)}
        parser = {"path": str(Path(proof_adjudication.__file__).resolve()),
                  "bytes": Path(proof_adjudication.__file__).stat().st_size,
                  "sha256": _sha(proof_adjudication.__file__)}
        inputs = [_input(original), _input(proof),
                  _input(module, Path("/tmp/alethe_gate.py")),
                  _input(parser, Path("/tmp/proof_adjudication.py"))]
    elif stage == "checker":
        tool = [packet["checker"]["path"], *CHECKER_FLAGS, proof["path"], str(local)]
        inputs = [_input(packet["checker"]), _input(original), _input(proof)]
    else:
        raise ValueError("invalid certificate stage")
    return tool, inputs


def _stage_argv(packet, stage, local, proof=None, binding=None):
    root = Path(packet["job_root"])
    tool, inputs = _stage_spec(packet, stage, local, proof)
    return scratch.argv_for_stage(stage, tool_argv=tool, readonly_inputs=inputs,
        setup_marker=root / f"{stage}.setup.json", job_root=root,
        scratch_bytes=SCRATCH_BYTES, inode_limit=SCRATCH_INODES,
        metadata_ceiling_bytes=supervision.METADATA_CEILING_BYTES,
        writable_proof=binding)


def _stage_clean(packet, label, record):
    root = Path(packet["job_root"])
    audit = supervision.audit(root / f"{label}.record",
        supervision.LEDGER_ROOT / f"{packet['identity']}.json")
    if (not audit["valid"] or record["failure_category"] is not None or
            record["cleanup"]["failed"] or record["cleanup"]["state"]["pids"] or
            record["cleanup"]["state"]["populated"] is not False):
        raise ValueError(f"{label} stage or owned-scope cleanup failed: {audit['failures']}")
    if label == "gate" and record.get("tool_limits") != STAGE_LIMITS["gate"]:
        raise ValueError("gate stage did not use its bounded resource envelope")
    return audit


def _output(root, label, limit):
    path = root / f"{label}.stdout"
    if path.stat().st_size > limit or (root / f"{label}.stderr").stat().st_size > limit:
        raise ValueError(f"{label} raw output cap")
    return path.read_bytes(), (root / f"{label}.stderr").read_bytes()


def _gate_evidence(root, source, proof):
    stdout, stderr = _output(root, "gate", GATE_OUTPUT_CAP)
    if stderr or len(stdout) > GATE_OUTPUT_CAP:
        raise ValueError("gate emitted unexpected output")
    evidence = gate.FlatGateEvidence(**json.loads(stdout))
    source_pin, proof_pin = supervision.fingerprint(source), supervision.fingerprint(proof)
    if (evidence.schema != "axiom-verit-alethe-gate-v1" or
            evidence.source_sha256 != source_pin["sha256"] or
            evidence.source_bytes != source_pin["bytes"] or
            evidence.proof_sha256 != proof_pin["sha256"] or
            evidence.proof_bytes != proof_pin["bytes"] or evidence.steps < 1):
        raise ValueError("gate evidence does not bind source and proof")
    return evidence


def _retained_record(root, label):
    path = root / f"{label}.record"
    if path.stat().st_size > supervision.METADATA_FILE_BYTES:
        raise ValueError("oversized retained stage record")
    return locations.resolve_paths(json.loads(path.read_bytes()))


def _stage_matches(packet, label, record, local, proof_pin):
    root = Path(packet["job_root"])
    proof = {"path": str(root / "producer.proof"),
             "bytes": proof_pin["bytes"], "sha256": proof_pin["sha256"]}
    request = scratch.parse_stage_argv(record["argv"], allow_existing_marker=True)
    tool, inputs = _stage_spec(packet, label, local, proof)
    binding = request.writable_proof
    if (request.stage != label or request.job_root != str(root) or
            request.setup_marker != str(root / f"{label}.setup.json") or
            request.tool_argv != tool or request.inputs != inputs or
            request.scratch_bytes != SCRATCH_BYTES or
            request.inode_limit != SCRATCH_INODES or
            request.metadata_ceiling != supervision.METADATA_CEILING_BYTES or
            (label == "producer" and (binding is None or
                binding.source != root / "producer.proof" or
                binding.destination != scratch.PROOF_DESTINATION or
                binding.device != proof_pin["device"] or
                binding.inode != proof_pin["inode"] or
                binding.limit != PROOF_CAP + 1)) or
            (label != "producer" and binding is not None) or
            record["env"] != ENV or record["cwd"] != str(root / "work") or
            record["output_cap"] != {"producer": RAW_CAP,
                "gate": GATE_OUTPUT_CAP, "checker": CHECKER_OUTPUT_CAP}[label]):
        raise ValueError(f"{label} tool request changed")


def _stage_identity(packet, label, record, local):
    if (record.get("identity") != packet["identity"] or
            record.get("proof_stage") != label or
            record.get("limits") != json.loads(json.dumps(LIMITS.__dict__)) or
            record.get("local_original") != str(local) or
            record.get("proof_path") != str(Path(packet["job_root"]) / "producer.proof")):
        raise ValueError(f"{label} retained request changed")


def _bound_report(packet, packet_sha, reviewed_closure, identities):
    root = Path(packet["job_root"])
    report_path = root.parent / f"{packet['identity']}.certificate.json"
    reservation_path = supervision.LEDGER_ROOT / f"{packet['identity']}.json"
    report_pin = supervision.fingerprint(report_path)
    reservation_pin = supervision.fingerprint(reservation_path)
    if report_pin["bytes"] > REPORT_BYTES or reservation_pin["bytes"] > REPORT_BYTES:
        raise ValueError("certificate or reservation metadata cap")
    report = locations.resolve_paths(json.loads(report_path.read_bytes()))
    reservation = locations.resolve_paths(json.loads(reservation_path.read_bytes()))
    created = reservation.get("created_monotonic")
    if (reservation.get("identity") != packet["identity"] or
            reservation.get("job_root") != str(root) or
            reservation.get("limits") != json.loads(json.dumps(LIMITS.__dict__)) or
            type(created) not in (int, float) or not math.isfinite(created) or created <= 0):
        raise ValueError("certificate reservation differs from packet")
    deadline = created + LIMITS.total_seconds
    adjudicated = report.get("adjudicated_monotonic")
    if (report.get("schema") != "axiom-smt-certificate-report-v1" or
            report.get("identity") != packet["identity"] or
            report.get("job_root") != str(root) or
            report.get("state") != "checked-certificate" or
            report.get("packet_sha256") != packet_sha or
            report.get("source_closure") != reviewed_closure or
            report.get("input_identities") != identities or
            type(report.get("deadline_monotonic")) not in (int, float) or
            report["deadline_monotonic"] != deadline or
            type(adjudicated) not in (int, float) or
            not math.isfinite(adjudicated) or not created <= adjudicated <= deadline or
            supervision.fingerprint(report_path) != report_pin or
            supervision.fingerprint(reservation_path) != reservation_pin):
        raise ValueError("certificate report is not reservation-bound positive evidence")
    return report, created, deadline


def audit(packet_path, packet_sha, driver_sha, reviewed_closure):
    packet, identities = _packet(packet_path, packet_sha, driver_sha, reviewed_closure)
    root = Path(packet["job_root"])
    report, created, deadline = _bound_report(
        packet, packet_sha, reviewed_closure, identities)
    local, proof = root / "original.smt2", root / "producer.proof"
    source_pin = supervision.fingerprint(local)
    proof_pin = supervision.fingerprint(proof)
    if (source_pin["bytes"] != packet["original"]["bytes"] or
            source_pin["sha256"] != packet["original"]["sha256"] or
            proof_pin != report["proof"] or
            not 0 < proof_pin["bytes"] <= PROOF_CAP):
        raise ValueError("retained source or proof changed")
    records = {label: _retained_record(root, label)
               for label in ("producer", "gate", "checker")}
    for label, record in records.items():
        _stage_identity(packet, label, record, local)
        if _stage_clean(packet, label, record) != report["stages"][label]:
            raise ValueError(f"{label} audit changed")
        _stage_matches(packet, label, record, local, proof_pin)
    if (records["producer"]["started_monotonic"] < created or
            any(record["deadline_monotonic"] != deadline for record in records.values()) or
            records["producer"]["finished_monotonic"] >
            records["gate"]["started_monotonic"] or
            records["gate"]["finished_monotonic"] >
            records["checker"]["started_monotonic"] or
            records["checker"]["finished_monotonic"] > report["adjudicated_monotonic"] or
            report["adjudicated_monotonic"] > report["deadline_monotonic"]):
        raise ValueError("post-exit stage order or deadline changed")
    if _output(root, "producer", RAW_CAP) != (b"unsat\n", b"") or \
            _output(root, "checker", CHECKER_OUTPUT_CAP) != (b"valid\n", b"") or \
            asdict(_gate_evidence(root, local, proof)) != report["gate_evidence"]:
        raise ValueError("retained UNSAT, gate, or strict checker verdict changed")
    if (_packet(packet_path, packet_sha, driver_sha, reviewed_closure)[1] != identities or
            supervision.fingerprint(proof) != proof_pin):
        raise ValueError("certificate inputs changed during audit")
    return report


def execute(packet_path, packet_sha, driver_sha, reviewed_closure):
    packet, identities = _packet(packet_path, packet_sha, driver_sha, reviewed_closure)
    root = Path(packet["job_root"])
    supervision.preflight(root, LIMITS)
    reservation = supervision.reserve(packet["identity"], root, LIMITS)
    deadline = reservation.created_monotonic + LIMITS.total_seconds
    report = {"schema": "axiom-smt-certificate-report-v1", "identity": packet["identity"],
              "job_root": str(root), "packet_sha256": packet_sha,
              "source_closure": reviewed_closure, "input_identities": identities,
              "state": "negative", "stages": {}, "proof": None, "gate_evidence": None}
    try:
        root.mkdir(mode=0o700)
        (root / "work").mkdir(mode=0o700)
        supervision.sync_dir(root.parent)
        supervision.sync_dir(root)
        local = root / "original.smt2"
        supervision.stage_original(reservation, packet["original"]["path"], local,
            packet["original"]["bytes"], packet["original"]["sha256"])
        binding = supervision.predeclare_writable_proof(reservation, PROOF_CAP + 1)
        record = supervision.execute_tool(reservation, "producer",
            _stage_argv(packet, "producer", local, binding=binding), ENV,
            root / "work", LIMITS, output_cap=RAW_CAP, deadline=deadline)
        report["stages"]["producer"] = _stage_clean(packet, "producer", record)
        stdout, stderr = _output(root, "producer", RAW_CAP)
        if stdout != b"unsat\n" or stderr:
            raise ValueError("producer did not emit exact original UNSAT status")
        proof = root / "producer.proof"
        proof_pin = supervision.fingerprint(proof)
        if (not 0 < proof_pin["bytes"] <= PROOF_CAP or
                proof_pin["device"] != binding.device or proof_pin["inode"] != binding.inode or
                proof_pin["bytes"] > supervision.proof_room(reservation)):
            raise ValueError("missing, oversized, or replaced producer proof")
        report["proof"] = proof_pin
        proof_input = {"path": str(proof), "bytes": proof_pin["bytes"],
                       "sha256": proof_pin["sha256"]}
        gate_record = supervision.execute_tool(reservation, "gate",
            _stage_argv(packet, "gate", local, proof_input), ENV,
            root / "work", LIMITS, output_cap=GATE_OUTPUT_CAP, deadline=deadline,
            tool_limits=STAGE_LIMITS["gate"])
        report["stages"]["gate"] = _stage_clean(packet, "gate", gate_record)
        evidence = _gate_evidence(root, local, proof)
        report["gate_evidence"] = asdict(evidence)
        checker_record = supervision.execute_tool(reservation, "checker",
            _stage_argv(packet, "checker", local, proof_input), ENV,
            root / "work", LIMITS, output_cap=CHECKER_OUTPUT_CAP, deadline=deadline)
        report["stages"]["checker"] = _stage_clean(packet, "checker", checker_record)
        if _output(root, "checker", CHECKER_OUTPUT_CAP) != (b"valid\n", b""):
            raise ValueError("Carcara strict checker did not emit exact valid")
        if supervision.fingerprint(proof) != proof_pin:
            raise ValueError("proof changed after checking")
        if _packet(packet_path, packet_sha, driver_sha, reviewed_closure)[1] != identities:
            raise ValueError("source or tool closure changed after checking")
        report["state"] = "checked-certificate"
    except Exception as exc:
        report["reason"] = f"{type(exc).__name__}:{exc}"[:2048]
    report["adjudicated_monotonic"] = time.monotonic()
    report["deadline_monotonic"] = deadline
    report_path = root.parent / f"{packet['identity']}.certificate.json"
    supervision.durable_json(report_path, report)
    if report["state"] == "checked-certificate":
        try:
            audit(packet_path, packet_sha, driver_sha, reviewed_closure)
            if time.monotonic() > deadline:
                raise TimeoutError("certificate outer deadline")
        except Exception as exc:
            report.update(state="negative", reason=f"{type(exc).__name__}:{exc}"[:2048])
            supervision.durable_json(report_path, report, exclusive=False)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("execute", "preflight", "audit"))
    parser.add_argument("--packet", type=Path, required=True)
    parser.add_argument("--reviewed-packet-sha256", required=True)
    parser.add_argument("--reviewed-driver-sha256", required=True)
    parser.add_argument("--reviewed-closure-json", type=Path, required=True)
    args = parser.parse_args()
    closure = locations.resolve_paths(json.loads(args.reviewed_closure_json.read_bytes()))
    if args.action == "preflight":
        packet, _ = _packet(args.packet, args.reviewed_packet_sha256,
            args.reviewed_driver_sha256, closure)
        result = supervision.preflight(Path(packet["job_root"]), LIMITS)
    elif args.action == "execute":
        result = execute(args.packet, args.reviewed_packet_sha256,
            args.reviewed_driver_sha256, closure)
    else:
        result = audit(args.packet, args.reviewed_packet_sha256,
            args.reviewed_driver_sha256, closure)
    print(json.dumps(result, sort_keys=True))
    if args.action == "execute" and result["state"] != "checked-certificate":
        raise SystemExit(1)


if __name__ == "__main__":
    main()
