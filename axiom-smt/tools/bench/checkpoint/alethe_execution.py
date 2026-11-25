#!/usr/bin/env python3
"""Run and re-audit one pinned Alethe/Carcara proof attempt."""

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
TOOLCHAIN = locations.path("${AXIOM_SMT_STATE}/toolchains/alethe-toolchain-v1")
MANIFEST = TOOLCHAIN / "manifest.json"
MANIFEST_SHA256 = "b054bce06d67a9acf646f08b61c042d864fbf718c32187cd4fec0531ab74a6a6"
SMOKE_SHA256 = "87c26ef0e0b4f890e3f16027b3e87e16872897cb2ebff700bba7370b904a728a"
ROOT = locations.path("${AXIOM_SMT_STATE}/jobs")
PACKETS = {kind: HERE / f"alethe-{kind}-execution.json" for kind in ("synthetic", "selected")}
IDENTITIES = {kind: f"checkpoint-028-alethe-carcara-{kind}-v1" for kind in PACKETS}
ORIGINAL = {
    "path": locations.resolve_paths("${AXIOM_SMT_STATE}/jobs/qf-uf-checkpoint-reference-v1/payloads/non-incremental/QF_UF/NEQ/NEQ048_size8.smt2"),
    "bytes": 69955,
    "sha256": gate.ORIGINAL_SHA256,
}
SYNTHETIC = {
    "path": str(TOOLCHAIN / "tiny-uf-predicate.smt2"),
    "bytes": 169,
    "sha256": "59a2a6d6d874d0d6b72c32091a95451b40f6ad432babdaa5d2a2257727d6db00",
}
PRODUCER_FLAGS = ["--dump-proofs", "--proof-format=alethe", "--dag-thresh=0",
                  "--proof-granularity=dsl-rewrite", "--no-proof-allow-trust",
                  "--check-proofs-complete"]
CHECKER_FLAGS = ["--no-color", "check", "--strict-parsing",
                 "--expand-let-bindings", "--allow-int-real-subtyping"]
ENV = {"LANG": "C", "LC_ALL": "C", "PATH": "/usr/bin:/bin"}
SCRATCH_BYTES = 896 * 1024**2
SCRATCH_INODES = 8192
REPORT_BYTES = 64 * 1024


def _sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def source_closure():
    modules = (Path(__file__), Path(locations.__file__), Path(gate.__file__), Path(cpc_gate.__file__),
               Path(previous.__file__),
               Path(supervision.__file__), Path(supervision.proof_output_limit.__file__),
               Path(scratch.__file__), Path(supervision.run.__file__))
    for path in modules:
        cpc_gate.no_link_components(path)
    return {str(path): _sha(path) for path in modules}


def _manifest():
    cpc_gate.no_link_components(MANIFEST)
    if _sha(MANIFEST) != MANIFEST_SHA256:
        raise ValueError("pinned Alethe toolchain manifest changed")
    manifest = locations.resolve_paths(json.loads(MANIFEST.read_bytes()))
    if (_sha(MANIFEST) != MANIFEST_SHA256 or
            manifest["strict_smoke"]["report_sha256"] != SMOKE_SHA256 or
            manifest["strict_smoke"]["producer_flags"] != PRODUCER_FLAGS or
            manifest["strict_smoke"]["checker_flags"] != CHECKER_FLAGS or
            manifest["carcara"]["binary"]["sha256"] !=
            "b8dbd7ae99fdef96c4c2ae57565ea2634d25b04c5f1420982781815244db69f8"):
        raise ValueError("pinned Alethe toolchain policy changed")
    smoke = manifest["artifacts"]["smoke_report"]
    _verify_pin(smoke)
    return manifest


def _verify_pin(pin, destination=None):
    path = Path(pin["path"])
    if "resolved_path" in pin:
        resolved = Path(pin["resolved_path"])
        if path.resolve(strict=True) != resolved:
            raise ValueError("checker dependency symlink changed")
        path = resolved
    return scratch.verify_pinned_input(scratch.ReadOnlyInput(
        path, destination or path, pin["bytes"], pin["sha256"]))


def _expected_packet(kind, manifest):
    root = ROOT / IDENTITIES[kind]
    original = SYNTHETIC if kind == "synthetic" else ORIGINAL
    producer = manifest["cvc5"]["binary"]
    checker = manifest["carcara"]["binary"]
    return {
        "schema": "axiom-alethe-execution-v1",
        "kind": kind,
        "identity": IDENTITIES[kind],
        "job_root": str(root),
        "cwd": str(root / "work"),
        "original": original,
        "proof_path": str(root / "checked-proof.alethe"),
        "producer": producer,
        "checker": checker,
        "checker_dependencies": [dict(path=item["path"],
                                      resolved_path=item["resolved_path"],
                                      bytes=item["bytes"], sha256=item["sha256"])
                                 for item in manifest["carcara"]["runtime_closure"]
                                 if item["path"] != checker["path"]],
        "producer_revision": manifest["cvc5"]["commit"],
        "checker_revision": manifest["carcara"]["commit"],
        "toolchain_manifest_sha256": MANIFEST_SHA256,
        "strict_smoke_sha256": SMOKE_SHA256,
        "producer_argv": [producer["path"], *PRODUCER_FLAGS, str(root / "original.smt2")],
        "checker_argv": [checker["path"], *CHECKER_FLAGS,
                         str(root / "checked-proof.alethe"), str(root / "original.smt2")],
        "env": ENV,
        "limits": {
            "physical_cores": [0, 1, 2, 3],
            "wall_seconds_each": 1200,
            "cpu_seconds_each": 4800,
            "memory_bytes_each": 30_000_000_000,
            "raw_and_proof_bytes": 4 * 1024**3,
            "checker_output_bytes": 64 * 1024**2,
            "method_tree_bytes": 5 * 1024**3,
            "total_seconds": 2500,
        },
    }


def _checked(kind, anchors):
    if kind not in PACKETS:
        raise ValueError("unapproved Alethe attempt")
    wrapper_sha, packet_sha, reviewed_closure = anchors
    closure = source_closure()
    if (not isinstance(wrapper_sha, str) or not re.fullmatch(r"[0-9a-f]{64}", wrapper_sha) or
            closure[str(Path(__file__))] != wrapper_sha or reviewed_closure != closure):
        raise ValueError("Alethe source closure differs from independent review")
    manifest = _manifest()
    path = PACKETS[kind]
    cpc_gate.no_link_components(path)
    before = _sha(path)
    packet = locations.resolve_paths(json.loads(path.read_bytes()))
    if (not isinstance(packet_sha, str) or not re.fullmatch(r"[0-9a-f]{64}", packet_sha) or
            before != packet_sha or _sha(path) != before or
            packet != _expected_packet(kind, manifest)):
        raise ValueError("Alethe packet differs from independently reviewed policy")
    pins = [packet["original"], packet["producer"], packet["checker"],
            *packet["checker_dependencies"]]
    identities = [_verify_pin(pin) for pin in pins]
    if (len(packet["checker_dependencies"]) != 4 or
            any(pin["path"].startswith("/tmp/") for pin in packet["checker_dependencies"])):
        raise ValueError("unapproved checker runtime closure")
    return packet, before, identities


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
        raise ValueError("Alethe resource policy changed")
    return limits


def _recheck(kind, anchors, identities, local=None, proof=None,
             local_identity=None, proof_identity=None):
    packet, packet_sha, current = _checked(kind, anchors)
    if current != identities:
        raise ValueError("Alethe source or tool identity changed")
    if local is not None:
        _verify_pin(packet["original"])
        local_pin = {**packet["original"], "path": str(local)}
        actual = _verify_pin(local_pin)
        if local_identity is not None and actual != local_identity:
            raise ValueError("staged source identity changed")
    if proof is not None:
        actual = _verify_pin(proof)
        if proof_identity is not None and actual != proof_identity:
            raise ValueError("staged proof identity changed")
    return packet, packet_sha


def _input(pin):
    path = Path(pin["path"])
    return scratch.ReadOnlyInput(path, path, pin["bytes"], pin["sha256"])


def _stage_inputs(packet, stage, local, proof=None):
    local_pin = {**packet["original"], "path": str(local)}
    if stage == "producer":
        return [_input(packet["producer"]), _input(local_pin)]
    if stage != "checker" or proof is None:
        raise ValueError("unapproved Alethe stage")
    return [_input(packet["checker"]), _input(local_pin), _input(proof)]


def _stage_argv(packet, stage, local, proof=None):
    root = Path(packet["job_root"])
    return scratch.argv_for_stage(stage, tool_argv=packet[f"{stage}_argv"],
        readonly_inputs=_stage_inputs(packet, stage, local, proof),
        setup_marker=root / f"{stage}.setup.json", job_root=root,
        scratch_bytes=SCRATCH_BYTES, inode_limit=SCRATCH_INODES,
        metadata_ceiling_bytes=supervision.METADATA_CEILING_BYTES)


def _stage_matches(packet, stage, local, proof, record):
    root = Path(packet["job_root"])
    request = scratch.parse_stage_argv(record["argv"], allow_existing_marker=True)
    cap = packet["limits"]["raw_and_proof_bytes" if stage == "producer"
                           else "checker_output_bytes"]
    if (request.stage != stage or Path(request.job_root) != root or
            Path(request.setup_marker) != root / f"{stage}.setup.json" or
            request.tool_argv != packet[f"{stage}_argv"] or
            request.inputs != _stage_inputs(packet, stage, local, proof) or
            request.scratch_bytes != SCRATCH_BYTES or request.inode_limit != SCRATCH_INODES or
            request.metadata_ceiling != supervision.METADATA_CEILING_BYTES or
            record["env"] != packet["env"] or record["cwd"] != packet["cwd"] or
            record["output_cap"] != cap or record["local_original"] != str(local) or
            record["proof_path"] != (packet["proof_path"] if stage == "checker" else None)):
        raise ValueError(f"{stage} request differs from reviewed Alethe packet")


def _proof_pin(packet, evidence):
    return {"path": packet["proof_path"], "bytes": evidence.proof_bytes,
            "sha256": evidence.proof_sha256}


def _report_path(packet):
    return previous.report_path(packet["job_root"])


def _reservation_deadline(packet, reservation):
    retained = json.loads(previous._bounded_stage_bytes(
        reservation, supervision.METADATA_FILE_BYTES))
    created = retained.get("created_monotonic")
    if (retained.get("identity") != packet["identity"] or
            retained.get("job_root") != packet["job_root"] or
            retained.get("limits") != json.loads(json.dumps(_limits(packet).__dict__)) or
            type(created) not in (int, float) or not math.isfinite(created) or created <= 0):
        raise ValueError("Alethe reservation time or policy changed")
    return created, created + packet["limits"]["total_seconds"]


def _stage_time(record, created, deadline):
    started = record.get("started_monotonic")
    finished = record.get("finished_monotonic")
    if (any(type(value) not in (int, float) or not math.isfinite(value)
            for value in (started, finished)) or
            not created <= started <= finished <= deadline or
            record.get("deadline_monotonic") != deadline):
        raise ValueError("Alethe stage crossed total deadline")
    return finished


def _before_deadline(deadline):
    if time.monotonic() >= deadline:
        raise TimeoutError("Alethe total deadline")


def preflight(kind, anchors):
    packet, packet_sha, identities = _checked(kind, anchors)
    root = Path(packet["job_root"])
    if (os.path.lexists(root) or os.path.lexists(_report_path(packet)) or
            os.path.lexists(supervision.LEDGER_ROOT / f"{packet['identity']}.json")):
        raise ValueError("Alethe attempt identity already used")
    reference = previous.selected_reference_evidence()
    limits = _limits(packet)
    premises, _ = gate._source_premises(packet["original"]["path"],
        gate.SourcePin(packet["original"]["sha256"], packet["original"]["bytes"]),
        gate.GateLimits(), time.monotonic() + gate.GateLimits().seconds)
    supervision.preflight(root, limits)
    _recheck(kind, anchors, identities)
    return {"state": f"{kind}_preflight_passed_no_launch", "identity": packet["identity"],
            "packet_sha256": packet_sha, "source_closure": source_closure(),
            "historical_reference": reference, "source_premises": len(premises),
            "tool_identities": identities}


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
        created, historical_deadline = _reservation_deadline(packet, reservation)
        prerequisite = (_synthetic_guard(synthetic_anchors, reviewed_report_sha)
                        if kind == "selected" else None)
        retained = None
        retained_bytes = None
        if evidence is None:
            retained_bytes = previous._bounded_stage_bytes(_report_path(packet), REPORT_BYTES)
            retained = json.loads(retained_bytes)
            evidence = gate.GateEvidence(**retained["gate_evidence"])
        local = root / "original.smt2"
        pin = gate.SourcePin(packet["original"]["sha256"], packet["original"]["bytes"])
        proof_pin = _proof_pin(packet, evidence)
        local_identity = _verify_pin({**packet["original"], "path": str(local)})
        proof_identity = _verify_pin(proof_pin)
        _recheck(kind, anchors, identities, local, proof_pin,
                 local_identity, proof_identity)
        producer = previous._stage_record(root, "producer")
        _stage_matches(packet, "producer", local, None, producer)
        producer_audit = previous._audit_stage(root, packet["identity"], "producer")
        result["producer_audit"] = producer_audit
        result["producer_failure_category"] = producer["failure_category"]
        if not producer_audit["valid"] or producer["failure_category"] is not None:
            raise ValueError("producer stage failed independent audit")
        producer_finished = _stage_time(producer, created, historical_deadline)
        previous._bounded_stage_bytes(root / "producer.stderr", 0)
        gate.verify_evidence(root / "producer.stdout", local, packet["proof_path"],
                             evidence, source_pin=pin)
        checker = previous._stage_record(root, "checker")
        _stage_matches(packet, "checker", local, proof_pin, checker)
        checker_audit = previous._audit_stage(root, packet["identity"], "checker")
        result["checker_audit"] = checker_audit
        result["checker_failure_category"] = checker["failure_category"]
        if not checker_audit["valid"] or checker["failure_category"] is not None:
            raise ValueError("checker stage failed independent audit")
        checker_finished = _stage_time(checker, created, historical_deadline)
        if checker["started_monotonic"] < producer_finished:
            raise ValueError("checker started before producer cleanup")
        stdout = previous._bounded_stage_bytes(root / "checker.stdout",
                                                packet["limits"]["checker_output_bytes"])
        stderr = previous._bounded_stage_bytes(root / "checker.stderr",
                                                packet["limits"]["checker_output_bytes"])
        if (checker.get("tool", {}).get("exit", {}).get("value") != 0 or
                stdout != b"valid\n" or stderr):
            raise ValueError("strict Carcara verdict is not exact valid")
        gate.verify_evidence(root / "producer.stdout", local, packet["proof_path"],
                             evidence, source_pin=pin)
        for label in ("producer", "checker"):
            if not previous._audit_stage(root, packet["identity"], label)["valid"]:
                raise ValueError("retained stage changed during audit")
        _recheck(kind, anchors, identities, local, proof_pin,
                 local_identity, proof_identity)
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
                    retained.get("attempt_deadline_monotonic") != historical_deadline or
                    type(adjudicated) not in (int, float) or
                    not math.isfinite(adjudicated) or adjudicated < checker_finished or
                    previous._bounded_stage_bytes(_report_path(packet), REPORT_BYTES) !=
                    retained_bytes):
                raise ValueError("retained Alethe adjudication contradicts stage evidence")
        result.update(state="checked-certificate", gate_evidence=asdict(evidence),
                      checker_stdout_sha256=hashlib.sha256(stdout).hexdigest(),
                      attempt_deadline_monotonic=historical_deadline,
                      adjudicated_monotonic=adjudicated)
    except Exception as exc:
        result.update(state="negative", reason=f"{type(exc).__name__}:{exc}"[:2048])
    return result


def _synthetic_guard(anchors, reviewed_report_sha):
    if not isinstance(reviewed_report_sha, str) or not re.fullmatch(r"[0-9a-f]{64}", reviewed_report_sha):
        raise ValueError("missing independently reviewed synthetic report SHA-256")
    packet, _, _ = _checked("synthetic", anchors["synthetic"])
    path = _report_path(packet)
    if not path.is_file():
        raise ValueError("synthetic certificate report is absent")
    if _sha(path) != reviewed_report_sha:
        raise ValueError("synthetic report differs from independent review")
    retained = json.loads(previous._bounded_stage_bytes(path, REPORT_BYTES))
    independent = audit("synthetic", anchors["synthetic"])
    if (independent["state"] != "checked-certificate" or
            retained != {**independent, "audit_report": str(path)}):
        raise ValueError("synthetic certificate fails retained independent audit")
    return {"report_sha256": reviewed_report_sha,
            "proof_sha256": independent["gate_evidence"]["proof_sha256"]}


def execute(kind, anchors, synthetic_anchors=None, reviewed_report_sha=None):
    if kind == "selected":
        prerequisite = _synthetic_guard(synthetic_anchors, reviewed_report_sha)
    else:
        prerequisite = None
    planned = preflight(kind, anchors)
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
        producer = supervision.execute_tool(reservation, "producer",
            _stage_argv(packet, "producer", local), packet["env"], packet["cwd"], limits,
            output_cap=packet["limits"]["raw_and_proof_bytes"], deadline=deadline)
        previous._stage_clean(root, packet["identity"], "producer", producer)
        _stage_time(producer, reservation.created_monotonic, deadline)
        _recheck(kind, anchors, identities, local)
        room = supervision.proof_room(reservation)
        if room <= 0:
            raise ValueError("no room for extracted Alethe proof")
        evidence = gate.gate(root / "producer.stdout", local, packet["proof_path"],
                             source_pin=gate.SourcePin(packet["original"]["sha256"],
                                                       packet["original"]["bytes"]),
                             deadline=deadline)
        if evidence.proof_bytes > room:
            raise ValueError("Alethe proof exceeds retained room")
        supervision.declare_proof(reservation, packet["proof_path"])
        proof_pin = _proof_pin(packet, evidence)
        local_identity = _verify_pin({**packet["original"], "path": str(local)})
        proof_identity = _verify_pin(proof_pin)
        _recheck(kind, anchors, identities, local, proof_pin,
                 local_identity, proof_identity)
        gate.verify_evidence(root / "producer.stdout", local, packet["proof_path"],
                             evidence, source_pin=gate.SourcePin(packet["original"]["sha256"],
                                                                 packet["original"]["bytes"]),
                             deadline=deadline)
        _recheck(kind, anchors, identities, local, proof_pin,
                 local_identity, proof_identity)
        _before_deadline(deadline)
        checker = supervision.execute_tool(reservation, "checker",
            _stage_argv(packet, "checker", local, proof_pin), packet["env"], packet["cwd"],
            limits, output_cap=packet["limits"]["checker_output_bytes"], deadline=deadline)
        _stage_time(checker, reservation.created_monotonic, deadline)
        _recheck(kind, anchors, identities, local, proof_pin,
                 local_identity, proof_identity)
        if checker["failure_category"] is not None:
            raise RuntimeError(f"checker supervision failed: {checker['failure_category']}")
        gate.verify_evidence(root / "producer.stdout", local, packet["proof_path"],
                             evidence, source_pin=gate.SourcePin(packet["original"]["sha256"],
                                                                 packet["original"]["bytes"]))
    except Exception as exc:
        failure = f"{type(exc).__name__}:{exc}"[:2048]
    report = audit(kind, anchors, evidence, synthetic_anchors,
                   reviewed_report_sha) if evidence is not None else {
        "identity": packet["identity"], "job_root": str(root), "state": "negative",
        "reason": failure or "proof evidence unavailable"}
    if failure is not None:
        report.update(state="negative", reason=failure)
    if kind == "selected" and report["state"] == "checked-certificate":
        if _synthetic_guard(synthetic_anchors, reviewed_report_sha) != prerequisite:
            report.update(state="negative", reason="synthetic prerequisite changed")
    report.setdefault("attempt_deadline_monotonic", deadline)
    report.setdefault("adjudicated_monotonic", time.monotonic())
    report["audit_report"] = str(_report_path(packet))
    previous._write_report(root, report)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("preflight-synthetic", "preflight-selected",
                                           "execute-synthetic", "execute-selected",
                                           "audit-synthetic", "audit-selected"))
    parser.add_argument("--reviewed-wrapper-sha256", required=True)
    parser.add_argument("--reviewed-packet-sha256", required=True)
    parser.add_argument("--reviewed-closure-json", required=True)
    parser.add_argument("--reviewed-synthetic-packet-sha256")
    parser.add_argument("--reviewed-synthetic-report-sha256")
    args = parser.parse_args()
    kind = args.action.split("-")[1]
    closure = json.loads(args.reviewed_closure_json)
    anchors = (args.reviewed_wrapper_sha256, args.reviewed_packet_sha256, closure)
    synthetic_anchors = None
    if kind == "selected" and args.action in ("execute-selected", "audit-selected"):
        synthetic_anchors = {"synthetic": (args.reviewed_wrapper_sha256,
            args.reviewed_synthetic_packet_sha256, closure)}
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
