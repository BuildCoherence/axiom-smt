#!/usr/bin/env python3
"""Supervise and audit fresh selected-binary CPC/Ethos one-shot jobs."""

import argparse
import copy
import hashlib
import json
import os
from pathlib import Path
import locations
import re
import shutil
import stat
import sys

import proof_adjudication as gate
import proof_execution as previous
import proof_scratch_limit as scratch
import proof_supervision as supervision


HERE = Path(__file__).resolve().parent
SYNTHETIC_PACKET = HERE / "proof-adjudication-selected-binary-synthetic-v2.json"
SYNTHETIC_IDENTITY = "checkpoint-028-cpc-ethos-selected-binary-synthetic-v2"
SYNTHETIC_ROOT = locations.path("${AXIOM_SMT_STATE}/jobs") / SYNTHETIC_IDENTITY
SYNTHETIC_KIND = "synthetic-selected-cvc5-cpc-ethos-one-shot"
PREVIOUS_SHA256 = "93d07a88a993ba31a365b66b78615e501ecedde69f1b62723de1b38f4a86fb69"
SYNTHETIC_FIXTURE = HERE / "proof_fixtures/synthetic-qf-uf-unsat.smt2"
SYNTHETIC_SOURCE = {"path": str(SYNTHETIC_FIXTURE), "bytes": 131,
                    "sha256": "56c7751ab0235a2467ffdca3112ef9f235443eb4c2d66272b5682fccf65eab97"}
NIX_PREFIX = Path("/nix/store")


def source_closure():
    sources = previous.source_closure()
    gate.no_link_components(HERE / "proof_selected_execution.py")
    sources[str(HERE / "proof_selected_execution.py")] = gate.digest(__file__)
    return sources


def _source_anchor(reviewed_wrapper_sha256, reviewed_closure):
    actual = source_closure()
    if (not isinstance(reviewed_wrapper_sha256, str) or
            not re.fullmatch(r"[0-9a-f]{64}", reviewed_wrapper_sha256) or
            actual[str(HERE / "proof_selected_execution.py")] != reviewed_wrapper_sha256 or
            actual[str(Path(previous.__file__))] != PREVIOUS_SHA256 or
            actual[str(Path(gate.__file__))] != previous.GATE_SHA256 or
            reviewed_closure != actual):
        raise ValueError("independently reviewed selected proof source closure changed")
    return actual


def _exact_selected(reviewed_selected_packet_sha256):
    if (not isinstance(reviewed_selected_packet_sha256, str) or
            not re.fullmatch(r"[0-9a-f]{64}", reviewed_selected_packet_sha256)):
        raise ValueError("missing independently reviewed selected packet hash")
    gate.no_link_components(gate.PACKET)
    before = gate.digest(gate.PACKET)
    packet, closure = gate.verify_packet(gate.PACKET,
                                         reviewed_driver_sha256=previous.GATE_SHA256)
    if before != reviewed_selected_packet_sha256 or gate.digest(gate.PACKET) != before:
        raise ValueError("selected packet bytes differ from reviewed anchor")
    return packet, closure


def _synthetic_template(selected):
    packet = copy.deepcopy(selected)
    packet["identity"] = SYNTHETIC_IDENTITY
    packet["kind"] = SYNTHETIC_KIND
    packet["job_root"] = str(SYNTHETIC_ROOT)
    packet["cwd"] = str(SYNTHETIC_ROOT / "work")
    packet["proof_path"] = str(SYNTHETIC_ROOT / "checked-proof.cpc")
    packet["original"] = SYNTHETIC_SOURCE
    packet["producer_argv"][-1] = str(SYNTHETIC_ROOT / "original.smt2")
    packet["checker_argv"][-1] = packet["proof_path"]
    return packet


def _exact_packet(kind, reviewed_wrapper_sha256, reviewed_selected_packet_sha256,
                  reviewed_synthetic_packet_sha256, reviewed_closure):
    _source_anchor(reviewed_wrapper_sha256, reviewed_closure)
    selected, closure = _exact_selected(reviewed_selected_packet_sha256)
    if kind == "selected":
        packet = selected
        packet_sha = reviewed_selected_packet_sha256
    elif kind == "synthetic":
        if (not isinstance(reviewed_synthetic_packet_sha256, str) or
                not re.fullmatch(r"[0-9a-f]{64}", reviewed_synthetic_packet_sha256)):
            raise ValueError("missing independently reviewed synthetic packet hash")
        gate.no_link_components(SYNTHETIC_PACKET)
        packet_sha = gate.digest(SYNTHETIC_PACKET)
        packet = locations.resolve_paths(json.loads(SYNTHETIC_PACKET.read_text()))
        if (packet != _synthetic_template(selected) or
                packet_sha != reviewed_synthetic_packet_sha256 or
                gate.digest(SYNTHETIC_PACKET) != packet_sha):
            raise ValueError("synthetic packet differs from selected-binary policy")
        gate.verify_pin(packet["original"])
        if gate.signature_closure(packet) != closure:
            raise ValueError("synthetic signature closure differs from selected")
    else:
        raise ValueError("unapproved proof job kind")
    return packet, closure, packet_sha


def _host_pins(packet):
    pins = [packet["producer"], *packet["dependencies"]]
    if (len(pins) != 11 or any(NIX_PREFIX not in Path(pin["path"]).parents
                               for pin in pins)):
        raise ValueError("selected producer Nix closure drift")
    return [scratch.ReadOnlyInput(Path(pin["path"]),
                                  Path(f"/tmp/selected-cvc5-pin-{index:02d}"),
                                  pin["bytes"], pin["sha256"])
            for index, pin in enumerate(pins)]


def _host_identities(packet):
    identities = []
    for item in _host_pins(packet):
        identity = scratch.verify_pinned_input(item)
        mode = os.stat(item.source, follow_symlinks=False).st_mode
        if not stat.S_ISREG(mode) or mode & 0o222:
            raise ValueError("selected producer closure is writable or nonregular")
        identities.append(identity)
    return identities


def _reverify(kind, anchors, local=None, local_fingerprint=None,
              host_identities=None):
    packet, closure, packet_sha = _exact_packet(kind, *anchors)
    actual_host = _host_identities(packet)
    if host_identities is not None and actual_host != host_identities:
        raise ValueError("selected producer host closure changed")
    if local is not None:
        bound = gate.verify_bound_original(packet, packet["proof_path"])
        if Path(bound["path"]) != local or supervision.fingerprint(local) != local_fingerprint:
            raise ValueError("staged original identity changed")
    return packet, closure, packet_sha, actual_host


def preflight(kind, anchors):
    packet, closure, packet_sha, host = _reverify(kind, anchors)
    root = Path(packet["job_root"])
    if kind == "selected":
        gate.check_unused_job_root(packet)
    else:
        if os.path.lexists(root) or os.path.lexists(previous.report_path(root)):
            raise ValueError("synthetic selected-binary identity already used")
        gate.no_link_components(root.parent)
        if (root.parent.stat().st_uid != os.getuid() or
                shutil.disk_usage(root.parent).free <
                2 * packet["limits"]["method_tree_bytes"]):
            raise ValueError("unowned parent or insufficient proof disk headroom")
    if os.path.lexists(previous.report_path(root)):
        raise ValueError("one-shot audit report already exists")
    limits = previous._limits(packet)
    reference = previous.selected_reference_evidence()
    supervision.preflight(root, limits)
    _reverify(kind, anchors, host_identities=host)
    return {"packet": packet, "closure": closure, "packet_sha256": packet_sha,
            "limits": limits, "job_root": root, "host_identities": host,
            "historical_reference": reference, "source_closure": source_closure()}


def _stage_inputs(packet, closure, stage, local):
    original = previous._input(local, packet["original"]["bytes"],
                               packet["original"]["sha256"])
    if stage == "producer":
        return [original, *_host_pins(packet)]
    if stage != "checker":
        raise ValueError("unapproved proof stage")
    proof = supervision.fingerprint(packet["proof_path"])
    items = [previous._input(packet["checker"]["path"], packet["checker"]["bytes"],
                             packet["checker"]["sha256"]), original,
             previous._input(packet["proof_path"], proof["bytes"], proof["sha256"])]
    items.extend(previous._input(pin["path"], pin["bytes"], pin["sha256"])
                 for pin in packet["signature"]["files"])
    if [str(item.source) for item in items[3:]] != closure["resolved_files"]:
        raise ValueError("checker signature binding order changed")
    return items


def _stage_argv(packet, closure, stage, root, local):
    return scratch.argv_for_stage(stage, tool_argv=packet[f"{stage}_argv"],
        readonly_inputs=_stage_inputs(packet, closure, stage, local),
        setup_marker=root / f"{stage}.setup.json", job_root=root,
        scratch_bytes=previous.SCRATCH_BYTES,
        inode_limit=previous.SCRATCH_INODES,
        metadata_ceiling_bytes=supervision.METADATA_CEILING_BYTES)


def _stage_matches(packet, closure, root, local, label, record):
    request = scratch.parse_stage_argv(record["argv"], allow_existing_marker=True)
    cap = packet["limits"]["raw_and_proof_bytes" if label == "producer"
                           else "checker_output_bytes"]
    if (request.stage != label or Path(request.job_root) != root or
            Path(request.setup_marker) != root / f"{label}.setup.json" or
            request.tool_argv != packet[f"{label}_argv"] or
            request.inputs != _stage_inputs(packet, closure, label, local) or
            request.scratch_bytes != previous.SCRATCH_BYTES or
            request.inode_limit != previous.SCRATCH_INODES or
            request.metadata_ceiling != supervision.METADATA_CEILING_BYTES or
            record["env"] != packet["env"] or record["cwd"] != packet["cwd"] or
            record["output_cap"] != cap or record["local_original"] != str(local) or
            record["proof_path"] != (str(packet["proof_path"]) if label == "checker"
                                     else None)):
        raise ValueError(f"{label} request differs from exact selected-binary packet")


def audit(kind, anchors, reviewed_synthetic_report_sha256=None):
    packet, closure, packet_sha, host = _reverify(kind, anchors)
    root = Path(packet["job_root"])
    result = {"identity": packet["identity"], "job_root": str(root),
              "packet_sha256": packet_sha, "source_closure": source_closure(),
              "host_pin_identities": host,
              "reservation": str(supervision.LEDGER_ROOT / f"{packet['identity']}.json"),
              "state": "inconclusive", "reason": None}
    if kind == "selected":
        try:
            result["synthetic_prerequisite"] = _selected_dispatch_guard(
                anchors, reviewed_synthetic_report_sha256)
        except Exception as exc:
            result.update(state="negative",
                          reason=f"synthetic_prerequisite:{type(exc).__name__}:{exc}"[:2048])
            return result
    if not root.is_dir() or not Path(result["reservation"]).is_file():
        result["reason"] = "reservation_or_job_root_missing"
        return result
    try:
        local = Path(gate.verify_bound_original(packet, packet["proof_path"])["path"])
        original = supervision.fingerprint(local)
        result["local_original"] = original
        producer_path = root / "producer.record"
        if not producer_path.is_file():
            result["reason"] = "producer_record_missing"
            return result
        producer = previous._stage_record(root, "producer")
        _stage_matches(packet, closure, root, local, "producer", producer)
        producer_audit = previous._audit_stage(root, packet["identity"], "producer")
        result["producer_audit"] = producer_audit
        result["producer_failure_category"] = producer.get("failure_category")
        if not producer_audit["valid"] or producer.get("failure_category") is not None:
            result.update(state="negative", reason="producer_supervision_or_tool_failed")
            return result
        previous._bounded_stage_bytes(root / "producer.stderr", 0)
        if not Path(packet["proof_path"]).is_file():
            result["reason"] = "proof_missing_after_clean_producer"
            return result
        proof = previous._read_only_proof(packet, closure, root / "producer.stdout",
                                          packet["proof_path"])
        result["proof"] = proof
        checker_path = root / "checker.record"
        if not checker_path.is_file():
            result["reason"] = "checker_record_missing_after_valid_proof"
            return result
        checker = previous._stage_record(root, "checker")
        _stage_matches(packet, closure, root, local, "checker", checker)
        checker_audit = previous._audit_stage(root, packet["identity"], "checker")
        result["checker_audit"] = checker_audit
        result["checker_failure_category"] = checker.get("failure_category")
        if not checker_audit["valid"] or checker.get("failure_category") is not None:
            result.update(state="negative", reason="checker_supervision_or_tool_failed")
            return result
        stdout = previous._bounded_stage_bytes(root / "checker.stdout",
                 packet["limits"]["checker_output_bytes"])
        stderr = previous._bounded_stage_bytes(root / "checker.stderr",
                 packet["limits"]["checker_output_bytes"])
        previous._checker_evidence(checker, stdout, stderr)
        for label in ("producer", "checker"):
            if not previous._audit_stage(root, packet["identity"], label)["valid"]:
                raise ValueError("retained stage evidence changed during audit")
        _reverify(kind, anchors, local, original, host)
        previous.selected_reference_evidence()
        if kind == "selected" and _selected_dispatch_guard(
                anchors, reviewed_synthetic_report_sha256) != result["synthetic_prerequisite"]:
            raise ValueError("synthetic prerequisite changed during selected audit")
        result.update(state="checked-certificate", reason=None,
                      checker_stdout_sha256=gate.digest(root / "checker.stdout"))
        if kind == "selected":
            result["operational_status"] = "unsat"
        return result
    except Exception as exc:
        result.update(state="negative", reason=f"audit:{type(exc).__name__}:{exc}"[:2048])
        return result


def _selected_dispatch_guard(anchors, reviewed_synthetic_report_sha256):
    if (not isinstance(reviewed_synthetic_report_sha256, str) or
            not re.fullmatch(r"[0-9a-f]{64}", reviewed_synthetic_report_sha256)):
        raise ValueError("missing independently reviewed synthetic report hash")
    path = previous.report_path(SYNTHETIC_ROOT)
    if not path.is_file():
        raise ValueError("selected-binary synthetic certificate report is absent")
    gate.no_link_components(path)
    retained_bytes = previous._bounded_stage_bytes(path, previous.REPORT_BYTES)
    if hashlib.sha256(retained_bytes).hexdigest() != reviewed_synthetic_report_sha256:
        raise ValueError("selected-binary synthetic report differs from reviewed bytes")
    retained = json.loads(retained_bytes)
    independent = audit("synthetic", anchors)
    proof = independent.get("proof", {})
    if (independent.get("state") != "checked-certificate" or
            independent.get("identity") != SYNTHETIC_IDENTITY or
            independent.get("packet_sha256") != anchors[2] or
            independent.get("source_closure") != anchors[3] or
            independent.get("producer_audit", {}).get("valid") is not True or
            independent.get("checker_audit", {}).get("valid") is not True or
            independent.get("producer_failure_category") is not None or
            independent.get("checker_failure_category") is not None or
            not proof.get("proof_steps") or
            set(proof.get("invoked_rules", ())) & gate.TRUST_RULES or
            independent.get("checker_stdout_sha256") !=
            hashlib.sha256(b"correct\n").hexdigest() or
            retained != {**independent, "audit_report": str(path)}):
        raise ValueError("selected-binary synthetic certificate is not independently checked")
    return {"report_sha256": reviewed_synthetic_report_sha256,
            "proof_sha256": proof["proof_sha256"]}


def execute(kind, anchors, reviewed_synthetic_report_sha256=None):
    prerequisite = None
    if kind == "selected":
        prerequisite = _selected_dispatch_guard(anchors, reviewed_synthetic_report_sha256)
    planned = preflight(kind, anchors)
    packet = planned["packet"]
    root = planned["job_root"]
    limits = planned["limits"]
    host = planned["host_identities"]
    reservation = supervision.reserve(packet["identity"], root, limits)
    local = root / "original.smt2"
    deadline = reservation.created_monotonic + limits.total_seconds
    failure = None
    try:
        root.mkdir(mode=0o700)
        (root / "work").mkdir(mode=0o700)
        supervision.sync_dir(root.parent)
        supervision.sync_dir(root)
        packet, closure, _, _ = _reverify(kind, anchors, host_identities=host)
        local_fingerprint = supervision.stage_original(reservation,
            packet["original"]["path"], local, packet["original"]["bytes"],
            packet["original"]["sha256"])
        packet, closure, _, _ = _reverify(kind, anchors, local, local_fingerprint, host)
        producer = supervision.execute_tool(reservation, "producer",
            _stage_argv(packet, closure, "producer", root, local), packet["env"],
            packet["cwd"], limits, output_cap=packet["limits"]["raw_and_proof_bytes"],
            deadline=deadline)
        previous._stage_clean(root, packet["identity"], "producer", producer)
        packet, closure, _, _ = _reverify(kind, anchors, local, local_fingerprint, host)
        room = supervision.proof_room(reservation)
        extracted = gate.extract_proof(root / "producer.stdout", packet["proof_path"],
                                       packet, closure, deadline=deadline)
        if extracted["proof_bytes"] > room:
            raise ValueError("extracted proof exceeds prechecked proof room")
        supervision.declare_proof(reservation, packet["proof_path"])
        packet, closure, _, _ = _reverify(kind, anchors, local, local_fingerprint, host)
        checked = previous._read_only_proof(packet, closure, root / "producer.stdout",
                                            packet["proof_path"], deadline=deadline)
        if (checked["proof_sha256"] != extracted["proof_sha256"] or
                checked["raw_sha256"] != extracted["raw_sha256"]):
            raise ValueError("independent proof bytes differ after extraction")
        checker = supervision.execute_tool(reservation, "checker",
            _stage_argv(packet, closure, "checker", root, local), packet["env"],
            packet["cwd"], limits, output_cap=packet["limits"]["checker_output_bytes"],
            deadline=deadline)
        if checker["failure_category"] is not None:
            raise RuntimeError(f"checker supervision failed: {checker['failure_category']}")
        _reverify(kind, anchors, local, local_fingerprint, host)
    except Exception as exc:
        failure = f"{type(exc).__name__}:{exc}"[:2048]
    try:
        report = audit(kind, anchors, reviewed_synthetic_report_sha256)
    except Exception as exc:
        report = {"identity": packet["identity"], "state": "negative",
                  "reason": f"audit_unavailable:{type(exc).__name__}:{exc}"[:2048],
                  "job_root": str(root)}
    if failure is not None:
        report["execution_failure"] = failure
        if report["state"] == "checked-certificate":
            report.update(state="negative", reason="execution_reported_failure")
            report.pop("operational_status", None)
    if (kind == "selected" and report["state"] == "checked-certificate" and
            report.get("synthetic_prerequisite") != prerequisite):
        report.update(state="negative", reason="synthetic_prerequisite_changed")
        report.pop("operational_status", None)
    report["audit_report"] = str(previous.report_path(root))
    previous._write_report(root, report)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("preflight-synthetic", "preflight-selected",
                                           "execute-synthetic", "execute-selected",
                                           "audit-synthetic", "audit-selected"))
    parser.add_argument("--reviewed-wrapper-sha256", required=True)
    parser.add_argument("--reviewed-selected-packet-sha256", required=True)
    parser.add_argument("--reviewed-synthetic-packet-sha256", required=True)
    parser.add_argument("--reviewed-synthetic-report-sha256")
    parser.add_argument("--reviewed-closure-json", required=True)
    args = parser.parse_args()
    kind = "synthetic" if args.action.endswith("synthetic") else "selected"
    anchors = (args.reviewed_wrapper_sha256, args.reviewed_selected_packet_sha256,
               args.reviewed_synthetic_packet_sha256,
               json.loads(args.reviewed_closure_json))
    if args.action.startswith("preflight"):
        planned = preflight(kind, anchors)
        result = {"state": f"{kind}_preflight_passed_no_launch",
                  "identity": planned["packet"]["identity"],
                  "packet_sha256": planned["packet_sha256"],
                  "source_closure": planned["source_closure"],
                  "historical_reference": planned["historical_reference"]}
    elif args.action.startswith("execute"):
        result = execute(kind, anchors, args.reviewed_synthetic_report_sha256)
    else:
        result = audit(kind, anchors, args.reviewed_synthetic_report_sha256)
    print(json.dumps(result, sort_keys=True))
    return 0 if result["state"] in ("checked-certificate",
                                     "synthetic_preflight_passed_no_launch",
                                     "selected_preflight_passed_no_launch") else 1


if __name__ == "__main__":
    sys.exit(main())
