#!/usr/bin/env python3
"""Inventory exact-original CLI and native no-solve admission."""

import argparse
from collections import Counter, defaultdict
import hashlib
import json
import os
from pathlib import Path
import shutil
import sys
import time

HERE = Path(__file__).resolve().parent
BENCH = HERE.parent
CHECKPOINT = BENCH / "checkpoint"
sys.path.insert(0, str(BENCH))
sys.path.insert(0, str(CHECKPOINT))

import paired_preflight  # noqa: E402
import run  # noqa: E402
from checkpoint import build_receipt, proof_output_limit, selection  # noqa: E402
from full_corpus import execution, preflight  # noqa: E402

TEMPLATE = HERE / "full-protocol-template.json"
LEGACY_ATTESTATION = "${AXIOM_SMT_STATE}/jobs/qf-uf-checkpoint-attestation-v7/inventory.json"
ATTESTATION_PIN = CHECKPOINT / "selected-attestation-pin-v2.json"
ARCHIVE_SHA256 = selection.SOURCE_PINS["archive"]
CASE_COUNT = 7503
MODES = ("compiled-out", "compiled-in-disabled", "enabled")
STAGES = ("cli-out", "cli-in-disabled", "cli-enabled", "compile-out", "compile-in",
          "prepare-out", "prepare-in-disabled", "prepare-enabled")
TRANSCRIPT_CAP_BYTES = 256 * 1024 * 1024
CASE_CPU_SECONDS = 80
CASE_WALL_SECONDS = 120
CASE_MEMORY_BYTES = 30_000_000_000
CASE_OUTER_SECONDS = 125
BATCH_WALL_SECONDS = 7200
CAMPAIGN_WALL_SECONDS = 120_000
MINIMUM_LAUNCH_SECONDS = CASE_OUTER_SECONDS + 5
MINIMUM_BATCH_SECONDS = MINIMUM_LAUNCH_SECONDS + 10
CORES = (0, 1, 2, 3)
SAMPLE_SEED = "axiom-no-solve-audit-2026-09-28-v1"


def sha(payload):
    return hashlib.sha256(payload).hexdigest()


def digest(path):
    value = hashlib.sha256()
    with Path(path).open("rb") as source:
        for block in iter(lambda: source.read(1024 * 1024), b""):
            value.update(block)
    return value.hexdigest()


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def strict_json(payload):
    return paired_preflight.strict_json(payload)


def read_file(path):
    require(path.is_file() and not path.is_symlink(), f"missing or linked file: {path}")
    return path.read_bytes()


def durable_json(path, value):
    parent = path.parent
    require(parent.is_dir() and not parent.is_symlink() and not path.exists(),
            f"unsafe or occupied output: {path}")
    payload = (json.dumps(value, sort_keys=True, separators=(",", ":")) + "\n").encode()
    with path.open("xb") as output:
        output.write(payload)
        output.flush()
        os.fsync(output.fileno())
    execution.fsync_directory(parent)
    return sha(payload)


def replace_json(path, value):
    temporary = path.with_name(f".{path.name}.{os.getpid()}.tmp")
    require(not temporary.exists(), "inventory staging path occupied")
    payload = (json.dumps(value, sort_keys=True, separators=(",", ":")) + "\n").encode()
    with temporary.open("xb") as output:
        output.write(payload)
        output.flush()
        os.fsync(output.fileno())
    temporary.replace(path)
    execution.fsync_directory(path.parent)
    return sha(payload)


def append_event(path, event):
    payload = (json.dumps(event, sort_keys=True, separators=(",", ":")) + "\n").encode()
    with path.open("ab") as output:
        output.write(payload)
        output.flush()
        os.fsync(output.fileno())
    execution.fsync_directory(path.parent)


def budget_state(root, reserved_count):
    path = root / "budget.jsonl"
    legacy = reserved_count
    allocated = 0
    previous = None
    count = 0
    if path.exists():
        require(not path.is_symlink(), "linked admission budget ledger")
        for count, line in enumerate(path.read_bytes().splitlines(keepends=True), 1):
            require(line.endswith(b"\n"), f"incomplete budget event {count}")
            event = strict_json(line)
            require(type(event) is dict and set(event) == {
                    "kind", "ordinal", "previous_sha256", "legacy_reserved",
                    "allocation_seconds", "campaign_limit_seconds"}
                    and event["kind"] == "batch-reserve"
                    and event["ordinal"] == count
                    and event["previous_sha256"] == previous
                    and type(event["legacy_reserved"]) is int
                    and 0 <= event["legacy_reserved"] <= reserved_count
                    and type(event["allocation_seconds"]) is int
                    and MINIMUM_BATCH_SECONDS <= event["allocation_seconds"] <= BATCH_WALL_SECONDS
                    and event["campaign_limit_seconds"] == CAMPAIGN_WALL_SECONDS,
                    f"admission budget event {count} differs")
            if count == 1:
                legacy = event["legacy_reserved"]
            require(event["legacy_reserved"] == legacy,
                    "admission legacy budget count changed")
            allocated += event["allocation_seconds"]
            require(legacy * CASE_OUTER_SECONDS + allocated <= CAMPAIGN_WALL_SECONDS,
                    "admission campaign budget exceeded")
            previous = sha(line)
    return {"legacy_reserved": legacy, "allocated_seconds": allocated,
            "remaining_seconds": CAMPAIGN_WALL_SECONDS - legacy * CASE_OUTER_SECONDS - allocated,
            "events": count, "ledger_sha256": digest(path) if path.exists() else None,
            "previous_sha256": previous}


def reserve_budget(root, reserved_count, requested, case_limit):
    require(MINIMUM_BATCH_SECONDS <= requested <= BATCH_WALL_SECONDS,
            "batch wall outside bounded policy")
    state = budget_state(root, reserved_count)
    requested = min(requested, case_limit * MINIMUM_LAUNCH_SECONDS + 10 if case_limit else requested)
    allocation = min(requested, state["remaining_seconds"])
    if allocation < MINIMUM_BATCH_SECONDS:
        return None
    append_event(root / "budget.jsonl", {
        "kind": "batch-reserve", "ordinal": state["events"] + 1,
        "previous_sha256": state["previous_sha256"],
        "legacy_reserved": state["legacy_reserved"],
        "allocation_seconds": allocation,
        "campaign_limit_seconds": CAMPAIGN_WALL_SECONDS})
    require(budget_state(root, reserved_count)["events"] == state["events"] + 1,
            "admission budget reservation not durable")
    return allocation


def verify_template():
    raw = read_file(TEMPLATE)
    require(sha(raw) == preflight.TEMPLATE_SHA256, "frozen full-corpus template differs")
    template = strict_json(raw)
    cases = template["cases"]
    require(len(cases) == CASE_COUNT and len({row["case_id"] for row in cases}) == CASE_COUNT
            and len({row["identity"] for row in cases}) == CASE_COUNT,
            "full-corpus case denominator differs")
    return template


def verify_attestation_population(attestation, selection_bytes, manifest_bytes):
    require(attestation["schema"] == "axiom-smt-selected-attestation-v1"
            and attestation["complete"] is True
            and attestation["selection_sha256"] == sha(selection_bytes)
            and attestation["manifest_sha256"] == sha(manifest_bytes),
            "selected admission seal source pins differ")
    selected = strict_json(selection_bytes)["cases"]
    traced = strict_json(manifest_bytes)["cases"]
    selected_by_id = {case["case_id"]: case for case in selected}
    traced_by_id = {case["case_id"]: case for case in traced}
    case_ids = {f"checkpoint-{ordinal:03d}" for ordinal in range(1, 69)}
    require(len(selected) == len(traced) == len(case_ids)
            and set(selected_by_id) == set(traced_by_id) == case_ids,
            "selected admission seal case population differs")
    for case_id in case_ids:
        source = selected_by_id[case_id]
        trace = traced_by_id[case_id]
        require(source["identity"] == trace["identity"]
                and source["sha256"] == trace["original_sha256"]
                and (trace["status"] == "preflight-incomplete") ==
                (case_id == "checkpoint-061"),
                f"selected admission seal source differs: {case_id}")
    rows = attestation["rows"]
    keys = {(row["case_id"], row["mode"]) for row in rows}
    expected_keys = {(case_id, mode) for case_id in case_ids for mode in MODES}
    require(len(rows) == len(expected_keys) and keys == expected_keys,
            "selected admission seal case/mode matrix differs")
    expected_counts = {"matched": 201, "malformed": 3, "unsupported": 0,
                       "stopped/no-snapshot": 0, "implementation-error": 0}
    require(attestation["counts"] == expected_counts
            and dict(Counter(row["category"] for row in rows)) ==
            {"matched": 201, "malformed": 3},
            "selected admission seal category counts differ")
    for row in rows:
        source = selected_by_id[row["case_id"]]
        expected_category = "malformed" if row["case_id"] == "checkpoint-061" else "matched"
        require(row["identity"] == source["identity"]
                and row["original_sha256"] == source["sha256"]
                and row["category"] == expected_category,
                f"selected admission seal case result differs: {row['case_id']} {row['mode']}")


def verify_builds(paths, attestation_path, pin_path):
    require(attestation_path.is_absolute() and pin_path.is_absolute(),
            "selected admission seal paths must be absolute")
    pin = strict_json(read_file(pin_path))["inventory_sha256"]
    attestation_bytes = read_file(attestation_path)
    require(sha(attestation_bytes) == pin, "selected admission seal differs")
    attestation = strict_json(attestation_bytes)
    verify_attestation_population(attestation, read_file(CHECKPOINT / "selection.json"),
                                  read_file(CHECKPOINT / "traces-v2" / "manifest.json"))
    representative = {row["mode"]: row for row in attestation["rows"]
                      if row["case_id"] == "checkpoint-001"}
    require(set(representative) == set(MODES), "selected build representatives missing")
    expected = {
        "cli-out": ("compiled-out", "cli_binary_sha256", "cli_build_receipt_sha256", "cli", "out"),
        "cli-in": ("enabled", "cli_binary_sha256", "cli_build_receipt_sha256", "cli", "in"),
        "native-out": ("compiled-out", "native_binary_sha256", "native_build_receipt_sha256", "native", "out"),
        "native-in": ("enabled", "native_binary_sha256", "native_build_receipt_sha256", "native", "in"),
    }
    result = {}
    for name, (mode, binary_key, receipt_key, interface, proofs) in expected.items():
        binary, receipt = paths[name]
        require(binary.is_absolute() and receipt.is_absolute(), f"{name} paths must be absolute")
        required = representative[mode]
        require(digest(binary) == required[binary_key]
                and digest(receipt) == required[receipt_key], f"{name} selected build pin differs")
        record = build_receipt.verify_runtime(HERE.parents[2], binary, receipt, required[receipt_key])
        require(record["interface"] == interface and record["proofs"] == proofs
                and record["certify"] == "out",
                f"{name} interface, proof feature, or certify mode differs")
        result[name] = {"binary": str(binary), "binary_sha256": required[binary_key],
                        "receipt": str(receipt), "receipt_sha256": required[receipt_key]}
    return pin, result


def revision_state(root):
    raw = read_file(root / "packet.json")
    packet = strict_json(raw)
    require(packet["schema"] in ("axiom-no-solve-admission-packet-v1",
                                 "axiom-no-solve-admission-packet-v2") and
            packet["case_count"] == CASE_COUNT and
            packet["template_sha256"] == preflight.TEMPLATE_SHA256 and
            packet["archive_sha256"] == ARCHIVE_SHA256,
            "base admission packet differs")
    if packet["schema"] == "axiom-no-solve-admission-packet-v1":
        attestation_path = preflight.full_protocol.resolve_paths(LEGACY_ATTESTATION)
        attestation_pin_path = str(ATTESTATION_PIN)
        attestation_sha256 = packet["v7_attestation_sha256"]
    else:
        attestation_path = packet["attestation_path"]
        attestation_pin_path = packet["attestation_pin_path"]
        attestation_sha256 = packet["attestation_sha256"]
        require(all(type(path) is str and Path(path).is_absolute()
                    for path in (attestation_path, attestation_pin_path)) and
                type(attestation_sha256) is str and len(attestation_sha256) == 64 and
                all(character in "0123456789abcdef" for character in attestation_sha256),
                "base admission attestation fields differ")
    base_sha = sha(raw)
    state = {**packet, "attestation_path": attestation_path,
             "attestation_pin_path": attestation_pin_path,
             "attestation_sha256": attestation_sha256,
             "revision_sha256": base_sha}
    revisions = root / "revisions.jsonl"
    if revisions.exists():
        require(not revisions.is_symlink(), "linked admission revision ledger")
        for ordinal, line in enumerate(revisions.read_bytes().splitlines(keepends=True), 1):
            require(line.endswith(b"\n"), f"incomplete admission revision {ordinal}")
            event = strict_json(line)
            require(type(event) is dict and set(event) == {
                    "schema", "packet_sha256", "previous_sha256", "harness_sha256",
                    "attestation_path", "attestation_pin_path", "attestation_sha256", "builds"}
                    and event["schema"] == "axiom-no-solve-admission-revision-v1"
                    and event["packet_sha256"] == base_sha
                    and event["previous_sha256"] == state["revision_sha256"]
                    and all(type(event[key]) is str and Path(event[key]).is_absolute()
                            for key in ("attestation_path", "attestation_pin_path"))
                    and all(type(event[key]) is str and len(event[key]) == 64 and
                            all(character in "0123456789abcdef" for character in event[key])
                            for key in ("harness_sha256", "attestation_sha256"))
                    and type(event["builds"]) is dict and set(event["builds"]) ==
                    {"cli-out", "cli-in", "native-out", "native-in"},
                    f"admission revision {ordinal} differs")
            for name, build in event["builds"].items():
                require(type(build) is dict and set(build) == {
                    "binary", "binary_sha256", "receipt", "receipt_sha256"}
                    and Path(build["binary"]).is_absolute()
                    and Path(build["receipt"]).is_absolute()
                    and all(type(build[key]) is str and len(build[key]) == 64 for key in
                            ("binary_sha256", "receipt_sha256")),
                    f"admission revision {ordinal} {name} build fields differ")
            state.update({key: event[key] for key in (
                "harness_sha256", "attestation_path", "attestation_pin_path",
                "attestation_sha256", "builds")})
            state["revision_sha256"] = sha(line)
    return state


def append_revision(root, *, attestation=None, pin_path=None, paths=None):
    require(root.is_absolute() and root.is_dir() and not root.is_symlink(),
            "unsafe admission root")
    cases = verify_template()["cases"]
    reserved, finished = ledger_state(root, cases)
    state = revision_state(root)
    if paths is not None:
        require(attestation is not None and pin_path is not None,
                "build refresh requires an independently pinned attestation")
        attestation_sha, builds = verify_builds(paths, attestation, pin_path)
        attestation_path = str(attestation)
        attestation_pin_path = str(pin_path)
    else:
        require(attestation is None and pin_path is None,
                "attestation refresh requires all four build paths")
        attestation_sha, builds = state["attestation_sha256"], state["builds"]
        attestation_path = state["attestation_path"]
        attestation_pin_path = state["attestation_pin_path"]
    event = {"schema": "axiom-no-solve-admission-revision-v1",
             "packet_sha256": digest(root / "packet.json"),
             "previous_sha256": state["revision_sha256"],
             "harness_sha256": digest(__file__),
             "attestation_path": attestation_path,
             "attestation_pin_path": attestation_pin_path,
             "attestation_sha256": attestation_sha, "builds": builds}
    require(any(state[key] != event[key] for key in (
        "harness_sha256", "attestation_path", "attestation_pin_path",
        "attestation_sha256", "builds")), "admission revision changes nothing")
    append_event(root / "revisions.jsonl", event)
    revised = revision_state(root)
    require(revised["harness_sha256"] == digest(__file__), "admission revision not effective")
    inventory = outcome_counts(cases, reserved, finished, root)
    replace_json(root / "inventory.json", inventory)
    print(json.dumps({"revision_sha256": revised["revision_sha256"],
                      "revisions_ledger_sha256": digest(root / "revisions.jsonl"),
                      "inventory_sha256": digest(root / "inventory.json"),
                      "counts": inventory["counts"]}, sort_keys=True))


def audit_samples(cases):
    chosen = {}
    def rank(case):
        return sha(f"{SAMPLE_SEED}|{case['identity']}".encode()), case["identity"]
    for case in cases:
        for key in (("family", case["family"]),
                    ("status-size", case["status_label"], case["size_bin"])):
            if key not in chosen or rank(case) < rank(chosen[key]):
                chosen[key] = case
    return sorted({case["case_id"] for case in chosen.values()})


def prepare(root, paths, attestation, pin_path):
    require(root.is_absolute() and Path("/tmp") in root.parents and not root.exists(),
            "new absolute /tmp inventory root required")
    template = verify_template()
    pin, builds = verify_builds(paths, attestation, pin_path)
    require(digest(selection.ARCHIVE) == ARCHIVE_SHA256, "QF_UF archive differs")
    root.mkdir(mode=0o700)
    packet = {"schema": "axiom-no-solve-admission-packet-v2",
              "template_sha256": preflight.TEMPLATE_SHA256,
              "archive_sha256": ARCHIVE_SHA256,
              "attestation_path": str(attestation),
              "attestation_pin_path": str(pin_path),
              "attestation_sha256": pin,
              "harness_sha256": digest(__file__),
              "builds": builds,
              "limits": {"child_transcript_bytes": TRANSCRIPT_CAP_BYTES,
                         "case_cpu_seconds": CASE_CPU_SECONDS,
                         "case_wall_seconds": CASE_WALL_SECONDS,
                         "case_memory_bytes": CASE_MEMORY_BYTES,
                         "case_outer_seconds": CASE_OUTER_SECONDS,
                         "batch_wall_seconds": BATCH_WALL_SECONDS,
                         "cores": list(CORES)},
              "audit_sample_ids": audit_samples(template["cases"]),
              "case_count": CASE_COUNT}
    durable_json(root / "packet.json", packet)
    preflight._archive_and_payloads(template, root)
    (root / "runs").mkdir(mode=0o700)
    execution.fsync_directory(root)
    print(json.dumps({"root": str(root), "cases": CASE_COUNT,
                      "audit_samples": len(packet["audit_sample_ids"]),
                      "packet_sha256": digest(root / "packet.json")}, sort_keys=True))


def capture_anomalies(events):
    anomalies = []
    for event in events:
        kind = event[0]
        if kind == "event" and event[2] != "accepted":
            anomalies.append({"ordinal": int(event[1]), "kind": event[2],
                              "command": bytes.fromhex(event[3]).decode("utf-8"),
                              "detail": bytes.fromhex(event[7]).decode("utf-8"),
                              "source_hex": event[8]})
        elif kind == "gap":
            anomalies.append({"ordinal": int(event[1]), "kind": "gap",
                              "label": bytes.fromhex(event[2]).decode("utf-8"),
                              "detail": bytes.fromhex(event[3]).decode("utf-8")})
    return anomalies


def classify_capture(anomalies, state, returncode, stderr):
    if not anomalies and state == "complete" and returncode == 0 and not stderr:
        return "complete-capture"
    if any(item["kind"] == "gap" and item.get("label", "").startswith("reader-")
           for item in anomalies):
        return "malformed-source"
    if any(item["kind"] == "unsupported" or item.get("detail", "").startswith((
            "unsupported-", "elaborate.unsupported.", "definition.unsupported-", "depth-exceeded@",
            "elaborate.depth-exceeded@", "definition.depth-exceeded@",
            "elaborate.expansion-depth-exceeded@", "elaborate.expansion-node-limit-exceeded@"))
           for item in anomalies):
        return "unsupported-public-input"
    if any(item.get("command") == "set-info" and
           bytes.fromhex(item.get("source_hex", "")) == b'(set-info :category "academic")' and
           item.get("detail", "").startswith("invalid-value@") for item in anomalies):
        return "malformed-source"
    if any(item["kind"] in ("stopped", "result-dependent") for item in anomalies):
        return "no-snapshot"
    if any(item["kind"] == "rejected" for item in anomalies):
        return "source-rejected-unadjudicated"
    return "capture-fault"


def run_stage(job, name, argv):
    directory = job / name
    directory.mkdir(mode=0o700)
    stdout = directory / "stdout.raw"
    stderr = directory / "stderr.raw"
    marker = directory / "result.json"
    result = proof_output_limit.run(argv, stdout, stderr, marker, TRANSCRIPT_CAP_BYTES)
    out, err = read_file(stdout), read_file(stderr)
    require(result == strict_json(read_file(marker)) and
            result["stdout"] == {"bytes": len(out), "sha256": sha(out)} and
            result["stderr"] == {"bytes": len(err), "sha256": sha(err)},
            f"{name} child transcript accounting differs")
    return {"name": name, "marker": result, "stdout_sha256": sha(out),
            "stdout_bytes": len(out), "stderr_sha256": sha(err),
            "stderr_bytes": len(err), "stdout": out, "stderr": err}


def stage_summary(stage):
    return {key: value for key, value in stage.items() if key not in ("stdout", "stderr")}


def native_prepared(stage, proof_mode):
    require(stage["marker"]["success"] and not stage["stderr"].startswith(b"error"),
            "native prepare child failed")
    lines = stage["stdout"].decode("utf-8").splitlines()
    require(len(lines) == 3 and lines[0] == "axiom-smt-native-replay\t1"
            and lines[2] == "end\t1" and lines[1].startswith("prepared\t0\t")
            and lines[1].split("\t")[-1] == proof_mode.capitalize(),
            "native prepare protocol differs or emitted status")
    phases = stage["stderr"].decode("utf-8").splitlines()
    require(len(phases) == 1 and phases[0].startswith("phase\t")
            and len(phases[0].split("\t")) == 5,
            "native prepare phase protocol differs")
    return lines[1]


def worker(root, case, packet):
    job = root / "runs" / case["case_id"]
    source = root / "payloads" / case["identity"]
    original = read_file(source)
    require(len(original) == case["bytes"] and sha(original) == case["sha256"],
            "worker original differs from frozen case")
    builds = packet["builds"]
    for name, item in builds.items():
        require(digest(item["binary"]) == item["binary_sha256"],
                f"{name} binary changed before case admission")
    outcome = {"schema": "axiom-no-solve-admission-case-v1",
               "case_id": case["case_id"], "identity": case["identity"],
               "family": case["family"], "status_label": case["status_label"],
               "size_bin": case["size_bin"], "original_sha256": case["sha256"],
               "original_bytes": case["bytes"],
               "harness_sha256": packet.get("harness_sha256"),
               "revision_sha256": packet.get("revision_sha256"),
               "attestation_sha256": packet.get("attestation_sha256"),
               "modes": {}, "stages": {}, "errors": []}
    captures = {}
    for mode, name, binary, proofs in (
        ("compiled-out", "cli-out", "cli-out", False),
        ("compiled-in-disabled", "cli-in-disabled", "cli-in", False),
        ("enabled", "cli-enabled", "cli-in", True),
    ):
        argv = [builds[binary]["binary"], "--capture-cli"]
        if proofs:
            argv.append("--proofs")
        argv.append(str(source))
        stage = run_stage(job, name, argv)
        outcome["stages"][name] = stage_summary(stage)
        capture = stage["stdout"]
        captures[mode] = capture
        result = {"category": "capture-fault", "capture_sha256": sha(capture),
                  "capture_bytes": len(capture), "capture_state": None,
                  "queries": None, "anomalies": []}
        try:
            events, queries, state = paired_preflight.capture_rows(capture, original)
            anomalies = capture_anomalies(events)
            result.update({"capture_state": state, "queries": len(queries),
                           "anomalies": anomalies,
                           "category": classify_capture(anomalies, state,
                                    stage["marker"]["child_returncode"], stage["stderr"])})
            if (stage["marker"]["failure_category"] not in (None, "child_exit") or
                    not stage["marker"]["streams_complete"]):
                result["category"] = "resource-cancel-fault"
            if result["category"] == "complete-capture" and len(queries) != 1:
                result["category"] = "conversion-mismatch"
        except (ValueError, IndexError, UnicodeError) as error:
            result["error"] = str(error)
        outcome["modes"][mode] = result
    if outcome["modes"]["enabled"]["category"] == "complete-capture" and \
            outcome["modes"]["compiled-in-disabled"]["category"] == "complete-capture":
        try:
            paired_preflight.compare_proof_captures(captures["enabled"],
                                                    captures["compiled-in-disabled"], original)
        except ValueError as error:
            outcome["modes"]["enabled"].update(category="conversion-mismatch", error=str(error))
    traces = {}
    for mode, name, binary, capture_mode in (
        ("compiled-out", "compile-out", "native-out", "compiled-out"),
        ("compiled-in-disabled", "compile-in", "native-in", "compiled-in-disabled"),
    ):
        if outcome["modes"][mode]["category"] != "complete-capture":
            continue
        capture_path = job / ("cli-out" if mode == "compiled-out" else "cli-in-disabled") / "stdout.raw"
        stage = run_stage(job, name, [builds[binary]["binary"], "compile",
                                      str(source), str(capture_path)])
        outcome["stages"][name] = stage_summary(stage)
        if not stage["marker"]["success"] or stage["stderr"]:
            category = ("resource-cancel-fault" if stage["marker"]["failure_category"] not in
                        (None, "child_exit") else "conversion-mismatch")
            outcome["modes"][mode].update(category=category,
                                          error="native compilation failed")
            continue
        try:
            trace, checks = paired_preflight.trace_rows(stage["stdout"])
            events, queries, _ = paired_preflight.capture_rows(captures[capture_mode], original)
            require(checks == len(queries), "native trace check count differs")
            paired_preflight.compare_source(original, events, trace)
        except (ValueError, IndexError, UnicodeError) as error:
            outcome["modes"][mode].update(category="conversion-mismatch", error=str(error))
            continue
        traces[mode] = (stage["stdout"], trace)
        outcome["modes"][mode].update(trace_sha256=sha(stage["stdout"]),
                                      operations=len(trace["op"]), checks=checks)
    if outcome["modes"]["enabled"]["category"] == "complete-capture" and \
            "compiled-in-disabled" not in traces:
        outcome["modes"]["enabled"].update(category="conversion-mismatch",
                                            error="disabled native companion trace unavailable")
    for mode, name, native, trace_mode, proof_mode in (
        ("compiled-out", "prepare-out", "native-out", "compiled-out", "disabled"),
        ("compiled-in-disabled", "prepare-in-disabled", "native-in", "compiled-in-disabled", "disabled"),
        ("enabled", "prepare-enabled", "native-in", "compiled-in-disabled", "enabled"),
    ):
        if outcome["modes"][mode]["category"] != "complete-capture" or trace_mode not in traces:
            continue
        trace_path = job / ("compile-out" if trace_mode == "compiled-out" else "compile-in") / "stdout.raw"
        stage = run_stage(job, name, [builds[native]["binary"], "replay", str(source),
                                      str(trace_path), "prepare", proof_mode])
        outcome["stages"][name] = stage_summary(stage)
        try:
            prepared = native_prepared(stage, proof_mode)
            events, queries, _ = paired_preflight.capture_rows(captures[mode], original)
            paired_preflight.compare_queries(original, queries, traces[trace_mode][1],
                                             [prepared], proof_mode)
            outcome["modes"][mode].update(category="matched",
                                          prepared_sha256=sha(prepared.encode()))
        except (ValueError, IndexError, KeyError, UnicodeError) as error:
            category = ("resource-cancel-fault" if stage["marker"]["failure_category"] not in
                        (None, "child_exit") else "conversion-mismatch")
            outcome["modes"][mode].update(category=category, error=str(error))
    if any(row["category"] != "matched" for row in outcome["modes"].values()):
        outcome["retention"] = "failure-raw"
    elif case["case_id"] in packet["audit_sample_ids"]:
        outcome["retention"] = "audit-sample-raw"
    else:
        outcome["retention"] = "hashes-only"
        for name in outcome["stages"]:
            for filename in ("stdout.raw", "stderr.raw"):
                (job / name / filename).unlink()
    durable_json(job / "admission.json", outcome)
    print(json.dumps({"case_id": case["case_id"], "categories":
                      {mode: row["category"] for mode, row in outcome["modes"].items()}},
                     sort_keys=True))


def ledger_state(root, cases):
    expected = {case["case_id"]: case for case in cases}
    reserved = set()
    finished = {}
    corrected = set()
    allowed_revisions = {sha(read_file(root / "packet.json"))}
    revisions_path = root / "revisions.jsonl"
    if revisions_path.exists():
        allowed_revisions.update(sha(line) for line in
                                 revisions_path.read_bytes().splitlines(keepends=True))
    last_case_index = -1
    indices = {case["case_id"]: index for index, case in enumerate(cases)}
    ledger = root / "attempts.jsonl"
    if ledger.exists():
        for ordinal, line in enumerate(ledger.read_bytes().splitlines(), 1):
            event = strict_json(line)
            case_id = event.get("case_id")
            require(case_id in expected, f"ledger event {ordinal} has unknown case")
            if event.get("kind") == "reserve":
                require(case_id not in reserved, f"ledger duplicate reservation: {case_id}")
                require(event.get("original_sha256") == expected[case_id]["sha256"] and
                        indices[case_id] > last_case_index and
                        ("revision_sha256" not in event or
                         event["revision_sha256"] in allowed_revisions),
                        f"ledger reservation source or order differs: {case_id}")
                reserved.add(case_id)
                last_case_index = indices[case_id]
            elif event.get("kind") == "finish":
                require(case_id in reserved and case_id not in finished,
                        f"ledger finish without unique reservation: {case_id}")
                outcome = event.get("outcome")
                require(type(outcome) is dict and type(outcome.get("categories")) is dict and
                        set(outcome["categories"]) == set(MODES),
                        f"ledger finish categories differ: {case_id}")
                job = root / "runs" / case_id
                require(digest(job / "result.json") == outcome.get("runner_sha256"),
                        f"ledger runner artifact differs: {case_id}")
                if outcome.get("worker_sha256") is not None:
                    require(digest(job / "admission.json") == outcome["worker_sha256"],
                            f"ledger worker artifact differs: {case_id}")
                finished[case_id] = event
            elif event.get("kind") == "correction":
                require(case_id in finished and case_id not in corrected,
                        f"ledger duplicate or premature correction: {case_id}")
                old = finished[case_id]["outcome"]
                require(event.get("prior_categories") == old["categories"] and
                        event.get("runner_sha256") == old["runner_sha256"] and
                        event.get("worker_sha256") == old["worker_sha256"] and
                        type(event.get("classifier_sha256")) is str and
                        len(event["classifier_sha256"]) == 64 and
                        event.get("categories") == classify_retained(root / "runs" / case_id),
                        f"ledger correction differs from retained evidence: {case_id}")
                finished[case_id] = {**finished[case_id], "outcome":
                                     {**old, "categories": event["categories"]}}
                corrected.add(case_id)
            else:
                raise ValueError(f"ledger event {ordinal} kind invalid")
    return reserved, finished


def outcome_counts(cases, reserved, finished, root):
    counts = Counter()
    by_family = defaultdict(Counter)
    by_status = defaultdict(Counter)
    by_size = defaultdict(Counter)
    by_family_category = defaultdict(Counter)
    by_status_category = defaultdict(Counter)
    by_size_category = defaultdict(Counter)
    rows = []
    for case in cases:
        case_id = case["case_id"]
        state = "finished" if case_id in finished else "inflight" if case_id in reserved else "unstarted"
        record = {"case_id": case_id, "identity": case["identity"], "sha256": case["sha256"],
                  "family": case["family"], "status_label": case["status_label"],
                  "size_bin": case["size_bin"], "state": state}
        if state == "finished":
            record["outcome"] = finished[case_id]["outcome"]
            for mode, category in record["outcome"]["categories"].items():
                key = f"{mode}:{category}"
                by_family_category[case["family"]][key] += 1
                by_status_category[case["status_label"]][key] += 1
                by_size_category[str(case["size_bin"])][key] += 1
        rows.append(record)
        counts[state] += 1
        by_family[case["family"]][state] += 1
        by_status[case["status_label"]][state] += 1
        by_size[str(case["size_bin"])][state] += 1
    return {"schema": "axiom-no-solve-admission-inventory-v1", "case_count": CASE_COUNT,
            "packet_sha256": digest(root / "packet.json"),
            "revision_sha256": revision_state(root)["revision_sha256"],
            "revisions_ledger_sha256": (digest(root / "revisions.jsonl") if
                                        (root / "revisions.jsonl").exists() else None),
            "ledger_sha256": digest(root / "attempts.jsonl") if (root / "attempts.jsonl").exists() else None,
            "campaign_budget": budget_state(root, len(reserved)),
            "counts": dict(counts), "by_family": {k: dict(v) for k, v in by_family.items()},
            "by_status": {k: dict(v) for k, v in by_status.items()},
            "by_size_bin": {k: dict(v) for k, v in by_size.items()},
            "category_by_family": {k: dict(v) for k, v in by_family_category.items()},
            "category_by_status": {k: dict(v) for k, v in by_status_category.items()},
            "category_by_size_bin": {k: dict(v) for k, v in by_size_category.items()},
            "rows": rows}


def runner_clean(result, worker_hash):
    supervisor = result.get("supervisor", {})
    execution = result.get("outcome", {})
    scope = supervisor.get("owned_cgroup")
    cleanup = supervisor.get("cgroup_after_cleanup", {})
    return bool(worker_hash and result.get("error") is None and scope and
                not supervisor.get("supervisor_error") and
                not supervisor.get("cleanup_failed") and
                not supervisor.get("supervisor_deadline_hit") and
                not supervisor.get("interrupted") and
                not supervisor.get("cleanup_intervened") and
                not supervisor.get("survivor_process_group") and
                not supervisor.get("cleanup_errors") and
                cleanup.get("path") == scope and cleanup.get("populated") is False and
                not cleanup.get("pids") and supervisor.get("runner_returncode") == 0 and
                execution.get("accounting_valid") is True and
                execution.get("tool_output_header_valid") is True and
                execution.get("tool_returnvalue") == 0)


def classify_retained(job):
    result = strict_json(read_file(job / "result.json"))
    worker_path = job / "admission.json"
    worker_hash = digest(worker_path) if worker_path.is_file() and not worker_path.is_symlink() else None
    if not runner_clean(result, worker_hash):
        return {mode: "resource-cancel-fault" for mode in MODES}
    record = strict_json(read_file(worker_path))
    return {mode: record["modes"][mode]["category"] for mode in MODES}


def correct_from_retained(root):
    cases = verify_template()["cases"]
    reserved, finished = ledger_state(root, cases)
    corrections = []
    for case in cases:
        case_id = case["case_id"]
        if case_id not in finished:
            continue
        old = finished[case_id]["outcome"]
        new = classify_retained(root / "runs" / case_id)
        if new == old["categories"]:
            continue
        correction = {"kind": "correction", "case_id": case_id,
                      "prior_categories": old["categories"], "categories": new,
                      "worker_sha256": old["worker_sha256"],
                      "runner_sha256": old["runner_sha256"],
                      "classifier_sha256": digest(__file__)}
        append_event(root / "attempts.jsonl", correction)
        corrections.append(case_id)
    reserved, finished = ledger_state(root, cases)
    inventory = outcome_counts(cases, reserved, finished, root)
    replace_json(root / "inventory.json", inventory)
    print(json.dumps({"corrected": corrections, "counts": inventory["counts"],
                      "inventory_sha256": digest(root / "inventory.json")}, sort_keys=True))


def run_batch(root, case_limit, batch_wall):
    require(root.is_absolute() and root.is_dir() and not root.is_symlink(), "unsafe inventory root")
    template = verify_template()
    packet = revision_state(root)
    require(packet["harness_sha256"] == digest(__file__) and
            packet["template_sha256"] == preflight.TEMPLATE_SHA256 and
            packet["archive_sha256"] == ARCHIVE_SHA256 and
            packet["case_count"] == CASE_COUNT, "admission packet pins differ")
    attestation_sha, actual_builds = verify_builds(
        {name: (Path(item["binary"]), Path(item["receipt"]))
         for name, item in packet["builds"].items()},
        Path(packet["attestation_path"]), Path(packet["attestation_pin_path"]))
    require(attestation_sha == packet["attestation_sha256"],
            "admission attestation revision pin differs")
    require(actual_builds == packet["builds"], "admission build pins differ")
    cases = template["cases"]
    reserved, finished = ledger_state(root, cases)
    require(not (reserved - set(finished)), "unfinished admission reservation blocks continuation")
    require(not any(event["outcome"].get("halt_campaign") for event in finished.values()),
            "prior unsafe admission result blocks continuation")
    if len(reserved) == len(cases):
        print(json.dumps({"counts": {"finished": len(finished)}, "launched": 0},
                         sort_keys=True))
        return
    allocation = reserve_budget(root, len(reserved), batch_wall, case_limit)
    require(allocation is not None, "admission campaign wall budget exhausted")
    start = time.monotonic()
    launched = 0
    for case in cases:
        case_id = case["case_id"]
        if case_id in reserved:
            continue
        if case_limit is not None and launched >= case_limit:
            break
        if time.monotonic() - start + MINIMUM_LAUNCH_SECONDS > allocation:
            break
        source = root / "payloads" / case["identity"]
        require(source.is_file() and not source.is_symlink() and
                source.resolve().is_relative_to((root / "payloads").resolve()) and
                source.stat().st_size == case["bytes"] and digest(source) == case["sha256"],
                f"case original pin differs: {case_id}")
        append_event(root / "attempts.jsonl", {"kind": "reserve", "case_id": case_id,
                                               "original_sha256": case["sha256"],
                                               "revision_sha256": packet["revision_sha256"]})
        reserved.add(case_id)
        request = {"run_id": case_id, "cwd": str(root / "runs"),
                   "output_dir": str(root / "runs"),
                   "argv": [sys.executable, str(Path(__file__).resolve()), "worker",
                            "--root", str(root), "--case", json.dumps(case, sort_keys=True),
                            "--revision-sha256", packet["revision_sha256"]],
                   "env": {key: os.environ[key] for key in ("PATH", "HOME", "LANG", "LC_ALL",
                            "TMPDIR", "XDG_RUNTIME_DIR", "DBUS_SESSION_BUS_ADDRESS") if key in os.environ},
                   "physical_cores": list(CORES), "cpu_seconds": CASE_CPU_SECONDS,
                   "wall_seconds": CASE_WALL_SECONDS, "memory_bytes": CASE_MEMORY_BYTES,
                   "supervisor_deadline_seconds": CASE_OUTER_SECONDS, "cleanup_seconds": 2}
        result = run.run_job(request)
        job = root / "runs" / case_id
        worker_path = job / "admission.json"
        worker_hash = digest(worker_path) if worker_path.is_file() and not worker_path.is_symlink() else None
        categories = None
        if worker_hash:
            worker_record = strict_json(read_file(worker_path))
            require(worker_record["case_id"] == case_id and
                    worker_record["original_sha256"] == case["sha256"],
                    f"worker record source differs: {case_id}")
            categories = {mode: worker_record["modes"][mode]["category"] for mode in MODES}
        execution = result.get("outcome", {})
        clean = runner_clean(result, worker_hash)
        if not clean:
            categories = {mode: "resource-cancel-fault" for mode in MODES}
        finish = {"kind": "finish", "case_id": case_id,
                  "outcome": {"categories": categories, "runner_execution": execution.get("execution_status"),
                              "termination_reason": execution.get("termination_reason"),
                              "halt_campaign": not clean,
                              "worker_sha256": worker_hash,
                              "runner_sha256": digest(job / "result.json")}}
        append_event(root / "attempts.jsonl", finish)
        finished[case_id] = finish
        launched += 1
        print(json.dumps({"case_id": case_id, "categories": categories,
                          "finished": len(finished), "reserved": len(reserved)}, sort_keys=True), flush=True)
        if not clean:
            break
    inventory = outcome_counts(cases, reserved, finished, root)
    current = root / "inventory.json"
    replace_json(current, inventory)
    print(json.dumps({"counts": inventory["counts"], "inventory_sha256": digest(current),
                      "launched": launched}, sort_keys=True))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="action", required=True)
    setup = sub.add_parser("prepare")
    setup.add_argument("--root", type=Path, required=True)
    setup.add_argument("--attestation", type=Path, required=True)
    setup.add_argument("--attestation-pin", type=Path, default=ATTESTATION_PIN)
    for name in ("cli-out", "cli-in", "native-out", "native-in"):
        setup.add_argument(f"--{name}", type=Path, required=True)
        setup.add_argument(f"--{name}-receipt", type=Path, required=True)
    batch = sub.add_parser("run")
    batch.add_argument("--root", type=Path, required=True)
    batch.add_argument("--case-limit", type=int)
    batch.add_argument("--batch-wall-seconds", type=int, default=BATCH_WALL_SECONDS)
    child = sub.add_parser("worker")
    child.add_argument("--root", type=Path, required=True)
    child.add_argument("--case", required=True)
    child.add_argument("--revision-sha256", required=True)
    correction = sub.add_parser("correct")
    correction.add_argument("--root", type=Path, required=True)
    revision = sub.add_parser("revise")
    revision.add_argument("--root", type=Path, required=True)
    revision.add_argument("--attestation", type=Path)
    revision.add_argument("--attestation-pin", type=Path)
    for name in ("cli-out", "cli-in", "native-out", "native-in"):
        revision.add_argument(f"--{name}", type=Path)
        revision.add_argument(f"--{name}-receipt", type=Path)
    args = parser.parse_args()
    if args.action == "prepare":
        paths = {name: (getattr(args, name.replace("-", "_")),
                        getattr(args, name.replace("-", "_") + "_receipt"))
                 for name in ("cli-out", "cli-in", "native-out", "native-in")}
        prepare(args.root, paths, args.attestation, args.attestation_pin)
    elif args.action == "run":
        require(args.case_limit is None or args.case_limit > 0, "case limit must be positive")
        require(MINIMUM_BATCH_SECONDS <= args.batch_wall_seconds <= BATCH_WALL_SECONDS,
                "batch wall outside bounded policy")
        run_batch(args.root, args.case_limit, args.batch_wall_seconds)
    elif args.action == "correct":
        correct_from_retained(args.root)
    elif args.action == "revise":
        names = ("cli-out", "cli-in", "native-out", "native-in")
        values = [(getattr(args, name.replace("-", "_")),
                   getattr(args, name.replace("-", "_") + "_receipt")) for name in names]
        require(all(all(item is not None for item in pair) for pair in values) or
                all(all(item is None for item in pair) for pair in values),
                "revision needs all four binary and receipt pairs or none")
        paths = dict(zip(names, values)) if values[0][0] is not None else None
        append_revision(args.root, attestation=args.attestation,
                        pin_path=args.attestation_pin, paths=paths)
    else:
        packet = revision_state(args.root)
        require(packet["harness_sha256"] == digest(__file__), "worker harness pin differs")
        require(packet["revision_sha256"] == args.revision_sha256,
                "worker admission revision changed after reservation")
        worker(args.root, strict_json(args.case.encode()), packet)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, RuntimeError, KeyError, IndexError, UnicodeError) as error:
        print(f"axiom-admission-inventory: {error}", file=sys.stderr)
        sys.exit(1)
