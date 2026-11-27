#!/usr/bin/env python3
import argparse
import base64
import errno
import gzip
import hashlib
import json
import math
import os
from pathlib import Path
import re
import shlex
import subprocess
import sys
import threading
import time
from types import SimpleNamespace

from checkpoint import locations
from native_consumer import replay_pinned
import run as bench_run

HERE = Path(__file__).resolve().parent
PRODUCER = HERE / "native_consumer/replay_pinned.py"
FIELDS = frozenset({
    "schema", "source_kind", "case_id", "identity", "proof_mode", "mode",
    "manifest_sha256", "selection_sha256", "original_sha256", "packed_trace_sha256",
    "plain_trace_sha256", "capture_sha256", "disabled_capture_sha256", "capture_normalization",
    "client_source_sha256", "binary_sha256", "global_setup_ns", "trace_setup_ns",
    "typed_construction_ns", "check_artifacts_ns", "output_ns", "outcome",
    "child_returncode", "child_signal", "child_stdout_b64", "child_stderr_b64",
    "child_stdout_bytes", "child_stderr_bytes", "fixture_compile_returncode",
    "fixture_compile_signal", "fixture_compile_stdout_b64", "fixture_compile_stderr_b64",
    "fixture_compile_stdout_bytes", "fixture_compile_stderr_bytes", "fixture_compile_stdout_sha256",
    "bundle_sha256", "build_receipt_sha256", "build_mode", "cli_binary_sha256",
    "cli_build_receipt_sha256", "child_capture_failure_category", "child_streams_complete",
    "child_observed_bytes", "capture_compile_failure_category", "fixture_compile_failure_category",
    "prepared", "statuses",
})
PHASES = ("global_setup_ns", "trace_setup_ns", "typed_construction_ns", "check_artifacts_ns", "output_ns")
SELECTED_MODES = {"compiled-out": ("disabled", "out"),
                  "compiled-in-disabled": ("disabled", "in"),
                  "enabled": ("enabled", "in")}
SELECTED_CORES = [0, 1, 2, 3]
SELECTED_CPU_SECONDS = 80
SELECTED_WALL_SECONDS = 20
SELECTED_MEMORY_BYTES = 30_000_000_000
SELECTED_OUTER_SECONDS = 30
SELECTED_CLEANUP_SECONDS = 2
PRODUCER_OUTPUT_CAP = 1024 * 1024
MAX_SELECTED_SIDECAR_BYTES = 96 * 1024 * 1024
MAX_AFFINITY_SAMPLES = 64
MAX_AFFINITY_ARTIFACT_BYTES = 64 * 1024
MAX_SCOPE_DIRECTORIES = 256
MAX_SCOPE_THREADS = 4096
SCOPE_SCAN_RETRIES = 3


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(payload):
    return hashlib.sha256(payload).hexdigest()


def load_json(payload):
    def pairs(items):
        result = {}
        for key, value in items:
            require(key not in result, "duplicate sidecar JSON key")
            result[key] = value
        return result
    return json.loads(payload, object_pairs_hook=pairs,
                      parse_constant=lambda value: (_ for _ in ()).throw(ValueError(f"nonfinite JSON: {value}")))


def decoded(record, prefix):
    encoded = record[f"{prefix}_b64"]
    count = record[f"{prefix}_bytes"]
    require(isinstance(encoded, str) and type(count) is int and count >= 0,
            f"{prefix} encoding metadata invalid")
    payload = base64.b64decode(encoded, validate=True)
    require(len(payload) == count, f"{prefix} length differs")
    return payload


def validate_fixture(record, source, capture, trace, native, proof_mode, disabled_capture=None):
    require(type(record) is dict and set(record) == FIELDS, "sidecar fields differ from v3")
    original = source.read_bytes()
    actual_capture = capture.read_bytes()
    disabled = disabled_capture.read_bytes() if disabled_capture else actual_capture
    plain = trace.read_bytes()
    case_id = f"fixture-{sha(original)[:16]}-{proof_mode}"
    require(record["schema"] == "axiom-smt-native-replay-sidecar-v3"
            and record["source_kind"] == "fixture" and record["case_id"] == case_id
            and record["identity"] == str(source.resolve())
            and record["proof_mode"] == proof_mode and record["mode"] == "solve"
            and record["outcome"] == "solved", "sidecar fixture identity/outcome invalid")
    require(record["manifest_sha256"] is None and record["selection_sha256"] is None
            and record["packed_trace_sha256"] is None
            and record["original_sha256"] == sha(original)
            and record["capture_sha256"] == sha(actual_capture)
            and record["disabled_capture_sha256"] == sha(disabled)
            and record["plain_trace_sha256"] == sha(plain)
            and record["client_source_sha256"] == replay_pinned.source_hash()
            and record["binary_sha256"] == sha(native.read_bytes()), "sidecar exact hash invalid")
    require(record["capture_normalization"] == ("query-proof-mode-0-to-1" if proof_mode == "enabled" else "none"),
            "capture normalization differs")
    require(all(record[key] is None for key in (
        "bundle_sha256", "build_receipt_sha256", "build_mode", "cli_binary_sha256",
        "cli_build_receipt_sha256", "capture_compile_failure_category")),
        "fixture carries selected attestation fields")
    replay_pinned.fixture_capture(actual_capture, original, b"1" if proof_mode == "enabled" else b"0")
    if proof_mode == "enabled":
        require(disabled_capture is not None, "disabled capture missing")
        enabled_lines, enabled_indices = replay_pinned.fixture_capture(actual_capture, original, b"1")
        disabled_lines, disabled_indices = replay_pinned.fixture_capture(disabled, original, b"0")
        disabled_lines[disabled_indices[0]] = disabled_lines[disabled_indices[0]][:-2] + b"1\n"
        require(enabled_indices == disabled_indices and enabled_lines == disabled_lines,
                "proof captures differ beyond query proof bit")
    require(record["child_returncode"] == 0 and record["child_signal"] is None
            and record["child_capture_failure_category"] is None
            and record["child_streams_complete"] is True
            and record["fixture_compile_failure_category"] is None
            and record["fixture_compile_returncode"] == 0 and record["fixture_compile_signal"] is None,
            "successful sidecar child/compile exit differs")
    for phase in PHASES:
        require(type(record[phase]) is int and record[phase] >= 0, f"{phase} unavailable or invalid")
    compiler_out = decoded(record, "fixture_compile_stdout")
    compiler_err = decoded(record, "fixture_compile_stderr")
    child_out = decoded(record, "child_stdout")
    child_err = decoded(record, "child_stderr")
    require(record["child_observed_bytes"] == len(child_out) + len(child_err),
            "fixture child raw byte accounting differs")
    require(compiler_out == plain and compiler_err == b""
            and record["fixture_compile_stdout_sha256"] == sha(compiler_out),
            "fixture compiler raw result differs")
    require(type(record["prepared"]) is list and len(record["prepared"]) == 1
            and type(record["statuses"]) is list and len(record["statuses"]) == 1,
            "fixture check cardinality differs")
    prepared = record["prepared"][0]
    status = record["statuses"][0]
    require(type(prepared) is str and len(prepared.split("\t")) == 10
            and prepared.split("\t")[:2] == ["prepared", "0"]
            and prepared.split("\t")[-1] == proof_mode.capitalize(), "prepared record invalid")
    require(status in ("status\t0\tSat", "status\t0\tUnsat")
            or status.startswith("status\t0\tUnknown("), "logical status invalid")
    logical = status.split("\t")[2]
    require(logical in ("Sat", "Unsat") or logical in replay_pinned.UNKNOWN_STATUSES,
            "logical status reason invalid")
    require(child_out == (f"axiom-smt-native-replay\t1\n{prepared}\n{status}\nend\t1\n").encode(),
            "native raw stdout differs")
    phase = child_err.decode("utf-8").splitlines()
    require(len(phase) == 1 and phase[0].startswith("phase\t"), "native raw phase record invalid")
    parts = phase[0].split("\t")
    require(len(parts) == 5 and all(part.isdecimal() for part in parts[1:]), "native raw phases malformed")
    require([int(part) for part in parts[2:]] == [record["typed_construction_ns"],
            record["check_artifacts_ns"], record["output_ns"]], "native raw phase values differ")
    require(record["trace_setup_ns"] >= int(parts[1]), "wrapper setup below native setup")
    return logical.lower() if logical in ("Sat", "Unsat") else "unknown"


def fixture_files(args):
    originals = (args.fixture_input, args.fixture_capture, args.fixture_trace,
                 args.binary, args.fixture_disabled_capture)
    for path in originals:
        if path is not None:
            require(path.is_file() and not path.is_symlink(), f"fixture file missing or symlinked: {path}")
    source, capture, trace, native, disabled = (
        path.resolve() if path is not None else None for path in originals)
    return source, capture, trace, native, disabled


def adapter(args):
    source, capture, trace, native, disabled = fixture_files(args)
    require(args.output.is_absolute() and not args.output.exists(), "sidecar directory must be new and absolute")
    options = ["--fixture-disabled-capture", str(disabled)] if disabled else []
    child = subprocess.run([sys.executable, str(PRODUCER), "--fixture-input", str(source),
                            "--fixture-capture", str(capture), *options,
                            "--fixture-trace", str(trace), "--binary", str(native),
                            "--output", str(args.output), "--mode", "solve", "--proof-mode", args.proof_mode],
                           capture_output=True)
    (args.output / "producer.stdout").write_bytes(child.stdout)
    (args.output / "producer.stderr").write_bytes(child.stderr)
    require(child.returncode == 0, f"sidecar producer exit {child.returncode}")
    case_id = f"fixture-{sha(source.read_bytes())[:16]}-{args.proof_mode}"
    path = args.output / f"{case_id}.sidecar.json"
    require(path.is_file() and not path.is_symlink(), "sidecar missing")
    sidecar_bytes = path.read_bytes()
    record = load_json(sidecar_bytes)
    status = validate_fixture(record, source, capture, trace, native, args.proof_mode, disabled)
    lines = child.stdout.splitlines()
    require(len(lines) == 2 and child.stderr == b"", "producer acknowledgment/inventory differs")
    ack, summary = (load_json(line) for line in lines)
    require(ack == {"schema": "axiom-smt-native-replay-ack-v1", "case_id": case_id,
                    "sidecar_sha256": sha(sidecar_bytes)}
            and summary == {"schema": "axiom-smt-native-replay-inventory-v1",
                            "cases": 1, "prepared": 1, "preflight_incomplete": 0},
            "producer post-fsync acknowledgment differs")
    print(status)


def audit(args):
    job = args.job.resolve()
    request = load_json((job / "request.json").read_bytes())
    result = load_json((job / "result.json").read_bytes())
    argv = request["argv"]
    require(argv[0] == str(Path(__file__).resolve()) and argv[1] == "adapter", "runner did not invoke native adapter")
    require(result["run_id"] == request["run_id"] and result["solver_argv"] == argv,
            "runner identity/argv differs")
    fixture_args = parse_adapter_args(argv[2:])
    source, capture, trace, native, disabled = fixture_files(fixture_args)
    sidecar_dir = fixture_args.output
    require(sidecar_dir == job / "sidecar" and not sidecar_dir.is_symlink(),
            "sidecar path differs from supervised job")
    raw = {}
    for name in ("runner.stdout", "runner.stderr", "tool.output"):
        path = job / name
        if path.is_file():
            require(not path.is_symlink(), f"runner raw artifact symlinked: {name}")
            payload = path.read_bytes()
            raw[name] = {"sha256": sha(payload), "bytes": len(payload)}
    outcome = result["outcome"]
    execution = outcome["execution_status"]
    status = None
    protocol_error = None
    phases = {phase: None for phase in PHASES}
    case_id = f"fixture-{sha(source.read_bytes())[:16]}-{fixture_args.proof_mode}"
    path = sidecar_dir / f"{case_id}.sidecar.json"
    try:
        require(path.is_file() and not path.is_symlink(), "sidecar missing or symlinked")
        record = load_json(path.read_bytes())
        status = validate_fixture(record, source, capture, trace, native, fixture_args.proof_mode, disabled)
        phases = {phase: record[phase] for phase in PHASES}
    except (OSError, ValueError, KeyError, TypeError, UnicodeError) as error:
        protocol_error = str(error)
    if execution == "completed":
        try:
            require(set(raw) == {"runner.stdout", "runner.stderr", "tool.output"},
                    "completed runner raw artifacts missing")
            require(result["raw_artifacts"] == {
                "runner_stdout": "runner.stdout", "runner_stderr": "runner.stderr",
                "tool_stdout_stderr_combined": "tool.output"}, "runner raw artifact map differs")
            require(result["adapter_revision_sha256"] == sha(
                (HERE / "run.py").read_bytes() + (HERE / "exec_solver.py").read_bytes()),
                "frozen runner revision differs")
            supervisor = result["supervisor"]
            require(not any(supervisor.get(key) for key in (
                "cleanup_failed", "cleanup_intervened", "supervisor_deadline_hit", "interrupted", "supervisor_error")),
                "completed runner has adverse supervisor state")
            command = result["command"]
            divider = command.index("--")
            launch = command[divider + 1:]
            require(len(launch) == 3 and launch[1] == str(HERE / "exec_solver.py")
                    and launch[2] == str(job / "request.json"), "runner launch command differs")
            reparsed = bench_run.parse_result((job / "runner.stdout").read_bytes(),
                                              supervisor["runner_returncode"],
                                              (job / "tool.output").read_bytes(), launch)
            require(reparsed == outcome and all(metric["available"] for metric in outcome["metrics"].values()),
                    "runner raw outcome/accounting differs")
        except (OSError, ValueError, KeyError, TypeError) as error:
            protocol_error = protocol_error or str(error)
    if execution == "completed" and (protocol_error or outcome["logical_result"] != status):
        protocol_error = protocol_error or "runner logical result differs from validated sidecar"
    valid = execution == "completed" and outcome["valid_completed_run"] is True and protocol_error is None
    if execution != "completed":
        phases = {phase: None for phase in PHASES}
    if execution == "completed" and not valid:
        execution = "protocol_error"
    report = {"schema": "axiom-smt-supervised-native-fixture-v1", "run_id": request["run_id"],
              "execution_status": execution, "runner_execution_status": outcome["execution_status"],
              "protocol_error": protocol_error, "logical_result": status if valid else None,
              "valid_completed_run": valid, "runner_metrics": outcome.get("metrics"),
              "runner_supervisor": result.get("supervisor"), "phases_ns": phases,
              "raw_artifacts": raw, "sidecar_sha256": sha(path.read_bytes()) if path.is_file() else None}
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0 if valid else 1


def frozen_runner_pins(selection):
    files = locations.resolve_paths(selection["implementation"]["runner_files"])
    require(type(files) is list and len(files) == 2
            and all(type(item) is dict and type(item.get("path")) is str for item in files),
            "frozen runner file inventory differs")
    paths = [Path(item["path"]) for item in files]
    require({path.name for path in paths} == {"run.py", "exec_solver.py"}
            and all(path.is_absolute() and os.path.normpath(item["path"]) == item["path"]
                    for path, item in zip(paths, files))
            and len({path.parent for path in paths}) == 1,
            "frozen runner file inventory differs")
    for path, item in zip(paths, files):
        payload = path.read_bytes()
        require(not path.is_symlink() and len(payload) == item["bytes"]
                and sha(payload) == item["sha256"],
                f"frozen runner file changed: {path}")


def retained_stage_artifacts(root, row, stage, expected_stdout):
    artifacts = row[f"{stage}_artifacts"]
    require(type(artifacts) is dict and set(artifacts) == {"stdout", "stderr", "marker"},
            f"selected {stage} artifact inventory differs")
    for kind, item in artifacts.items():
        require(type(item) is dict and set(item) == {"path", "bytes", "sha256"}
                and type(item["bytes"]) is int and item["bytes"] >= 0,
                f"selected {stage} {kind} pin invalid")
        path = replay_pinned.attestation_file(root, item["path"])
        payload = path.read_bytes()
        require(len(payload) == item["bytes"] and sha(payload) == item["sha256"],
                f"selected {stage} {kind} changed")
        if kind == "stdout":
            require(path == expected_stdout, f"selected {stage} stdout path differs")


def selected_contract(args, *, verify_query=False):
    require(args.build_mode in SELECTED_MODES, "selected build mode invalid")
    proof_mode, proofs = SELECTED_MODES[args.build_mode]
    require(args.attestation_root.is_absolute() and args.inputs.is_absolute()
            and args.binary.is_absolute() and args.build_receipt.is_absolute(),
            "selected inputs require absolute paths")
    inventory, inventory_sha = replay_pinned.pinned_attestation(args.attestation_root)
    manifest_path = replay_pinned.CHECKPOINT / "traces-v2/manifest.json"
    manifest_bytes = manifest_path.read_bytes()
    require(sha(manifest_bytes) == replay_pinned.MANIFEST_SHA256,
            "frozen trace manifest differs")
    manifest = load_json(manifest_bytes)
    selection_bytes = (replay_pinned.CHECKPOINT / "selection.json").read_bytes()
    require(sha(selection_bytes) == manifest["selection_sha256"],
            "frozen selection differs")
    selection = load_json(selection_bytes)
    frozen_runner_pins(selection)
    require(inventory["manifest_sha256"] == sha(manifest_bytes)
            and inventory["selection_sha256"] == sha(selection_bytes),
            "selected inventory frozen inputs differ")
    cases = {case["case_id"]: case for case in manifest["cases"]}
    require(len(cases) == 68 and args.case in cases,
            "selected case missing from frozen manifest")
    case = cases[args.case]
    require(case["status"] == "trace" and replay_pinned.safe_identity(case["identity"]),
            "selected case has no complete trace")
    selected = {case["case_id"]: case for case in selection["cases"]}
    require(len(selected) == 68 and case["identity"] == selected[args.case]["identity"]
            and case["original_sha256"] == selected[args.case]["sha256"],
            "selected case original identity differs")
    source = args.inputs / case["identity"]
    require(source.resolve().is_relative_to(args.inputs.resolve()),
            "selected original escapes inputs")
    original = replay_pinned.read_pin(source, case["original_bytes"],
                                      case["original_sha256"], "selected original")
    packed = replay_pinned.read_pin(manifest_path.parent / case["trace_file"],
                                    case["packed_bytes"], case["packed_sha256"], "selected trace")
    plain = gzip.decompress(packed)
    require(len(plain) == case["trace_bytes"] and sha(plain) == case["trace_sha256"],
            "selected plain trace differs")
    rows = [row for row in inventory["rows"] if row["case_id"] == args.case
            and row["mode"] == args.build_mode]
    require(len(rows) == 1 and rows[0]["category"] == "matched",
            "selected case/mode has no matched attestation row")
    row = rows[0]
    bundle_path = replay_pinned.attestation_file(args.attestation_root, row["bundle_file"])
    capture_path = replay_pinned.attestation_file(args.attestation_root, row["capture_file"])
    prepared_path = replay_pinned.attestation_file(args.attestation_root, row["sidecar_file"])
    retained_stage_artifacts(args.attestation_root, row, "capture", capture_path)
    bundle_bytes = bundle_path.read_bytes()
    capture = capture_path.read_bytes()
    require(sha(bundle_bytes) == row["bundle_sha256"]
            and sha(capture) == row["capture_sha256"]
            and sha(prepared_path.read_bytes()) == row["sidecar_sha256"],
            "selected retained bundle, capture, or preparation changed")
    acknowledgment = row["prepare_artifacts"]["stdout"]
    ack_path = replay_pinned.attestation_file(args.attestation_root, acknowledgment["path"])
    retained_stage_artifacts(args.attestation_root, row, "prepare", ack_path)
    ack_bytes = ack_path.read_bytes()
    require(len(ack_bytes) == acknowledgment["bytes"]
            and sha(ack_bytes) == acknowledgment["sha256"],
            "selected retained preparation acknowledgment changed")
    ack_lines = ack_bytes.splitlines()
    require(len(ack_lines) == 2 and load_json(ack_lines[0]) == {
        "schema": "axiom-smt-native-replay-ack-v1", "case_id": args.case,
        "sidecar_sha256": row["sidecar_sha256"]}
        and load_json(ack_lines[1]) == {"schema": "axiom-smt-native-replay-inventory-v1",
                                        "cases": 1, "prepared": 1, "preflight_incomplete": 0},
        "selected retained preparation lacks exact acknowledgment")
    bundle = load_json(bundle_bytes)
    disabled_path = (replay_pinned.attestation_file(
        args.attestation_root,
        f"compiled-in-disabled/{args.case}/capture/stdout.raw")
        if proof_mode == "enabled" else None)
    disabled = disabled_path.read_bytes() if disabled_path else capture
    require(bundle["disabled_capture_sha256"] == sha(disabled),
            "selected disabled companion capture changed")
    require(not args.binary.is_symlink() and not args.build_receipt.is_symlink(),
            "selected executable or receipt symlinked")
    binary_hash = sha(args.binary.read_bytes())
    require(row["native_binary_sha256"] == binary_hash
            and row["native_build_receipt_sha256"] == sha(args.build_receipt.read_bytes()),
            "selected native build differs from matched attestation")
    expected_bundle = {
        "schema": replay_pinned.SELECTED_BUNDLE_SCHEMA,
        "case_id": args.case, "identity": case["identity"],
        "selection_sha256": manifest["selection_sha256"],
        "manifest_sha256": sha(manifest_bytes),
        "original_sha256": case["original_sha256"],
        "plain_trace_sha256": case["trace_sha256"],
        "packed_trace_sha256": case["packed_sha256"],
        "capture_sha256": row["capture_sha256"],
        "disabled_capture_sha256": sha(disabled),
        "proof_mode": proof_mode, "build_mode": args.build_mode,
        "native_binary_sha256": binary_hash,
        "native_build_receipt_sha256": row["native_build_receipt_sha256"],
        "cli_binary_sha256": row["cli_binary_sha256"],
        "cli_build_receipt_sha256": row["cli_build_receipt_sha256"],
    }
    require(bundle == expected_bundle, "selected bundle differs from exact matched row")
    replay_args = SimpleNamespace(mode="solve", proof_mode=proof_mode, binary=args.binary,
                                  build_receipt=args.build_receipt,
                                  build_receipt_sha256=row["native_build_receipt_sha256"],
                                  bundle=bundle_path, bundle_sha256=row["bundle_sha256"],
                                  capture=capture_path, disabled_capture=disabled_path,
                                  attestation_root=args.attestation_root)
    receipt = replay_pinned.verify_selected_receipt(replay_args)
    require(receipt["proofs"] == proofs and receipt["certify"] == "out",
            "selected proof build or certify mode differs")
    record = {"case_id": args.case, "identity": case["identity"],
              "selection_sha256": manifest["selection_sha256"],
              "manifest_sha256": sha(manifest_bytes),
              "original_sha256": sha(original), "plain_trace_sha256": sha(plain),
              "binary_sha256": binary_hash}
    replay_pinned.selected_solve_row(replay_args, record, bundle)
    if verify_query:
        import paired_preflight
        if proof_mode == "enabled":
            replay_pinned.compare_enabled_capture(capture, disabled, original, 1)
        events, queries, state = paired_preflight.capture_rows(capture, original)
        require(state == "complete" and len(queries) == 1,
                "selected original capture incomplete")
        trace, checks = paired_preflight.trace_rows(plain)
        require(checks == 1, "selected trace check count differs")
        paired_preflight.compare_source(original, events, trace)
        paired_preflight.compare_queries(original, queries, trace, row["prepared"], proof_mode)
    return replay_args, row, bundle, inventory_sha


def validate_selected_sidecar(record, replay_args, row, bundle):
    require(type(record) is dict and set(record) == FIELDS,
        "selected final sidecar fields differ")
    expected = {
        "schema": "axiom-smt-native-replay-sidecar-v3", "source_kind": "selected",
        "case_id": row["case_id"], "identity": row["identity"], "mode": "solve",
        "proof_mode": replay_args.proof_mode, "build_mode": row["mode"],
        "outcome": "solved", "selection_sha256": bundle["selection_sha256"],
        "manifest_sha256": bundle["manifest_sha256"],
        "original_sha256": bundle["original_sha256"],
        "plain_trace_sha256": bundle["plain_trace_sha256"],
        "packed_trace_sha256": bundle["packed_trace_sha256"],
        "capture_sha256": row["capture_sha256"],
        "disabled_capture_sha256": bundle["disabled_capture_sha256"],
        "capture_normalization": "query-proof-mode-0-to-1" if replay_args.proof_mode == "enabled" else "none",
        "bundle_sha256": row["bundle_sha256"],
        "build_receipt_sha256": row["native_build_receipt_sha256"],
        "binary_sha256": row["native_binary_sha256"],
        "cli_binary_sha256": row["cli_binary_sha256"],
        "cli_build_receipt_sha256": row["cli_build_receipt_sha256"],
        "client_source_sha256": replay_pinned.source_hash(),
    }
    require(all(record.get(key) == value for key, value in expected.items()),
            "selected final sidecar identity or pins differ")
    require(record["child_returncode"] == 0 and record["child_signal"] is None
            and record["child_capture_failure_category"] is None
            and record["child_streams_complete"] is True,
            "selected child did not exit cleanly")
    require(record["prepared"] == row["prepared"]
            and type(record["statuses"]) is list and len(record["statuses"]) == 1,
            "selected prepared/status cardinality or readback differs")
    status = record["statuses"][0]
    require(type(status) is str and status.startswith("status\t0\t")
            and status.split("\t")[-1] in {"Sat", "Unsat"} | replay_pinned.UNKNOWN_STATUSES
            and len(status.split("\t")) == 3,
            "selected status ordinal or value differs")
    require(all(type(record[phase]) is int and record[phase] >= 0 for phase in PHASES),
            "selected phase record unavailable")
    require(all(record[key] is None for key in (
        "fixture_compile_returncode", "fixture_compile_signal", "fixture_compile_failure_category",
        "fixture_compile_stdout_b64", "fixture_compile_stderr_b64",
        "fixture_compile_stdout_bytes", "fixture_compile_stderr_bytes", "fixture_compile_stdout_sha256",
        "capture_compile_failure_category")),
        "selected solve unexpectedly carries compiler evidence")
    child_out = decoded(record, "child_stdout")
    child_err = decoded(record, "child_stderr")
    require(record["child_observed_bytes"] == len(child_out) + len(child_err),
            "selected child raw byte accounting differs")
    require(child_out == ("axiom-smt-native-replay\t1\n" + row["prepared"][0]
                          + "\n" + status + "\nend\t1\n").encode(),
            "selected raw child protocol differs")
    phases = child_err.decode("utf-8").splitlines()
    require(len(phases) == 1 and phases[0].startswith("phase\t"),
            "selected raw child phase record differs")
    parts = phases[0].split("\t")
    require(len(parts) == 5 and all(part.isdecimal() for part in parts[1:])
            and [int(part) for part in parts[2:]] == [record["typed_construction_ns"],
            record["check_artifacts_ns"], record["output_ns"]]
            and record["trace_setup_ns"] >= int(parts[1]),
            "selected phase values differ")
    logical = status.split("\t")[2]
    return logical.lower() if logical in ("Sat", "Unsat") else "unknown"


def owned_scope_threads(scope):
    for attempt in range(SCOPE_SCAN_RETRIES + 1):
        pending = [scope]
        tids = set()
        visited = 0
        try:
            while pending:
                current = pending.pop()
                visited += 1
                require(visited <= MAX_SCOPE_DIRECTORIES,
                        "owned cgroup descendant directory cap exceeded")
                lines = (current / "cgroup.threads").read_text().splitlines()
                require(all(value.isdecimal() and int(value) > 0 for value in lines),
                        "malformed owned cgroup thread list")
                tids.update(int(value) for value in lines)
                require(len(tids) <= MAX_SCOPE_THREADS, "owned cgroup thread cap exceeded")
                with os.scandir(current) as entries:
                    for entry in entries:
                        require(not entry.is_symlink(), "linked owned cgroup entry")
                        if entry.is_dir(follow_symlinks=False):
                            pending.append(Path(entry.path))
            return sorted(tids)
        except OSError as error:
            state = bench_run.cgroup_state(scope)
            if error.errno in (errno.ENOENT, errno.ENODEV) and state["populated"] is False:
                return []
            if error.errno in (errno.ENOENT, errno.ENODEV) and attempt < SCOPE_SCAN_RETRIES:
                continue
            raise


def thread_identity(tid):
    raw = Path(f"/proc/{tid}/stat").read_text()
    fields = raw[raw.rfind(") ") + 2:].split()
    require(len(fields) >= 20 and fields[19].isdecimal(), "owned thread identity malformed")
    status = Path(f"/proc/{tid}/status").read_text().splitlines()
    groups = [line.split(":", 1)[1].strip() for line in status if line.startswith("Tgid:")]
    require(len(groups) == 1 and groups[0].isdecimal(), "owned thread group unavailable")
    return int(fields[19]), fields[0], int(groups[0])


def sample_owned_affinity(scope, adapter_pid, state):
    for tid in owned_scope_threads(scope):
        try:
            before, status, tgid = thread_identity(tid)
            if status in ("Z", "X", "x"):
                continue
            affinity = sorted(os.sched_getaffinity(tid))
            membership = Path(f"/proc/{tid}/cgroup").read_text()
            after, status, after_tgid = thread_identity(tid)
        except OSError as error:
            if error.errno in (errno.ENOENT, errno.ENODEV, errno.ESRCH) and not Path(f"/proc/{tid}").exists():
                continue
            raise
        if before != after or tgid != after_tgid or status in ("Z", "X", "x"):
            continue
        require(bench_run.scope_from_membership(membership) == scope,
                f"owned thread {tid} escaped BenchExec scope")
        sample = {"tid": tid, "tgid": tgid, "start_ticks": before, "affinity": affinity}
        state["observed"] += 1
        if tgid != adapter_pid:
            state["descendant_observed"] += 1
        if sample not in state["samples"]:
            if len(state["samples"]) < MAX_AFFINITY_SAMPLES:
                state["samples"].append(sample)
            elif (affinity != SELECTED_CORES or
                  tgid != adapter_pid and not any(
                      prior["tgid"] != adapter_pid for prior in state["samples"])):
                state["samples"][-1] = sample
        require(affinity == SELECTED_CORES,
                f"owned thread {tid} widened affinity to {affinity}")


def monitor_selected_affinity(scope, adapter_pid, stop, ready, state):
    state["started_monotonic_ns"] = time.monotonic_ns()
    while not stop.is_set():
        try:
            sample_owned_affinity(scope, adapter_pid, state)
        except Exception as error:
            state["failure"] = f"{type(error).__name__}: {error}"
            ready.set()
            break
        ready.set()
        stop.wait(0.005 if state["descendant_observed"] == 0 else 0.02)
    state["ended_monotonic_ns"] = time.monotonic_ns()


def selected_adapter(args, *, synthetic_driver=False):
    scope = require_supervised_selected(args, synthetic_driver=synthetic_driver)
    replay_args, row, bundle, _ = selected_contract(args)
    require(args.output.is_absolute() and not args.output.exists(),
            "selected sidecar directory must be new and absolute")
    replay_pinned.durable_directory(args.output)
    request_bytes = (args.output.parent / "request.json").read_bytes()
    marker_bytes = (args.output.parent / "tool.cgroup").read_bytes()
    replay_pinned.write_record(args.output / "adapter.identity.json", {
        "schema": "axiom-smt-selected-adapter-identity-v1", "pid": os.getpid(),
        "start_ticks": replay_pinned.proc_start_ticks(os.getpid()),
        "membership": Path("/proc/self/cgroup").read_text(),
        "request_sha256": sha(request_bytes), "marker_sha256": sha(marker_bytes),
    })
    command = [sys.executable, str(PRODUCER), "--inputs", str(args.inputs),
               "--binary", str(args.binary), "--output", str(args.output),
               "--case", args.case, "--mode", "solve", "--proof-mode", replay_args.proof_mode,
               "--capture", str(replay_args.capture), "--bundle", str(replay_args.bundle),
               "--bundle-sha256", replay_args.bundle_sha256,
               "--build-receipt", str(args.build_receipt),
               "--build-receipt-sha256", replay_args.build_receipt_sha256,
               "--attestation-root", str(args.attestation_root)]
    if replay_args.disabled_capture:
        command += ["--disabled-capture", str(replay_args.disabled_capture)]
    affinity = {"schema": "axiom-smt-selected-affinity-v1", "scope": str(scope),
                "adapter_pid": os.getpid(), "requested_cores": SELECTED_CORES,
                "observed": 0, "descendant_observed": 0, "samples": [],
                "failure": None, "started_monotonic_ns": None, "ended_monotonic_ns": None}
    stop = threading.Event()
    ready = threading.Event()
    monitor = threading.Thread(target=monitor_selected_affinity,
                               args=(scope, os.getpid(), stop, ready, affinity), daemon=True)
    monitor.start()
    if not ready.wait(timeout=1) or affinity["failure"] is not None:
        stop.set()
        monitor.join(timeout=1)
        raise ValueError("selected affinity monitor could not establish live scope before child launch")
    try:
        result = replay_pinned.proof_output_limit.run(
            command, args.output / "producer.stdout", args.output / "producer.stderr",
            args.output / "producer.result.json", PRODUCER_OUTPUT_CAP)
    finally:
        stop.set()
        monitor.join(timeout=1)
        require(not monitor.is_alive(), "selected affinity monitor did not stop")
        replay_pinned.write_record(args.output / "affinity.json", affinity)
    require(affinity["failure"] is None and affinity["descendant_observed"] > 0,
            "selected live owned descendant/thread affinity evidence incomplete")
    require(result["success"], "selected replay producer did not exit cleanly")
    raw = (args.output / "producer.stdout").read_bytes()
    errors = (args.output / "producer.stderr").read_bytes()
    require(not errors and len(raw) <= PRODUCER_OUTPUT_CAP,
            "selected replay producer stderr or output cap differs")
    lines = raw.splitlines()
    require(len(lines) == 2, "selected replay acknowledgment/inventory count differs")
    ack, summary = (load_json(line) for line in lines)
    sidecar_path = args.output / f"{args.case}.sidecar.json"
    require(sidecar_path.is_file() and not sidecar_path.is_symlink(),
            "selected final sidecar missing or symlinked")
    require(sidecar_path.stat().st_size <= MAX_SELECTED_SIDECAR_BYTES,
            "selected final sidecar exceeds bounded size")
    sidecar_bytes = sidecar_path.read_bytes()
    require(ack == {"schema": "axiom-smt-native-replay-ack-v1", "case_id": args.case,
                    "sidecar_sha256": sha(sidecar_bytes)}
            and summary == {"schema": "axiom-smt-native-replay-inventory-v1", "cases": 1,
                            "prepared": 1, "preflight_incomplete": 0},
            "selected final sidecar lacks exact post-fsync acknowledgment")
    status = validate_selected_sidecar(load_json(sidecar_bytes), replay_args, row, bundle)
    print(status, flush=True)


def selected_envelope(request):
    cores = request.get("physical_cores")
    require(request.get("probe_label") is None
            and type(cores) is list and all(type(core) is int for core in cores)
            and cores == SELECTED_CORES
            and all(type(request.get(key)) is int and request[key] == value for key, value in (
                ("cpu_seconds", SELECTED_CPU_SECONDS),
                ("wall_seconds", SELECTED_WALL_SECONDS),
                ("memory_bytes", SELECTED_MEMORY_BYTES),
                ("supervisor_deadline_seconds", SELECTED_OUTER_SECONDS),
                ("cleanup_seconds", SELECTED_CLEANUP_SECONDS))),
            "selected whole-process request differs from frozen protocol envelope")


def selected_launch_argv(request, job, *, synthetic_driver=False):
    argv = request["argv"]
    require(type(argv) is list and all(type(item) is str for item in argv)
            and request["run_id"] == job.name
            and Path(request["output_dir"]) == job.parent,
            "selected request identity or argv differs")
    if synthetic_driver and len(argv) >= 2 and argv[1] == "selected-adapter":
        return argv
    manifest_bytes = (replay_pinned.CHECKPOINT / "traces-v2/manifest.json").read_bytes()
    selection_bytes = (replay_pinned.CHECKPOINT / "selection.json").read_bytes()
    require(sha(manifest_bytes) == replay_pinned.MANIFEST_SHA256
            and load_json(manifest_bytes)["selection_sha256"] == sha(selection_bytes),
            "frozen selected launch manifest or selection differs")
    selection = load_json(selection_bytes)
    shim = selection["reference_job"]["affinity_shim"]
    packet = load_json((replay_pinned.CHECKPOINT / "reference-execution.json").read_bytes())
    python = packet["runtime_pins"]["python"]
    python_path = Path(python["path"])
    launcher = python_path.parent / "python3"
    shim_path = Path(shim["path"])
    require(packet["selection_sha256"] == sha(selection_bytes)
            and packet["affinity_shim_sha256"] == shim["sha256"]
            and shim_path.is_absolute() and shim_path.is_file() and not shim_path.is_symlink()
            and shim_path.stat().st_size == shim["bytes"] and sha(shim_path.read_bytes()) == shim["sha256"]
            and python_path.is_absolute() and python_path.is_file()
            and python_path.stat().st_size == python["bytes"]
            and sha(python_path.read_bytes()) == python["sha256"]
            and launcher.resolve() == python_path.resolve(),
            "selected Python or affinity wrapper pin differs")
    suffix = argv[4:]
    require(len(suffix) >= 2, "selected adapter argv suffix missing")
    expected_adapter = (str(Path(__file__).resolve()) if not synthetic_driver else suffix[0])
    require(Path(expected_adapter).is_absolute()
            and suffix[:2] == [expected_adapter, "selected-adapter"]
            and argv == [str(launcher), str(shim_path),
                         str(job / "comparator-affinity.json"), "0,1,2,3", *suffix],
            "selected effective wrapper/adapter argv differs")
    if not synthetic_driver:
        frozen_path = selection["reference_job"]["requests"][0]["request"]["env"]["PATH"]
        require(request["env"] == {"LC_ALL": "C", "PATH": frozen_path + ":" + str(launcher.parent),
                                   "TMPDIR": request["cwd"]},
                "selected effective child environment differs")
    return suffix


def selected_wrapper_marker(payload, suffix, pid, membership):
    marker = load_json(payload)
    require(type(marker) is dict, "selected affinity wrapper marker is not an object")
    timestamp = marker.get("monotonic_at_exec")
    require(set(marker) == {
        "pid", "expected_affinity", "observed_affinity", "comparator_argv",
        "cgroup", "monotonic_at_exec"}
        and type(marker["pid"]) is int and marker["pid"] == pid
        and type(marker["expected_affinity"]) is list
        and all(type(core) is int for core in marker["expected_affinity"])
        and marker["expected_affinity"] == SELECTED_CORES
        and type(marker["observed_affinity"]) is list
        and all(type(core) is int for core in marker["observed_affinity"])
        and marker["observed_affinity"] == SELECTED_CORES
        and marker["comparator_argv"] == suffix
        and marker["cgroup"] == membership
        and type(timestamp) in (int, float) and math.isfinite(timestamp) and timestamp > 0,
        "selected affinity wrapper marker differs")
    return marker


def require_supervised_selected(args, *, synthetic_driver=False):
    require(args.output.is_absolute() and args.output.name == "sidecar",
            "selected adapter output must be an owned supervisor sidecar directory")
    job = args.output.parent
    request_path = job / "request.json"
    marker_path = job / "tool.cgroup"
    require(job.is_dir() and not job.is_symlink() and request_path.is_file()
            and not request_path.is_symlink() and marker_path.is_file()
            and not marker_path.is_symlink() and not (job / "result.json").exists(),
            "selected solve requires an active whole-process supervisor job")
    request = load_json(request_path.read_bytes())
    marker = load_json(marker_path.read_bytes())
    if not synthetic_driver:
        selected_envelope(request)
    suffix = selected_launch_argv(request, job, synthetic_driver=synthetic_driver)
    require(suffix == sys.argv and marker["pid"] == os.getpid()
            and marker["membership"] == Path("/proc/self/cgroup").read_text(),
            "selected solve did not arrive through the pinned solver shim")
    if request["argv"] != suffix:
        wrapper_payload, _ = selected_artifact(job, "comparator-affinity.json",
                                               MAX_AFFINITY_ARTIFACT_BYTES)
        require(wrapper_payload is not None, "selected affinity wrapper marker absent")
        selected_wrapper_marker(wrapper_payload, suffix, os.getpid(), marker["membership"])
    scope = bench_run.scope_from_membership(marker["membership"])
    require(scope is not None and scope.is_dir(),
            "selected solve lacks an identified BenchExec owned scope")
    return scope


def selected_artifact(job, relative, cap):
    path = job / relative
    current = job
    for part in Path(relative).parts:
        current /= part
        require(not current.is_symlink(), f"symlinked selected artifact path: {relative}")
    if not path.exists():
        return None, {"present": False, "bytes": None, "sha256": None}
    require(path.is_file() and not path.is_symlink(), f"unsafe selected artifact: {relative}")
    require(path.stat().st_size <= cap, f"selected artifact exceeds cap: {relative}")
    payload = path.read_bytes()
    return payload, {"present": True, "bytes": len(payload), "sha256": sha(payload)}


def selected_audit(args, *, synthetic_driver=False):
    job = args.job
    report = {"schema": "axiom-smt-supervised-native-selected-v1", "run_id": None,
              "execution_status": "incomplete", "logical_result": None,
              "valid_completed_run": False, "protocol_error": None,
              "child": {"sidecar_valid": False, "acknowledged": False,
                        "producer_completed": False, "adapter_identity_valid": False,
                        "affinity_valid": False,
                        "logical_result": None,
                        "returncode": None, "signal": None, "sidecar_sha256": None},
              "outer": {"result_present": False, "runner_returncode": None,
                        "metrics": None, "supervisor": None, "outcome": None},
              "raw_artifacts": {}}
    problems = []
    if not job.is_absolute() or not job.is_dir() or job.is_symlink():
        problems.append("selected audit job directory missing or unsafe")
    else:
        raw = {}
        for relative, cap in (("request.json", PRODUCER_OUTPUT_CAP),
                              ("tool.cgroup", PRODUCER_OUTPUT_CAP),
                              ("comparator-affinity.json", MAX_AFFINITY_ARTIFACT_BYTES),
                              ("result.json", PRODUCER_OUTPUT_CAP),
                              ("runner.stdout", PRODUCER_OUTPUT_CAP),
                              ("runner.stderr", PRODUCER_OUTPUT_CAP),
                              ("tool.output", PRODUCER_OUTPUT_CAP),
                              ("sidecar/adapter.identity.json", PRODUCER_OUTPUT_CAP),
                              ("sidecar/adapter.validation.json", PRODUCER_OUTPUT_CAP),
                              ("sidecar/affinity.json", MAX_AFFINITY_ARTIFACT_BYTES),
                              ("sidecar/producer.stdout", PRODUCER_OUTPUT_CAP),
                              ("sidecar/producer.stderr", PRODUCER_OUTPUT_CAP),
                              ("sidecar/producer.result.json", PRODUCER_OUTPUT_CAP)):
            try:
                raw[relative], report["raw_artifacts"][relative] = selected_artifact(job, relative, cap)
            except (OSError, ValueError) as error:
                raw[relative] = None
                problems.append(str(error))
        request = result = replay_args = row = bundle = adapter_argv = None
        adapter_scope = identity = None
        if raw["request.json"] is None:
            problems.append("outer request absent")
        else:
            try:
                request = load_json(raw["request.json"])
                report["run_id"] = request["run_id"]
                argv = request["argv"]
                if synthetic_driver:
                    require(request.get("probe_label") == "nominal"
                            and len(argv) >= 2,
                            "synthetic selected driver is not an approved bounded probe")
                else:
                    selected_envelope(request)
                adapter_argv = selected_launch_argv(request, job,
                                                    synthetic_driver=synthetic_driver)
                selected_args = parse_selected_adapter_args(adapter_argv[2:])
                require(selected_args.output == job / "sidecar", "selected sidecar output path differs")
                replay_args, row, bundle, _ = selected_contract(selected_args, verify_query=True)
            except (OSError, ValueError, KeyError, TypeError, AttributeError, UnicodeError) as error:
                problems.append(f"selected request/attestation: {error}")
        if (raw["request.json"] is not None and raw["tool.cgroup"] is not None
                and raw["sidecar/adapter.identity.json"] is not None
                and raw["sidecar/adapter.validation.json"] is not None):
            try:
                marker = load_json(raw["tool.cgroup"])
                identity = load_json(raw["sidecar/adapter.identity.json"])
                validation = load_json(raw["sidecar/adapter.validation.json"])
                require(type(identity) is dict and set(identity) == {
                    "schema", "pid", "start_ticks", "membership", "request_sha256", "marker_sha256"}
                    and identity["schema"] == "axiom-smt-selected-adapter-identity-v1"
                    and type(identity["pid"]) is int and identity["pid"] > 0
                    and type(identity["start_ticks"]) is int and identity["start_ticks"] > 0
                    and marker == {"pid": identity["pid"], "membership": identity["membership"]}
                    and identity["request_sha256"] == sha(raw["request.json"])
                    and identity["marker_sha256"] == sha(raw["tool.cgroup"])
                    and validation == {
                        "schema": "axiom-smt-selected-adapter-validation-v1",
                        "identity_sha256": sha(raw["sidecar/adapter.identity.json"]),
                        "pid": identity["pid"], "start_ticks": identity["start_ticks"]},
                    "adapter PID/start/cgroup/request marker differs")
                adapter_scope = bench_run.scope_from_membership(identity["membership"])
                require(adapter_scope is not None,
                        "adapter marker lacks identified BenchExec scope")
                if adapter_argv is not None and request["argv"] != adapter_argv:
                    require(raw["comparator-affinity.json"] is not None,
                            "selected affinity wrapper marker absent")
                    selected_wrapper_marker(raw["comparator-affinity.json"], adapter_argv,
                                            identity["pid"], identity["membership"])
                report["child"]["adapter_identity_valid"] = True
            except (ValueError, KeyError, TypeError, AttributeError, UnicodeError) as error:
                problems.append(f"adapter identity: {error}")
        else:
            problems.append("adapter identity/validation, cgroup marker, or request absent")
        if raw["sidecar/affinity.json"] is not None:
            try:
                affinity = load_json(raw["sidecar/affinity.json"])
                require(type(affinity) is dict and set(affinity) == {
                    "schema", "scope", "adapter_pid", "requested_cores", "observed",
                    "descendant_observed", "samples", "failure", "started_monotonic_ns",
                    "ended_monotonic_ns"}
                    and affinity["schema"] == "axiom-smt-selected-affinity-v1"
                    and adapter_scope is not None and identity is not None
                    and affinity["scope"] == str(adapter_scope)
                    and affinity["adapter_pid"] == identity["pid"]
                    and affinity["requested_cores"] == SELECTED_CORES
                    and affinity["failure"] is None
                    and type(affinity["started_monotonic_ns"]) is int
                    and type(affinity["ended_monotonic_ns"]) is int
                    and 0 < affinity["started_monotonic_ns"] <= affinity["ended_monotonic_ns"]
                    and type(affinity["samples"]) is list
                    and 1 <= len(affinity["samples"]) <= MAX_AFFINITY_SAMPLES
                    and type(affinity["observed"]) is int
                    and affinity["observed"] >= len(affinity["samples"])
                    and type(affinity["descendant_observed"]) is int
                    and affinity["descendant_observed"] > 0,
                    "selected affinity record identity/counts/failure differ")
                require(all(type(sample) is dict and set(sample) == {
                    "tid", "tgid", "start_ticks", "affinity"}
                    and all(type(sample[key]) is int and sample[key] > 0 for key in (
                        "tid", "tgid", "start_ticks"))
                    and sample["affinity"] == SELECTED_CORES for sample in affinity["samples"])
                    and any(sample["tgid"] != affinity["adapter_pid"]
                            for sample in affinity["samples"]),
                    "selected live owned descendant/thread affinity sample invalid")
                report["child"]["affinity_valid"] = True
            except (ValueError, KeyError, TypeError, AttributeError, UnicodeError) as error:
                problems.append(f"selected affinity: {error}")
        else:
            problems.append("selected live affinity artifact absent")
        if replay_args is not None:
            relative = f"sidecar/{row['case_id']}.sidecar.json"
            try:
                sidecar_bytes, report["raw_artifacts"][relative] = selected_artifact(
                    job, relative, MAX_SELECTED_SIDECAR_BYTES)
                if sidecar_bytes is None:
                    problems.append("selected final sidecar absent")
                else:
                    report["child"]["sidecar_sha256"] = sha(sidecar_bytes)
                    sidecar = load_json(sidecar_bytes)
                    status = validate_selected_sidecar(sidecar, replay_args, row, bundle)
                    report["child"].update({"sidecar_valid": True, "logical_result": status,
                                            "returncode": sidecar["child_returncode"],
                                            "signal": sidecar["child_signal"]})
            except (OSError, ValueError, KeyError, TypeError, AttributeError, UnicodeError) as error:
                problems.append(f"selected final sidecar: {error}")
            producer_out = raw["sidecar/producer.stdout"]
            if producer_out is not None and report["child"]["sidecar_sha256"]:
                try:
                    lines = producer_out.splitlines()
                    require(len(lines) == 2, "producer acknowledgment/inventory count differs")
                    ack, summary = (load_json(line) for line in lines)
                    require(ack == {"schema": "axiom-smt-native-replay-ack-v1",
                                    "case_id": row["case_id"],
                                    "sidecar_sha256": report["child"]["sidecar_sha256"]}
                            and summary == {"schema": "axiom-smt-native-replay-inventory-v1",
                                            "cases": 1, "prepared": 1, "preflight_incomplete": 0},
                            "producer post-fsync acknowledgment differs")
                    report["child"]["acknowledged"] = True
                except (ValueError, KeyError, TypeError, AttributeError, UnicodeError) as error:
                    problems.append(f"producer acknowledgment: {error}")
            marker_bytes = raw["sidecar/producer.result.json"]
            if marker_bytes is not None:
                try:
                    marker = load_json(marker_bytes)
                    stdout = raw["sidecar/producer.stdout"]
                    stderr = raw["sidecar/producer.stderr"]
                    require(stdout is not None and stderr is not None
                            and marker["schema"] == "proof-output-limit/v1"
                            and marker["success"] is True and marker["failure_category"] is None
                            and marker["child_returncode"] == 0 and marker["child_signal"] is None
                            and marker["interrupt_signal"] is None and marker["streams_complete"] is True
                            and marker["cap_bytes"] == PRODUCER_OUTPUT_CAP
                            and marker["retained_bytes"] == marker["observed_bytes"] == len(stdout) + len(stderr)
                            and marker["stdout"] == {"bytes": len(stdout), "sha256": sha(stdout)}
                            and marker["stderr"] == {"bytes": len(stderr), "sha256": sha(stderr)}
                            and not stderr, "producer process marker/raw transcript differs")
                    report["child"]["producer_completed"] = True
                except (ValueError, KeyError, TypeError, AttributeError, UnicodeError) as error:
                    problems.append(f"producer process marker: {error}")
        if raw["result.json"] is not None:
            try:
                result = load_json(raw["result.json"])
                report["outer"]["result_present"] = True
                report["outer"]["supervisor"] = result.get("supervisor")
                report["outer"]["metrics"] = result.get("outcome", {}).get("metrics")
                report["outer"]["runner_returncode"] = result.get("supervisor", {}).get("runner_returncode")
                report["outer"]["outcome"] = result.get("outcome")
                require(request is not None and result["run_id"] == request["run_id"]
                        and result["solver_argv"] == request["argv"],
                        "outer result request/argv differs")
                require(result["raw_artifacts"] == {
                    "runner_stdout": "runner.stdout", "runner_stderr": "runner.stderr",
                    "tool_stdout_stderr_combined": "tool.output"},
                    "outer raw artifact map differs")
                require(all(raw[name] is not None for name in (
                    "runner.stdout", "runner.stderr", "tool.output")),
                    "outer runner raw artifacts absent")
                supervisor = result["supervisor"]
                require(supervisor["runner_returncode"] == 0
                        and not any(supervisor.get(key) for key in (
                            "cleanup_failed", "cleanup_intervened", "supervisor_deadline_hit",
                            "interrupted", "supervisor_error", "cleanup_errors")),
                        "outer supervisor did not complete cleanly")
                after = supervisor["cgroup_after_cleanup"]
                require(supervisor["owned_cgroup"] and supervisor["cgroup_identity_source"]
                        in ("runexec", "solver shim") and after["populated"] is False
                        and after["pids"] == [] and after["path"] == supervisor["owned_cgroup"]
                        and adapter_scope is not None
                        and str(adapter_scope) == supervisor["owned_cgroup"]
                        and not after.get("error"), "owned scope identity or cleanup differs")
                preflight = result["preflight"]
                require(preflight["physical_cores_requested"] == request["physical_cores"]
                        and set(request["physical_cores"]) <= set(preflight["effective_affinity"])
                        and preflight["delegation"] == "BenchExec user systemd scope",
                        "outer four-core affinity/preflight differs")
                command = result["command"]
                divider = command.index("--")
                launch = command[divider + 1:]
                resource_flags = ["--no-container", "--input", "/dev/null",
                                  "--memlimit", f"{request['memory_bytes']}B",
                                  "--timelimit", f"{request['cpu_seconds']}s",
                                  "--walltimelimit", f"{request['wall_seconds']}s",
                                  "--dir", request["cwd"], "--output", str(job / "tool.output")]
                command_head = command[:divider]
                core_list = ",".join(map(str, request["physical_cores"]))
                if "BenchExec cpuset" in preflight["affinity"]:
                    require(Path(command_head[0]).name == "runexec" and
                            command_head[1:] == [*resource_flags, "--cores", core_list],
                            "outer BenchExec cpuset/resource command differs")
                else:
                    require(Path(command_head[0]).name == "taskset"
                            and command_head[1:3] == ["--cpu-list", core_list]
                            and Path(command_head[3]).name == "runexec"
                            and command_head[4:] == resource_flags,
                            "outer taskset/BenchExec resource command differs")
                require(launch == [sys.executable, str(HERE / "exec_solver.py"),
                                   str(job / "request.json")],
                        "outer runner launch differs")
                stderr_lines = raw["runner.stderr"].decode("utf-8").splitlines()
                require(len(stderr_lines) == 2, "outer runner stderr line count differs")
                stderr_parts = []
                for line in stderr_lines:
                    match = re.fullmatch(r"\d{4}-\d\d-\d\d \d\d:\d\d:\d\d,\d{3} - INFO - (.*)", line)
                    require(match is not None, "outer runner stderr log format differs")
                    stderr_parts.append(match.group(1))
                require(stderr_parts == [f"Starting command {shlex.join(launch)}",
                                         f"Writing output to {job / 'tool.output'}"],
                        "outer runner stderr command/output differs")
                require(result["adapter_revision_sha256"] == sha(
                    (HERE / "run.py").read_bytes() + (HERE / "exec_solver.py").read_bytes()),
                    "outer runner revision differs")
                require(result["solver_env"] == request["env"]
                        and result["solver_env_policy"] == "replace inherited environment",
                        "outer solver environment differs")
                reparsed = bench_run.parse_result(raw["runner.stdout"],
                                                  supervisor["runner_returncode"],
                                                  raw["tool.output"], launch)
                require(reparsed == result["outcome"]
                        and reparsed["valid_completed_run"] is True
                        and all(metric["available"] for metric in reparsed["metrics"].values())
                        and reparsed["logical_result"] == report["child"]["logical_result"],
                        "outer runner header, metrics, or canonical status differs")
            except (OSError, ValueError, KeyError, TypeError, AttributeError, UnicodeError, IndexError) as error:
                problems.append(f"outer envelope: {error}")
        else:
            problems.append("outer result absent; runner exit and accounting unavailable")
    if synthetic_driver:
        problems.append("synthetic selected driver is noncanonical candidate evidence")
    complete = (not problems and report["child"]["sidecar_valid"]
                and report["child"]["acknowledged"] and report["child"]["producer_completed"]
                and report["outer"]["result_present"])
    report["valid_completed_run"] = bool(complete)
    report["logical_result"] = report["child"]["logical_result"] if complete else None
    report["execution_status"] = "completed" if complete else (
        "protocol_error" if report["outer"]["result_present"] else "incomplete")
    report["protocol_error"] = "; ".join(problems) if problems else None
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0 if complete else 1


def parse_adapter_args(argv):
    parser = argparse.ArgumentParser()
    parser.add_argument("--fixture-input", type=Path, required=True)
    parser.add_argument("--fixture-capture", type=Path, required=True)
    parser.add_argument("--fixture-disabled-capture", type=Path)
    parser.add_argument("--fixture-trace", type=Path, required=True)
    parser.add_argument("--binary", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--proof-mode", choices=("disabled", "enabled"), required=True)
    return parser.parse_args(argv)


def parse_selected_adapter_args(argv):
    parser = argparse.ArgumentParser()
    parser.add_argument("--attestation-root", type=Path, required=True)
    parser.add_argument("--inputs", type=Path, required=True)
    parser.add_argument("--case", required=True)
    parser.add_argument("--build-mode", choices=tuple(SELECTED_MODES), required=True)
    parser.add_argument("--binary", type=Path, required=True)
    parser.add_argument("--build-receipt", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    return parser.parse_args(argv)


def main():
    require(len(sys.argv) >= 2, "usage: native_sidecar.py adapter|audit ...")
    if sys.argv[1] == "adapter":
        adapter(parse_adapter_args(sys.argv[2:]))
    elif sys.argv[1] == "selected-adapter":
        selected_adapter(parse_selected_adapter_args(sys.argv[2:]))
    elif sys.argv[1] == "audit":
        parser = argparse.ArgumentParser()
        parser.add_argument("--job", type=Path, required=True)
        return audit(parser.parse_args(sys.argv[2:]))
    elif sys.argv[1] == "selected-audit":
        parser = argparse.ArgumentParser()
        parser.add_argument("--job", type=Path, required=True)
        return selected_audit(parser.parse_args(sys.argv[2:]))
    else:
        raise ValueError("usage: native_sidecar.py adapter|audit|selected-adapter|selected-audit ...")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError, KeyError, TypeError, UnicodeError) as error:
        print(f"axiom-native-sidecar: {error}", file=sys.stderr)
        sys.exit(1)
