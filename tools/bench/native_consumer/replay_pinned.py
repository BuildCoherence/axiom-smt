#!/usr/bin/env python3
import argparse
import base64
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
AXIOM = HERE.parents[2]
CHECKPOINT = AXIOM / "tools/bench/checkpoint"
sys.path.insert(0, str(CHECKPOINT))
import build_receipt  # noqa: E402
import proof_output_limit  # noqa: E402

MANIFEST_SHA256 = "43a36567eb2767ee4ba373e1e10c0e1e66a058bcc548f8e16b965ad3dd5d31f9"
SELECTED_BUNDLE_SCHEMA = "axiom-smt-selected-attestation-bundle-v1"
ATTESTATION_PIN = CHECKPOINT / "selected-attestation-pin-v2.json"
ATTESTATION_PIN_SCHEMA = "axiom-smt-selected-attestation-pin-v1"
ATTESTATION_SCHEMA = "axiom-smt-selected-attestation-v1"
SELECTED_ADAPTER = HERE.parent / "native_sidecar.py"
ATTESTATION_MAX_BYTES = 16 * 1024 * 1024
MAX_CHILD_TRANSCRIPT_BYTES = 64 * 1024 * 1024
SOURCE_FILES = (
    "Cargo.toml", "Cargo.lock", "crates/native-consumer/Cargo.toml",
    "crates/native-consumer/src/lib.rs", "crates/native-consumer/src/main.rs",
    "crates/native-consumer/src/replay.rs", "crates/native-consumer/src/trace.rs",
    "tools/bench/native_consumer/replay_pinned.py",
)
UNKNOWN_STATUSES = frozenset({
    "Unknown(IncompleteReasoning)",
    "Unknown(CertificateRejected)",
    "Unknown(Stopped(Cancelled))",
    "Unknown(Stopped(TimedOut))",
    "Unknown(Stopped(ResourceExhausted(Steps)))",
    "Unknown(Stopped(ResourceExhausted(Conflicts)))",
    "Unknown(Stopped(ResourceExhausted(IdentityCapacity)))",
})


def sha(payload):
    return hashlib.sha256(payload).hexdigest()


def source_hash():
    digest = hashlib.sha256()
    for name in SOURCE_FILES:
        payload = (AXIOM / name).read_bytes()
        digest.update(name.encode() + b"\0" + str(len(payload)).encode() + b"\0" + payload)
    return digest.hexdigest()


def safe_identity(identity):
    path = Path(identity)
    return not path.is_absolute() and bool(path.parts) and all(part not in (".", "..") for part in path.parts)


def read_pin(path, length, digest, label):
    if not path.is_file() or path.is_symlink():
        raise ValueError(f"{label} missing or symlinked: {path}")
    payload = path.read_bytes()
    if len(payload) != length or sha(payload) != digest:
        raise ValueError(f"{label} size or SHA256 differs: {path}")
    return payload


def record_path(output, case_id):
    return output / f"{case_id}.sidecar.json"


def fsync_directory(path):
    descriptor = os.open(path, os.O_RDONLY | os.O_DIRECTORY)
    try:
        os.fsync(descriptor)
    finally:
        os.close(descriptor)


def durable_directory(path):
    missing = []
    current = path
    while not current.exists() and not current.is_symlink():
        missing.append(current)
        current = current.parent
    if current.is_symlink() or not current.is_dir():
        raise ValueError(f"unsafe output directory: {current}")
    for directory in reversed(missing):
        directory.mkdir()
        fsync_directory(directory.parent)
        fsync_directory(directory)
    if path.is_symlink() or not path.is_dir():
        raise ValueError(f"unsafe output directory: {path}")


def write_record(path, record):
    payload = (json.dumps(record, indent=2, sort_keys=True) + "\n").encode()
    temporary = None
    try:
        with tempfile.NamedTemporaryFile(dir=path.parent, prefix=f".{path.name}.", delete=False) as target:
            temporary = Path(target.name)
            target.write(payload)
            target.flush()
            os.fsync(target.fileno())
        os.replace(temporary, path)
        temporary = None
        fsync_directory(path.parent)
    finally:
        if temporary is not None:
            temporary.unlink(missing_ok=True)
    return sha(payload)


def acknowledge(record, digest):
    print(json.dumps({"schema": "axiom-smt-native-replay-ack-v1", "case_id": record["case_id"],
                      "sidecar_sha256": digest}, sort_keys=True), flush=True)


def strict_json(payload):
    def pairs(items):
        result = {}
        for key, value in items:
            if key in result:
                raise ValueError("duplicate attestation JSON key")
            result[key] = value
        return result
    return json.loads(payload, object_pairs_hook=pairs,
                      parse_constant=lambda value: (_ for _ in ()).throw(
                          ValueError(f"nonfinite attestation JSON: {value}")))


def attestation_file(root, relative):
    relative = Path(relative)
    if (relative.is_absolute() or not relative.parts or
            any(part in (".", "..") for part in relative.parts)):
        raise ValueError("unsafe attestation artifact path")
    path = root
    for part in relative.parts:
        path /= part
        if path.is_symlink():
            raise ValueError(f"symlinked attestation artifact: {path}")
    if not path.is_file():
        raise ValueError(f"missing attestation artifact: {path}")
    return path


def pinned_attestation(root):
    if not root or not root.is_absolute() or root.is_symlink() or not root.is_dir():
        raise ValueError("selected solve requires an absolute, nonsymlinked attestation root")
    if not ATTESTATION_PIN.is_file() or ATTESTATION_PIN.is_symlink():
        raise ValueError("independent selected attestation pin missing")
    pin = strict_json(ATTESTATION_PIN.read_bytes())
    if (type(pin) is not dict or set(pin) != {"schema", "inventory_sha256"} or
            pin["schema"] != ATTESTATION_PIN_SCHEMA or
            not isinstance(pin["inventory_sha256"], str) or
            len(pin["inventory_sha256"]) != 64 or
            any(character not in "0123456789abcdef" for character in pin["inventory_sha256"])):
        raise ValueError("independent selected attestation pin invalid")
    inventory_path = attestation_file(root, "inventory.json")
    if inventory_path.stat().st_size > ATTESTATION_MAX_BYTES:
        raise ValueError("selected attestation inventory exceeds cap")
    payload = inventory_path.read_bytes()
    if sha(payload) != pin["inventory_sha256"]:
        raise ValueError("selected attestation inventory differs from independent pin")
    inventory = strict_json(payload)
    categories = ("matched", "unsupported", "stopped/no-snapshot", "malformed",
                  "implementation-error")
    if (type(inventory) is not dict or
            set(inventory) != {"schema", "complete", "selection_sha256", "manifest_sha256", "counts", "rows"} or
            inventory["schema"] != ATTESTATION_SCHEMA or inventory["complete"] is not True or
            type(inventory["counts"]) is not dict or set(inventory["counts"]) != set(categories) or
            type(inventory["rows"]) is not list or
            len(inventory["rows"]) != 204):
        raise ValueError("selected all-mode attestation incomplete")
    seen = set()
    observed = {category: 0 for category in categories}
    for row in inventory["rows"]:
        if type(row) is not dict or row.get("category") not in observed:
            raise ValueError("selected attestation row invalid")
        key = (row.get("case_id"), row.get("mode"))
        if (key in seen or row.get("mode") not in
                ("compiled-out", "compiled-in-disabled", "enabled")):
            raise ValueError("selected attestation row duplicate or mode invalid")
        seen.add(key)
        observed[row["category"]] += 1
    if observed != inventory["counts"]:
        raise ValueError("selected attestation row counts differ")
    selection_bytes = (CHECKPOINT / "selection.json").read_bytes()
    if sha(selection_bytes) != inventory["selection_sha256"]:
        raise ValueError("selected attestation no longer matches frozen selection")
    selection = strict_json(selection_bytes)
    cases = selection["cases"]
    case_ids = {case["case_id"] for case in cases}
    if len(cases) != 68 or len(case_ids) != 68 or seen != {
            (case_id, mode) for case_id in case_ids
            for mode in ("compiled-out", "compiled-in-disabled", "enabled")}:
        raise ValueError("selected attestation lacks the exact 68-by-three case/mode set")
    return inventory, pin["inventory_sha256"]


def selected_solve_row(args, record, bundle):
    inventory, _ = pinned_attestation(args.attestation_root)
    if (inventory["selection_sha256"] != record["selection_sha256"] or
            inventory["manifest_sha256"] != record["manifest_sha256"]):
        raise ValueError("selected attestation selection or manifest differs")
    rows = [row for row in inventory["rows"] if row["case_id"] == record["case_id"]
            and row["mode"] == bundle["build_mode"]]
    if len(rows) != 1 or rows[0]["category"] != "matched":
        raise ValueError("selected case and build mode lack a matched attestation row")
    row = rows[0]
    required = {"identity": record["identity"], "original_sha256": record["original_sha256"],
                "trace_sha256": record["plain_trace_sha256"],
                "capture_sha256": bundle["capture_sha256"],
                "bundle_sha256": args.bundle_sha256,
                "native_binary_sha256": record["binary_sha256"],
                "native_build_receipt_sha256": args.build_receipt_sha256,
                "cli_binary_sha256": bundle["cli_binary_sha256"],
                "cli_build_receipt_sha256": bundle["cli_build_receipt_sha256"]}
    if any(row.get(key) != value for key, value in required.items()):
        raise ValueError("selected attestation row identity, trace, capture, or build differs")
    bundle_path = attestation_file(args.attestation_root, row["bundle_file"])
    capture_path = attestation_file(args.attestation_root, row["capture_file"])
    if (args.bundle != bundle_path or args.capture != capture_path or
            sha(bundle_path.read_bytes()) != row["bundle_sha256"] or
            sha(capture_path.read_bytes()) != row["capture_sha256"]):
        raise ValueError("selected bundle or capture differs from retained attestation")
    if bundle["build_mode"] == "enabled":
        disabled_path = attestation_file(args.attestation_root,
                                         f"compiled-in-disabled/{record['case_id']}/capture/stdout.raw")
        if args.disabled_capture != disabled_path or sha(disabled_path.read_bytes()) != bundle["disabled_capture_sha256"]:
            raise ValueError("enabled selected disabled capture differs")
    elif args.disabled_capture is not None:
        raise ValueError("disabled selected solve has an extra capture")
    if (type(row.get("prepared")) is not list or len(row["prepared"]) != 1 or
            not isinstance(row["prepared"][0], str)):
        raise ValueError("selected attestation prepared snapshot missing")
    return row


def proc_start_ticks(pid):
    raw = Path(f"/proc/{pid}/stat").read_text()
    tail = raw[raw.rfind(")") + 2:].split()
    if len(tail) < 20 or not tail[19].isdecimal():
        raise ValueError("adapter process start identity unavailable")
    return int(tail[19])


def require_supervised_selected_solve(output):
    job = output.parent
    request_path = job / "request.json"
    marker_path = job / "tool.cgroup"
    identity_path = output / "adapter.identity.json"
    if (not output.is_absolute() or output.name != "sidecar" or
            not job.is_dir() or job.is_symlink() or
            any(not path.is_file() or path.is_symlink() for path in
                (request_path, marker_path, identity_path)) or
            (job / "result.json").exists()):
        raise ValueError("selected solve requires a live supervised adapter parent")
    request_bytes = request_path.read_bytes()
    marker_bytes = marker_path.read_bytes()
    request = strict_json(request_bytes)
    marker = strict_json(marker_bytes)
    identity_bytes = identity_path.read_bytes()
    identity = strict_json(identity_bytes)
    parent_pid = os.getppid()
    sys.path.insert(0, str(HERE.parent))
    from native_sidecar import selected_launch_argv
    adapter_argv = selected_launch_argv(
        request, job, synthetic_driver=SELECTED_ADAPTER != HERE.parent / "native_sidecar.py")
    if adapter_argv[:2] != [str(SELECTED_ADAPTER), "selected-adapter"]:
        raise ValueError("selected solve adapter argv differs")
    if (type(identity) is not dict or set(identity) !=
            {"schema", "pid", "start_ticks", "membership", "request_sha256", "marker_sha256"} or
            identity["schema"] != "axiom-smt-selected-adapter-identity-v1" or
            type(identity["pid"]) is not int or identity["pid"] != parent_pid or
            type(identity["start_ticks"]) is not int or identity["start_ticks"] < 0 or
            identity["start_ticks"] != proc_start_ticks(parent_pid) or
            identity["membership"] != Path(f"/proc/{parent_pid}/cgroup").read_text() or
            identity["membership"] != Path("/proc/self/cgroup").read_text() or
            identity["request_sha256"] != sha(request_bytes) or
            identity["marker_sha256"] != sha(marker_bytes) or
            marker != {"pid": parent_pid, "membership": identity["membership"]} or
            request.get("run_id") != job.name or
            request.get("output_dir") != str(job.parent) or
            "--output" not in adapter_argv or
            adapter_argv[adapter_argv.index("--output") + 1] != str(output)):
        raise ValueError("selected solve adapter PID/start/cgroup/request identity differs")
    command = Path(f"/proc/{parent_pid}/cmdline").read_bytes().rstrip(b"\0").split(b"\0")
    expected = [arg.encode() for arg in adapter_argv]
    if len(command) != len(expected) + 1 or command[1:] != expected or \
            proc_start_ticks(parent_pid) != identity["start_ticks"]:
        raise ValueError("selected solve producer was not launched by pinned adapter process")
    import run as bench_run
    scope = bench_run.scope_from_membership(identity["membership"])
    if scope is None or not scope.is_dir():
        raise ValueError("selected solve adapter lacks active BenchExec scope")
    write_record(output / "adapter.validation.json", {
        "schema": "axiom-smt-selected-adapter-validation-v1",
        "identity_sha256": sha(identity_bytes), "pid": parent_pid,
        "start_ticks": identity["start_ticks"],
    })


def reject_protocol(path, record, message):
    record["outcome"] = "protocol-error"
    record["error"] = message
    write_record(path, record)
    raise RuntimeError(message)


def new_record(case_id, identity, args, binary_hash, client_hash, global_setup_ns):
    return {
        "schema": "axiom-smt-native-replay-sidecar-v3",
        "source_kind": "fixture" if args.fixture_input else "selected",
        "case_id": case_id,
        "identity": identity,
        "proof_mode": args.proof_mode,
        "mode": args.mode,
        "manifest_sha256": None,
        "selection_sha256": None,
        "original_sha256": None,
        "packed_trace_sha256": None,
        "plain_trace_sha256": None,
        "capture_sha256": None,
        "disabled_capture_sha256": None,
        "capture_normalization": None,
        "bundle_sha256": None,
        "build_receipt_sha256": None,
        "build_mode": None,
        "cli_binary_sha256": None,
        "cli_build_receipt_sha256": None,
        "client_source_sha256": client_hash,
        "binary_sha256": binary_hash,
        "global_setup_ns": global_setup_ns,
        "trace_setup_ns": None,
        "typed_construction_ns": None,
        "check_artifacts_ns": None,
        "output_ns": None,
        "outcome": "pending",
        "child_returncode": None,
        "child_signal": None,
        "child_stdout_b64": None,
        "child_stderr_b64": None,
        "child_stdout_bytes": None,
        "child_stderr_bytes": None,
        "child_capture_failure_category": None,
        "child_streams_complete": None,
        "child_observed_bytes": None,
        "capture_compile_failure_category": None,
        "fixture_compile_returncode": None,
        "fixture_compile_signal": None,
        "fixture_compile_failure_category": None,
        "fixture_compile_stdout_b64": None,
        "fixture_compile_stderr_b64": None,
        "fixture_compile_stdout_bytes": None,
        "fixture_compile_stderr_bytes": None,
        "fixture_compile_stdout_sha256": None,
        "prepared": [],
        "statuses": [],
    }


def capture_lines(payload, original, proof_bit, expected_checks=None):
    lines = payload.splitlines(keepends=True)
    if (len(lines) < 4 or lines[0] != b"axiom-smt-cli-capture\t1\n"
            or lines[1] != b"input\t" + original.hex().encode("ascii") + b"\n"
            or not lines[-1].startswith(b"end\tcomplete\t")):
        raise ValueError("CLI capture header, original, or complete trailer differs")
    queries = [index for index, line in enumerate(lines) if line.startswith(b"query\t")]
    trailer = lines[-1].removesuffix(b"\n").split(b"\t")
    try:
        if len(trailer) != 3 or not lines[-1].endswith(b"\n"):
            raise ValueError
        count = int(trailer[2])
    except ValueError:
        raise ValueError("CLI complete trailer count differs") from None
    if count < 1 or len(queries) != count or expected_checks is not None and count != expected_checks:
        raise ValueError("CLI capture check count differs")
    for ordinal, index in enumerate(queries):
        fields = lines[index].removesuffix(b"\n").split(b"\t")
        if len(fields) != 7 or fields[0:2] != [b"query", str(ordinal).encode()] or fields[-1] != proof_bit:
            raise ValueError("CLI query proof mode or shape differs")
    return lines, queries


def fixture_capture(payload, original, proof_bit):
    return capture_lines(payload, original, proof_bit, 1)


def compare_enabled_capture(actual, disabled, original, expected_checks=None):
    actual_lines, actual_queries = capture_lines(actual, original, b"1", expected_checks)
    disabled_lines, disabled_queries = capture_lines(disabled, original, b"0", expected_checks)
    expected = disabled_lines.copy()
    for index in disabled_queries:
        expected[index] = expected[index][:-2] + b"1\n"
    if actual_queries != disabled_queries or actual_lines != expected:
        raise ValueError("enabled CLI capture differs beyond query proof-mode bits")


def verify_selected_receipt(args):
    if args.mode == "prepare":
        receipt = build_receipt.verify(AXIOM, args.binary, args.build_receipt,
                                       args.build_receipt_sha256)
    else:
        receipt = build_receipt.verify_runtime(AXIOM, args.binary, args.build_receipt,
                                               args.build_receipt_sha256)
    if receipt["interface"] != "native" or receipt["certify"] != "out":
        raise ValueError("selected receipt requires a native certify-out build")
    return receipt


def bounded_child(command, directory):
    stdout_path = directory / "stdout.raw"
    stderr_path = directory / "stderr.raw"
    result_path = directory / "capture.result.json"
    result = proof_output_limit.run(command, stdout_path, stderr_path, result_path, MAX_CHILD_TRANSCRIPT_BYTES)
    raw_stdout, raw_stderr = stdout_path.read_bytes(), stderr_path.read_bytes()
    if (result["retained_bytes"] != len(raw_stdout) + len(raw_stderr)
            or result["retained_bytes"] > MAX_CHILD_TRANSCRIPT_BYTES
            or result["stdout"] != {"bytes": len(raw_stdout), "sha256": sha(raw_stdout)}
            or result["stderr"] != {"bytes": len(raw_stderr), "sha256": sha(raw_stderr)}):
        raise ValueError("bounded child capture marker differs from retained raw bytes")
    return result, raw_stdout, raw_stderr


def selected_bundle(args, record, original, plain, capture, disabled, binary_hash):
    if not args.bundle or not args.bundle_sha256 or not args.build_receipt or not args.build_receipt_sha256:
        raise ValueError("selected replay requires external bundle and build-receipt SHA256 pins")
    if args.bundle.is_symlink() or args.build_receipt.is_symlink():
        raise ValueError("bundle or build receipt is symlinked")
    bundle_bytes = args.bundle.read_bytes()
    if sha(bundle_bytes) != args.bundle_sha256:
        raise ValueError("selected bundle differs from external SHA256 pin")
    bundle = json.loads(bundle_bytes)
    if not isinstance(bundle, dict):
        raise ValueError("selected bundle must be an object")
    build = verify_selected_receipt(args)
    if build["interface"] != "native":
        raise ValueError("selected build receipt is not native")
    build_mode = ("compiled-out" if build["proofs"] == "out" else
                  "enabled" if args.proof_mode == "enabled" else "compiled-in-disabled")
    if build["proofs"] == "out" and args.proof_mode == "enabled":
        raise ValueError("compiled-out native binary refuses enabled proof mode")
    required = {
        "schema": SELECTED_BUNDLE_SCHEMA,
        "case_id": record["case_id"], "identity": record["identity"],
        "selection_sha256": record["selection_sha256"],
        "manifest_sha256": record["manifest_sha256"],
        "original_sha256": sha(original), "plain_trace_sha256": sha(plain),
        "packed_trace_sha256": record["packed_trace_sha256"],
        "capture_sha256": sha(capture), "disabled_capture_sha256": sha(disabled),
        "proof_mode": args.proof_mode, "build_mode": build_mode,
        "native_binary_sha256": binary_hash,
        "native_build_receipt_sha256": args.build_receipt_sha256,
    }
    if any(bundle.get(key) != value for key, value in required.items()):
        raise ValueError("selected bundle case, build, mode, input, trace, or capture differs")
    if set(bundle) != set(required) | {"cli_binary_sha256", "cli_build_receipt_sha256"}:
        raise ValueError("selected bundle fields differ")
    for key in ("cli_binary_sha256", "cli_build_receipt_sha256"):
        if not isinstance(bundle[key], str) or len(bundle[key]) != 64 or any(character not in "0123456789abcdef" for character in bundle[key]):
            raise ValueError(f"selected bundle {key} differs")
    record["bundle_sha256"] = args.bundle_sha256
    record["build_receipt_sha256"] = args.build_receipt_sha256
    record["build_mode"] = build_mode
    record["cli_binary_sha256"] = bundle["cli_binary_sha256"]
    record["cli_build_receipt_sha256"] = bundle["cli_build_receipt_sha256"]
    record["capture_sha256"] = sha(capture)
    record["disabled_capture_sha256"] = sha(disabled)
    record["capture_normalization"] = "query-proof-mode-0-to-1" if args.proof_mode == "enabled" else "none"
    return selected_solve_row(args, record, bundle) if args.mode == "solve" else None


def compile_capture(binary, original_path, capture_path, expected_trace, record):
    with tempfile.TemporaryDirectory(prefix="axiom-selected-compile-output-") as temporary:
        result, compiled, errors = bounded_child(
            [str(binary), "compile", str(original_path), str(capture_path)], Path(temporary))
    record["capture_compile_returncode"] = result["child_returncode"]
    record["capture_compile_signal"] = result["child_signal"]
    record["capture_compile_failure_category"] = result["failure_category"]
    record["capture_compile_stdout_b64"] = base64.b64encode(compiled).decode("ascii")
    record["capture_compile_stderr_b64"] = base64.b64encode(errors).decode("ascii")
    record["capture_compile_stdout_bytes"] = len(compiled)
    record["capture_compile_stderr_bytes"] = len(errors)
    record["capture_compile_stdout_sha256"] = sha(compiled)
    if result["failure_category"] == "output_cap":
        raise ValueError("native capture compiler exceeded bounded transcript cap")
    if not result["success"] or errors or compiled != expected_trace:
        raise ValueError("native compilation of same-mode CLI capture differs from pinned trace")


def run_native(args, original, plain, start, path, record, expected_prepared=None):
    with tempfile.TemporaryDirectory(prefix="axiom-native-replay-") as temporary:
        source_path = Path(temporary) / "original.smt2"
        trace_path = Path(temporary) / "trace.tsv"
        binary_path = Path(temporary) / "native-client"
        try:
            source_path.write_bytes(original)
            trace_path.write_bytes(plain)
            shutil.copyfile(args.binary, binary_path)
            if sha(binary_path.read_bytes()) != record["binary_sha256"]:
                raise ValueError("native binary changed after verification")
            binary_path.chmod(0o755)
        except (OSError, ValueError) as error:
            record["trace_setup_ns"] = time.perf_counter_ns() - start
            record["outcome"] = "staging-error"
            record["error"] = str(error)
            write_record(path, record)
            raise
        setup_ns = time.perf_counter_ns() - start
        command = [str(binary_path), "replay", str(source_path), str(trace_path), args.mode, args.proof_mode]
        try:
            result, raw_stdout, raw_stderr = bounded_child(command, Path(temporary))
        except OSError as error:
            record["trace_setup_ns"] = setup_ns
            record["outcome"] = "launch-error"
            record["error"] = str(error)
            write_record(path, record)
            raise
    record["trace_setup_ns"] = setup_ns
    record["child_returncode"] = result["child_returncode"]
    record["child_signal"] = result["child_signal"]
    record["child_capture_failure_category"] = result["failure_category"]
    record["child_streams_complete"] = result["streams_complete"]
    record["child_observed_bytes"] = result["observed_bytes"]
    if result["failure_category"] == "launch_error":
        record["outcome"] = "launch-error"
        write_record(path, record)
        raise RuntimeError(f"native child failed to launch: {record['case_id']}")
    record["child_stdout_b64"] = base64.b64encode(raw_stdout).decode("ascii")
    record["child_stderr_b64"] = base64.b64encode(raw_stderr).decode("ascii")
    record["child_stdout_bytes"] = len(raw_stdout)
    record["child_stderr_bytes"] = len(raw_stderr)
    if result["failure_category"] == "output_cap":
        record["outcome"] = "output-limit"
        write_record(path, record)
        raise RuntimeError(f"native child exceeded bounded transcript cap: {record['case_id']}")
    if result["failure_category"] in ("io_error", "interrupted"):
        record["outcome"] = "capture-error"
        write_record(path, record)
        raise RuntimeError(f"native child capture failed: {record['case_id']}: {result['failure_category']}")
    if result["child_returncode"] < 0:
        record["outcome"] = "external-termination"
        write_record(path, record)
        raise RuntimeError(f"native child terminated by signal {record['child_signal']}: {record['case_id']}")
    if result["child_returncode"] > 0:
        record["outcome"] = "client-error"
        record["error"] = raw_stderr.decode("utf-8", errors="replace")[:1000]
        write_record(path, record)
        raise RuntimeError(f"native client error {record['case_id']}: {record['error']}")
    try:
        lines = raw_stdout.decode("utf-8").splitlines()
        phase_lines = raw_stderr.decode("utf-8").splitlines()
    except UnicodeDecodeError:
        reject_protocol(path, record, f"native replay output is not UTF-8: {record['case_id']}")
    case_id = record["case_id"]
    if len(lines) != 3 + int(args.mode == "solve") or lines[0] != "axiom-smt-native-replay\t1" or lines[-1] != "end\t1":
        reject_protocol(path, record, f"native replay protocol differs: {case_id}")
    prepared = lines[1].split("\t")
    if len(prepared) != 10 or prepared[0:2] != ["prepared", "0"] or prepared[9] != args.proof_mode.capitalize():
        reject_protocol(path, record, f"native replay prepared schema differs: {case_id}")
    record["prepared"] = [lines[1]]
    if expected_prepared is not None and lines[1] != expected_prepared:
        reject_protocol(path, record, f"native replay differs from attested prepared snapshot: {case_id}")
    if args.mode == "solve":
        status = lines[2].split("\t")
        if len(status) != 3 or status[0:2] != ["status", "0"] or status[2] not in {"Sat", "Unsat"} | UNKNOWN_STATUSES:
            reject_protocol(path, record, f"native replay status schema differs: {case_id}")
        record["statuses"] = [lines[2]]
    if len(phase_lines) != 1:
        reject_protocol(path, record, f"native replay phase protocol differs: {case_id}")
    phase = phase_lines[0].split("\t")
    if len(phase) != 5 or phase[0] != "phase":
        reject_protocol(path, record, f"native replay phase protocol differs: {case_id}")
    try:
        native_setup, construction, check, output = map(int, phase[1:])
    except ValueError:
        reject_protocol(path, record, f"native replay phase values differ: {case_id}")
    if min(native_setup, construction, check, output) < 0:
        reject_protocol(path, record, f"native replay phase values negative: {case_id}")
    record["trace_setup_ns"] += native_setup
    record["typed_construction_ns"] = construction
    record["check_artifacts_ns"] = check
    record["output_ns"] = output
    record["outcome"] = "prepared" if args.mode == "prepare" else "solved"
    acknowledge(record, write_record(path, record))


def run_fixture(args, binary_hash, client_hash, global_setup_ns):
    if args.mode != "solve":
        raise ValueError("fixture sidecars require solve mode")
    if args.inputs or args.case or args.all or args.manifest or not args.fixture_capture or not args.fixture_trace:
        raise ValueError("fixture input, capture, and trace must be supplied without selected-case arguments")
    if any((args.capture, args.disabled_capture, args.bundle, args.bundle_sha256,
            args.attestation_root,
            args.build_receipt, args.build_receipt_sha256)):
        raise ValueError("fixture route does not accept selected attestation arguments")
    if args.proof_mode == "enabled" and not args.fixture_disabled_capture:
        raise ValueError("enabled fixture requires actual disabled CLI capture")
    if args.proof_mode == "disabled" and args.fixture_disabled_capture:
        raise ValueError("disabled fixture uses its same-mode CLI capture directly")
    for name, file in (("fixture input", args.fixture_input), ("fixture capture", args.fixture_capture),
                       ("fixture trace", args.fixture_trace), ("disabled fixture capture", args.fixture_disabled_capture)):
        if file is not None and (not file.is_file() or file.is_symlink()):
            raise ValueError(f"{name} missing or symlinked: {file}")
    start = time.perf_counter_ns()
    original = args.fixture_input.read_bytes()
    capture = args.fixture_capture.read_bytes()
    plain = args.fixture_trace.read_bytes()
    case_id = f"fixture-{sha(original)[:16]}-{args.proof_mode}"
    path = record_path(args.output, case_id)
    if path.exists():
        raise ValueError(f"sidecar already exists: {path}")
    record = new_record(case_id, str(args.fixture_input.resolve()), args, binary_hash, client_hash, global_setup_ns)
    record["original_sha256"] = sha(original)
    record["capture_sha256"] = sha(capture)
    record["plain_trace_sha256"] = sha(plain)
    write_record(path, record)
    try:
        actual_lines, query_index = fixture_capture(capture, original, b"1" if args.proof_mode == "enabled" else b"0")
        if args.proof_mode == "enabled":
            disabled = args.fixture_disabled_capture.read_bytes()
            record["disabled_capture_sha256"] = sha(disabled)
            disabled_lines, disabled_query_indices = fixture_capture(disabled, original, b"0")
            expected = disabled_lines.copy()
            expected[disabled_query_indices[0]] = expected[disabled_query_indices[0]][:-2] + b"1\n"
            if query_index != disabled_query_indices or actual_lines != expected:
                raise ValueError("enabled CLI capture differs beyond one query proof-mode bit")
            record["capture_normalization"] = "query-proof-mode-0-to-1"
        else:
            disabled = capture
            record["disabled_capture_sha256"] = sha(disabled)
            record["capture_normalization"] = "none"
        with tempfile.TemporaryDirectory(prefix="axiom-fixture-capture-") as temporary:
            capture_path = Path(temporary) / "disabled.capture.tsv"
            original_path = Path(temporary) / "original.smt2"
            binary_path = Path(temporary) / "native-client"
            capture_path.write_bytes(disabled)
            original_path.write_bytes(original)
            shutil.copyfile(args.binary, binary_path)
            if sha(binary_path.read_bytes()) != binary_hash:
                raise ValueError("native binary changed after verification")
            binary_path.chmod(0o755)
            try:
                compile_result, compile_stdout, compile_stderr = bounded_child(
                    [str(binary_path), "compile", str(original_path), str(capture_path)], Path(temporary))
            except OSError as error:
                record["trace_setup_ns"] = time.perf_counter_ns() - start
                record["outcome"] = "launch-error"
                record["error"] = str(error)
                write_record(path, record)
                raise
        record["fixture_compile_returncode"] = compile_result["child_returncode"]
        record["fixture_compile_signal"] = compile_result["child_signal"]
        record["fixture_compile_failure_category"] = compile_result["failure_category"]
        record["fixture_compile_stdout_b64"] = base64.b64encode(compile_stdout).decode("ascii")
        record["fixture_compile_stderr_b64"] = base64.b64encode(compile_stderr).decode("ascii")
        record["fixture_compile_stdout_bytes"] = len(compile_stdout)
        record["fixture_compile_stderr_bytes"] = len(compile_stderr)
        record["fixture_compile_stdout_sha256"] = sha(compile_stdout)
        if compile_result["failure_category"] == "output_cap":
            record["trace_setup_ns"] = time.perf_counter_ns() - start
            record["outcome"] = "compiler-output-limit"
            record["error"] = "fixture compiler exceeded bounded transcript cap"
            write_record(path, record)
            raise RuntimeError(record["error"])
        if compile_result["failure_category"] in ("launch_error", "io_error", "interrupted"):
            record["trace_setup_ns"] = time.perf_counter_ns() - start
            record["outcome"] = "launch-error" if compile_result["failure_category"] == "launch_error" else "capture-error"
            record["error"] = f"fixture compiler capture failed: {compile_result['failure_category']}"
            write_record(path, record)
            raise RuntimeError(record["error"])
        if compile_result["child_returncode"] < 0:
            record["trace_setup_ns"] = time.perf_counter_ns() - start
            record["outcome"] = "external-termination"
            record["error"] = f"fixture compiler terminated by signal {record['fixture_compile_signal']}"
            write_record(path, record)
            raise RuntimeError(record["error"])
        if compile_result["child_returncode"] > 0:
            record["trace_setup_ns"] = time.perf_counter_ns() - start
            record["outcome"] = "compiler-error"
            record["error"] = f"fixture compiler exited {compile_result['child_returncode']}"
            write_record(path, record)
            raise RuntimeError(record["error"])
        if compile_stderr:
            record["trace_setup_ns"] = time.perf_counter_ns() - start
            record["outcome"] = "compiler-protocol-error"
            record["error"] = "fixture compiler emitted unexpected stderr on successful exit"
            write_record(path, record)
            raise RuntimeError(record["error"])
        if compile_stdout != plain:
            raise ValueError("fixture trace differs from actual disabled CLI capture compilation")
    except ValueError as error:
        record["trace_setup_ns"] = time.perf_counter_ns() - start
        record["outcome"] = "fixture-validation-error"
        record["error"] = str(error)
        write_record(path, record)
        raise
    run_native(args, original, plain, start, path, record)
    print(json.dumps({"schema": "axiom-smt-native-replay-inventory-v1", "cases": 1, "prepared": 1, "preflight_incomplete": 0}, sort_keys=True))


def main():
    global_start = time.perf_counter_ns()
    parser = argparse.ArgumentParser()
    parser.add_argument("--manifest", type=Path)
    parser.add_argument("--inputs", type=Path)
    parser.add_argument("--fixture-input", type=Path)
    parser.add_argument("--fixture-capture", type=Path)
    parser.add_argument("--fixture-disabled-capture", type=Path)
    parser.add_argument("--fixture-trace", type=Path)
    parser.add_argument("--capture", type=Path)
    parser.add_argument("--disabled-capture", type=Path)
    parser.add_argument("--bundle", type=Path)
    parser.add_argument("--bundle-sha256")
    parser.add_argument("--build-receipt", type=Path)
    parser.add_argument("--build-receipt-sha256")
    parser.add_argument("--attestation-root", type=Path)
    parser.add_argument("--binary", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    selector = parser.add_mutually_exclusive_group()
    selector.add_argument("--case")
    selector.add_argument("--all", action="store_true")
    parser.add_argument("--mode", choices=("prepare", "solve"), default="prepare")
    parser.add_argument("--proof-mode", choices=("disabled", "enabled"), default="disabled")
    args = parser.parse_args()
    if args.fixture_input:
        durable_directory(args.output)
        if not args.binary.is_file() or args.binary.is_symlink():
            raise ValueError("replay binary missing or symlinked")
        binary_hash = sha(args.binary.read_bytes())
        client_hash = source_hash()
        global_setup_ns = time.perf_counter_ns() - global_start
        run_fixture(args, binary_hash, client_hash, global_setup_ns)
        return
    if not args.inputs or (not args.case and not args.all) or args.fixture_capture or args.fixture_disabled_capture or args.fixture_trace:
        parser.error("selected replay requires --inputs and --case or --all, without fixture arguments")
    if args.manifest is None:
        args.manifest = CHECKPOINT / "traces-v2/manifest.json"
    if args.all and args.mode != "prepare":
        parser.error("all selected cases permit preparation only")
    if args.all and any((args.capture, args.disabled_capture, args.bundle, args.bundle_sha256,
                         args.attestation_root,
                         args.build_receipt, args.build_receipt_sha256)):
        parser.error("attested selected replay uses --case for one externally pinned bundle")
    if args.case and not args.bundle:
        parser.error("single selected preparation requires an externally pinned attestation bundle")
    if args.mode == "solve":
        pinned_attestation(args.attestation_root)
        require_supervised_selected_solve(args.output)
    elif args.attestation_root:
        parser.error("selected preparation does not consume a solve attestation root")
    if args.mode == "solve" and not args.bundle:
        parser.error("selected solve requires a matched externally pinned attestation bundle")
    if args.proof_mode == "enabled" and not args.bundle:
        parser.error("enabled selected preparation requires a same-mode attestation bundle")
    durable_directory(args.output)
    manifest_bytes = args.manifest.read_bytes()
    if sha(manifest_bytes) != MANIFEST_SHA256:
        raise ValueError("trace manifest SHA256 differs from closed producer")
    manifest = json.loads(manifest_bytes)
    selection_bytes = (CHECKPOINT / "selection.json").read_bytes()
    if sha(selection_bytes) != manifest["selection_sha256"]:
        raise ValueError("frozen selection SHA256 differs")
    selection = json.loads(selection_bytes)
    cases = manifest["cases"]
    if manifest["format"] != "axiom-smt-native-trace-manifest-v1" or len(cases) != 68:
        raise ValueError("trace manifest format or denominator differs")
    selected = {row["case_id"]: row for row in selection["cases"]}
    if len(selected) != 68 or set(selected) != {row["case_id"] for row in cases}:
        raise ValueError("selection and manifest cases differ")
    if not args.binary.is_file() or args.binary.is_symlink():
        raise ValueError("replay binary missing or symlinked")
    binary_hash = sha(args.binary.read_bytes())
    client_hash = source_hash()
    global_setup_ns = time.perf_counter_ns() - global_start
    rows = cases if args.all else [next((row for row in cases if row["case_id"] == args.case), None)]
    if any(row is None for row in rows):
        raise ValueError("unknown case")
    for row in rows:
        case_id = row["case_id"]
        path = record_path(args.output, case_id)
        if path.exists():
            raise ValueError(f"sidecar already exists: {path}")
        start = time.perf_counter_ns()
        identity = row["identity"]
        chosen = selected[case_id]
        if not safe_identity(identity) or identity != chosen["identity"] or row["original_sha256"] != chosen["sha256"] or row["original_bytes"] != chosen["bytes"]:
            raise ValueError(f"case selection identity differs: {case_id}")
        source_path = args.inputs / identity
        if not source_path.resolve().is_relative_to(args.inputs.resolve()):
            raise ValueError("selected source escapes input directory")
        original = read_pin(source_path, row["original_bytes"], row["original_sha256"], "original")
        record = new_record(case_id, identity, args, binary_hash, client_hash, global_setup_ns)
        record["manifest_sha256"] = MANIFEST_SHA256
        record["selection_sha256"] = manifest["selection_sha256"]
        record["original_sha256"] = sha(original)
        if row["status"] == "preflight-incomplete":
            record["outcome"] = "preflight-incomplete"
            record["trace_setup_ns"] = time.perf_counter_ns() - start
            record["reason"] = row["reason"]
            write_record(path, record)
            continue
        if row["status"] != "trace" or row["trace_file"] != f"{case_id}.trace.gz":
            raise ValueError("trace case status or name invalid")
        packed = read_pin(args.manifest.parent / row["trace_file"], row["packed_bytes"], row["packed_sha256"], "packed trace")
        plain = gzip.decompress(packed)
        if len(plain) != row["trace_bytes"] or sha(plain) != row["trace_sha256"]:
            raise ValueError("plain trace size or SHA256 differs")
        record["packed_trace_sha256"] = sha(packed)
        record["plain_trace_sha256"] = sha(plain)
        write_record(path, record)
        expected_prepared = None
        if args.bundle:
            try:
                if args.capture is None or args.proof_mode == "enabled" and args.disabled_capture is None:
                    raise ValueError("same-mode capture and enabled disabled companion are required")
                if args.proof_mode == "disabled" and args.disabled_capture is not None:
                    raise ValueError("disabled mode uses its same-mode capture directly")
                capture = args.capture.read_bytes()
                disabled = args.disabled_capture.read_bytes() if args.disabled_capture else capture
                if args.proof_mode == "enabled":
                    compare_enabled_capture(capture, disabled, original, row["captured_checks"] if "captured_checks" in row else None)
                else:
                    capture_lines(capture, original, b"0")
                matched = selected_bundle(args, record, original, plain, capture, disabled, binary_hash)
                if matched is not None:
                    expected_prepared = matched["prepared"][0]
                if args.mode == "prepare":
                    with tempfile.TemporaryDirectory(prefix="axiom-selected-capture-") as temporary:
                        staged_original = Path(temporary) / "original.smt2"
                        staged_capture = Path(temporary) / "disabled.capture.tsv"
                        staged_binary = Path(temporary) / "native-client"
                        staged_original.write_bytes(original)
                        staged_capture.write_bytes(disabled)
                        shutil.copyfile(args.binary, staged_binary)
                        if sha(staged_binary.read_bytes()) != binary_hash:
                            raise ValueError("native binary changed after receipt verification")
                        staged_binary.chmod(0o755)
                        compile_capture(staged_binary, staged_original, staged_capture, plain, record)
            except (OSError, ValueError, RuntimeError) as error:
                record["outcome"] = "selected-validation-error"
                record["error"] = str(error)
                write_record(path, record)
                raise
        else:
            if args.capture or args.disabled_capture or args.build_receipt or args.build_receipt_sha256 or args.bundle_sha256:
                raise ValueError("selected attestation arguments require an externally pinned bundle")
            record["attestation"] = "legacy-disabled-prepare-only"
            record["capture_sha256"] = row["capture_sha256"]
        run_native(args, original, plain, start, path, record, expected_prepared)
    print(json.dumps({"schema": "axiom-smt-native-replay-inventory-v1", "cases": len(rows), "prepared": sum(row["status"] == "trace" for row in rows), "preflight_incomplete": sum(row["status"] == "preflight-incomplete" for row in rows)}, sort_keys=True))


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, RuntimeError) as error:
        print(f"axiom-native-replay: {error}", file=sys.stderr)
        sys.exit(1)
