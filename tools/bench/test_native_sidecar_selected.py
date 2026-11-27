#!/usr/bin/env python3
"""Disposable selected-route and outer-envelope behavioral tests."""

import argparse
import base64
from contextlib import ExitStack, redirect_stdout
import copy
import gzip
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from types import SimpleNamespace
from unittest import mock

import native_sidecar as sidecar
from native_consumer import replay_pinned


HERE = Path(__file__).resolve().parent
FIXTURE = HERE.parents[1] / "crates/native-consumer/tests/fixtures/unsat_shape.smt2"


def save(path, payload):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(payload)
    return {"path": str(path), "bytes": len(payload), "sha256": sidecar.sha(payload)}


def encoded(value):
    return (json.dumps(value, sort_keys=True, separators=(",", ":")) + "\n").encode()


def reject(action, label):
    try:
        action()
    except (OSError, ValueError, KeyError, TypeError):
        return
    raise AssertionError(f"{label} accepted")


def synthetic_root(root, cli, native, mode="enabled", *, wrapped=False):
    checkpoint = root / "checkpoint"
    attestation = root / "attestation"
    inputs = root / "inputs"
    identity = "synthetic/unsat_shape.smt2"
    case_id = "checkpoint-001"
    source = inputs / identity
    original = FIXTURE.read_bytes()
    save(source, original)
    disabled = subprocess.run([str(cli), "--capture-cli", str(source)],
                              capture_output=True, check=True).stdout
    proof_mode = "enabled" if mode == "enabled" else "disabled"
    enabled = (subprocess.run([str(cli), "--capture-cli", "--proofs", str(source)],
                              capture_output=True, check=True).stdout
               if mode == "enabled" else disabled)
    disabled_path = attestation / "compiled-in-disabled" / case_id / "capture/stdout.raw"
    capture_path = attestation / mode / case_id / "capture/stdout.raw"
    save(disabled_path, disabled)
    save(capture_path, enabled)
    capture_stderr = attestation / mode / case_id / "capture/stderr.raw"
    capture_marker = attestation / mode / case_id / "capture/result.json"
    save(capture_stderr, b"")
    save(capture_marker, encoded({"synthetic": "capture marker"}))
    native_copy = root / "native-in"
    shutil.copyfile(native, native_copy)
    native_copy.chmod(0o755)
    receipt = root / "native-receipt.json"
    save(receipt, encoded({"schema": replay_pinned.build_receipt.SCHEMA, "interface": "native",
                           "proofs": "out" if mode == "compiled-out" else "in",
                           "certify": "out", "synthetic": True}))
    plain = subprocess.run([str(native_copy), "compile", str(source), str(disabled_path)],
                           capture_output=True, check=True).stdout
    trace_path = checkpoint / "traces-v2" / f"{case_id}.trace.gz"
    packed = gzip.compress(plain, mtime=0)
    save(trace_path, packed)
    plain_path = root / "trace.tsv"
    save(plain_path, plain)
    prepared_raw = subprocess.run([str(native_copy), "replay", str(source),
                                   str(plain_path), "prepare", proof_mode],
                                  capture_output=True, check=True)
    prepared_lines = prepared_raw.stdout.decode().splitlines()
    assert len(prepared_lines) == 3 and prepared_lines[0] == "axiom-smt-native-replay\t1"
    prepared = prepared_lines[1]
    runner_files = [{"path": str(HERE / name), "bytes": (HERE / name).stat().st_size,
                     "sha256": sidecar.sha((HERE / name).read_bytes())}
                    for name in ("run.py", "exec_solver.py")]
    selected_cases = []
    manifest_cases = []
    for number in range(1, 69):
        current = f"checkpoint-{number:03d}"
        current_identity = identity if number == 1 else f"synthetic/dummy-{number:03d}.smt2"
        selected_cases.append({"case_id": current, "identity": current_identity,
                               "sha256": sidecar.sha(original if number == 1 else b""),
                               "bytes": len(original) if number == 1 else 0})
        if number == 1:
            manifest_cases.append({"case_id": current, "identity": identity, "status": "trace",
                                   "original_sha256": sidecar.sha(original),
                                   "original_bytes": len(original),
                                   "trace_file": trace_path.name, "packed_bytes": len(packed),
                                   "packed_sha256": sidecar.sha(packed),
                                   "trace_bytes": len(plain), "trace_sha256": sidecar.sha(plain),
                                   "captured_checks": 1})
        else:
            manifest_cases.append({"case_id": current, "identity": current_identity,
                                   "status": "preflight-incomplete"})
    selection = {"cases": selected_cases, "implementation": {"runner_files": runner_files}}
    shim_path = None
    if wrapped:
        frozen = json.loads((HERE / "checkpoint/selection.json").read_bytes())
        frozen_shim = frozen["reference_job"]["affinity_shim"]
        shim_bytes = Path(frozen_shim["path"]).read_bytes()
        assert len(shim_bytes) == frozen_shim["bytes"]
        assert sidecar.sha(shim_bytes) == frozen_shim["sha256"]
        shim_path = root / "m04_affinity_exec.py"
        shim_pin = save(shim_path, shim_bytes)
        selection["reference_job"] = {
            "affinity_shim": shim_pin,
            "requests": [{"request": {"env": {"PATH": os.environ["PATH"]}}}],
        }
    selection_bytes = encoded(selection)
    save(checkpoint / "selection.json", selection_bytes)
    if wrapped:
        packet = json.loads((HERE / "checkpoint/reference-execution.json").read_bytes())
        packet["selection_sha256"] = sidecar.sha(selection_bytes)
        packet["affinity_shim_sha256"] = shim_pin["sha256"]
        save(checkpoint / "reference-execution.json", encoded(packet))
    manifest = {"format": "axiom-smt-native-trace-manifest-v1",
                "selection_sha256": sidecar.sha(selection_bytes), "cases": manifest_cases}
    manifest_bytes = encoded(manifest)
    save(checkpoint / "traces-v2/manifest.json", manifest_bytes)
    bundle = {"schema": replay_pinned.SELECTED_BUNDLE_SCHEMA,
              "case_id": case_id, "identity": identity,
              "selection_sha256": sidecar.sha(selection_bytes),
              "manifest_sha256": sidecar.sha(manifest_bytes),
              "original_sha256": sidecar.sha(original),
              "plain_trace_sha256": sidecar.sha(plain),
              "packed_trace_sha256": sidecar.sha(packed),
              "capture_sha256": sidecar.sha(enabled),
              "disabled_capture_sha256": sidecar.sha(disabled),
              "proof_mode": proof_mode, "build_mode": mode,
              "native_binary_sha256": sidecar.sha(native_copy.read_bytes()),
              "native_build_receipt_sha256": sidecar.sha(receipt.read_bytes()),
              "cli_binary_sha256": sidecar.sha(cli.read_bytes()),
              "cli_build_receipt_sha256": "a" * 64}
    bundle_path = attestation / mode / case_id / "bundle.json"
    bundle_bytes = encoded(bundle)
    save(bundle_path, bundle_bytes)
    prepared_path = attestation / mode / "native" / f"{case_id}.sidecar.json"
    prepared_bytes = encoded({"synthetic": "prepared snapshot"})
    save(prepared_path, prepared_bytes)
    acknowledgment = encoded({"schema": "axiom-smt-native-replay-ack-v1",
                              "case_id": case_id, "sidecar_sha256": sidecar.sha(prepared_bytes)})
    acknowledgment += encoded({"schema": "axiom-smt-native-replay-inventory-v1",
                               "cases": 1, "prepared": 1, "preflight_incomplete": 0})
    ack_path = attestation / mode / case_id / "prepare/stdout.raw"
    save(ack_path, acknowledgment)
    prepare_stderr = attestation / mode / case_id / "prepare/stderr.raw"
    prepare_marker = attestation / mode / case_id / "prepare/result.json"
    save(prepare_stderr, b"")
    save(prepare_marker, encoded({"synthetic": "prepare marker"}))
    def retained(path):
        payload = path.read_bytes()
        return {"path": str(path.relative_to(attestation)), "bytes": len(payload),
                "sha256": sidecar.sha(payload)}
    rows = []
    for selected in selected_cases:
        for row_mode in sidecar.SELECTED_MODES:
            row = {"case_id": selected["case_id"], "mode": row_mode,
                   "category": "unsupported"}
            if selected["case_id"] == case_id and row_mode == bundle["build_mode"]:
                row.update({"category": "matched", "identity": identity,
                            "original_sha256": bundle["original_sha256"],
                            "trace_sha256": bundle["plain_trace_sha256"],
                            "capture_sha256": bundle["capture_sha256"],
                            "capture_file": str(capture_path.relative_to(attestation)),
                            "capture_artifacts": {"stdout": retained(capture_path),
                                                  "stderr": retained(capture_stderr),
                                                  "marker": retained(capture_marker)},
                            "bundle_sha256": sidecar.sha(bundle_bytes),
                            "bundle_file": str(bundle_path.relative_to(attestation)),
                            "sidecar_sha256": sidecar.sha(prepared_bytes),
                            "sidecar_file": str(prepared_path.relative_to(attestation)),
                            "prepare_artifacts": {"stdout": retained(ack_path),
                                                  "stderr": retained(prepare_stderr),
                                                  "marker": retained(prepare_marker)},
                            "native_binary_sha256": bundle["native_binary_sha256"],
                            "native_build_receipt_sha256": bundle["native_build_receipt_sha256"],
                            "cli_binary_sha256": bundle["cli_binary_sha256"],
                            "cli_build_receipt_sha256": bundle["cli_build_receipt_sha256"],
                            "prepared": [prepared]})
            rows.append(row)
    inventory = {"schema": replay_pinned.ATTESTATION_SCHEMA, "complete": True,
                 "selection_sha256": bundle["selection_sha256"],
                 "manifest_sha256": bundle["manifest_sha256"],
                 "counts": {"matched": 1, "unsupported": 203,
                            "stopped/no-snapshot": 0, "malformed": 0,
                            "implementation-error": 0}, "rows": rows}
    inventory_bytes = encoded(inventory)
    save(attestation / "inventory.json", inventory_bytes)
    pin_path = root / "synthetic-pin.json"
    save(pin_path, encoded({"schema": replay_pinned.ATTESTATION_PIN_SCHEMA,
                            "inventory_sha256": sidecar.sha(inventory_bytes)}))
    record = replay_pinned.new_record(case_id, identity,
                                      SimpleNamespace(fixture_input=None, proof_mode=proof_mode, mode="solve"),
                                      bundle["native_binary_sha256"], replay_pinned.source_hash(), 1)
    child_stdout = (f"axiom-smt-native-replay\t1\n{prepared}\nstatus\t0\tUnsat\nend\t1\n").encode()
    child_stderr = b"phase\t0\t1\t1\t1\n"
    record.update({"manifest_sha256": bundle["manifest_sha256"],
                   "selection_sha256": bundle["selection_sha256"],
                   "original_sha256": bundle["original_sha256"],
                   "plain_trace_sha256": bundle["plain_trace_sha256"],
                   "packed_trace_sha256": bundle["packed_trace_sha256"],
                   "capture_sha256": bundle["capture_sha256"],
                   "disabled_capture_sha256": bundle["disabled_capture_sha256"],
                   "capture_normalization": "query-proof-mode-0-to-1" if mode == "enabled" else "none",
                   "bundle_sha256": sidecar.sha(bundle_bytes),
                   "build_receipt_sha256": bundle["native_build_receipt_sha256"],
                   "build_mode": mode, "cli_binary_sha256": bundle["cli_binary_sha256"],
                   "cli_build_receipt_sha256": bundle["cli_build_receipt_sha256"],
                   "trace_setup_ns": 1, "typed_construction_ns": 1,
                   "check_artifacts_ns": 1, "output_ns": 1, "outcome": "solved",
                   "child_returncode": 0, "child_signal": None,
                   "child_stdout_b64": base64.b64encode(child_stdout).decode(),
                   "child_stderr_b64": base64.b64encode(child_stderr).decode(),
                   "child_stdout_bytes": len(child_stdout),
                   "child_stderr_bytes": len(child_stderr),
                   "child_capture_failure_category": None,
                   "child_streams_complete": True,
                   "child_observed_bytes": len(child_stdout) + len(child_stderr),
                   "prepared": [prepared], "statuses": ["status\t0\tUnsat"]})
    template = root / "synthetic-sidecar.json"
    save(template, encoded(record))
    return SimpleNamespace(root=root, checkpoint=checkpoint, attestation=attestation,
                           inputs=inputs, source=source, trace=trace_path, capture=capture_path,
                           bundle=bundle_path, receipt=receipt, native=native_copy,
                           row=next(row for row in rows if row["case_id"] == case_id and row["mode"] == mode),
                           record=record, pin=pin_path, template=template, mode=mode,
                           manifest_sha256=sidecar.sha(manifest_bytes), shim=shim_path)


def scripts(fixture):
    producer = fixture.root / "synthetic-producer.py"
    producer.write_text(f'''#!/usr/bin/env python3
import argparse, json, os, subprocess, sys
from pathlib import Path
sys.path.insert(0, {str(HERE)!r})
from native_consumer import replay_pinned
replay_pinned.SELECTED_ADAPTER = Path({str(fixture.root / 'synthetic-driver.py')!r})
replay_pinned.CHECKPOINT = Path({str(fixture.checkpoint)!r})
replay_pinned.MANIFEST_SHA256 = {fixture.manifest_sha256!r}
parser = argparse.ArgumentParser(add_help=False)
parser.add_argument("--output", required=True)
parser.add_argument("--case", required=True)
args, _ = parser.parse_known_args()
replay_pinned.require_supervised_selected_solve(Path(args.output))
if os.environ.get("AXIOM_WIDEN_CPU"):
    child = subprocess.Popen([sys.executable, "-c",
        "import os,sys,time; os.sched_setaffinity(0, {{0,1,2,3,int(sys.argv[1])}}); time.sleep(0.6)",
        os.environ["AXIOM_WIDEN_CPU"]], stdin=subprocess.DEVNULL,
        stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    (Path(args.output) / "widened-child.pid").write_text(str(child.pid))
    child.wait()
record = json.loads(Path({str(fixture.template)!r}).read_text())
digest = replay_pinned.write_record(Path(args.output) / f"{{args.case}}.sidecar.json", record)
replay_pinned.acknowledge(record, digest)
print(json.dumps({{"schema": "axiom-smt-native-replay-inventory-v1", "cases": 1,
                  "prepared": 1, "preflight_incomplete": 0}}, sort_keys=True))
''')
    driver = fixture.root / "synthetic-driver.py"
    driver.write_text(f'''#!{sys.executable}
import sys
from pathlib import Path
sys.path.insert(0, {str(HERE)!r})
import native_sidecar as sidecar
from native_consumer import replay_pinned
replay_pinned.ATTESTATION_PIN = Path({str(fixture.pin)!r})
replay_pinned.CHECKPOINT = Path({str(fixture.checkpoint)!r})
replay_pinned.MANIFEST_SHA256 = {fixture.manifest_sha256!r}
replay_pinned.verify_selected_receipt = lambda args: {{"schema": replay_pinned.build_receipt.SCHEMA, "interface": "native", "proofs": {('out' if fixture.mode == 'compiled-out' else 'in')!r}, "certify": "out"}}
sidecar.PRODUCER = Path({str(producer)!r})
sidecar.selected_adapter(sidecar.parse_selected_adapter_args(sys.argv[2:]), synthetic_driver=True)
''')
    driver.chmod(0o755)
    return driver


def patched(fixture):
    stack = ExitStack()
    stack.enter_context(mock.patch.object(replay_pinned, "ATTESTATION_PIN", fixture.pin))
    stack.enter_context(mock.patch.object(replay_pinned, "CHECKPOINT", fixture.checkpoint))
    stack.enter_context(mock.patch.object(replay_pinned, "MANIFEST_SHA256", fixture.manifest_sha256))
    stack.enter_context(mock.patch.object(replay_pinned, "verify_selected_receipt",
                                    lambda args: {"schema": replay_pinned.build_receipt.SCHEMA, "interface": "native",
                                                  "proofs": "out" if fixture.mode == "compiled-out" else "in",
                                                  "certify": "out"}))
    return stack


def audited(job, fixture, *, synthetic=True):
    with patched(fixture), redirect_stdout(io.StringIO()) as output:
        code = sidecar.selected_audit(SimpleNamespace(job=job), synthetic_driver=synthetic)
    return code, json.loads(output.getvalue())


def wrapped_selected_probe(root, cli, native):
    fixture = synthetic_root(root, cli, native, wrapped=True)
    driver = scripts(fixture)
    output = root / "jobs"
    job = output / "selected-wrapped"
    suffix = [str(driver), "selected-adapter", "--attestation-root", str(fixture.attestation),
              "--inputs", str(fixture.inputs), "--case", "checkpoint-001",
              "--build-mode", "enabled", "--binary", str(fixture.native),
              "--build-receipt", str(fixture.receipt), "--output", str(job / "sidecar")]
    packet = json.loads((fixture.checkpoint / "reference-execution.json").read_bytes())
    python = Path(packet["runtime_pins"]["python"]["path"])
    request = {"run_id": job.name,
               "argv": [str(python.parent / "python3"), str(fixture.shim),
                        str(job / "comparator-affinity.json"), "0,1,2,3", *suffix],
               "cwd": str(root), "output_dir": str(output),
               "env": {"PATH": os.environ["PATH"], "LANG": "C", "LC_ALL": "C"},
               "physical_cores": [0, 1, 2, 3], "cpu_seconds": 8,
               "wall_seconds": 3, "memory_bytes": 256_000_000,
               "supervisor_deadline_seconds": 3, "cleanup_seconds": 2,
               "probe_label": "nominal"}
    with patched(fixture):
        assert sidecar.selected_launch_argv(request, job, synthetic_driver=True) == suffix
    result = sidecar.bench_run.run_job(request)
    assert result["outcome"]["valid_completed_run"] is True, (
        result["outcome"], (job / "tool.output").read_text(errors="replace"),
        (job / "sidecar/producer.stderr").read_text(errors="replace"))
    marker_path = job / "comparator-affinity.json"
    marker = json.loads(marker_path.read_bytes())
    identity = json.loads((job / "sidecar/adapter.identity.json").read_bytes())
    assert marker["pid"] == identity["pid"]
    assert marker["comparator_argv"] == suffix
    assert marker["expected_affinity"] == marker["observed_affinity"] == [0, 1, 2, 3]
    assert marker["cgroup"] == identity["membership"]
    code, report = audited(job, fixture)
    assert code == 1 and report["child"]["sidecar_valid"] is True, report
    assert report["child"]["adapter_identity_valid"] is True
    assert report["child"]["affinity_valid"] is True
    assert report["outer"]["outcome"]["valid_completed_run"] is True
    assert report["protocol_error"] == "synthetic selected driver is noncanonical candidate evidence"

    request_path = job / "request.json"
    request_bytes = request_path.read_bytes()
    identity_path = job / "sidecar/adapter.identity.json"
    identity_bytes = identity_path.read_bytes()
    validation_path = job / "sidecar/adapter.validation.json"
    validation_bytes = validation_path.read_bytes()
    for label, index, value, expected in (
            ("prefix", 1, str(driver), "selected effective wrapper/adapter argv differs"),
            ("marker path", 2, str(job / "wrong-affinity.json"),
             "selected effective wrapper/adapter argv differs"),
            ("suffix", 4, str(fixture.native), "selected affinity wrapper marker differs")):
        changed = json.loads(request_bytes)
        changed["argv"][index] = value
        changed_bytes = encoded(changed)
        request_path.write_bytes(changed_bytes)
        if label == "suffix":
            changed_identity = json.loads(identity_bytes)
            changed_identity["request_sha256"] = sidecar.sha(changed_bytes)
            new_identity_bytes = encoded(changed_identity)
            identity_path.write_bytes(new_identity_bytes)
            changed_validation = json.loads(validation_bytes)
            changed_validation["identity_sha256"] = sidecar.sha(new_identity_bytes)
            validation_path.write_bytes(encoded(changed_validation))
        code, report = audited(job, fixture)
        assert code == 1 and report["child"]["adapter_identity_valid"] is False, (label, report)
        assert expected in report["protocol_error"], (label, report)
        request_path.write_bytes(request_bytes)
        identity_path.write_bytes(identity_bytes)
        validation_path.write_bytes(validation_bytes)

    marker_bytes = marker_path.read_bytes()
    for label, key, value in (("PID", "pid", marker["pid"] + 1),
                              ("cgroup", "cgroup", marker["cgroup"] + "drift"),
                              ("argv", "comparator_argv", [str(fixture.native), *suffix[1:]]),
                              ("requested cores", "expected_affinity", [0]),
                              ("cores", "observed_affinity", [0])):
        changed = json.loads(marker_bytes)
        changed[key] = value
        marker_path.write_bytes(encoded(changed))
        code, report = audited(job, fixture)
        assert code == 1 and "selected affinity wrapper marker differs" in report["protocol_error"], (label, report)
        marker_path.write_bytes(marker_bytes)
    original_shim = fixture.shim.read_bytes()
    fixture.shim.write_bytes(original_shim + b"drift")
    with patched(fixture):
        reject(lambda: sidecar.selected_launch_argv(request, job, synthetic_driver=True),
               "pinned wrapper bytes drift")
    fixture.shim.write_bytes(original_shim)
    marker_path.unlink()
    code, report = audited(job, fixture)
    assert code == 1 and "selected affinity wrapper marker absent" in report["protocol_error"], report


def supervised_status_matrix(root, modes):
    for mode, cli, native in modes:
        fixture = synthetic_root(root / mode, cli, native, mode)
        driver = scripts(fixture)
        output = fixture.root / "jobs"
        for status in ("Sat", "Unsat", "Unknown(IncompleteReasoning)"):
            record = copy.deepcopy(fixture.record)
            status_line = f"status\t0\t{status}"
            stdout = (f"axiom-smt-native-replay\t1\n{record['prepared'][0]}\n"
                      f"{status_line}\nend\t1\n").encode()
            record["statuses"] = [status_line]
            record["child_stdout_b64"] = base64.b64encode(stdout).decode()
            record["child_stdout_bytes"] = len(stdout)
            record["child_observed_bytes"] = len(stdout) + record["child_stderr_bytes"]
            save(fixture.template, encoded(record))
            run_id = f"{mode}-{status.split('(')[0].lower()}"
            job = output / run_id
            argv = [str(driver), "selected-adapter", "--attestation-root", str(fixture.attestation),
                    "--inputs", str(fixture.inputs), "--case", "checkpoint-001",
                    "--build-mode", mode, "--binary", str(fixture.native),
                    "--build-receipt", str(fixture.receipt), "--output", str(job / "sidecar")]
            request = {"run_id": run_id, "argv": argv, "cwd": str(fixture.root),
                       "output_dir": str(output), "env": {"PATH": os.environ["PATH"],
                       "LANG": "C", "LC_ALL": "C"}, "physical_cores": [0, 1, 2, 3],
                       "cpu_seconds": 8, "wall_seconds": 3, "memory_bytes": 256_000_000,
                       "supervisor_deadline_seconds": 3, "cleanup_seconds": 2,
                       "probe_label": "nominal"}
            result = sidecar.bench_run.run_job(request)
            logical = status.lower() if status in ("Sat", "Unsat") else "unknown"
            assert result["outcome"]["valid_completed_run"] is True, (mode, status, result)
            assert result["outcome"]["logical_result"] == logical
            code, report = audited(job, fixture)
            assert code == 1 and report["child"]["sidecar_valid"] is True
            assert report["child"]["logical_result"] == logical
            assert report["outer"]["outcome"]["logical_result"] == logical
            assert report["valid_completed_run"] is False


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--cli", type=Path, required=True)
    parser.add_argument("--native", type=Path, required=True)
    parser.add_argument("--cli-out", type=Path, required=True)
    parser.add_argument("--native-out", type=Path, required=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="axiom-selected-native-test-") as temporary:
        fixture = synthetic_root(Path(temporary), args.cli, args.native)
        driver = scripts(fixture)
        output = fixture.root / "jobs"
        job = output / "selected-synthetic"
        argv = [str(driver), "selected-adapter", "--attestation-root", str(fixture.attestation),
                "--inputs", str(fixture.inputs), "--case", "checkpoint-001",
                "--build-mode", "enabled", "--binary", str(fixture.native),
                "--build-receipt", str(fixture.receipt), "--output", str(job / "sidecar")]
        direct = subprocess.run([sys.executable, str(HERE / "native_sidecar.py"),
                                 *argv[1:]], capture_output=True)
        assert direct.returncode != 0 and b"active whole-process supervisor" in direct.stderr
        direct_replay = fixture.root / "direct-replay.py"
        direct_replay.write_text(f'''import sys
from pathlib import Path
sys.path.insert(0, {str(HERE)!r})
from native_consumer import replay_pinned
replay_pinned.ATTESTATION_PIN = Path({str(fixture.pin)!r})
replay_pinned.CHECKPOINT = Path({str(fixture.checkpoint)!r})
replay_pinned.main()
''')
        direct_command = [sys.executable, str(direct_replay), "--mode", "solve",
                          "--inputs", str(fixture.inputs), "--case", "checkpoint-001",
                          "--binary", str(fixture.native), "--output", str(fixture.root / "direct/sidecar"),
                          "--attestation-root", str(fixture.attestation),
                          "--bundle", str(fixture.bundle)]
        direct = subprocess.run(direct_command, capture_output=True)
        assert direct.returncode != 0 and b"live supervised adapter parent" in direct.stderr
        request = {"run_id": job.name, "argv": argv, "cwd": str(fixture.root),
                   "output_dir": str(output), "env": {"PATH": os.environ["PATH"],
                   "LANG": "C", "LC_ALL": "C"}, "physical_cores": [0, 1, 2, 3],
                   "cpu_seconds": 8, "wall_seconds": 3, "memory_bytes": 256_000_000,
                   "supervisor_deadline_seconds": 3, "cleanup_seconds": 2,
                   "probe_label": "nominal"}
        protocol_request = copy.deepcopy(request)
        protocol_request.pop("probe_label")
        protocol_request.update({"physical_cores": sidecar.SELECTED_CORES,
                                 "cpu_seconds": sidecar.SELECTED_CPU_SECONDS,
                                 "wall_seconds": sidecar.SELECTED_WALL_SECONDS,
                                 "memory_bytes": sidecar.SELECTED_MEMORY_BYTES,
                                 "supervisor_deadline_seconds": sidecar.SELECTED_OUTER_SECONDS,
                                 "cleanup_seconds": sidecar.SELECTED_CLEANUP_SECONDS})
        sidecar.selected_envelope(protocol_request)
        for field, value in (("physical_cores", [0]),
                             ("physical_cores", [0, 1, 2, 4]),
                             ("cpu_seconds", 79), ("cpu_seconds", 81),
                             ("wall_seconds", 19), ("wall_seconds", 21),
                             ("memory_bytes", 29_000_000_000),
                             ("memory_bytes", 31_000_000_000),
                             ("supervisor_deadline_seconds", 29),
                             ("cleanup_seconds", 1), ("cleanup_seconds", 3),
                             ("probe_label", "nominal")):
            changed = copy.deepcopy(protocol_request)
            changed[field] = value
            reject(lambda changed=changed: sidecar.selected_envelope(changed),
                   f"selected envelope {field} drift")
        missing_cleanup = copy.deepcopy(protocol_request)
        del missing_cleanup["cleanup_seconds"]
        reject(lambda: sidecar.selected_envelope(missing_cleanup), "selected cleanup absent")
        result = sidecar.bench_run.run_job(request)
        assert result["outcome"]["valid_completed_run"] is True, result
        assert result["outcome"]["logical_result"] == "unsat"
        strict_driver = fixture.root / "strict-driver.py"
        strict_driver.write_text(driver.read_text().replace("synthetic_driver=True",
                                                             "synthetic_driver=False"))
        strict_driver.chmod(0o755)
        strict_job = output / "selected-synthetic-strict"
        strict_request = copy.deepcopy(request)
        strict_request["run_id"] = strict_job.name
        strict_request["argv"][0] = str(strict_driver)
        strict_request["argv"][-1] = str(strict_job / "sidecar")
        strict_result = sidecar.bench_run.run_job(strict_request)
        assert strict_result["outcome"]["valid_completed_run"] is False
        assert b"frozen protocol envelope" in (strict_job / "tool.output").read_bytes()
        assert not (strict_job / "sidecar").exists()
        extra_cpus = sorted(os.sched_getaffinity(0) - set(sidecar.SELECTED_CORES))
        assert extra_cpus, "host has no fifth CPU for the widening-child probe"
        widen_job = output / "selected-synthetic-widen"
        widen_request = copy.deepcopy(request)
        widen_request["run_id"] = widen_job.name
        widen_request["argv"][-1] = str(widen_job / "sidecar")
        widen_request["env"]["AXIOM_WIDEN_CPU"] = str(extra_cpus[0])
        widen_result = sidecar.bench_run.run_job(widen_request)
        assert widen_result["outcome"]["valid_completed_run"] is False
        widened = json.loads((widen_job / "sidecar/affinity.json").read_text())
        child_pid = int((widen_job / "sidecar/widened-child.pid").read_text())
        assert "widened affinity" in widened["failure"]
        assert any(sample["tid"] == child_pid and extra_cpus[0] in sample["affinity"]
                   for sample in widened["samples"])
        code, widen_report = audited(widen_job, fixture)
        assert code == 1 and widen_report["child"]["affinity_valid"] is False
        assert widen_report["valid_completed_run"] is False
        code, report = audited(job, fixture)
        assert code == 1 and report["child"]["sidecar_valid"] is True
        assert report["child"]["acknowledged"] is True
        assert report["child"]["producer_completed"] is True
        assert report["child"]["adapter_identity_valid"] is True
        assert report["outer"]["result_present"] is True
        assert report["outer"]["outcome"]["valid_completed_run"] is True
        assert report["valid_completed_run"] is False and report["logical_result"] is None
        assert "synthetic selected driver is noncanonical" in report["protocol_error"]
        production_code, production_report = audited(job, fixture, synthetic=False)
        assert production_code == 1 and production_report["valid_completed_run"] is False
        assert "frozen protocol envelope" in production_report["protocol_error"]
        result_bytes = (job / "result.json").read_bytes()
        (job / "result.json").unlink()
        code, report = audited(job, fixture)
        assert code == 1 and report["child"]["sidecar_valid"] is True
        assert report["child"]["acknowledged"] is True
        assert report["child"]["adapter_identity_valid"] is True
        assert report["outer"]["result_present"] is False
        assert report["outer"]["runner_returncode"] is None
        assert report["outer"]["metrics"] is None
        (job / "result.json").write_bytes(result_bytes)
        producer_stdout = job / "sidecar/producer.stdout"
        original_stdout = producer_stdout.read_bytes()
        producer_stdout.write_bytes(b"")
        code, report = audited(job, fixture)
        assert code == 1 and report["child"]["sidecar_valid"] is True
        assert report["child"]["acknowledged"] is False
        producer_stdout.write_bytes(original_stdout)
        sidecar_path = job / "sidecar/checkpoint-001.sidecar.json"
        original_sidecar = sidecar_path.read_bytes()
        pending = copy.deepcopy(fixture.record)
        pending["outcome"] = "pending"
        sidecar_path.write_bytes(encoded(pending))
        code, report = audited(job, fixture)
        assert code == 1 and report["child"]["sidecar_valid"] is False
        sidecar_path.write_bytes(original_sidecar)
        with patched(fixture):
            adapter_args = sidecar.parse_selected_adapter_args(argv[2:])
            sidecar.selected_contract(adapter_args, verify_query=True)
            for proofs in ("out", "in"):
                for certify in ("out", "in"):
                    receipt = {"schema": replay_pinned.build_receipt.SCHEMA,
                               "interface": "native", "proofs": proofs, "certify": certify}
                    with mock.patch.object(replay_pinned, "verify_selected_receipt", return_value=receipt), \
                            mock.patch.object(sidecar, "require_supervised_selected", return_value=Path("/tmp/scope")), \
                            mock.patch.object(sidecar, "monitor_selected_affinity") as monitor, \
                            mock.patch.object(sidecar.subprocess, "Popen") as child:
                        if proofs == "in" and certify == "out":
                            sidecar.selected_contract(adapter_args)
                        else:
                            reject(lambda: sidecar.selected_adapter(adapter_args, synthetic_driver=True),
                                   f"proofs={proofs}, certify={certify} substitution")
                        monitor.assert_not_called()
                        child.assert_not_called()
            fixture.capture.write_bytes(fixture.capture.read_bytes() + b"drift")
            reject(lambda: sidecar.selected_contract(adapter_args), "capture drift")
            fixture.capture.write_bytes(fixture.capture.read_bytes()[:-5])
            fixture.source.write_bytes(fixture.source.read_bytes() + b"drift")
            reject(lambda: sidecar.selected_contract(adapter_args), "original drift")
            fixture.source.write_bytes(fixture.source.read_bytes()[:-5])
            fixture.bundle.write_bytes(fixture.bundle.read_bytes() + b"drift")
            reject(lambda: sidecar.selected_contract(adapter_args), "bundle drift")
            fixture.bundle.write_bytes(fixture.bundle.read_bytes()[:-5])
            fixture.receipt.write_bytes(fixture.receipt.read_bytes() + b"drift")
            reject(lambda: sidecar.selected_contract(adapter_args), "receipt drift")
            fixture.receipt.write_bytes(fixture.receipt.read_bytes()[:-5])
            fixture.native.write_bytes(fixture.native.read_bytes() + b"drift")
            reject(lambda: sidecar.selected_contract(adapter_args), "binary drift")
            fixture.native.write_bytes(fixture.native.read_bytes()[:-5])
            for relative in ("enabled/checkpoint-001/capture/result.json",
                             "enabled/checkpoint-001/prepare/result.json"):
                marker = fixture.attestation / relative
                original_marker = marker.read_bytes()
                marker.write_bytes(original_marker + b"drift")
                reject(lambda: sidecar.selected_contract(adapter_args), f"{relative} drift")
                marker.write_bytes(original_marker)
            old_inventory = (fixture.attestation / "inventory.json").read_bytes()
            old_pin = fixture.pin.read_bytes()
            changed_inventory = json.loads(old_inventory)
            target = next(row for row in changed_inventory["rows"] if row["case_id"] == "checkpoint-001"
                          and row["mode"] == "enabled")
            target["category"] = "malformed"
            changed_inventory["counts"].update({"matched": 0, "malformed": 1})
            replacement = encoded(changed_inventory)
            (fixture.attestation / "inventory.json").write_bytes(replacement)
            fixture.pin.write_bytes(encoded({"schema": replay_pinned.ATTESTATION_PIN_SCHEMA,
                                             "inventory_sha256": sidecar.sha(replacement)}))
            reject(lambda: sidecar.selected_contract(adapter_args), "incomplete matched row")
            (fixture.attestation / "inventory.json").write_bytes(old_inventory)
            fixture.pin.write_bytes(old_pin)
            changed = copy.deepcopy(fixture.record)
            changed["child_stdout_b64"] = "?"
            replay_args, row, bundle, _ = sidecar.selected_contract(adapter_args)
            reject(lambda: sidecar.validate_selected_sidecar(changed, replay_args, row, bundle),
                   "malformed child base64")
            changed = copy.deepcopy(fixture.record)
            changed["child_returncode"] = 1
            reject(lambda: sidecar.validate_selected_sidecar(changed, replay_args, row, bundle),
                   "nonzero child")
            changed = copy.deepcopy(fixture.record)
            changed["child_signal"] = 9
            reject(lambda: sidecar.validate_selected_sidecar(changed, replay_args, row, bundle),
                   "signalled child")
            changed = copy.deepcopy(fixture.record)
            changed["statuses"] = ["status\t1\tUnsat"]
            reject(lambda: sidecar.validate_selected_sidecar(changed, replay_args, row, bundle),
                   "wrong status ordinal")
        result = json.loads(result_bytes)
        result["supervisor"]["cleanup_failed"] = True
        (job / "result.json").write_bytes(encoded(result))
        code, report = audited(job, fixture)
        assert code == 1 and report["execution_status"] == "protocol_error"
        assert "supervisor did not complete" in report["protocol_error"]
        (job / "result.json").write_bytes(result_bytes)
        runner_stderr = job / "runner.stderr"
        original_stderr = runner_stderr.read_bytes()
        runner_stderr.write_bytes(original_stderr + b"ERROR - unexpected\n")
        code, report = audited(job, fixture)
        assert code == 1 and "runner stderr line count" in report["protocol_error"]
        runner_stderr.write_bytes(original_stderr)
        runner_stdout = job / "runner.stdout"
        original_runner = runner_stdout.read_bytes()
        runner_stdout.write_bytes(original_runner.replace(b"cputime=", b"cputime=bad", 1))
        code, report = audited(job, fixture)
        assert code == 1 and "runner header, metrics" in report["protocol_error"]
        runner_stdout.write_bytes(original_runner)
        result = json.loads(result_bytes)
        result["supervisor"]["owned_cgroup"] = "/escaped.scope"
        (job / "result.json").write_bytes(encoded(result))
        code, report = audited(job, fixture)
        assert code == 1 and "scope identity or cleanup" in report["protocol_error"]
        (job / "result.json").write_bytes(result_bytes)
        affinity_path = job / "sidecar/affinity.json"
        original_affinity = affinity_path.read_bytes()
        changed_affinity = json.loads(original_affinity)
        changed_affinity["samples"][0]["affinity"] = [0, 1, 2, 4]
        affinity_path.write_bytes(encoded(changed_affinity))
        code, report = audited(job, fixture)
        assert code == 1 and "selected live owned descendant/thread affinity" in report["protocol_error"]
        affinity_path.write_bytes(original_affinity)
        result = json.loads(result_bytes)
        command = result["command"]
        command[command.index("--memlimit") + 1] = "1B"
        (job / "result.json").write_bytes(encoded(result))
        code, report = audited(job, fixture)
        assert code == 1 and "resource command differs" in report["protocol_error"]
        (job / "result.json").write_bytes(result_bytes)
        result = json.loads(result_bytes)
        result["outcome"] = None
        (job / "result.json").write_bytes(encoded(result))
        code, report = audited(job, fixture)
        assert code == 1 and report["execution_status"] == "protocol_error"
        assert report["child"]["sidecar_valid"] is True
        (job / "result.json").write_bytes(result_bytes)
        identity = job / "sidecar/adapter.identity.json"
        original_identity = identity.read_bytes()
        bad_identity = json.loads(original_identity)
        bad_identity["start_ticks"] += 1
        identity.write_bytes(encoded(bad_identity))
        code, report = audited(job, fixture)
        assert code == 1 and report["child"]["adapter_identity_valid"] is False
        identity.write_bytes(original_identity)
        wrapped_selected_probe(fixture.root / "wrapped", args.cli, args.native)
        supervised_status_matrix(fixture.root / "matrix", (
            ("compiled-out", args.cli_out, args.native_out),
            ("compiled-in-disabled", args.cli, args.native),
            ("enabled", args.cli, args.native)))
    print("synthetic selected supervised route and interrupted audit: pass")


if __name__ == "__main__":
    main()
