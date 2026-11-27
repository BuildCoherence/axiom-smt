#!/usr/bin/env python3
import argparse
from contextlib import redirect_stdout
import copy
import gzip
import hashlib
import io
import json
from pathlib import Path
from unittest.mock import patch
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2] / "tools/bench/native_consumer"))
import replay_pinned as replay  # noqa: E402


def sha(payload):
    return hashlib.sha256(payload).hexdigest()


def command(*argv):
    import subprocess
    result = subprocess.run(argv, capture_output=True, check=False)
    if result.returncode or result.stderr and not result.stderr.startswith(b"phase\t"):
        raise AssertionError(f"fixture command failed: {argv}: {result.stderr!r}")
    return result.stdout


def fake_expected(proofs):
    return {"schema": replay.build_receipt.SCHEMA, "interface": "native", "proofs": proofs,
            "certify": "out",
            "source": [{"path": "synthetic.rs", "sha256": "1" * 64, "bytes": 1}],
            "toolchain": {"rustc": "synthetic"}, "build": {"flags": ["--release"]}}


def synthetic_case(root, cli, native, mode):
    original = (HERE / "fixtures/value_shape.smt2").read_bytes()
    proof_mode = "enabled" if mode == "enabled" else "disabled"
    disabled = command(str(cli), "--capture-cli", str(HERE / "fixtures/value_shape.smt2"))
    capture = (command(str(cli), "--capture-cli", "--proofs", str(HERE / "fixtures/value_shape.smt2"))
               if mode == "enabled" else disabled)
    inputs = root / "inputs"
    identity = "fixture/value_shape.smt2"
    source_path = inputs / identity
    source_path.parent.mkdir(parents=True)
    source_path.write_bytes(original)
    checkpoint = root / "checkpoint"
    checkpoint.mkdir()
    actual_path = root / "actual.capture.tsv"
    disabled_path = root / "disabled.capture.tsv"
    actual_path.write_bytes(capture)
    disabled_path.write_bytes(disabled)
    trace = command(str(native), "compile", str(source_path), str(disabled_path))
    packed = gzip.compress(trace)
    (checkpoint / "checkpoint-001.trace.gz").write_bytes(packed)
    selection = json.loads((replay.CHECKPOINT / "selection.json").read_bytes())
    chosen = selection["cases"][0]
    chosen.update({"identity": identity, "sha256": sha(original), "bytes": len(original)})
    selection_bytes = (json.dumps(selection, sort_keys=True) + "\n").encode()
    (checkpoint / "selection.json").write_bytes(selection_bytes)
    manifest = json.loads((replay.CHECKPOINT / "traces/manifest.json").read_bytes())
    row = manifest["cases"][0]
    row.update({"identity": identity, "original_sha256": sha(original), "original_bytes": len(original),
                "status": "trace", "trace_file": "checkpoint-001.trace.gz", "packed_bytes": len(packed),
                "packed_sha256": sha(packed), "trace_bytes": len(trace), "trace_sha256": sha(trace),
                "capture_sha256": sha(disabled), "capture_bytes": len(disabled)})
    manifest["selection_sha256"] = sha(selection_bytes)
    manifest_path = checkpoint / "manifest.json"
    manifest_bytes = (json.dumps(manifest, sort_keys=True) + "\n").encode()
    manifest_path.write_bytes(manifest_bytes)
    receipt = root / "native.receipt.json"
    receipt_data = {**fake_expected("out" if mode == "compiled-out" else "in"),
                    "binary": {"path": str(native.resolve()), "bytes": native.stat().st_size,
                               "sha256": sha(native.read_bytes())}}
    receipt.write_bytes((json.dumps(receipt_data, sort_keys=True) + "\n").encode())
    bundle = {
        "schema": replay.SELECTED_BUNDLE_SCHEMA, "case_id": "checkpoint-001", "identity": identity,
        "selection_sha256": sha(selection_bytes), "manifest_sha256": sha(manifest_bytes),
        "original_sha256": sha(original), "plain_trace_sha256": sha(trace), "packed_trace_sha256": sha(packed),
        "capture_sha256": sha(capture), "disabled_capture_sha256": sha(disabled),
        "proof_mode": proof_mode, "build_mode": mode,
        "native_binary_sha256": sha(native.read_bytes()),
        "native_build_receipt_sha256": sha(receipt.read_bytes()),
        "cli_binary_sha256": sha(cli.read_bytes()), "cli_build_receipt_sha256": "0" * 64,
    }
    bundle_path = root / "bundle.json"
    bundle_path.write_bytes((json.dumps(bundle, sort_keys=True) + "\n").encode())
    argv = ["replay_pinned.py", "--inputs", str(inputs), "--manifest", str(manifest_path),
            "--binary", str(native), "--output", str(root / "records"), "--case", "checkpoint-001",
            "--mode", "prepare", "--proof-mode", proof_mode, "--capture", str(actual_path),
            "--bundle", str(bundle_path), "--bundle-sha256", sha(bundle_path.read_bytes()),
            "--build-receipt", str(receipt), "--build-receipt-sha256", sha(receipt.read_bytes())]
    if mode == "enabled":
        argv.extend(["--disabled-capture", str(disabled_path)])
    return checkpoint, manifest_bytes, bundle, bundle_path, argv


def invoke(checkpoint, manifest_bytes, argv, proofs, *, certify="out", fsync_failure=None,
           fsync_directory_failure=None, replace_failure=None, cap_override=None):
    stdout = io.StringIO()
    call_count = 0
    directory_call_count = 0
    replace_count = 0
    fsync_original = replay.os.fsync
    replace_original = replay.os.replace

    def fsync(descriptor):
        nonlocal call_count, directory_call_count
        call_count += 1
        if Path(f"/proc/self/fd/{descriptor}").resolve() == Path(argv[argv.index("--output") + 1]).resolve():
            directory_call_count += 1
            if directory_call_count == fsync_directory_failure:
                raise OSError("injected output directory fsync failure")
        if call_count == fsync_failure:
            raise OSError("injected fsync failure")
        return fsync_original(descriptor)

    def replace(source, target, **kwargs):
        nonlocal replace_count
        if not kwargs and str(target).endswith(".sidecar.json"):
            replace_count += 1
            if replace_count == replace_failure:
                raise OSError("injected replace failure")
        return replace_original(source, target, **kwargs)

    def verify(*_args):
        if argv[argv.index("--mode") + 1] == "solve":
            raise AssertionError("selected solve attempted a clean rebuild")
        return {"schema": replay.build_receipt.SCHEMA, "interface": "native", "proofs": proofs, "certify": certify}

    original_compile = replay.compile_capture

    def compile_checked(*arguments):
        if argv[argv.index("--mode") + 1] == "solve":
            raise AssertionError("selected solve repeated attestation compilation")
        return original_compile(*arguments)

    with patch.object(replay, "CHECKPOINT", checkpoint), patch.object(replay, "MANIFEST_SHA256", sha(manifest_bytes)), \
         patch.object(replay, "MAX_CHILD_TRANSCRIPT_BYTES", cap_override or replay.MAX_CHILD_TRANSCRIPT_BYTES), \
         patch.object(replay.build_receipt, "verify", side_effect=verify), \
         patch.object(replay.build_receipt, "verify_runtime",
                      return_value={"schema": replay.build_receipt.SCHEMA, "interface": "native", "proofs": proofs, "certify": certify}), \
         patch.object(replay, "compile_capture", side_effect=compile_checked), \
         patch.object(sys, "argv", argv), patch.object(replay.os, "fsync", side_effect=fsync), \
         patch.object(replay.os, "replace", side_effect=replace), redirect_stdout(stdout):
        try:
            replay.main()
            error = None
        except (OSError, ValueError, RuntimeError, SystemExit) as caught:
            error = caught
    return error, stdout.getvalue()


def fast_receipt_pins(root, native, proofs):
    receipt = root / "runtime.receipt.json"
    record = replay.build_receipt.expected(replay.AXIOM.parent, "native", proofs, "out")
    record["binary"] = {"path": str(native.resolve()), "bytes": native.stat().st_size,
                        "sha256": sha(native.read_bytes())}
    receipt.write_bytes((json.dumps(record, sort_keys=True) + "\n").encode())
    args = argparse.Namespace(mode="solve", binary=native, build_receipt=receipt,
                              build_receipt_sha256=sha(receipt.read_bytes()))
    selection = json.loads((replay.CHECKPOINT / "selection.json").read_bytes())
    frozen_path = selection["reference_job"]["requests"][0]["request"]["env"]["PATH"]
    runtime_env = {"LC_ALL": "C", "PATH": frozen_path, "TMPDIR": str(root)}
    with patch.dict(replay.os.environ, runtime_env, clear=True), \
         patch.object(replay.build_receipt, "expected",
                      side_effect=AssertionError("timed solve rediscovered build tools")):
        if replay.verify_selected_receipt(args)["proofs"] != proofs:
            raise AssertionError("selected fast receipt rejected an unchanged build")
    original_receipt = receipt.read_bytes()
    for field in ("source", "build", "toolchain", "schema", "certify", "missing-certify"):
        changed = copy.deepcopy(record)
        if field == "source":
            changed["source"][0]["sha256"] = "2" * 64
        elif field == "build":
            changed["build"]["command"].append("--verbose")
        elif field == "toolchain":
            changed["toolchain"]["rustc"]["sha256"] = "2" * 64
        elif field == "schema":
            changed["schema"] = "axiom-smt-build-receipt-v1"
        elif field == "certify":
            changed["certify"] = "in"
        else:
            changed.pop("certify")
        receipt.write_bytes((json.dumps(changed, sort_keys=True) + "\n").encode())
        changed_args = argparse.Namespace(mode="solve", binary=native, build_receipt=receipt,
                                          build_receipt_sha256=sha(receipt.read_bytes()))
        try:
            replay.verify_selected_receipt(changed_args)
        except ValueError:
            pass
        else:
            raise AssertionError(f"selected fast receipt accepted changed {field}")
    receipt.write_bytes(original_receipt + b"tamper")
    try:
        replay.verify_selected_receipt(args)
    except ValueError:
        pass
    else:
        raise AssertionError("selected fast receipt accepted changed receipt")
    finally:
        receipt.write_bytes(original_receipt)
    changed_binary = root / "changed-native"
    changed_binary.write_bytes(native.read_bytes() + b"tamper")
    changed_receipt = root / "changed-runtime.receipt.json"
    receipt_data = json.loads(original_receipt)
    receipt_data["binary"]["path"] = str(changed_binary.resolve())
    changed_receipt.write_bytes((json.dumps(receipt_data, sort_keys=True) + "\n").encode())
    changed_args = argparse.Namespace(mode="solve", binary=changed_binary,
                                      build_receipt=changed_receipt,
                                      build_receipt_sha256=sha(changed_receipt.read_bytes()))
    with patch.object(replay.build_receipt, "expected", return_value=fake_expected(proofs)):
        try:
            replay.verify_selected_receipt(changed_args)
        except ValueError:
            pass
        else:
            raise AssertionError("selected fast receipt accepted changed binary")


def run_mode(cli, native, mode):
    with tempfile.TemporaryDirectory(prefix="axiom-selected-replay-test-") as temporary:
        root = Path(temporary)
        checkpoint, manifest_bytes, bundle, bundle_path, argv = synthetic_case(root, cli, native, mode)
        output = root / "records"
        output.mkdir()
        rejected = argv.copy()
        rejected[rejected.index("--output") + 1] = str(root / "rejected")
        with patch.object(replay, "compile_capture") as compile_child, \
                patch.object(replay, "run_native") as solve_child:
            error, _ = invoke(checkpoint, manifest_bytes, rejected,
                              "out" if mode == "compiled-out" else "in", certify="in")
            if not isinstance(error, ValueError) or "certify-out" not in str(error):
                raise AssertionError(f"selected {mode} accepted enabled certify: {error}")
            compile_child.assert_not_called()
            solve_child.assert_not_called()
        error, stdout = invoke(checkpoint, manifest_bytes, argv, "out" if mode == "compiled-out" else "in")
        if error:
            raise AssertionError(f"selected {mode} preparation failed: {error}")
        record_path = output / "checkpoint-001.sidecar.json"
        record = json.loads(record_path.read_bytes())
        lines = [json.loads(line) for line in stdout.splitlines()]
        if (record["outcome"] != "prepared" or len(record["prepared"]) != 1 or record["statuses"]
                or record["build_mode"] != mode or record["capture_sha256"] != bundle["capture_sha256"]
                or record["cli_binary_sha256"] != bundle["cli_binary_sha256"]
                or record["cli_build_receipt_sha256"] != bundle["cli_build_receipt_sha256"]
                or lines[0]["sidecar_sha256"] != sha(record_path.read_bytes())):
            raise AssertionError(f"selected {mode} preparation identity or acknowledgment differs")
        fast_receipt_pins(root, native, "out" if mode == "compiled-out" else "in")
        for defect in ("capture_sha256", "plain_trace_sha256", "native_binary_sha256", "build_mode", "original_sha256"):
            changed = copy.deepcopy(bundle)
            changed[defect] = "f" * 64
            bundle_path.write_bytes((json.dumps(changed, sort_keys=True) + "\n").encode())
            altered = argv.copy()
            altered[altered.index("--bundle-sha256") + 1] = sha(bundle_path.read_bytes())
            altered[altered.index("--output") + 1] = str(root / f"rejected-{defect}")
            (root / f"rejected-{defect}").mkdir()
            error, stdout = invoke(checkpoint, manifest_bytes, altered, "out" if mode == "compiled-out" else "in")
            if error is None or '"sidecar_sha256"' in stdout:
                raise AssertionError(f"selected {mode} accepted altered {defect}")
        bundle_path.write_bytes((json.dumps(bundle, sort_keys=True) + "\n").encode())
        actual_path = root / "actual.capture.tsv"
        actual = actual_path.read_bytes()
        changed_captures = {
            "missing-query": b"".join(line for line in actual.splitlines(keepends=True) if not line.startswith(b"query\t")),
            "incomplete": actual.replace(b"end\tcomplete\t1\n", b"end\tincomplete\t1\n"),
            "changed-operation": actual.replace(b"636865636b2d736174", b"636865636b2d736175", 1),
            "wrong-proof-bit": actual.replace(b"\t1\nqdecl\t", b"\t0\nqdecl\t", 1) if mode == "enabled" else
                               actual.replace(b"\t0\nqdecl\t", b"\t1\nqdecl\t", 1),
        }
        for defect, changed_capture in changed_captures.items():
            if changed_capture == actual:
                raise AssertionError(f"test mutation failed: {mode} {defect}")
            actual_path.write_bytes(changed_capture)
            changed = copy.deepcopy(bundle)
            changed["capture_sha256"] = sha(changed_capture)
            bundle_path.write_bytes((json.dumps(changed, sort_keys=True) + "\n").encode())
            altered = argv.copy()
            altered[altered.index("--bundle-sha256") + 1] = sha(bundle_path.read_bytes())
            altered[altered.index("--output") + 1] = str(root / f"rejected-{defect}")
            (root / f"rejected-{defect}").mkdir()
            error, stdout = invoke(checkpoint, manifest_bytes, altered, "out" if mode == "compiled-out" else "in")
            if error is None or '"sidecar_sha256"' in stdout:
                raise AssertionError(f"selected {mode} accepted altered {defect}")
        actual_path.write_bytes(actual)
        bundle_path.write_bytes((json.dumps(bundle, sort_keys=True) + "\n").encode())
        if mode == "compiled-out":
            compile_overflow = argv.copy()
            compile_overflow[compile_overflow.index("--output") + 1] = str(root / "compile-overflow")
            (root / "compile-overflow").mkdir()
            error, stdout = invoke(checkpoint, manifest_bytes, compile_overflow, "out", cap_override=16)
            overflow = json.loads((root / "compile-overflow/checkpoint-001.sidecar.json").read_text())
            if (error is None or '"sidecar_sha256"' in stdout or overflow["outcome"] != "selected-validation-error"
                    or overflow["capture_compile_failure_category"] != "output_cap"
                    or overflow["capture_compile_stdout_bytes"] > 16 or overflow["child_returncode"] is not None):
                raise AssertionError("selected capture compilation overflow reached replay or acknowledgment")
            unbundled_prepare = [value for value in argv if value != "--bundle"]
            del unbundled_prepare[unbundled_prepare.index(str(bundle_path))]
            unbundled_prepare[unbundled_prepare.index("--output") + 1] = str(root / "single-unbundled")
            error, stdout = invoke(checkpoint, manifest_bytes, unbundled_prepare, "out")
            if error is None or '"sidecar_sha256"' in stdout:
                raise AssertionError("single selected preparation accepted without bundle")
            new_directory = argv.copy()
            new_directory[new_directory.index("--output") + 1] = str(root / "new-output")
            error, stdout = invoke(checkpoint, manifest_bytes, new_directory, "out", fsync_failure=1)
            if error is None or '"sidecar_sha256"' in stdout or list((root / "new-output").glob("*.sidecar.json")):
                raise AssertionError("new output parent fsync failure reached child or acknowledgment")
            for defect, target in (("changed-input", root / "inputs/fixture/value_shape.smt2"),
                                   ("changed-trace", checkpoint / "checkpoint-001.trace.gz")):
                initial = target.read_bytes()
                target.write_bytes(initial + b"tamper")
                altered = argv.copy()
                altered[altered.index("--output") + 1] = str(root / defect)
                (root / defect).mkdir()
                error, stdout = invoke(checkpoint, manifest_bytes, altered, "out")
                target.write_bytes(initial)
                if error is None or '"sidecar_sha256"' in stdout:
                    raise AssertionError(f"selected replay accepted {defect}")
            solve = argv.copy()
            solve[solve.index("--mode") + 1] = "solve"
            solve[solve.index("--output") + 1] = str(root / "unattested-solve")
            (root / "unattested-solve").mkdir()
            error, stdout = invoke(checkpoint, manifest_bytes, solve, "out")
            if (not isinstance(error, ValueError) or "attestation root" not in str(error) or
                    stdout or list((root / "unattested-solve").iterdir())):
                raise AssertionError("caller-pinned bundle authorized selected solve without independent attestation")
            untrusted_root = root / "untrusted-attestation"
            untrusted_root.mkdir()
            (untrusted_root / "inventory.json").write_text("{}\n")
            solve.extend(["--attestation-root", str(untrusted_root)])
            error, stdout = invoke(checkpoint, manifest_bytes, solve, "out")
            if (not isinstance(error, ValueError) or stdout or
                    list((root / "unattested-solve").iterdir())):
                raise AssertionError("caller-supplied inventory escaped the independent attestation pin")
            try:
                replay.require_supervised_selected_solve(root / "unattested-solve")
            except ValueError:
                pass
            else:
                raise AssertionError("direct replay escaped live supervised adapter guard")
            for failure, number in (("pending-fsync", 1), ("final-fsync", 2)):
                altered = argv.copy()
                altered[altered.index("--output") + 1] = str(root / failure)
                (root / failure).mkdir()
                error, stdout = invoke(checkpoint, manifest_bytes, altered, "out",
                                       fsync_directory_failure=number)
                if error is None or '"sidecar_sha256"' in stdout:
                    raise AssertionError(f"{failure} produced a success acknowledgment")
                sidecar = json.loads((root / failure / "checkpoint-001.sidecar.json").read_text())
                if failure == "pending-fsync" and sidecar["outcome"] != "pending":
                    raise AssertionError("pending durability failure launched child")
                if failure == "final-fsync" and sidecar["outcome"] != "prepared":
                    raise AssertionError("final fsync failure did not expose provisional final bytes")
            altered = argv.copy()
            altered[altered.index("--output") + 1] = str(root / "before-replace")
            (root / "before-replace").mkdir()
            error, stdout = invoke(checkpoint, manifest_bytes, altered, "out", replace_failure=2)
            if error is None or '"sidecar_sha256"' in stdout:
                raise AssertionError("pre-final-replace failure produced acknowledgment")
            sidecar = json.loads((root / "before-replace/checkpoint-001.sidecar.json").read_text())
            if sidecar["outcome"] != "pending":
                raise AssertionError("pre-final-replace failure lost pending record")


def receipt_mode_binding():
    for mode in ("prepare", "solve"):
        args = argparse.Namespace(mode=mode, binary=Path("/tmp/native"),
                                  build_receipt=Path("/tmp/receipt.json"),
                                  build_receipt_sha256="a" * 64)
        verifier = "verify" if mode == "prepare" else "verify_runtime"
        for interface in ("cli", "native"):
            for proofs in ("out", "in"):
                for certify in ("out", "in"):
                    record = {"schema": replay.build_receipt.SCHEMA, "interface": interface,
                              "proofs": proofs, "certify": certify}
                    with patch.object(replay.build_receipt, verifier, return_value=record):
                        try:
                            result = replay.verify_selected_receipt(args)
                        except ValueError:
                            if interface == "native" and certify == "out":
                                raise
                        else:
                            if interface != "native" or certify != "out" or result != record:
                                raise AssertionError(f"selected {mode} accepted wrong build: {record}")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--cli-out", type=Path, required=True)
    parser.add_argument("--cli-in", type=Path, required=True)
    parser.add_argument("--native-out", type=Path, required=True)
    parser.add_argument("--native-in", type=Path, required=True)
    args = parser.parse_args()
    receipt_mode_binding()
    run_mode(args.cli_out, args.native_out, "compiled-out")
    run_mode(args.cli_in, args.native_in, "compiled-in-disabled")
    run_mode(args.cli_in, args.native_in, "enabled")
    print("synthetic selected preparation, fast receipt pins, closed solve gate, and durability verified")


if __name__ == "__main__":
    main()
