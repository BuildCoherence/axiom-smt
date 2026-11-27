#!/usr/bin/env python3
import argparse
import base64
import hashlib
import json
from pathlib import Path
import signal
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
WRAPPER = HERE.parents[2] / "tools/bench/native_consumer/replay_pinned.py"
COMPILE_STDOUT = b"\x00fixture compile stdout\n"
COMPILE_STDERR = b"fixture compile stderr\x00\n"


def invoke(argv):
    return subprocess.run(argv, capture_output=True, check=False)


def success(argv):
    result = invoke(argv)
    if result.returncode or result.stderr and not result.stderr.startswith(b"phase\t"):
        raise AssertionError(f"command failed: {argv}: {result.stderr!r}")
    return result.stdout


def sha(payload):
    return hashlib.sha256(payload).hexdigest()


def compiler_failure_cases(root, command, trace):
    for action, outcome, returncode in (("signal", "external-termination", -signal.SIGTERM),
                                        ("exit", "compiler-error", 7),
                                        ("stderr", "compiler-protocol-error", 0)):
        fake = root / f"fake-{action}"
        marker = root / f"replay-{action}-invoked"
        stdout = trace if action == "stderr" else COMPILE_STDOUT
        fake.write_text(
            "#!/usr/bin/env python3\nimport os, signal, sys\nfrom pathlib import Path\n"
            f"if sys.argv[1] == 'replay': Path({str(marker)!r}).write_text('invoked')\n"
            f"sys.stdout.buffer.write({stdout!r})\nsys.stdout.buffer.flush()\n"
            f"sys.stderr.buffer.write({COMPILE_STDERR!r})\nsys.stderr.buffer.flush()\n"
            + ("os.kill(os.getpid(), signal.SIGTERM)\n" if action == "signal" else f"sys.exit({returncode})\n")
        )
        fake.chmod(0o755)
        failing = command.copy()
        failing[failing.index("--binary") + 1] = str(fake)
        result = invoke([*failing, "--output", str(root / f"compile-{action}")])
        if result.returncode != 1:
            raise AssertionError(f"fixture compiler {action} was not rejected")
        record = json.loads(next((root / f"compile-{action}").glob("*.sidecar.json")).read_text())
        if (record["outcome"] != outcome
                or record["fixture_compile_returncode"] != returncode
                or record["fixture_compile_signal"] != (signal.SIGTERM if action == "signal" else None)
                or base64.b64decode(record["fixture_compile_stdout_b64"]) != stdout
                or base64.b64decode(record["fixture_compile_stderr_b64"]) != COMPILE_STDERR
                or record["fixture_compile_stdout_bytes"] != len(stdout)
                or record["fixture_compile_stderr_bytes"] != len(COMPILE_STDERR)
                or record["fixture_compile_stdout_sha256"] != sha(stdout)
                or not isinstance(record["trace_setup_ns"], int) or record["trace_setup_ns"] < 0
                or any(record[key] is not None for key in ("child_returncode", "child_signal", "typed_construction_ns", "check_artifacts_ns", "output_ns"))
                or record["statuses"] or record["prepared"] or marker.exists()):
            raise AssertionError(f"fixture compiler {action} sidecar lost execution evidence or reached replay")


def run_fixture(cli, native, proof_mode, name, expected_status):
    source = HERE / "fixtures" / f"{name}.smt2"
    proof_args = ["--proofs"] if proof_mode == "enabled" else []
    disabled = success([cli, "--capture-cli", str(source)])
    actual = success([cli, "--capture-cli", *proof_args, str(source)])
    if success([cli, *proof_args, str(source)]) != expected_status.lower().encode() + b"\n":
        raise AssertionError("same-mode CLI fixture status differs")
    with tempfile.TemporaryDirectory(prefix="axiom-native-fixture-sidecar-") as directory:
        root = Path(directory)
        disabled_path = root / "disabled.capture.tsv"
        actual_path = root / "actual.capture.tsv"
        trace_path = root / "trace.tsv"
        disabled_path.write_bytes(disabled)
        actual_path.write_bytes(actual)
        trace = success([native, "compile", str(source), str(disabled_path)])
        trace_path.write_bytes(trace)
        options = (["--fixture-disabled-capture", str(disabled_path)] if proof_mode == "enabled" else [])
        command = ["python3", str(WRAPPER), "--fixture-input", str(source),
                   "--fixture-capture", str(actual_path), *options,
                   "--fixture-trace", str(trace_path), "--binary", native,
                   "--mode", "solve", "--proof-mode", proof_mode]
        output = root / "valid"
        result = invoke([*command, "--output", str(output)])
        if result.returncode:
            raise AssertionError(f"fixture sidecar failed: {result.stderr!r}")
        paths = list(output.glob("*.sidecar.json"))
        if len(paths) != 1:
            raise AssertionError("fixture sidecar cardinality differs")
        record = json.loads(paths[0].read_text())
        if (record["schema"] != "axiom-smt-native-replay-sidecar-v3"
                or record["source_kind"] != "fixture" or record["outcome"] != "solved"
                or record["statuses"] != [f"status\t0\t{expected_status}"]
                or record["manifest_sha256"] is not None or record["selection_sha256"] is not None
                or record["packed_trace_sha256"] is not None
                or record["original_sha256"] != sha(source.read_bytes())
                or record["capture_sha256"] != sha(actual)
                or record["disabled_capture_sha256"] != sha(disabled)
                or record["plain_trace_sha256"] != sha(trace)
                or record["capture_normalization"] != ("query-proof-mode-0-to-1" if proof_mode == "enabled" else "none")):
            raise AssertionError("fixture identity, mode, or status sidecar differs")
        if not all(isinstance(record[key], int) and record[key] >= 0 for key in
                   ("global_setup_ns", "trace_setup_ns", "typed_construction_ns", "check_artifacts_ns", "output_ns")):
            raise AssertionError("fixture phase costs missing")
        trace_path.write_bytes(trace + b"tamper\n")
        rejected = invoke([*command, "--output", str(root / "bad-trace")])
        if rejected.returncode != 1:
            raise AssertionError("mismatched fixture trace accepted")
        rejected_record = json.loads(next((root / "bad-trace").glob("*.sidecar.json")).read_text())
        if rejected_record["outcome"] != "fixture-validation-error" or rejected_record["child_returncode"] is not None:
            raise AssertionError("fixture trace mismatch reached replay child")
        trace_path.write_bytes(trace)
        altered_source = root / "altered.smt2"
        altered_source.write_bytes(source.read_bytes() + b"\n")
        altered_command = command.copy()
        altered_command[altered_command.index("--fixture-input") + 1] = str(altered_source)
        rejected = invoke([*altered_command, "--output", str(root / "bad-input")])
        if rejected.returncode != 1:
            raise AssertionError("mismatched fixture source accepted")
        rejected_record = json.loads(next((root / "bad-input").glob("*.sidecar.json")).read_text())
        if rejected_record["outcome"] != "fixture-validation-error" or rejected_record["child_returncode"] is not None:
            raise AssertionError("fixture source mismatch reached replay child")
        if proof_mode == "enabled":
            actual_path.write_bytes(actual.replace(b"qterm\t", b"qterm\t0", 1))
            rejected = invoke([*command, "--output", str(root / "bad-capture")])
            if rejected.returncode != 1:
                raise AssertionError("enabled capture with extra byte accepted")
            rejected_record = json.loads(next((root / "bad-capture").glob("*.sidecar.json")).read_text())
            if rejected_record["outcome"] != "fixture-validation-error" or rejected_record["child_returncode"] is not None:
                raise AssertionError("enabled capture mismatch reached replay child")
            actual_path.write_bytes(actual)
        if name == "value_shape":
            compiler_failure_cases(root, command, trace)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--cli", type=Path, required=True)
    parser.add_argument("--native", type=Path, required=True)
    parser.add_argument("--proof-mode", choices=("disabled", "enabled"), required=True)
    args = parser.parse_args()
    cli = str(args.cli.resolve())
    native = str(args.native.resolve())
    run_fixture(cli, native, args.proof_mode, "value_shape", "Sat")
    run_fixture(cli, native, args.proof_mode, "unsat_shape", "Unsat")
    print(f"pinned fixture sidecar status, identity, tamper, and compiler execution: {args.proof_mode}")


if __name__ == "__main__":
    main()
