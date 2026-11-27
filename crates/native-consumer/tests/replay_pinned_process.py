#!/usr/bin/env python3
import argparse
import base64
from contextlib import redirect_stdout
import io
import json
from pathlib import Path
import signal
import sys
import tempfile
import time
from types import SimpleNamespace
from unittest.mock import patch

HERE = Path(__file__).resolve().parents[3] / "tools/bench/native_consumer"
sys.path.insert(0, str(HERE))
import replay_pinned as replay  # noqa: E402
STDOUT = b"\x00native child stdout\n"
STDERR = b"native child stderr\x00\n"


def fake_binary(path, action):
    if action == "launch":
        path.write_text("not an executable image\n")
        path.chmod(0o755)
        return
    if action in ("negative-phase", "extra-row", "malformed-unknown", "valid", "certificate-rejected", "incomplete"):
        prepared = "prepared\t0\t4\t3\t\t\t\t\t-\tDisabled\n"
        status = "status\t0\tUnknown(\n" if action == "malformed-unknown" else "status\t0\tSat\n"
        if action in ("certificate-rejected", "incomplete"):
            reason = "CertificateRejected" if action == "certificate-rejected" else "IncompleteReasoning"
            status = f"status\t0\tUnknown({reason})\n"
        extra = "unexpected\trow\n" if action == "extra-row" else ""
        stdout = f"axiom-smt-native-replay\t1\n{prepared}{status}{extra}end\t1\n".encode()
        phase = b"phase\t0\t0\t-1\t0\n" if action == "negative-phase" else b"phase\t0\t0\t1\t0\n"
        path.write_text(
            "#!/usr/bin/env python3\nimport sys\n"
            f"sys.stdout.buffer.write({stdout!r})\n"
            f"sys.stderr.buffer.write({phase!r})\n"
        )
        path.chmod(0o755)
        return
    if action == "overflow":
        path.write_text("#!/usr/bin/env python3\nimport sys,time\n"
                        "sys.stdout.buffer.write(b'x' * 4096)\n"
                        "sys.stdout.buffer.flush()\ntime.sleep(5)\n")
        path.chmod(0o755)
        return
    path.write_text(
        "#!/usr/bin/env python3\n"
        "import os, signal, sys\n"
        f"sys.stdout.buffer.write({STDOUT!r})\n"
        "sys.stdout.buffer.flush()\n"
        f"sys.stderr.buffer.write({STDERR!r})\n"
        "sys.stderr.buffer.flush()\n"
        + ("os.kill(os.getpid(), signal.SIGTERM)\n" if action == "signal" else "sys.exit(2)\n")
    )
    path.chmod(0o755)


def check_case(action, expected_outcome, expected_returncode):
    successful = action in ("valid", "certificate-rejected", "incomplete")
    with tempfile.TemporaryDirectory(prefix="axiom-native-child-outcome-") as temporary:
        root = Path(temporary)
        binary = root / "native-child"
        fake_binary(binary, action)
        output = root / "records"
        output.mkdir()
        args = SimpleNamespace(binary=binary, proof_mode="disabled",
                               mode="solve" if action in ("negative-phase", "extra-row", "malformed-unknown", "valid", "certificate-rejected", "incomplete") else "prepare",
                               fixture_input=root / "synthetic.smt2")
        record = replay.new_record("synthetic", "synthetic.smt2", args, replay.sha(binary.read_bytes()), "synthetic", 0)
        path = replay.record_path(output, "synthetic")
        replay.write_record(path, record)
        start = time.perf_counter_ns()
        stdout = io.StringIO()
        with redirect_stdout(stdout), patch.object(replay, "MAX_CHILD_TRANSCRIPT_BYTES",
                                                  32 if action == "overflow" else replay.MAX_CHILD_TRANSCRIPT_BYTES):
            try:
                replay.run_native(args, b"(check-sat)\n", b"synthetic trace\n", start, path, record)
                error = None
            except (OSError, ValueError, RuntimeError) as caught:
                error = caught
        if (error is None) != successful:
            raise AssertionError(f"wrapper exit differs: {error}")
        if ('"sidecar_sha256"' in stdout.getvalue()) != successful:
            raise AssertionError("success acknowledgment differs")
        record = json.loads(path.read_text())
        if record["outcome"] != expected_outcome or record["child_returncode"] != expected_returncode:
            raise AssertionError("execution outcome or raw return code differs")
        if record["child_signal"] != (signal.SIGTERM if action == "signal" else
                                      signal.SIGKILL if action == "overflow" else None):
            raise AssertionError("signal metadata differs")
        if action == "launch":
            if record["child_stdout_b64"] is not None or record["child_stderr_b64"] is not None:
                raise AssertionError("launch failure fabricated child bytes")
        elif action in ("signal", "exit"):
            if base64.b64decode(record["child_stdout_b64"]) != STDOUT or base64.b64decode(record["child_stderr_b64"]) != STDERR:
                raise AssertionError("raw child output differs")
            if record["child_stdout_bytes"] != len(STDOUT) or record["child_stderr_bytes"] != len(STDERR):
                raise AssertionError("raw child output lengths differ")
        elif record["child_stdout_bytes"] != len(base64.b64decode(record["child_stdout_b64"])):
            raise AssertionError("protocol child bytes differ")
        if action == "overflow" and (record["child_stdout_bytes"] != 32 or
                                     record["child_capture_failure_category"] != "output_cap" or
                                     record["child_streams_complete"] or record["statuses"]):
            raise AssertionError("overflow was not bounded and visibly rejected")
        if not successful and any(record[name] is not None for name in ("typed_construction_ns", "check_artifacts_ns", "output_ns")):
            raise AssertionError("unavailable phases were fabricated")
        if action in ("signal", "exit", "launch") and (record["statuses"] or record["prepared"]):
            raise AssertionError("failed child fabricated a replay status or snapshot")
        if not isinstance(record["trace_setup_ns"], int) or record["trace_setup_ns"] < 0:
            raise AssertionError("measured setup phase missing")
        if successful:
            expected = {"valid": "Sat", "certificate-rejected": "Unknown(CertificateRejected)",
                        "incomplete": "Unknown(IncompleteReasoning)"}[action]
            if record["statuses"] != [f"status\t0\t{expected}"] or record["check_artifacts_ns"] != 1:
                raise AssertionError("valid success protocol rejected")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--inputs", type=Path)
    parser.parse_args()
    check_case("signal", "external-termination", -signal.SIGTERM)
    check_case("exit", "client-error", 2)
    check_case("launch", "launch-error", None)
    check_case("overflow", "output-limit", -signal.SIGKILL)
    for action in ("negative-phase", "extra-row", "malformed-unknown"):
        check_case(action, "protocol-error", 0)
    for action in ("valid", "certificate-rejected", "incomplete"):
        check_case(action, "solved", 0)
    print("child termination, launch, and strict success protocol sidecars verified")


if __name__ == "__main__":
    main()
