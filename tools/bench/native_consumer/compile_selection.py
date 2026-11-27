#!/usr/bin/env python3
import argparse
import gzip
import hashlib
import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
AXIOM = HERE.parents[2]
CHECKPOINT = AXIOM / "tools/bench/checkpoint"
sys.path.insert(0, str(CHECKPOINT))
import selection as frozen_selection  # noqa: E402

safe_identity = frozen_selection.safe_identity

SELECTION_SHA256 = "5d36b3cfcd0cea0f080eddd4844ea0d886bface91136c14f62f930005aa613b2"
BASE_REVISION = "5c24b6abb48cffb88ea748a8fcf69a940ba84c0c"
SOURCES = ("Cargo.toml", "Cargo.lock", "crates/native-consumer/Cargo.toml",
           "crates/native-consumer/src/lib.rs", "crates/native-consumer/src/main.rs",
           "crates/native-consumer/src/compiler.rs", "crates/native-consumer/src/replay.rs",
           "crates/native-consumer/src/trace.rs", "tools/bench/native_consumer/compile_selection.py")


def sha(data):
    return hashlib.sha256(data).hexdigest()


def compiler_hash():
    digest = hashlib.sha256()
    for name in SOURCES:
        payload = (AXIOM / name).read_bytes()
        digest.update(name.encode() + b"\0" + str(len(payload)).encode() + b"\0" + payload)
    return digest.hexdigest()


def producer_hash():
    digest = hashlib.sha256()
    files = [AXIOM / name for name in ("Cargo.toml", "Cargo.lock", "crates/axiom-smt/Cargo.toml",
                                     "crates/axiom-smt/docs/cli-reference.md")]
    files.extend(sorted((AXIOM / "crates/axiom-smt/src").glob("*.rs")))
    for path in files:
        name = path.relative_to(AXIOM).as_posix()
        payload = path.read_bytes()
        digest.update(name.encode() + b"\0" + str(len(payload)).encode() + b"\0" + payload)
    return digest.hexdigest()


def anomaly(record):
    problems = []
    for line in record.splitlines():
        fields = line.split("\t")
        if fields[0] == "event" and fields[2] != "accepted":
            problems.append({"kind": fields[2], "ordinal": int(fields[1]),
                             "command": bytes.fromhex(fields[3]).decode(),
                             "detail": bytes.fromhex(fields[7]).decode()})
        elif fields[0] == "gap":
            problems.append({"kind": "gap", "ordinal": int(fields[1]),
                             "label": bytes.fromhex(fields[2]).decode(),
                             "detail": bytes.fromhex(fields[3]).decode()})
    if not problems:
        problems.append({"kind": "no-snapshot", "detail": "capture incomplete without bounded anomaly"})
    return problems


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--inputs", type=Path, required=True)
    parser.add_argument("--cli", type=Path, required=True)
    parser.add_argument("--compiler", type=Path, required=True)
    parser.add_argument("--output", type=Path, default=CHECKPOINT / "traces")
    args = parser.parse_args()
    selection_path = CHECKPOINT / "selection.json"
    selection_bytes = selection_path.read_bytes()
    if sha(selection_bytes) != SELECTION_SHA256:
        raise ValueError("selection.json SHA256 differs")
    selection = frozen_selection.locations.resolve_paths(json.loads(selection_bytes))
    cases = selection["cases"]
    if len(cases) != 68 or len({case["case_id"] for case in cases}) != 68:
        raise ValueError("selection denominator or IDs differ")
    if sha((CHECKPOINT / "selection.py").read_bytes()) != selection["implementation"]["selection_py_sha256"]:
        raise ValueError("selection.py differs from frozen pin")
    frozen_selection.M08 = Path(selection["source"]["m08"]["path"])
    if frozen_selection.build() != frozen_selection.locations.portable_paths(selection):
        raise ValueError("safe selection verification differs from frozen payload")
    for pin in selection["implementation"]["runner_files"]:
        if pin["path"].endswith("/tools/bench/run.py") and sha((AXIOM / "tools/bench/run.py").read_bytes()) != pin["sha256"]:
            raise ValueError("frozen runner differs")
    revision = compiler_hash()
    producer = producer_hash()
    manifest = {"format": "axiom-smt-native-trace-manifest-v1", "selection_sha256": SELECTION_SHA256,
                "compiler_base_revision": BASE_REVISION, "compiler_source_sha256": revision,
                "producer_source_sha256": producer,
                "cli_binary_sha256": sha(args.cli.read_bytes()),
                "compiler_binary_sha256": sha(args.compiler.read_bytes()),
                "capture_schema": "axiom-smt-cli-capture-v1",
                "capture_proof_mode": "disabled", "cases": []}
    with tempfile.TemporaryDirectory(prefix="axiom-native-traces-") as temp:
        staging = Path(temp)
        for case in cases:
            identity = case["identity"]
            if not safe_identity(identity):
                raise ValueError(f"unsafe selected identity: {identity}")
            source = args.inputs / identity
            if not source.is_file() or source.is_symlink() or not source.resolve().is_relative_to(args.inputs.resolve()):
                raise ValueError(f"missing or unsafe selected source: {identity}")
            original = source.read_bytes()
            if len(original) != case["bytes"] or sha(original) != case["sha256"]:
                raise ValueError(f"selected source differs: {identity}")
            observed = subprocess.run([str(args.cli), "--capture-cli", str(source)], capture_output=True, check=False)
            if observed.stderr:
                raise RuntimeError(f"capture diagnostic for {case['case_id']}: {observed.stderr[:160]!r}")
            record = observed.stdout.decode("utf-8")
            lines = record.splitlines()
            if len(lines) < 3 or lines[0] != "axiom-smt-cli-capture\t1" or bytes.fromhex(lines[1].removeprefix("input\t")) != original:
                raise RuntimeError(f"capture protocol or source differs: {case['case_id']}")
            row = {"case_id": case["case_id"], "identity": identity, "cohort": case["cohort"],
                   "original_sha256": case["sha256"], "original_bytes": case["bytes"],
                   "compiler_source_sha256": revision, "producer_source_sha256": producer,
                   "capture_sha256": sha(observed.stdout),
                   "capture_bytes": len(observed.stdout)}
            if lines[-1].startswith("end\tcomplete\t"):
                if observed.returncode != 0:
                    raise RuntimeError(f"complete capture failed: {case['case_id']}")
                capture_path = staging / "capture.tsv"
                capture_path.write_bytes(observed.stdout)
                compiled = subprocess.run([str(args.compiler), "compile", str(source), str(capture_path)], capture_output=True, check=False)
                if compiled.returncode != 0:
                    raise RuntimeError(f"compiler defect for {case['case_id']}: {compiled.stderr[:400]!r}")
                trace = compiled.stdout
                if not trace.startswith(b"axiom-smt-native-trace\t1\n"):
                    raise RuntimeError(f"compiler trace protocol differs: {case['case_id']}")
                ops = sum(line.startswith(b"op\t") for line in trace.splitlines())
                terms = sum(line.startswith(b"term\t") for line in trace.splitlines())
                name = case["case_id"] + ".trace.gz"
                buffer = io.BytesIO()
                with gzip.GzipFile(filename="", mode="wb", fileobj=buffer, mtime=0, compresslevel=9) as target:
                    target.write(trace)
                packed = buffer.getvalue()
                (staging / name).write_bytes(packed)
                row.update({"status": "trace", "operation_count": ops, "term_count": terms,
                            "trace_file": name, "trace_bytes": len(trace), "trace_sha256": sha(trace),
                            "packed_bytes": len(packed), "packed_sha256": sha(packed)})
            else:
                if observed.returncode == 0 or not lines[-1].startswith("end\tincomplete\t"):
                    raise RuntimeError(f"malformed incomplete capture: {case['case_id']}")
                row.update({"status": "preflight-incomplete", "reason": anomaly(record),
                            "captured_checks": int(lines[-1].split("\t")[2])})
            manifest["cases"].append(row)
            print(case["case_id"], row["status"], file=sys.stderr)
        if len(manifest["cases"]) != 68:
            raise RuntimeError("manifest denominator changed")
        manifest_bytes = (json.dumps(manifest, indent=2, sort_keys=True) + "\n").encode()
        (staging / "manifest.json").write_bytes(manifest_bytes)
        args.output.mkdir(parents=True, exist_ok=True)
        if any(args.output.iterdir()):
            raise ValueError("trace output must be empty")
        for item in staging.iterdir():
            if item.name != "capture.tsv":
                item.replace(args.output / item.name)
    print(f"pinned {len(cases)} entries; manifest SHA256 {sha(manifest_bytes)}")


if __name__ == "__main__":
    main()
