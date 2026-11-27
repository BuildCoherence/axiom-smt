#!/usr/bin/env python3
import argparse
import copy
import gzip
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from unittest.mock import patch

import paired_preflight as paired
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "crates/native-consumer/tests"))
import replay_pinned_selected as synthetic

FIXTURES = Path(__file__).resolve().parents[2] / "crates/native-consumer/tests/fixtures"


def fail(action, label):
    try:
        action()
    except (ValueError, KeyError, IndexError):
        return
    raise AssertionError(f"{label} accepted")


def produce(name, cli, native, proof_mode="disabled", source=None):
    source = source or FIXTURES / f"{name}.smt2"
    original = source.read_bytes()
    capture_command = [str(cli), "--capture-cli"]
    if proof_mode == "enabled":
        capture_command.append("--proofs")
    capture = subprocess.run([*capture_command, str(source)], capture_output=True, check=True).stdout
    with tempfile.TemporaryDirectory(prefix="axiom-paired-fixture-") as directory:
        cap_file = Path(directory) / "capture.tsv"
        trace_file = Path(directory) / "trace.tsv"
        cap_file.write_bytes(subprocess.run([str(cli), "--capture-cli", str(source)],
                                            capture_output=True, check=True).stdout
                             if proof_mode == "enabled" else capture)
        trace = subprocess.run([str(native), "compile", str(source), str(cap_file)],
                               capture_output=True, check=True).stdout
        trace_file.write_bytes(trace)
        replay = subprocess.run([str(native), "replay", str(source), str(trace_file),
                                 "prepare", proof_mode], capture_output=True, check=True)
    events, queries, state = paired.capture_rows(capture, original)
    groups, checks = paired.trace_rows(trace)
    prepared = [line for line in replay.stdout.decode().splitlines() if line.startswith("prepared\t")]
    assert state == "complete" and checks == len(queries) == len(prepared)
    assert not any(line.startswith("status\t") for line in replay.stdout.decode().splitlines())
    paired.compare_source(original, events, groups)
    paired.compare_queries(original, queries, groups, prepared, proof_mode)
    return original, events, queries, groups, prepared


def mutations(original, events, queries, trace, prepared, proof_mode="disabled"):
    changed = copy.deepcopy(events)
    changed[0], changed[1] = changed[1], changed[0]
    fail(lambda: paired.compare_source(original, changed, trace), "reordered source operations")
    changed = copy.deepcopy(events)
    changed.pop(2)
    fail(lambda: paired.compare_source(original, changed, trace), "dropped source operation")
    changed = copy.deepcopy(events)
    changed[1][5] = str(int(changed[1][5]) + 1)
    fail(lambda: paired.compare_source(original, changed, trace), "definition generation transition")
    changed = copy.deepcopy(trace)
    definition = next(row for row in changed["op"] if row[2] == "define-fun")
    definition[9] = str(int(definition[9]) + 1)
    fail(lambda: paired.compare_source(original, events, changed), "unaccounted native definition generation")
    changed = copy.deepcopy(queries)
    declaration = next(row for rows in changed.values() for row in rows if row[0] == "qdecl")
    declaration[3] = "77726f6e67"
    fail(lambda: paired.compare_queries(original, changed, trace, prepared), "wrong live declaration")
    changed = copy.deepcopy(queries)
    assumption = next(row for rows in changed.values() for row in rows if row[0] == "qassume")
    assumption[4] = str(int(assumption[4]) + 1)
    fail(lambda: paired.compare_queries(original, changed, trace, prepared), "wrong ordered assumption")
    changed = copy.deepcopy(queries)
    term = next(row for rows in changed.values() for row in rows if row[0] == "qterm")
    term[3] = "bool:1"
    fail(lambda: paired.compare_queries(original, changed, trace, prepared), "wrong typed query term")
    changed = prepared.copy()
    original_mode, wrong_mode = (("Disabled", "Enabled") if proof_mode == "disabled" else
                                 ("Enabled", "Disabled"))
    changed[0] = changed[0].replace(f"\t{original_mode}", f"\t{wrong_mode}")
    fail(lambda: paired.compare_queries(original, queries, trace, changed), "wrong native proof mode")
    changed = copy.deepcopy(trace)
    redeclare = [row for row in changed["op"] if row[2] == "declare-const"][-1]
    redeclare[5] = "999"
    fail(lambda: paired.compare_source(original, events, changed), "wrong redeclaration identity")
    changed = copy.deepcopy(trace)
    duplicates = {}
    for op in changed["op"]:
        source = original[int(op[3]):int(op[4])]
        duplicates.setdefault(source, []).append(op)
    first, second = next((rows[0], rows[1]) for rows in duplicates.values() if len(rows) > 1)
    first[3:5], second[3:5] = second[3:5], first[3:5]
    fail(lambda: paired.compare_source(original, events, changed),
         "same-text top-level source spans swapped")


def duplicate_origin_mutation(cli, native):
    with tempfile.TemporaryDirectory(prefix="axiom-duplicate-origin-") as directory:
        source = Path(directory) / "duplicate.smt2"
        source.write_text("(set-logic QF_UF)\n(declare-const p Bool)\n(assert p)\n(assert p)\n(check-sat)\n")
        original, _, queries, trace, prepared = produce("duplicate", cli, native, source=source)
        changed = copy.deepcopy(trace)
        origins = [row for row in changed["origin"]
                   if changed["op"][int(row[1])][2] == "assert"]
        assert len(origins) == 2
        assert original[int(origins[0][4]):int(origins[0][5])] == original[int(origins[1][4]):int(origins[1][5])]
        origins[0][4:6], origins[1][4:6] = origins[1][4:6], origins[0][4:6]
        fail(lambda: paired.compare_queries(original, queries, changed, prepared),
             "same-text assertion origins swapped across owner operations")


def external_pin_drift():
    with tempfile.TemporaryDirectory(prefix="axiom-external-pin-drift-") as directory:
        root = Path(directory)
        inputs, traces = root / "inputs", root / "traces"
        inputs.mkdir()
        traces.mkdir()
        original = b"(check-sat)\n"
        trace = b"axiom-smt-native-trace\t1\nend\t0\t0\n"
        packed = gzip.compress(trace)
        source = inputs / "original.smt2"
        source.write_bytes(original)
        trace_path = traces / "one.trace.gz"
        trace_path.write_bytes(packed)
        case = {"case_id": "synthetic", "identity": "original.smt2", "status": "trace",
                "original_bytes": len(original), "original_sha256": paired.sha(original),
                "trace_file": trace_path.name, "packed_bytes": len(packed),
                "packed_sha256": paired.sha(packed), "trace_bytes": len(trace),
                "trace_sha256": paired.sha(trace)}
        with patch.object(paired, "MANIFEST", traces / "manifest.json"):
            paired.verify_retained(root, [], {}, [case], inputs)
            source.write_bytes(original + b"changed")
            fail(lambda: paired.verify_retained(root, [], {}, [case], inputs),
                 "external original changed before publication")
            source.write_bytes(original)
            trace_path.write_bytes(packed + b"changed")
            fail(lambda: paired.verify_retained(root, [], {}, [case], inputs),
                 "external packed trace changed before publication")


def stage_artifact_drift():
    with tempfile.TemporaryDirectory(prefix="axiom-stage-artifact-drift-") as directory:
        root = Path(directory)
        case_dir = root / "compiled-out/checkpoint-fixture"
        case_dir.mkdir(parents=True)
        result, raw, errors, artifacts = paired.capture_child(
            [sys.executable, "-c", "print('capture')"], case_dir / "capture", root)
        assert result["success"] and raw == b"capture\n" and errors == b""
        row = {"mode": "compiled-out", "case_id": "checkpoint-fixture"}
        assert paired.verify_stage(root, row, "capture", artifacts, 0) == (raw, errors)
        for label in ("stdout", "stderr", "marker"):
            path = root / artifacts[label]["path"]
            original = path.read_bytes()
            path.write_bytes(original + b"drift")
            fail(lambda: paired.verify_stage(root, row, "capture", artifacts, 0),
                 f"retained {label} changed before publication")
            path.write_bytes(original)
        changed = copy.deepcopy(artifacts)
        changed["marker"]["sha256"] = "f" * 64
        fail(lambda: paired.verify_stage(root, row, "capture", changed, 0),
             "marker hash substituted")


def selected_fixture(cli, native, mode):
    with tempfile.TemporaryDirectory(prefix="axiom-attestation-fixture-") as directory:
        root = Path(directory)
        checkpoint, manifest_bytes, bundle, bundle_path, argv = synthetic.synthetic_case(root, cli, native, mode)
        proofs = "out" if mode == "compiled-out" else "in"
        error, stdout = synthetic.invoke(checkpoint, manifest_bytes, argv, proofs)
        assert error is None, f"{mode} selected synthetic preparation failed: {error}"
        sidecar_path = root / "records/checkpoint-001.sidecar.json"
        sidecar = paired.strict_json(sidecar_path.read_bytes())
        assert stdout.count('"sidecar_sha256"') == 1
        manifest = paired.strict_json(manifest_bytes)
        case = manifest["cases"][0]
        plain = gzip.decompress((checkpoint / case["trace_file"]).read_bytes())
        original = (root / "inputs" / case["identity"]).read_bytes()
        capture = (root / "actual.capture.tsv").read_bytes()
        events, queries, state = paired.capture_rows(capture, original)
        trace, checks = paired.trace_rows(plain)
        prepared = paired.native_prepared(sidecar, case, manifest, mode, bundle, plain,
                                          paired.sha(manifest_bytes))
        assert state == "complete" and checks == len(queries) == len(prepared) == 1
        paired.compare_source(original, events, trace)
        paired.compare_queries(original, queries, trace, prepared, bundle["proof_mode"])
        fail(lambda: paired.capture_rows(capture, original + b"tamper"), "wrong original")
        fail(lambda: paired.capture_rows(
            b"".join(line for line in capture.splitlines(keepends=True)
                     if not line.startswith(b"query\t")), original), "missing query")
        if mode == "enabled":
            paired.compare_proof_captures(capture, (root / "disabled.capture.tsv").read_bytes(), original)
            fail(lambda: paired.compare_proof_captures(
                capture.replace(b"end\tcomplete", b"end\tincomplete"),
                (root / "disabled.capture.tsv").read_bytes(), original),
                "incomplete enabled capture")
            fail(lambda: paired.compare_queries(original, queries, trace, prepared, "disabled"),
                 "relabeled enabled query")
        for field, wrong in (("capture_sha256", "f" * 64),
                             ("plain_trace_sha256", "f" * 64),
                             ("native_build_receipt_sha256", "f" * 64),
                             ("cli_binary_sha256", "f" * 64),
                             ("native_binary_sha256", "f" * 64),
                             ("proof_mode", "enabled" if mode != "enabled" else "disabled")):
            altered = copy.deepcopy(bundle)
            altered[field] = wrong
            fail(lambda altered=altered: paired.native_prepared(sidecar, case, manifest, mode,
                                                                altered, plain, paired.sha(manifest_bytes)),
                 f"changed {field}")
        altered = copy.deepcopy(sidecar)
        altered["statuses"] = ["status\t0\tSat"]
        fail(lambda: paired.native_prepared(altered, case, manifest, mode, bundle, plain,
                                           paired.sha(manifest_bytes)),
             "selected preparation emitted status")
        altered = copy.deepcopy(sidecar)
        altered["capture_compile_stdout_sha256"] = "f" * 64
        fail(lambda: paired.native_prepared(altered, case, manifest, mode, bundle, plain,
                                           paired.sha(manifest_bytes)),
             "capture compiler trace drift")
        altered = copy.deepcopy(sidecar)
        altered["client_source_sha256"] = "f" * 64
        fail(lambda: paired.native_prepared(altered, case, manifest, mode, bundle, plain,
                                           paired.sha(manifest_bytes)),
             "client source drift")


def malformed_source_capture(cli_out, cli_in):
    source = FIXTURES / "malformed.smt2"
    original = source.read_bytes()
    for mode, cli, proofs in (("compiled-out", cli_out, False),
                              ("compiled-in-disabled", cli_in, False),
                              ("enabled", cli_in, True)):
        command = [str(cli), "--capture-cli"]
        if proofs:
            command.append("--proofs")
        capture = subprocess.run([*command, str(source)], capture_output=True)
        assert capture.returncode != 0, mode
        events, queries, state = paired.capture_rows(capture.stdout, original)
        assert state == "incomplete" and not queries, mode
        assert events[0][:2] == ["gap", "0"], mode
        assert bytes.fromhex(events[0][2]) == b"reader-error", mode
        assert bytes.fromhex(events[0][3]).startswith(b"unterminated-list@"), mode
        assert not any(line.startswith(b"status\t") for line in capture.stdout.splitlines()), mode


def historical_selected_classification(args):
    manifest = json.loads(paired.MANIFEST.read_bytes())
    historical, current = {}, {}
    for case in manifest["cases"]:
        if case["status"] != "preflight-incomplete":
            continue
        source = args.inputs / case["identity"]
        original = source.read_bytes()
        assert len(original) == case["original_bytes"]
        assert paired.sha(original) == case["original_sha256"]
        retained = (args.historical_captures / "compiled-out" / case["case_id"] /
                    "capture/stdout.raw").read_bytes()
        assert len(retained) == case["capture_bytes"]
        assert paired.sha(retained) == case["capture_sha256"]
        events, queries, state = paired.capture_rows(retained, original)
        assert state == "incomplete"
        historical[case["case_id"]] = paired.incomplete_category(case, events, queries)
        changed = copy.deepcopy(case)
        changed["reason"][0]["detail"] = "different@0:1"
        fail(lambda: paired.incomplete_category(changed, events, queries),
             "frozen rejection reason drift")
        for cli, native, proof_mode in ((args.cli_out, args.native_out, "disabled"),
                                        (args.cli_in, args.native_in, "disabled"),
                                        (args.cli_in, args.native_in, "enabled")):
            _, fresh_events, fresh_queries, _, _ = produce(
                case["case_id"], cli, native, proof_mode, source)
            event = fresh_events[case["reason"][0]["ordinal"]]
            assert event[2] == "accepted" and bytes.fromhex(event[3]) == b"set-info"
            assert len(fresh_queries) == case["captured_checks"]
            fail(lambda: paired.incomplete_category(case, fresh_events, fresh_queries),
                 "fresh accepted source relabeled as frozen rejection")
        current[case["case_id"]] = "matched"
    assert historical == {"checkpoint-061": "malformed"}
    assert current == {"checkpoint-061": "matched"}
    return historical, current


def receipt_mode_binding():
    args = argparse.Namespace()
    for name in ("cli_out", "cli_in", "native_out", "native_in"):
        setattr(args, name, Path(f"/tmp/{name}"))
        setattr(args, f"{name}_receipt", Path(f"/tmp/{name}.json"))
        setattr(args, f"{name}_receipt_sha256", "a" * 64)

    def receipt(_root, binary, _receipt, _digest):
        interface, proofs = binary.name.split("_")
        return {"schema": paired.build_receipt.SCHEMA, "interface": interface,
                "proofs": proofs, "certify": "out", "source": [],
                "binary": {"sha256": "b" * 64}}

    with patch.object(paired.build_receipt, "verify", side_effect=receipt):
        assert len(paired.receipt_inputs(args)) == 4
    for name in ("cli_out", "cli_in", "native_out", "native_in"):
        def substituted(root, binary, path, digest):
            record = receipt(root, binary, path, digest)
            if binary.name == name:
                record["certify"] = "in"
            return record
        with patch.object(paired.build_receipt, "verify", side_effect=substituted), \
                patch.object(paired, "capture_child") as child:
            fail(lambda: paired.receipt_inputs(args), f"{name} enabled certify substitution")
            child.assert_not_called()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--cli-out", type=Path, required=True)
    parser.add_argument("--cli-in", type=Path, required=True)
    parser.add_argument("--native-out", type=Path, required=True)
    parser.add_argument("--native-in", type=Path, required=True)
    parser.add_argument("--inputs", type=Path, required=True)
    parser.add_argument("--historical-captures", type=Path,
                        default=Path(os.environ["AXIOM_SMT_STATE"]) / "jobs/historical-captures"
                         if os.environ.get("AXIOM_SMT_STATE") else None)
    args = parser.parse_args()
    if args.historical_captures is None:
        parser.error("set AXIOM_SMT_STATE or --historical-captures")
    receipt_mode_binding()
    cases = ["sat_shape", "unsat_shape", "scopes", "let_origin", "value_shape"]
    for name in cases:
        result = produce(name, args.cli_out, args.native_out)
        if name == "scopes":
            mutations(*result)
        produce(name, args.cli_in, args.native_in)
    duplicate_origin_mutation(args.cli_out, args.native_out)
    external_pin_drift()
    stage_artifact_drift()
    produce("scopes", args.cli_in, args.native_in, "enabled")
    for mode, cli, native in (("compiled-out", args.cli_out, args.native_out),
                              ("compiled-in-disabled", args.cli_in, args.native_in),
                              ("enabled", args.cli_in, args.native_in)):
        selected_fixture(cli, native, mode)
    compiled_out = subprocess.run([str(args.cli_out), "--capture-cli", "--proofs",
                                   str(FIXTURES / "sat_shape.smt2")], capture_output=True)
    assert compiled_out.returncode != 0 and b"query\t" not in compiled_out.stdout
    disabled_capture = subprocess.run([str(args.cli_in), "--capture-cli",
                                       str(FIXTURES / "sat_shape.smt2")],
                                      capture_output=True, check=True).stdout
    enabled_capture = subprocess.run([str(args.cli_in), "--capture-cli", "--proofs",
                                      str(FIXTURES / "sat_shape.smt2")],
                                     capture_output=True, check=True).stdout
    paired.compare_proof_captures(enabled_capture, disabled_capture,
                                  (FIXTURES / "sat_shape.smt2").read_bytes())
    fail(lambda: paired.compare_proof_captures(disabled_capture, disabled_capture,
                                               (FIXTURES / "sat_shape.smt2").read_bytes()),
         "disabled capture relabeled as enabled")
    malformed_source_capture(args.cli_out, args.cli_in)
    historical_categories, current_categories = historical_selected_classification(args)
    source = FIXTURES / "nonliteral_assumption.smt2"
    with tempfile.TemporaryDirectory(prefix="axiom-unrepresentable-") as directory:
        capture = subprocess.run([str(args.cli_out), "--capture-cli", str(source)], capture_output=True, check=True).stdout
        path = Path(directory) / "capture.tsv"
        path.write_bytes(capture)
        compile_result = subprocess.run([str(args.native_out), "compile", str(source), str(path)], capture_output=True)
        assert compile_result.returncode != 0
        assert b"UNREPRESENTABLE:defined-symbol assumption" in compile_result.stderr
    huge = {"sort": [], "decl": [], "definition": [], "term": [], "origin": [], "op": [
        ["op", "0", "push", "0", "1", "-", "0", "1", "0", "1", "1000000000"],
        ["op", "1", "pop", "1", "2", "-", "1", "2", "1", "2", "1000000000"],
    ]}
    paired.compare_queries(b"()", {}, huge, [])
    print(json.dumps({"fixtures": cases, "selected_modes": list(paired.MODES),
                      "historical_incomplete_categories": historical_categories,
                      "current_selected_categories": current_categories,
                      "malformed_source_modes": list(paired.MODES), "large_push_sparse": True,
                      "nonliteral_assumption": "unrepresentable"}, sort_keys=True))


if __name__ == "__main__":
    main()
