#!/usr/bin/env python3
import argparse
import binascii
import gzip
import hashlib
import json
from pathlib import Path
import sys

from native_consumer import replay_pinned
from native_sidecar import FIELDS, PHASES, decoded
from checkpoint import build_receipt, proof_output_limit

HERE = Path(__file__).resolve().parent
CHECKPOINT = HERE / "checkpoint"
MANIFEST = CHECKPOINT / "traces-v2/manifest.json"
MODES = {
    "compiled-out": ("cli-out", "native-out", "disabled"),
    "compiled-in-disabled": ("cli-in", "native-in", "disabled"),
    "enabled": ("cli-in", "native-in", "enabled"),
}
SELECTED_FIELDS = FIELDS | {
    "build_mode", "build_receipt_sha256", "bundle_sha256",
    "capture_compile_failure_category", "child_capture_failure_category",
    "child_observed_bytes", "child_streams_complete", "cli_binary_sha256",
    "cli_build_receipt_sha256", "fixture_compile_failure_category",
}
COMPILE_FIELDS = {
    "capture_compile_returncode", "capture_compile_signal", "capture_compile_stdout_b64",
    "capture_compile_stderr_b64", "capture_compile_stdout_bytes", "capture_compile_stderr_bytes",
    "capture_compile_stdout_sha256",
}
CAPTURE_LIMIT = replay_pinned.MAX_CHILD_TRANSCRIPT_BYTES


def sha(data):
    return hashlib.sha256(data).hexdigest()


def file_sha(path):
    require(path.is_file() and not path.is_symlink(), f"missing or unsafe retained file: {path}")
    digest = hashlib.sha256()
    with path.open("rb") as source:
        for chunk in iter(lambda: source.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def retained_file(output, relative):
    require(output.is_dir() and not output.is_symlink(), "retained output root unsafe")
    parts = Path(relative).parts
    require(parts and not Path(relative).is_absolute()
            and all(part not in (".", "..") for part in parts),
            "retained artifact path unsafe")
    path = output
    for part in parts:
        path = path / part
        require(not path.is_symlink(), "retained artifact path is symlinked")
    require(path.is_file(), "retained artifact missing")
    return path


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def fields(payload, header):
    lines = payload.decode("utf-8").splitlines()
    require(lines and lines[0] == header, "record header differs")
    return [line.split("\t") for line in lines[1:]]


def capture_rows(payload, original):
    rows = fields(payload, "axiom-smt-cli-capture\t1")
    require(rows and rows[0] == ["input", original.hex()], "capture original bytes differ")
    require(rows[-1][0] == "end" and len(rows[-1]) == 3, "capture trailer missing")
    events = []
    queries = {}
    for row in rows[1:-1]:
        if row[0] in ("event", "gap"):
            require(int(row[1]) == len(events), "capture event order differs")
            events.append(row)
        elif row[0] == "query":
            require(len(row) == 7 and int(row[1]) == len(queries), "capture query order differs")
            queries[int(row[1])] = [row]
        else:
            require(row[0] in ("qsort", "qdecl", "qdef", "qassert", "qassume", "qterm")
                    and int(row[1]) in queries, "capture query member differs")
            queries[int(row[1])].append(row)
    require(int(rows[-1][2]) == len(queries), "capture query count differs")
    return events, queries, rows[-1][1]


def trace_rows(payload):
    rows = fields(payload, "axiom-smt-native-trace\t1")
    require(rows[-1][0] == "end" and len(rows[-1]) == 3, "trace trailer differs")
    groups = {key: [] for key in ("sort", "decl", "definition", "term", "op", "origin")}
    for row in rows[:-1]:
        require(row[0] in groups, "trace row kind differs")
        groups[row[0]].append(row)
    require(int(rows[-1][1]) == len(groups["op"]), "trace operation count differs")
    return groups, int(rows[-1][2])


def ids(value):
    return [] if not value else [int(part) for part in value.split(",")]


def split_check(data):
    head, assumptions = data.split(":", 1)
    parts = head.split(",")
    require(len(parts) == 4, "trace check fields differ")
    return parts, [] if not assumptions else [entry.split(":") for entry in assumptions.split(",")]


def compare_source(original, events, trace):
    operations = trace["op"]
    require(len(events) == len(operations), "source operation count differs")
    offset = 0
    previous_end = 0
    raw = native = 0
    for index, (event, op) in enumerate(zip(events, operations)):
        require(len(event) == 9 and event[:3] == ["event", str(index), "accepted"], f"source event {index} incomplete")
        require(len(op) == 11 and op[:2] == ["op", str(index)], f"source operation {index} malformed")
        kind = bytes.fromhex(event[3]).decode("utf-8")
        start, end = int(op[3]), int(op[4])
        require(kind == op[2] and previous_end <= start < end <= len(original)
                and bytes.fromhex(event[8]) == original[start:end], f"source order/origin {index} differs")
        previous_end = end
        require(event[4:7] == [op[6], op[7], op[5]], f"source generation or identity {index} differs")
        require(not event[7] and int(op[6]) == raw and int(op[8]) == native,
                f"source generation continuity {index} differs")
        raw_after, native_after = int(op[7]), int(op[9])
        raw_delta, native_delta = raw_after - raw, native_after - native
        expected_delta = (int(op[10]) > 0 if kind in ("push", "pop") else
                          kind in ("declare-sort", "declare-const", "declare-fun", "define-fun",
                                   "assert", "reset", "reset-assertions", "check-sat", "check-sat-assuming"))
        require(raw_delta == int(expected_delta), f"source transition {index} invalid")
        if kind == "define-fun":
            require(native_delta == 0, f"definition transition {index} differs")
            offset += 1
        else:
            require(raw_delta == native_delta, f"semantic transition {index} differs")
        require(raw_after - native_after == offset, f"unaccounted definition transition {index}")
        raw, native = raw_after, native_after


def origin_source(original, origin, owner):
    start, end = int(origin[4]), int(origin[5])
    owner_start, owner_end = int(owner[3]), int(owner[4])
    require(owner_start <= start < end <= owner_end, "source origin escapes owning operation")
    return original[start:end].hex()


def compare_queries(original, queries, trace, prepared, proof_mode="disabled"):
    require(proof_mode in ("disabled", "enabled"), "unknown proof mode")
    sorts = {int(row[1]): row for row in trace["sort"]}
    declarations = {int(row[1]): row for row in trace["decl"]}
    definitions = {int(row[1]): row for row in trace["definition"]}
    terms = {int(row[1]): row for row in trace["term"]}
    origins = {(int(row[1]), int(row[2])): row for row in trace["origin"]}
    require(len(terms) == len(trace["term"]), "trace term identity duplicate")
    require(len(queries) == len(prepared), "native prepared count differs")
    live_sorts = []
    live_decls = []
    live_defs = []
    live_asserts = []
    scopes = [(0, [])]
    scope_depth = 0
    check = 0
    raw_epoch = native_epoch = 0
    for index, op in enumerate(trace["op"]):
        kind, source_id, data = op[2], op[5], op[10]
        if kind in ("declare-sort", "declare-const", "declare-fun", "define-fun", "assert",
                    "reset", "reset-assertions") or kind in ("push", "pop") and int(data) > 0:
            raw_epoch = int(op[7])
            if kind != "define-fun":
                native_epoch = int(op[9])
        if kind in ("declare-sort", "declare-const", "declare-fun", "define-fun", "assert"):
            category = {"declare-sort": "sort", "declare-const": "decl", "declare-fun": "decl",
                        "define-fun": "def", "assert": "assert"}[kind]
            collection = {"sort": live_sorts, "decl": live_decls, "def": live_defs, "assert": live_asserts}[category]
            collection.append((int(source_id), op))
            if scopes[-1][0] != scope_depth:
                scopes.append((scope_depth, []))
            scopes[-1][1].append((category, int(source_id)))
        elif kind == "push":
            scope_depth += int(data)
            require(scope_depth <= 2**64 - 1, "scope depth overflow")
        elif kind == "pop":
            count = int(data)
            require(count <= scope_depth, "trace pop underflow")
            scope_depth -= count
            while scopes[-1][0] > scope_depth:
                _, members = scopes.pop()
                for category, identity in members:
                    collection = {"sort": live_sorts, "decl": live_decls,
                                  "def": live_defs, "assert": live_asserts}[category]
                    collection[:] = [entry for entry in collection if entry[0] != identity]
        elif kind in ("reset", "reset-assertions"):
            scopes = [(0, [])]
            scope_depth = 0
            live_sorts, live_decls, live_defs, live_asserts = [], [], [], []
        if kind not in ("check-sat", "check-sat-assuming"):
            continue
        require(check in queries and check < len(prepared), f"check {check} missing")
        q = queries[check]
        header, assumptions = split_check(data)
        require(header[0] == str(check) and source_id == str(check), f"check {check} identity differs")
        require(int(header[1]) == raw_epoch and int(header[2]) == native_epoch,
                f"check {check} semantic mutation epoch differs")
        expected_header = ["query", str(check), str(index), op[7], header[1], header[3],
                           "1" if proof_mode == "enabled" else "0"]
        require(q[0] == expected_header, f"CLI query {check} generation/epoch/limit differs")
        require(int(header[1]) >= int(header[2]) and int(op[6]) >= int(op[8]),
                f"check {check} mutation epoch invalid")
        expected = [expected_header]
        for identity, _ in live_sorts:
            expected.append(["qsort", str(check), str(identity), sorts[identity][2]])
        for identity, _ in live_decls:
            row = declarations[identity]
            expected.append(["qdecl", str(check), str(identity), *row[2:]])
        for identity, _ in live_defs:
            row = definitions[identity]
            start, end = int(row[5]), int(row[6])
            expected.append(["qdef", str(check), str(identity), *row[2:5], original[start:end].hex()])
        local = {}
        local_terms = []
        def visit(root):
            pending = [(root, False)]
            while pending:
                term_id, ready = pending.pop()
                if term_id in local:
                    continue
                term = terms[term_id]
                children = ids(term[4])
                if not ready:
                    pending.append((term_id, True))
                    pending.extend((child, False) for child in reversed(children) if child not in local)
                    continue
                require(all(child in local for child in children), "trace term order/cycle differs")
                local[term_id] = len(local_terms)
                local_terms.append(["qterm", str(check), str(local[term_id]), term[2], term[3],
                                    ",".join(str(local[child]) for child in children)])
            return local[root]
        for identity, assertion_op in live_asserts:
            root, name, expansions = assertion_op[10].split(",", 2)
            origin = origins.get((int(assertion_op[1]), 0))
            require(origin is not None and int(origin[3]) == int(root), f"assertion origin {identity} differs")
            require([int(entry.split("@", 1)[0]) for entry in origin[6].split(",") if entry] == ids(expansions),
                    f"assertion expansion origin {identity} differs")
            source = origin_source(original, origin, assertion_op)
            expected.append(["qassert", str(check), str(identity), name, str(visit(int(root))),
                             source, expansions])
        for ordinal, item in enumerate(assumptions):
            require(len(item) == 3, f"assumption {check}:{ordinal} malformed")
            root, negated, expansions = item
            origin = origins.get((index, ordinal))
            require(origin is not None and int(origin[3]) == int(root), f"assumption origin {check}:{ordinal} differs")
            require([int(entry.split("@", 1)[0]) for entry in origin[6].split(",") if entry]
                    == ([] if not expansions else [int(entry) for entry in expansions.split("+")]),
                    f"assumption expansion origin {check}:{ordinal} differs")
            source = origin_source(original, origin, op)
            expected.append(["qassume", str(check), str(ordinal), negated,
                             str(visit(int(root))), source, expansions.replace("+", ",")])
        expected += local_terms
        require(q == expected, f"CLI normalized PreparedCheck query {check} differs")
        native_row = prepared[check].split("\t")
        expected_native = ["prepared", str(check), op[9], header[2],
                           ",".join(str(identity) for identity, _ in live_sorts),
                           ",".join(str(identity) for identity, _ in live_decls),
                           ",".join(f"{identity}:{root}:{name}" for identity, assertion_op in live_asserts
                                     for root, name, _ in [assertion_op[10].split(",", 2)]),
                           "",
                           header[3], proof_mode.capitalize()]
        native_assumptions = []
        for root, negated, _ in assumptions:
            term = terms[int(root)]
            atom = int(term[4]) if term[2] == "not" else int(root)
            native_assumptions.append(f"{root}:{atom}:{negated}")
        expected_native[7] = ",".join(native_assumptions)
        require(native_row == expected_native, f"native PreparedCheck {check} differs")
        check += 1
    require(check == len(queries), "unmatched CLI query")


def strict_json(payload):
    def pairs(items):
        out = {}
        for key, value in items:
            require(key not in out, "duplicate JSON key")
            out[key] = value
        return out
    return json.loads(payload, object_pairs_hook=pairs,
                      parse_constant=lambda value: (_ for _ in ()).throw(ValueError(f"nonfinite JSON {value}")))


def native_prepared(sidecar, case, manifest, mode, bundle, plain, manifest_sha256=None):
    require(type(sidecar) is dict and set(sidecar) == SELECTED_FIELDS | COMPILE_FIELDS,
            "native selected sidecar fields differ")
    manifest_sha256 = manifest_sha256 or sha(MANIFEST.read_bytes())
    require(bundle["schema"] == replay_pinned.SELECTED_BUNDLE_SCHEMA
            and bundle["case_id"] == case["case_id"] and bundle["identity"] == case["identity"]
            and bundle["selection_sha256"] == manifest["selection_sha256"]
            and bundle["manifest_sha256"] == manifest_sha256
            and bundle["original_sha256"] == case["original_sha256"]
            and bundle["packed_trace_sha256"] == case["packed_sha256"]
            and bundle["plain_trace_sha256"] == case["trace_sha256"] == sha(plain)
            and bundle["build_mode"] == mode and bundle["proof_mode"] == MODES[mode][2],
            "native selected bundle case, trace, or mode differs")
    require(sidecar["schema"] == "axiom-smt-native-replay-sidecar-v3"
            and sidecar["source_kind"] == "selected" and sidecar["case_id"] == case["case_id"]
            and sidecar["identity"] == case["identity"] and sidecar["mode"] == "prepare"
            and sidecar["proof_mode"] == bundle["proof_mode"] and sidecar["build_mode"] == mode
            and sidecar["outcome"] == "prepared", "native selected sidecar identity/outcome differs")
    expected = {
        "manifest_sha256": bundle["manifest_sha256"],
        "selection_sha256": manifest["selection_sha256"],
        "original_sha256": case["original_sha256"],
        "packed_trace_sha256": case["packed_sha256"],
        "plain_trace_sha256": case["trace_sha256"],
        "capture_sha256": bundle["capture_sha256"],
        "disabled_capture_sha256": bundle["disabled_capture_sha256"],
        "capture_normalization": "query-proof-mode-0-to-1" if mode == "enabled" else "none",
        "build_receipt_sha256": bundle["native_build_receipt_sha256"],
        "cli_binary_sha256": bundle["cli_binary_sha256"],
        "cli_build_receipt_sha256": bundle["cli_build_receipt_sha256"],
        "client_source_sha256": replay_pinned.source_hash(),
        "binary_sha256": bundle["native_binary_sha256"],
    }
    require(all(sidecar.get(key) == value for key, value in expected.items()),
            "native selected sidecar input/build pin differs")
    require(sidecar["child_returncode"] == 0 and sidecar["child_signal"] is None
            and sidecar["child_capture_failure_category"] is None
            and sidecar["child_streams_complete"] is True
            and type(sidecar["child_observed_bytes"]) is int
            and sidecar["statuses"] == [] and len(sidecar["prepared"]) == 1,
            "native preparation emitted a status or failed")
    require(all(type(sidecar[phase]) is int and sidecar[phase] >= 0 for phase in PHASES),
            "native preparation phase unavailable")
    require(all(sidecar[field] is None for field in (
        "fixture_compile_returncode", "fixture_compile_signal", "fixture_compile_failure_category",
        "fixture_compile_stdout_b64", "fixture_compile_stderr_b64",
        "fixture_compile_stdout_bytes", "fixture_compile_stderr_bytes", "fixture_compile_stdout_sha256")),
        "selected sidecar carries fixture fields")
    require(sidecar["capture_compile_returncode"] == 0 and sidecar["capture_compile_signal"] is None
            and sidecar["capture_compile_failure_category"] is None
            and decoded(sidecar, "capture_compile_stdout") == plain
            and decoded(sidecar, "capture_compile_stderr") == b""
            and sidecar["capture_compile_stdout_sha256"] == sha(plain),
            "native same-mode capture compilation differs from pinned trace")
    raw = decoded(sidecar, "child_stdout")
    stderr = decoded(sidecar, "child_stderr")
    require(sidecar["child_observed_bytes"] == len(raw) + len(stderr),
            "native raw child byte accounting differs")
    require(raw == ("axiom-smt-native-replay\t1\n" + sidecar["prepared"][0] + "\nend\t1\n").encode(),
            "native raw preparation differs")
    phase = stderr.decode("utf-8").splitlines()
    require(len(phase) == 1 and phase[0].startswith("phase\t"), "native raw preparation phase differs")
    parts = phase[0].split("\t")
    require(len(parts) == 5 and all(part.isdecimal() for part in parts[1:]), "native raw phase malformed")
    require([int(part) for part in parts[2:]] == [sidecar["typed_construction_ns"],
            sidecar["check_artifacts_ns"], sidecar["output_ns"]]
            and sidecar["trace_setup_ns"] >= int(parts[1]), "native raw phase values differ")
    return sidecar["prepared"]


def receipt_inputs(args):
    records = {}
    for name in ("cli-out", "cli-in", "native-out", "native-in"):
        field = name.replace("-", "_")
        binary = getattr(args, field)
        receipt = getattr(args, f"{field}_receipt")
        digest = getattr(args, f"{field}_receipt_sha256")
        require(binary.is_absolute() and receipt.is_absolute(), f"{name} paths must be absolute")
        record = build_receipt.verify(HERE.parents[1], binary, receipt, digest)
        interface, proofs = name.split("-")
        require(record["interface"] == interface and record["proofs"] == proofs
                and record["certify"] == "out",
                f"{name} build receipt mode differs")
        records[name] = {"binary": binary, "receipt": receipt, "receipt_sha256": digest,
                         "binary_sha256": record["binary"]["sha256"], "source": record["source"]}
    require(all(records[name]["source"] == records["cli-out"]["source"] for name in records),
            "build receipts have different source closures")
    return records


def capture_child(argv, directory, output):
    directory.mkdir()
    stdout, stderr, marker = (directory / name for name in ("stdout.raw", "stderr.raw", "result.json"))
    result = proof_output_limit.run(argv, stdout, stderr, marker, CAPTURE_LIMIT)
    raw, errors = stdout.read_bytes(), stderr.read_bytes()
    marker_bytes = marker.read_bytes()
    require(result["stdout"] == {"bytes": len(raw), "sha256": sha(raw)}
            and result["stderr"] == {"bytes": len(errors), "sha256": sha(errors)}
            and strict_json(marker_bytes) == result
            and result["streams_complete"] and result["failure_category"] in (None, "child_exit"),
            "capture child transcript incomplete")
    artifacts = {}
    for label, path, payload in (("stdout", stdout, raw), ("stderr", stderr, errors),
                                 ("marker", marker, marker_bytes)):
        artifacts[label] = {"path": path.relative_to(output).as_posix(),
                            "bytes": len(payload), "sha256": sha(payload)}
    return result, raw, errors, artifacts


def compare_proof_captures(enabled, disabled, original):
    _, enabled_queries, enabled_state = capture_rows(enabled, original)
    _, disabled_queries, disabled_state = capture_rows(disabled, original)
    require(enabled_state == disabled_state and enabled_queries.keys() == disabled_queries.keys(),
            "enabled CLI capture query identity differs")
    expected = disabled.splitlines(keepends=True)
    for index, line in enumerate(expected):
        if not line.startswith(b"query\t"):
            continue
        fields = line.removesuffix(b"\n").split(b"\t")
        require(len(fields) == 7 and fields[-1] == b"0" and line.endswith(b"\n"),
                "disabled CLI query proof bit differs")
        expected[index] = line[:-2] + b"1\n"
    require(enabled == b"".join(expected), "enabled CLI capture differs beyond query proof bits")


def incomplete_category(case, events, queries):
    reasons = case["reason"]
    require(type(reasons) is list and len(reasons) == 1
            and len(queries) == case["captured_checks"],
            "incomplete selected case reason/check count differs")
    reason = reasons[0]
    require(type(reason) is dict and set(reason) == {"ordinal", "kind", "command", "detail"},
            "incomplete selected reason fields differ")
    ordinal = reason["ordinal"]
    require(type(ordinal) is int and 0 <= ordinal < len(events),
            "incomplete selected reason ordinal differs")
    event = events[ordinal]
    require(len(event) == 9 and event[0:3] == ["event", str(ordinal), reason["kind"]]
            and bytes.fromhex(event[3]).decode("utf-8") == reason["command"]
            and bytes.fromhex(event[7]).decode("utf-8") == reason["detail"]
            and reason["kind"] == "rejected", "incomplete selected CLI rejection differs")
    detail = reason["detail"]
    if detail.startswith("depth-exceeded@"):
        return "unsupported"
    if detail.startswith("invalid-value@"):
        return "malformed"
    raise ValueError(f"unclassified selected rejection: {detail}")


def make_bundle(case, manifest, mode, capture, disabled, receipts):
    cli_name, native_name, proof_mode = MODES[mode]
    return {
        "schema": replay_pinned.SELECTED_BUNDLE_SCHEMA,
        "case_id": case["case_id"], "identity": case["identity"],
        "selection_sha256": manifest["selection_sha256"],
        "manifest_sha256": sha(MANIFEST.read_bytes()),
        "original_sha256": case["original_sha256"],
        "plain_trace_sha256": case["trace_sha256"],
        "packed_trace_sha256": case["packed_sha256"],
        "capture_sha256": sha(capture), "disabled_capture_sha256": sha(disabled),
        "proof_mode": proof_mode, "build_mode": mode,
        "native_binary_sha256": receipts[native_name]["binary_sha256"],
        "native_build_receipt_sha256": receipts[native_name]["receipt_sha256"],
        "cli_binary_sha256": receipts[cli_name]["binary_sha256"],
        "cli_build_receipt_sha256": receipts[cli_name]["receipt_sha256"],
    }


def prepare_case(args, case, mode, mode_dir, case_dir, bundle_path, receipts,
                 capture_path, disabled_path):
    _, native_name, proof_mode = MODES[mode]
    native = receipts[native_name]
    command = [sys.executable, str(HERE / "native_consumer/replay_pinned.py"),
               "--inputs", str(args.inputs), "--binary", str(native["binary"]),
               "--output", str(mode_dir / "native"), "--case", case["case_id"],
               "--mode", "prepare", "--proof-mode", proof_mode,
               "--capture", str(capture_path), "--bundle", str(bundle_path),
               "--bundle-sha256", sha(bundle_path.read_bytes()),
               "--build-receipt", str(native["receipt"]),
               "--build-receipt-sha256", native["receipt_sha256"]]
    if mode == "enabled":
        command += ["--disabled-capture", str(disabled_path)]
    result, raw, errors, artifacts = capture_child(command, case_dir / "prepare", args.output)
    require(result["success"] and not errors, "native selected preparation failed")
    lines = raw.splitlines()
    require(len(lines) == 2, "native selected acknowledgment/inventory count differs")
    ack, summary = (strict_json(line) for line in lines)
    sidecar_path = mode_dir / "native" / f"{case['case_id']}.sidecar.json"
    sidecar_bytes = sidecar_path.read_bytes()
    require(ack == {"schema": "axiom-smt-native-replay-ack-v1", "case_id": case["case_id"],
                    "sidecar_sha256": sha(sidecar_bytes)}
            and summary == {"schema": "axiom-smt-native-replay-inventory-v1",
                            "cases": 1, "prepared": 1, "preflight_incomplete": 0},
            "native selected durable acknowledgment differs")
    sidecar = strict_json(sidecar_bytes)
    require(sidecar["bundle_sha256"] == sha(bundle_path.read_bytes()),
            "native selected sidecar bundle pin differs")
    return sidecar, sha(sidecar_bytes), artifacts


def verify_stage(output, row, stage, artifacts, expected_returncode):
    require(type(artifacts) is dict and set(artifacts) == {"stdout", "stderr", "marker"},
            "retained stage artifact inventory differs")
    payloads = {}
    for label, filename in (("stdout", "stdout.raw"), ("stderr", "stderr.raw"),
                            ("marker", "result.json")):
        item = artifacts[label]
        expected_path = f"{row['mode']}/{row['case_id']}/{stage}/{filename}"
        require(type(item) is dict and set(item) == {"path", "bytes", "sha256"}
                and item["path"] == expected_path, "retained stage artifact path differs")
        path = retained_file(output, expected_path)
        payload = path.read_bytes()
        require(type(item["bytes"]) is int
                and len(payload) == item["bytes"] and sha(payload) == item["sha256"],
                f"retained {stage} {label} differs")
        payloads[label] = payload
    marker = strict_json(payloads["marker"])
    require(type(marker) is dict and set(marker) == {
        "schema", "success", "failure_category", "interrupt_signal", "cap_bytes",
        "observed_bytes", "retained_bytes", "streams_complete", "child_pid",
        "child_returncode", "child_signal", "stdout", "stderr",
    }, "retained stage marker fields differ")
    require(marker["schema"] == "proof-output-limit/v1" and marker["cap_bytes"] == CAPTURE_LIMIT
            and type(marker["child_pid"]) is int and marker["child_pid"] > 0
            and marker["child_returncode"] == expected_returncode
            and marker["child_signal"] is None and marker["interrupt_signal"] is None
            and marker["streams_complete"] is True
            and marker["success"] is (expected_returncode == 0)
            and marker["failure_category"] == (None if expected_returncode == 0 else "child_exit")
            and marker["observed_bytes"] == marker["retained_bytes"]
            == len(payloads["stdout"]) + len(payloads["stderr"]),
            "retained stage marker outcome/accounting differs")
    for label in ("stdout", "stderr"):
        require(marker[label] == {"bytes": len(payloads[label]), "sha256": sha(payloads[label])},
                f"retained stage marker {label} differs")
    return payloads["stdout"], payloads["stderr"]


def verify_retained(output, inventory, receipts, cases, inputs):
    for name, record in receipts.items():
        require(file_sha(record["binary"]) == record["binary_sha256"]
                and file_sha(record["receipt"]) == record["receipt_sha256"],
                f"{name} build artifacts changed during attestation")
    for case in cases:
        source = inputs / case["identity"]
        require(replay_pinned.safe_identity(case["identity"])
                and source.resolve().is_relative_to(inputs.resolve()),
                f"{case['case_id']} original escaped selected input directory")
        replay_pinned.read_pin(source, case["original_bytes"], case["original_sha256"], "original")
        if case["status"] == "trace":
            packed = replay_pinned.read_pin(MANIFEST.parent / case["trace_file"],
                                             case["packed_bytes"], case["packed_sha256"], "trace")
            plain = gzip.decompress(packed)
            require(len(plain) == case["trace_bytes"] and sha(plain) == case["trace_sha256"],
                    f"{case['case_id']} plain trace changed during attestation")
    for row in inventory:
        capture, errors = verify_stage(output, row, "capture", row["capture_artifacts"],
                                       row["cli_returncode"])
        require(row["capture_file"] == row["capture_artifacts"]["stdout"]["path"]
                and sha(capture) == row["capture_sha256"]
                and len(capture) == row["capture_bytes"]
                and sha(errors) == row["cli_stderr_sha256"],
                f"{row['case_id']} {row['mode']} retained capture differs")
        if row["category"] == "matched":
            require(file_sha(retained_file(output, row["bundle_file"])) == row["bundle_sha256"]
                    and file_sha(retained_file(output, row["sidecar_file"])) == row["sidecar_sha256"],
                    f"{row['case_id']} {row['mode']} retained preparation differs")
            stdout, stderr = verify_stage(output, row, "prepare", row["prepare_artifacts"], 0)
            lines = stdout.splitlines()
            require(not stderr and len(lines) == 2,
                    f"{row['case_id']} {row['mode']} retained preparation transcript differs")
            ack, summary = (strict_json(line) for line in lines)
            require(ack == {"schema": "axiom-smt-native-replay-ack-v1",
                            "case_id": row["case_id"], "sidecar_sha256": row["sidecar_sha256"]}
                    and summary == {"schema": "axiom-smt-native-replay-inventory-v1",
                                    "cases": 1, "prepared": 1, "preflight_incomplete": 0},
                    f"{row['case_id']} {row['mode']} retained acknowledgment differs")
        else:
            require(row["prepared"] == [] and row["bundle_file"] is None
                    and row["sidecar_file"] is None and row["prepare_artifacts"] is None,
                    f"{row['case_id']} {row['mode']} fabricated a native snapshot")


def run(args):
    manifest_bytes = MANIFEST.read_bytes()
    require(sha(manifest_bytes) == replay_pinned.MANIFEST_SHA256, "closed trace manifest differs")
    manifest = strict_json(manifest_bytes)
    selection_bytes = (CHECKPOINT / "selection.json").read_bytes()
    require(sha(selection_bytes) == manifest["selection_sha256"], "selection hash differs")
    selection = strict_json(selection_bytes)
    cases = manifest["cases"]
    by_case = {row["case_id"]: row for row in selection["cases"]}
    require(len(cases) == len(by_case) == 68
            and [row["case_id"] for row in cases] == [row["case_id"] for row in selection["cases"]],
            "selection denominator/order differs")
    require(args.inputs.is_absolute() and args.inputs.is_dir() and not args.inputs.is_symlink(),
            "inputs must be an absolute real directory")
    require(args.output.is_absolute() and not args.output.exists(), "output must be new absolute directory")
    receipts = receipt_inputs(args)
    args.output.mkdir(parents=True)
    for mode in MODES:
        (args.output / mode / "native").mkdir(parents=True)
    inventory = []
    for case in cases:
        case_id = case["case_id"]
        captures = {}
        capture_paths = {}
        for mode, (cli_name, native_name, proof_mode) in MODES.items():
            mode_dir = args.output / mode
            case_dir = mode_dir / case_id
            case_dir.mkdir()
            outcome = {"case_id": case_id, "identity": case["identity"], "mode": mode,
                       "category": "implementation-error", "original_sha256": case["original_sha256"],
                       "cli_binary_sha256": receipts[cli_name]["binary_sha256"],
                       "cli_build_receipt_sha256": receipts[cli_name]["receipt_sha256"],
                       "native_binary_sha256": receipts[native_name]["binary_sha256"],
                       "native_build_receipt_sha256": receipts[native_name]["receipt_sha256"],
                       "bundle_sha256": None, "sidecar_sha256": None, "prepared": [],
                       "capture_file": f"{mode}/{case_id}/capture/stdout.raw",
                       "bundle_file": None, "sidecar_file": None,
                       "capture_artifacts": None, "prepare_artifacts": None}
            try:
                require(case["identity"] == by_case[case_id]["identity"]
                        and case["original_sha256"] == by_case[case_id]["sha256"]
                        and case["original_bytes"] == by_case[case_id]["bytes"]
                        and replay_pinned.safe_identity(case["identity"]),
                        "selection identity/hash/length differs")
                source = args.inputs / case["identity"]
                require(source.resolve().is_relative_to(args.inputs.resolve()),
                        "selected original escapes input directory")
                original = replay_pinned.read_pin(source, case["original_bytes"], case["original_sha256"], "original")
                command = [str(receipts[cli_name]["binary"]), "--capture-cli"]
                if proof_mode == "enabled":
                    command.append("--proofs")
                command.append(str(source))
                result, capture, errors, artifacts = capture_child(command, case_dir / "capture",
                                                                    args.output)
                capture_path = case_dir / "capture" / "stdout.raw"
                captures[mode], capture_paths[mode] = capture, capture_path
                events, queries, state = capture_rows(capture, original)
                outcome.update({"cli_returncode": result["child_returncode"],
                                "capture_sha256": sha(capture), "capture_bytes": len(capture),
                                "capture_state": state, "source_events": len(events),
                                "cli_queries": len(queries), "cli_stderr_sha256": sha(errors),
                                "capture_artifacts": artifacts})
                if mode != "enabled":
                    require(len(capture) == case["capture_bytes"] and sha(capture) == case["capture_sha256"],
                            "fresh disabled CLI capture differs from frozen capture")
                else:
                    require("compiled-in-disabled" in captures, "enabled disabled companion missing")
                    compare_proof_captures(capture, captures["compiled-in-disabled"], original)
                if case["status"] == "preflight-incomplete":
                    require(result["child_returncode"] != 0 and state == "incomplete"
                            and case["reason"],
                            "incomplete case accounting differs")
                    outcome["category"] = incomplete_category(case, events, queries)
                    outcome["reason"] = case["reason"]
                    outcome["no_snapshot"] = True
                else:
                    require(case["status"] == "trace" and result["success"] and not errors
                            and state == "complete", "trace case CLI capture incomplete")
                    packed = replay_pinned.read_pin(MANIFEST.parent / case["trace_file"],
                                                     case["packed_bytes"], case["packed_sha256"], "trace")
                    plain = gzip.decompress(packed)
                    require(len(plain) == case["trace_bytes"] and sha(plain) == case["trace_sha256"],
                            "plain trace differs")
                    trace, checks = trace_rows(plain)
                    require(len(trace["op"]) == case["operation_count"] and checks == len(queries),
                            "trace operation/check count differs")
                    compare_source(original, events, trace)
                    disabled = captures["compiled-in-disabled"] if mode == "enabled" else capture
                    bundle = make_bundle(case, manifest, mode, capture, disabled, receipts)
                    bundle_path = case_dir / "bundle.json"
                    bundle_hash = replay_pinned.write_record(bundle_path, bundle)
                    sidecar, sidecar_hash, prep_artifacts = prepare_case(
                        args, case, mode, mode_dir, case_dir, bundle_path, receipts, capture_path,
                        capture_paths["compiled-in-disabled"] if mode == "enabled" else None)
                    prepared = native_prepared(sidecar, case, manifest, mode, bundle, plain)
                    compare_queries(original, queries, trace, prepared, proof_mode)
                    outcome.update({"category": "matched", "checks": checks,
                                    "operations": len(trace["op"]), "trace_sha256": sha(plain),
                                    "prepared": prepared, "bundle_sha256": bundle_hash,
                                    "sidecar_sha256": sidecar_hash,
                                    "bundle_file": f"{mode}/{case_id}/bundle.json",
                                    "sidecar_file": f"{mode}/native/{case_id}.sidecar.json",
                                    "prepare_artifacts": prep_artifacts})
            except (OSError, ValueError, RuntimeError, KeyError, IndexError, UnicodeError,
                    binascii.Error) as error:
                outcome["error"] = str(error)
            inventory.append(outcome)
            replay_pinned.write_record(args.output / "inventory.json", {
                "schema": "axiom-smt-selected-attestation-v1", "complete": False,
                "selection_sha256": manifest["selection_sha256"],
                "manifest_sha256": sha(manifest_bytes), "rows": inventory})
    counts = {category: sum(row["category"] == category for row in inventory)
              for category in ("matched", "unsupported", "stopped/no-snapshot", "malformed", "implementation-error")}
    complete = counts == {"matched": 201, "unsupported": 0, "stopped/no-snapshot": 0,
                          "malformed": 3, "implementation-error": 0}
    if complete:
        verify_retained(args.output, inventory, receipts, cases, args.inputs)
    require(build_receipt.source_inventory(HERE.parents[1]) == receipts["cli-out"]["source"],
            "source closure changed during selected attestation")
    require(sha(MANIFEST.read_bytes()) == sha(manifest_bytes)
            and sha((CHECKPOINT / "selection.json").read_bytes()) == sha(selection_bytes),
            "frozen manifest or selection changed during selected attestation")
    attestation = {"schema": "axiom-smt-selected-attestation-v1", "complete": complete,
                   "selection_sha256": manifest["selection_sha256"],
                   "manifest_sha256": sha(manifest_bytes), "counts": counts, "rows": inventory}
    attestation_sha = replay_pinned.write_record(args.output / "inventory.json", attestation)
    print(json.dumps({"schema": attestation["schema"], "counts": counts,
                      "attestation_sha256": attestation_sha, "output": str(args.output)}, sort_keys=True))
    require(complete, "selected 68 x 3 attestation incomplete; retained inventory")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--inputs", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    for name in ("cli-out", "cli-in", "native-out", "native-in"):
        parser.add_argument(f"--{name}", type=Path, required=True)
        parser.add_argument(f"--{name}-receipt", type=Path, required=True)
        parser.add_argument(f"--{name}-receipt-sha256", required=True)
    run(parser.parse_args())


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError) as error:
        print(f"axiom-paired-preflight: {error}", file=sys.stderr)
        sys.exit(1)
