#!/usr/bin/env python3
"""Inventory every SMT-LIB 2025 release member on independent admission axes without solving."""

import argparse
from collections import Counter, defaultdict
from datetime import datetime, timezone
import gzip
import hashlib
import json
from multiprocessing import Pool
import os
from pathlib import Path
import resource
import signal
import subprocess
import sys
import tarfile
import tempfile
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

from full_corpus import model_validation  # noqa: E402
from admission_source import (  # noqa: E402
    axis, command_profile, declared_value, scan_source, source_validity, validate_source)
import materialize_2026_selection as selection  # noqa: E402
import paired_preflight  # noqa: E402

SCHEMA = "axiom-all-logic-admission-v1"
PROFILE = HERE / "fixtures" / "division-gate" / "admission-profile.json"
CODE = (Path(__file__).resolve(), HERE / "admission_source.py")
METADATA = "benchmarks-2026.json.gz"
COLLECTIONS = ("non-incremental", "incremental")
STATUS_LINES = (b"sat", b"unsat", b"unknown")
CANDIDATE_LIMITS = ("unsupported", "depth-exceeded@")
READER_GAPS = ("reader-error", "reader-feed", "reader-state")


def sha(payload):
    return hashlib.sha256(payload).hexdigest()


def now():
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def write_new(path, payload):
    with path.open("xb") as output:
        output.write(payload)
        output.flush()
        os.fsync(output.fileno())
    return sha(payload)


def append_event(path, event):
    with path.open("ab") as output:
        output.write(selection.canonical_json(event) + b"\n")
        output.flush()
        os.fsync(output.fileno())


def capture_limits(budgets):
    def apply():
        os.setsid()
        resource.setrlimit(resource.RLIMIT_FSIZE, (budgets["capture_output_bytes"],) * 2)
        resource.setrlimit(resource.RLIMIT_AS, (budgets["capture_memory_bytes"],) * 2)
        resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    return apply


def run_capture(binary, data, budgets, scratch):
    """Prepare one input with --capture-cli; the candidate never receives a solving invocation."""
    with tempfile.TemporaryFile(dir=scratch) as out, tempfile.TemporaryFile(dir=scratch) as err:
        started = time.monotonic()
        process = subprocess.Popen([str(binary), "--capture-cli"], stdin=subprocess.PIPE, stdout=out,
                                   stderr=err, preexec_fn=capture_limits(budgets))
        timed_out = False
        try:
            process.communicate(data, timeout=budgets["capture_seconds"])
        except subprocess.TimeoutExpired:
            timed_out = True
            os.killpg(process.pid, signal.SIGKILL)
            process.wait()
        except BrokenPipeError:
            process.wait()
        seconds = round(time.monotonic() - started, 3)
        out.seek(0)
        err.seek(0)
        return {"exit": process.returncode, "timed_out": timed_out, "seconds": seconds,
                "stdout": out.read(), "stderr": err.read()}


def text_field(value):
    return "" if value == "-" else bytes.fromhex(value).decode("utf-8", "replace")


def classify_capture(run, data, budgets):
    """Map one capture transcript to (capability, execution, fault, checks)."""
    stdout, code = run["stdout"], run["exit"]
    fault = f"stderr {len(run['stderr'])} bytes" if run["stderr"] else None
    if any(line.strip() in STATUS_LINES for line in stdout.splitlines()):
        return (axis("unadjudicated", "preparation result unusable"),
                axis("harness", "status line emitted during no-solve preparation"), fault, 0)
    if run["timed_out"]:
        return (axis("unadjudicated", "preparation unfinished"),
                axis("resource", f"preparation exceeded {budgets['capture_seconds']} s"), fault, 0)
    if code == -signal.SIGXFSZ:
        return (axis("unadjudicated", "preparation unfinished"),
                axis("resource", f"capture output exceeded {budgets['capture_output_bytes']} bytes"), fault, 0)
    if code is not None and code < 0:
        if b"memory allocation" in run["stderr"]:
            return (axis("unadjudicated", "preparation unfinished"),
                    axis("resource", f"memory limit {budgets['capture_memory_bytes']} bytes"), fault, 0)
        return (axis("unadjudicated", f"candidate ended by signal {-code}"), axis("complete"),
                f"signal {-code}", 0)
    if not stdout and code != 0:
        return (axis("unadjudicated", f"candidate exited {code} without a capture record"), axis("complete"),
                f"exit {code}", 0)
    try:
        events, queries, state = paired_preflight.capture_rows(stdout, data)
    except (ValueError, UnicodeDecodeError, IndexError) as error:
        return (axis("unadjudicated", "preparation result unusable"),
                axis("harness", f"unreadable capture record: {error}"), fault, 0)
    checks = len(queries)
    failed = [row for row in events if row[0] == "event" and row[2] != "accepted"]
    gaps = [text_field(row[2]) for row in events if row[0] == "gap"]
    if state == "complete" and code == 0 and not failed and not gaps:
        return axis("supported"), axis("complete"), fault, checks
    blocking = [row for row in failed if row[2] != "result-dependent"]
    if blocking:
        first = blocking[0]
        command, detail = text_field(first[3]), text_field(first[7])
        where = f"{first[2]} {command} at command {first[1]}: {detail}"
        if first[2] == "unsupported" or detail.startswith(CANDIDATE_LIMITS):
            return axis("unsupported", where), axis("complete"), fault, checks
        if first[2] == "stopped":
            return axis("unadjudicated", "preparation unfinished"), axis("resource", where), fault, checks
        return axis("unadjudicated", f"candidate {where}"), axis("complete"), fault, checks
    instrument = [label for label in gaps if label not in READER_GAPS + ("missing-capture",)]
    if instrument:
        return (axis("unadjudicated", "capture record incomplete"),
                axis("harness", f"capture gap {instrument[0]}"), fault, checks)
    reader = [label for label in gaps if label in READER_GAPS]
    if reader:
        return axis("unadjudicated", f"candidate {reader[0]}"), axis("complete"), fault, checks
    if not checks:
        return axis("unadjudicated", "capture ended without a check"), axis("complete"), fault, checks
    return (axis("supported", f"{len(failed)} result-dependent suffix commands not executed"),
            axis("complete"), fault, checks)


def probe_logics(binary, logics, budgets, scratch):
    probes = {}
    for logic in sorted(logics):
        data = f"(set-logic {logic})\n".encode()
        run = run_capture(binary, data, budgets, scratch)
        events, _, _ = paired_preflight.capture_rows(run["stdout"], data)
        status = events[0][2] if events and events[0][0] == "event" else "gap"
        probes[logic] = {"accepted": status == "accepted", "status": status,
                         "capture_sha256": sha(run["stdout"])}
    return probes


def unsafe_member(member, collection, logic):
    name = member.name
    parts = name.split("/")
    if not member.isfile():
        return f"archive member {name} is not a regular file"
    if (name.startswith("/") or any(part in ("", ".", "..") for part in parts) or "\\" in name
            or "\0" in name or len(parts) < 4 or parts[:2] != [collection, logic]
            or not name.endswith(".smt2")):
        return f"unsafe archive member path {name!r}"
    return None


def base_row(identity, collection, logic, context):
    declared = context["metadata"].get(identity)
    divisions = {track: groups[logic] for track, groups in context["lookup"].items() if logic in groups}
    return {"id": identity, "collection": collection, "logic": logic, "integrity": "ok",
            "declared": declared, "selected": context["selected"].get(identity, []),
            "divisions": divisions}


def unread_row(identity, collection, logic, context, integrity, execution):
    row = base_row(identity, collection, logic, context)
    row.update({"integrity": integrity, "bytes": None, "sha256": None, "file_status": None,
                "declared_logic": None,
                "source_validity": axis("unadjudicated", "input bytes not read"),
                "command_profile": axis("unadjudicated", "input bytes not read"),
                "candidate_capability": axis("unadjudicated", "input bytes not read"),
                "execution": execution, "preparation": {"kind": "none"}, "candidate_fault": None})
    return row


def classify_member(identity, collection, logic, data, size, digest, context, scratch):
    budgets, protocol = context["budgets"], context["protocol"]
    scan = scan_source(data, budgets["scan_bytes"])
    verdict = validate_source(protocol["validator"]["binary"]["path"], data, size, budgets, scratch)
    row = base_row(identity, collection, logic, context)
    if identity not in context["metadata"]:
        row["integrity"] = "undeclared-member"
    declared_logic = declared_value(scan, b"set-logic")
    status = declared_value(scan, b"set-info", b":status")
    profile, suffix = command_profile(scan, collection, logic, context["profile"])
    effective = declared_logic[0] if declared_logic else logic
    probe = protocol["logic_probes"].get(effective)
    fault, preparation = None, {"kind": "none"}
    if probe is not None and not probe["accepted"]:
        capability = axis("unsupported", f"candidate {probe['status']} (set-logic {effective})")
        execution = axis("complete")
        preparation = {"kind": "logic-probe", "logic": effective, "capture_sha256": probe["capture_sha256"]}
    elif probe is None:
        capability = axis("unadjudicated", f"logic {effective} was not probed")
        execution = axis("complete")
    elif size > budgets["hold_bytes"]:
        capability = axis("unadjudicated", "preparation not attempted")
        execution = axis("resource", f"input exceeds the {budgets['hold_bytes']}-byte preparation budget")
    else:
        run = run_capture(context["binary"], data, budgets, scratch)
        capability, execution, fault, checks = classify_capture(run, data, budgets)
        preparation = {"kind": "capture", "exit": run["exit"], "seconds": run["seconds"],
                       "checks": checks, "capture_sha256": sha(run["stdout"])}
    row.update({"bytes": size, "sha256": digest, "file_status": status[0] if status else None,
                "declared_logic": declared_logic[0] if declared_logic else None,
                "source_validity": source_validity(scan, logic, verdict), "command_profile": profile,
                "result_dependent_suffix": suffix, "candidate_capability": capability,
                "execution": execution, "preparation": preparation, "candidate_fault": fault})
    return row


def read_member(archive, member, budgets):
    state = hashlib.sha256()
    held, size, over = [], 0, False
    with archive.extractfile(member) as source:
        for block in iter(lambda: source.read(1024 * 1024), b""):
            state.update(block)
            size += len(block)
            if not over:
                held.append(block)
                if size > budgets["hold_bytes"]:
                    held, over = [b"".join(held)[:budgets["scan_bytes"] + 1]], True
    if size != member.size:
        raise ValueError(f"short archive member: {member.name}")
    return b"".join(held), size, state.hexdigest()


def stream_members(path):
    process = subprocess.Popen(["zstd", "-dc", str(path)], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    try:
        with tarfile.open(fileobj=process.stdout, mode="r|") as archive:
            for member in archive:
                yield archive, member
        if process.wait() != 0:
            raise RuntimeError(f"zstd failed for {path}: {process.stderr.read().decode(errors='replace')}")
    finally:
        if process.poll() is None:
            process.kill()
            process.wait()
        process.stdout.close()
        process.stderr.close()


def shard_rows(collection, logic, part, context, scratch):
    """Rows for the archive members whose ordinal falls in `part`; part 0 also owns absent declared members."""
    record = context["protocol"]["archives"][f"{collection}/{logic}"]
    path = Path(context["protocol"]["release_root"]) / collection / f"{logic}.tar.zst"
    if selection.digest(path, "md5") != record["md5"]:
        raise ValueError(f"release archive changed since freeze: {path}")
    rows, seen, ordinal = [], set(), -1
    for archive, member in stream_members(path):
        if member.isdir():
            continue
        ordinal += 1
        mine = ordinal % record["parts"] == part
        identity = member.name
        problem = unsafe_member(member, collection, logic)
        if problem is None and identity in seen:
            problem = f"duplicate archive member {identity}"
        if problem is not None:
            kind = "duplicate-member" if identity in seen else "unsafe-member"
            if mine:
                rows.append(unread_row(identity, collection, logic, context, kind, axis("harness", problem)))
            continue
        seen.add(identity)
        if mine:
            data, size, digest = read_member(archive, member, context["budgets"])
            rows.append(classify_member(identity, collection, logic, data, size, digest, context, scratch))
    if part == 0:
        for identity in sorted(context["by_archive"].get((collection, logic), set()) - seen):
            rows.append(unread_row(identity, collection, logic, context, "missing-member",
                                   axis("harness", "declared release member absent from the archive")))
    return rows


def shard_name(key, part):
    return f"{key.replace('/', '__')}.part{part}"


def shard_keys(protocol):
    return [(key, part) for key, record in protocol["archives"].items() for part in range(record["parts"])]


def load_context(output):
    protocol = json.loads((output / "protocol.json").read_bytes())
    metadata, by_archive = {}, defaultdict(set)
    with gzip.open(Path(protocol["organizer_dir"]) / METADATA, "rt") as source:
        rows = json.load(source)
    for field, incremental in (("non_incremental", False), ("incremental", True)):
        for row in rows[field]:
            identity = selection.identity(row["file"])
            metadata[identity] = {key: row[key] for key in ("status", "asserts", "check_sats") if key in row}
            collection, logic = identity.split("/", 2)[:2]
            by_archive[(collection, logic)].add(identity)
    selected = json.loads((output / "selected.json").read_bytes())
    divisions = json.loads(selection.DIVISIONS.read_bytes())
    return {"protocol": protocol, "metadata": metadata, "by_archive": by_archive, "selected": selected,
            "lookup": selection.division_lookup(divisions), "budgets": protocol["budgets"],
            "profile": json.loads(Path(protocol["profile"]["path"]).read_bytes()),
            "binary": protocol["binary"]["path"]}


_CONTEXT = {}


def _init_worker(output):
    _CONTEXT.update(load_context(Path(output)))


def _run_shard(task):
    output, key, part, attempt = task
    output = Path(output)
    started = now()
    append_event(output / "attempts.jsonl", {"event": "reserved", "shard": shard_name(key, part),
                                             "attempt": attempt, "at": started})
    try:
        with tempfile.TemporaryDirectory(dir=output / "scratch") as scratch:
            rows = shard_rows(*key.split("/"), part, _CONTEXT, scratch)
    except Exception as error:  # a failed shard keeps its attempt spent and its rows unwritten
        return key, part, attempt, f"{type(error).__name__}: {error}"
    payload = gzip.compress(b"".join(selection.canonical_json(row) + b"\n" for row in rows), mtime=0)
    name = shard_name(key, part)
    rows_sha = write_new(output / "shards" / f"{name}.attempt{attempt}.rows.jsonl.gz", payload)
    receipt = {"schema": SCHEMA + "-shard", "archive": key, "part": part, "attempt": attempt,
               "rows": len(rows), "rows_sha256": rows_sha, "started": started, "finished": now(),
               "archive_md5": _CONTEXT["protocol"]["archives"][key]["md5"]}
    write_new(output / "shards" / f"{name}.attempt{attempt}.receipt.json", selection.canonical_json(receipt))
    return key, part, attempt, None


def read_rows(path):
    with gzip.open(path, "rb") as source:
        for line in source:
            yield json.loads(line)


def shard_state(output, protocol):
    attempts, complete = Counter(), {}
    ledger = output / "attempts.jsonl"
    if ledger.exists():
        for line in ledger.read_bytes().splitlines():
            event = json.loads(line)
            if event["event"] == "reserved":
                attempts[event["shard"]] += 1
    for key, part in shard_keys(protocol):
        name = shard_name(key, part)
        for attempt in range(1, attempts[name] + 1):
            receipt_path = output / "shards" / f"{name}.attempt{attempt}.receipt.json"
            if receipt_path.exists():
                receipt = json.loads(receipt_path.read_bytes())
                rows_path = receipt_path.with_name(receipt_path.name.replace(".receipt.json", ".rows.jsonl.gz"))
                if rows_path.exists() and selection.digest(rows_path) == receipt["rows_sha256"]:
                    complete[name] = rows_path
    return attempts, complete


def freeze(release_root, organizer_dir, binary, output, profile_path=PROFILE):
    release_root, organizer_dir, output = release_root.resolve(), organizer_dir.resolve(), output.resolve()
    output.mkdir(parents=True, exist_ok=False)
    for name in ("shards", "scratch"):
        (output / name).mkdir()
    inventory = selection.archive_inventory(release_root)
    paths = selection.load_sources(organizer_dir)
    divisions = json.loads(selection.DIVISIONS.read_bytes())
    picked, _, _ = selection.selected_results(paths, selection.division_lookup(divisions))
    selected = defaultdict(list)
    for track in sorted(picked):
        for identity in picked[track]:
            selected[identity].append(track)
    write_new(output / "selected.json", selection.canonical_json(dict(sorted(selected.items()))))
    profile_bytes = profile_path.read_bytes()
    profile = json.loads(profile_bytes)
    archives = {}
    for (collection, name), record in sorted(inventory.items()):
        if collection not in COLLECTIONS or not name.endswith(".tar.zst"):
            continue
        path = release_root / collection / name
        if not path.is_file() or path.stat().st_size != record["size"]:
            raise ValueError(f"missing or changed release archive: {path}")
        archives[f"{collection}/{name.removesuffix('.tar.zst')}"] = {
            "md5": record["checksum"].removeprefix("md5:"), "bytes": record["size"], "record": record["record"],
            "parts": -(-record["size"] // profile["budgets"]["part_compressed_bytes"])}
    binary = binary.resolve()
    _, validator = model_validation.toolchain()
    logics = {key.split("/")[1] for key in archives}
    probes = probe_logics(binary, logics, profile["budgets"], output / "scratch")
    protocol = {
        "schema": SCHEMA, "frozen": now(), "release_root": str(release_root),
        "organizer_dir": str(organizer_dir),
        "organizer_sha256": {name: selection.SOURCE_SHA256[name] for name in sorted(paths)},
        "release_manifest_sha256": selection.RELEASE_MANIFEST_SHA256,
        "release_verification_sha256": selection.RELEASE_VERIFICATION_SHA256,
        "division_map_sha256": selection.digest(selection.DIVISIONS),
        "selected_sha256": selection.digest(output / "selected.json"),
        "profile": {"path": str(profile_path.resolve()), "sha256": sha(profile_bytes)},
        "budgets": profile["budgets"], "archives": archives,
        "binary": {"path": str(binary), "sha256": selection.digest(binary)},
        "logic_probes": probes, "validator": validator,
        "code": {str(path): selection.digest(path) for path in CODE},
    }
    write_new(output / "protocol.json", selection.canonical_json(protocol))
    return protocol


def audit_protocol(output):
    protocol = json.loads((output / "protocol.json").read_bytes())
    checks = ((protocol["binary"]["path"], protocol["binary"]["sha256"], "candidate binary"),
              (protocol["profile"]["path"], protocol["profile"]["sha256"], "admission profile"),
              (output / "selected.json", protocol["selected_sha256"], "selected-track index"),
              (protocol["validator"]["binary"]["path"], protocol["validator"]["binary"]["sha256"],
               "source validator"))
    for path, expected, label in checks:
        if selection.digest(path) != expected:
            raise ValueError(f"{label} changed since freeze: {path}")
    if protocol["code"] != {str(path): selection.digest(path) for path in CODE}:
        raise ValueError("inventory code changed since freeze")
    for name, expected in protocol["organizer_sha256"].items():
        if selection.digest(Path(protocol["organizer_dir"]) / name) != expected:
            raise ValueError(f"organizer file changed since freeze: {name}")
    return protocol


def run(output, jobs, only=()):
    output = output.resolve()
    protocol = audit_protocol(output)
    attempts, complete = shard_state(output, protocol)
    limit = protocol["budgets"]["shard_attempts"]
    wanted = [(key, part) for key, part in shard_keys(protocol) if not only or key in only]
    ordered = sorted(wanted, key=lambda item: -protocol["archives"][item[0]]["bytes"] / protocol["archives"][item[0]]["parts"])
    tasks = []
    for key, part in ordered:
        name = shard_name(key, part)
        if name in complete or attempts[name] >= limit:
            continue
        tasks.append((str(output), key, part, attempts[name] + 1))
    with Pool(jobs, initializer=_init_worker, initargs=(str(output),)) as pool:
        for key, part, attempt, failure in pool.imap_unordered(_run_shard, tasks):
            event = {"event": "failed" if failure else "finished", "shard": shard_name(key, part),
                     "attempt": attempt, "at": now()}
            if failure:
                event["reason"] = failure
            append_event(output / "attempts.jsonl", event)
            print(json.dumps(event, sort_keys=True), flush=True)
    return summarize(output)


def summarize(output):
    output = output.resolve()
    context = load_context(output)
    protocol = context["protocol"]
    attempts, complete = shard_state(output, protocol)
    limit = protocol["budgets"]["shard_attempts"]
    rows_by_id, duplicates = {}, 0
    tally = defaultdict(lambda: defaultdict(Counter))
    faults = no_search = 0
    shard_status = {}

    def count(row):
        nonlocal faults, no_search
        logic = row["logic"]
        tally[logic]["rows"]["all"] += 1
        tally[logic]["integrity"][row["integrity"]] += 1
        for name in ("source_validity", "command_profile", "candidate_capability", "execution"):
            tally[logic][name][row[name]["class"]] += 1
        tally[logic]["status"][(row["declared"] or {}).get("status", "none")] += 1
        faults += row["candidate_fault"] is not None
        no_search += "status line emitted during no-solve preparation" in row["execution"]["reasons"]

    for key, record in protocol["archives"].items():
        collection, logic = key.split("/")
        names = [shard_name(key, part) for part in range(record["parts"])]
        for name in names:
            for row in read_rows(complete[name]) if name in complete else ():
                if row["id"] in rows_by_id:
                    duplicates += 1
                rows_by_id.setdefault(row["id"], row)
                count(row)
        spent = [name for name in names if name not in complete and attempts[name] >= limit]
        done = sum(name in complete for name in names)
        shard_status[key] = ("complete" if done == len(names) else "attempts-exhausted" if spent
                             else "partial" if done else "unstarted")
        if done == len(names):
            continue
        execution = (axis("harness", f"shard parts {', '.join(spent)} failed their bounded attempts") if spent
                     else axis("unstarted"))
        for identity in sorted(context["by_archive"].get((collection, logic), set()) - rows_by_id.keys()):
            row = unread_row(identity, collection, logic, context, "ok", execution)
            rows_by_id[identity] = row
            count(row)
    missing = set(context["metadata"]) - set(rows_by_id)
    for identity in sorted(missing):
        collection, logic = identity.split("/", 2)[:2]
        row = unread_row(identity, collection, logic, context, "missing-archive",
                         axis("harness", "declared release member has no release archive"))
        rows_by_id[identity] = row
        count(row)
    integrity = Counter()
    for logic_counts in tally.values():
        integrity.update(logic_counts["integrity"])
    summary = {
        "schema": SCHEMA + "-summary", "summarized": now(),
        "protocol_sha256": selection.digest(output / "protocol.json"),
        "declared_population": len(context["metadata"]), "rows": sum(t["rows"]["all"] for t in tally.values()),
        "duplicate_rows": duplicates, "integrity": dict(integrity),
        "inventory_complete": all(state == "complete" for state in shard_status.values()),
        "integrity_ok": set(integrity) <= {"ok"} and not duplicates,
        "no_search_violations": no_search, "candidate_faults": faults,
        "archives": dict(sorted(shard_status.items())),
        "by_logic": {logic: {name: dict(sorted(values.items())) for name, values in sorted(counts.items())}
                     for logic, counts in sorted(tally.items())},
    }
    payload = selection.canonical_json(summary)
    temporary = output / f".summary.{os.getpid()}.tmp"
    write_new(temporary, payload)
    temporary.replace(output / "summary.json")
    return summary


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    frozen = commands.add_parser("freeze", help="pin the release, organizer files, profile and candidate")
    frozen.add_argument("--release-root", type=Path, required=True)
    frozen.add_argument("--organizer-dir", type=Path, required=True)
    frozen.add_argument("--binary", type=Path, required=True)
    frozen.add_argument("--profile", type=Path, default=PROFILE)
    frozen.add_argument("--output", type=Path, required=True)
    running = commands.add_parser("run", help="inventory unfinished shards, then summarize")
    running.add_argument("--output", type=Path, required=True)
    running.add_argument("--jobs", type=int, default=1)
    running.add_argument("--archive", action="append", default=[], help="collection/logic shard to run")
    summary = commands.add_parser("summarize", help="recount retained shards without running any")
    summary.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    if args.command == "freeze":
        protocol = freeze(args.release_root, args.organizer_dir, args.binary, args.output, args.profile)
        print(json.dumps({"archives": len(protocol["archives"]),
                          "accepted_logics": sorted(k for k, v in protocol["logic_probes"].items()
                                                    if v["accepted"])}, sort_keys=True))
    elif args.command == "run":
        result = run(args.output, args.jobs, set(args.archive))
        print(json.dumps({key: result[key] for key in ("rows", "declared_population", "inventory_complete",
                                                       "integrity_ok", "no_search_violations")}, sort_keys=True))
    else:
        result = summarize(args.output)
        print(json.dumps({"rows": result["rows"], "inventory_complete": result["inventory_complete"]}))


if __name__ == "__main__":
    main()
