#!/usr/bin/env python3
"""Measure a Rust array path over a frozen input manifest."""

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import csv
import hashlib
import json
import os
from pathlib import Path
import re
import shlex
import subprocess
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
import array_reference_vectors as reference
import array_problem_abstract as problem_abstract

REFERENCE = Path(__file__).resolve().with_name("array_reference_vectors.py")
TEST = "engine::array::chain_tests::library_chain_sample"
STAGES = ("parse", "admission", "reduction", "engine", "lift", "conversion",
          "evaluation", "matcher", "certified_check")
FIELDS = ("file", "declared", "status", "stage", "engine_status", "arrays",
          "index_terms", "witnesses", "extensionality", "same_index",
          "other_index", "instances", "nodes_before", "nodes_after",
          "declarations_before", "declarations_after", "evaluated", "matched",
          "matched_extensionality", "matched_same_index", "matched_other_index",
          "certified", "iteration") + tuple("seconds_" + stage for stage in STAGES)
TIMEOUT = 1200
MEMORY_KB = 16000000
REFUSAL_NAMES = {"nested": "NestedArray", "interpreted-sort": "InterpretedSort",
                 "const-array": "ConstantArray", "function-over-arrays": "Function"}

class ManifestError(ValueError):
    pass


def validate_manifest(manifest):
    keys, paths, identities = set(), set(), set()
    for item in manifest:
        key = item.get("key")
        if not isinstance(key, str) or not key:
            raise ManifestError("missing manifest key")
        path = Path(item["file"]).resolve()
        if key in keys:
            raise ManifestError("duplicate key: " + key)
        if path in paths:
            raise ManifestError("duplicate path: " + str(path))
        metadata = path.stat()
        identity = (metadata.st_dev, metadata.st_ino)
        if identity in identities:
            raise ManifestError("duplicate path identity: " + str(path))
        keys.add(key)
        paths.add(path)
        identities.add(identity)
    return {item["file"]: item for item in manifest}


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def command_prefix(runner, cpu):
    command = ["taskset", "-c", cpu] if cpu else []
    return command + (shlex.split(runner) if runner else [])


def limited(command, runner, cpu, timeout):
    return command_prefix(runner, cpu) + [
        "bash", "-c", 'ulimit -v "$1"; shift; exec "$@"', "array-check",
        str(MEMORY_KB), "timeout", "-s", "KILL", str(timeout), *command,
    ]


def statuses(path):
    with Path(path).open() as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    result = {}
    for row in rows:
        key = row["key"]
        if key in result or row["result"] not in ("sat", "unsat"):
            raise ValueError("invalid or duplicate oracle row: " + key)
        if row.get("timed_out", "0") != "0" or row.get("error", ""):
            raise ValueError("unfinished oracle row: " + key)
        result[key] = row["result"]
    return result


def prepare(args):
    inputs = Path(args.inputs).resolve()
    workdir = Path(args.workdir).resolve()
    workdir.mkdir(parents=True, exist_ok=True)
    expected = [statuses(args.expected_cvc5), statuses(args.expected_z3)]
    originals = sorted(inputs.rglob("*.smt2"))
    if not originals:
        raise ValueError("no SMT-LIB inputs")
    manifest = []
    for original in originals:
        key = original.relative_to(inputs).as_posix()
        declared = re.search(r"\(set-info\s+:status\s+(sat|unsat)\s*\)", original.read_text())
        if not declared:
            raise ValueError("missing declared status: " + key)
        answers = []
        for name, oracle, binary in zip(("cvc5", "z3"), expected, (args.cvc5, args.z3)):
            if key not in oracle:
                if not binary:
                    raise ValueError("missing " + name + " oracle row: " + key)
                log = workdir / (name + "-" + hashlib.sha256(key.encode()).hexdigest()[:16] + ".log")
                with log.open("w") as stream:
                    result = subprocess.run(limited([binary, str(original)], args.runner, args.cpu_set, args.timeout), stdout=stream, stderr=subprocess.STDOUT, check=False)
                answer = re.findall(r"^(sat|unsat)$", log.read_text(), re.M)
                if result.returncode or len(answer) != 1:
                    raise ValueError("missing-row solver run failed: " + str(log))
                oracle[key] = answer[0]
            answers.append(oracle[key])
        if answers[0] != answers[1] or answers[0] != declared[1]:
            raise ValueError("oracle disagreement: " + key)
        directory = workdir / "abstract" / original.relative_to(inputs).parent
        directory.mkdir(parents=True, exist_ok=True)
        abstract = directory / original.name
        roles = abstract.with_suffix(".roles")
        source_hash = digest(original)
        receipt = directory / (original.name + ".json")
        cache = {"original_sha256": source_hash, "reference_sha256": digest(REFERENCE), "builder_sha256": digest(problem_abstract.__file__), "oracle_sha256s": reference.oracle_sha256s()}
        if not (receipt.exists() and json.loads(receipt.read_text()) == cache and abstract.exists() and roles.exists()):
            log = directory / (original.name + ".log")
            environment = {**os.environ, "PYTHONDONTWRITEBYTECODE": "1"}
            with log.open("w") as stream:
                result = subprocess.run(command_prefix(args.runner, args.cpu_set) + [sys.executable, "-B", str(Path(problem_abstract.__file__)), str(original), "--out-dir", str(directory)], stdout=stream, stderr=subprocess.STDOUT, env=environment, check=False)
            if result.returncode or not abstract.exists() or not roles.exists():
                raise ValueError("abstract generation failed: " + str(log))
            receipt.write_text(json.dumps(cache, sort_keys=True) + "\n")
        manifest.append({"file": str(original), "key": key, "declared": declared[1], "abstract": str(abstract), "roles": str(roles), "original_sha256": source_hash, "abstract_sha256": digest(abstract), "roles_sha256": digest(roles)})
    destination = workdir / "manifest.json"
    destination.write_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n")
    return destination


def read_rows(path):
    if not path.exists():
        return []
    with path.open() as stream:
        values = list(csv.reader(stream, delimiter="\t", quoting=csv.QUOTE_NONE))
    if any(len(row) != len(FIELDS) for row in values):
        raise ValueError("partial or malformed row: " + str(path))
    rows = [dict(zip(FIELDS, row)) for row in values]
    for row in rows:
        if row["status"].startswith("error(unwind: "):
            row["status"] = "abnormal"
    return rows


def refused_as_declared(row, refusal_class):
    """A refusal by admission for the named class's reason, with no engine answer."""
    name = REFUSAL_NAMES.get(refusal_class)
    return (name is not None and row["status"].startswith("refused(" + name)
            and row["stage"] == "admission" and not row["engine_status"])


def failed_row(item, status):
    row = dict.fromkeys(FIELDS, "0")
    row.update(file=item["file"], declared=item["declared"], status=status,
               stage="process", engine_status="", evaluated="false",
               matched="false", certified="")
    return row


def summarize(rows, manifest=None, require_certified=False):
    expected = validate_manifest(manifest) if manifest is not None else {}
    distinct = len({Path(row["file"]).resolve() for row in rows})
    if distinct != len(rows):
        raise ManifestError("duplicate row path")
    counts = {"files": distinct, "distinct_files": distinct, "right": 0, "sat": 0, "unsat": 0, "wrong": 0,
              "refused": 0, "refused, wrong reason": 0, "vetoed": 0, "unknown": 0, "error": 0, "stopped": 0, "abnormal": 0,
              "answered, not shown": 0,
              "evaluated": 0, "matched": 0, "certified": 0,
              "instances_equal": 0, "lemmas": 0}
    seconds = dict.fromkeys(STAGES, 0.0)
    for row in rows:
        status = row["status"]
        if status in ("sat", "unsat"):
            counts[status] += 1
            item = expected.get(row["file"])
            if item is not None and status != item["declared"]:
                category = "wrong"
            elif item is None or row["declared"] != item["declared"]:
                category = "answered, not shown"
            elif row["engine_status"] != status:
                category = "answered, not shown"
            elif status == "sat" and row["evaluated"] != "true":
                category = "answered, not shown"
            elif status == "unsat" and (row["matched"] != "true" or
                    ((require_certified or bool(row["certified"])) and row["certified"] != "true")):
                category = "answered, not shown"
            else:
                category = "right"
            counts[category] += 1
        else:
            category = next((name for name in ("refused", "vetoed", "unknown", "stopped", "abnormal", "wrong", "answered, not shown") if status.startswith(name)), "error")
            if status.startswith("unknown(InternalFault("):
                category = "error"
            elif "Incomplete" in status:
                category = "unknown"
            item = expected.get(row["file"])
            # A control declares the refusal it must meet: any other reason is a failure.
            if (category == "refused" and item is not None and item["declared"].startswith("refused:")
                    and not refused_as_declared(row, item["declared"].split(":", 1)[1])):
                category = "refused, wrong reason"
            counts[category] += 1
        for key in ("evaluated", "matched", "certified"):
            counts[key] += status != "abnormal" and row[key] == "true"
        lemmas = sum(int(row[key]) for key in ("extensionality", "same_index", "other_index"))
        counts["lemmas"] += lemmas
        counts["instances_equal"] += lemmas == int(row["instances"]) and bool(row["engine_status"])
        for stage in STAGES:
            seconds[stage] += float(row["seconds_" + stage])
    counts["seconds"] = seconds
    total = sum(seconds[stage] for stage in STAGES if stage != "parse")
    counts["matcher_share_percent"] = 100 * seconds["matcher"] / total if total else 0
    return counts


def bind_row(row, item):
    if row["status"] == "abnormal":
        return {**row, "file": item["file"], "declared": item["declared"]}
    if row["file"] != item["file"]:
        return failed_row(item, "error(RowBinding.file)")
    if row["declared"] != item["declared"]:
        row = dict(row)
        row["status"] = ("wrong" if row["status"] in ("sat", "unsat") and row["status"] != item["declared"]
                         else "error(RowBinding.declared)")
        row["declared"] = item["declared"]
    return row


def failed_exit(totals):
    return int(any(totals[name] for name in ("abnormal", "answered, not shown", "wrong", "error", "unknown", "stopped",
                                             "refused, wrong reason")))


def completed_row(directory, item, manifest_sha256):
    stem = hashlib.sha256(item["file"].encode()).hexdigest()[:16]
    output = directory / (stem + ".tsv")
    process = directory / (stem + ".process.json")
    if not output.exists() or not process.exists():
        return None
    try:
        completion = json.loads(process.read_text())
        if type(completion.get("returncode")) is not int or completion["returncode"] != 0:
            return None
        if completion.get("key") is not None:
            if completion["key"] != item["key"] or completion.get("file") != item["file"]:
                return None
            if completion.get("row_sha256") != digest(output):
                return None
        else:
            previous = directory / "config.json"
            listing = directory / (stem + ".list")
            if not previous.exists() or not listing.exists():
                return None
            settings = json.loads(previous.read_text())
            if settings.get("manifest_sha256") != manifest_sha256:
                return None
            if listing.read_text().splitlines() != ["\t".join(item[key] for key in ("file", "declared", "abstract", "roles"))]:
                return None
        rows = read_rows(output)
    except (OSError, ValueError):
        return None
    return rows[0] if len(rows) == 1 else None


def table_comparison(expected, rows, require_certified=False):
    actual = {Path(row["file"]).stem: row for row in rows}
    counts = dict(rows=len(expected), equal=0, admitted=0, answered=0,
                  oracle_counts=0, refused=0, refused_reason=0)
    differences = []
    for item in expected:
        row = actual[item["row"]]
        problems = []
        if item["expected"] == "refused":
            counts["refused"] += 1
            right = refused_as_declared(row, item["class"])
            counts["refused_reason"] += right
            if not right:
                problems.append("admission did not refuse with the table reason")
        else:
            counts["admitted"] += 1
            right = (row["status"] == item["cvc5"] == item["z3"]
                     and (row["evaluated"] == "true" if row["status"] == "sat"
                          else row["matched"] == "true" and
                          (not require_certified or row["certified"] == "true")))
            counts["answered"] += right
            if not right:
                problems.append("status or sat/unsat validation differs")
            fields = {"instances": "n_instances_raw", "same_index": "n_row",
                      "other_index": "n_other", "extensionality": "n_ext",
                      "witnesses": "n_witnesses"}
            unequal = {field: dict(actual=row[field], expected=item[column])
                       for field, column in fields.items() if row[field] != item[column]}
            counts["oracle_counts"] += not unequal
            if unequal:
                problems.append(dict(instance_counts=unequal))
        counts["equal"] += not problems
        if problems:
            differences.append(dict(table=item, harness=row, differences=problems))
    return dict(counts=counts, differences=differences)


def read_peak(path):
    """The harness's own peak resident set in KiB as it wrote it on finishing; None when the
    process ended before writing it (a kill at the limit)."""
    try:
        return int(path.read_text())
    except (OSError, ValueError):
        return None


def peak_memory(workdir, manifest):
    """The peak resident set per file from its completion record, in KiB, and its summary."""
    peaks = {}
    for item in manifest:
        stem = hashlib.sha256(item["file"].encode()).hexdigest()[:16]
        process = workdir / (stem + ".process.json")
        if process.exists():
            peak = json.loads(process.read_text()).get("peak_kib")
            if peak is not None:
                peaks[item["file"]] = peak
    values = sorted(peaks.values())
    largest = max(peaks, key=peaks.get) if peaks else None
    return dict(measured=len(values), max=peaks.get(largest), max_file=largest,
                median=values[len(values) // 2] if values else None)


def table(args):
    fixture = Path(args.fixture).resolve()
    _, expected = reference.read_table(fixture / "array_rows.tsv")
    workdir = Path(args.workdir).resolve()
    workdir.mkdir(parents=True, exist_ok=True)
    manifest = []
    for row in expected:
        original = fixture / "orig" / (row["row"] + ".smt2")
        abstract, roles = problem_abstract.build_abstract(original, workdir / "abstract")
        manifest.append(dict(file=str(original), key=original.name, declared=row["cvc5"],
                             abstract=str(abstract), roles=str(roles), original_sha256=digest(original),
                             abstract_sha256=digest(abstract), roles_sha256=digest(roles)))
    args.manifest = str(workdir / "manifest.json")
    Path(args.manifest).write_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n")
    totals = run(args)
    with (workdir / "rows.tsv").open() as stream:
        rows = list(csv.DictReader(stream, delimiter="\t", quoting=csv.QUOTE_NONE))
    result = table_comparison(expected, rows, args.require_certified)
    (workdir / "table-comparison.json").write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(json.dumps(result["counts"], sort_keys=True))
    return totals


def run(args):
    workdir = Path(args.workdir).resolve()
    manifest = json.loads(Path(args.manifest).read_text())
    validate_manifest(manifest)
    workdir.mkdir(parents=True, exist_ok=True)
    harness = Path(args.harness).resolve()
    config = {"test": getattr(args, "test", TEST), "harness_sha256": digest(harness), "driver_sha256": digest(__file__), "manifest_sha256": digest(args.manifest), "plant": args.plant, "nodes": args.nodes, "lemmas": args.lemmas, "rows": args.rows, "timeout": args.timeout, "runner": args.runner, "cpu_set": args.cpu_set, "stop_on_wrong": getattr(args, "stop_on_wrong", False), "require_certified": getattr(args, "require_certified", False), "cache_source": getattr(args, "cache_source", None)}
    receipt = workdir / "config.json"
    if receipt.exists() and json.loads(receipt.read_text()) != config:
        raise ValueError("run configuration changed; choose another workdir")
    receipt.write_text(json.dumps(config, indent=2, sort_keys=True) + "\n")

    def cached(directory, item, stem):
        return completed_row(directory, item, config["manifest_sha256"])

    def one(item):
        if digest(item["file"]) != item["original_sha256"]:
            raise ValueError("changed original: " + item["file"])
        for key in ("abstract", "roles"):
            if digest(item[key]) != item[key + "_sha256"]:
                raise ValueError("changed manifest input: " + item[key])
        stem = hashlib.sha256(item["file"].encode()).hexdigest()[:16]
        output = workdir / (stem + ".tsv")
        row = cached(workdir, item, stem)
        if row is None and getattr(args, "cache_source", None):
            source = Path(args.cache_source).resolve()
            previous = json.loads((source / "config.json").read_text())
            if any(previous.get(key) != config[key] for key in ("harness_sha256", "plant", "nodes", "lemmas", "rows", "manifest_sha256")):
                raise ValueError("cache source configuration differs")
            row = cached(source, item, stem)
            if row is not None:
                row = bind_row(row, item)
                with output.open("w") as stream:
                    csv.writer(stream, delimiter="\t", quoting=csv.QUOTE_NONE, lineterminator="\n").writerow(row[key] for key in FIELDS)
                (workdir / (stem + ".process.json")).write_text(json.dumps(dict(
                    returncode=0, seconds=0.0, key=item["key"], file=item["file"],
                    row_sha256=digest(output), source_completion=str(source / (stem + ".process.json"))
                ), sort_keys=True) + "\n")
        if row is not None:
            return bind_row(row, item)
        started = workdir / (stem + ".started.json")
        output.write_text("")
        listing = workdir / (stem + ".list")
        listing.write_text("\t".join(item[key] for key in ("file", "declared", "abstract", "roles")) + "\n")
        environment = {**os.environ, "ARRAY_CHAIN_LIST": str(listing), "ARRAY_CHAIN_OUTPUT": str(output), "ARRAY_CHAIN_PLANT": args.plant, "PYTHONDONTWRITEBYTECODE": "1"}
        for option in ("NODES", "LEMMAS", "ROWS"):
            environment.pop("ARRAY_CHAIN_" + option, None)
            if getattr(args, option.lower()) is not None:
                environment["ARRAY_CHAIN_" + option] = str(getattr(args, option.lower()))
        environment.pop("ARRAY_CHAIN_REPEATS", None)
        memory = workdir / (stem + ".memory")
        memory.unlink(missing_ok=True)
        environment["ARRAY_CHAIN_MEMORY"] = str(memory)
        log = workdir / (stem + ".log")
        start = time.monotonic()
        started.write_text(json.dumps({"file": item["file"], "utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())}, sort_keys=True) + "\n")
        with log.open("w") as stream:
            result = subprocess.run(limited([str(harness), "--exact", getattr(args, "test", TEST), "--ignored", "--nocapture", "--test-threads=1"], args.runner, args.cpu_set, args.timeout), stdout=stream, stderr=subprocess.STDOUT, env=environment, check=False)
        peak = read_peak(memory)
        try:
            rows = read_rows(output)
        except ValueError:
            if not result.returncode:
                raise
            rows = []
        if not rows:
            rows = [failed_row(item, "abnormal" if result.returncode else "error(missing row)")]
        if len(rows) != 1:
            rows = [failed_row(item, "abnormal" if result.returncode else "error(RowCount)")]
        if result.returncode:
            rows[0]["status"] = "abnormal"
            rows[0]["file"], rows[0]["declared"] = item["file"], item["declared"]
        else:
            returned = dict(rows[0])
            rows[0] = bind_row(rows[0], item)
            if returned["file"] != item["file"] or returned["declared"] != item["declared"]:
                (workdir / (stem + ".binding.json")).write_text(json.dumps(dict(
                    key=item["key"], expected_file=item["file"], expected_declared=item["declared"],
                    returned_file=returned["file"], returned_declared=returned["declared"],
                    returned_status=returned["status"]
                ), sort_keys=True) + "\n")
        with output.open("w") as stream:
            csv.writer(stream, delimiter="\t", quoting=csv.QUOTE_NONE, lineterminator="\n").writerow(rows[0][key] for key in FIELDS)
        (workdir / (stem + ".process.json")).write_text(json.dumps({"returncode": result.returncode, "seconds": time.monotonic() - start, "key": item["key"], "file": item["file"], "row_sha256": digest(output), "peak_kib": peak}, sort_keys=True) + "\n")
        return rows[0]

    rows = []
    with ThreadPoolExecutor(max_workers=args.jobs) as pool, (workdir / "rows.tsv").open("w") as stream:
        writer = csv.DictWriter(stream, FIELDS, delimiter="\t", quoting=csv.QUOTE_NONE, lineterminator="\n")
        writer.writeheader()
        remaining = iter(manifest)
        pending = {pool.submit(one, item) for item in [next(remaining, None) for _ in range(args.jobs)] if item is not None}
        while pending:
            finished, pending = wait(pending, return_when=FIRST_COMPLETED)
            for future in finished:
                row = future.result()
                rows.append(row)
                writer.writerow(row)
                stream.flush()
                if (getattr(args, "stop_on_wrong", False) and not args.plant
                        and (row["status"] == "wrong" or
                             row["status"] in ("sat", "unsat") and
                             row["status"] != next(item["declared"] for item in manifest if item["file"] == row["file"]))):
                    (workdir / "wrong-answer.json").write_text(json.dumps(row, indent=2, sort_keys=True) + "\n")
                    raise ValueError("wrong chain answer: " + row["file"])
            for _ in finished:
                item = next(remaining, None)
                if item is not None:
                    pending.add(pool.submit(one, item))
    (workdir / "abnormal-paths.list").write_text("".join(row["file"] + "\n" for row in rows if row["status"] == "abnormal"))
    totals = summarize(rows, manifest, getattr(args, "require_certified", False))
    totals["timeout"] = args.timeout
    totals["peak_kib"] = peak_memory(workdir, manifest)
    (workdir / "manifest.json").write_text(Path(args.manifest).read_text())
    (workdir / "totals.json").write_text(json.dumps(totals, indent=2, sort_keys=True) + "\n")
    print(json.dumps(totals, sort_keys=True))
    return totals


def audit(args):
    source = Path(args.source).resolve()
    workdir = Path(args.workdir).resolve()
    if source == workdir:
        raise ValueError("audit destination must differ from its source")
    workdir.mkdir(parents=True, exist_ok=True)
    manifest_path = getattr(args, "manifest", None)
    if manifest_path is None and (source / "manifest.json").exists():
        manifest_path = str(source / "manifest.json")
    manifest = json.loads(Path(manifest_path).read_text()) if manifest_path else None
    expected = validate_manifest(manifest) if manifest is not None else {}
    manifest_sha256 = digest(manifest_path) if manifest_path else None
    paths = [source / "rows.tsv"] if (source / "rows.tsv").exists() else sorted(source.rglob("*.tsv"))
    rows = []
    origins = []
    for path in paths:
        with path.open() as stream:
            values = list(csv.reader(stream, delimiter="\t", quoting=csv.QUOTE_NONE))
        if values and values[0] == list(FIELDS):
            values = values[1:]
        if not values or any(len(value) != len(FIELDS) for value in values):
            continue
        for value in values:
            row = dict(zip(FIELDS, value))
            stem = hashlib.sha256(row["file"].encode()).hexdigest()[:16]
            process = path.parent / (stem + ".process.json")
            returncode = json.loads(process.read_text())["returncode"] if process.exists() else None
            if row["status"].startswith("error(unwind: ") or returncode:
                row["status"] = "abnormal"
            elif row["status"] in ("sat", "unsat"):
                item = expected.get(row["file"])
                complete = (completed_row(path.parent, item, manifest_sha256)
                            if item is not None else None)
                if complete is None:
                    row["status"] = "answered, not shown"
                else:
                    row = bind_row(complete, item)
            rows.append(row)
            if row["status"] == "abnormal":
                origins.append(dict(file=row["file"], row_file=str(path), returncode=returncode,
                                    group="unused_aliases" if "unused_aliases" in row["file"]
                                    else Path(row["file"]).parent.name))
    with (workdir / "rows.tsv").open("w") as stream:
        writer = csv.DictWriter(stream, FIELDS, delimiter="\t", quoting=csv.QUOTE_NONE, lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    (workdir / "abnormal-paths.list").write_text("".join(row["file"] + "\n" for row in origins))
    (workdir / "abnormal-records.json").write_text(json.dumps(origins, sort_keys=True, indent=2) + "\n")
    totals = summarize(rows, manifest, getattr(args, "require_certified", False))
    (workdir / "totals.json").write_text(json.dumps(totals, sort_keys=True, indent=2) + "\n")
    print(json.dumps(totals, sort_keys=True))
    return totals


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="mode", required=True)
    audit_parser = sub.add_parser("audit")
    audit_parser.add_argument("--source", required=True)
    audit_parser.add_argument("--workdir", required=True)
    audit_parser.add_argument("--manifest")
    audit_parser.add_argument("--require-certified", action="store_true")
    prepare_parser = sub.add_parser("prepare")
    prepare_parser.add_argument("--inputs", default=os.environ.get("ARRAY_CHAIN_INPUTS"), required=not os.environ.get("ARRAY_CHAIN_INPUTS"))
    for name in ("expected-cvc5", "expected-z3"):
        prepare_parser.add_argument("--" + name, required=True)
    prepare_parser.add_argument("--cvc5", default=os.environ.get("CVC5"))
    prepare_parser.add_argument("--z3", default=os.environ.get("Z3"))
    run_parser = sub.add_parser("run")
    run_parser.add_argument("--manifest", required=True)
    run_parser.add_argument("--require-certified", action="store_true")
    table_parser = sub.add_parser("table")
    table_parser.add_argument("--fixture", default=str(reference.FIXTURE.resolve()))
    table_parser.add_argument("--require-certified", action="store_true")
    for command in (run_parser, table_parser):
        command.add_argument("--test", default=TEST)
        command.add_argument("--harness", default=os.environ.get("ARRAY_CHAIN_HARNESS"), required=not os.environ.get("ARRAY_CHAIN_HARNESS"))
        command.add_argument("--jobs", type=int, default=1)
        command.add_argument("--plant", choices=("", "omit-witness-rows", "fresh-defaults", "alter-lemma"), default="")
        command.add_argument("--stop-on-wrong", action="store_true")
        command.add_argument("--cache-source")
        for name in ("nodes", "lemmas", "rows"):
            command.add_argument("--" + name, type=int)
    for command in (prepare_parser, run_parser, table_parser):
        command.add_argument("--workdir", required=True)
        command.add_argument("--runner", default=os.environ.get("ARRAY_CHAIN_RUNNER", ""))
        command.add_argument("--cpu-set", default=os.environ.get("ARRAY_CHAIN_CPU_SET", ""))
        command.add_argument("--timeout", type=int, default=TIMEOUT)
    args = parser.parse_args(argv)
    if args.mode == "audit":
        return failed_exit(audit(args))
    if args.mode == "prepare":
        print(prepare(args))
    else:
        if args.jobs < 1 or args.timeout < 1:
            parser.error("jobs and timeout must be positive")
        totals = table(args) if args.mode == "table" else run(args)
        return failed_exit(totals)


if __name__ == "__main__":
    raise SystemExit(main())
