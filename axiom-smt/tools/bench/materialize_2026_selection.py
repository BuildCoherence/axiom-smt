#!/usr/bin/env python3
"""Materialize the official SMT-COMP 2026 five-track selection from pinned inputs."""

import argparse
from collections import Counter, defaultdict
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tarfile
import tempfile
from urllib.request import urlopen

from smtcomp_2026_selection_sources import (
    OFFICIAL_COMMIT, OFFICIAL_DEFS_SHA256, OFFICIAL_SELECTION_SHA256, RELEASE_MANIFEST_SHA256,
    RELEASE_VERIFICATION_SHA256, SEEDS, SOURCE_SHA256, SOURCE_URL_PREFIX,
    SPLIT_LABEL, TRACK_FILES,
)


HERE = Path(__file__).resolve().parent
DIVISIONS = HERE / "smtcomp_2026_divisions.json"
PAGES = HERE / "smtcomp_2026_page_counts.json"
DIVISIONS_SHA256 = "14ba914cf025037586ef7b83d0d57b578ff5b3cd8c41aa56768b75a0bf5032a9"
PAGES_SHA256 = "1b9ac605f2de18a0bd3e491f88d1b66fef7c5e23a3a459ea00520d0d2f98b42e"
TRACK_SUFFIX = {
    "SingleQuery": "single-query", "Incremental": "incremental",
    "ModelValidation": "model-validation", "UnsatCore": "unsat-core",
    "Parallel": "parallel",
}


def digest(path, algorithm="sha256"):
    state = hashlib.new(algorithm)
    with Path(path).open("rb") as source:
        for block in iter(lambda: source.read(1024 * 1024), b""):
            state.update(block)
    return state.hexdigest()


def canonical_json(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode()


def identity(file):
    if not isinstance(file, dict) or type(file.get("incremental")) is not bool:
        raise ValueError("invalid file identity")
    collection = "incremental" if file["incremental"] else "non-incremental"
    parts = [collection, file.get("logic"), *(file.get("family") or []), file.get("name")]
    if (len(parts) < 4 or any(not isinstance(part, str) or not part or part in (".", "..")
                              or "/" in part or "\\" in part or "\0" in part for part in parts)
            or not parts[-1].endswith(".smt2")):
        raise ValueError(f"unsafe file identity: {file!r}")
    return "/".join(parts)


def split_for(key):
    value = hashlib.sha256((SPLIT_LABEL + "\0" + key).encode()).digest()
    return "development" if value[0] & 1 == 0 else "holdout"


def page_key(track, division):
    return division.lower().replace("+", "_") + "-" + TRACK_SUFFIX[track]


def division_lookup(divisions):
    result = {}
    for track, groups in divisions.items():
        result[track] = {}
        for division, logics in groups.items():
            for logic in logics:
                if logic in result[track]:
                    raise ValueError(f"ambiguous division: {track}/{logic}")
                result[track][logic] = division
    return result


def source_path(source_dir, name):
    path = source_dir / name
    if not path.is_file():
        raise FileNotFoundError(f"missing pinned source {path}; fetch {SOURCE_URL_PREFIX}{name}")
    if digest(path) != SOURCE_SHA256[name]:
        raise ValueError(f"changed official source: {path}")
    return path


def load_sources(source_dir):
    return {name: source_path(source_dir, name) for name in SOURCE_SHA256}


def selected_results(paths, lookup):
    selected = {}
    solver_rows = {}
    row_counts = {}
    for track, name in TRACK_FILES.items():
        with gzip.open(paths[name], "rt") as source:
            rows = json.load(source)["results"]
        seen = set()
        ids = set()
        sq_rows = []
        for row in rows:
            key = identity(row["file"])
            if row.get("track") != track:
                raise ValueError(f"wrong result track: {track}/{key}")
            if (key.startswith("incremental/") != (track == "Incremental")):
                raise ValueError(f"wrong result collection: {track}/{key}")
            logic = row["file"]["logic"]
            if logic not in lookup[track]:
                raise ValueError(f"unmapped selected logic: {track}/{logic}")
            pair = (row["solver"], key)
            if pair in seen:
                raise ValueError(f"duplicate selection result: {track}/{pair}")
            seen.add(pair)
            ids.add(key)
            if track == "SingleQuery":
                sq_rows.append((row["solver"], key, row["result"]))
        selected[track] = ids
        row_counts[track] = len(rows)
        if track == "SingleQuery":
            solver_rows[track] = sq_rows
    return selected, solver_rows["SingleQuery"], row_counts


def selected_metadata(path, selected):
    wanted = set().union(*selected.values())
    metadata = {}
    seen = set()
    with gzip.open(path, "rt") as source:
        source_rows = json.load(source)
    for field, incremental in (("non_incremental", False), ("incremental", True)):
        for row in source_rows[field]:
            key = identity(row["file"])
            if row["file"]["incremental"] != incremental or key in seen:
                raise ValueError(f"duplicate or wrong metadata identity: {key}")
            seen.add(key)
            if key in wanted:
                expected = "check_sats" if incremental else "asserts"
                if not isinstance(row.get(expected), int) or row[expected] < 0:
                    raise ValueError(f"invalid {expected}: {key}")
                if not incremental and row.get("status") not in ("sat", "unsat", "unknown"):
                    raise ValueError(f"invalid status: {key}")
                metadata[key] = {k: row[k] for k in ("status", "asserts") if k in row}
                if incremental:
                    metadata[key] = {"check_sats": row["check_sats"]}
    missing = wanted - metadata.keys()
    if missing:
        raise ValueError(f"selected IDs missing from official metadata: {len(missing)}; example {min(missing)}")
    return metadata, {"incremental": len(source_rows["incremental"]),
                      "non-incremental": len(source_rows["non_incremental"])}


def score_flags(sq_rows, metadata):
    wrong = set()
    for solver, key, answer in sq_rows:
        status = metadata[key]["status"]
        if status in ("sat", "unsat") and answer in ("sat", "unsat") and answer != status:
            wrong.add(solver)
    answers = defaultdict(set)
    for solver, key, answer in sq_rows:
        if solver not in wrong and metadata[key]["status"] == "unknown" and answer in ("sat", "unsat"):
            answers[key].add(answer)
    disputed = {key for key, values in answers.items() if values == {"sat", "unsat"}}
    return disputed, sorted(wrong)


def reconcile(selected, metadata, sq_rows, divisions, pages):
    lookup = division_lookup(divisions)
    disputed, excluded_solvers = score_flags(sq_rows, metadata)
    if len(divisions["SingleQuery"]) != 19 or len({key.split("/")[1] for key in selected["SingleQuery"]}) != 88:
        raise ValueError("SQ division or selected-logic count differs from published 19/88")
    counts = Counter()
    records = {}
    for track, keys in selected.items():
        for key in keys:
            division = lookup[track][key.split("/")[1]]
            page = page_key(track, division)
            if page not in pages:
                raise ValueError(f"selected division has no published page: {page}")
            if track != "SingleQuery" or key not in disputed:
                counts[page] += 1
            record = records.setdefault(key, {"id": key, **metadata[key], "cohort": split_for(key), "tracks": {}})
            record["tracks"][track] = {"division": division, "scored": track != "SingleQuery" or key not in disputed}
    mismatches = {page: (counts[page], info["count"]) for page, info in pages.items()
                  if counts[page] != info["count"]}
    if mismatches or set(counts) != set(pages):
        raise ValueError(f"published selection counts differ: {mismatches}; uncovered {sorted(set(pages)-set(counts))}")
    return records, {"raw_by_track": {track: len(keys) for track, keys in selected.items()},
                     "scored_by_page": dict(sorted(counts.items())),
                     "sq_unknown_disagreements": len(disputed),
                     "sq_excluded_unsound_solvers": excluded_solvers}


def archive_inventory(root):
    manifest_path = root / "manifest.json"
    verification_path = root / "verification.json"
    if digest(manifest_path) != RELEASE_MANIFEST_SHA256 or digest(verification_path) != RELEASE_VERIFICATION_SHA256:
        raise ValueError("2025 release manifest or verification record changed")
    manifest = json.loads(manifest_path.read_text())
    verification = json.loads(verification_path.read_text())
    records = {}
    verified = {(row["collection"], row["name"]): row for row in verification}
    for row in manifest:
        pair = (row["collection"], row["name"])
        if pair in records or not verified.get(pair, {}).get("verified"):
            raise ValueError(f"unverified or duplicate 2025 archive: {pair}")
        records[pair] = row
    return records


def extract_archive(path, keys, staging):
    found = set()
    process = subprocess.Popen(["zstd", "-dc", str(path)], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    try:
        with tarfile.open(fileobj=process.stdout, mode="r|") as archive:
            for member in archive:
                if not member.isfile():
                    continue
                key = member.name
                if key not in keys:
                    continue
                if key in found:
                    raise ValueError(f"duplicate selected archive member: {key}")
                found.add(key)
                destination = staging / "inputs" / key
                destination.parent.mkdir(parents=True, exist_ok=True)
                state = hashlib.sha256()
                size = 0
                with archive.extractfile(member) as source, destination.open("wb") as target:
                    for block in iter(lambda: source.read(1024 * 1024), b""):
                        state.update(block)
                        size += len(block)
                        target.write(block)
                if size != member.size:
                    raise ValueError(f"short archive member: {key}")
                keys[key] = {"sha256": state.hexdigest(), "bytes": size}
        if process.wait() != 0:
            raise RuntimeError(f"zstd failed for {path}: {process.stderr.read().decode(errors='replace')}")
    finally:
        if process.poll() is None:
            process.kill()
            process.wait()
        process.stdout.close()
        process.stderr.close()
    if missing := keys.keys() - found:
        raise ValueError(f"selected archive members missing: {len(missing)}; example {min(missing)}")


def materialize(records, archive_root, output, counts, metadata_counts, row_counts):
    inventory = archive_inventory(archive_root)
    by_archive = defaultdict(dict)
    for key in records:
        collection, logic = key.split("/", 2)[:2]
        by_archive[(collection, logic + ".tar.zst")][key] = None
    if output.exists():
        raise FileExistsError(f"output already exists: {output}")
    output.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix=output.name + ".partial-", dir=output.parent) as scratch:
        staging = Path(scratch)
        archive_hashes = {}
        for index, (pair, keys) in enumerate(sorted(by_archive.items()), 1):
            row = inventory.get(pair)
            if row is None:
                raise ValueError(f"missing 2025 archive record: {pair}")
            path = archive_root / pair[0] / pair[1]
            if not path.is_file() or path.stat().st_size != row["size"]:
                raise ValueError(f"missing or changed 2025 archive size: {path}")
            md5 = digest(path, "md5")
            if row["checksum"] != "md5:" + md5:
                raise ValueError(f"changed 2025 archive checksum: {path}")
            archive_hashes["/".join(pair)] = {"md5": md5, "bytes": row["size"],
                                              "record": row["record"], "url": row["url"]}
            extract_archive(path, keys, staging)
            for key, payload in keys.items():
                records[key]["input"] = payload
            print(f"[{index}/{len(by_archive)}] {pair[0]}/{pair[1]}: {len(keys)} selected", flush=True)
        ordered = [records[key] for key in sorted(records)]
        selection_sha256 = hashlib.sha256(canonical_json(ordered)).hexdigest()
        seed_sha256 = hashlib.sha256(canonical_json({"seeds": SEEDS, "split_label": SPLIT_LABEL})).hexdigest()
        manifest = {
            "schema": "axiom-smtcomp-2026-selection-v1",
            "source_release": {"non_incremental_zenodo": "16740866", "incremental_zenodo": "15493096",
                               "manifest_sha256": RELEASE_MANIFEST_SHA256,
                               "verification_sha256": RELEASE_VERIFICATION_SHA256},
            "official_sources": {name: {"url": SOURCE_URL_PREFIX + name, "sha256": sha}
                                 for name, sha in SOURCE_SHA256.items()},
            "official_defs_sha256": OFFICIAL_DEFS_SHA256,
            "official_selection_code_sha256": OFFICIAL_SELECTION_SHA256,
            "official_commit": OFFICIAL_COMMIT,
            "division_map_sha256": DIVISIONS_SHA256,
            "published_page_counts_sha256": PAGES_SHA256,
            "archive_provenance": archive_hashes,
            "seeds": list(SEEDS), "split_label": SPLIT_LABEL, "seed_policy_sha256": seed_sha256,
            "selection_sha256": selection_sha256,
            "counts": {**counts, "metadata": metadata_counts, "result_rows": row_counts,
                       "unique_inputs": len(ordered), "cohorts": dict(Counter(r["cohort"] for r in ordered))},
            "benchmarks": ordered,
        }
        manifest_path = staging / "selection-manifest.json"
        manifest_path.write_bytes(canonical_json(manifest) + b"\n")
        os.rename(staging, output)
    return manifest


def fetch_sources(source_dir):
    source_dir.mkdir(parents=True, exist_ok=True)
    for name, expected in SOURCE_SHA256.items():
        target = source_dir / name
        if target.exists() and digest(target) == expected:
            continue
        with tempfile.NamedTemporaryFile(dir=source_dir, delete=False) as temporary:
            temporary_path = Path(temporary.name)
            try:
                with urlopen(SOURCE_URL_PREFIX + name, timeout=120) as response:
                    shutil.copyfileobj(response, temporary)
            finally:
                temporary.close()
        if digest(temporary_path) != expected:
            temporary_path.unlink()
            raise ValueError(f"fetched official source hash differs: {name}")
        temporary_path.replace(target)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-dir", type=Path, required=True)
    parser.add_argument("--archive-root", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--fetch", action="store_true", help="fetch pinned organizer files into source-dir")
    args = parser.parse_args()
    if args.fetch:
        fetch_sources(args.source_dir)
    paths = load_sources(args.source_dir)
    if digest(DIVISIONS) != DIVISIONS_SHA256 or digest(PAGES) != PAGES_SHA256:
        raise ValueError("pinned division or published-count fixture changed")
    divisions = json.loads(DIVISIONS.read_text())
    pages = json.loads(PAGES.read_text())
    selected, sq_rows, row_counts = selected_results(paths, division_lookup(divisions))
    metadata, metadata_counts = selected_metadata(paths["benchmarks-2026.json.gz"], selected)
    records, counts = reconcile(selected, metadata, sq_rows, divisions, pages)
    print(f"Reconciled {len(records)} unique selected inputs; {counts['sq_unknown_disagreements']} SQ unknown disputes", flush=True)
    manifest = materialize(records, args.archive_root, args.output, counts, metadata_counts, row_counts)
    print(json.dumps({"output": str(args.output), "selection_sha256": manifest["selection_sha256"],
                      "manifest_sha256": digest(args.output / "selection-manifest.json"),
                      "unique_inputs": len(manifest["benchmarks"])}, sort_keys=True))


if __name__ == "__main__":
    main()
