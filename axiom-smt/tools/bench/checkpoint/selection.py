#!/usr/bin/env python3
import argparse
from collections import Counter, defaultdict
import gzip
import hashlib
import json
import math
from pathlib import Path
import locations
import re
import subprocess
import tarfile


HERE = Path(__file__).resolve().parent
FROZEN = HERE / "selection.json"
M08 = HERE.parent / "evidence" / "m08_manifest.json"
SEED = "axiom-qf-uf-checkpoint-2026-09-26-v1"
SAMPLE_COUNT = 64
SENTINEL_IDS = ("non-incremental/QF_UF/NEQ/NEQ015_size4.smt2",
                "non-incremental/QF_UF/NEQ/NEQ015_size6.smt2",
                "non-incremental/QF_UF/NEQ/NEQ027_size10.smt2",
                "non-incremental/QF_UF/SEQ/SEQ004_size7.smt2")
SOURCE_PINS = {
    "archive": "c5cec6881390d2bda18482526b84127f5c13cc7881b02944a7ef5dd1525b46ad",
    "metadata": "ba855e47e1ed88e2e6bb26272e84a20a0e8f0c320adc704b062f4c287e586a54",
    "results": "7abe5cadf800cc84db00506f85176378f714cdaa8c02a0e491059835f5039c58",
    "m08": "e71e4c43e7927fda9ee97f2f1d602bf46ae7c0d27abcbfcf3a617a8447df80ee",
    "m07": "b080d13989a1c90f7bd2b6a683ae136941b8e42b476111ef37fdd335bbc173fd",
}
STATUS = re.compile(rb"(?m)^\s*\(set-info\s+:status\s+(sat|unsat|unknown)\s*\)")



PATHS = {'M07': '${AXIOM_SMT_STATE}/jobs/m07-KgaR2k32/manifest.json', 'ARCHIVE': '${AXIOM_SMT_DATA}/smt-lib-2025-full/non-incremental/QF_UF.tar.zst', 'METADATA': '${AXIOM_SMT_DATA}/smt-comp-2026-qf-bvfp/2026/benchmarks-2026.json.gz', 'RESULTS': '${AXIOM_SMT_DATA}/smt-comp-2026-qf-bvfp/2026/results-sq-2026.json.gz'}


def _configured(name):
    return globals().get(name) or locations.path(PATHS[name])


def __getattr__(name):
    if name in PATHS:
        return _configured(name)
    raise AttributeError(name)


def sha256(path):
    digest = hashlib.sha256()
    with Path(path).open("rb") as source:
        for block in iter(lambda: source.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


def identity(file):
    return "/".join(("non-incremental", "QF_UF", *file["family"], file["name"]))


def safe_identity(value):
    parts = value.split("/")
    return (len(parts) >= 4 and parts[:2] == ["non-incremental", "QF_UF"]
            and parts[-1].endswith(".smt2") and all(part not in ("", ".", "..") for part in parts))


def family(value):
    return "/".join(value.split("/")[2:-1])


def rank(value):
    return hashlib.sha256((SEED + "|" + value).encode()).hexdigest(), value


def archive_members():
    process = subprocess.Popen(["zstd", "-dc", str(_configured("ARCHIVE"))], stdout=subprocess.PIPE,
                               stderr=subprocess.PIPE)
    members = {}
    try:
        with tarfile.open(fileobj=process.stdout, mode="r|") as source:
            for member in source:
                if not member.isfile() or not safe_identity(member.name) or member.name in members:
                    raise ValueError(f"invalid or duplicate archive member: {member.name}")
                members[member.name] = member.size
        if process.wait() != 0:
            raise RuntimeError(process.stderr.read().decode("utf-8", "replace"))
    finally:
        if process.poll() is None:
            process.kill()
            process.wait()
    return members


def source_metadata():
    rows = json.load(gzip.open(_configured("METADATA"), "rt"))["non_incremental"]
    selected = {}
    for row in rows:
        file = row["file"]
        if file["logic"] != "QF_UF":
            continue
        key = identity(file)
        if key in selected or file["incremental"] or row["status"] not in ("sat", "unsat", "unknown"):
            raise ValueError(f"invalid source metadata: {key}")
        selected[key] = row
    return selected


def published_results():
    rows = json.load(gzip.open(_configured("RESULTS"), "rt"))["results"]
    selected = defaultdict(dict)
    for row in rows:
        file = row["file"]
        if (row["track"] != "SingleQuery" or file["incremental"]
                or file["logic"] != "QF_UF" or row["solver"] not in ("cvc5", "z3-BooledASS-base")):
            continue
        key = identity(file)
        if row["solver"] in selected[key]:
            raise ValueError(f"duplicate published result: {key} {row['solver']}")
        value = row.get("wallclock_time")
        if type(value) not in (float, int) or not math.isfinite(value) or value < 0:
            raise ValueError(f"invalid published timing: {key} {row['solver']}")
        selected[key][row["solver"]] = row
    if any(set(solvers) != {"cvc5", "z3-BooledASS-base"} for solvers in selected.values()):
        raise ValueError("incomplete published reference pairs")
    return selected


def size_bin(size, cutoffs):
    return sum(size > cutoff for cutoff in cutoffs)


def difficulty(rows, source_status):
    if rows is None:
        return "unmeasured"
    if source_status == "unknown" or any(row["result"] != source_status for row in rows.values()):
        return "disputed"
    maximum = max(row["wallclock_time"] for row in rows.values())
    return "lt1" if maximum < 1 else "1to10" if maximum < 10 else "ge10"


def select(population, exclusions):
    available = {key: value for key, value in population.items() if key not in exclusions}
    chosen = {}

    def take(label, candidates, count=1):
        for key in sorted((key for key in candidates if key not in chosen), key=rank)[:count]:
            chosen[key] = label

    for name in sorted({row["family"] for row in available.values()}):
        take("family", (key for key, row in available.items() if row["family"] == name))
    for status in ("sat", "unsat"):
        for size in range(4):
            take("status-size", (key for key, row in available.items()
                                 if row["status"] == status and row["size_bin"] == size))
    for level in ("lt1", "1to10", "ge10", "unmeasured"):
        take("difficulty", (key for key, row in available.items()
                            if row["difficulty"] == level), 2)
    families = sorted({row["family"] for row in available.values()})
    while len(chosen) < SAMPLE_COUNT:
        before = len(chosen)
        for name in families:
            if len(chosen) == SAMPLE_COUNT:
                break
            take("round-robin", (key for key, row in available.items() if row["family"] == name))
        if len(chosen) == before:
            raise ValueError("population too small for sample")
    if len(chosen) != SAMPLE_COUNT:
        raise ValueError("sample size drift")
    return chosen


def selected_payloads(wanted, output_dir=None):
    process = subprocess.Popen(["zstd", "-dc", str(_configured("ARCHIVE"))], stdout=subprocess.PIPE,
                               stderr=subprocess.PIPE)
    seen = {}
    try:
        with tarfile.open(fileobj=process.stdout, mode="r|") as source:
            for member in source:
                if member.name not in wanted:
                    continue
                if member.name in seen or not member.isfile():
                    raise ValueError(f"duplicate or invalid selected member: {member.name}")
                data = source.extractfile(member).read()
                status = STATUS.findall(data)
                if len(status) != 1:
                    raise ValueError(f"source status missing or ambiguous: {member.name}")
                seen[member.name] = {
                    "bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
                    "source_status": status[0].decode(),
                }
                if output_dir is not None:
                    target = output_dir / member.name
                    target.parent.mkdir(parents=True, exist_ok=True)
                    target.write_bytes(data)
        if process.wait() != 0:
            raise RuntimeError(process.stderr.read().decode("utf-8", "replace"))
    finally:
        if process.poll() is None:
            process.kill()
            process.wait()
    if set(seen) != set(wanted):
        raise ValueError(f"selected archive members missing: {sorted(set(wanted) - set(seen))}")
    return seen


def reference_job(cases, m08):
    root = locations.path("${AXIOM_SMT_STATE}/jobs/qf-uf-checkpoint-reference-v1")
    prior = {row["solver_id"]: row["request"] for row in m08["requests"][:3]
             if row["solver_id"] in ("cvc5", "z3")}
    requests = []
    for repetition in (1, 2):
        ordered = cases if repetition == 1 else list(reversed(cases))
        for case in ordered:
            solvers = ("cvc5", "z3") if int(case["case_id"][-3:]) % 2 == repetition % 2 else ("z3", "cvc5")
            for solver in solvers:
                run_id = f'{case["case_id"]}-r{repetition}-{solver}'
                cwd = root / "runs" / run_id
                request = dict(prior[solver])
                request["argv"] = [*prior[solver]["argv"][:-1], str(root / "payloads" / case["identity"])]
                request["env"] = {**prior[solver]["env"], "TMPDIR": str(cwd)}
                request.update({"run_id": run_id, "cwd": str(cwd),
                                "output_dir": str(root / "results"), "physical_cores": [0, 1, 2, 3],
                                "wall_seconds": 20, "cpu_seconds": 80,
                                "memory_bytes": 30000000000, "cleanup_seconds": 2,
                                "supervisor_deadline_seconds": 30})
                requests.append({"ordinal": len(requests) + 1, "case_id": case["case_id"],
                                 "case_sha256": case["sha256"], "repetition": repetition,
                                 "solver": solver, "request": request})
    if len(requests) != 272 or len({row["request"]["run_id"] for row in requests}) != 272:
        raise ValueError("reference request schedule drift")
    return {
        "root": str(root), "kind": "reference-only; no Axiom request",
        "comparator_pins": m08["comparator_pins"],
        "adapter_sha256": m08["adapter_revision_sha256"],
        "affinity_shim": m08["affinity_shim"],
        "outer_supervisor": next(pin for pin in m08["pinned_files"]
                                 if pin["path"].endswith("/m06_execute_one.py")),
        "limits": {"per_request_wall_seconds": 20, "per_request_cpu_seconds": 80,
                   "per_request_memory_bytes": 30000000000, "cores": [0, 1, 2, 3],
                   "batch_elapsed_seconds": 7200, "minimum_remaining_to_launch_seconds": 35,
                   "repetitions": 2, "strictly_sequential": True, "no_retries": True},
        "requests": requests,
    }


def build():
    pins = {"archive": _configured("ARCHIVE"), "metadata": _configured("METADATA"), "results": _configured("RESULTS"),
            "m08": M08, "m07": _configured("M07")}
    for name, path in pins.items():
        if sha256(path) != SOURCE_PINS[name]:
            raise ValueError(f"source pin differs: {name}")
    archive = archive_members()
    metadata = source_metadata()
    published = published_results()
    if set(archive) != set(metadata) or len(archive) != 7503 or len(published) != 1104:
        raise ValueError("archive, metadata, or result population drift")
    m08 = locations.resolve_paths(json.loads(M08.read_text()))
    m07 = locations.resolve_paths(json.loads(_configured("M07").read_text()))
    adapters = [pin for pin in m08["pinned_files"]
                if pin["path"].endswith("/tools/bench/run.py")
                or pin["path"].endswith("/tools/bench/exec_solver.py")]
    if len(adapters) != 2 or any(sha256(pin["path"]) != pin["sha256"] for pin in adapters):
        raise ValueError("runner revision differs from audited M08")
    diagnostic = {case["canonical_identity"] for case in m08["cases"]}
    prior = set(m07["join"]["excluded_m04_ids"])
    exclusions = diagnostic | prior
    if len(diagnostic) != 41 or len(prior) != 13 or len(exclusions) != 54:
        raise ValueError("development exclusion population drift")
    if not set(SENTINEL_IDS) <= diagnostic or not exclusions <= set(archive):
        raise ValueError("sentinel or exclusion identity drift")
    ordered_sizes = sorted(archive.values())
    cutoffs = [ordered_sizes[len(ordered_sizes) * i // 4] for i in (1, 2, 3)]
    population = {}
    for key in sorted(archive):
        population[key] = {
            "family": family(key), "status": metadata[key]["status"],
            "size_bin": size_bin(archive[key], cutoffs),
            "difficulty": difficulty(published.get(key), metadata[key]["status"]),
        }
    chosen = select(population, exclusions)
    ordered = sorted(chosen, key=rank)
    payloads = selected_payloads(set(ordered) | set(SENTINEL_IDS))
    m08_cases = {case["canonical_identity"]: case for case in m08["cases"]}
    cases = []
    for index, key in enumerate(ordered + list(SENTINEL_IDS), 1):
        payload = payloads[key]
        if payload["bytes"] != archive[key] or payload["source_status"] != population[key]["status"]:
            raise ValueError(f"selected source metadata differs: {key}")
        if key in SENTINEL_IDS and payload["sha256"] != m08_cases[key]["payload"]["sha256"]:
            raise ValueError(f"sentinel differs from audited M08 original: {key}")
        cases.append({"case_id": f"checkpoint-{index:03d}", "identity": key,
                      "cohort": "sentinel" if key in SENTINEL_IDS else "sample",
                      "selection_slot": chosen.get(key, "depth-limit"),
                      **population[key], "bytes": payload["bytes"], "sha256": payload["sha256"],
                      "published": ({solver: {"result": row["result"],
                                                "wallclock_time": row["wallclock_time"]}
                                     for solver, row in published[key].items()}
                                    if key in published else None)})
    return locations.portable_paths({
        "kind": "QF_UF complete-checkpoint original-byte selection; no timed result",
        "seed": SEED, "sample_size": SAMPLE_COUNT, "sentinel_size": len(SENTINEL_IDS),
        "source": {name: {"path": str(path), "sha256": SOURCE_PINS[name],
                          "bytes": path.stat().st_size} for name, path in pins.items()},
        "source_variant": "SMT-LIB 2025 original archive bytes",
        "published_variant": "SMT-COMP 2026 scrambled inputs; timing labels selection difficulty only",
        "implementation": {
            "selection_py_sha256": sha256(__file__),
            "locations_py_sha256": sha256(locations.__file__),
            "score_py_sha256": sha256(HERE / "score.py"),
            "runner_files": adapters,
        },
        "population": {"archive_count": len(archive), "published_reference_count": len(published),
                       "families": dict(sorted(Counter(row["family"] for row in population.values()).items())),
                       "statuses": dict(sorted(Counter(row["status"] for row in population.values()).items())),
                       "size_cutoffs_bytes": cutoffs,
                       "difficulty": dict(sorted(Counter(row["difficulty"] for row in population.values()).items())),
                       "excluded_development_ids": sorted(exclusions)},
        "selection": {"algorithm": "family one, status x global size quartile one, difficulty two each, then family round robin; SHA-256 seed|identity rank",
                      "sample_case_ids": [case["case_id"] for case in cases if case["cohort"] == "sample"],
                      "sentinel_case_ids": [case["case_id"] for case in cases if case["cohort"] == "sentinel"]},
        "cases": cases,
        "reference_job": reference_job(cases, m08),
    })


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("action", choices=("freeze", "verify", "materialize"))
    parser.add_argument("--output-dir", type=Path)
    args = parser.parse_args()
    if args.action == "materialize":
        if args.output_dir is None:
            parser.error("materialize requires --output-dir")
        frozen = locations.resolve_paths(json.loads(FROZEN.read_text()))
        verify = build()
        if verify != locations.portable_paths(frozen):
            raise ValueError("frozen selection differs")
        if args.output_dir.exists() and any(args.output_dir.iterdir()):
            raise ValueError("materialization output must be empty")
        actual = selected_payloads({case["identity"] for case in frozen["cases"]}, args.output_dir)
        if any(actual[case["identity"]]["sha256"] != case["sha256"] for case in frozen["cases"]):
            raise ValueError("materialized payload differs")
        print(f"materialized {len(actual)} pinned originals at {args.output_dir}")
    elif args.action == "freeze":
        if FROZEN.exists():
            raise ValueError("selection already frozen")
        FROZEN.write_text(json.dumps(build(), indent=2, sort_keys=True) + "\n")
        print(f"frozen {FROZEN}")
    else:
        if build() != json.loads(FROZEN.read_text()):
            raise ValueError("frozen selection differs from source")
        print(f"verified {FROZEN}")


if __name__ == "__main__":
    main()
