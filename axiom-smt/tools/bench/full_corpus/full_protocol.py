#!/usr/bin/env python3
"""Freeze and verify the exact-original five-solver QF_UF campaign template."""

import argparse
from collections import Counter, defaultdict
import hashlib
import json
import math
import os
from pathlib import Path
import subprocess
import sys
import tarfile

HERE = Path(__file__).resolve().parent
CHECKPOINT = HERE.parent / "checkpoint"
sys.path.insert(0, str(CHECKPOINT))
import selection


PACKET = HERE / "full-protocol-template.json"
M08 = HERE.parent / "evidence" / "m08_manifest.json"
QUALIFICATION = CHECKPOINT / "comparator-qualification.json"
QUALIFICATION_EXECUTION = CHECKPOINT / "comparator-qualification-execution.json"
SEED = "axiom-qf-uf-full-originals-2026-09-28-v1"
CASE_COUNT = 7503
PANEL_COUNT = 512
SOLVERS = ("axiom", "cvc5", "z3", "yices2", "opensmt")
CENSUS_SHARDS = 64
PANEL_SHARDS_PER_PASS = 4
PROOF_SHARDS = 16
BASE_REQUEST_COUNT = CASE_COUNT * len(SOLVERS) + 2 * PANEL_COUNT * len(SOLVERS)
BASE_ROOT = "${AXIOM_SMT_STATE}/jobs/qf-uf-full-originals-v1"


def required_root(variable):
    value = os.environ.get(variable)
    if not value:
        raise SystemExit(f"{variable} is not set: point it at the required root")
    return Path(value)


def resolve_paths(value):
    if isinstance(value, dict):
        return {key: resolve_paths(child) for key, child in value.items()}
    if isinstance(value, list):
        return [resolve_paths(child) for child in value]
    if isinstance(value, str):
        for variable in ("AXIOM_SMT_DATA", "AXIOM_SMT_STATE"):
            marker = "${" + variable + "}"
            if marker in value:
                value = value.replace(marker, str(required_root(variable)))
    return value


def portable_paths(value):
    if isinstance(value, dict):
        return {key: portable_paths(child) for key, child in value.items()}
    if isinstance(value, list):
        return [portable_paths(child) for child in value]
    if isinstance(value, str):
        for variable in ("AXIOM_SMT_DATA", "AXIOM_SMT_STATE"):
            configured = os.environ.get(variable)
            if configured and value.startswith(configured.rstrip("/") + "/"):
                return "${" + variable + "}" + value[len(configured.rstrip("/")):]
        segment = "/datasets/axiom-smt/"
        if segment in value:
            return "${AXIOM_SMT_DATA}/" + value.split(segment, 1)[1]
    return value


def rank(label, identity):
    return hashlib.sha256(f"{SEED}|{label}|{identity}".encode()).hexdigest(), identity


def byte_population():
    if selection.sha256(selection.ARCHIVE) != selection.SOURCE_PINS["archive"]:
        raise ValueError("archive hash differs")
    if selection.sha256(selection.METADATA) != selection.SOURCE_PINS["metadata"]:
        raise ValueError("metadata hash differs")
    metadata = selection.source_metadata()
    process = subprocess.Popen(["zstd", "-dc", str(selection.ARCHIVE)],
                               stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    members = {}
    try:
        with tarfile.open(fileobj=process.stdout, mode="r|") as source:
            for member in source:
                identity = member.name
                if (not member.isfile() or not selection.safe_identity(identity)
                        or identity in members or member.size < 0):
                    raise ValueError(f"unsafe or duplicate archive member: {identity}")
                payload = source.extractfile(member).read()
                source_status = selection.STATUS.findall(payload)
                if len(source_status) != 1 or identity not in metadata:
                    raise ValueError(f"missing or ambiguous metadata/status: {identity}")
                if (len(payload) != member.size or
                        source_status[0].decode() != metadata[identity]["status"]):
                    raise ValueError(f"archive size/status differs: {identity}")
                members[identity] = {"identity": identity, "family": selection.family(identity),
                                     "status_label": metadata[identity]["status"],
                                     "bytes": member.size,
                                     "sha256": hashlib.sha256(payload).hexdigest()}
        if process.wait() != 0:
            raise RuntimeError(process.stderr.read().decode("utf-8", "replace"))
    finally:
        if process.poll() is None:
            process.kill()
            process.wait()
        process.stdout.close()
        process.stderr.close()
    if len(members) != CASE_COUNT or set(members) != set(metadata):
        raise ValueError("archive/metadata population differs")
    sizes = sorted(row["bytes"] for row in members.values())
    cutoffs = [sizes[len(sizes) * i // 4] for i in (1, 2, 3)]
    cases = []
    for ordinal, identity in enumerate(sorted(members, key=lambda key: rank("population", key)), 1):
        row = members[identity]
        cases.append({"case_id": f"full-{ordinal:05d}", **row,
                      "size_bin": selection.size_bin(row["bytes"], cutoffs)})
    return cases, cutoffs


def family_quotas(cases):
    counts = Counter(row["family"] for row in cases)
    exact = {name: PANEL_COUNT * count / len(cases) for name, count in counts.items()}
    quotas = {name: max(1, math.floor(value)) for name, value in exact.items()}
    while sum(quotas.values()) > PANEL_COUNT:
        name = max((name for name in counts if quotas[name] > 1),
                   key=lambda key: (quotas[key] - exact[key], key))
        quotas[name] -= 1
    while sum(quotas.values()) < PANEL_COUNT:
        name = max(counts, key=lambda key: (exact[key] - quotas[key], key))
        quotas[name] += 1
    if sum(quotas.values()) != PANEL_COUNT:
        raise ValueError("panel family quotas differ")
    return quotas


def panel_selection(cases):
    quotas = family_quotas(cases)
    by_family = defaultdict(list)
    by_identity = {}
    for case in cases:
        by_family[case["family"]].append(case)
        by_identity[case["identity"]] = case
    selected = {}
    for name in sorted(by_family):
        first = min(by_family[name], key=lambda row: rank("panel", row["identity"]))
        selected[first["identity"]] = first
    for status in ("sat", "unsat"):
        for size in range(4):
            if any(row["status_label"] == status and row["size_bin"] == size
                   for row in selected.values()):
                continue
            candidates = [row for row in cases if row["status_label"] == status
                          and row["size_bin"] == size and row["identity"] not in selected
                          and sum(item["family"] == row["family"] for item in selected.values())
                          < quotas[row["family"]]]
            if not candidates:
                raise ValueError(f"panel cannot cover status/size {status}/{size}")
            chosen = min(candidates, key=lambda row: rank("panel", row["identity"]))
            selected[chosen["identity"]] = chosen
    for name in sorted(by_family):
        count = sum(row["family"] == name for row in selected.values())
        for row in sorted(by_family[name], key=lambda item: rank("panel", item["identity"])):
            if count == quotas[name]:
                break
            if row["identity"] not in selected:
                selected[row["identity"]] = row
                count += 1
    if len(selected) != PANEL_COUNT or Counter(row["family"] for row in selected.values()) != quotas:
        raise ValueError("panel count/quota differs")
    return sorted(selected.values(), key=lambda row: rank("panel-order", row["identity"])), quotas


def solver_pair_order(case_id, pass_number):
    offset = int(case_id[-5:]) % len(SOLVERS)
    rotated = list(SOLVERS[offset:]) + list(SOLVERS[:offset])
    return list(reversed(rotated)) if pass_number == 2 else rotated


def shard_rows(cases, stage, pass_number, shard_count, shard_offset):
    rows = []
    for index, case in enumerate(cases):
        shard = shard_offset + index * shard_count // len(cases)
        for solver in solver_pair_order(case["case_id"], pass_number):
            rows.append({"ordinal": 0, "run_id": f'{case["case_id"]}-p{pass_number}-{solver}',
                         "case_id": case["case_id"], "solver": solver, "stage": stage,
                         "pass": pass_number, "shard": f"base-{shard:03d}"})
    return rows


def schedule(cases, panel):
    rows = shard_rows(cases, "census", 1, CENSUS_SHARDS, 0)
    rows += shard_rows(list(reversed(panel)), "panel", 2, PANEL_SHARDS_PER_PASS, CENSUS_SHARDS)
    rows += shard_rows(panel, "panel", 3, PANEL_SHARDS_PER_PASS,
                       CENSUS_SHARDS + PANEL_SHARDS_PER_PASS)
    for ordinal, row in enumerate(rows, 1):
        row["ordinal"] = ordinal
    if len(rows) != BASE_REQUEST_COUNT or len({row["run_id"] for row in rows}) != len(rows):
        raise ValueError("base request IDs differ")
    proof = [{"case_id": case["case_id"],
              "unsat_run_id": f'{case["case_id"]}-unsat-proof',
              "sat_run_id": f'{case["case_id"]}-sat-model',
              "shard": f'validate-{int(case["case_id"][-5:]) % PROOF_SHARDS:02d}'}
             for case in cases]
    return rows, proof


def shard_manifest(rows):
    shards = []
    for row in rows:
        if not shards or shards[-1]["shard"] != row["shard"]:
            shards.append({"shard": row["shard"], "stage": row["stage"],
                           "pass": row["pass"], "first_run_id": row["run_id"],
                           "last_run_id": row["run_id"], "first_ordinal": row["ordinal"],
                           "last_ordinal": row["ordinal"], "request_count": 0,
                           "one_lane": 0, "two_lane": int(row["shard"][-3:]) % 2})
        current = shards[-1]
        current["request_count"] += 1
        current["last_ordinal"] = row["ordinal"]
        current["last_run_id"] = row["run_id"]
    if len(shards) != CENSUS_SHARDS + 2 * PANEL_SHARDS_PER_PASS:
        raise ValueError("shard count differs")
    return shards


def template():
    cases, cutoffs = byte_population()
    panel, quotas = panel_selection(cases)
    rows, validation = schedule(cases, panel)
    m08 = json.loads(M08.read_text())
    qualification = json.loads(QUALIFICATION.read_text())
    qual_execution = json.loads(QUALIFICATION_EXECUTION.read_text())
    if not qual_execution["all_accepted"] or qual_execution["packet_sha256"] != selection.sha256(QUALIFICATION):
        raise ValueError("qualified comparator packet differs")
    m08_requests = {solver: next(row["request"] for row in m08["requests"]
                                 if row["solver_id"] == solver)
                    for solver in ("axiom", "cvc5", "z3")}
    comparator_argv = {solver: [*m08_requests[solver]["argv"][:-1], "{original_file}"]
                       for solver in ("cvc5", "z3")}
    comparator_argv.update({solver: qualification["comparators"][solver]["argv"]
                            for solver in ("yices2", "opensmt")})
    first = m08_requests["axiom"]["env"]
    packet = {
        "schema": "axiom-qf-uf-full-original-protocol-template-v1",
        "kind": "frozen template; no candidate result or timing",
        "seed": SEED,
        "source_variant": "exact SMT-LIB 2025 non-incremental/QF_UF originals; no scramble",
        "source": {key: {"path": str(path), "sha256": selection.SOURCE_PINS[key],
                         "bytes": path.stat().st_size}
                   for key, path in (("archive", selection.ARCHIVE), ("metadata", selection.METADATA))},
        "implementation": {"generator_sha256": selection.sha256(__file__),
                           "selection_sha256": selection.sha256(selection.__file__),
                           "qualification_driver_sha256": selection.sha256(
                               CHECKPOINT / "comparator_qualification.py")},
        "cutoffs_bytes": cutoffs,
        "population": {"cases": len(cases), "families": dict(sorted(Counter(c["family"] for c in cases).items())),
                       "status_labels": dict(sorted(Counter(c["status_label"] for c in cases).items())),
                       "size_bins": {str(key): value for key, value in sorted(
                           Counter(c["size_bin"] for c in cases).items())}},
        "cases": cases,
        "panel": {"algorithm": "minimum one per family; start at max(1,floor(512*family_count/7503)), remove seats from greatest quota-minus-exact or fill greatest exact-minus-quota until 512; then cover missing status/size cells within quotas and fill each quota by SHA-256 seed|panel|identity rank; order by SHA-256 seed|panel-order|identity",
                  "family_quotas": dict(sorted(quotas.items())),
                  "case_ids": [case["case_id"] for case in panel]},
        "comparators": {"m08_sha256": selection.sha256(M08),
                        "m08_binary_closure": m08["comparator_pins"],
                        "qualification_sha256": selection.sha256(QUALIFICATION),
                        "qualification_execution_sha256": selection.sha256(QUALIFICATION_EXECUTION),
                        "qualified_binaries": qualification["comparators"],
                        "qualified_closure": qual_execution["closure"]},
        "request_template": {
            "root": BASE_ROOT, "solver_order": list(SOLVERS),
            "argv": {"axiom": ["{axiom_default_binary}", "--competition", "{original_file}"],
                     **comparator_argv},
            "cwd": f"{BASE_ROOT}/runs/{{run_id}}",
            "output_dir": f"{BASE_ROOT}/results",
            "original_file": f"{BASE_ROOT}/payloads/{{identity}}",
            "env": {"HOME": "{cwd}", "LANG": "C", "LC_ALL": "C",
                    "PATH": first["PATH"], "TMPDIR": "{cwd}"},
            "stdin": "closed EOF", "raw_stdout_stderr": "retain separately and tool.output combined",
            "runner_contract": "existing axiom-smt/tools/bench/run.py and exec_solver.py; final hashes in census packet"},
        "base_limits": {"wall_seconds": 20, "cpu_seconds": 80, "memory_bytes": 30_000_000_000,
                        "physical_cores_per_lane": 4, "outer_seconds": 30,
                        "cleanup_seconds": 2, "max_invocation_allocation_seconds": 35,
                        "per_shard_wall_seconds": 23_000,
                        "whole_campaign_wall_seconds": 1_500_000,
                        "max_reserved_invocations": BASE_REQUEST_COUNT},
        "topology": {"one_lane": ["{core0}", "{core1}", "{core2}", "{core3}"],
                     "two_lanes": [["{core0}", "{core1}", "{core2}", "{core3}"],
                                   ["{core4}", "{core5}", "{core6}", "{core7}"]],
                     "one_lane_shards": "all shards in ascending number on lane 0",
                     "two_lane_shards": "base shard number mod 2; within each lane ascending",
                     "two_lane_required": "two disjoint four-distinct-physical-core sets, owned descendant affinity/accounting and <=60,000,000,000B aggregate allowance",
                     "preflight": "choose one or two lanes before first reservation; record topology, effective affinity, delegated controllers, parent limits, host load and shared-host isolation caveat"},
        "schedule": {"base_request_count": BASE_REQUEST_COUNT,
                     "census_request_count": CASE_COUNT * len(SOLVERS),
                     "panel_request_count": 2 * PANEL_COUNT * len(SOLVERS),
                     "census_shards": CENSUS_SHARDS, "panel_shards_per_pass": PANEL_SHARDS_PER_PASS,
                     "pass_order": "census seeded population order; panel pass 2 reverse panel case order and reverse each five-solver order; panel pass 3 forward panel order and forward five-solver order",
                     "shard_barrier": "finish census before panel pass 2, finish panel pass 2 before panel pass 3; no shard crosses a pass",
                     "shards": shard_manifest(rows),
                     "rows": rows},
        "validation": {"predicate": "one conditional request per exact original, keyed only to its completed census Axiom answer: valid UNSAT selects UNSAT proof, valid SAT selects SAT model, UNKNOWN/error/time/memory/crash selects none; panel repeats supply disagreement/variance evidence without consuming another validation ID",
                       "max_requests": CASE_COUNT, "shards": PROOF_SHARDS,
                       "conditional_rows": validation,
                       "unsat_stage_ids": ["{unsat_run_id}-produce", "{unsat_run_id}-gate",
                                             "{unsat_run_id}-external-check"],
                       "sat_stage_ids": ["{sat_run_id}-produce", "{sat_run_id}-original-model-check"],
                       "artifact_binding": "exact original SHA-256, default census run ID, result, final proof/model binary and validator pins; a conflicting panel answer is a separate correctness finding requiring audit and is never silently overridden by the census certificate",
                       "limits": {"original_input_bytes": 16_000_000, "artifact_output_bytes": 4_000_000_000,
                                  "each_stage_memory_bytes": 30_000_000_000,
                                  "each_stage_physical_cores": 4,
                                  "proof_production_wall_seconds": 1200,
                                  "proof_production_cpu_seconds": 4800,
                                  "proof_gate_wall_seconds": 600,
                                  "proof_gate_cpu_seconds": 2400,
                                  "proof_external_check_wall_seconds": 1200,
                                  "proof_external_check_cpu_seconds": 4800,
                                  "model_production_wall_seconds": 1200,
                                  "model_production_cpu_seconds": 4800,
                                  "model_original_check_wall_seconds": 1200,
                                  "model_original_check_cpu_seconds": 4800,
                                  "per_validation_outer_wall_seconds": 3100,
                                  "per_validation_outer_cpu_seconds": 12_000,
                                  "whole_validation_wall_seconds": 23_270_000,
                                  "whole_validation_cpu_seconds": 90_036_000,
                                  "max_reserved_validation_requests": CASE_COUNT},
                       "evidence_rule": "independent original-byte model check for SAT; internally gated plus externally checked original proof for UNSAT; incomplete, unavailable, uncheckable or invalid remains unvalidated; all validation cost separate from base race"},
        "classification": {
            "layers": ["execution", "protocol", "logical", "validation"],
            "execution_values": ["completed", "protocol_error", "timeout", "memout", "crash",
                                 "invalid_harness", "reserved_unfinished", "unstarted"],
            "protocol_values": ["status", "unsupported", "error", "mixed", "malformed",
                                "missing_header", "not_executed"],
            "logical_values": ["sat", "unsat", "unknown", "none"],
            "validation_values": ["valid_original_model", "valid_original_proof",
                                  "unvalidated", "invalid_model", "invalid_proof", "not_scheduled"],
            "valid_answer": "zero-exit, valid accounting and tool header, exactly one sat/unsat/unknown line, no error or other output",
            "pure_unsupported": "only a recognized unsupported diagnostic and no status; finished unsolved",
            "pure_solver_error": "only a recognized error diagnostic and no status; finished unsolved",
            "other_finished_unsolved": ["unknown", "timeout", "memout", "crash"],
            "invalid": ["malformed output", "mixed status/error", "missing accounting", "invalid harness", "scope escape"],
            "missing": ["reserved-unfinished", "unstarted"],
            "source_status": "metadata label, never a validated answer",
            "comparator_convention": "all five solvers must supply a zero-exit single status for a solve; pure unsupported is one or more exact unsupported lines; pure error is one or more SMT-LIB (error string) lines; response and exit are parsed independently; no wrapper response filtering"},
        "scoring": {
            "order": ["valid answer disagreement", "solved coverage", "all-case PAR-2", "validated-case PAR-2", "paired wall/cpu/peak memory", "family/size/status-label strata"],
            "disagreement": "on each original, any valid SAT and valid UNSAT from census or panel is a solver disagreement; a valid answer unlike the source status label is a separate label conflict, not proof of solver error",
            "denominators": "all 7,503 census originals per solver and each 512-case panel pass; validated subset and paired subset explicitly count and identify cases; an invalid or unstarted request makes the corresponding aggregate incomplete rather than reducing its denominator",
            "par2": "provisional all-case PAR-2 costs observed wall seconds for valid SAT/UNSAT and 40 seconds for valid finished unsolved; validated-case PAR-2 costs observed wall only for independently validated matching SAT/UNSAT and 40 seconds for valid finished unsolved; contrary answers stay disagreement, never a validated solve; invalid/missing accounting gets no synthetic PAR-2",
            "ambiguous_status": "counts in all-case denominator; valid solver SAT/UNSAT counts as provisional reported coverage but not validated coverage or validated PAR-2 without independent original-byte evidence; disagreement remains visible and blocks winner claims",
            "unsupported": "validly accounted pure unsupported is finished unsolved, receives 40 seconds; malformed or status-plus-error invalidates the request",
            "censoring": "report timeout/memout/error/unknown counts, raw wall/cpu/memory, spent unfinished and unstarted separately; paired timing uses only identical originals with two valid matching SAT/UNSAT answers, naming its denominator; never compute a ratio on unpaired solves",
            "validation": "SAT needs independent original-byte satisfying model, UNSAT needs original proof checked externally; comparator consensus only agreement"},
        "continuation": "append and fsync reservation before launch; spent ID never replayed; on invalid harness or exhausted shard/job budget stop; only unstarted suffix in a separately frozen finite continuation after ledger audit; completed unsolved outcomes permit next ID",
        "early_stop": "valid solver disagreement is quarantined and audited while the frozen campaign continues; no speed winner claim until adjudication. Confirmed Axiom false SAT/UNSAT stops new Axiom reservations and leaves them visibly unstarted; invalid accounting/scope stops the affected shard and all launches pending repair",
        "uninstantiated": ["axiom_default_source_sha256", "axiom_default_binary_sha256",
                           "axiom_proof_source_sha256", "axiom_proof_binary_sha256",
                           "runner_sha256", "scorer_sha256", "launcher_sha256",
                           "proof_validator_sha256", "model_validator_sha256", "selected_lane_and_physical_cores"],
        "materialization_gate": "census bead .6.53 must bind all uninstantiated pins and literal argv/env/cwd before first reservation or candidate timing without changing IDs, originals, schedule, limits or scoring",
    }
    if (len(panel) != PANEL_COUNT or len(rows) != BASE_REQUEST_COUNT
            or max(case["bytes"] for case in cases) > packet["validation"]["limits"]["original_input_bytes"]):
        raise ValueError("population exceeds frozen bounds")
    return portable_paths(packet)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("freeze", "verify"))
    args = parser.parse_args()
    generated = template()
    if args.action == "freeze":
        if PACKET.exists():
            raise ValueError("template already frozen")
        PACKET.write_text(json.dumps(generated, sort_keys=True, separators=(",", ":")) + "\n")
    elif json.loads(PACKET.read_text()) != generated:
        raise ValueError("frozen template differs from exact sources or algorithm")
    print(f"{args.action}: {PACKET}; {len(generated['cases'])} cases; "
          f"{len(generated['schedule']['rows'])} base requests")


if __name__ == "__main__":
    main()
