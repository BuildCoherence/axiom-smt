#!/usr/bin/env python3
"""Development benchmark loop for AxiomSMT on SMT-LIB QF_UF.

Runs solvers over an instance set with a per-run wall limit, pinning each run to
one CPU, and appends one TSV row per run. Rows already present for the same
(solver key, instance, variant, timeout) are skipped, so reference solvers run
once. Reports re-score every row at a common wall budget.

Instances are paths relative to the QF_UF root. A variant is `orig` (the SMT-LIB
2025 files) or `scr<seed>` (a copy produced by the SMT-COMP scrambler).
"""

import argparse
import base64
import contextlib
import gzip
import hashlib
import json
import math
import os
import queue
import signal
import shutil
import statistics
import subprocess
import sys
import tempfile
import threading
import time
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from reference_fleet import canonical, classify_output, digest_bytes, digest_file

DATA = Path(os.environ["AXIOM_SMT_DATA"]) if os.environ.get("AXIOM_SMT_DATA") else None
REFERENCE_BINARIES = {
    "cvc5": os.environ.get("AXIOM_BENCH_CVC5", "cvc5"),
    "z3": os.environ.get("AXIOM_BENCH_Z3", "z3"),
    "yices": os.environ.get("AXIOM_BENCH_YICES", "yices-smt2"),
}
HERE = Path(__file__).resolve().parent
REFERENCE_ROWS = HERE / "evidence/qf_uf_reference.tsv.gz"
COLUMNS = ["key", "instance", "variant", "timeout", "result", "wall", "cpu", "maxrss_kb"]
SOLVED = ("sat", "unsat")
BOUNDARY_MARGIN_SECONDS = 1.0
BOUNDARY_REPETITIONS = 2
EXTENDED_TIMEOUT_FACTOR = 2.0
GEOMEAN_WALL_FLOOR_SECONDS = 0.005
AB_EVIDENCE_SCHEMA = "axiom-qbench-ab-v1"


def variant_root(variant):
    value = os.environ.get("AXIOM_SMT_DATA")
    if not value:
        raise SystemExit("AXIOM_SMT_DATA is not set: point it at the dataset root")
    extracted = Path(value) / "extracted"
    if variant == "orig":
        return extracted / "non-incremental/QF_UF"
    if variant.startswith("scr"):
        return extracted / f"scrambled-{variant[3:]}/non-incremental/QF_UF"
    raise SystemExit(f"unknown variant {variant}")


def solver_argv(solver, axiom_bin, path):
    if solver == "cvc5":
        # The SMT-COMP 2026 single-query run script's flags.
        return [REFERENCE_BINARIES["cvc5"], "-L", "smt2.6", "--no-incremental",
                "--no-type-checking", "--no-interactive", "--use-portfolio", str(path)]
    if solver in ("z3", "yices"):
        return [REFERENCE_BINARIES[solver], str(path)]
    if solver == "axiom":
        return [axiom_bin, "--competition", str(path)]
    raise SystemExit(f"unknown solver {solver}")


_status_cache = {}


def expected_status(instance):
    # Scrambled copies drop set-info, so the status always comes from the original file.
    if instance not in _status_cache:
        with open(variant_root("orig") / instance, "rb") as f:
            head = f.read(4096).decode("utf-8", "replace")
        status = "unknown"
        for candidate in SOLVED:
            if f"(set-info :status {candidate})" in head:
                status = candidate
        _status_cache[instance] = status
    return _status_cache[instance]


def family(instance):
    return instance.split("/")[0]


def split_of(instance):
    return "holdout" if hashlib.sha256(instance.encode()).digest()[0] & 1 else "dev"


def parse_answer(stdout):
    for line in stdout.splitlines():
        line = line.strip()
        if line in ("sat", "unsat", "unknown"):
            return line
        if "error" in line.lower():
            return "error"
    return "none"


def require_binary(binary: str) -> None:
    if shutil.which(binary) is None:
        raise SystemExit(f"binary not found or not executable: {binary}")


class LaunchError(RuntimeError):
    pass


def run_on_cpu(solver, key, axiom_bin, instance, variant, timeout, cpu, retain_output=False):
    with contextlib.ExitStack() as resources:
        path = variant_root(variant) / instance
        argv = solver_argv(solver, axiom_bin, path)
        affinity = os.sched_getaffinity(0)
        start = time.perf_counter()
        stderr_file = resources.enter_context(tempfile.TemporaryFile()) if retain_output else None
        try:
            # Linux affinity is per-thread and inherited across fork/exec.
            os.sched_setaffinity(0, {cpu})
            try:
                proc = subprocess.Popen(argv, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                                        stderr=stderr_file if retain_output else subprocess.DEVNULL,
                                        start_new_session=True)
            finally:
                os.sched_setaffinity(0, affinity)
        except OSError as error:
            raise LaunchError(f"launch error: {key} binary {argv[0]} instance {instance}: {error}") from error
        timed_out = threading.Event()

        def kill():
            timed_out.set()
            try:
                os.killpg(proc.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass

        timer = threading.Timer(timeout, kill)
        timer.start()
        with proc.stdout:
            out = proc.stdout.read()
        _, status, usage = os.wait4(proc.pid, 0)
        wall = time.perf_counter() - start
        timer.cancel()
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        proc.returncode = os.waitstatus_to_exitcode(status)
        result = "timeout" if timed_out.is_set() else parse_answer(out.decode("utf-8", "replace"))
        row = {"key": key, "instance": instance, "variant": variant, "timeout": timeout,
               "result": result, "wall": round(wall, 4),
               "cpu": round(usage.ru_utime + usage.ru_stime, 4), "maxrss_kb": usage.ru_maxrss}
        if retain_output:
            stderr_file.seek(0)
            err = stderr_file.read()
            fields = {"returnvalue": proc.returncode}
            if timed_out.is_set():
                fields["terminationreason"] = "walltime"
            classification, answer = classify_output("smt2", out, fields)
            row.update(result=answer if answer is not None else classification,
                       classification=classification, answer=answer,
                       exit_code=proc.returncode, pinned_cpu=cpu, command=argv,
                       stdout=out.decode("utf-8", "replace"), stderr=err.decode("utf-8", "replace"),
                       stdout_sha256=digest_bytes(out), stderr_sha256=digest_bytes(err),
                       stdout_base64=base64.b64encode(out).decode("ascii"),
                       stderr_base64=base64.b64encode(err).decode("ascii"))
        return row


def run_one(solver, key, axiom_bin, instance, variant, timeout, cpus):
    cpu = cpus.get()
    try:
        return run_on_cpu(solver, key, axiom_bin, instance, variant, timeout, cpu)
    finally:
        cpus.put(cpu)


def run_ab_one(key, axiom_bin, instance, variant, timeout, cpu):
    return run_on_cpu("axiom", key, axiom_bin, instance, variant, timeout, cpu, retain_output=True)


def read_rows(paths):
    rows = []
    for path in paths:
        path = Path(path)
        if not path.exists():
            continue
        opener = gzip.open if path.suffix == ".gz" else open
        with opener(path, "rt") as f:
            header = f.readline().rstrip("\n").split("\t")
            for line in f:
                row = dict(zip(header, line.rstrip("\n").split("\t")))
                for field in ("timeout", "wall", "cpu"):
                    row[field] = float(row[field])
                row["maxrss_kb"] = int(row["maxrss_kb"])
                rows.append(row)
    return rows


def append_row(f, row):
    f.write("\t".join(str(row[c]) for c in COLUMNS) + "\n")
    f.flush()


def read_set(path):
    with open(path) as f:
        return [line.strip() for line in f if line.strip() and not line.startswith("#")]


def parse_cpus(spec):
    cpus = []
    for part in spec.split(","):
        lo, _, hi = part.partition("-")
        cpus.extend(range(int(lo), int(hi or lo) + 1))
    return cpus


def ab_order(index, start_order=0):
    return ("base", "candidate") if (index + start_order) % 2 == 0 else ("candidate", "base")


def boundary_row(row, timeout):
    return row["result"] == "timeout" or row["wall"] >= timeout - BOUNDARY_MARGIN_SECONDS


def measure_ab_instance(index, instance, binaries, variant, timeout, extended_timeout,
                        boundary_repetitions, cpu, runner, start_order=0):
    def measure_pair(pair_index, limit):
        return {key: runner(key, binaries[key], instance, variant, limit, cpu)
                for key in ab_order(index + pair_index, start_order)}

    initial = measure_pair(0, timeout)
    boundary = any(boundary_row(initial[key], timeout) for key in binaries)
    lost_solve = ((initial["base"]["result"] in SOLVED) !=
                  (initial["candidate"]["result"] in SOLVED))
    extended = ([measure_pair(repetition + 1, extended_timeout)
                 for repetition in range(boundary_repetitions)] if boundary or lost_solve else [])
    return {"instance": instance, "pinned_cpu": cpu, "initial": initial,
            "initial_order": list(ab_order(index, start_order)), "boundary": boundary,
            "extended": extended,
            "extended_orders": [list(ab_order(index + repetition + 1, start_order))
                                for repetition in range(len(extended))]}


def run_ab_comparison(instances, base_bin, candidate_bin, variant, timeout, extended_timeout,
                      cpu_values, boundary_repetitions=BOUNDARY_REPETITIONS, runner=run_ab_one,
                      start_order=0):
    if timeout <= BOUNDARY_MARGIN_SECONDS:
        raise SystemExit(f"--timeout must exceed the fixed {BOUNDARY_MARGIN_SECONDS:g}s boundary margin")
    if extended_timeout <= timeout:
        raise SystemExit("--extended-timeout must exceed --timeout")
    if boundary_repetitions < 1:
        raise SystemExit("--boundary-repetitions must be at least 1")
    if not cpu_values:
        raise SystemExit("--cpus must name at least one CPU")
    if len(set(cpu_values)) != len(cpu_values):
        raise SystemExit("--cpus must not contain duplicates")
    if start_order not in (0, 1):
        raise SystemExit("--start-order must be 0 or 1")
    if len(set(instances)) != len(instances):
        raise SystemExit("--set must not contain duplicate instances")

    binaries = {"base": base_bin, "candidate": candidate_bin}
    for binary in binaries.values():
        require_binary(binary)

    def measure_shard(shard):
        return [(index, measure_ab_instance(index, instance, binaries, variant, timeout,
                                            extended_timeout, boundary_repetitions,
                                            cpu_values[shard], runner, start_order))
                for index, instance in enumerate(instances) if index % len(cpu_values) == shard]

    with ThreadPoolExecutor(max_workers=len(cpu_values)) as pool:
        batches = list(pool.map(measure_shard, range(len(cpu_values))))
    return [comparison for _, comparison in sorted(item for batch in batches for item in batch)]


def resolved_boundary_rows(comparison):
    rows = {key: [pair[key] for pair in comparison["extended"]]
            for key in ("base", "candidate")}
    statuses = {key: {row["result"] for row in arm_rows} for key, arm_rows in rows.items()}
    if any(len(statuses[key]) != 1 or not statuses[key] <= set(SOLVED) for key in statuses):
        return None
    if statuses["base"] != statuses["candidate"]:
        return None
    expected = comparison.get("expected", "unknown")
    if expected in SOLVED and statuses["base"] != {expected}:
        return None
    return rows


def correct_ab_row(row, expected):
    return (row["result"] in SOLVED and
            (expected not in SOLVED or row["result"] == expected))


def common_ab_instances(comparisons):
    return sorted(comparison["instance"] for comparison in comparisons
                  if all(correct_ab_row(comparison["initial"][key],
                                        comparison.get("expected", "unknown"))
                         for key in ("base", "candidate"))
                  and comparison["initial"]["base"]["result"]
                  == comparison["initial"]["candidate"]["result"])


def ab_geomean(comparisons, instances):
    keep = set(instances)
    ratios = [max(comparison["initial"]["base"]["wall"], GEOMEAN_WALL_FLOOR_SECONDS) /
              max(comparison["initial"]["candidate"]["wall"], GEOMEAN_WALL_FLOOR_SECONDS)
              for comparison in comparisons if comparison["instance"] in keep]
    return math.exp(statistics.mean(math.log(ratio) for ratio in ratios)) if ratios else None


def boundary_noise(comparison, timeout):
    if not comparison["boundary"] or resolved_boundary_rows(comparison) is None:
        return False
    initial = comparison["initial"]
    expected = comparison.get("expected", "unknown")
    for key, other in (("base", "candidate"), ("candidate", "base")):
        if not correct_ab_row(initial[other], expected):
            if initial[other]["result"] != "timeout":
                return False
            if (correct_ab_row(initial[key], expected) and
                    initial[key]["wall"] < timeout - BOUNDARY_MARGIN_SECONDS):
                return False
    return True


def ab_summary(comparisons, timeout):
    common = common_ab_instances(comparisons)
    arms = {}
    for key in ("base", "candidate"):
        rows = [comparison["initial"][key] for comparison in comparisons]
        good = [comparison["initial"][key] for comparison in comparisons
                if correct_ab_row(comparison["initial"][key],
                                  comparison.get("expected", "unknown"))]
        all_rows = [pair[key] for comparison in comparisons
                    for pair in [comparison["initial"], *comparison["extended"]]]
        all_wrong = sum(pair[key]["result"] in SOLVED and not correct_ab_row(
                            pair[key], comparison.get("expected", "unknown"))
                        for comparison in comparisons
                        for pair in [comparison["initial"], *comparison["extended"]])
        arms[key] = {"counts": dict(Counter(row["result"] for row in rows)),
                     "all_counts": dict(Counter(row["result"] for row in all_rows)),
                     "all_wrong": all_wrong,
                     "solved": len(good),
                     "wrong": sum(row["result"] in SOLVED for row in rows) - len(good),
                     "errors": sum(row["result"] in ("crash", "malformed", "error", "none")
                                   for row in rows),
                     "all_wall": sum(row["wall"] for row in all_rows),
                     "all_cpu": sum(row["cpu"] for row in all_rows),
                     "initial_wall": sum(row["wall"] for row in rows),
                     "initial_cpu": sum(row["cpu"] for row in rows),
                     "solved_wall": sum(row["wall"] for row in good),
                     "solved_cpu": sum(row["cpu"] for row in good),
                     "sat": sum(row["result"] == "sat" for row in good),
                     "unsat": sum(row["result"] == "unsat" for row in good)}
    deltas, lost, gained, mismatches, unresolved = [], [], [], [], []
    for comparison in sorted(comparisons, key=lambda item: item["instance"]):
        instance, initial = comparison["instance"], comparison["initial"]
        base, candidate = initial["base"], initial["candidate"]
        expected = comparison.get("expected", "unknown")
        base_good = correct_ab_row(base, expected)
        candidate_good = correct_ab_row(candidate, expected)
        noise = boundary_noise(comparison, timeout)
        if base_good and not candidate_good:
            lost.append(instance)
        if candidate_good and not base_good:
            gained.append(instance)
        measured_rows = [row for pair in [initial, *comparison["extended"]]
                         for row in pair.values()]
        definitive_results = {row["result"] for row in measured_rows if row["result"] in SOLVED}
        wrong = any(row["result"] in SOLVED and not correct_ab_row(row, expected)
                    for row in measured_rows)
        initial_solved = base["result"] in SOLVED or candidate["result"] in SOLVED
        if (wrong or len(definitive_results) > 1 or
                (initial_solved and base["result"] != candidate["result"] and not noise)):
            mismatches.append(instance)
        if comparison["boundary"] and resolved_boundary_rows(comparison) is None:
            unresolved.append(instance)
        deltas.append({"instance": instance, "base_result": base["result"],
                       "candidate_result": candidate["result"],
                       "wall_delta": candidate["wall"] - base["wall"],
                       "cpu_delta": candidate["cpu"] - base["cpu"],
                       "speedup": ab_geomean([comparison], [instance])
                       if instance in common else None,
                       "lost_solve": base_good and not candidate_good,
                       "gained_solve": candidate_good and not base_good,
                       "budget_edge_noise": noise})
    return {"arms": arms, "common_instances": common, "common_count": len(common),
            "geomean_wall_speedup": ab_geomean(comparisons, common),
            "lost_solves": lost, "gained_solves": gained,
            "real_status_mismatches": mismatches, "unresolved_boundaries": unresolved,
            "per_instance_deltas": deltas}


def fixed_population_metrics(repetitions):
    population = sorted(set.intersection(*(set(common_ab_instances(comparisons))
                                          for comparisons in repetitions))) if repetitions else []
    geomeans = [ab_geomean(comparisons, population) for comparisons in repetitions]
    return {"instances": population, "count": len(population), "geomeans": geomeans,
            "median_geomean": statistics.median(geomeans)
            if geomeans and all(value is not None for value in geomeans) else None}


def signed_seconds(value):
    return f"{value:+.4f}s"


def percent_delta(base, candidate):
    if base == 0:
        return "n/a"
    return f"{(candidate - base) / base:+.2%}"


def format_ab_report(comparisons, variant, timeout, extended_timeout):
    comparisons = sorted(comparisons, key=lambda comparison: comparison["instance"])
    boundaries = [comparison for comparison in comparisons if comparison["boundary"]]
    summary = ab_summary(comparisons, timeout)
    mismatches = [comparison for comparison in comparisons
                  if comparison["instance"] in summary["real_status_mismatches"]]
    paired_solved = [comparison for comparison in comparisons
                     if not comparison["boundary"]
                     and comparison["instance"] in summary["common_instances"]]

    lines = [
        f"qbench A/B: instances={len(comparisons)} variant={variant} limit={timeout:.4f}s "
        f"boundary_margin={BOUNDARY_MARGIN_SECONDS:.4f}s extended_limit={extended_timeout:.4f}s",
        f"real status mismatches: {len(mismatches)}",
    ]
    for comparison in mismatches:
        base = comparison["initial"]["base"]
        candidate = comparison["initial"]["candidate"]
        lines.append(
            f"  {comparison['instance']} base={base['result']} wall={base['wall']:.4f}s "
            f"cpu={base['cpu']:.4f}s candidate={candidate['result']} "
            f"wall={candidate['wall']:.4f}s cpu={candidate['cpu']:.4f}s"
        )

    lines.append(f"boundary deltas: {len(boundaries)}")
    for comparison in boundaries:
        rows = resolved_boundary_rows(comparison)
        if rows is None:
            statuses = {
                key: ",".join(row["result"] for row in
                              [pair[key] for pair in comparison["extended"]])
                for key in ("base", "candidate")
            }
            lines.append(
                f"  {comparison['instance']} unresolved base=[{statuses['base']}] "
                f"candidate=[{statuses['candidate']}]"
            )
            continue
        base_cpu = statistics.median(row["cpu"] for row in rows["base"])
        candidate_cpu = statistics.median(row["cpu"] for row in rows["candidate"])
        base_wall = statistics.median(row["wall"] for row in rows["base"])
        candidate_wall = statistics.median(row["wall"] for row in rows["candidate"])
        result = rows["base"][0]["result"]
        lines.append(
            f"  {comparison['instance']} result={result} "
            f"base_cpu_median={base_cpu:.4f}s candidate_cpu_median={candidate_cpu:.4f}s "
            f"cpu_delta={signed_seconds(candidate_cpu - base_cpu)} "
            f"base_wall_median={base_wall:.4f}s candidate_wall_median={candidate_wall:.4f}s "
            f"wall_delta={signed_seconds(candidate_wall - base_wall)}"
        )

    base_cpu = sum(comparison["initial"]["base"]["cpu"] for comparison in paired_solved)
    candidate_cpu = sum(comparison["initial"]["candidate"]["cpu"]
                        for comparison in paired_solved)
    base_wall = sum(comparison["initial"]["base"]["wall"] for comparison in paired_solved)
    candidate_wall = sum(comparison["initial"]["candidate"]["wall"]
                         for comparison in paired_solved)
    lines.extend([
        "total solved-time delta excluding boundary instances: "
        f"paired={len(paired_solved)}",
        f"  cpu base={base_cpu:.4f}s candidate={candidate_cpu:.4f}s "
        f"delta={signed_seconds(candidate_cpu - base_cpu)} "
        f"percent={percent_delta(base_cpu, candidate_cpu)}",
        f"  wall base={base_wall:.4f}s candidate={candidate_wall:.4f}s "
        f"delta={signed_seconds(candidate_wall - base_wall)} "
        f"percent={percent_delta(base_wall, candidate_wall)}",
    ])
    for key, arm in summary["arms"].items():
        lines.append(f"  {key}: solved={arm['solved']} wrong={arm['wrong']} errors={arm['errors']} "
                     f"sat={arm['sat']} unsat={arm['unsat']} counts={arm['counts']} "
                     f"all_wrong={arm['all_wrong']} all_counts={arm['all_counts']} "
                     f"all_wall={arm['all_wall']:.4f}s all_cpu={arm['all_cpu']:.4f}s "
                     f"solved_wall={arm['solved_wall']:.4f}s solved_cpu={arm['solved_cpu']:.4f}s")
    geomean = summary["geomean_wall_speedup"]
    lines.append(f"common solved wall speedup: count={summary['common_count']} "
                 f"geomean={geomean:.6f}" if geomean is not None else
                 "common solved wall speedup: count=0 geomean=n/a")
    lines.append(f"lost solves: {summary['lost_solves']}")
    lines.append(f"gained solves: {summary['gained_solves']}")
    lines.append("per-instance deltas:")
    for delta in summary["per_instance_deltas"]:
        lines.append(f"  {delta['instance']} base={delta['base_result']} "
                     f"candidate={delta['candidate_result']} "
                     f"wall_delta={signed_seconds(delta['wall_delta'])} "
                     f"cpu_delta={signed_seconds(delta['cpu_delta'])} "
                     f"budget_edge_noise={delta['budget_edge_noise']}")
    return "\n".join(lines)


def cmd_ab(args):
    variant_root(args.variant)
    require_binary(args.base_bin)
    require_binary(args.candidate_bin)
    instances = read_set(args.set)
    extended_timeout = (args.extended_timeout if args.extended_timeout is not None
                        else args.timeout * EXTENDED_TIMEOUT_FACTOR)
    configuration = {"set": str(Path(args.set).resolve()), "set_sha256": digest_file(args.set),
                     "instances": instances, "variant": args.variant,
                     "timeout": args.timeout, "extended_timeout": extended_timeout,
                     "boundary_repetitions": args.boundary_repetitions,
                     "boundary_margin": BOUNDARY_MARGIN_SECONDS,
                     "geomean_wall_floor": GEOMEAN_WALL_FLOOR_SECONDS,
                     "cpus": parse_cpus(args.cpus), "start_order": args.start_order,
                     "solver_arguments": ["--competition", "{input}"],
                     "qbench_sha256": digest_file(__file__),
                     "classifier_sha256": digest_file(HERE / "reference_fleet.py"),
                     "python_version": sys.version}
    binaries = {key: {"path": str(Path(shutil.which(path)).resolve()), "sha256": digest_file(shutil.which(path))}
                for key, path in (("base", args.base_bin), ("candidate", args.candidate_bin))}
    inputs = {instance: {"path": str((variant_root(args.variant) / instance).resolve()),
                         "sha256": digest_file(variant_root(args.variant) / instance),
                         "expected": expected_status(instance),
                         "expected_source": str((variant_root("orig") / instance).resolve()),
                         "expected_source_sha256": digest_file(variant_root("orig") / instance)}
              for instance in instances}
    out = open(args.out, "x") if args.out else None
    try:
        comparisons = run_ab_comparison(
            instances, args.base_bin, args.candidate_bin, args.variant, args.timeout,
            extended_timeout, configuration["cpus"], args.boundary_repetitions,
            start_order=args.start_order,
        )
        for comparison in comparisons:
            comparison["expected"] = inputs[comparison["instance"]]["expected"]
        for pin in [*binaries.values(), *inputs.values()]:
            if digest_file(pin["path"]) != pin["sha256"]:
                raise SystemExit(f"pin changed during A/B: {pin['path']}")
        for pin in inputs.values():
            if digest_file(pin["expected_source"]) != pin["expected_source_sha256"]:
                raise SystemExit(f"expected status source changed during A/B: {pin['expected_source']}")
        if digest_file(args.set) != configuration["set_sha256"]:
            raise SystemExit("set changed during A/B")
        evidence = {"schema": AB_EVIDENCE_SCHEMA, "configuration": configuration,
                    "config_sha256": digest_bytes(canonical(configuration)),
                    "binaries": binaries, "inputs": inputs, "comparisons": comparisons,
                    "summary": ab_summary(comparisons, args.timeout)}
        if out is not None:
            json.dump(evidence, out, sort_keys=True, indent=2)
            out.write("\n")
    finally:
        if out is not None:
            out.close()
    print(format_ab_report(comparisons, args.variant, args.timeout, extended_timeout))


def cmd_run(args):
    variant_root(args.variant)
    solvers = args.solvers.split(",")
    for solver in solvers:
        require_binary(solver_argv(solver, args.axiom_bin, Path("."))[0])
    instances = read_set(args.set)
    out_path = Path(args.out)
    done = {(r["key"], r["instance"], r["variant"], r["timeout"]) for r in read_rows([out_path])}
    jobs = []
    for instance in instances:
        for solver in solvers:
            key = f"axiom:{args.tag}" if solver == "axiom" else solver
            if (key, instance, args.variant, args.timeout) not in done:
                jobs.append((solver, key, instance))
    print(f"{len(jobs)} runs ({len(done)} rows already in {out_path})", file=sys.stderr)
    cpus = queue.Queue()
    for cpu in parse_cpus(args.cpus):
        cpus.put(cpu)
    new_file = not out_path.exists()
    wrong = []
    with open(out_path, "a") as out, ThreadPoolExecutor(max_workers=cpus.qsize()) as pool:
        if new_file:
            out.write("\t".join(COLUMNS) + "\n")
        futures = [pool.submit(run_one, s, k, args.axiom_bin, i, args.variant, args.timeout, cpus)
                   for s, k, i in jobs]
        for n, future in enumerate(futures, 1):
            row = future.result()
            append_row(out, row)
            expected = expected_status(row["instance"])
            if row["result"] in SOLVED and expected in SOLVED and row["result"] != expected:
                wrong.append(row)
                print(f"WRONG ANSWER {row}", file=sys.stderr)
            if n % 500 == 0:
                print(f"{n}/{len(jobs)}", file=sys.stderr)
    if wrong:
        print(f"{len(wrong)} WRONG ANSWERS", file=sys.stderr)
        sys.exit(2)


def solved(row):
    expected = expected_status(row["instance"])
    return row["result"] in SOLVED and (expected not in SOLVED or row["result"] == expected)


def cmd_report(args):
    rows = read_rows(args.results + ([] if args.no_reference else [REFERENCE_ROWS]))
    rows = [r for r in rows if r["variant"] == args.variant]
    if args.set:
        keep = set(read_set(args.set))
        rows = [r for r in rows if r["instance"] in keep]
    if args.split:
        rows = [r for r in rows if split_of(r["instance"]) == args.split]
    budget = args.budget
    by = defaultdict(dict)
    for r in rows:
        if r["timeout"] < budget:
            continue
        r = dict(r)
        if r["result"] == "timeout" or r["wall"] > budget:
            r["result"], r["wall"], r["cpu"] = "timeout", budget, budget
        previous = by[r["key"]].get(r["instance"])
        if previous is None or r["timeout"] < previous["timeout"]:
            by[r["key"]][r["instance"]] = r
    keys = args.keys.split(",") if args.keys else sorted(by)
    common = set.intersection(*(set(by[k]) for k in keys)) if keys else set()
    print(f"{len(common)} instances, variant {args.variant}, budget {budget:g}s")
    print(f"{'solver':<24}{'solved':>7}{'wrong':>6}{'error':>6}{'PAR-2':>10}{'time(solved)':>14}")
    for k in keys:
        rs = [by[k][i] for i in common]
        good = [r for r in rs if solved(r)]
        wrong = [r for r in rs if r["result"] in SOLVED and not solved(r)]
        errors = [r for r in rs if r["result"] in ("error", "none")]
        par2 = sum(r["wall"] if solved(r) else 2 * budget for r in rs)
        print(f"{k:<24}{len(good):>7}{len(wrong):>6}{len(errors):>6}{par2:>10.1f}"
              f"{sum(r['wall'] for r in good):>14.1f}")
    print("\nsolved/total and time(solved) per family: " + " | ".join(keys))
    for fam in sorted({family(i) for i in common}):
        instances = [i for i in common if family(i) == fam]
        cells = []
        for k in keys:
            good = [by[k][i] for i in instances if solved(by[k][i])]
            cells.append(f"{len(good)}/{len(instances)} {sum(r['wall'] for r in good):.1f}s")
        print(f"  {fam:<20}" + " | ".join(cells))
    if len(keys) >= 2:
        first = keys[0]
        for other in keys[1:]:
            both = [i for i in common if solved(by[first][i]) and solved(by[other][i])]
            if both:
                ratios = [max(by[first][i]["wall"], 0.005) / max(by[other][i]["wall"], 0.005)
                          for i in both]
                geomean = math.exp(sum(math.log(x) for x in ratios) / len(ratios))
                faster = sum(1 for x in ratios if x < 1)
                print(f"{first} vs {other}: {len(both)} both solved, geomean wall ratio "
                      f"{geomean:.2f}, {first} faster on {faster}")
    if args.slowest:
        k = keys[0]
        worst = sorted(common, key=lambda i: -by[k][i]["wall"])[:args.slowest]
        print(f"\nslowest for {k}:")
        for i in worst:
            print(f"  {by[k][i]['result']:<8}{by[k][i]['wall']:>8.2f}s  " + "  ".join(
                f"{o}={by[o][i]['wall']:.2f}" for o in keys[1:]) + f"  {i}")


def cmd_scramble(args):
    target = variant_root(f"scr{args.seed}")
    require_binary(args.scrambler)
    instances = read_set(args.set)
    source = variant_root("orig")

    def scramble(instance):
        destination = target / instance
        if destination.exists():
            return
        destination.parent.mkdir(parents=True, exist_ok=True)
        with open(source / instance, "rb") as src, open(destination, "wb") as dst:
            try:
                subprocess.run([args.scrambler, "-term_annot", "pattern", "-seed", str(args.seed)],
                               stdin=src, stdout=dst, check=True)
            except OSError as error:
                raise LaunchError(
                    f"launch error: scrambler binary {args.scrambler} instance {instance}: {error}"
                ) from error

    with ThreadPoolExecutor(max_workers=16) as pool:
        list(pool.map(scramble, instances))
    print(f"scrambled {len(instances)} instances into {target}", file=sys.stderr)


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = parser.add_subparsers(dest="command", required=True)
    run = sub.add_parser("run", help="run solvers over a set")
    run.add_argument("--set", required=True, help="file of instance paths relative to QF_UF")
    run.add_argument("--solvers", default="axiom", help="comma list of axiom,cvc5,z3,yices")
    run.add_argument("--tag", default="dev", help="label for the axiom build under test")
    run.add_argument("--axiom-bin", default=str(HERE.parents[1] / "target/release/axiom-smt"))
    run.add_argument("--variant", default="orig")
    run.add_argument("--timeout", type=float, default=10.0)
    run.add_argument("--cpus", default="0-15", help="CPUs to pin runs to, one run per CPU")
    run.add_argument("--out", required=True, help="TSV file to append rows to")
    run.set_defaults(func=cmd_run)
    report = sub.add_parser("report", help="summarize rows at a common budget")
    report.add_argument("results", nargs="*", help="TSV files; the reference rows are added")
    report.add_argument("--set")
    report.add_argument("--split", choices=["dev", "holdout"])
    report.add_argument("--variant", default="orig")
    report.add_argument("--keys", help="comma list of solver keys, first one is compared")
    report.add_argument("--budget", type=float, default=10.0)
    report.add_argument("--slowest", type=int, default=0)
    report.add_argument("--no-reference", action="store_true")
    report.set_defaults(func=cmd_report)
    ab = sub.add_parser(
        "ab",
        help="run a paired base/candidate comparison",
        formatter_class=argparse.RawDescriptionHelpFormatter,
        epilog=(
            "Protocol:\n"
            "  dev: use sets/dev.txt with --variant orig and --timeout 60 for iteration.\n"
            "  comp2026: use sets/comp2026.txt with --variant scr22731074 (the scrambled\n"
            "  corpus holds only comp2026) only after dev; re-run the unsolved residue\n"
            "  at 1200s before a final comparison. qbench is developmental evidence; final\n"
            "  claims require matched BenchExec runs. Choose independent physical CPUs.\n"
            f"  Boundary means timeout or wall time within {BOUNDARY_MARGIN_SECONDS:g}s of the limit."
        ),
    )
    ab.add_argument("--set", required=True, help="file of instance paths relative to QF_UF")
    ab.add_argument("--base-bin", required=True, help="baseline axiom-smt binary")
    ab.add_argument("--candidate-bin", required=True, help="candidate axiom-smt binary")
    ab.add_argument("--variant", default="orig")
    ab.add_argument("--timeout", type=float, default=60.0)
    ab.add_argument("--extended-timeout", type=float,
                    help="boundary remeasurement limit (default: twice --timeout)")
    ab.add_argument("--boundary-repetitions", type=int, default=BOUNDARY_REPETITIONS,
                    help=f"extended paired measurements (default: {BOUNDARY_REPETITIONS})")
    ab.add_argument("--cpus", default="0-15",
                    help="CPUs for concurrent pairs; both arms stay on the same CPU")
    ab.add_argument("--start-order", type=int, choices=[0, 1], default=0,
                    help="invert the first pair order with 1 (default: 0)")
    ab.add_argument("--out", help="unused JSON path for complete pair evidence")
    ab.set_defaults(func=cmd_ab)
    scramble = sub.add_parser("scramble", help="write scrambled copies of a set")
    scramble.add_argument("--set", required=True)
    scramble.add_argument("--seed", type=int, default=22731074)
    scramble.add_argument("--scrambler", required=True, help="SMT-COMP scrambler binary")
    scramble.set_defaults(func=cmd_scramble)
    args = parser.parse_args()
    try:
        args.func(args)
    except LaunchError as error:
        raise SystemExit(str(error)) from error


if __name__ == "__main__":
    main()
