#!/usr/bin/env python3
"""Compare the search traces of two solver binaries file by file.

Each file runs once per binary, one process at a time, with --search-trace and a conflict
budget. A run stops as soon as its trace ends; the solver's own search is unchanged by the
option. Per file the result is identical (same end row, and same answer when both runs
finished under the budget), differing (with the first differing checkpoint), or incomplete
(a run ended without an end row: timeout, crash, or an unwritable trace). With --head-repeats,
head also runs again and a file whose head trace differs from itself is nondeterministic: a route
that steers its search by the clock, which no trace comparison can certify. Results append to
OUT/results.tsv, so an interrupted comparison resumes where it stopped.
"""
import argparse
import json
import os
from pathlib import Path
import shlex
import signal
import subprocess
import time

HEADER = "axiom-smt-search-trace\t1"
ARMS = ("head", "candidate")
COLUMNS = ("file", "verdict", "detail", "head", "candidate")


def parse_trace(text):
    """The checkpoint rows and the end row (None while the trace is open) of a trace, or None
    when the header or a row is malformed."""
    lines = text.split("\n")
    if not lines or lines[0] != HEADER:
        return None
    checkpoints = []
    for line in lines[1:-1]:
        fields = line.split("\t")
        if fields[0] == "checkpoint" and len(fields) == 4:
            checkpoints.append(tuple(fields[1:]))
        elif fields[0] == "end" and len(fields) == 7:
            return {"checkpoints": checkpoints, "end": tuple(fields[1:])}
        else:
            return None
    return {"checkpoints": checkpoints, "end": None}


def first_answer(text):
    for line in text.splitlines():
        if line.strip():
            return line.strip()
    return ""


def available_gib():
    for line in Path("/proc/meminfo").read_text().splitlines():
        if line.startswith("MemAvailable:"):
            return int(line.split()[1]) / (1024 * 1024)
    return 0.0


def wait_for_memory(minimum_gib, poll):
    while minimum_gib and available_gib() < minimum_gib:
        time.sleep(poll)


def session_members(session):
    """Pids whose session is `session`: the run's descendants, even those that changed their
    process group (timeout does)."""
    members = []
    for entry in Path("/proc").iterdir():
        if not entry.name.isdigit():
            continue
        try:
            fields = (entry / "stat").read_text().rsplit(")", 1)[1].split()
        except (OSError, IndexError):
            continue
        if int(fields[3]) == session:
            members.append(int(entry.name))
    return members


def stop_session(session):
    for pid in session_members(session):
        try:
            os.kill(pid, signal.SIGKILL)
        except ProcessLookupError:
            pass


def run_arm(command, trace_path, stdout_path, timeout, poll=0.05):
    """Runs one solver process in its own session and stops the session once its trace reaches
    the budget; a trace that ends at exit leaves the process to finish by itself."""
    trace_path.unlink(missing_ok=True)
    started = time.monotonic()
    with stdout_path.open("wb") as stdout, subprocess.Popen(
            command, stdout=stdout, stderr=subprocess.DEVNULL, start_new_session=True) as process:
        stopped = None
        while process.poll() is None:
            trace = parse_trace(trace_path.read_text()) if trace_path.exists() else None
            if trace is not None and trace["end"] is not None and trace["end"][0] == "budget":
                stopped = "budget"
            elif time.monotonic() - started > timeout:
                stopped = "timeout"
            if stopped:
                break
            time.sleep(poll)
        stop_session(process.pid)
        returncode = process.wait()
        while session_members(process.pid):
            time.sleep(poll)
    trace = parse_trace(trace_path.read_text()) if trace_path.exists() else None
    return {
        "trace": trace,
        "answer": first_answer(stdout_path.read_text("utf-8", "replace")),
        "returncode": returncode,
        "stopped": stopped or "exited",
        "seconds": round(time.monotonic() - started, 3),
    }


def first_difference(left, right):
    for index, (a, b) in enumerate(zip(left["checkpoints"], right["checkpoints"])):
        if a != b:
            previous = left["checkpoints"][index - 1][0] if index else "0"
            return f"first difference after conflict {previous}, by conflict {a[0]}"
    return None


def compare(head, candidate):
    """Verdict and detail for two arm results; a differing common checkpoint decides even when a
    run ended without an end row."""
    left, right = head["trace"], candidate["trace"]
    difference = left is not None and right is not None and first_difference(left, right)
    if difference:
        return "differing", difference
    for arm, result in (("head", head), ("candidate", candidate)):
        if result["trace"] is None or result["trace"]["end"] is None:
            return "incomplete", f"{arm} {result['stopped']} rc={result['returncode']} without an end row"
    if left["end"] != right["end"]:
        shared = min(len(left["checkpoints"]), len(right["checkpoints"]))
        last = left["checkpoints"][shared - 1][0] if shared else "0"
        return "differing", f"first difference after conflict {last}"
    if left["end"][0] == "exit" and head["answer"] != candidate["answer"]:
        return "differing", f"answers {head['answer']!r} and {candidate['answer']!r}"
    return "identical", f"{left['end'][0]} conflicts={left['end'][2]}"


def summary_cell(result):
    trace = result["trace"]
    end = "-" if trace is None or trace["end"] is None else ",".join(trace["end"])
    return f"{result['stopped']};rc={result['returncode']};{result['seconds']}s;{result['answer'] or '-'};{end}"


def done_files(results):
    if not results.exists():
        return set()
    rows = results.read_text().splitlines()[1:]
    return {row.split("\t")[0] for row in rows if row}


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--head", type=Path, required=True)
    parser.add_argument("--candidate", type=Path, required=True)
    parser.add_argument("--files", type=Path, required=True, help="one input path per line")
    parser.add_argument("--conflicts", type=int, required=True, help="trace budget per run")
    parser.add_argument("--timeout", type=float, required=True, help="seconds per run")
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--wrap", default="",
                        help="command prefix per run, e.g. the scoped dev wrapper and taskset")
    parser.add_argument("--solver-args", default="", help="solver options before the trace options, given as --solver-args=...")
    parser.add_argument("--head-repeats", type=int, default=1,
                        help="head runs per file; above 1, a head that differs from itself is reported")
    parser.add_argument("--min-available-gib", type=float, default=0.0,
                        help="wait before each run until MemAvailable reaches this")
    args = parser.parse_args(argv)
    if args.conflicts < 1 or args.head_repeats < 1:
        parser.error("--conflicts and --head-repeats must be positive")
    args.out.mkdir(parents=True, exist_ok=True)
    results = args.out / "results.tsv"
    if not results.exists():
        results.write_text("\t".join(COLUMNS) + "\n")
    finished = done_files(results)
    files = [line.strip() for line in args.files.read_text().splitlines() if line.strip()]
    binaries = {"head": args.head.resolve(), "candidate": args.candidate.resolve()}
    for file in files:
        if file in finished:
            continue
        def run(arm, binary):
            wait_for_memory(args.min_available_gib, 1.0)
            trace_path = args.out / f"{arm}.trace"
            stdout_path = args.out / f"{arm}.stdout"
            command = [*shlex.split(args.wrap), str(binary), *shlex.split(args.solver_args),
                       f"--search-trace={trace_path}", f"--search-trace-conflicts={args.conflicts}", file]
            return run_arm(command, trace_path, stdout_path, args.timeout)

        outcome = {arm: run(arm, binaries[arm]) for arm in ARMS}
        verdict, detail = compare(outcome["head"], outcome["candidate"])
        for _ in range(args.head_repeats - 1):
            repeat, repeat_detail = compare(outcome["head"], run("head-repeat", binaries["head"]))
            if repeat == "differing":
                verdict, detail = "nondeterministic", f"head differs from itself: {repeat_detail}"
                break
        with results.open("a") as output:
            output.write("\t".join((file, verdict, detail, summary_cell(outcome["head"]),
                                    summary_cell(outcome["candidate"]))) + "\n")
    counts = {"identical": 0, "differing": 0, "incomplete": 0, "nondeterministic": 0}
    rows = [row.split("\t") for row in results.read_text().splitlines()[1:] if row]
    selected = set(files)
    for row in rows:
        if row[0] in selected:
            counts[row[1]] += 1
    (args.out / "summary.json").write_text(json.dumps(counts, sort_keys=True) + "\n")
    print(json.dumps(counts, sort_keys=True))


if __name__ == "__main__":
    main()
