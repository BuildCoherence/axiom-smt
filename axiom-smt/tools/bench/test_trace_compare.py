import json
import os
from pathlib import Path
import sys
import tempfile
import time
import unittest

import trace_compare

# Stands in for the solver: the input file names the run's conflicts, answer, the conflict at
# which the candidate's search departs, and whether the process hangs after its trace ends.
FAKE_SOLVER = """#!{python}
import json, os, subprocess, sys, time
args = sys.argv[1:]
trace = next(a.split("=", 1)[1] for a in args if a.startswith("--search-trace="))
budget = int(next(a.split("=", 1)[1] for a in args if a.startswith("--search-trace-conflicts=")))
case = json.loads(open(args[-1]).read())
candidate = "candidate" in sys.argv[0]
if case.get("regrouped_child") and candidate:
    child = subprocess.Popen([sys.executable, "-c", "import os, time; os.setpgid(0, 0); time.sleep(60)"])
    open(case["regrouped_child"], "w").write(str(child.pid))
if case.get("runs_counted"):
    with open(case["runs_counted"], "a") as runs:
        runs.write("run\\n")
    candidate = len(open(case["runs_counted"]).read().split()) >= 2
    case["departs"] = 1
if case.get("no_trace"):
    sys.exit(3)
with open(trace, "w") as out:
    out.write("axiom-smt-search-trace\\t1\\n")
    out.flush()
    if case.get("silent_hang"):
        time.sleep(60)
    state, conflicts, checkpoint = 0, 0, 1
    while conflicts < min(budget, case["conflicts"]):
        conflicts += 1
        departs = candidate and case.get("departs") is not None and conflicts >= case["departs"]
        state = (state * 31 + conflicts + (7 if departs else 0)) % (1 << 64)
        if conflicts == checkpoint:
            out.write(f"checkpoint\\t{{conflicts}}\\t{{2 * conflicts}}\\t{{state:016x}}\\n")
            checkpoint *= 2
            out.flush()
        if conflicts == case.get("silent_hang_after"):
            time.sleep(60)
    reason = "budget" if conflicts == budget else "exit"
    if reason == "exit":
        print(case["answer"] if not candidate else case.get("candidate_answer", case["answer"]))
        sys.stdout.flush()
    out.write(f"end\\t{{reason}}\\t{{2 * conflicts}}\\t{{conflicts}}\\t0\\t0\\t{{state:016x}}\\n")
    out.flush()
if reason == "budget" or case.get("hang"):
    time.sleep(60)
"""


class TraceCompareTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory(dir=os.environ.get("TMPDIR"))
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)
        self.binaries = {}
        for arm in trace_compare.ARMS:
            path = self.root / f"{arm}-solver"
            path.write_text(FAKE_SOLVER.format(python=sys.executable))
            path.chmod(0o755)
            self.binaries[arm] = path

    def case(self, name, **fields):
        path = self.root / f"{name}.smt2"
        path.write_text(json.dumps(fields))
        return str(path)

    def compare_files(self, files, conflicts=16, timeout=20.0, repeats=1):
        listing = self.root / "files.txt"
        listing.write_text("\n".join(files) + "\n")
        out = self.root / "out"
        trace_compare.main([
            "--head", str(self.binaries["head"]), "--candidate", str(self.binaries["candidate"]),
            "--files", str(listing), "--conflicts", str(conflicts), "--timeout", str(timeout),
            "--out", str(out), "--head-repeats", str(repeats),
        ])
        rows = [row.split("\t") for row in (out / "results.tsv").read_text().splitlines()[1:]]
        return {row[0]: row for row in rows}, json.loads((out / "summary.json").read_text())

    def test_parse_trace_reads_complete_rows_under_its_header(self):
        end = "end\tbudget\t4\t2\t0\t0\t00000000000000aa\n"
        self.assertIsNone(trace_compare.parse_trace("other\t1\n" + end))
        self.assertEqual(trace_compare.parse_trace(trace_compare.HEADER + "\ncheckpoint\t1\t2\taa\n"),
                         {"checkpoints": [("1", "2", "aa")], "end": None})
        self.assertIsNone(trace_compare.parse_trace(trace_compare.HEADER + "\nother\t1\n"))
        self.assertEqual(trace_compare.parse_trace(trace_compare.HEADER + "\n" + end[:-1]),
                         {"checkpoints": [], "end": None})
        parsed = trace_compare.parse_trace(trace_compare.HEADER + "\ncheckpoint\t1\t2\taa\n" + end)
        self.assertEqual(parsed["checkpoints"], [("1", "2", "aa")])
        self.assertEqual(parsed["end"], ("budget", "4", "2", "0", "0", "00000000000000aa"))

    def test_budget_ends_the_run_without_waiting_for_the_solver(self):
        file = self.case("long", conflicts=1000)
        started = time.monotonic()
        rows, counts = self.compare_files([file], conflicts=16)
        self.assertLess(time.monotonic() - started, 30)
        self.assertEqual(rows[file][1], "identical")
        self.assertIn("budget,32,16", rows[file][3])
        self.assertEqual(counts, {"identical": 1, "differing": 0, "incomplete": 0, "nondeterministic": 0})

    def test_departure_is_located_between_checkpoints(self):
        file = self.case("departs", conflicts=1000, departs=6)
        rows, counts = self.compare_files([file], conflicts=16)
        self.assertEqual(rows[file][1:3], ["differing", "first difference after conflict 4, by conflict 8"])
        self.assertEqual(counts["differing"], 1)

    def test_an_open_trace_that_already_departs_is_differing(self):
        file = self.case("open", conflicts=1000, departs=3, silent_hang_after=8)
        rows, counts = self.compare_files([file], conflicts=100, timeout=2.0)
        self.assertEqual(rows[file][1:3], ["differing", "first difference after conflict 2, by conflict 4"])
        same = self.case("open-same", conflicts=1000, silent_hang_after=8)
        rows, counts = self.compare_files([same], conflicts=100, timeout=2.0)
        self.assertEqual(rows[same][1:3], ["incomplete", "head timeout rc=-9 without an end row"])

    def test_a_head_that_differs_from_itself_is_nondeterministic(self):
        flaky = self.case("flaky", conflicts=1000, runs_counted=str(self.root / "runs.txt"))
        steady = self.case("steady", conflicts=1000)
        rows, counts = self.compare_files([flaky, steady], conflicts=8, repeats=2)
        self.assertEqual(rows[flaky][1:3], [
            "nondeterministic",
            "head differs from itself: first difference after conflict 0, by conflict 1",
        ])
        self.assertEqual(rows[steady][1], "identical")
        self.assertEqual(counts, {"identical": 1, "differing": 0, "incomplete": 0, "nondeterministic": 1})

    def test_finished_runs_compare_answers(self):
        same = self.case("same", conflicts=3, answer="sat")
        answer = self.case("answer", conflicts=3, answer="sat", candidate_answer="unknown")
        rows, counts = self.compare_files([same, answer], conflicts=16)
        self.assertEqual(rows[same][1:3], ["identical", "exit conflicts=3"])
        self.assertEqual(rows[answer][1:3], ["differing", "answers 'sat' and 'unknown'"])
        self.assertEqual(counts, {"identical": 1, "differing": 1, "incomplete": 0, "nondeterministic": 0})

    def test_missing_end_row_is_incomplete(self):
        crashed = self.case("crashed", no_trace=True, conflicts=1)
        hung = self.case("hung", silent_hang=True, conflicts=1)
        rows, counts = self.compare_files([crashed, hung], timeout=1.0)
        self.assertEqual(rows[crashed][1:3], ["incomplete", "head exited rc=3 without an end row"])
        self.assertEqual(rows[hung][1:3], ["incomplete", "head timeout rc=-9 without an end row"])
        self.assertEqual(counts["incomplete"], 2)

    def test_a_stopped_run_leaves_no_process_in_another_group(self):
        marker = self.root / "child.pid"
        file = self.case("regrouped", conflicts=1000, regrouped_child=str(marker))
        started = time.monotonic()
        rows, _ = self.compare_files([file], conflicts=4)
        self.assertLess(time.monotonic() - started, 30)
        self.assertEqual(rows[file][1], "identical")
        pid = int(marker.read_text())
        deadline = time.monotonic() + 10
        while Path(f"/proc/{pid}").exists() and time.monotonic() < deadline:
            state = Path(f"/proc/{pid}/stat").read_text().rsplit(")", 1)[1].split()[0]
            if state == "Z":
                break
            time.sleep(0.05)
        alive = Path(f"/proc/{pid}").exists() and \
            Path(f"/proc/{pid}/stat").read_text().rsplit(")", 1)[1].split()[0] != "Z"
        self.assertFalse(alive)

    def test_resume_skips_compared_files(self):
        first = self.case("first", conflicts=3, answer="sat")
        self.compare_files([first])
        results = self.root / "out/results.tsv"
        results.write_text(results.read_text().replace("\tidentical\t", "\tdiffering\t"))
        second = self.case("second", conflicts=3, answer="unsat")
        rows, counts = self.compare_files([first, second])
        self.assertEqual(rows[first][1], "differing")
        self.assertEqual(rows[second][1], "identical")
        self.assertEqual(counts, {"identical": 1, "differing": 1, "incomplete": 0, "nondeterministic": 0})


if __name__ == "__main__":
    unittest.main()
