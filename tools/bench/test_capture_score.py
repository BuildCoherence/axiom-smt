import gzip
import hashlib
import json
import math
import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest import mock

sys.path.insert(0, str(Path(__file__).parent))

import best_overall_score as scorer  # noqa: E402
import capture_score as capture  # noqa: E402
import headline_metrics as metrics  # noqa: E402
import verify_best_overall_2026 as official  # noqa: E402


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


FILES = {
    "non-incremental/QF_UF/a.smt2": ("QF_Equality", "QF_UF", "sat"),
    "non-incremental/QF_UF/b.smt2": ("QF_Equality", "QF_UF", "unsat"),
    "non-incremental/QF_BV/c.smt2": ("QF_Bitvec", "QF_BV", "sat"),
    "non-incremental/QF_BV/d.smt2": ("QF_Bitvec", "QF_BV", None),
}


class SyntheticCapture:
    """A complete capture on disk: config, job file, list, journal and raw artifacts."""

    def __init__(self, root: Path, answers: dict[tuple[str, str, int], tuple[str, str | None, float]]):
        self.root = root
        self.run = root / "run"
        self.run.mkdir()
        listed = ["division\tlogic\tpath\tinput_sha256\texpected"]
        inputs = {}
        for path, (division, logic, expected) in FILES.items():
            digest = sha(path.encode())
            listed.append(f"{division}\t{logic}\t{path}\t{digest}\t{expected or 'unknown'}")
            inputs[path] = {"division": division, "logic": logic, "expected": expected, "sha256": digest}
        self.list = root / "list.tsv"
        self.list.write_text("\n".join(listed) + "\n")
        self.jobs = []
        for (solver, path, rep), _ in sorted(answers.items()):
            division, logic, _ = FILES[path]
            phase = capture.SESSION_PHASE
            key = sha(f"{solver}{path}{rep}".encode())
            self.jobs.append({"division": division, "job_key": key, "logic": logic, "path": path,
                              "phase": phase, "rep": rep, "solver": solver})
        self.jobs_path = root / "jobs.jsonl"
        self.jobs_path.write_text("".join(json.dumps(job) + "\n" for job in self.jobs))
        self.config = {"schema": capture.CAPTURE_SCHEMA, "run_kind": "full", "inputs": inputs,
                       "job_sha256": capture.digest(self.jobs_path), "list_sha256": capture.digest(self.list),
                       "solvers": {"axiom-smt": {"binary_sha256": "a" * 64},
                                   "Yices2": {"binary_sha256": "b" * 64}}}
        events = []
        for job in self.jobs:
            status, logical, wall = answers[(job["solver"], job["path"], job["rep"])]
            events += self.attempt(job, 1, status, logical, wall)
        self.write_journal(events)

    def attempt(self, job, number, status, logical, wall, event="done", reason=None):
        name = f"j{job['job_key'][:24]}-a{number}--{job['solver']}"
        directory = self.run / name
        directory.mkdir()
        argv = ["solver", f"/inputs/{job['path']}"]
        raw = [logical] if logical in scorer.ANSWERED else []
        files = {
            "request.json": json.dumps({"argv": argv}),
            "qualification.json": json.dumps({
                "capture": {k: job[k] for k in ("job_key", "solver", "rep", "phase", "division", "logic")},
                "status": status, "logical": logical, "raw_logical_answers": raw,
                "cpu_seconds": wall, "wall_seconds": wall, "peak_memory_bytes": 1000,
                "request": {"argv": argv, "input_sha256": self.config_input(job["path"]),
                            "binary_sha256": ("a" if job["solver"] == "axiom-smt" else "b") * 64}}),
            "tool.output": "header\n" + (f"{logical}\n" if logical else ""),
            "result.json": "{}", "runner.identity": "x", "runner.stderr": "", "runner.stdout": "",
            "tool.cgroup": "cg"}
        for file, text in files.items():
            (directory / file).write_text(text)
        done = {"event": event, "job_key": job["job_key"], "attempt": number, "directory": name,
                "status": status, "ended_at": "2026-11-28T03:00:00+00:00",
                "artifacts": {file: sha(text.encode()) for file, text in files.items()}}
        if reason:
            done["reason"] = reason
        pending = {"event": "pending", "job_key": job["job_key"], "attempt": number, "directory": name,
                   "started_at": "2026-11-28T02:00:00+00:00"}
        return [pending, done]

    def config_input(self, path):
        return sha(path.encode())

    def write_journal(self, events):
        (self.run / "attempts.jsonl").write_text("".join(json.dumps(e) + "\n" for e in events))

    def journal(self):
        return [json.loads(line) for line in (self.run / "attempts.jsonl").read_text().splitlines()]

    def verify(self):
        return capture.verify_capture(self.run, self.config, capture.read_jobs(self.jobs_path, self.config),
                                      capture.read_list(self.list, self.config))


ALL_DECIDED = {
    ("axiom-smt", "non-incremental/QF_UF/a.smt2", 1): ("completed", "sat", 1.0),
    ("axiom-smt", "non-incremental/QF_UF/b.smt2", 1): ("completed", "unsat", 1.0),
    ("axiom-smt", "non-incremental/QF_BV/c.smt2", 1): ("timeout", None, 25.0),
    ("axiom-smt", "non-incremental/QF_BV/d.smt2", 1): ("completed", "sat", 2.0),
    ("Yices2", "non-incremental/QF_UF/a.smt2", 1): ("completed", "sat", 0.5),
    ("Yices2", "non-incremental/QF_UF/b.smt2", 1): ("completed", "unsat", 0.5),
    ("Yices2", "non-incremental/QF_BV/c.smt2", 1): ("completed", "unsat", 0.5),
    ("Yices2", "non-incremental/QF_BV/d.smt2", 1): ("malformed", None, 0.1),
}


class CaptureRefusalTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.capture = SyntheticCapture(Path(self.tmp.name), ALL_DECIDED)

    def tearDown(self):
        self.tmp.cleanup()

    def test_complete_capture_verifies_every_artifact(self):
        results, hashes = self.capture.verify()
        self.assertEqual(len(results), len(ALL_DECIDED))
        self.assertEqual(hashes, 8 * len(ALL_DECIDED))

    def test_partial_capture_is_refused(self):
        self.capture.write_journal(self.capture.journal()[:-1])
        with self.assertRaisesRegex(capture.CaptureRefused, "partial capture"):
            self.capture.verify()

    def test_altered_artifact_is_refused(self):
        event = self.capture.journal()[1]
        (self.capture.run / event["directory"] / "tool.output").write_text("tampered\n")
        with self.assertRaisesRegex(capture.CaptureRefused, "artifact hash differs"):
            self.capture.verify()

    def test_unjournaled_artifact_is_refused(self):
        event = self.capture.journal()[1]
        (self.capture.run / event["directory"] / "extra.log").write_text("late")
        with self.assertRaisesRegex(capture.CaptureRefused, "artifact set differs"):
            self.capture.verify()

    def test_harness_fault_is_refused(self):
        events = self.capture.journal()
        events[1]["event"] = "fault"
        events[1]["reason"] = "supervisor deadline"
        self.capture.write_journal(events)
        with self.assertRaisesRegex(capture.CaptureRefused, "harness fault"):
            self.capture.verify()

    def test_interrupted_attempt_with_completed_retry_verifies(self):
        events = self.capture.journal()
        job = self.capture.jobs[0]
        first = [e for e in events if e["job_key"] == job["job_key"]]
        rest = [e for e in events if e["job_key"] != job["job_key"]]
        first[1]["event"] = "fault"
        first[1]["reason"] = capture.INTERRUPTED
        retry = self.capture.attempt(job, 2, *ALL_DECIDED[(job["solver"], job["path"], job["rep"])])
        self.capture.write_journal(first + retry + rest)
        results, _ = self.capture.verify()
        self.assertEqual(len(results), len(ALL_DECIDED))

    def test_changed_list_is_refused(self):
        self.capture.list.write_text(self.capture.list.read_text() + "\n")
        with self.assertRaisesRegex(capture.CaptureRefused, "list sha256"):
            self.capture.verify()

    def test_ambiguous_raw_answer_is_refused(self):
        event = self.capture.journal()[1]
        directory = self.capture.run / event["directory"]
        (directory / "tool.output").write_text("sat\nunsat\n")
        events = self.capture.journal()
        events[1]["artifacts"]["tool.output"] = capture.digest(directory / "tool.output")
        self.capture.write_journal(events)
        with self.assertRaisesRegex(capture.CaptureRefused, "raw answer"):
            self.capture.verify()

    def test_private_paths_never_reach_committed_files(self):
        with self.assertRaises(capture.CaptureRefused):
            capture.reject_private({"rows": ["non-incremental/x", "/data/x"]})
        with self.assertRaises(capture.CaptureRefused):
            capture.reject_private({"note": "~/evidence"})
        capture.reject_private({"rows": ["non-incremental/x"], "n": 1})


SIZES = {"QF_Equality": {"QF_UF": 2}, "QF_Bitvec": {"QF_BV": 100}}


class WrongAnswerScoringTest(unittest.TestCase):
    def rows(self, answers):
        with tempfile.TemporaryDirectory() as tmp:
            synthetic = SyntheticCapture(Path(tmp), answers)
            results, _ = synthetic.verify()
            return capture.build_rows(results, synthetic.config)

    def test_compared_wrong_answer_scores_negative_under_official_rules(self):
        rows = self.rows(ALL_DECIDED)
        wrong = [r for r in rows if r["verdict"] == "wrong"]
        self.assertEqual([(r["solver"], r["path"]) for r in wrong], [("Yices2", "non-incremental/QF_BV/c.smt2")])
        yices = metrics.division_scores(rows, "Yices2", SIZES)
        self.assertAlmostEqual(yices["QF_Bitvec"]["points"], -2 * math.log10(100))
        self.assertAlmostEqual(yices["QF_Equality"]["points"], math.log10(2))

    def test_sampled_division_uses_official_size_and_stratified_share(self):
        rows = self.rows(ALL_DECIDED)
        ours = metrics.division_scores(rows, metrics.AXIOM, SIZES)
        self.assertEqual(ours["QF_Bitvec"]["files_run"], 2)
        self.assertEqual(ours["QF_Bitvec"]["official_files"], 100)
        self.assertAlmostEqual(ours["QF_Bitvec"]["decided_estimate"], 50.0)
        self.assertAlmostEqual(ours["QF_Bitvec"]["points"], 0.25 * 2)
        self.assertFalse(ours["QF_Bitvec"]["exact"])
        self.assertTrue(ours["QF_Equality"]["exact"])

    def test_disputed_answer_counts_against_axiom(self):
        answers = dict(ALL_DECIDED)
        answers[("Yices2", "non-incremental/QF_BV/d.smt2", 1)] = ("completed", "unsat", 0.5)
        rows = self.rows(answers)
        ours = [r for r in rows if r["solver"] == metrics.AXIOM and r["path"].endswith("d.smt2")][0]
        self.assertEqual(ours["verdict"], "disputed")
        self.assertAlmostEqual(metrics.division_scores(rows, metrics.AXIOM, SIZES)["QF_Bitvec"]["points"],
                               -2 * math.log10(100))

    def test_wrong_answer_in_a_later_repetition_counts_against_axiom(self):
        answers = dict(ALL_DECIDED)
        answers[("axiom-smt", "non-incremental/QF_UF/a.smt2", 2)] = ("completed", "unsat", 1.0)
        rows = self.rows(answers)
        self.assertAlmostEqual(metrics.division_scores(rows, metrics.AXIOM, SIZES)["QF_Equality"]["points"],
                               -2 * math.log10(2))
        self.assertAlmostEqual(metrics.division_scores(rows, "Yices2", SIZES)["QF_Equality"]["points"],
                               math.log10(2))

    def test_answer_after_24_seconds_is_not_decided(self):
        answers = dict(ALL_DECIDED)
        answers[("axiom-smt", "non-incremental/QF_UF/a.smt2", 1)] = ("completed", "sat", 24.5)
        rows = self.rows(answers)
        score = metrics.division_scores(rows, metrics.AXIOM, SIZES)["QF_Equality"]
        self.assertEqual(score["decided_in_sample"], 1)
        self.assertAlmostEqual(score["points"], 0.25 * math.log10(2))


def official_archive(root: Path, outcomes: list[tuple[str, str, str, float]]) -> dict:
    """Write a one-track official archive and return the scorer input it encodes."""
    files = {name: {"incremental": False, "logic": "QF_UF", "family": ["f"], "name": name}
             for name in sorted({o[1] for o in outcomes})}
    results = [{"track": "SingleQuery", "solver": solver, "file": files[name], "result": answer,
                "cpu_time": wall, "wallclock_time": wall} for solver, name, answer, wall in outcomes]
    with gzip.open(root / "results-sq-2026.json.gz", "wt") as stream:
        json.dump({"results": results}, stream)
    with gzip.open(root / "benchmarks-2026.json.gz", "wt") as stream:
        json.dump({"non_incremental": [{"file": f, "status": "sat"} for f in files.values()],
                   "incremental": []}, stream)
    (root / "defs.py").write_text("class Track:\n    Track.SingleQuery: {\n        Division.QF_Equality: {\n"
                                  "            Logic.QF_UF,\n        },\n    },\n")
    (root / "submissions").mkdir()
    for solver in sorted({o[0] for o in outcomes}):
        (root / "submissions" / f"{solver}.json").write_text(json.dumps({"name": solver, "participations": []}))


class OfficialReproductionTest(unittest.TestCase):
    def published(self, root: Path) -> dict:
        submissions = [json.loads(p.read_text()) for p in sorted((root / "submissions").glob("*.json"))]
        data = official._input_for("SingleQuery", root, json.load(gzip.open(root / "benchmarks-2026.json.gz", "rt")),
                                   official._division_map(root / "defs.py"), submissions)
        view = scorer.score(data)["standings"]["SingleQuery"]["24"]
        rows = [[r["division"], r["solver"], r["points"], r["errors"], r["correct"], r["cpu_seconds"],
                 r["wall_seconds"]] for r in view["divisions"]]
        winner = next(r for r in view["ranking"] if r["solver"] == view["winner"])
        return {"source_sha256": {name: official._sha256(root / name)
                                  for name in ("results-sq-2026.json.gz", "benchmarks-2026.json.gz", "defs.py")},
                "submissions_sha256": sorted([p.name, official._sha256(p)]
                                             for p in (root / "submissions").glob("*.json")),
                "published": {"SingleQuery": {"24": {"rows": rows, "winner": [winner["solver"],
                                                                                 winner["points"]]}}}}

    def run_verify(self, root: Path, fixture: dict) -> int:
        module_dir = root / "module"
        (module_dir / "fixtures").mkdir(parents=True)
        (module_dir / "fixtures" / "best-overall-2026-published.json").write_text(json.dumps(fixture))
        with mock.patch.object(official, "__file__", str(module_dir / "verify_best_overall_2026.py")), \
                mock.patch.object(official, "ARCHIVES", {"SingleQuery": "sq"}):
            return official.verify(root)

    def test_reproduction_passes_and_rejects_a_changed_published_score(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            official_archive(root, [("A", "x.smt2", "sat", 1.0), ("A", "y.smt2", "sat", 30.0),
                                    ("B", "x.smt2", "sat", 2.0), ("B", "y.smt2", "unknown", 2.0)])
            fixture = self.published(root)
            self.assertEqual(self.run_verify(root, fixture), 2)
            fixture["published"]["SingleQuery"]["24"]["rows"][0][2] += 0.01
            (root / "module").rename(root / "old")
            with self.assertRaisesRegex(AssertionError, "published mismatch"):
                self.run_verify(root, fixture)

    def test_bridge_refuses_when_official_standings_do_not_reproduce(self):
        with mock.patch.object(official, "verify", side_effect=AssertionError("published mismatch")):
            with self.assertRaises(AssertionError):
                capture.official_bridge(Path("unused"), {})

    @unittest.skipUnless(os.environ.get("AXIOM_SMT_OFFICIAL_2026"),
                         "set AXIOM_SMT_OFFICIAL_2026 to the official SMT-COMP 2026 results directory")
    def test_real_official_2026_standings_reproduce(self):
        self.assertEqual(official.verify(Path(os.environ["AXIOM_SMT_OFFICIAL_2026"])), 2119)


if __name__ == "__main__":
    unittest.main()
