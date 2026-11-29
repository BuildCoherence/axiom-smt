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
import run as bench_run  # noqa: E402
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

    def __init__(self, root: Path, answers: dict[tuple[str, str, int], tuple],
                 schema: str = capture.CAPTURE_SCHEMA):
        self.root = root
        self.run = root / "run"
        self.run.mkdir(parents=True)
        listed = ["division\tlogic\tpath\tinput_sha256\texpected"]
        inputs = {}
        for path, (division, logic, expected) in FILES.items():
            digest = sha(path.encode())
            listed.append(f"{division}\t{logic}\t{path}\t{digest}\t{expected or 'unknown'}")
            inputs[path] = {"division": division, "logic": logic, "expected": expected, "sha256": digest,
                            "path": f"/inputs/{path}"}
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
        self.config = {"schema": schema, "run_kind": "full", "inputs": inputs,
                       "job_sha256": capture.digest(self.jobs_path), "list_sha256": capture.digest(self.list),
                       "solvers": {solver: {"binary_sha256": ("a" if solver == "axiom-smt" else "b") * 64}
                                   for solver in sorted({key[0] for key in answers} | {"axiom-smt", "Yices2"})}}
        events = []
        for job in self.jobs:
            events += self.attempt(job, 1, *answers[(job["solver"], job["path"], job["rep"])])
        self.write_journal(events)

    def attempt(self, job, number, status, logical, wall, body=None, event="done", reason=None):
        """Write one attempt; `body` is the solver output after the BenchExec header (default: the answer)."""
        name = f"j{job['job_key'][:24]}-a{number}--{job['solver']}"
        directory = self.run / name
        directory.mkdir()
        argv = ["solver", f"/inputs/{job['path']}"]
        body = (f"{logical}\n" if logical else "") if body is None else body
        raw = sorted({line.strip() for line in body.splitlines() if line.strip() in scorer.ANSWERED})
        files = {
            "request.json": json.dumps({"argv": argv}),
            "qualification.json": json.dumps({
                "capture": {k: job[k] for k in ("job_key", "solver", "rep", "phase", "division", "logic")},
                "status": status, "logical": logical, "raw_logical_answers": raw,
                "cpu_seconds": wall, "wall_seconds": wall, "peak_memory_bytes": 1000,
                "request": {"argv": argv, "input_sha256": self.config_input(job["path"]),
                            "official_input_name": job["path"], "input_path": f"/inputs/{job['path']}",
                            "binary_sha256": ("a" if job["solver"] == "axiom-smt" else "b") * 64}}),
            "tool.output": "header" + bench_run.OUTPUT_SEPARATOR.decode() + body,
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


WINNER_ANSWERS = {
    ("Yices2", "non-incremental/QF_UF/a.smt2", 1): ("completed", "sat", 0.5),
    ("Yices2", "non-incremental/QF_UF/b.smt2", 1): ("completed", "unsat", 0.5),
    ("Z3-GEX", "non-incremental/QF_BV/c.smt2", 1): ("malformed", None, 0.4, "sat\n(smt.diff_logic: non-diff)\n"),
    ("Z3-GEX", "non-incremental/QF_BV/d.smt2", 1): ("completed", "sat", 0.3),
}


class WinnerMerge:
    """A stopped winner run and the supplement that completes its reserved jobs, with their merge record."""

    def __init__(self, root: Path, answers: dict, supplement: set[tuple[str, str]]):
        self.root = root
        self.base = SyntheticCapture(root / "base", answers, schema=capture.WINNER_SCHEMA)
        self.supp = SyntheticCapture(root / "supp", answers, schema=capture.WINNER_SCHEMA)
        keys = {job["job_key"] for job in self.base.jobs if (job["solver"], job["path"]) in supplement}
        self.supp.jobs_path.write_text("".join(line for line in self.base.jobs_path.read_text().splitlines(True)
                                               if json.loads(line)["job_key"] in keys))
        self.supp.config["job_sha256"] = capture.digest(self.supp.jobs_path)
        self.supp.write_journal([e for e in self.supp.journal() if e["job_key"] in keys])
        base_events = [e for e in self.base.journal() if e["job_key"] not in keys or e["event"] == "pending"]
        self.base.write_journal(base_events)
        self.non_counting = [{"directory": e["directory"], "event": "pending"}
                             for e in base_events if e["job_key"] in keys]
        for side, run, finished in (("base", self.base, len(answers) - len(keys)), ("supp", self.supp, len(keys))):
            run.config.update({"campaign_id": f"winners-{side}",
                               "pins": [{"path": "/engine/helpers/run.py", "sha256": side[0] * 64}]})
            run.config_path = run.root / "config.json"
            run.config_path.write_text(json.dumps(run.config))
            (run.run / "start.json").write_text(json.dumps({
                "started_at": "2026-11-29T02:00:00+00:00",
                "machine_observation": {"kernel": "6.12", "load": [0.5, 0.5, 0.5]}}))
            (run.run / "summary.json").write_text(json.dumps({
                "ended_at": "2026-11-29T03:00:00+00:00", "machine_observation_end": {"load": [1.0, 1.0, 1.0]},
                "finished_jobs": finished, "complete": side == "supp"}))
        self.truth = {"inputs": self.base.config["inputs"]}
        self.merge_path = root / "merge.json"
        self.write_merge()

    def record(self, run: SyntheticCapture) -> dict:
        return {"campaign_id": run.config["campaign_id"], "config_file_sha256": capture.digest(run.config_path),
                "summary": {"path": "summary.json", "sha256": capture.digest(run.run / "summary.json")},
                "attempts_sha256": capture.digest(run.run / "attempts.jsonl")}

    def write_merge(self, **changes) -> None:
        merge = {"schema": capture.MERGE_SCHEMA,
                 "base_run": {**self.record(self.base), "non_counting_attempts": self.non_counting},
                 "supplement_run": {**self.record(self.supp),
                                    "job_list_sha256": capture.digest(self.supp.jobs_path)},
                 "merged_totals": {"merged_finished": len(self.base.jobs)},
                 "checks": {"cross_run_record_answers": {"conflicts": 0}}}
        merge.update(changes)
        self.merge_path.write_text(json.dumps(merge))

    def verify(self):
        return capture.verify_winners(
            capture.WinnerRun(self.base.run, self.base.config_path, self.base.jobs_path),
            capture.WinnerRun(self.supp.run, self.supp.config_path, self.supp.jobs_path), self.merge_path,
            capture.read_list(self.base.list, self.base.config), self.truth)


SUPPLEMENTED = {("Z3-GEX", "non-incremental/QF_BV/d.smt2")}


class WinnerMergeTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)

    def tearDown(self):
        self.tmp.cleanup()

    def test_merged_capture_verifies_and_reads_answers_by_the_official_first_line(self):
        merged = WinnerMerge(self.root, WINNER_ANSWERS, SUPPLEMENTED)
        results, hashes, provenance = merged.verify()
        self.assertEqual(len(results), len(WINNER_ANSWERS))
        self.assertEqual(hashes, 8 * len(WINNER_ANSWERS))
        self.assertEqual({r["_session"] for r in results if r["path"].endswith("d.smt2")}, {"supplement_run"})
        rescored = next(r for r in results if r["path"].endswith("c.smt2"))
        self.assertEqual((rescored["status"], rescored["logical"]), ("completed", "sat"))
        self.assertEqual([n["path"] for n in provenance["official_reading"]["rescored_malformed"]],
                         ["non-incremental/QF_BV/c.smt2"])
        self.assertEqual(set(provenance["sessions"]), {"base_run", "supplement_run"})

    def test_reservation_the_merge_record_does_not_admit_is_refused(self):
        merged = WinnerMerge(self.root, WINNER_ANSWERS, SUPPLEMENTED)
        merged.non_counting = []
        merged.write_merge()
        with self.assertRaisesRegex(capture.CaptureRefused, "partial capture"):
            merged.verify()

    def test_admitted_attempt_absent_from_the_journal_is_refused(self):
        merged = WinnerMerge(self.root, WINNER_ANSWERS, SUPPLEMENTED)
        merged.non_counting.append({"directory": "j0-a1--Z3-GEX", "event": "fault"})
        merged.write_merge()
        with self.assertRaisesRegex(capture.CaptureRefused, "non-counting attempts differ"):
            merged.verify()

    def test_supplement_journal_changed_after_the_merge_record_is_refused(self):
        merged = WinnerMerge(self.root, WINNER_ANSWERS, SUPPLEMENTED)
        journal = merged.supp.run / "attempts.jsonl"
        journal.write_text(journal.read_text() + "\n")
        with self.assertRaisesRegex(capture.CaptureRefused, "merge record hash differs: supplement_run"):
            merged.verify()

    def test_contradiction_across_the_two_runs_is_refused(self):
        answers = {**WINNER_ANSWERS, ("Yices2", "non-incremental/QF_BV/d.smt2", 1): ("completed", "unsat", 0.5)}
        merged = WinnerMerge(self.root, answers, SUPPLEMENTED)
        with self.assertRaisesRegex(capture.CaptureRefused, "cross-run answer contradiction"):
            merged.verify()

    def test_expected_status_other_than_the_first_capture_is_refused(self):
        merged = WinnerMerge(self.root, WINNER_ANSWERS, SUPPLEMENTED)
        merged.truth = {"inputs": {**merged.truth["inputs"], "non-incremental/QF_BV/c.smt2": {
            **merged.truth["inputs"]["non-incremental/QF_BV/c.smt2"], "expected": "unsat"}}}
        with self.assertRaisesRegex(capture.CaptureRefused, "resolved expected status differs"):
            merged.verify()


class OfficialReadingTest(unittest.TestCase):
    def output(self, body: str, header: bool = True) -> Path:
        directory = Path(self.tmp.name) / "attempt"
        directory.mkdir(exist_ok=True)
        path = directory / "tool.output"
        path.write_text(("cmd" + bench_run.OUTPUT_SEPARATOR.decode() if header else "") + body)
        return path

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()

    def tearDown(self):
        self.tmp.cleanup()

    def test_first_line_decides_after_skipping_blank_success_and_comment_lines(self):
        self.assertEqual(capture.official_answer(self.output("sat\n(smt.diff_logic: non-diff)\n")), "sat")
        self.assertEqual(capture.official_answer(self.output("; note\nsuccess\n\n  unsat  \n")), "unsat")
        self.assertIsNone(capture.official_answer(self.output("Constructing a fresh variable\nunsat\n")))
        self.assertIsNone(capture.official_answer(self.output("")))
        with self.assertRaisesRegex(capture.CaptureRefused, "header separator"):
            capture.official_answer(self.output("sat\n", header=False))

    def test_only_a_rejected_run_with_a_first_line_answer_is_rescored(self):
        base = {"solver": "s", "division": "D", "path": "p", "rep": 1}
        results = [{**base, "status": "malformed", "logical": None, "official_answer": "sat"},
                   {**base, "status": "malformed", "logical": None, "official_answer": None},
                   {**base, "status": "completed", "logical": "unsat", "official_answer": None},
                   {**base, "status": "crash", "logical": None, "official_answer": "sat"}]
        adjusted, differences = capture.apply_official_answers(results)
        self.assertEqual([(r["status"], r["logical"]) for r in adjusted],
                         [("completed", "sat"), ("malformed", None), ("completed", "unsat"), ("crash", None)])
        self.assertEqual({k: len(v) for k, v in differences.items()},
                         {"rescored_malformed": 1, "completed_differs": 1, "crash_with_answer": 1})

    def test_sanity_check_flags_a_division_only_above_one_percent(self):
        official_rows = [{"path": f"f{i}", "answer": "sat", "verdict": "correct", "wall_s": 1.0}
                         for i in range(200)]
        rows = [{"division": "D" if i < 100 else "E", "path": f"f{i}", "rep": 1,
                 "end": "crash" if i in (0, 1, 100) else "done", "answer": "none" if i in (0, 1, 100) else "sat"}
                for i in range(200)]
        counts = capture.sanity_counts(rows, official_rows)
        self.assertEqual(counts["D"], {"officially_decided": 100, "failed_here": 2})
        self.assertEqual(capture.fallback_divisions(counts), ["D"])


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
