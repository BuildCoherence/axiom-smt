import gzip
import json
import os
from pathlib import Path
import shutil
import sys
import tempfile
import unittest
from unittest import mock

import reference_fleet as fleet
from integration_support import requires_user_cgroups


class ReferenceFleetTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)
        self.smt = self.root / "case.smt2"
        self.smt.write_text("(set-logic QF_UF)\n(assert true)\n(check-sat)\n")
        self.cnf = self.root / "case.cnf"
        self.cnf.write_text("p cnf 1 1\n1 0\n")
        self.binary = self.root / "solver"

    def solver(self, body):
        self.binary.write_text(f"#!{sys.executable}\n{body}\n")
        self.binary.chmod(0o755)

    def job(self, *, protocol="smt2", binary=None, input_path=None, digest=None):
        source = input_path or (self.cnf if protocol == "cnf" else self.smt)
        return {
            "fleet": {"solver": {"format": protocol,
                                  "binary_sha256": fleet.digest_file(self.binary),
                                  "arguments": ["{input}"], "source": "test"}},
            "bindings": {"solver": str(binary or self.binary)},
            "cases": [{"id": "case", "path": str(source),
                       "sha256": digest or fleet.digest_file(source), "format": protocol}],
            "limits": {"wall_seconds": 2, "cpu_seconds": 4,
                       "memory_bytes": 100_000_000, "cores": [min(os.sched_getaffinity(0))]}}

    def run_case(self, job, suffix="result"):
        output = self.root / suffix
        summary = fleet.run_job(job, output)
        record = json.loads((output / "case--solver/qualification.json").read_text())
        self.assertEqual(summary["scheduled"], 1)
        self.assertEqual(summary["attempted"], 1)
        self.assertEqual(record["request"]["input_sha256"], job["cases"][0]["sha256"])
        self.assertEqual(record["request"]["binary_sha256"],
                         job["fleet"]["solver"]["binary_sha256"])
        self.assertRegex(record["request"]["config_sha256"], r"^[0-9a-f]{64}$")
        self.assertRegex(record["request"]["command_sha256"], r"^[0-9a-f]{64}$")
        self.assertRegex(record["request"]["resources_sha256"], r"^[0-9a-f]{64}$")
        return record

    @unittest.skipUnless(shutil.which("runexec") and shutil.which("taskset"),
                         "BenchExec dev shell required")
    @requires_user_cgroups
    def test_smt_run_retains_status_cost_and_pins(self):
        self.solver("print('sat')")
        job = self.job()
        record = self.run_case(job)
        self.assertEqual((record["status"], record["logical"]), ("completed", "sat"))
        self.assertGreaterEqual(record["wall_seconds"], 0)
        self.assertGreaterEqual(record["cpu_seconds"], 0)
        self.assertGreaterEqual(record["peak_memory_bytes"], 0)
        self.assertEqual(record["output_sha256"],
                         fleet.digest_file(self.root / "result/case--solver/tool.output"))
        with self.assertRaisesRegex(ValueError, "unused absolute path"):
            fleet.run_job(job, self.root / "result")

    @unittest.skipUnless(shutil.which("runexec") and shutil.which("taskset"), "BenchExec dev shell required")
    @requires_user_cgroups
    def test_smt_unsupported_refusal_has_no_logical_answer(self):
        self.solver("import sys\nprint('unsupported')\nsys.exit(1)")
        record = self.run_case(self.job())
        self.assertEqual((record["status"], record["logical"]), ("unsupported", None))
        self.smt.write_text("(set-logic BAD)(check-sat)")
        self.solver("import sys\n"
                    '''print('(error "command failed")' if len(sys.argv)>1 else 'UnsupportedLogic')\n'''
                    "sys.exit(1)")
        record = self.run_case(self.job(), "native-refusal")
        self.assertEqual((record["status"], record["logical"]), ("unsupported", None))

    @unittest.skipUnless(shutil.which("runexec") and shutil.which("taskset"),
                         "BenchExec dev shell required")
    @requires_user_cgroups
    def test_cnf_exit_convention_is_separate(self):
        self.solver("import sys\nprint('c solver')\nprint('s UNSATISFIABLE')\nsys.exit(20)")
        record = self.run_case(self.job(protocol="cnf"))
        self.assertEqual((record["status"], record["logical"]), ("completed", "unsat"))
        self.assertEqual(record["tool_returnvalue"], 20)

    @unittest.skipUnless(shutil.which("runexec") and shutil.which("taskset"),
                         "BenchExec dev shell required")
    @requires_user_cgroups
    def test_malformed_crash_and_timeout_never_supply_answer(self):
        bodies = {
            "malformed": "print('error')\nprint('sat')",
            "crash": "import sys\nprint('sat')\nsys.exit(3)",
            "timeout": "import time\ntime.sleep(3)\nprint('sat')",
        }
        for category, body in bodies.items():
            with self.subTest(category=category):
                self.solver(body)
                job = self.job()
                if category == "timeout":
                    job["limits"]["wall_seconds"] = 1
                record = self.run_case(job, category)
                self.assertEqual(record["status"], category)
                self.assertIsNone(record["logical"])

    @unittest.skipUnless(shutil.which("runexec") and shutil.which("taskset"),
                         "BenchExec dev shell required")
    def test_missing_and_drift_never_launch(self):
        self.solver("print('sat')")
        missing = self.run_case(self.job(binary=self.root / "absent"), "missing")
        self.assertEqual((missing["status"], missing["logical"]), ("unavailable", None))
        self.assertIsNone(missing["runner_returncode"])
        self.assertFalse(json.loads((self.root / "missing/summary.json").read_text())["admitted"])
        job = self.job()
        self.solver("print('unsat')")
        drift = self.run_case(job, "drift")
        self.assertEqual((drift["status"], drift["logical"]), ("pin_drift", None))
        self.assertIsNone(drift["runner_returncode"])
        self.assertFalse(json.loads((self.root / "drift/summary.json").read_text())["admitted"])
        self.solver("print('sat')")
        input_drift = self.run_case(self.job(digest="0" * 64), "input-drift")
        self.assertEqual((input_drift["status"], input_drift["logical"]),
                         ("input_pin_drift", None))

    def test_duplicate_request_identity_rejected(self):
        self.solver("print('sat')")
        job = self.job()
        job["fleet"] = {name: dict(job["fleet"]["solver"]) for name in ("y--z", "z")}
        job["bindings"] = {name: str(self.binary) for name in job["fleet"]}
        job["cases"] = [dict(job["cases"][0], id=case_id) for case_id in ("x", "x--y")]
        with self.assertRaisesRegex(ValueError, "duplicate run ID"):
            fleet.run_job(job, self.root / "duplicate")
        self.assertFalse((self.root / "duplicate").exists())

    @unittest.skipUnless(shutil.which("runexec") and shutil.which("taskset"),
                         "BenchExec dev shell required")
    def test_invalid_runner_envelope_stops_following_launches(self):
        self.solver("print('sat')")
        job = self.job()
        job["cases"].append(dict(job["cases"][0], id="later"))
        for failure in ("accounting", "cleanup"):
            with self.subTest(failure=failure):
                def invalid_run(request):
                    run_dir = Path(request["output_dir"]) / request["run_id"]
                    run_dir.mkdir()
                    shim = Path(fleet.run.__file__).with_name("exec_solver.py")
                    revision = fleet.digest_bytes(Path(fleet.run.__file__).read_bytes() +
                                                  shim.read_bytes())
                    return {"adapter_revision_sha256": revision,
                            "supervisor": {"runner_returncode": 0,
                                           "cleanup_failed": failure == "cleanup",
                                           "cgroup_after_cleanup": {"populated": failure == "cleanup",
                                                                    "pids": [42] if failure == "cleanup" else []}},
                            "outcome": {"accounting_valid": failure != "accounting",
                                        "tool_output_header_valid": True,
                                        "metrics": {name: {"available": True, "value": 0}
                                                    for name in ("wall", "cpu", "peak_memory")}}}

                with mock.patch.object(fleet.run, "run_job", side_effect=invalid_run) as runner:
                    summary = fleet.run_job(job, self.root / failure)
                record = json.loads((self.root / failure / "case--solver/qualification.json").read_text())
                self.assertEqual((record["status"], record["logical"]),
                                 ("harness_error", None))
                self.assertEqual((summary["scheduled"], summary["attempted"], summary["admitted"]),
                                 (2, 1, False))
                self.assertFalse((self.root / failure / "later--solver").exists())
                self.assertEqual(runner.call_count, 1)

    def published_fixture(self, job):
        official_id = "non-incremental/QF_UF/test/a.smt2"
        job["cases"][0]["official_id"] = official_id
        job["fleet"]["solver"].update({"role": "breadth", "local_tracks": ["SingleQuery"],
                                         "published_solvers": {"SingleQuery": "Example",
                                                               "ModelValidation": "Example"}})
        benchmark = {"id": official_id, "status": "sat",
                     "input": {"sha256": job["cases"][0]["sha256"]},
                     "tracks": {"SingleQuery": {"division": "QF_Equality"},
                                "ModelValidation": {"division": "QF_Equality"}}}
        source_dir = self.root / "sources"
        source_dir.mkdir()
        file = {"incremental": False, "logic": "QF_UF", "family": ["test"],
                "name": "a.smt2"}
        hashes = {}
        for track, name in fleet.TRACK_FILES.items():
            rows = []
            if track in ("SingleQuery", "ModelValidation"):
                rows.append({"track": track, "solver": "Example", "file": file,
                             "result": "sat", "cpu_time": 1.5, "wallclock_time": 2.0,
                             "memory_usage": 1024})
            if track == "SingleQuery":
                rows.append({"track": track, "solver": "Bitwuzla", "file": file,
                             "result": "unsat", "cpu_time": 1.0, "wallclock_time": 1.1,
                             "memory_usage": 2048})
            with gzip.open(source_dir / name, "wt") as output:
                json.dump({"results": rows}, output)
            hashes[name] = fleet.digest_file(source_dir / name)
        manifest = {"schema": "axiom-smtcomp-2026-selection-v1",
                    "official_commit": fleet.OFFICIAL_COMMIT,
                    "official_sources": {name: {"url": fleet.SOURCE_URL_PREFIX + name,
                                                "sha256": sha} for name, sha in hashes.items()},
                    "selection_sha256": fleet.digest_bytes(fleet.canonical([benchmark])),
                    "benchmarks": [benchmark]}
        manifest_path = self.root / "selection-manifest.json"
        manifest_path.write_text(json.dumps(manifest))
        return manifest_path, source_dir, hashes

    @unittest.skipUnless(shutil.which("runexec") and shutil.which("taskset"),
                         "BenchExec dev shell required")
    def test_published_fallback_keeps_source_and_unverified_local_ranking(self):
        self.solver("print('sat')")
        job = self.job(binary=self.root / "absent")
        manifest, source_dir, hashes = self.published_fixture(job)
        with mock.patch.object(fleet, "SOURCE_SHA256", hashes):
            summary = fleet.run_job(job, self.root / "missing-published",
                                    manifest_path=manifest, published_source_dir=source_dir)
        evidence = json.loads((self.root / "missing-published/published-reference.json").read_text())
        local = json.loads((self.root /
                            "missing-published/case--solver/qualification.json").read_text())
        self.assertFalse(summary["admitted"])
        self.assertEqual((local["status"], local["logical"]), ("unavailable", None))
        self.assertEqual(summary["published_reference"], "published-reference.json")
        sq, mv = evidence["comparisons"]
        self.assertEqual((sq["published"]["result"], sq["local_status"],
                          sq["local_evidence"]),
                         ("sat", "unavailable", "pending_matched_run"))
        self.assertEqual(sq["published"]["source"]["sha256"],
                         hashes["results-sq-2026.json.gz"])
        self.assertRegex(sq["published"]["source"]["row_sha256"], r"^[0-9a-f]{64}$")
        self.assertEqual((mv["local_evidence"], mv["published"]["result"]),
                         ("pending_matched_run", "sat"))
        self.assertTrue(all(row["verification"] == "unverified_pending_matched_run"
                            for row in evidence["rankings"]))
        self.assertIn("Bitwuzla", evidence["coverage"]["SingleQuery"]
                      ["QF_Equality"]["unrepresented_entrants"])
        self.assertIn("solver", evidence["coverage"]["ModelValidation"]
                      ["QF_Equality"]["track_gaps"])
        self.solver("print('unsat')")
        drifted = self.job()
        drifted["fleet"] = job["fleet"]
        drifted["cases"] = job["cases"]
        with mock.patch.object(fleet, "SOURCE_SHA256", hashes):
            fleet.run_job(drifted, self.root / "drifted-published",
                          manifest_path=manifest, published_source_dir=source_dir)
        drifted_evidence = json.loads((self.root /
                                       "drifted-published/published-reference.json").read_text())
        self.assertEqual((drifted_evidence["comparisons"][0]["local_status"],
                          drifted_evidence["comparisons"][0]["published"]["result"],
                          drifted_evidence["rankings"][1]["verification"]),
                         ("pin_drift", "sat", "unverified_pending_matched_run"))

    @unittest.skipUnless(shutil.which("runexec") and shutil.which("taskset"),
                         "BenchExec dev shell required")
    @requires_user_cgroups
    def test_published_status_stays_separate_from_matched_sample(self):
        self.solver("print('sat')")
        job = self.job()
        manifest, source_dir, hashes = self.published_fixture(job)
        with mock.patch.object(fleet, "SOURCE_SHA256", hashes):
            fleet.run_job(job, self.root / "matched-published",
                          manifest_path=manifest, published_source_dir=source_dir)
        evidence = json.loads((self.root / "matched-published/published-reference.json").read_text())
        sq, mv = evidence["comparisons"]
        self.assertEqual((sq["local_status"], sq["local_evidence"]),
                         ("completed", "matched_sample"))
        self.assertEqual(mv["local_evidence"], "pending_matched_run")
        self.assertEqual({row["track"]: row["verification"] for row in evidence["rankings"]},
                         {"SingleQuery": "unverified_bounded_sample",
                          "ModelValidation": "unverified_pending_matched_run"})
        self.assertEqual(sq["published"]["source"]["commit"], fleet.OFFICIAL_COMMIT)

    @unittest.skipUnless(shutil.which("runexec") and shutil.which("taskset"),
                         "BenchExec dev shell required")
    def test_published_source_or_case_drift_rejects_before_launch(self):
        self.solver("print('sat')")
        job = self.job()
        manifest, source_dir, hashes = self.published_fixture(job)
        changed_job = json.loads(json.dumps(job))
        changed_job["cases"][0]["sha256"] = "0" * 64
        with mock.patch.object(fleet, "SOURCE_SHA256", hashes):
            with self.assertRaisesRegex(ValueError, "selected official input"):
                fleet.run_job(changed_job, self.root / "changed-case",
                              manifest_path=manifest, published_source_dir=source_dir)
        self.assertFalse((self.root / "changed-case").exists())
        with gzip.open(source_dir / "results-sq-2026.json.gz", "wt") as output:
            json.dump({"results": []}, output)
        with mock.patch.object(fleet, "SOURCE_SHA256", hashes):
            with self.assertRaisesRegex(ValueError, "source missing or drifted"):
                fleet.run_job(job, self.root / "changed-source",
                              manifest_path=manifest, published_source_dir=source_dir)
        self.assertFalse((self.root / "changed-source").exists())

    def test_x11_sample_is_deterministic_and_covers_result_strata(self):
        self.solver("print('sat')")
        job = self.job()
        job["cases"].append(dict(job["cases"][0], id="second"))
        selected = {case["id"]: {"id": case["id"],
                                 "tracks": {"SingleQuery": {"division": "QF_Equality"}}}
                    for case in job["cases"]}
        job["fleet"]["solver"].update({"role": "breadth", "local_tracks": ["SingleQuery"],
                                         "published_solvers": {"SingleQuery": "Example"}})
        published = {("SingleQuery", "case", "Example"):
                     {"result": "sat", "wall_seconds": 1.0},
                     ("SingleQuery", "second", "Example"):
                     {"result": "Timeout", "wall_seconds": 1201.0}}
        sample, audit = fleet._x11_sample(job, selected, published, 2)
        self.assertEqual({case["id"] for case in sample["cases"]}, {"case", "second"})
        self.assertEqual((audit["frame_strata"], audit["sample_strata"]), (2, 2))
        self.assertEqual(audit["selected_cases"],
                         fleet._x11_sample(job, selected, published, 2)[1]["selected_cases"])
        with self.assertRaisesRegex(ValueError, "max_cases"):
            fleet._x11_sample(job, selected, published, 17)

    def test_x11_published_leaders_use_official_division_identity(self):
        leaders = fleet.published_leaders({"QF_Equality+LinearArith"})
        self.assertIn(("QF_Equality+LinearArith", "parallel"), leaders)
        self.assertIn(("QF_Equality+LinearArith", "sequential"), leaders)

    def test_x11_reports_limit_divergence_and_rank_inversion(self):
        timeout = {"status": "timeout", "logical": None}
        sat = {"status": "completed", "logical": "sat"}
        unsat = {"status": "completed", "logical": "unsat"}
        self.assertEqual(fleet._x11_divergence(timeout, sat, True), "answer_gained")
        self.assertEqual(fleet._x11_divergence(sat, timeout, True), "answer_lost")
        self.assertEqual(fleet._x11_divergence(sat, unsat, True), "logical_conflict")
        self.assertEqual(fleet._x11_divergence(sat, sat, False), "unmatched_pair")
        self.assertEqual(fleet._x11_inversions(["a", "b", "c"], ["c", "a", "b"]),
                         [["a", "c"], ["b", "c"]])

    @unittest.skipUnless(shutil.which("runexec") and shutil.which("taskset"),
                         "BenchExec dev shell required")
    @requires_user_cgroups
    def test_x11_paired_run_retains_identity_cost_and_missing_leader(self):
        self.solver("print('sat')")
        job = self.job()
        manifest, source_dir, hashes = self.published_fixture(job)
        leaders = {("QF_Equality", "parallel"): "Bitwuzla",
                   ("QF_Equality", "sequential"): "Example"}
        with (mock.patch.object(fleet, "SOURCE_SHA256", hashes),
              mock.patch.object(fleet, "published_leaders", return_value=leaders)):
            report = fleet.run_x11(job, self.root / "x11", manifest_path=manifest,
                                   published_source_dir=source_dir, max_cases=1)
        row = report["comparison"][0]
        self.assertEqual(report["sampling"]["selected_cases"], ["case"])
        self.assertEqual((row["local_60"]["status"], row["local_1200"]["status"]),
                         ("completed", "completed"))
        self.assertEqual(row["published_answer_relation"], "agrees")
        self.assertEqual(row["limit_divergence"], "same_outcome")
        self.assertTrue(row["paired_identity"])
        self.assertEqual(row["local_60"]["request"]["limits"]["wall_seconds"], 60)
        self.assertEqual(row["local_1200"]["request"]["limits"]["wall_seconds"], 1200)
        self.assertEqual(row["local_60"]["request"]["input_sha256"],
                         row["local_1200"]["request"]["input_sha256"])
        self.assertGreaterEqual(row["local_60"]["cpu_seconds"], 0)
        self.assertGreaterEqual(row["local_1200"]["peak_memory_bytes"], 0)
        self.assertEqual(report["divisions"][0]["verification"],
                         "unverified_missing_published_leader")
        self.assertEqual(report["divisions"][0]["missing_leaders"],
                         {"parallel": "Bitwuzla"})
        published_leader = report["divisions"][0]["published_top_outcomes"]["parallel"][0]
        self.assertEqual((published_leader["case"], published_leader["published"]["result"]),
                         ("case", "unsat"))
        self.assertEqual(published_leader["published"]["source"]["sha256"],
                         hashes["results-sq-2026.json.gz"])
        self.assertRegex(published_leader["published"]["source"]["row_sha256"],
                         r"^[0-9a-f]{64}$")
        self.assertEqual(json.loads((self.root / "x11/x11-calibration.json").read_text()),
                         report)


if __name__ == "__main__":
    unittest.main()
