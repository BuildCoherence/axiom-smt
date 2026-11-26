import collections
import hashlib
import json
import locations
import math
import os
import subprocess
import tempfile
import unittest
from pathlib import Path

import selection
import score
import sys
from unittest import mock

import lost_source

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import run


class SelectionTests(unittest.TestCase):
    def test_data_root_is_required_only_for_dataset_access(self):
        with mock.patch.dict(os.environ, {}, clear=True):
            with self.assertRaisesRegex(SystemExit, "AXIOM_SMT_DATA"):
                selection.source_metadata()
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            metadata = root / selection.PATHS["METADATA"].split("}/", 1)[1]
            metadata.parent.mkdir(parents=True)
            import gzip
            with gzip.open(metadata, "wt") as output:
                json.dump({"non_incremental": []}, output)
            with mock.patch.dict(os.environ, {"AXIOM_SMT_DATA": directory}):
                self.assertEqual(selection.source_metadata(), {})

    def test_import_and_help_need_no_dataset_or_state(self):
        environment = {key: value for key, value in os.environ.items()
                       if key not in ("AXIOM_SMT_DATA", "AXIOM_SMT_STATE")}
        result = subprocess.run([sys.executable, str(selection.HERE / "selection.py"), "--help"],
                                env=environment, capture_output=True, text=True)
        self.assertEqual(result.returncode, 0, result.stderr)

    def test_retained_m08_manifest_matches_its_lock(self):
        lock = selection.M08.with_suffix(".sha256")
        self.assertEqual(lock.read_text().strip(), selection.sha256(selection.M08))

    def test_executable_override_and_path_resolve_to_canonical_binary(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            binary = root / "binary"
            binary.write_bytes(b"synthetic executable")
            link = root / "entrypoint"
            link.symlink_to(binary)
            with mock.patch.dict(os.environ, {"AXIOM_BENCH_ETHOS": str(link)}, clear=True):
                self.assertEqual(selection.locations.executable("ethos", "AXIOM_BENCH_ETHOS"), str(binary))
            with mock.patch.dict(os.environ, {}, clear=True), mock.patch.object(
                    selection.locations.shutil, "which", return_value=str(link)):
                self.assertEqual(selection.locations.executable("ethos", "AXIOM_BENCH_ETHOS"), str(binary))

    def test_strata_and_exclusions_are_order_independent(self):
        levels = ("lt1", "1to10", "ge10", "unmeasured")
        population = {}
        for family_index in range(4):
            for status_index, status in enumerate(("sat", "unsat")):
                for size in range(4):
                    for variant in range(3):
                        key = f"non-incremental/QF_UF/F{family_index}/case-{status}-{size}-{variant}.smt2"
                        population[key] = {
                            "family": f"F{family_index}", "status": status, "size_bin": size,
                            "difficulty": levels[(family_index + status_index + size + variant) % 4],
                        }
        exclusions = set(list(population)[:2])
        original_count = selection.SAMPLE_COUNT
        selection.SAMPLE_COUNT = 32
        try:
            chosen = selection.select(population, exclusions)
            reversed_chosen = selection.select(dict(reversed(list(population.items()))), exclusions)
        finally:
            selection.SAMPLE_COUNT = original_count
        self.assertEqual(chosen, reversed_chosen)
        self.assertEqual(len(chosen), 32)
        self.assertFalse(set(chosen) & exclusions)
        rows = [population[key] for key in chosen]
        self.assertEqual({row["family"] for row in rows}, {"F0", "F1", "F2", "F3"})
        self.assertEqual({(row["status"], row["size_bin"]) for row in rows},
                         {(status, size) for status in ("sat", "unsat") for size in range(4)})
        self.assertTrue(all(collections.Counter(row["difficulty"] for row in rows)[level] >= 2
                            for level in levels))

    def test_published_error_cannot_be_easy(self):
        rows = {"cvc5": {"result": "Error", "wallclock_time": 0.1},
                "z3-BooledASS-base": {"result": "sat", "wallclock_time": 0.2}}
        self.assertEqual(selection.difficulty(rows, "sat"), "disputed")
        self.assertEqual(selection.difficulty(rows, "unknown"), "disputed")
        self.assertEqual(selection.difficulty(None, "sat"), "unmeasured")

    def test_reference_schedule_and_request_envelope(self):
        cases = [{"case_id": f"checkpoint-{index:03d}",
                  "identity": f"non-incremental/QF_UF/F/case-{index}.smt2",
                  "sha256": f"{index:064x}"} for index in range(1, 69)]
        template = {"argv": ["/bin/true", "/old/input.smt2"], "env": {"LC_ALL": "C", "TMPDIR": "/tmp"},
                    "cwd": "/tmp", "output_dir": "/tmp/results", "physical_cores": [0, 1, 2, 3],
                    "wall_seconds": 5, "cpu_seconds": 20, "memory_bytes": 30000000000}
        m08 = {"requests": [{"solver_id": solver, "request": template} for solver in ("cvc5", "z3")],
               "comparator_pins": {}, "adapter_revision_sha256": "adapter",
               "affinity_shim": {}, "pinned_files": [{"path": "/tmp/m06_execute_one.py"}]}
        job = selection.reference_job(cases, m08)
        requests = job["requests"]
        self.assertEqual(len(requests), 272)
        self.assertEqual([row["ordinal"] for row in requests], list(range(1, 273)))
        self.assertEqual(len({row["request"]["run_id"] for row in requests}), 272)
        self.assertEqual(collections.Counter((row["case_id"], row["solver"])
                                             for row in requests),
                         {(case["case_id"], solver): 2 for case in cases for solver in ("cvc5", "z3")})
        self.assertEqual([row["case_id"] for row in requests[:2]],
                         ["checkpoint-001", "checkpoint-001"])
        self.assertEqual([row["case_id"] for row in requests[136:138]],
                         ["checkpoint-068", "checkpoint-068"])
        with tempfile.TemporaryDirectory() as temporary:
            for row in requests:
                request = dict(row["request"])
                request["cwd"] = str(Path(temporary) / request["run_id"])
                Path(request["cwd"]).mkdir()
                request["env"] = {**request["env"], "TMPDIR": request["cwd"]}
                self.assertEqual(run.validate_request(request), Path(request["output_dir"]))
                self.assertEqual(request["argv"][-1],
                                 str(Path(job["root"]) / "payloads" /
                                     cases[int(row["case_id"][-3:]) - 1]["identity"]))
                self.assertEqual(request["wall_seconds"], 20)
                self.assertEqual(request["cpu_seconds"], 80)
                self.assertEqual(request["memory_bytes"], 30000000000)

    def test_censored_and_disputed_results(self):
        result = {
            "accounting_valid": True, "tool_output_header_valid": True,
            "execution_status": "completed", "valid_completed_run": True,
            "logical_result": "sat",
            "metrics": {"wall": {"available": True, "value": 0.25},
                        "cpu": {"available": True, "value": 0.2},
                        "peak_memory": {"available": True, "value": 1234}},
        }
        self.assertEqual(score.score_attempt(result, "sat")["par2_wall_seconds"], 0.25)
        with self.assertRaisesRegex(ValueError, "disagrees"):
            score.score_attempt(result, "unsat")
        unknown = {**result, "logical_result": "unknown"}
        self.assertEqual(score.score_attempt(unknown, "sat")["par2_wall_seconds"], 40)
        timed_out = {**result, "execution_status": "timeout", "valid_completed_run": False,
                     "logical_result": None}
        self.assertEqual(score.score_attempt(timed_out, "sat")["par2_wall_seconds"], 40)
        malformed = {**timed_out, "tool_output_header_valid": False}
        with self.assertRaisesRegex(ValueError, "invalid process accounting"):
            score.score_attempt(malformed, "sat")
        nonfinite = {**result, "metrics": {**result["metrics"],
                     "wall": {"available": True, "value": math.inf}}}
        with self.assertRaisesRegex(ValueError, "missing or invalid wall"):
            score.score_attempt(nonfinite, "sat")

    def test_missing_result_does_not_guess_reservation_state(self):
        frozen = {
            "cases": [{"case_id": "checkpoint-001", "cohort": "sample"}],
            "reference_job": {"requests": [
                {"case_id": "checkpoint-001", "solver": "cvc5", "repetition": 1,
                 "request": {"run_id": "checkpoint-001-r1-cvc5"}},
                {"case_id": "checkpoint-001", "solver": "z3", "repetition": 1,
                 "request": {"run_id": "checkpoint-001-r1-z3"}}]},
        }
        outcome = score.score_reference_job(frozen, {}, {"checkpoint-001": "sat"})
        self.assertFalse(outcome["complete"])
        self.assertEqual(len(outcome["missing_results"]), 2)
        self.assertNotIn("unstarted", outcome)

    def test_frozen_reference_requests_pass_runner_schema(self):
        frozen = locations.resolve_paths(json.loads(selection.FROZEN.read_text()))
        with tempfile.TemporaryDirectory() as temporary:
            for row in frozen["reference_job"]["requests"]:
                request = dict(row["request"])
                request["cwd"] = str(Path(temporary) / request["run_id"])
                Path(request["cwd"]).mkdir()
                request["env"] = {**request["env"], "TMPDIR": request["cwd"]}
                self.assertEqual(run.validate_request(request), Path(request["output_dir"]))


class LostInputTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.frozen = locations.resolve_paths(json.loads(selection.FROZEN.read_text()))

    def _require_selection_inputs(self):
        missing = locations.missing_inputs(selection.ARCHIVE, selection.METADATA, selection.RESULTS)
        if missing:
            self.skipTest("configured selection inputs are absent: " + ", ".join(missing))

    def _under_recorded_input(self, fn, *args):
        m08 = selection.M08
        try:
            selection.M08 = Path(self.frozen["source"]["m08"]["path"])
            with lost_source.recorded_input():
                return fn(*args)
        finally:
            selection.M08 = m08

    def _changed_excluded_id(self):
        ids = list(lost_source.EXCLUDED_M04_IDS)
        excluded = set(self.frozen["population"]["excluded_development_ids"])
        other = next(identity for identity in selection.archive_members()
                     if identity not in excluded)
        ids[0] = other
        return tuple(ids)

    def test_substituted_build_equals_frozen_selection_and_changed_id_differs(self):
        self._require_selection_inputs()
        built = self._under_recorded_input(selection.build)
        self.assertEqual(built, locations.portable_paths(self.frozen))
        canonical = lambda record: hashlib.sha256(
            (json.dumps(record, indent=2, sort_keys=True) + "\n").encode()).hexdigest()
        self.assertEqual(canonical(built), canonical(locations.portable_paths(self.frozen)))
        with mock.patch.object(lost_source, "EXCLUDED_M04_IDS", self._changed_excluded_id()):
            differs = self._under_recorded_input(selection.build)
        self.assertNotEqual(differs, self.frozen)

    def test_frozen_selection_refuses_changed_selection_file(self):
        self._require_selection_inputs()
        frozen_text = selection.FROZEN.read_text()
        digest = self.frozen["source"]["m07"]["sha256"]
        changed_text = frozen_text.replace(f'"{digest}"', f'"{"a" if digest[-1] != "a" else "b"}{digest[1:]}"', 1)
        with tempfile.TemporaryDirectory() as temporary:
            copy = Path(temporary) / "selection.json"
            copy.write_text(changed_text)
            argv = sys.argv
            sys.argv = ["selection.py", "verify"]
            try:
                with mock.patch.object(selection, "FROZEN", copy), \
                        self.assertRaisesRegex(ValueError, "frozen selection differs from source"):
                    self._under_recorded_input(selection.main)
            finally:
                sys.argv = argv

    def test_frozen_selection_refuses_changed_excluded_id(self):
        self._require_selection_inputs()
        def verify():
            self._under_recorded_input(selection.main)
        argv = sys.argv
        sys.argv = ["selection.py", "verify"]
        try:
            with mock.patch.object(lost_source, "EXCLUDED_M04_IDS", self._changed_excluded_id()):
                with self.assertRaisesRegex(ValueError, "frozen selection differs from source"):
                    verify()
        finally:
            sys.argv = argv

    def test_build_refuses_exclusion_identity_outside_archive(self):
        self._require_selection_inputs()
        ids = list(lost_source.EXCLUDED_M04_IDS)
        ids[0] = "non-incremental/QF_UF/NOPE/foreign000.smt2"
        with mock.patch.object(lost_source, "EXCLUDED_M04_IDS", tuple(ids)):
            with self.assertRaisesRegex(ValueError, "sentinel or exclusion identity drift"):
                self._under_recorded_input(selection.build)

    def test_selection_tool_bytes_match_frozen_record(self):
        record = self.frozen["implementation"]["selection_py_sha256"]
        self.assertEqual(selection.sha256(selection.__file__), record)

    def test_present_lost_file_with_another_digest_refused(self):
        with tempfile.TemporaryDirectory() as temporary:
            decoy = Path(temporary) / "manifest.json"
            decoy.write_text(json.dumps({"join": {"excluded_m04_ids": list(lost_source.EXCLUDED_M04_IDS)}}))
            with mock.patch.object(lost_source, "M07_LOST_PATH", decoy):
                with self.assertRaisesRegex(RuntimeError, "another digest"):
                    with lost_source.recorded_input():
                        pass

    def test_recovered_file_with_recorded_digest_takes_over(self):
        self._require_selection_inputs()
        # The recorded digest is unforgeable without the original bytes, so both digest
        # answers stand in; the file's bytes, path, and recorded size are all real.
        with tempfile.TemporaryDirectory() as temporary:
            recovered = Path(temporary) / "manifest.json"
            body = json.dumps({"join": {"excluded_m04_ids": list(lost_source.EXCLUDED_M04_IDS)},
                               "_pad": ""}).encode()
            padded = json.dumps({"join": {"excluded_m04_ids": list(lost_source.EXCLUDED_M04_IDS)},
                                 "_pad": "x" * (lost_source.M07_LOST_BYTES - len(body))}).encode()
            self.assertEqual(len(padded), lost_source.M07_LOST_BYTES)
            recovered.write_bytes(padded)
            m08, m07, real_sha256 = selection.M08, selection.M07, selection.sha256
            try:
                selection.M08 = Path(self.frozen["source"]["m08"]["path"])
                selection.M07 = recovered
                with mock.patch.object(lost_source, "M07_LOST_PATH", recovered), \
                        mock.patch.object(lost_source, "_digest",
                                          lambda path: lost_source.M07_LOST_SHA256), \
                        mock.patch.object(selection, "sha256",
                                          lambda path: (lost_source.M07_LOST_SHA256
                                                        if Path(path) == recovered
                                                        else real_sha256(path))):
                    with lost_source.recorded_input():
                        built = selection.build()
            finally:
                selection.M08, selection.M07 = m08, m07
        # The recovered file sits at a scratch path here; at the recorded path the
        # source entry would name it as the frozen record does.
        built["source"]["m07"]["path"] = locations.portable_paths(self.frozen)["source"]["m07"]["path"]
        self.assertEqual(built, locations.portable_paths(self.frozen))

if __name__ == "__main__":
    unittest.main()
