import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import ci_checks


class AggregateTests(unittest.TestCase):
    def test_every_nonsuccess_is_red_at_cli(self):
        for outcome in ("failure", "cancelled", "skipped", "unknown"):
            with self.subTest(outcome=outcome):
                env = dict(os.environ, NEEDS_JSON=json.dumps({"plant": {"result": outcome}}))
                result = subprocess.run([sys.executable, str(Path(ci_checks.__file__)), "aggregate"],
                                        env=env, capture_output=True, text=True)
                self.assertNotEqual(result.returncode, 0)
        ci_checks.aggregate({"first": {"result": "success"}, "second": {"result": "success"}})
        for missing in ({}, {"plant": {}}, []):
            with self.assertRaises(ValueError):
                ci_checks.aggregate(missing)

    def test_fork_only_selects_generic_scan(self):
        with tempfile.TemporaryDirectory() as temporary:
            event = Path(temporary) / "event.json"
            for fork in (False, True):
                event.write_text(json.dumps({"pull_request": {
                    "head": {"repo": {"full_name": "external/project" if fork else "owner/project"}},
                    "base": {"repo": {"full_name": "owner/project"}}}}))
                with patch.dict(os.environ, GITHUB_EVENT_NAME="pull_request", GITHUB_EVENT_PATH=str(event)):
                    with patch.object(ci_checks.subprocess, "run") as run:
                        ci_checks.scan()
                        self.assertEqual("--generic-only" in run.call_args.args[0], fork)


class AccountingTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)
        cases = {f"test-{index}": {"ignored": False, "filter-match": {"status": "matches"}}
                 for index in range(4)}
        cases["optional"] = {"ignored": True, "filter-match": {"status": "mismatch", "reason": "ignored"}}
        listing = {"rust-suites": {"axiom-smt": {
            "binary-id": "axiom-smt", "status": "listed", "testcases": cases}}, "test-count": 5}
        self.listing = self.root / "listing.json"
        self.listing.write_text(json.dumps(listing))
        self.results = []
        for index in range(4):
            path = self.root / f"shard-{index}.xml"
            path.write_text(f'<testsuites><testcase classname="axiom-smt" name="test-{index}"/></testsuites>')
            self.results.append(path)

    def test_complete_union_uses_existing_accounting(self):
        counts = ci_checks.account(self.listing, self.results)
        self.assertEqual(counts, {"passed": 4, "failed": 0, "ignored": 1, "pending": 0})

    def test_missing_failed_and_duplicate_shard_are_red(self):
        for kind in ("missing", "failed", "duplicate"):
            with self.subTest(kind=kind):
                original = self.results[3].read_text()
                if kind == "missing":
                    self.results[3].write_text("<testsuites/>")
                elif kind == "failed":
                    self.results[3].write_text(original.replace("/>", "><failure/></testcase>", 1))
                else:
                    self.results[3].write_text(self.results[0].read_text())
                with self.assertRaises(ValueError):
                    ci_checks.account(self.listing, self.results)
                self.results[3].write_text(original)


def matrix_fixture(root):
    inventories = root / "inventories"
    results = root / "results"
    for feature in ("plain", "proofs", "certify", "proofs-certify"):
        binary = "axiom-" + feature
        cases = {f"test-{index}": {"ignored": False, "filter-match": {"status": "matches"}}
                 for index in range(1, 5)}
        listing = {"rust-suites": {binary: {"binary-id": binary, "status": "listed", "testcases": cases}},
                   "test-count": 4}
        path = inventories / ("inventory-" + feature) / "listing.json"
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(json.dumps(listing))
        for index in range(1, 5):
            path = results / f"shard-{feature}-{index}" / "junit.xml"
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(f'<testsuites><testcase classname="{binary}" name="test-{index}"/></testsuites>')
    return inventories, results


class FeatureArtifactTests(unittest.TestCase):
    def cli(self, inventories, results):
        return subprocess.run([sys.executable, str(Path(ci_checks.__file__)), "account-all",
                               "--inventories", str(inventories), "--results", str(results)],
                              capture_output=True, text=True)

    def test_all_feature_names_account_disjoint_real_results(self):
        with tempfile.TemporaryDirectory() as temporary:
            inventories, results = matrix_fixture(Path(temporary))
            completed = self.cli(inventories, results)
            self.assertEqual(completed.returncode, 0, completed.stdout + completed.stderr)
            self.assertEqual(completed.stdout.count('"passed": 4'), 4)
            self.assertEqual(completed.stdout.count('"pending": 0'), 4)

    def test_missing_and_extra_matrix_artifacts_fail(self):
        for shape in ("missing", "extra"):
            with self.subTest(shape=shape), tempfile.TemporaryDirectory() as temporary:
                inventories, results = matrix_fixture(Path(temporary))
                if shape == "missing":
                    (results / "shard-proofs-4/junit.xml").unlink()
                else:
                    extra = results / "shard-proofs-5/junit.xml"
                    extra.parent.mkdir()
                    extra.write_text("<testsuites/>")
                completed = self.cli(inventories, results)
                self.assertNotEqual(completed.returncode, 0)

    def test_duplicate_cases_still_fail_with_exact_artifact_names(self):
        with tempfile.TemporaryDirectory() as temporary:
            inventories, results = matrix_fixture(Path(temporary))
            (results / "shard-proofs-2/junit.xml").write_text((results / "shard-proofs-1/junit.xml").read_text())
            completed = self.cli(inventories, results)
            self.assertNotEqual(completed.returncode, 0)
            self.assertIn("duplicate test across shards", completed.stderr)



class CargoBootstrapTests(unittest.TestCase):
    def exercise(self, failed_call=0):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            log = root / "calls.jsonl"
            cargo = root / "cargo"
            cargo.write_text("#!" + sys.executable + "\n" +
                             "import json, os, pathlib, sys\n"
                             "log = pathlib.Path(os.environ['AXIOM_FETCH_PROBE_LOG'])\n"
                             "with log.open('a') as output:\n"
                             " output.write(json.dumps({'args': sys.argv[1:], 'cwd': os.getcwd()}) + '\\n')\n"
                             "count = len(log.read_text().splitlines())\n"
                             "raise SystemExit(37 if count == int(os.environ['AXIOM_FETCH_PROBE_FAIL_AT']) else 0)\n")
            cargo.chmod(0o755)
            env = dict(os.environ, PATH=str(root) + os.pathsep + os.environ["PATH"],
                       AXIOM_FETCH_PROBE_LOG=str(log), AXIOM_FETCH_PROBE_FAIL_AT=str(failed_call))
            completed = subprocess.run([sys.executable, str(Path(ci_checks.__file__)), "fetch"],
                                       env=env, capture_output=True, text=True)
            calls = [json.loads(line) for line in log.read_text().splitlines()]
            return completed, calls

    def test_fetch_prepares_both_locked_manifests_at_cli(self):
        completed, calls = self.exercise()
        self.assertEqual(completed.returncode, 0, completed.stderr)
        self.assertEqual([row["args"] for row in calls], [
            ["fetch", "--locked", "--manifest-path", "Cargo.toml"],
            ["fetch", "--locked", "--manifest-path", "tools/bench/native_consumer/Cargo.toml"]])
        self.assertTrue(all(row["cwd"] == str(ci_checks.ROOT / "axiom-smt") for row in calls))

    def test_fetch_failure_stops_before_later_consumers(self):
        for failed_call in (1, 2):
            with self.subTest(failed_call=failed_call):
                completed, calls = self.exercise(failed_call)
                self.assertNotEqual(completed.returncode, 0)
                self.assertEqual(len(calls), failed_call)
