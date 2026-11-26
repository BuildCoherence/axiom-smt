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
