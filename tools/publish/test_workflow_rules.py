import copy
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import yaml

import workflow_rules as rules


def workflow():
    return {"on": {"push": {"branches": ["relay/*"]}, "pull_request": {}},
            "permissions": {"contents": "read"}, "jobs": {"check": {
                "runs-on": "ubuntu-24.04", "steps": [{"uses": "owner/action@" + "a" * 40},
                                                        {"run": "true"}]}}}


class WorkflowRuleTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)
        self.directory = self.root / ".github/workflows"
        self.directory.mkdir(parents=True)
        self.path = self.directory / "plant.yml"

    def write(self, data):
        self.path.write_text(yaml.safe_dump(data, sort_keys=False))

    def test_clean_hosted_workflow_passes_cli(self):
        self.write(workflow())
        result = subprocess.run([sys.executable, str(Path(rules.__file__)), "--root", str(self.root)],
                                capture_output=True, text=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_each_forbidden_workflow_plant_fails_cli(self):
        for name in ("pull_request_target", "workflow_run", "self-hosted", "namespace-profile-standard",
                     "namespace-profile-no-cache", "expression", "runner-group", "runner-list", "unpinned",
                     "permissions-missing", "permissions-write", "job-permissions", "terms-outside"):
            with self.subTest(plant=name):
                data = workflow()
                job = data["jobs"]["check"]
                if name in ("pull_request_target", "workflow_run"):
                    data["on"][name] = {}
                elif name in ("self-hosted", "namespace-profile-standard", "namespace-profile-no-cache"):
                    job["runs-on"] = name
                elif name == "expression":
                    job["runs-on"] = "${{ matrix.runner }}"
                elif name == "runner-group":
                    job["runs-on"] = {"group": "custom"}
                elif name == "runner-list":
                    job["runs-on"] = ["ubuntu-24.04"]
                elif name == "unpinned":
                    job["steps"][0]["uses"] = "owner/action@v1"
                elif name == "permissions-missing":
                    data.pop("permissions")
                elif name == "permissions-write":
                    data["permissions"]["contents"] = "write"
                elif name == "job-permissions":
                    job["permissions"] = {"issues": "write"}
                else:
                    job["env"] = {"PRIVATE": "${{ secrets.DENY_TERMS }}"}
                self.write(data)
                result = subprocess.run([sys.executable, str(Path(rules.__file__)), "--root", str(self.root)],
                                        capture_output=True, text=True)
                self.assertNotEqual(result.returncode, 0, name)

    def test_scan_job_has_the_exact_name(self):
        data = workflow()
        data["jobs"] = {"scan": data["jobs"]["check"]}
        data["jobs"]["scan"].update(name="scan", env={"DENY_TERMS": "${{ secrets.DENY_TERMS }}"})
        data["jobs"]["publication"] = {"name": "publication", "runs-on": "ubuntu-24.04",
                                       "if": "always()", "needs": ["scan"], "steps": [{"run": "true"}]}
        self.path = self.directory / "publication.yml"
        self.write(data)
        self.assertEqual(rules.check(self.path), [])
        data["jobs"]["scan"]["name"] = "other"
        self.write(data)
        self.assertTrue(rules.check(self.path))

    def test_ci_scan_named_job_cannot_read_private_terms(self):
        data = workflow()
        data["jobs"]["scan"] = {"name": "scan", "runs-on": "ubuntu-24.04",
                                "env": {"PRIVATE": "${{ secrets.DENY_TERMS }}"},
                                "steps": [{"run": "true"}]}
        data["jobs"]["ci"] = {"name": "ci", "runs-on": "ubuntu-24.04", "if": "always()",
                              "needs": ["check", "scan"], "steps": [{"run": "true"}]}
        self.path = self.directory / "ci.yml"
        self.write(data)
        self.assertIn("scan: private terms outside scan job", rules.check(self.path))

    def test_duplicate_and_alias_yaml_fail_closed(self):
        for body in ("on: push\non: pull_request\n", "jobs: {a: &job {runs-on: ubuntu-24.04}, b: *job}\n"):
            self.path.write_text(body)
            with self.assertRaises(rules.RulesError):
                rules.load(self.path)

    def test_aggregate_requires_every_job_and_always(self):
        data = workflow()
        data["jobs"]["ci"] = {"name": "ci", "runs-on": "ubuntu-24.04", "needs": ["check"],
                              "if": "always()", "steps": [{"run": "true"}]}
        self.path = self.directory / "ci.yml"
        self.write(data)
        self.assertEqual(rules.check(self.path), [])
        for key, value in (("if", "success()"), ("needs", [])):
            changed = copy.deepcopy(data)
            changed["jobs"]["ci"][key] = value
            self.write(changed)
            self.assertTrue(rules.check(self.path))
