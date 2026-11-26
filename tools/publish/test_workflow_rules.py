import copy
import json
import os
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

    def namespace_workflow(self, events):
        data = workflow()
        data["on"] = events
        data["jobs"]["check"]["runs-on"] = "namespace-profile-standard"
        return data

    def assert_cli(self, data, accepted):
        self.write(data)
        result = subprocess.run([sys.executable, str(Path(rules.__file__)), "--root", str(self.root)],
                                capture_output=True, text=True)
        self.assertEqual(result.returncode == 0, accepted, result.stdout + result.stderr)

    def test_namespace_push_passes_cli(self):
        self.assert_cli(self.namespace_workflow({"push": {"branches": ["relay/*"]}}), True)

    def test_namespace_schedule_passes_cli(self):
        self.assert_cli(self.namespace_workflow({"schedule": [{"cron": "0 0 * * 1"}]}), True)

    def test_namespace_workflow_dispatch_passes_cli(self):
        self.assert_cli(self.namespace_workflow({"workflow_dispatch": {}}), True)

    def test_namespace_safe_trigger_forms_and_combinations_pass_cli(self):
        for events in ("push", ["push"], "workflow_dispatch", ["workflow_dispatch"],
                       {"push": {}, "schedule": [{"cron": "0 0 * * 1"}], "workflow_dispatch": {}}):
            with self.subTest(events=events):
                self.assert_cli(self.namespace_workflow(events), True)

    def test_namespace_pull_request_fails_cli(self):
        self.assert_cli(self.namespace_workflow({"pull_request": {}}), False)

    def test_namespace_pull_request_target_fails_cli(self):
        self.assert_cli(self.namespace_workflow({"pull_request_target": {}}), False)

    def test_namespace_fork_capable_and_unknown_triggers_fail_cli(self):
        for event in ("workflow_run", "pull_request_review", "pull_request_review_comment", "issue_comment",
                      "issues", "check_run", "check_suite", "fork", "merge_group", "repository_dispatch",
                      "workflow_call", "unknown_event"):
            with self.subTest(event=event):
                self.assert_cli(self.namespace_workflow({event: {}}), False)

    def test_namespace_mixed_safe_and_unsafe_triggers_fail_cli(self):
        for event in ("pull_request", "pull_request_target", "workflow_run", "issue_comment", "unknown_event"):
            for events in ({"push": {}, event: {}}, ["push", event]):
                with self.subTest(events=events):
                    self.assert_cli(self.namespace_workflow(events), False)

    def test_namespace_missing_or_malformed_triggers_fail_cli(self):
        for events in (None, [], {}, "", [{"push": {}}], {"": {}}):
            with self.subTest(events=events):
                self.assert_cli(self.namespace_workflow(events), False)

    def test_namespace_exceptions_do_not_allow_other_runner_shapes(self):
        for runner in ("self-hosted", "namespace-profile-no-cache", "namespace-profile-other", "custom",
                       "${{ matrix.runner }}", ["namespace-profile-standard"],
                       ["self-hosted", "namespace-profile-standard"], {"group": "namespace-profile-standard"}):
            with self.subTest(runner=runner):
                data = self.namespace_workflow({"push": {}})
                data["jobs"]["check"]["runs-on"] = runner
                self.assert_cli(data, False)

    def test_github_hosted_pull_request_stays_allowed(self):
        data = workflow()
        data["on"] = {"pull_request": {}}
        self.assert_cli(data, True)

    def test_private_namespace_aggregates_require_only_relay_pushes(self):
        for aggregate in ("ci", "publication"):
            self.path = self.directory / (aggregate + ".yml")
            data = self.namespace_workflow({"push": {"branches": ["relay/*"]}})
            data["jobs"][aggregate] = {"name": aggregate, "runs-on": "namespace-profile-standard",
                                       "needs": ["check"], "if": "always()", "steps": [{"run": "true"}]}
            self.write(data)
            self.assertEqual(rules.check(self.path), [])
            for events in ({"push": {"branches": ["main"]}}, {"workflow_dispatch": {}},
                           {"push": {"branches": ["relay/*"]}, "pull_request": {}},
                           {"push": {"branches": ["relay/*"], "paths": ["src/**"]}}, "push", ["push"]):
                with self.subTest(aggregate=aggregate, events=events):
                    changed = copy.deepcopy(data)
                    changed["on"] = events
                    self.write(changed)
                    self.assertTrue(rules.check(self.path))
            self.path.unlink()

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


class BvProductMatrixTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)
        self.repo = Path(rules.__file__).resolve().parents[2]
        workflow = rules.load(self.repo / ".github/workflows/ci.yml")
        rows = workflow["jobs"]["clippy"]["strategy"]["matrix"]["include"]
        self.assertEqual(len(rows), 5)
        self.rows = {row["feature"]: row for row in rows}
        self.assertEqual(set(self.rows), {"plain", "proofs", "certify", "proofs-certify", "all"})
        self.cargo = self.root / "cargo"
        self.cargo.write_text("#!" + sys.executable + "\n" + '''
import json, os, sys
from pathlib import Path
args = sys.argv[1:]
Path(os.environ["BV_STUB_LOG"]).write_text(json.dumps(args))
if os.environ.get("BV_STUB_FAIL"):
    print("synthetic cargo failure", file=sys.stderr)
    sys.exit(17)
features = args[args.index("--features") + 1].split(",") if "--features" in args else []
actual = {"cfg_test": bool(os.environ.get("BV_STUB_BAD_RESULT")),
          "proofs": "proofs" in features, "certify": "certify" in features,
          "nested_shared": "sat", "wide": "sat", "conflicting": "unsat",
          "model_guard": "rejected", "distinct_arity": "refused",
          "qf_bv": "sat", "qf_bv_proofs": "rejected"}
print(json.dumps(actual))
''')
        self.cargo.chmod(0o755)

    def run_product(self, feature, **extra):
        output = self.root / feature
        output.mkdir()
        environment = dict(os.environ, CARGO=str(self.cargo),
                           AXIOM_BV_PRODUCT_TARGET_DIR=str(output / "target"),
                           AXIOM_BV_PRODUCT_OUT=str(output / "receipts"),
                           BV_STUB_LOG=str(output / "cargo.json"), **extra)
        result = subprocess.run([sys.executable, "-m", "unittest", self.rows[feature]["bv_test"]],
                                cwd=self.repo / "axiom-smt/tools/bench", env=environment,
                                capture_output=True, text=True)
        return output, result

    def test_configured_products_run_exact_existing_assertions_and_keep_receipts(self):
        self.assertFalse(self.rows["all"]["bv_test"])
        for feature, flags, receipt in (("plain", [], "default"),
                ("proofs", ["proofs"], "proofs"), ("certify", ["certify"], "certify"),
                ("proofs-certify", ["proofs", "certify"], "proofs-certify")):
            with self.subTest(feature=feature):
                output, result = self.run_product(feature)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                self.assertEqual(sorted(p.name for p in (output / "receipts").iterdir()),
                                 [receipt + ".json"])
                record = json.loads((output / "receipts" / (receipt + ".json")).read_text())
                self.assertEqual(record["features"], flags)
                self.assertEqual(record["returncode"], 0)
                self.assertFalse(record["observed"]["cfg_test"])
                argv = json.loads((output / "cargo.json").read_text())
                self.assertIn("--release", argv)
                self.assertIn("--no-default-features", argv)
                self.assertEqual(argv[argv.index("--example") + 1], "bv_product")

    def test_configured_product_failure_preserves_its_raw_receipt(self):
        for feature, extra in (("plain", {"BV_STUB_FAIL": "1"}),
                               ("proofs", {"BV_STUB_BAD_RESULT": "1"})):
            with self.subTest(feature=feature):
                output, result = self.run_product(feature, **extra)
                self.assertNotEqual(result.returncode, 0)
                receipt = "default" if feature == "plain" else feature
                record = json.loads((output / "receipts" / (receipt + ".json")).read_text())
                if feature == "plain":
                    self.assertEqual(record["returncode"], 17)
                    self.assertIn("synthetic cargo failure", record["stderr"])
                else:
                    self.assertTrue(record["observed"]["cfg_test"])
