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


def tiered_workflow():
    data = workflow()
    template = data["jobs"]["check"]
    data["on"] = {"push": {"branches": ["relay/*"]},
                  "schedule": [{"cron": rules.WEEKLY_CRON}], "workflow_dispatch": {}}
    data["jobs"] = {name: copy.deepcopy(template) for name in
                    ("decision", "checks", "clippy", "archive", "test", "account", "python", "ci")}
    for name, job in data["jobs"].items():
        if name not in ("decision", "ci"):
            job["needs"] = ["decision"]
        if name in rules.HEAVY_JOBS:
            job["if"] = rules.FULL_CONDITION
    data["jobs"]["decision"]["permissions"] = {"contents": "read", "actions": "read"}
    data["jobs"]["ci"].update(name="ci", needs=[name for name in data["jobs"] if name != "ci"],
                                  **{"if": "always()"})
    return data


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

    def assert_cli(self, data, accepted):
        self.write(data)
        result = subprocess.run([sys.executable, str(Path(rules.__file__)), "--root", str(self.root)],
                                capture_output=True, text=True)
        self.assertEqual(result.returncode == 0, accepted, result.stdout + result.stderr)

    def test_all_allowed_hosted_runners_pass_cli(self):
        for runner in sorted(rules.HOSTED_RUNNERS):
            with self.subTest(runner=runner):
                data = workflow()
                data["jobs"]["check"]["runs-on"] = runner
                self.assert_cli(data, True)

    def test_namespace_runners_fail_for_every_formerly_allowed_trigger(self):
        for runner in ("namespace-profile-standard", "namespace-profile-no-cache", "namespace-profile-other"):
            for events in ("push", ["push"], {"push": {"branches": ["relay/*"]}},
                           {"schedule": [{"cron": "0 0 * * 1"}]}, "workflow_dispatch", ["workflow_dispatch"],
                           {"workflow_dispatch": {}}, {"pull_request": {}},
                           {"push": {}, "schedule": [{"cron": "0 0 * * 1"}], "workflow_dispatch": {}}):
                with self.subTest(runner=runner, events=events):
                    data = workflow()
                    data["on"] = events
                    data["jobs"]["check"]["runs-on"] = runner
                    self.assert_cli(data, False)

    def test_only_hosted_scalar_runner_labels_pass_cli(self):
        for runner in ("self-hosted", "custom", "${{ matrix.runner }}", ["ubuntu-24.04"],
                       ["namespace-profile-standard"], ["self-hosted", "namespace-profile-standard"],
                       {"group": "namespace-profile-standard"}, None):
            with self.subTest(runner=runner):
                data = workflow()
                data["jobs"]["check"]["runs-on"] = runner
                self.assert_cli(data, False)

    def test_missing_or_malformed_triggers_fail_cli(self):
        for events in (None, [], {}, "", [{"push": {}}], {"": {}}):
            with self.subTest(events=events):
                data = workflow()
                if events is None:
                    data.pop("on")
                else:
                    data["on"] = events
                self.assert_cli(data, False)

    def test_cache_actions_require_pinning_and_reject_nscloud(self):
        for action, accepted in (("actions/cache@" + "a" * 40, True),
                                 ("actions/cache@v4", False),
                                 ("namespacelabs/nscloud-cache-action@" + "a" * 40, False),
                                 ("namespacelabs/nscloud-cache-action/restore@" + "a" * 40, False),
                                 ("NamespaceLabs/NSCloud-Cache-Action@" + "a" * 40, False)):
            with self.subTest(action=action):
                data = workflow()
                data["jobs"]["check"]["steps"][0]["uses"] = action
                self.assert_cli(data, accepted)

    def test_github_hosted_pull_request_stays_allowed(self):
        data = workflow()
        data["on"] = {"pull_request": {}}
        self.assert_cli(data, True)

    def test_hosted_aggregates_require_relay_pushes_and_pull_requests(self):
        for aggregate in ("ci", "publication"):
            self.path = self.directory / (aggregate + ".yml")
            data = workflow()
            data["jobs"][aggregate] = {"name": aggregate, "runs-on": "ubuntu-24.04",
                                       "needs": ["check"], "if": "always()", "steps": [{"run": "true"}]}
            self.assert_cli(data, True)
            for events in ({"push": {"branches": ["relay/*"]}}, {"push": {"branches": ["main"]}},
                           {"workflow_dispatch": {}}, {"pull_request": {}},
                           {"push": {"branches": ["relay/*"], "paths": ["src/**"]}, "pull_request": {}},
                           "push", ["push"]):
                with self.subTest(aggregate=aggregate, events=events):
                    changed = copy.deepcopy(data)
                    changed["on"] = events
                    self.assert_cli(changed, False)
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


class TieredWorkflowTests(unittest.TestCase):
    write = WorkflowRuleTests.write
    assert_cli = WorkflowRuleTests.assert_cli

    def setUp(self):
        WorkflowRuleTests.setUp(self)
        self.path = self.directory / "ci.yml"

    def test_only_the_decision_job_receives_actions_read(self):
        data = tiered_workflow()
        self.assert_cli(data, True)
        for name in data["jobs"]:
            if name == "decision":
                continue
            changed = copy.deepcopy(data)
            changed["jobs"][name]["permissions"] = {"contents": "read", "actions": "read"}
            with self.subTest(job=name):
                self.assert_cli(changed, False)
        for scope in ({"contents": "read", "actions": "write"}, {"actions": "read"}, "read-all"):
            changed = copy.deepcopy(data)
            changed["jobs"]["decision"]["permissions"] = scope
            with self.subTest(scope=scope):
                self.assert_cli(changed, False)

    def test_conditional_full_families_and_always_aggregate_are_required(self):
        data = tiered_workflow()
        for name in data["jobs"]:
            changed = copy.deepcopy(data)
            if name in rules.HEAVY_JOBS:
                changed["jobs"][name]["if"] = "${{ needs.decision.outputs.mode == 'reuse' }}"
            elif name == "ci":
                changed["jobs"][name]["needs"].remove("archive")
            else:
                changed["jobs"][name]["if"] = "false"
            with self.subTest(job=name):
                self.assert_cli(changed, False)
        for name in ("checks", "python", *rules.HEAVY_JOBS):
            changed = copy.deepcopy(data)
            changed["jobs"][name]["needs"] = []
            with self.subTest(missing_decision=name):
                self.assert_cli(changed, False)

    def test_schedule_dispatch_filters_and_runner_switch(self):
        data = tiered_workflow()
        for runner, accepted in (("namespace-profile-standard", False), ("ubuntu-24.04", True)):
            changed = copy.deepcopy(data)
            for job in changed["jobs"].values():
                job["runs-on"] = runner
            with self.subTest(runner=runner):
                self.assert_cli(changed, accepted)
        for event in ("schedule", "workflow_dispatch"):
            changed = copy.deepcopy(data)
            del changed["on"][event]
            self.assert_cli(changed, False)
        changed = copy.deepcopy(data)
        changed["on"]["push"]["paths"] = ["crates/**"]
        self.assert_cli(changed, False)
        changed = copy.deepcopy(data)
        changed["on"]["schedule"] = [{"cron": "* * * * *"}]
        self.assert_cli(changed, False)
        self.path = self.directory / "publication.yml"
        self.assert_cli(data, False)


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
                                cwd=self.repo / "tools/bench", env=environment,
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
