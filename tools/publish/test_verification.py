import copy
from datetime import datetime, timedelta, timezone
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch
from urllib.error import HTTPError

import verification as v


NOW = datetime(2026, 11, 27, 12, 0, tzinfo=timezone.utc)
TIP = "a" * 40
BASE = "b" * 40
SOLVER = "st1:" + "1" * 64
INPUTS = "pi1:" + "2" * 64
REPO = "example/solver"


def entry(identifier=20, commit=BASE, event="push", branch="relay/11", age=timedelta(hours=1),
          attempt=1, status="completed", conclusion="success", full=True):
    finished = NOW - age
    run = {"id": identifier, "run_attempt": attempt, "head_sha": commit, "head_branch": branch,
           "event": event, "path": ".github/workflows/ci.yml", "status": status,
           "conclusion": conclusion if status == "completed" else None,
           "created_at": v.iso(finished - timedelta(hours=1)), "updated_at": v.iso(finished),
           "repository": {"full_name": REPO}, "head_repository": {"full_name": REPO}}
    jobs = []
    if status == "completed" and conclusion == "success":
        for index, name in enumerate(sorted(v.FULL_JOB_NAMES), 1):
            job = {"id": identifier * 100 + index, "run_id": identifier, "head_sha": commit,
                   "name": name, "status": "completed", "conclusion": "success",
                   "started_at": run["created_at"], "completed_at": run["updated_at"], "steps": []}
            if name == "ci":
                job["steps"] = [{"name": v.FULL_MARKER if full else v.REUSE_MARKER,
                                 "status": "completed", "conclusion": "success", "number": 7,
                                 "started_at": job["started_at"], "completed_at": job["completed_at"]}]
            jobs.append(job)
    return {"run": run, "jobs": jobs}


def snapshot(*entries):
    return {"schema": v.SNAPSHOT_SCHEMA, "repository": REPO, "main_sha": BASE,
            "fetched_at": v.iso(NOW), "runs": list(entries)}


def reused_entry(identifier=30, expanded=False, branch="relay/12"):
    value = entry(identifier, TIP, branch=branch, full=False, age=timedelta(minutes=5))
    fast = {"decision", "checks", "python", "ci"}
    value["jobs"] = [job for job in value["jobs"] if job["name"] in fast or expanded]
    if expanded:
        for job in value["jobs"]:
            if job["name"] not in fast:
                job["conclusion"] = "skipped"
    else:
        for index, family in enumerate(sorted(v.HEAVY_FAMILIES), 90):
            value["jobs"].append({"id": identifier * 100 + index, "run_id": identifier, "head_sha": TIP,
                                  "name": family, "status": "completed", "conclusion": "skipped",
                                  "started_at": value["run"]["created_at"], "completed_at": value["run"]["updated_at"]})
    return value


class PolicyTests(unittest.TestCase):
    def setUp(self):
        environment = {name: value for name, value in os.environ.items()
                       if not name.startswith("GITHUB_") and name != "GH_TOKEN"}
        self.patches = [patch.dict(os.environ, environment, clear=True),
                        patch.object(v.source_tree, "from_commit", return_value=SOLVER),
                        patch.object(v, "proof_inputs", return_value=INPUTS),
                        patch.object(v, "ancestor", side_effect=lambda repo, older, newer: older != "f" * 40)]
        for item in self.patches:
            item.start()
            self.addCleanup(item.stop)
        self.repo = Path("synthetic-repository")

    def decide(self, data=None, **kwargs):
        return v.decide(self.repo, TIP, data or snapshot(entry()), now=NOW, **kwargs)

    def test_identical_inputs_reuse_original_full_sha_and_time(self):
        result = self.decide()
        self.assertEqual(result["mode"], "reuse")
        self.assertEqual(result["proof"]["sha"], BASE)
        self.assertEqual(result["proof"]["verified_at"], v.iso(NOW - timedelta(hours=1)))
        self.assertFalse(result["repair"])

    def test_solver_or_verification_input_change_forces_full(self):
        for function, value in ((v.source_tree.from_commit, "st1:" + "3" * 64),
                                (v.proof_inputs, "pi1:" + "4" * 64)):
            with self.subTest(function=function):
                function.side_effect = lambda repo, revision, value=value: value if revision == TIP else (SOLVER if value.startswith("st1:") else INPUTS)
                self.assertEqual(self.decide()["mode"], "full")
                function.side_effect = None

    def test_schedule_dispatch_and_full_ref_force_work_without_claiming_repair(self):
        for kwargs in ({"event": "schedule"}, {"event": "workflow_dispatch"}, {"branch": "relay/full-12"}):
            with self.subTest(kwargs=kwargs):
                result = self.decide(**kwargs)
                self.assertEqual(result["mode"], "full")
                self.assertIsNone(result["proof"])
                self.assertFalse(result["repair"])

    def test_full_ref_does_not_bypass_prepare_red_and_repair_is_explicit(self):
        failed = entry(21, event="schedule", branch="main", conclusion="failure", age=timedelta(minutes=30))
        data = snapshot(entry(), failed)
        with self.assertRaisesRegex(v.VerificationError, "--repair"):
            self.decide(data, event="prepare", branch="relay/full-12")
        result = self.decide(data, event="prepare", repair=True)
        self.assertEqual((result["mode"], result["repair"]), ("full", True))
        self.assertEqual(result["blocking_failed_at"], failed["run"]["updated_at"])
        self.assertEqual(self.decide(data, event="push")["mode"], "full")

    def test_ten_day_expiry_refuses_ordinary_prepare_and_never_refreshes_from_reuse(self):
        proof = entry(age=timedelta(days=10, seconds=1))
        data = snapshot(proof, reused_entry())
        with self.assertRaises(v.VerificationError):
            self.decide(data, event="prepare")
        self.assertEqual(self.decide(data)["mode"], "full")
        self.assertEqual(self.decide(snapshot(entry(age=timedelta(days=10))))["mode"], "reuse")

    def test_recent_full_pass_repairs_older_red_schedule(self):
        failed = entry(21, event="schedule", branch="main", conclusion="failure", age=timedelta(hours=2))
        self.assertEqual(self.decide(snapshot(failed, entry()), event="prepare")["mode"], "reuse")

    def test_failed_forced_full_push_requires_repair_until_newer_complete_full_pass(self):
        failed = entry(21, branch="relay/full-12", conclusion="failure", age=timedelta(minutes=30))
        data = snapshot(entry(), failed)
        with self.assertRaisesRegex(v.VerificationError, "--repair"):
            self.decide(data, event="prepare")
        result = self.decide(data)
        self.assertEqual(result["mode"], "full")
        self.assertEqual(result["blocking_failed_at"], failed["run"]["updated_at"])
        self.assertEqual(self.decide(data, event="prepare", repair=True)["mode"], "full")
        newer = entry(22, branch="relay/full-13", age=timedelta(minutes=5))
        self.assertEqual(self.decide(snapshot(*data["runs"], newer), event="prepare")["mode"], "reuse")
        newer["jobs"].pop()
        with self.assertRaises(v.VerificationError):
            self.decide(snapshot(*data["runs"], newer), event="prepare")
        failed["run"]["head_branch"] = "relay/12"
        self.assertEqual(self.decide(data, event="prepare")["mode"], "reuse")

    def test_pending_new_schedule_keeps_prior_proof_but_pending_rerun_cannot_hide_red(self):
        pending = entry(21, event="schedule", branch="main", status="in_progress", age=timedelta())
        self.assertEqual(self.decide(snapshot(entry(), pending), event="prepare")["mode"], "reuse")
        old_failure = entry(21, event="schedule", branch="main", conclusion="failure", age=timedelta(minutes=30))
        pending["run"]["run_attempt"] = 2
        pending["run"]["created_at"] = old_failure["run"]["created_at"]
        with self.assertRaises(v.VerificationError):
            self.decide(snapshot(entry(), old_failure, pending), event="prepare")

    def test_missing_or_skipped_full_job_and_wrong_marker_never_create_proof(self):
        for plant in ("missing", "skipped", "duplicate", "marker", "wrong-attempt", "wrong-sha", "boolean-id"):
            with self.subTest(plant=plant):
                value = entry()
                if plant == "missing": value["jobs"].pop()
                elif plant == "skipped": value["jobs"][0]["conclusion"] = "skipped"
                elif plant == "duplicate": value["jobs"].append(copy.deepcopy(value["jobs"][0]))
                elif plant == "marker": next(job for job in value["jobs"] if job["name"] == "ci")["steps"][0]["name"] = v.REUSE_MARKER
                elif plant == "wrong-attempt": value["jobs"][0]["run_attempt"] = 9
                elif plant == "wrong-sha": value["jobs"][0]["head_sha"] = TIP
                else: value["jobs"][0]["id"] = True
                self.assertEqual(self.decide(snapshot(value))["mode"], "full")

    def test_partial_rerun_cannot_renew_old_full_age(self):
        old = entry(age=timedelta(days=11))
        partial = entry(attempt=2, age=timedelta(minutes=1))
        partial["run"]["created_at"] = old["run"]["created_at"]
        partial["jobs"] = [job for job in partial["jobs"] if job["name"] == "ci"]
        self.assertEqual(self.decide(snapshot(old, partial))["mode"], "full")

    def test_run_attempt_cannot_change_its_commit_or_branch(self):
        first = entry()
        second = copy.deepcopy(first)
        second["run"]["run_attempt"] = 2
        for field, value in (("head_sha", TIP), ("head_branch", "relay/99")):
            with self.subTest(field=field):
                changed = copy.deepcopy(second)
                changed["run"][field] = value
                with self.assertRaises(v.VerificationError): v.validate_snapshot(snapshot(first, changed), now=NOW)

    def test_foreign_fork_untrusted_ref_and_nonancestor_are_not_proofs(self):
        for plant in ("fork", "plant-ref", "foreign-workflow", "nonancestor"):
            with self.subTest(plant=plant):
                value = entry()
                if plant == "fork": value["run"]["head_repository"]["full_name"] = "foreign/fork"
                elif plant == "plant-ref": value["run"]["head_branch"] = "relay/plant-1"
                elif plant == "foreign-workflow": value["run"]["path"] = ".github/workflows/foreign.yml"
                else:
                    value["run"]["head_sha"] = "f" * 40
                    for job in value["jobs"]: job["head_sha"] = "f" * 40
                self.assertEqual(self.decide(snapshot(value))["mode"], "full")

    def test_snapshot_clock_repository_main_duplicate_and_boolean_run_ids_refuse(self):
        for plant in ("old", "future", "foreign", "main", "duplicate", "id", "attempt", "naive", "run-future"):
            with self.subTest(plant=plant):
                data = snapshot(entry())
                if plant == "old": data["fetched_at"] = v.iso(NOW - timedelta(minutes=15, microseconds=1))
                elif plant == "future": data["fetched_at"] = v.iso(NOW + timedelta(microseconds=1))
                elif plant == "foreign": data["repository"] = "foreign/repo"
                elif plant == "main": data["main_sha"] = TIP
                elif plant == "duplicate": data["runs"] *= 2
                elif plant == "id": data["runs"][0]["run"]["id"] = True
                elif plant == "attempt": data["runs"][0]["run"]["run_attempt"] = True
                elif plant == "naive": data["fetched_at"] = "2026-11-27T12:00:00"
                else: data["runs"][0]["run"]["updated_at"] = v.iso(NOW + timedelta(seconds=1))
                with self.assertRaises(v.VerificationError):
                    v.validate_snapshot(data, REPO, BASE, NOW)
        v.validate_snapshot({**snapshot(entry()), "fetched_at": v.iso(NOW - timedelta(minutes=15))}, REPO, BASE, NOW)

    def test_reused_decision_must_bind_current_and_original_git_identity(self):
        good = self.decide()
        for plant in ("tip", "source", "inputs", "proof-source", "proof-inputs", "sha", "id", "repair", "age", "field"):
            with self.subTest(plant=plant):
                bad = copy.deepcopy(good)
                if plant == "tip": bad["tip"] = BASE
                elif plant == "source": bad["source_tree"] = "st1:" + "f" * 64
                elif plant == "inputs": bad["proof_inputs"] = "pi1:" + "f" * 64
                elif plant == "proof-source": bad["proof"]["source_tree"] = "st1:" + "f" * 64
                elif plant == "proof-inputs": bad["proof"]["proof_inputs"] = "pi1:" + "f" * 64
                elif plant == "sha": bad["proof"]["sha"] = "f" * 40
                elif plant == "id": bad["proof"]["run_id"] = True
                elif plant == "repair": bad["repair"] = True
                elif plant == "age": bad["proof"]["verified_at"] = v.iso(NOW - timedelta(days=11))
                else: bad["unexpected"] = True
                with self.assertRaises(v.VerificationError):
                    v.validate_decision(self.repo, TIP, bad, NOW)
        with self.assertRaises(v.VerificationError):
            v.validate_decision(self.repo, TIP, good, NOW, "relay/full-12")

    def test_ci_aggregate_requires_exact_expected_statuses_and_decision(self):
        for mode in ("full", "reuse"):
            decision = self.decide(event="schedule") if mode == "full" else self.decide()
            needs = {name: {"result": "skipped" if mode == "reuse" and name in v.HEAVY_FAMILIES else "success"}
                     for name in v.FAST_FAMILIES | v.HEAVY_FAMILIES}
            needs["decision"]["outputs"] = {"decision": json.dumps(decision)}
            with patch.object(v, "utc_now", return_value=NOW):
                v.validate_ci_needs(self.repo, TIP, needs, decision, branch="relay/13")
                for name in needs:
                    bad = copy.deepcopy(needs)
                    bad[name]["result"] = "cancelled"
                    with self.assertRaises(v.VerificationError):
                        v.validate_ci_needs(self.repo, TIP, bad, decision, branch="relay/13")
                bad = copy.deepcopy(needs)
                bad["untracked"] = {"result": "success"}
                with self.assertRaises(v.VerificationError):
                    v.validate_ci_needs(self.repo, TIP, bad, decision, branch="relay/13")

    def test_ci_aggregate_uses_explicit_branch_despite_conflicting_environment(self):
        for mode in ("full", "reuse"):
            decision = self.decide(event="schedule") if mode == "full" else self.decide()
            needs = {name: {"result": "skipped" if mode == "reuse" and name in v.HEAVY_FAMILIES else "success"}
                     for name in v.FAST_FAMILIES | v.HEAVY_FAMILIES}
            needs["decision"]["outputs"] = {"decision": json.dumps(decision)}
            for branch, ambient in (("relay/13", "relay/full-13"), ("relay/full-13", "relay/13")):
                with self.subTest(mode=mode, branch=branch), \
                        patch.dict(os.environ, GITHUB_REF_NAME=ambient), patch.object(v, "utc_now", return_value=NOW):
                    if mode == "reuse" and branch == "relay/full-13":
                        with self.assertRaisesRegex(v.VerificationError, "full relay ref lost its full decision"):
                            v.validate_ci_needs(self.repo, TIP, needs, decision, branch=branch)
                    else:
                        v.validate_ci_needs(self.repo, TIP, needs, decision, branch=branch)

    def test_exact_full_requires_selected_sha_run_attempt_branch_and_fresh_session(self):
        data = snapshot(entry())
        with self.assertRaises(v.VerificationError): v.require_full(data, self.repo, TIP, now=NOW)
        current = entry(22, TIP, branch="relay/full-12")
        data["runs"].append(current)
        self.assertEqual(v.require_full(data, self.repo, TIP, run_id=22, run_attempt=1, branch="relay/full-12", now=NOW)["sha"], TIP)
        for kwargs in ({"run_id": 20}, {"run_attempt": 2}, {"branch": "relay/12"}, {"not_before": NOW}):
            with self.subTest(kwargs=kwargs), self.assertRaises(v.VerificationError):
                v.require_full(data, self.repo, TIP, now=NOW, **kwargs)

    def test_selected_ci_reuse_accepts_base_or_complete_matrix_skips_only(self):
        for expanded in (False, True):
            data = snapshot(entry(), reused_entry(expanded=expanded))
            self.assertEqual(v.require_ci_run(data, self.repo, TIP, 30, branch="relay/12", now=NOW)["mode"], "reuse")
            bad = copy.deepcopy(data)
            bad["runs"][-1]["jobs"].pop()
            with self.assertRaises(v.VerificationError): v.require_ci_run(bad, self.repo, TIP, 30, now=NOW)

    def test_selected_ci_reuse_accepts_unexpanded_skipped_clippy_name(self):
        reused = reused_entry()
        clippy = next(job for job in reused["jobs"] if job["name"] == "clippy")
        clippy["name"] = "clippy (${{ matrix.feature }})"
        result = v.require_ci_run(snapshot(entry(), reused), self.repo, TIP, 30, branch="relay/12", now=NOW)
        self.assertEqual(result["mode"], "reuse")
        self.assertEqual(result["proof"]["sha"], BASE)
        self.assertEqual(result["proof"]["run_id"], 20)

    def test_selected_ci_reuse_rejects_unknown_or_non_skipped_clippy_names(self):
        for name, conclusion in (("clippy (bogus)", "skipped"),
                                 ("clippy (${{ matrix.bogus }})", "skipped"),
                                 *(("clippy (${{ matrix.feature }})", conclusion)
                                   for conclusion in ("success", "failure", "cancelled"))):
            with self.subTest(name=name, conclusion=conclusion):
                reused = reused_entry()
                clippy = next(job for job in reused["jobs"] if job["name"] == "clippy")
                clippy.update(name=name, conclusion=conclusion)
                with self.assertRaisesRegex(v.VerificationError, "unexpected heavy skips"):
                    v.require_ci_run(snapshot(entry(), reused), self.repo, TIP, 30, now=NOW)

    def test_selected_ci_reuse_rejects_unexpanded_clippy_mixed_with_other_names(self):
        for expanded in (False, True):
            with self.subTest(expanded=expanded):
                reused = reused_entry(expanded=expanded)
                clippy = copy.deepcopy(next(job for job in reused["jobs"] if job["name"].startswith("clippy")))
                clippy.update(id=3999, name="clippy (${{ matrix.feature }})", conclusion="skipped")
                reused["jobs"].append(clippy)
                with self.assertRaisesRegex(v.VerificationError, "unexpected heavy skips"):
                    v.require_ci_run(snapshot(entry(), reused), self.repo, TIP, 30, now=NOW)

    def test_selected_ci_full_strengthens_reuse_but_markerless_or_other_branch_fails(self):
        data = snapshot(entry(), entry(30, TIP, branch="relay/full-12"))
        self.assertEqual(v.require_ci_run(data, self.repo, TIP, 30, branch="relay/full-12", now=NOW)["mode"], "full")
        with self.assertRaises(v.VerificationError): v.require_ci_run(data, self.repo, TIP, 30, branch="relay/12", now=NOW)
        bad = snapshot(entry(), reused_entry(branch="relay/full-12"))
        with self.assertRaises(v.VerificationError): v.require_ci_run(bad, self.repo, TIP, 30, now=NOW)

    def test_selected_reuse_after_new_red_schedule_is_refused(self):
        failed = entry(40, event="schedule", branch="main", age=timedelta(minutes=1), conclusion="failure")
        with self.assertRaises(v.VerificationError):
            v.require_ci_run(snapshot(entry(), reused_entry(), failed), self.repo, TIP, 30, now=NOW)

    def test_cli_writes_explicit_reuse_without_executing_heavy_children(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            environment = {"GITHUB_REPOSITORY": REPO, "GITHUB_SHA": TIP, "GITHUB_EVENT_NAME": "push",
                           "GITHUB_REF_NAME": "relay/12", "GITHUB_OUTPUT": str(root / "outputs"),
                           "GITHUB_STEP_SUMMARY": str(root / "summary")}
            with patch.dict(os.environ, environment), patch.object(v, "utc_now", return_value=NOW), \
                    patch.object(v.SOURCE_IMPL, "Git") as git, \
                    patch.object(v, "HttpActions"), patch.object(v, "collect", return_value=snapshot(entry())), \
                    patch.object(v.sys, "argv", ["verification.py", "decision"]), \
                    patch("sys.stdout", new=io.StringIO()):
                git.return_value.run.return_value = BASE.encode()
                self.assertEqual(v.main(), 0)
            self.assertIn("mode=reuse\n", (root / "outputs").read_text())
            self.assertEqual((root / "summary").read_text(), "reused from " + BASE + "\n")

    def test_forced_cli_does_not_need_metadata_and_never_claims_reuse(self):
        for event, branch in (("schedule", "main"), ("workflow_dispatch", "main"), ("push", "relay/full-12")):
            with self.subTest(event=event), tempfile.TemporaryDirectory() as temp:
                output = Path(temp) / "output"
                summary = Path(temp) / "summary"
                environment = {"GITHUB_REPOSITORY": REPO, "GITHUB_SHA": TIP, "GITHUB_EVENT_NAME": event,
                               "GITHUB_REF_NAME": branch, "GITHUB_OUTPUT": str(output),
                               "GITHUB_STEP_SUMMARY": str(summary)}
                with patch.dict(os.environ, environment), patch.object(v, "utc_now", return_value=NOW), \
                        patch.object(v.SOURCE_IMPL, "Git") as git, patch.object(v, "HttpActions") as http, \
                        patch.object(v, "ancestor", side_effect=lambda repo, older, newer:
                                     older == (BASE if event == "push" else TIP)), \
                        patch.object(v, "collect") as collect, patch.object(v.sys, "argv", ["verification.py", "decision"]), \
                        patch("sys.stdout", new=io.StringIO()):
                    git.return_value.run.return_value = BASE.encode()
                    self.assertEqual(v.main(), 0)
                    http.assert_not_called()
                    collect.assert_not_called()
                    if event != "push":
                        git.assert_not_called()
                self.assertIn("mode=full\n", output.read_text())
                decision = json.loads(next(line.removeprefix("decision=") for line in output.read_text().splitlines()
                                           if line.startswith("decision=")))
                self.assertIsNone(decision["proof"])
                self.assertFalse(decision["repair"])
                self.assertEqual(summary.read_text(), "full verification: " + decision["reason"] + "\n")


class FingerprintTests(unittest.TestCase):
    def files(self):
        registry = {"schema": 1, "modules": {"tools/bench/test_compile.py": "full", "tools/publish/test_light.py": "fast"},
                    "full_inputs": ["tools/bench/compiler_helper.py", "tools/bench/runtime_inputs/"]}
        return {"tools/publish/python-tiers.json": ("100644", json.dumps(registry).encode()),
                "crates/axiom-smt/tests/example.smt2": ("100644", b"(check-sat)"),
                "tools/bench/test_compile.py": ("100644", b"compile test"),
                "tools/bench/compiler_helper.py": ("100644", b"execute compiler"),
                "tools/bench/runtime_inputs/a.json": ("100644", b"{}"),
                "tools/publish/test_light.py": ("100644", b"pure test"),
                "tools/publish/scan.py": ("100644", b"scanner"), "README.md": ("100644", b"documentation")}

    def test_docs_scanner_and_pure_tools_do_not_invalidate_full_proof(self):
        files = self.files()
        original = v.proof_digest(files, SOLVER)
        for name in ("README.md", "tools/publish/scan.py", "tools/publish/test_light.py"):
            files[name] = ("100644", b"changed harmless to full proof")
        self.assertEqual(v.proof_digest(files, SOLVER), original)

    def test_solver_fixture_recipe_full_python_and_dependency_changes_invalidate(self):
        for name in ("axiom-smt/tests/legacy.smt2", "crates/axiom-smt/tests/example.smt2", ".github/workflows/ci.yml", "tools/bench/test_compile.py",
                     "tools/bench/compiler_helper.py", "tools/bench/runtime_inputs/a.json", "nix/default-dev-shell.nix"):
            with self.subTest(name=name):
                files = self.files()
                original = v.proof_digest(files, SOLVER)
                files[name] = ("100644", b"changed proof input")
                self.assertNotEqual(v.proof_digest(files, SOLVER), original)
        self.assertNotEqual(v.proof_digest(self.files(), SOLVER), v.proof_digest(self.files(), "st1:" + "f" * 64))

    def test_absence_modes_and_selected_ancestor_symlinks_are_bound(self):
        files = self.files()
        original = v.proof_digest(files, SOLVER)
        files["tools/bench/compiler_helper.py"] = ("100755", b"execute compiler")
        self.assertNotEqual(v.proof_digest(files, SOLVER), original)
        for path in ("tools/bench/compiler_helper.py", "crates/axiom-smt/tests"):
            bad = self.files()
            bad[path] = ("120000", b"outside")
            with self.assertRaises(v.VerificationError): v.proof_digest(bad, SOLVER)

    def test_declared_globs_bind_matches_and_symlink_boundaries(self):
        files = self.files()
        registry = json.loads(files["tools/publish/python-tiers.json"][1])
        registry["full_inputs"] = ["tools/bench/runtime_inputs/**/*.json"]
        files["tools/publish/python-tiers.json"] = ("100644", json.dumps(registry).encode())
        original = v.proof_digest(files, SOLVER)
        files["tools/bench/runtime_inputs/nested/input.json"] = ("100644", b"new input")
        self.assertNotEqual(v.proof_digest(files, SOLVER), original)
        files["tools/bench/runtime_inputs/nested"] = ("120000", b"outside")
        with self.assertRaises(v.VerificationError): v.proof_digest(files, SOLVER)

    def test_working_files_match_committed_fingerprint_and_bind_uncommitted_inputs(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            files = self.files()
            for name, (_, data) in files.items():
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(data)
            cache = root / "tools/gate/__pycache__/generated.pyc"
            cache.parent.mkdir(parents=True)
            cache.write_bytes(b"mutable interpreter cache")
            with patch.object(v.source_tree, "from_directory", return_value=SOLVER):
                original = v.proof_inputs_from_directory(root)
                self.assertEqual(original, v.proof_digest(files, SOLVER))
                (root / "tools/bench/runtime_inputs/a.json").write_text("changed runtime input")
                self.assertNotEqual(v.proof_inputs_from_directory(root), original)

    def test_working_symlink_and_nonregular_single_are_refused(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            (root / "tools/publish").mkdir(parents=True)
            (root / "tools/publish/python-tiers.json").symlink_to("outside")
            with self.assertRaises(v.VerificationError): v.proof_inputs_from_directory(root)
        files = self.files()
        files["tools/publish/ci_checks.py"] = ("040000", b"")
        with self.assertRaises(v.VerificationError): v.proof_digest(files, SOLVER)

    def test_invalid_registry_or_nonregular_input_fails(self):
        for registry in ({"schema": 2}, {"schema": 1, "modules": [], "full_inputs": []},
                         {"schema": 1, "modules": {}, "full_inputs": ["../foreign"]},
                         {"schema": 1, "modules": {"tools/publish/test_forgotten.py": "forgotten"}}):
            files = self.files()
            files["tools/publish/python-tiers.json"] = ("100644", json.dumps(registry).encode())
            with self.assertRaises(v.VerificationError): v.proof_digest(files, SOLVER)


class ReaderTests(unittest.TestCase):
    def test_complete_history_exposes_stale_proof_but_legacy_run_bootstraps_full(self):
        old = entry(20, age=timedelta(days=12))
        def api(endpoint):
            if endpoint == "actions/workflows/ci.yml/runs?per_page=100&page=1":
                return json.dumps({"total_count": 1, "workflow_runs": [old["run"]]}).encode()
            if endpoint == "actions/workflows/ci.yml/runs?event=schedule&per_page=1&page=1":
                return b'{"total_count":0,"workflow_runs":[]}'
            if endpoint == "actions/runs/20/attempts/1/jobs?per_page=100&page=1":
                return json.dumps({"total_count": len(old["jobs"]), "jobs": old["jobs"]}).encode()
            raise AssertionError(endpoint)
        reader = type("Reader", (), {"api": staticmethod(api)})()
        with patch.object(v, "ancestor", return_value=True), \
                patch.object(v.source_tree, "from_commit", return_value=SOLVER), \
                patch.object(v, "proof_inputs", return_value=INPUTS):
            result = v.collect(reader, REPO, BASE, NOW)
            with self.assertRaisesRegex(v.VerificationError, "--repair"):
                v.decide(Path("synthetic-repository"), TIP, result, event="prepare", now=NOW)
            next(job for job in old["jobs"] if job["name"] == "ci")["steps"] = []
            result = v.collect(reader, REPO, BASE, NOW)
            self.assertEqual(v.decide(Path("synthetic-repository"), TIP, result,
                                      event="prepare", now=NOW)["mode"], "full")

    def test_failed_forced_full_prior_attempt_survives_newer_full_run_id(self):
        good = entry(30)
        pending = entry(20, branch="relay/full-12", attempt=2, status="in_progress", age=timedelta())
        failed = entry(20, branch="relay/full-12", conclusion="failure", age=timedelta(minutes=30))
        pending["run"]["created_at"] = failed["run"]["created_at"] = v.iso(NOW - timedelta(days=30))
        def api(endpoint):
            if endpoint == "actions/workflows/ci.yml/runs?per_page=100&page=1":
                return json.dumps({"total_count": 2, "workflow_runs": [good["run"], pending["run"]]}).encode()
            if endpoint == "actions/workflows/ci.yml/runs?event=schedule&per_page=1&page=1":
                return b'{"total_count":0,"workflow_runs":[]}'
            if endpoint == "actions/runs/20/attempts/1": return json.dumps(failed["run"]).encode()
            if endpoint == "actions/runs/30/attempts/1/jobs?per_page=100&page=1":
                return json.dumps({"total_count": len(good["jobs"]), "jobs": good["jobs"]}).encode()
            raise AssertionError(endpoint)
        reader = type("Reader", (), {"api": staticmethod(api)})()
        result = v.collect(reader, REPO, BASE, NOW)
        self.assertEqual(len(result["runs"]), 3)
        with patch.object(v, "ancestor", return_value=True), \
                patch.object(v.source_tree, "from_commit", return_value=SOLVER), \
                patch.object(v, "proof_inputs", return_value=INPUTS), \
                self.assertRaisesRegex(v.VerificationError, "--repair"):
            v.decide(Path("synthetic-repository"), TIP, result, event="prepare", now=NOW)

    def test_old_schedule_does_not_hide_fresh_push_or_prior_failed_dispatch_attempt(self):
        good = entry(30)
        old = entry(10, event="schedule", branch="main", age=timedelta(days=12))
        pending = entry(20, event="workflow_dispatch", branch="main", attempt=2,
                        status="in_progress", age=timedelta())
        failed = entry(20, event="workflow_dispatch", branch="main", conclusion="failure",
                       age=timedelta(minutes=30))
        pending["run"]["created_at"] = failed["run"]["created_at"]
        calls = []
        def api(endpoint):
            calls.append(endpoint)
            if endpoint == "actions/workflows/ci.yml/runs?per_page=100&page=1":
                return json.dumps({"total_count": 2, "workflow_runs": [good["run"], pending["run"]]}).encode()
            if endpoint == "actions/workflows/ci.yml/runs?event=schedule&per_page=1&page=1":
                return json.dumps({"total_count": 1, "workflow_runs": [old["run"]]}).encode()
            if endpoint == "actions/runs/20/attempts/1": return json.dumps(failed["run"]).encode()
            for value in (good, old):
                if endpoint == f"actions/runs/{value['run']['id']}/attempts/1/jobs?per_page=100&page=1":
                    return json.dumps({"total_count": len(value["jobs"]), "jobs": value["jobs"]}).encode()
            raise AssertionError(endpoint)
        reader = type("Reader", (), {"api": staticmethod(api)})()
        result = v.collect(reader, REPO, BASE, NOW)
        self.assertEqual(result["runs"][0]["run"]["id"], 30)
        self.assertIn("actions/runs/20/attempts/1", calls)
        self.assertEqual({item["run"]["id"] for item in result["runs"]}, {10, 20, 30})

    def test_selected_older_resume_run_is_collected_after_a_newer_full_proof(self):
        good = entry(20)
        selected = reused_entry(15)
        def api(endpoint):
            if endpoint == "actions/workflows/ci.yml/runs?per_page=100&page=1":
                return json.dumps({"total_count": 1, "workflow_runs": [good["run"]]}).encode()
            if endpoint == "actions/runs/15": return json.dumps(selected["run"]).encode()
            if endpoint == "actions/workflows/ci.yml/runs?event=schedule&per_page=1&page=1":
                return b'{"total_count":0,"workflow_runs":[]}'
            for value in (good, selected):
                if endpoint == f"actions/runs/{value['run']['id']}/attempts/1/jobs?per_page=100&page=1":
                    return json.dumps({"total_count": len(value["jobs"]), "jobs": value["jobs"]}).encode()
            raise AssertionError(endpoint)
        reader = type("Reader", (), {"api": staticmethod(api)})()
        result = v.collect(reader, REPO, BASE, NOW, run_id=15)
        self.assertEqual({item["run"]["id"] for item in result["runs"]}, {15, 20})

    def test_real_job_shape_uses_attempt_specific_endpoint_and_keeps_failed_prior_attempt(self):
        good = entry()
        pending = entry(21, event="schedule", branch="main", attempt=2, status="in_progress", age=timedelta())
        failed = entry(21, event="schedule", branch="main", conclusion="failure", age=timedelta(minutes=30))
        pending["run"]["created_at"] = failed["run"]["created_at"]
        calls = []
        def api(endpoint):
            calls.append(endpoint)
            if endpoint == "actions/workflows/ci.yml/runs?per_page=100&page=1":
                return json.dumps({"total_count": 2, "workflow_runs": [pending["run"], good["run"]]}).encode()
            if endpoint == "actions/workflows/ci.yml/runs?event=schedule&per_page=1&page=1":
                return json.dumps({"total_count": 1, "workflow_runs": [pending["run"]]}).encode()
            if endpoint == "actions/runs/21/attempts/1": return json.dumps(failed["run"]).encode()
            if endpoint == "actions/runs/20/attempts/1/jobs?per_page=100&page=1":
                return json.dumps({"total_count": len(good["jobs"]), "jobs": good["jobs"]}).encode()
            raise AssertionError(endpoint)
        reader = type("Reader", (), {"api": staticmethod(api)})()
        result = v.collect(reader, REPO, BASE, NOW)
        self.assertEqual(len(result["runs"]), 3)
        self.assertIn("actions/runs/21/attempts/1", calls)
        self.assertEqual(result["runs"][0]["run"]["run_attempt"], 2)

    def test_pagination_is_complete_or_fails(self):
        pages = [{"total_count": 101, "jobs": [{}] * 100}, {"total_count": 101, "jobs": [{}]}]
        reader = type("Reader", (), {"api": lambda self, endpoint: json.dumps(pages.pop(0)).encode()})()
        self.assertEqual(len(v._page(reader, "actions/runs/1/attempts/1/jobs", "jobs")), 101)
        reader = type("Reader", (), {"api": lambda self, endpoint: b'{"total_count":2,"jobs":[{}]}'})()
        with self.assertRaises(v.VerificationError): v._page(reader, "endpoint", "jobs")

    def test_duplicate_json_fields_and_repository_confusion_refuse(self):
        with self.assertRaises(v.VerificationError): v.parse_json('{"schema":1,"schema":2}')
        data = snapshot(entry())
        data["runs"][0]["run"]["repository"]["full_name"] = "foreign/repo"
        with self.assertRaises(v.VerificationError): v.validate_snapshot(data, now=NOW)

    def test_http_reader_accepts_metadata_get_only_and_never_logs_token(self):
        reader = v.HttpActions(REPO, "synthetic-secret-token")
        for endpoint in ("actions/jobs/1/logs", "actions/artifacts/1", "actions/../../../foreign", "contents/file", "https://foreign/"):
            with self.subTest(endpoint=endpoint), patch.object(v, "urlopen") as opener:
                with self.assertRaises(v.VerificationError): reader.api(endpoint)
                opener.assert_not_called()
        response = io.BytesIO(b'{"total_count":0,"workflow_runs":[]}')
        with patch.object(v, "urlopen", return_value=response) as opener:
            reader.api("actions/workflows/ci.yml/runs?per_page=100&page=1")
            request = opener.call_args.args[0]
            self.assertEqual(request.get_method(), "GET")
            self.assertEqual(request.full_url, "https://api.github.com/repos/" + REPO + "/actions/workflows/ci.yml/runs?per_page=100&page=1")
        with patch.object(v, "urlopen", side_effect=HTTPError("url", 403, "secret body", {}, None)):
            with self.assertRaises(v.VerificationError) as caught: reader.api("actions/workflows/ci.yml/runs")
            self.assertNotIn("synthetic-secret-token", str(caught.exception))
            self.assertNotIn("secret body", str(caught.exception))


class EnvironmentSuiteTests(unittest.TestCase):
    def test_suite_under_full_normal_and_unset_runner_refs(self):
        suites = unittest.defaultTestLoader.loadTestsFromName(__name__)
        cases = [case for suite in suites for case in suite
                 if type(case).__module__ == __name__ and type(case) is not type(self)]
        classes = sorted({type(case).__name__ for case in cases})
        self.assertTrue(classes)
        expected = len(cases)
        command = [sys.executable, "-m", "unittest", *["test_verification." + name for name in classes]]
        for branch in ("relay/full-13", "relay/13", None):
            with self.subTest(branch=branch), tempfile.TemporaryDirectory() as temp:
                output, summary = Path(temp) / "output", Path(temp) / "summary"
                output.write_text("runner output sentinel\n")
                summary.write_text("runner summary sentinel\n")
                environment = {name: value for name, value in os.environ.items()
                               if not name.startswith("GITHUB_") and name != "GH_TOKEN"}
                environment.update(GITHUB_REPOSITORY=REPO, GITHUB_SHA=TIP, GITHUB_EVENT_NAME="push",
                                   GITHUB_ACTIONS="true", GITHUB_OUTPUT=str(output),
                                   GITHUB_STEP_SUMMARY=str(summary), GH_TOKEN="synthetic-runner-token")
                if branch is not None:
                    environment["GITHUB_REF_NAME"] = branch
                completed = subprocess.run(command, cwd=Path(__file__).resolve().parent, env=environment,
                                           capture_output=True, text=True, timeout=60)
                self.assertEqual(completed.returncode, 0, completed.stdout + completed.stderr)
                self.assertIn(f"Ran {expected} tests in ", completed.stderr)
                self.assertTrue(completed.stderr.rstrip().endswith("OK"), completed.stderr)
                self.assertEqual(output.read_text(), "runner output sentinel\n")
                self.assertEqual(summary.read_text(), "runner summary sentinel\n")


if __name__ == "__main__":
    unittest.main()
