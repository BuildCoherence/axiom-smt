from copy import deepcopy
import gzip
import json
from pathlib import Path
import shlex
import tempfile
import unittest
from unittest import mock

import reference_fleet as fleet
import x11_campaign as campaign
from materialize_2026_selection import canonical_json
from smtcomp_2026_selection_sources import OFFICIAL_COMMIT, SEEDS, SOURCE_SHA256, SOURCE_URL_PREFIX


class X11CampaignTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)
        self.keys = [f"non-incremental/QF_UF/test/{n}.smt2" for n in range(3)]
        benchmarks = []
        for key in self.keys:
            path = self.root / "inputs" / key
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text("(set-logic QF_UF)\n(assert true)\n(check-sat)\n")
            benchmarks.append({"id": key, "status": "sat", "tracks": {
                "SingleQuery": {"division": "QF_Equality", "scored": True}},
                "input": {"sha256": fleet.digest_file(path), "bytes": path.stat().st_size}})
        self.manifest = self.root / "selection-manifest.json"
        self.manifest.write_text(json.dumps({"schema": "axiom-smtcomp-2026-selection-v1",
            "official_commit": OFFICIAL_COMMIT, "seeds": list(SEEDS),
            "official_sources": {n: {"url": SOURCE_URL_PREFIX + n, "sha256": sha}
                                 for n, sha in SOURCE_SHA256.items()},
            "benchmarks": benchmarks, "selection_sha256": fleet.digest_bytes(canonical_json(benchmarks))}))
        self.binary = self.root / "solver"
        self.binary.write_text("fixture executable")
        self.source = self.root / "source.py"
        self.source.write_text("fixture source")
        self.solvers = {n: {"format": "smt2", "binary_sha256": fleet.digest_file(self.binary),
                           "arguments": ["{input}"], "source": "fixture"}
                        for n in ("candidate", "reference", "third")}
        self.bindings = {n: str(self.binary) for n in self.solvers}
        self.receipt = {"binary_sha256": fleet.digest_file(self.binary),
            "config_sha256": campaign._hash(self.solvers["candidate"]),
            "source_closure": [{"path": str(self.source), "sha256": fleet.digest_file(self.source)}],
            "effective_features": ["certify"], "actual_checker_level": "Lemma",
            "supported_logics": ["QF_UF"], "sat_original_query_checked": True,
            "unsat_runtime_checked": True}
        self.observed = []
        self.outcomes = {}
        self.output_counter = 0

    def plan(self, *, admission=None, leaders=None):
        return campaign.campaign_plan(admission or campaign.admit(self.manifest, self.keys),
            self.solvers, self.bindings, "candidate", self.receipt,
            {"cores": [16], "memory_bytes": 100_000_000},
            required_leaders=leaders or [], published_fallback={"Yices2": "published-only"})

    def fake_runner(self, job, output):
        fleet.validate_job(job)
        self.assertFalse(output.exists())
        self.assertEqual(len(job["fleet"]), 1)
        self.assertEqual(len(job["cases"]), 1)
        name, solver = next(iter(job["fleet"].items()))
        case, limits = job["cases"][0], job["limits"]
        limit = limits["wall_seconds"]
        self.observed.append((case["official_id"], name, limit))
        run_id = f"{case['id']}--{name}"
        root = output / run_id
        root.mkdir(parents=True)
        work = output / "work" / run_id
        work.mkdir(parents=True)
        self.assertEqual(list(work.iterdir()), [])
        argv = [job["bindings"][name], *(a.replace("{input}", case["path"]) for a in solver["arguments"])]
        env = {"LANG": "C", "LC_ALL": "C", "PATH": "/fixture", "TMPDIR": str(work)}
        runtime = {"version": fleet.BENCH_EXEC_VERSION, "adapter_revision_sha256": "a" * 64}
        request = {"solver": name, "case": case["id"], "binary": argv[0],
            "binary_sha256": solver["binary_sha256"], "config_sha256": campaign._hash(solver),
            "command_sha256": campaign._hash({"argv": argv, "env": env}),
            "input_sha256": case["sha256"], "resources_sha256": campaign._hash(limits),
            "runtime": runtime, "argv": argv, "env": env, "limits": limits,
            "adapter_revision_sha256": "a" * 64, "runner_argv_sha256": str(limit)}
        status, answer, wall, cpu = self.outcomes.get((case["official_id"], name, limit),
                                                    ("completed", "sat", 1.0, 1.0))
        command = ["runexec", "--timelimit", f"{limit}s", "--walltimelimit", f"{limit}s",
                   "--memlimit", f"{limits['memory_bytes']}B", "--", "fixture-shim", str(root / "request.json")]
        request["runner_argv_sha256"] = campaign._hash(command)
        prefix = shlex.join(command[command.index("--") + 1:]).encode() + fleet.run.OUTPUT_SEPARATOR
        output_bytes = prefix + ((answer or status) + "\n").encode()
        (root / "tool.output").write_bytes(output_bytes)
        q = {"request": request, "status": status, "logical": answer,
             "wall_seconds": wall, "cpu_seconds": cpu, "peak_memory_bytes": 100,
             "runner_returncode": 0, "tool_returnvalue": 0, "termination_reason": None,
             "output_sha256": fleet.digest_bytes(output_bytes)}
        (root / "qualification.json").write_text(json.dumps(q))
        (root / "request.json").write_text(json.dumps({"argv": argv, "env": env,
            "physical_cores": limits["cores"], **{k: limits[k] for k in
                ("wall_seconds", "cpu_seconds", "memory_bytes")}}))
        fields = {"returnvalue": "0"}
        if status == "timeout":
            fields["terminationreason"] = "walltime"
        if status == "crash":
            fields["returnvalue"] = "3"
        if status == "memout":
            fields["terminationreason"] = "memory"
        (root / "result.json").write_text(json.dumps({"command": command, "solver_argv": argv,
            "solver_env": env, "adapter_revision_sha256": runtime["adapter_revision_sha256"],
            "supervisor": {"runner_returncode": 0, "cgroup_after_cleanup": {"populated": False, "pids": []}},
            "outcome": {"accounting_valid": True, "tool_output_header_valid": True,
                        "runner_fields": fields, "metrics": {name: {"available": True, "value": value}
                            for name, value in (("wall", wall), ("cpu", cpu), ("peak_memory", 100))}}}))
        return {"records": [str((root / "qualification.json").relative_to(output))],
                "scheduled": 1, "attempted": 1}

    def run_plan(self, plan=None):
        self.output_counter += 1
        output = self.root / f"campaign-{self.output_counter}"
        result = campaign.run_campaign(plan or self.plan(), output, runner=self.fake_runner)
        with gzip.open(output / "rows.tsv.gz", "rt") as source:
            next(source)
            rows = [json.loads(line.split("\t", 3)[3]) for line in source]
        self.assertEqual(json.loads((output / "independent-score.json").read_text()), result["audit"])
        return result, rows

    def change_status(self, key, status):
        manifest = json.loads(self.manifest.read_text())
        next(b for b in manifest["benchmarks"] if b["id"] == key)["status"] = status
        manifest["selection_sha256"] = fleet.digest_bytes(canonical_json(manifest["benchmarks"]))
        self.manifest.write_text(json.dumps(manifest))

    def test_complete_two_limit_matrix_includes_candidate(self):
        plan = self.plan()
        result, rows = self.run_plan(plan)
        expected = {(key, name, limit) for key in self.keys for name in self.solvers for limit in (60, 1200)}
        self.assertEqual(set(self.observed), expected)
        self.assertEqual(len(self.observed), len(expected))
        self.assertEqual(result["matrix"]["expected"], 18)
        self.assertTrue(result["matrix"]["complete"])
        self.assertTrue(result["audit_matches"])
        self.assertEqual(result["audit"]["observed_records"], 18)
        self.assertFalse(result["verified"])
        self.assertIsNone(result["route_recommendation"])
        for solvers in ({}, {n: s for n, s in self.solvers.items() if n != "candidate"}):
            with self.assertRaisesRegex(ValueError, "candidate and references"):
                campaign.campaign_plan(plan["admission"], solvers,
                    {n: self.bindings[n] for n in solvers}, "candidate", self.receipt,
                    {"cores": [16], "memory_bytes": 100}, required_leaders=[])
        first_limit_order = []
        for key in self.keys:
            jobs = [x for x in self.observed if x[0] == key]
            first_limit_order.append(jobs[0][2])
            self.assertEqual([x[1] for x in jobs[:3]], [x[1] for x in reversed(jobs[3:])])
        self.assertEqual(first_limit_order, [60, 1200, 60])

    def test_original_and_scrambled_bindings_remain_distinct(self):
        original = campaign.admit(self.manifest, self.keys)
        scrambler = self.root / "scrambler"
        scrambler.write_text("scrambler fixture")
        receipts = []
        for m in original["members"]:
            path = self.root / "scrambled" / m["official_id"]
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text("; scrambled\n" + Path(m["original_path"]).read_text())
            receipts.append({"original_id": m["official_id"], "original_sha256": m["original_sha256"],
                "scrambled_path": str(path), "scrambled_sha256": fleet.digest_file(path),
                "scrambler": {"binary": str(scrambler), "binary_sha256": fleet.digest_file(scrambler),
                    "seed": SEEDS[0], "argv": [str(scrambler), "-term_annot", "pattern", "-seed", str(SEEDS[0])]}})
        admission = campaign.admit(self.manifest, self.keys, transforms=receipts)
        self.assertEqual(admission["variant"], "scrambled")
        for m in admission["members"]:
            self.assertNotEqual(m["original_sha256"], m["sha256"])
        original_job = []

        def published(job, manifest_path, source_dir):
            original_job.append(job)
            self.assertEqual(manifest_path, str(self.manifest))
            for case in job["cases"]:
                member = next(m for m in admission["members"] if m["id"] == case["id"])
                self.assertEqual(case["sha256"], member["original_sha256"])
                self.assertEqual(case["path"], member["original_path"])
            return {"published": True}, {}, {("SingleQuery", self.keys[0], "Yices2"): {
                "source": {"row_sha256": "a" * 64}, "result": "sat", "wall_seconds": 1}}

        with mock.patch.object(fleet, "published_evidence", side_effect=published):
            pinned = campaign.campaign_plan(admission, self.solvers, self.bindings,
                "candidate", self.receipt, {"cores": [16], "memory_bytes": 100_000_000},
                required_leaders=[], published_source_dir=self.root)
        self.assertEqual(len(original_job), 1)
        self.assertEqual(pinned["published_fallback"]["rows"][0]["official_id"], self.keys[0])
        self.assertIn("Yices2", pinned["required_leaders"])
        result, rows = self.run_plan(self.plan(admission=admission))
        self.assertTrue(result["matrix"]["complete"])
        for row in rows:
            m = next(m for m in admission["members"] if m["id"] == row["case"])
            self.assertEqual(row["qualification"]["request"]["input_sha256"], m["sha256"])
        for field in ("original_id", "original_sha256", "scrambled_sha256", "binary_sha256", "seed"):
            with self.subTest(field=field):
                bad = deepcopy(receipts)
                target = bad[0]["scrambler"] if field in ("binary_sha256", "seed") else bad[0]
                target[field] = 999 if field == "seed" else "0" * 64
                with self.assertRaises(ValueError):
                    campaign.admit(self.manifest, self.keys, transforms=bad)
        bad = deepcopy(receipts)
        del bad[0]["scrambler"]["binary_sha256"]
        with self.assertRaises((ValueError, KeyError)):
            campaign.admit(self.manifest, self.keys, transforms=bad)
        with self.assertRaises(ValueError):
            campaign.admit(self.manifest, self.keys[:-1] + ["non-incremental/QF_UF/test/alien.smt2"])

    def test_missing_duplicate_or_drifted_pair_invalidates_claim(self):
        plan = self.plan()
        _, rows = self.run_plan(plan)
        mutations = {"missing": rows[:-1], "duplicate": rows + [rows[0]]}
        for field in ("binary_sha256", "config_sha256", "command_sha256", "input_sha256", "resources_sha256"):
            changed = deepcopy(rows)
            changed[0]["qualification"]["request"][field] = "0" * 64
            mutations[field] = changed
        for field, value in (("cores", [17]), ("memory_bytes", 9)):
            changed = deepcopy(rows)
            r = changed[0]["qualification"]["request"]
            r["limits"][field] = value
            r["resources_sha256"] = campaign._hash(r["limits"])
            mutations[field] = changed
        for field in ("runtime", "env"):
            changed = deepcopy(rows)
            r = changed[0]["qualification"]["request"]
            r[field]["drift"] = "changed"
            r["command_sha256"] = campaign._hash({"argv": r["argv"], "env": r["env"]})
            mutations[field] = changed
        for label, changed in mutations.items():
            with self.subTest(label=label):
                report = campaign.campaign_report(plan, changed)
                self.assertFalse(report["matrix"]["complete"])
                self.assertFalse(report["verified"])
                self.assertIsNone(report["route_recommendation"])
                self.assertEqual(report["limits"]["60"]["selected_count"], 3)
                self.assertEqual(report["limits"]["1200"]["views"]["parallel"]["candidate"]["denominator"], 3)

    def test_fast_success_is_reexecuted_at_long_limit(self):
        plan = self.plan()
        result, rows = self.run_plan(plan)
        for key in self.keys:
            for name in self.solvers:
                self.assertEqual(sum(x == (key, name, 1200) for x in self.observed), 1)
        self.assertEqual(result["budget"]["long_requests_required"], 9)
        self.assertEqual(result["budget"]["fresh_60_union_residue"], [])
        pair = [r for r in rows if r["case"] == rows[0]["case"] and r["solver"] == rows[0]["solver"]]
        self.assertEqual(pair[0]["qualification"]["request"]["env"], pair[1]["qualification"]["request"]["env"])
        changed = deepcopy(rows)
        long = next(r for r in changed if r["limit"] == 1200)
        short = next(r for r in rows if r["limit"] == 60 and r["case"] == long["case"] and r["solver"] == long["solver"])
        long["qualification"] = deepcopy(short["qualification"])
        self.assertFalse(campaign.campaign_report(plan, changed)["matrix"]["complete"])
        long["qualification"]["request"]["limits"] = dict(plan["job"]["limits"], wall_seconds=1200, cpu_seconds=1200)
        long["qualification"]["request"]["resources_sha256"] = campaign._hash(long["qualification"]["request"]["limits"])
        long["qualification_path"] = short["qualification_path"]
        long["qualification_sha256"] = short["qualification_sha256"]
        self.assertFalse(campaign.campaign_report(plan, changed)["matrix"]["complete"])

    def test_inversion_and_tie_changes_have_instance_witnesses(self):
        key = self.keys[0]
        self.outcomes[(key, "candidate", 60)] = ("timeout", None, 60.0, 60.0)
        self.outcomes[(key, "candidate", 1200)] = ("completed", "sat", 61.0, 61.0)
        self.outcomes[(key, "reference", 60)] = ("completed", "sat", 40.0, 40.0)
        self.outcomes[(key, "reference", 1200)] = ("completed", "sat", 80.0, 80.0)
        self.outcomes[(key, "third", 60)] = ("completed", "sat", 40.0, 40.0)
        self.outcomes[(key, "third", 1200)] = ("completed", "sat", 61.0, 61.0)
        result, rows = self.run_plan()
        self.assertTrue(result["audit_matches"])
        changes = [c for c in result["changes"] if c["view"] == "parallel"]
        reversal = next(c for c in changes if (c["left"], c["right"]) == ("candidate", "reference"))
        self.assertEqual(reversal["kind"], "reversal")
        self.assertEqual((reversal["60"], reversal["1200"]), (1, -1))
        self.assertEqual([w["official_id"] for w in reversal["witnesses"]], [key])
        self.assertTrue(any(c["kind"] == "tie_transition" for c in changes))
        self.assertEqual(result["budget"]["fresh_60_union_residue"], [key])
        self.assertEqual(result["budget"]["long_residue_reservation_seconds"], 3600)
        self.assertFalse(result["verified"])
        self.assertIsNone(result["route_recommendation"])
        for limit in (60, 1200):
            data = result["limits"][str(limit)]["scorer_input"]
            self.assertEqual(data["limits"]["SingleQuery"]["wall_seconds"], limit)
            scored = result["limits"][str(limit)]["scorer_output"]["standings"]["SingleQuery"]["parallel"]["divisions"]
            for row in scored:
                stats = result["audit"]["limits"][str(limit)]["views"]["parallel"][row["solver"]]
                self.assertAlmostEqual(row["points"], stats["diagnostic_points"])

    def test_wrong_unknown_and_missing_leader_never_become_verified_win(self):
        self.change_status(self.keys[1], "unknown")
        self.change_status(self.keys[2], "unknown")
        for limit in (60, 1200):
            self.outcomes[(self.keys[0], "candidate", limit)] = ("completed", "unsat", 1.0, 1.0)
            self.outcomes[(self.keys[1], "reference", limit)] = ("completed", "sat", 1.0, 1.0)
            self.outcomes[(self.keys[1], "third", limit)] = ("completed", "unsat", 1.0, 1.0)
            self.outcomes[(self.keys[2], "candidate", limit)] = ("completed", "unsat", 1.0, 1.0)
        plan = self.plan(leaders=["Yices2"])
        result, rows = self.run_plan(plan)
        self.assertEqual(result["missing_leaders"], ["Yices2"])
        self.assertEqual(result["published_fallback"], {"Yices2": "published-only"})
        self.assertFalse(result["verified"])
        self.assertIsNone(result["route_recommendation"])
        self.assertTrue(result["audit_matches"])
        for limit in (60, 1200):
            entry = result["limits"][str(limit)]
            self.assertEqual(entry["removed_disagreements"], [self.keys[1]])
            self.assertEqual(entry["retained_count"], 2)
            self.assertEqual(entry["views"]["parallel"]["candidate"]["errors"], 2)
        for status in ("artifact_veto", "unsupported", "malformed", "harness_error", "unknown"):
            with self.subTest(status=status):
                changed = deepcopy(rows)
                changed[0]["qualification"].update(status=status, logical=None)
                bad = campaign.campaign_report(plan, changed)
                self.assertFalse(bad["verified"])
                self.assertIsNone(bad["route_recommendation"])
                self.assertIn(status, bad["raw_status_counts"])
        changed = deepcopy(rows)
        changed[0]["qualification"].update(status="completed", logical="unknown")
        unknown = campaign.campaign_report(plan, changed)
        self.assertFalse(unknown["verified"])
        self.assertEqual(unknown["limits"]["60"]["selected_count"], 3)

    def test_uf_subset_cannot_claim_equality_or_best_overall(self):
        manifest = json.loads(self.manifest.read_text())
        for index in range(300):
            manifest["benchmarks"].append({"id": f"non-incremental/QF_AX/test/{index}.smt2",
                "status": "sat", "tracks": {"SingleQuery": {"division": "QF_Equality", "scored": True}}})
        manifest["selection_sha256"] = fleet.digest_bytes(canonical_json(manifest["benchmarks"]))
        self.manifest.write_text(json.dumps(manifest))
        result, rows = self.run_plan()
        self.assertEqual(result["official_division"], "QF_Equality")
        self.assertEqual(result["population"], "QF_UF-only diagnostic subset")
        self.assertFalse(result["full_division_claim"])
        self.assertFalse(result["best_overall_claim"])
        for entry in result["limits"].values():
            self.assertTrue(all("diagnostic subset" in b["division"] for b in entry["scorer_input"]["benchmarks"]))

    def test_cpu_cap_solved_totals_and_par2_are_independently_recomputed(self):
        for limit in (60, 1200):
            self.outcomes[(self.keys[0], "candidate", limit)] = ("completed", "sat", 1.25, limit + 1.0)
            self.outcomes[(self.keys[1], "candidate", limit)] = ("completed", "sat", 25.0, 24.5)
            self.outcomes[(self.keys[2], "candidate", limit)] = ("completed", "unknown", 2.5, 1.5)
        result, rows = self.run_plan()
        self.assertTrue(result["audit_matches"])
        for limit in (60, 1200):
            views = result["audit"]["limits"][str(limit)]["views"]
            self.assertEqual(views["sequential"]["candidate"]["solved"], 1)
            self.assertEqual(views["parallel"]["candidate"]["solved"], 2)
            self.assertEqual(views["24"]["candidate"]["solved"], 1)
            self.assertEqual(views["parallel"]["candidate"]["solved_wall_seconds"], 26.25)
            self.assertEqual(views["parallel"]["candidate"]["par2_seconds"], 26.25 + 2 * limit)

    def test_independent_audit_detects_corrupted_ranking_helper(self):
        plan = self.plan()
        result, rows = self.run_plan(plan)
        before = campaign.independent_audit(plan, rows)
        with mock.patch.object(campaign, "_order", return_value=1):
            self.assertEqual(campaign.independent_audit(plan, rows), before)
            report = campaign.campaign_report(plan, rows)
        self.assertFalse(report["audit_matches"])
        self.assertIn("pairwise_orders", report["audit_mismatches"])

    def test_independent_audit_never_calls_scorer_seams(self):
        import best_overall_score

        plan = self.plan()
        report, rows = self.run_plan(plan)
        seams = ("score", "validate_input", "status_resolution", "view_contribution", "diagnostic_points")
        with mock.patch.multiple(best_overall_score, **{name: mock.DEFAULT for name in seams}) as patched:
            for function in patched.values():
                function.side_effect = AssertionError("independent audit called scorer")
            self.assertEqual(campaign.independent_audit(plan, rows), report["audit"])
        original = best_overall_score.diagnostic_points
        with mock.patch.object(best_overall_score, "diagnostic_points",
                               side_effect=lambda *args: original(*args) + 1):
            broken = campaign.campaign_report(plan, rows)
        self.assertEqual(broken["audit"], report["audit"])
        self.assertFalse(broken["audit_matches"])
        self.assertIn("60/views", broken["audit_mismatches"])

    def test_raw_accounting_and_request_drift_reject_qualification(self):
        plan = self.plan()
        result, rows = self.run_plan(plan)
        root = Path(rows[0]["qualification_path"]).parent
        for filename, mutate in (
                ("result.json", lambda r: r["outcome"]["metrics"]["cpu"].update(value=50)),
                ("result.json", lambda r: r["supervisor"]["cgroup_after_cleanup"].update(populated=True)),
                ("request.json", lambda r: r.update(cpu_seconds=2)),
                ("request.json", lambda r: r["env"].update(LANG="changed"))):
            with self.subTest(filename=filename):
                path = root / filename
                original = path.read_bytes()
                data = json.loads(original)
                mutate(data)
                path.write_text(json.dumps(data))
                report = campaign.campaign_report(plan, rows)
                self.assertFalse(report["matrix"]["complete"])
                self.assertTrue(report["audit_matches"])
                self.assertFalse(report["verified"])
                path.write_bytes(original)
        changed = deepcopy(rows)
        for row in changed:
            row["evidence_kind"] = "measured"
        report = campaign.campaign_report(plan, changed)
        self.assertFalse(report["matrix"]["complete"])
        self.assertFalse(report["verified"])

    def test_malformed_rows_stay_explicit_and_in_population(self):
        plan = self.plan()
        result, rows = self.run_plan(plan)
        for bad in (None, {"case": [], "solver": "candidate", "limit": 60},
                    {"case": rows[0]["case"], "solver": "candidate", "limit": 60,
                     "qualification": {"status": []}}):
            with self.subTest(row=bad):
                report = campaign.campaign_report(plan, rows + [bad])
                self.assertFalse(report["matrix"]["complete"])
                self.assertEqual(report["limits"]["60"]["selected_count"], 3)
                self.assertFalse(report["verified"])

    def test_fractional_par2_and_corrupt_scorer_are_audited(self):
        import best_overall_score

        self.outcomes[(self.keys[0], "candidate", 60)] = ("completed", "sat", 0.1, 0.1)
        plan = self.plan()
        report, rows = self.run_plan(plan)
        self.assertTrue(report["audit_matches"])
        original = best_overall_score.score

        def corrupt(data):
            result = original(data)
            result["standings"]["SingleQuery"]["parallel"]["divisions"][0]["points"] += 1
            return result

        with mock.patch.object(best_overall_score, "score", side_effect=corrupt):
            audit = campaign.independent_audit(plan, rows)
            broken = campaign.campaign_report(plan, rows)
        self.assertEqual(audit, report["audit"])
        self.assertFalse(broken["audit_matches"])

    def assert_malformed_runner_reporting(self, mutate):
        plan = self.plan()
        self.output_counter += 1
        output = self.root / f"malformed-{self.output_counter}"

        def malformed(job, active):
            summary = self.fake_runner(job, active)
            path = active / summary["records"][0]
            q = json.loads(path.read_text())
            adapter_path = path.parent / "result.json"
            adapter = json.loads(adapter_path.read_text())
            mutate(adapter)
            q["request"]["runner_argv_sha256"] = campaign._hash(adapter.get("command"))
            path.write_text(json.dumps(q))
            adapter_path.write_text(json.dumps(adapter))
            return summary

        result = campaign.run_campaign(plan, output, runner=malformed)
        with gzip.open(output / "rows.tsv.gz", "rt") as source:
            next(source)
            rows = [json.loads(line.split("\t", 3)[3]) for line in source]
        joined = campaign.join_matrix(plan, rows)
        self.assertFalse(joined["complete"])
        self.assertEqual(joined["expected"], 18)
        self.assertEqual(joined["observed"], 18)
        self.assertEqual(joined["accepted"], {})
        self.assertEqual(len(joined["issues"]), 18)
        self.assertEqual({i["reason"] for i in joined["issues"]}, {"malformed_record"})
        self.assertEqual(campaign.campaign_report(plan, rows), result)
        self.assertEqual(campaign.independent_audit(plan, rows), result["audit"])
        self.assertEqual(result["audit"]["accepted_keys"], [])
        self.assertTrue(result["audit_matches"])
        self.assertFalse(result["verified"])
        for limit in ("60", "1200"):
            self.assertEqual(result["limits"][limit]["selected_count"], 3)
            self.assertEqual(result["limits"][limit]["retained_count"], 3)
            for view in campaign.VIEWS:
                for name in self.solvers:
                    stats = result["limits"][limit]["views"][view][name]
                    self.assertEqual(stats["denominator"], 3)
                    self.assertEqual(stats["solved"], 0)
            for name in self.solvers:
                self.assertEqual(result["limits"][limit]["views"]["parallel"][name]["par2_seconds"],
                                 3 * 2 * int(limit))
        self.assertEqual((output / "summary.json").read_bytes(), fleet.canonical(result) + b"\n")
        self.assertEqual(json.loads((output / "independent-score.json").read_text()), result["audit"])

    def test_trailing_resource_flag_retains_invalid_rows_and_reports(self):
        def trailing(adapter):
            command = adapter["command"]
            index = command.index("--memlimit")
            del command[index:index + 2]
            command.append("--memlimit")

        self.assert_malformed_runner_reporting(trailing)

    def test_malformed_command_shapes_retain_invalid_rows_and_reports(self):
        for command in (None, "runexec --memlimit", [], ["runexec", None, "--"],
                        ["runexec", "--timelimit", "--walltimelimit", "60s", "--memlimit", "100B", "--", "shim"],
                        ["runexec", "--timelimit", "60s", "--walltimelimit", "60s", "--memlimit", "100B"],
                        ["runexec", "--timelimit", "60s", "--walltimelimit", "60s", "--memlimit", "100B", "--"]):
            with self.subTest(command=command):
                self.assert_malformed_runner_reporting(lambda a: a.update(command=command))

    def test_malformed_accounting_shapes_retain_invalid_rows_and_reports(self):
        mutations = (
            lambda a: a.update(supervisor=None),
            lambda a: a["supervisor"].update(cgroup_after_cleanup=[]),
            lambda a: a.update(outcome=[]),
            lambda a: a["outcome"].update(metrics=None),
            lambda a: a["outcome"]["metrics"].update(cpu=None),
            lambda a: a["outcome"]["metrics"]["cpu"].update(value="not-a-number"),
            lambda a: a["outcome"]["metrics"]["cpu"].update(value=True),
            lambda a: a["outcome"]["metrics"]["cpu"].update(value=float("inf")),
            lambda a: a["outcome"].update(runner_fields=[]),
            lambda a: a["outcome"]["runner_fields"].update(returnvalue="not-an-integer"),
            lambda a: a["outcome"]["runner_fields"].update(returnvalue=None),
            lambda a: a["outcome"]["runner_fields"].update(cputime="invalid"),
            lambda a: a["outcome"]["runner_fields"].update(exitsignal="invalid"),
        )
        for index, mutate in enumerate(mutations):
            with self.subTest(shape=index):
                self.assert_malformed_runner_reporting(mutate)

    def test_unparseable_retained_json_still_writes_reports(self):
        for filename, content in (("result.json", "{"), ("result.json", "null"),
                                  ("qualification.json", "{"), ("qualification.json", "null"),
                                  ("request.json", "[]")):
            with self.subTest(filename=filename, content=content):
                self.output_counter += 1
                output = self.root / f"bad-json-{self.output_counter}"

                def malformed(job, active):
                    summary = self.fake_runner(job, active)
                    path = active / summary["records"][0]
                    (path.parent / filename).write_text(content)
                    return summary

                result = campaign.run_campaign(self.plan(), output, runner=malformed)
                self.assertFalse(result["matrix"]["complete"])
                self.assertEqual(result["matrix"]["observed"], 18)
                self.assertEqual({i["reason"] for i in result["matrix"]["issues"]}, {"malformed_record"})
                self.assertFalse(result["verified"])
                self.assertTrue(result["audit_matches"])
                self.assertEqual(result["limits"]["60"]["views"]["parallel"]["candidate"]["denominator"], 3)
                self.assertEqual((output / "summary.json").read_bytes(), fleet.canonical(result) + b"\n")
                self.assertEqual(json.loads((output / "independent-score.json").read_text()), result["audit"])

    def test_diagnostic_points_cover_scorer_omitted_single_visible_solver(self):
        for key in self.keys:
            for limit in (60, 1200):
                for name in ("reference", "third"):
                    self.outcomes[(key, name, limit)] = ("completed", "sat", 25.0, 25.0)
        result, _ = self.run_plan()
        self.assertTrue(result["audit_matches"])
        for limit in ("60", "1200"):
            entry = result["limits"][limit]
            self.assertEqual(entry["scorer_output"]["standings"]["SingleQuery"]["24"]["divisions"], [])
            self.assertGreater(entry["views"]["24"]["candidate"]["diagnostic_points"], 0)
            self.assertEqual(entry["views"]["24"]["candidate"]["solved"], 3)
            self.assertEqual(entry["views"]["24"]["reference"]["diagnostic_points"], 0)

    def test_drifted_admission_and_source_closure_never_launch(self):
        for target in (self.source, self.manifest, self.root / "inputs" / self.keys[0]):
            with self.subTest(target=target):
                plan = self.plan()
                before = target.read_bytes()
                target.write_bytes(before + b" ")
                if target == self.manifest:
                    data = json.loads(before)
                    data["benchmarks"][0]["status"] = "unknown"
                    data["selection_sha256"] = fleet.digest_bytes(canonical_json(data["benchmarks"]))
                    target.write_text(json.dumps(data))
                with self.assertRaises(ValueError):
                    campaign.run_campaign(plan, self.root / "rejected", runner=self.fake_runner)
                self.assertEqual(self.observed, [])
                self.assertFalse((self.root / "rejected").exists())
                target.write_bytes(before)


if __name__ == "__main__":
    unittest.main()
