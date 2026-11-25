import copy
import hashlib
import json
import os
from pathlib import Path
import shlex
import sys
import tempfile
import time
import unittest
from unittest import mock

import execution


CORES = [0, 1, 2, 3]
CONVENTION = {"status_exit_codes": [0], "unsupported_exit_codes": [0, 1],
              "error_exit_codes": [0, 1]}


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


class ExecutionTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="full-corpus-execution-")
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.original = self.root / "original.smt2"
        self.original.write_text("(set-logic QF_UF)\n(check-sat)\n")
        self.binary = self.root / "solver"
        self.binary.write_text("fixture")
        self.python = self.root / "python"
        self.python.write_text("python fixture")
        self.shim = self.root / "shim.py"
        self.shim.write_text("shim fixture")
        self.row = {"ordinal": 1, "run_id": "full-00001-p1-axiom", "case_id": "full-00001",
                    "solver": "axiom", "stage": "census", "pass": 1, "shard": "base-000"}
        self.row["request"] = {"run_id": self.row["run_id"],
                               "argv": [str(self.python), str(self.shim),
                                        str(self.root / "results" / self.row["run_id"] /
                                            "comparator-affinity.json"), "0,1,2,3",
                                        str(self.binary), str(self.original)],
                               "env": {"LANG": "C"}, "physical_cores": CORES,
                               "cwd": str(self.root / "runs" / self.row["run_id"]),
                               "output_dir": str(self.root / "results"),
                               "cpu_seconds": 80, "wall_seconds": 20, "memory_bytes": 30_000_000_000}
        self.template = {"cases": [{"case_id": "full-00001", "bytes": self.original.stat().st_size,
                                    "sha256": sha(self.original)}],
                         "schedule": {"rows": [{k: v for k, v in self.row.items() if k != "request"}]},
                         "base_limits": {"whole_campaign_wall_seconds": 100,
                                         "per_shard_wall_seconds": 50,
                                         "max_invocation_allocation_seconds": 1}}
        self.manifest = {"requests": [self.row], "file_pins": [
            {"path": str(path), "bytes": path.stat().st_size, "sha256": sha(path)}
            for path in (self.python, self.shim, self.binary)],
            "response_conventions": {"axiom": CONVENTION}}
        self.template_path = self.root / "template.json"
        self.template_path.write_text(json.dumps(self.template))
        self.manifest_path = self.root / "manifest.json"
        self.manifest_path.write_text(json.dumps(self.manifest))
        self.prepared = {"template": self.template, "manifest": self.manifest,
                         "template_path": self.template_path,
                         "template_sha256": sha(self.template_path),
                         "manifest_path": self.manifest_path,
                         "manifest_sha256": sha(self.manifest_path),
                         "root": self.root, "lanes": [CORES], "host": {},
                         "case_by_id": {"full-00001": self.template["cases"][0]}}

    def result(self, response="status", exit_code=0, execution_status="completed"):
        request = self.row["request"]
        return {"run_id": request["run_id"], "solver_argv": request["argv"],
                "solver_env": request["env"],
                "adapter_revision_sha256": hashlib.sha256(
                    (execution.BENCH / "run.py").read_bytes() +
                    (execution.BENCH / "exec_solver.py").read_bytes()).hexdigest(),
                "supervisor": {"owned_cgroup": "/scope", "runner_returncode": 0,
                               "cgroup_after_cleanup":
                               {"path": "/scope", "populated": False, "pids": []},
                               "cleanup_failed": False},
                "outcome": {"accounting_valid": True, "tool_output_header_valid": True,
                            "metrics": {name: {"available": True, "value": value}
                                        for name, value in (("wall", 0.2), ("cpu", 0.1),
                                                            ("peak_memory", 1024))},
                            "solver_response_kind": response,
                            "execution_status": execution_status,
                            "logical_result": "sat" if response == "status" else None,
                            "valid_completed_run": response == "status" and exit_code == 0,
                            "tool_returnvalue": exit_code,
                            "tool_exitsignal": None}}

    def marker(self):
        return {"expected_affinity": CORES, "observed_affinity": CORES,
                "comparator_argv": self.row["request"]["argv"][4:],
                "cgroup": "0::/fake"}

    def classify(self, result, marker=None):
        with mock.patch.object(execution.run, "scope_from_membership", return_value=Path("/scope")):
            return execution.classify_result(result, self.row["request"], CORES,
                                             CONVENTION, marker or self.marker())

    def stop_batch(self, elapsed=1, shards=None):
        if shards is None:
            shards = {event["shard"]: elapsed / 2 for event in execution.ledger_events(
                self.root / "results" / "attempts.jsonl") if event["state"] == "reserved"}
        execution.append_fsync(self.root / "results" / "attempts.jsonl", {
            "state": "batch_stop", "phase": "census", "elapsed_seconds": elapsed,
            "shard_elapsed_seconds": shards})

    def add_row(self, solver, stage_pass, ordinal, shard):
        row = copy.deepcopy(self.row)
        row.update({"ordinal": ordinal, "run_id": f"full-00001-p{stage_pass}-{solver}",
                    "solver": solver, "pass": stage_pass,
                    "stage": "census" if stage_pass == 1 else "panel", "shard": shard})
        row["request"]["run_id"] = row["run_id"]
        row["request"]["cwd"] = str(self.root / "runs" / row["run_id"])
        row["request"]["argv"][2] = str(self.root / "results" / row["run_id"] /
                                          "comparator-affinity.json")
        self.manifest["requests"].append(row)
        self.template["schedule"]["rows"].append({key: value for key, value in row.items()
                                                   if key != "request"})
        self.manifest["response_conventions"][solver] = CONVENTION
        return row

    def save_schedule(self):
        self.template_path.write_text(json.dumps(self.template))
        self.manifest_path.write_text(json.dumps(self.manifest))
        self.prepared["template_sha256"] = sha(self.template_path)
        self.prepared["manifest_sha256"] = sha(self.manifest_path)

    def continuation_packet(self, prior, phase, budget=100):
        packet = {"schema": "axiom-qf-uf-full-continuation-v1", "phase": phase,
                  "manifest_sha256": self.prepared["manifest_sha256"],
                  "template_sha256": self.prepared["template_sha256"],
                  "prior_ledger_sha256": prior["ledger_sha256"],
                  "prior_batch_sha256": sha(self.root / "results" / "batch-start.json"),
                  "new_total_budget_seconds": budget,
                  "allowed_run_ids": prior["partition"]["untouched"]}
        path = self.root / "continuation.json"
        path.write_text(json.dumps(packet))
        return path

    def retained_batch(self):
        result_root = self.root / "results"
        result_root.mkdir()
        execution.durable_json(result_root / "batch-start.json", {
            "manifest_sha256": self.prepared["manifest_sha256"],
            "template_sha256": self.prepared["template_sha256"],
            "lanes": self.prepared["lanes"], "phase": "census",
            "budget_seconds": 100, "shared_host_affinity_is_proxy": True})
        return result_root

    def retained_terminal(self, row, state):
        job_dir = self.root / "results" / row["run_id"]
        job_dir.mkdir()
        request_path = job_dir / "request.json"
        request_path.write_text(json.dumps(row["request"]))
        launch = [str(self.python), str(execution.BENCH / "exec_solver.py"), str(request_path)]
        runner = b"cputime=0.1s\nwalltime=0.2s\nmemory=1024B\nreturnvalue=0\n"
        body = b"sat\n" if state == "finished" else b"sat\nunsat\n"
        output = shlex.join(launch).encode() + execution.run.OUTPUT_SEPARATOR + body
        result = self.result()
        result.update(run_id=row["run_id"], solver_argv=row["request"]["argv"],
                      solver_env=row["request"]["env"],
                      outcome=execution.run.parse_result(runner, 0, output, launch))
        marker = self.marker()
        artifacts = {"result.json": json.dumps(result).encode(),
                     "runner.stdout": runner, "runner.stderr": b"", "tool.output": output,
                     "tool.cgroup": b"fixture", "runner.identity": b"fixture",
                     "comparator-affinity.json": json.dumps(marker).encode()}
        for name, raw in artifacts.items():
            (job_dir / name).write_bytes(raw)
        closure = execution.solver_closure(self.prepared, row)
        classification = execution.classify_result(result, row["request"], CORES,
                                                   CONVENTION, marker)
        record = {**row, "lane": CORES, "result": result,
                  "classification": classification, "input_sha256": sha(self.original),
                  "tool_sha256": sha(self.binary),
                  "tool_closure_sha256": {str(execution._pin_path(pin)): pin["sha256"]
                                          for pin in closure}, "scope_observation": marker,
                  "artifact_sha256": {name: sha(job_dir / name) for name in execution.ARTIFACTS}}
        record_path = job_dir / "full-corpus-record.json"
        execution.durable_json(record_path, record)
        event = {"run_id": row["run_id"], "ordinal": row["ordinal"],
                 "lane": 0, "shard": row["shard"]}
        ledger = self.root / "results" / "attempts.jsonl"
        execution.append_fsync(ledger, {"state": "reserved", **event})
        execution.append_fsync(ledger, {"state": state,
                                       "record_sha256": sha(record_path), **event})
        return record_path

    def test_pure_unsupported_and_error_are_finished_for_all_solver_conventions(self):
        launch_argv = ["/python", "/exec_solver.py", "/request.json"]
        for solver in ("axiom", "cvc5", "z3", "yices2", "opensmt"):
            for response, body in (("unsupported", "unsupported\nunsupported\n"),
                                   ("error", '(error "fixture")\n')):
                for code in (0, 1):
                    with self.subTest(solver=solver, response=response, code=code):
                        raw = (shlex.join(launch_argv).encode() + execution.run.OUTPUT_SEPARATOR +
                               body.encode())
                        runner = (f"cputime=0.1s\nwalltime=0.2s\nmemory=1024B\n"
                                  f"returnvalue={code}\n").encode()
                        result = self.result(response, code, "protocol_error")
                        result["outcome"] = execution.run.parse_result(runner, 0, raw, launch_argv)
                        observed = self.classify(result)
                        self.assertEqual((observed["valid_finished"], observed["protocol"],
                                          observed["logical"]), (True, response, None))

    def test_invalid_protocol_accounting_and_cleanup_stop(self):
        for response in ("mixed", "malformed"):
            self.assertEqual(self.classify(self.result(response, 0, "protocol_error"))
                             ["failure_category"], "invalid_protocol")
        absent = self.result()
        absent["outcome"]["metrics"].pop("wall")
        self.assertEqual(self.classify(absent)["failure_category"], "invalid_harness")
        cleanup = self.result()
        cleanup["supervisor"]["cleanup_failed"] = True
        self.assertEqual(self.classify(cleanup)["failure_category"], "invalid_harness")
        marker = self.marker()
        marker["observed_affinity"] = [0]
        self.assertEqual(self.classify(self.result(), marker)["failure_category"],
                         "scope_or_affinity")

    def test_clean_timeout_is_finished(self):
        result = self.result("malformed", None, "timeout")
        self.assertEqual(self.classify(result)["execution_status"], "timeout")
        self.assertTrue(self.classify(result)["valid_finished"])
        solver_crash = self.result("malformed", 7, "crash")
        self.assertTrue(self.classify(solver_crash)["valid_finished"])
        solver_crash["supervisor"]["runner_returncode"] = 1
        self.assertEqual(self.classify(solver_crash)["failure_category"], "invalid_harness")

    def test_pin_drift_rejected_before_reservation(self):
        execution.verify_launch_pins(self.prepared, self.row)
        self.binary.write_text("changed")
        with self.assertRaisesRegex(RuntimeError, "pinned file drift"):
            execution.verify_launch_pins(self.prepared, self.row)

    def test_z3_wrapper_binary_and_dependency_remain_pinned(self):
        files = [self.root / name for name in ("z3-wrapper", "z3-binary", "z3-dependency")]
        for path in files:
            path.write_text(path.name)
        wrapper, binary, dependency = files
        pins = [{"path": str(path), "bytes": path.stat().st_size, "sha256": sha(path)}
                for path in files]
        self.row["solver"] = "z3"
        self.row["request"]["argv"] = [*self.row["request"]["argv"][:4],
                                           str(self.python), str(wrapper), "-smt2", str(self.original)]
        self.template["comparators"] = {"m08_binary_closure": {"z3": {
            "wrapper": pins[0], "binary": pins[1],
            "launcher_dynamic_dependencies": [pins[2]]}}}
        self.manifest["file_pins"].extend(pins)
        self.template_path.write_text(json.dumps(self.template))
        self.manifest_path.write_text(json.dumps(self.manifest))
        self.prepared["template_sha256"] = sha(self.template_path)
        self.prepared["manifest_sha256"] = sha(self.manifest_path)
        closure = execution.verify_launch_pins(self.prepared, self.row)
        self.assertEqual(execution.solver_binary_path(self.prepared, self.row), binary)
        self.assertTrue({str(path) for path in files} <=
                        {str(execution._pin_path(pin)) for pin in closure})
        dependency.write_text("drift")
        with self.assertRaisesRegex(RuntimeError, "pinned file drift"):
            execution.verify_launch_pins(self.prepared, self.row)
        self.binary.write_text("fixture")
        self.shim.write_text("changed")
        with self.assertRaisesRegex(RuntimeError, "pinned file drift"):
            execution.verify_launch_pins(self.prepared, self.row)
        self.shim.write_text("shim fixture")
        self.original.write_text("changed")
        with self.assertRaisesRegex(RuntimeError, "pinned file drift"):
            execution.verify_launch_pins(self.prepared, self.row)

    def test_reservation_partition_and_continuation_reject_spent_id(self):
        result_root = self.root / "results"
        result_root.mkdir()
        execution.durable_json(result_root / "batch-start.json", {
            "manifest_sha256": self.prepared["manifest_sha256"],
            "template_sha256": self.prepared["template_sha256"],
            "lanes": self.prepared["lanes"], "phase": "census",
            "budget_seconds": 100, "shared_host_affinity_is_proxy": True})
        first = execution.audit(self.prepared)
        self.assertEqual(first["partition"]["untouched"], [self.row["run_id"]])
        execution.append_fsync(result_root / "attempts.jsonl", {"state": "reserved",
            "run_id": self.row["run_id"], "ordinal": 1, "lane": 0, "shard": "base-000"})
        second = execution.audit(self.prepared)
        self.assertEqual(second["partition"], {"valid_finished": [],
                         "reserved_unfinished": [self.row["run_id"]], "untouched": []})
        execution.append_fsync(result_root / "attempts.jsonl", {"state": "cleanup_confirmed",
            "run_id": self.row["run_id"], "ordinal": 1, "lane": 0, "shard": "base-000"})
        self.stop_batch()
        second = execution.audit(self.prepared)
        continuation = self.root / "continuation.json"
        packet = {"schema": "axiom-qf-uf-full-continuation-v1", "phase": "census",
                  "manifest_sha256": self.prepared["manifest_sha256"],
                  "template_sha256": self.prepared["template_sha256"],
                  "prior_ledger_sha256": second["ledger_sha256"],
                  "prior_batch_sha256": sha(result_root / "batch-start.json"),
                  "new_total_budget_seconds": 10, "allowed_run_ids": [self.row["run_id"]]}
        continuation.write_text(json.dumps(packet))
        with self.assertRaisesRegex(RuntimeError, "continuation packet differs"):
            execution._continuation(self.prepared, continuation, second)
        packet["allowed_run_ids"] = []
        continuation.write_text(json.dumps(packet))
        self.assertEqual(execution._continuation(self.prepared, continuation, second), packet)

    def test_audit_rejects_reordered_lane_and_early_panel_reservations(self):
        second = {**self.row, "run_id": "full-00002-p1-axiom", "ordinal": 2,
                  "case_id": "full-00002"}
        panel = {**self.row, "run_id": "full-00001-p2-axiom", "ordinal": 3,
                 "pass": 2, "stage": "panel", "shard": "base-064"}
        self.manifest["requests"] = [self.row, second, panel]
        self.template["schedule"]["rows"] = [
            {key: value for key, value in row.items() if key != "request"}
            for row in self.manifest["requests"]]
        self.template_path.write_text(json.dumps(self.template))
        self.manifest_path.write_text(json.dumps(self.manifest))
        self.prepared["template_sha256"] = sha(self.template_path)
        self.prepared["manifest_sha256"] = sha(self.manifest_path)
        result_root = self.root / "results"
        result_root.mkdir()
        execution.durable_json(result_root / "batch-start.json", {
            "manifest_sha256": self.prepared["manifest_sha256"],
            "template_sha256": self.prepared["template_sha256"],
            "lanes": self.prepared["lanes"], "phase": "census",
            "budget_seconds": 100, "shared_host_affinity_is_proxy": True})
        ledger = result_root / "attempts.jsonl"
        for row in (second, panel):
            ledger.write_bytes(b"")
            execution.append_fsync(ledger, {"state": "reserved", "run_id": row["run_id"],
                                  "ordinal": row["ordinal"], "lane": 0,
                                  "shard": row["shard"]})
            with self.assertRaisesRegex(RuntimeError, "reservation order or pass barrier"):
                execution.audit(self.prepared)

    def test_audit_requires_original_packet_even_without_ledger_events(self):
        result_root = self.root / "results"
        result_root.mkdir()
        with self.assertRaisesRegex(RuntimeError, "missing original batch packet"):
            execution.audit(self.prepared)
        execution.durable_json(result_root / "batch-start.json", {
            "manifest_sha256": "0" * 64,
            "template_sha256": self.prepared["template_sha256"],
            "lanes": self.prepared["lanes"], "phase": "census",
            "budget_seconds": 100, "shared_host_affinity_is_proxy": True})
        with self.assertRaisesRegex(RuntimeError, "original batch packet differs"):
            execution.audit(self.prepared)
        (result_root / "batch-start.json").write_text(json.dumps({
            "manifest_sha256": self.prepared["manifest_sha256"],
            "template_sha256": self.prepared["template_sha256"],
            "lanes": self.prepared["lanes"], "phase": "census",
            "budget_seconds": 101, "shared_host_affinity_is_proxy": True}))
        with self.assertRaisesRegex(RuntimeError, "original batch packet differs"):
            execution.audit(self.prepared)

    def test_continuation_requires_positive_prior_worker_quiescence(self):
        result_root = self.root / "results"
        result_root.mkdir()
        execution.durable_json(result_root / "batch-start.json", {
            "manifest_sha256": self.prepared["manifest_sha256"],
            "template_sha256": self.prepared["template_sha256"],
            "lanes": self.prepared["lanes"], "phase": "census",
            "budget_seconds": 100, "shared_host_affinity_is_proxy": True})
        event = {"run_id": self.row["run_id"], "ordinal": 1,
                 "lane": 0, "shard": "base-000"}
        ledger = result_root / "attempts.jsonl"
        execution.append_fsync(ledger, {"state": "reserved", **event})
        self.stop_batch()
        prior = execution.audit(self.prepared)
        continuation = self.root / "continuation.json"
        def packet(report):
            continuation.write_text(json.dumps({
                "schema": "axiom-qf-uf-full-continuation-v1", "phase": "census",
                "manifest_sha256": self.prepared["manifest_sha256"],
                "template_sha256": self.prepared["template_sha256"],
                "prior_ledger_sha256": report["ledger_sha256"],
                "prior_batch_sha256": sha(result_root / "batch-start.json"),
                "new_total_budget_seconds": 10, "allowed_run_ids": []}))
        packet(prior)
        with self.assertRaisesRegex(RuntimeError, "prior worker cleanup unverified"):
            execution._continuation(self.prepared, continuation, prior)
        ledger.write_bytes(b"")
        execution.append_fsync(ledger, {"state": "reserved", **event})
        execution.append_fsync(ledger, {"state": "cleanup_confirmed", **event})
        self.stop_batch()
        prior = execution.audit(self.prepared)
        packet(prior)
        marker = result_root / self.row["run_id"] / "tool.cgroup"
        marker.parent.mkdir()
        marker.write_text("fixture owned scope")
        with mock.patch.object(execution.run, "owned_scope",
                               return_value=(Path("/owned.scope"), "solver shim")), \
             mock.patch.object(execution.run, "cgroup_state",
                               return_value={"populated": True, "pids": [123]}):
            with self.assertRaisesRegex(RuntimeError, "prior worker scope still populated"):
                execution._continuation(self.prepared, continuation, prior)
        with mock.patch.object(execution.run, "owned_scope",
                               return_value=(Path("/owned.scope"), "solver shim")), \
             mock.patch.object(execution.run, "cgroup_state",
                               return_value={"populated": False, "pids": []}):
            self.assertEqual(execution._continuation(self.prepared, continuation, prior)
                             ["allowed_run_ids"], [])

    def test_second_continuation_cannot_reserve_under_campaign_lock(self):
        result_root = self.root / "results"
        result_root.mkdir()
        execution.durable_json(result_root / "batch-start.json", {
            "manifest_sha256": self.prepared["manifest_sha256"],
            "template_sha256": self.prepared["template_sha256"],
            "lanes": self.prepared["lanes"], "phase": "census",
            "budget_seconds": 100, "shared_host_affinity_is_proxy": True})
        prior = execution.audit(self.prepared)
        continuation = self.root / "continuation.json"
        continuation.write_text(json.dumps({
            "schema": "axiom-qf-uf-full-continuation-v1",
            "manifest_sha256": self.prepared["manifest_sha256"],
            "template_sha256": self.prepared["template_sha256"],
            "prior_ledger_sha256": prior["ledger_sha256"],
            "prior_batch_sha256": sha(result_root / "batch-start.json"),
            "new_total_budget_seconds": 10,
            "allowed_run_ids": [self.row["run_id"]]}))
        with execution.campaign_lock(self.root):
            with self.assertRaisesRegex(RuntimeError, "campaign execution already active"):
                execution.execute(self.prepared, continuation=continuation)
        self.assertFalse((result_root / "attempts.jsonl").exists())

    def test_two_lane_shard_ownership_and_pass_barriers(self):
        rows = []
        for shard, pass_number in ((0, 1), (1, 1), (64, 2), (65, 2), (68, 3), (69, 3)):
            rows.append({"run_id": f"r{shard}", "shard": f"base-{shard:03d}",
                         "pass": pass_number})
        self.prepared["manifest"]["requests"] = rows
        self.prepared["lanes"] = [CORES, [4, 5, 6, 7]]
        batches = list(execution._shard_queues(self.prepared, {row["run_id"] for row in rows}))
        self.assertEqual([[list(name for name, _ in lane) for lane in batch] for _, batch in batches],
                         [[['base-000'], ['base-001']],
                          [['base-064'], ['base-065']],
                          [['base-068'], ['base-069']]])

    def test_frozen_schedule_phase_partition_is_exact(self):
        template = json.loads((execution.HERE / "full-protocol-template.json").read_text())
        prepared = {"manifest": {"requests": template["schedule"]["rows"]},
                    "lanes": [CORES]}
        all_ids = {row["run_id"] for row in template["schedule"]["rows"]}
        census = {row["run_id"] for _, lanes in execution._shard_queues(
            prepared, all_ids, "census") for lane in lanes for _, rows in lane for row in rows}
        panel = {row["run_id"] for _, lanes in execution._shard_queues(
            prepared, all_ids, "panel") for lane in lanes for _, rows in lane for row in rows}
        self.assertEqual((len(census), len(panel), len(all_ids)), (37_515, 5_120, 42_635))
        self.assertEqual(census & panel, set())
        self.assertEqual(census | panel, all_ids)

    def test_dispatch_crash_keeps_durable_reservation(self):
        Path(self.row["request"]["cwd"]).mkdir(parents=True)
        with mock.patch.object(execution, "_start_worker", side_effect=RuntimeError("dispatch failure")):
            report = execution.execute(self.prepared)
        self.assertIn("dispatch failure", report["reason"])
        report = execution.audit(self.prepared)
        self.assertEqual(report["partition"], {"valid_finished": [],
                         "reserved_unfinished": [self.row["run_id"]], "untouched": []})
        self.assertTrue(report["batch_open"])
        self.assertTrue((self.root / "results" / ".allocation-failed").is_file())
        continuation = self.continuation_packet(report, "census")
        with self.assertRaisesRegex(RuntimeError, "continuation packet differs"):
            execution.execute(self.prepared, continuation=continuation)
        with self.assertRaisesRegex(RuntimeError, "results already exist"):
            execution.execute(self.prepared)

    def test_worker_error_keeps_reservation_and_finishes_cleanup(self):
        Path(self.row["request"]["cwd"]).mkdir(parents=True)
        with mock.patch.object(execution, "run_one", side_effect=RuntimeError("fixture worker error")):
            report = execution.execute(self.prepared)
        self.assertIn("fixture worker error", report["reason"])
        self.assertEqual(report["partition"], {"valid_finished": [],
                         "reserved_unfinished": [self.row["run_id"]], "untouched": []})
        self.assertTrue((self.root / "results" / "batch-summary.json").is_file())

    def test_accounted_invalid_protocol_does_not_stop_later_census_request(self):
        second = {**self.row, "ordinal": 2, "run_id": "full-00002-p1-axiom",
                  "request": {**self.row["request"], "run_id": "full-00002-p1-axiom",
                              "cwd": str(self.root / "runs" / "full-00002-p1-axiom")}}
        second["request"]["argv"] = [*self.row["request"]["argv"]]
        second["request"]["argv"][2] = str(self.root / "results" / second["run_id"] /
                                                 "comparator-affinity.json")
        self.template["schedule"]["rows"].append({key: value for key, value in second.items()
                                                   if key != "request"})
        self.manifest["requests"].append(second)
        for row in (self.row, second):
            Path(row["request"]["cwd"]).mkdir(parents=True)
        self.template_path.write_text(json.dumps(self.template))
        self.manifest_path.write_text(json.dumps(self.manifest))
        self.prepared["template_sha256"] = sha(self.template_path)
        self.prepared["manifest_sha256"] = sha(self.manifest_path)

        def worker(row, *_args):
            return {"valid_finished": row["ordinal"] == 2,
                    "failure_category": "invalid_protocol" if row["ordinal"] == 1 else None,
                    "record_sha256": "a" * 64}

        def ledger_audit(_prepared):
            events = execution.ledger_events(self.root / "results" / "attempts.jsonl")
            reserved = [event["run_id"] for event in events if event["state"] == "reserved"]
            finished = [event["run_id"] for event in events if event["state"] == "finished"]
            return {"partition": {"valid_finished": finished, "reserved_unfinished":
                    [run_id for run_id in reserved if run_id not in finished], "untouched": []},
                    "records": {}, "complete": False}

        with mock.patch.object(execution, "run_one", worker), \
             mock.patch.object(execution, "audit", side_effect=ledger_audit):
            report = execution.execute(self.prepared)
        self.assertEqual(report["reason"], "complete")
        self.assertEqual(report["partition"]["reserved_unfinished"], [self.row["run_id"]])
        self.assertEqual(report["partition"]["valid_finished"], [second["run_id"]])

    def test_stalled_worker_hits_deadline_and_cleans_only_its_scope(self):
        limits = self.template["base_limits"]
        limits.update(whole_campaign_wall_seconds=4, per_shard_wall_seconds=4,
                      max_invocation_allocation_seconds=1, cleanup_seconds=2)
        self.template_path.write_text(json.dumps(self.template))
        self.prepared["template_sha256"] = sha(self.template_path)
        Path(self.row["request"]["cwd"]).mkdir(parents=True)
        owned = self.root / "owned-benchexec-scope"
        populated = {"value": True}

        def stalled(row, _lane, result_root, *_args):
            job_dir = result_root / row["run_id"]
            job_dir.mkdir()
            (job_dir / "tool.cgroup").write_text("owned fixture")
            time.sleep(30)

        def state(scope):
            return {"path": str(scope) if scope else None, "populated":
                    populated["value"] if scope else False, "pids": []}

        def kill(scope):
            self.assertEqual(scope, owned)
            populated["value"] = False
            return None

        with mock.patch.object(execution, "run_one", stalled), \
             mock.patch.object(execution.reference_job, "capture_runexec",
                               side_effect=lambda *_args: {"pid": 123, "pidfd": os.dup(0)}), \
             mock.patch.object(execution.reference_job, "owned_group_alive", return_value=False), \
             mock.patch.object(execution.run, "owned_scope", return_value=(owned, "runexec")), \
             mock.patch.object(execution.run, "cgroup_state", side_effect=state), \
             mock.patch.object(execution.run, "kill_owned_scope", side_effect=kill) as killed:
            report = execution.execute(self.prepared)
        self.assertEqual(report["reason"], "budget_exhausted")
        self.assertEqual(report["partition"]["reserved_unfinished"], [self.row["run_id"]])
        killed.assert_called_once_with(owned)
        self.assertFalse((self.root / "results" / ".cleanup-failed").exists())

    def test_stalled_worker_before_solver_launch_has_no_scope_to_clean(self):
        limits = self.template["base_limits"]
        limits.update(whole_campaign_wall_seconds=4, per_shard_wall_seconds=4,
                      max_invocation_allocation_seconds=1, cleanup_seconds=2)
        self.template_path.write_text(json.dumps(self.template))
        self.prepared["template_sha256"] = sha(self.template_path)
        Path(self.row["request"]["cwd"]).mkdir(parents=True)

        def stalled(*_args):
            time.sleep(30)

        with mock.patch.object(execution, "run_one", stalled):
            report = execution.execute(self.prepared)
        self.assertEqual(report["reason"], "budget_exhausted")
        self.assertEqual(report["partition"]["reserved_unfinished"], [self.row["run_id"]])
        self.assertFalse((self.root / "results" / ".cleanup-failed").exists())

    def test_shard_budget_exhaustion_leaves_request_untouched(self):
        self.template["base_limits"]["per_shard_wall_seconds"] = 1
        self.template["base_limits"]["max_invocation_allocation_seconds"] = 2
        self.template_path.write_text(json.dumps(self.template))
        self.prepared["template_sha256"] = sha(self.template_path)
        report = execution.execute(self.prepared)
        self.assertEqual(report["reason"], "budget_exhausted")
        self.assertEqual(report["partition"]["untouched"], [self.row["run_id"]])
        self.assertEqual([event["state"] for event in execution.ledger_events(
            self.root / "results" / "attempts.jsonl")], ["batch_stop"])

    def test_census_continuation_keeps_spent_id_and_remaining_budgets(self):
        second = self.add_row("cvc5", 1, 2, "base-000")
        self.save_schedule()
        result_root = self.root / "results"
        result_root.mkdir()
        execution.durable_json(result_root / "batch-start.json", {
            "manifest_sha256": self.prepared["manifest_sha256"],
            "template_sha256": self.prepared["template_sha256"],
            "lanes": self.prepared["lanes"], "phase": "census",
            "budget_seconds": 100, "shared_host_affinity_is_proxy": True})
        event = {"run_id": self.row["run_id"], "ordinal": 1,
                 "lane": 0, "shard": "base-000"}
        execution.append_fsync(result_root / "attempts.jsonl", {"state": "reserved", **event})
        execution.append_fsync(result_root / "attempts.jsonl", {"state": "cleanup_confirmed", **event})
        self.stop_batch(elapsed=49, shards={"base-000": 49})
        prior = execution.audit(self.prepared)
        self.assertEqual(prior["partition"]["reserved_unfinished"], [self.row["run_id"]])
        self.assertEqual(prior["partition"]["untouched"], [second["run_id"]])
        continuation = self.continuation_packet(prior, "census")
        report = execution.execute(self.prepared, continuation=continuation)
        self.assertEqual(report["partition"]["reserved_unfinished"], [self.row["run_id"]])
        self.assertEqual(report["partition"]["untouched"], [second["run_id"]])
        self.assertEqual(report["reason"], "budget_exhausted")
        self.assertGreaterEqual(report["shard_budget_used_seconds"]["base-000"], 49)
        reservations = [event["run_id"] for event in execution.ledger_events(
            result_root / "attempts.jsonl") if event["state"] == "reserved"]
        self.assertEqual(reservations, [self.row["run_id"]])

    def test_cumulative_whole_budget_and_packet_mutations_fail_before_reservation(self):
        second = self.add_row("cvc5", 1, 2, "base-001")
        self.save_schedule()
        result_root = self.root / "results"
        result_root.mkdir()
        execution.durable_json(result_root / "batch-start.json", {
            "manifest_sha256": self.prepared["manifest_sha256"],
            "template_sha256": self.prepared["template_sha256"],
            "lanes": self.prepared["lanes"], "phase": "census",
            "budget_seconds": 100, "shared_host_affinity_is_proxy": True})
        self.stop_batch(elapsed=99.5)
        prior = execution.audit(self.prepared)
        packet_path = self.continuation_packet(prior, "census")
        packet = json.loads(packet_path.read_text())
        for change in ({"phase": "panel"}, {"allowed_run_ids": [self.row["run_id"]]},
                       {"manifest_sha256": "0" * 64}, {"new_total_budget_seconds": 101}):
            packet_path.write_text(json.dumps({**packet, **change}))
            with self.assertRaisesRegex(RuntimeError, "continuation packet differs"):
                execution.execute(self.prepared, continuation=packet_path,
                                  phase=change.get("phase", "census"))
            self.assertEqual([event["state"] for event in execution.ledger_events(
                result_root / "attempts.jsonl")], ["batch_stop"])
        packet_path.write_text(json.dumps(packet))
        report = execution.execute(self.prepared, continuation=packet_path)
        self.assertEqual(report["reason"], "budget_exhausted")
        self.assertEqual(report["partition"]["untouched"],
                         [self.row["run_id"], second["run_id"]])

    @unittest.skipUnless(os.environ.get("FULL_CORPUS_LIVE_SYNTHETIC") == "1",
                         "set FULL_CORPUS_LIVE_SYNTHETIC=1 in the dev shell")
    def test_live_five_solver_census_then_separate_panel(self):
        self.live_fixture(1)
        solvers = ("axiom", "cvc5", "z3", "yices2", "opensmt")
        ordinal = 1
        for stage_pass, shard in ((1, "base-000"), (2, "base-064"), (3, "base-068")):
            for solver in solvers:
                if stage_pass == 1 and solver == "axiom":
                    continue
                ordinal += 1
                row = self.add_row(solver, stage_pass, ordinal, shard)
                Path(row["request"]["cwd"]).mkdir(parents=True)
        self.save_schedule()
        with self.assertRaisesRegex(RuntimeError, "panel execution requires"):
            execution.execute(self.prepared, phase="panel")
        with mock.patch.object(execution.run, "MAX_SYNTHETIC_PROBES", 20):
            census = execution.execute(self.prepared)
        self.assertEqual(census["reason"], "complete")
        self.assertEqual(len(census["partition"]["valid_finished"]), 5)
        self.assertEqual(len(census["partition"]["untouched"]), 10)
        self.assertFalse(census["partition"]["reserved_unfinished"])
        self.assertFalse(census["batch_open"])
        ledger = execution.ledger_events(self.root / "results" / "attempts.jsonl")
        self.assertEqual({event["run_id"].split("-p")[1][0] for event in ledger
                          if event["state"] == "reserved"}, {"1"})
        packet = self.continuation_packet(census, "panel")
        with mock.patch.object(execution.run, "MAX_SYNTHETIC_PROBES", 20):
            panel = execution.execute(self.prepared, continuation=packet, phase="panel")
        self.assertEqual(panel["reason"], "complete")
        self.assertEqual(len(panel["partition"]["valid_finished"]), 15)
        self.assertFalse(panel["partition"]["untouched"])
        self.assertFalse(panel["batch_open"])
        self.assertLess(panel["campaign_budget_used_seconds"], 100)
        self.assertGreater(panel["campaign_budget_used_seconds"],
                           census["campaign_budget_used_seconds"])

    @unittest.skipUnless(os.environ.get("FULL_CORPUS_LIVE_SYNTHETIC") == "1",
                         "set FULL_CORPUS_LIVE_SYNTHETIC=1 in the dev shell")
    def test_live_invalid_census_result_is_spent_and_panel_can_continue(self):
        self.live_fixture(1)
        self.row["request"]["argv"][6] = "malformed"
        panel_row = self.add_row("axiom", 2, 2, "base-064")
        Path(panel_row["request"]["cwd"]).mkdir(parents=True)
        panel_row["request"]["argv"][6] = "nominal"
        self.save_schedule()
        census = execution.execute(self.prepared)
        self.assertEqual(census["reason"], "complete")
        self.assertEqual(census["invalid_protocol"], [self.row["run_id"]])
        self.assertEqual(census["partition"]["reserved_unfinished"], [self.row["run_id"]])
        self.assertEqual(census["partition"]["untouched"], [panel_row["run_id"]])
        packet = self.continuation_packet(census, "panel")
        report = execution.execute(self.prepared, continuation=packet, phase="panel")
        self.assertEqual(report["reason"], "complete")
        self.assertEqual(report["partition"]["valid_finished"], [panel_row["run_id"]])
        self.assertEqual(report["partition"]["reserved_unfinished"], [self.row["run_id"]])

    @unittest.skipUnless(os.environ.get("FULL_CORPUS_LIVE_SYNTHETIC") == "1",
                         "set FULL_CORPUS_LIVE_SYNTHETIC=1 in the dev shell")
    def test_live_partial_census_resumes_only_untouched_id(self):
        self.live_fixture(1)
        second = self.add_row("cvc5", 1, 2, "base-000")
        Path(second["request"]["cwd"]).mkdir(parents=True)
        self.save_schedule()
        result_root = self.root / "results"
        result_root.mkdir()
        execution.durable_json(result_root / "batch-start.json", {
            "manifest_sha256": self.prepared["manifest_sha256"],
            "template_sha256": self.prepared["template_sha256"],
            "lanes": self.prepared["lanes"], "phase": "census",
            "budget_seconds": 100, "shared_host_affinity_is_proxy": True})
        event = {"run_id": self.row["run_id"], "ordinal": 1,
                 "lane": 0, "shard": "base-000"}
        execution.append_fsync(result_root / "attempts.jsonl", {"state": "reserved", **event})
        execution.append_fsync(result_root / "attempts.jsonl", {"state": "cleanup_confirmed", **event})
        self.stop_batch(elapsed=1, shards={"base-000": 0.5})
        prior = execution.audit(self.prepared)
        packet = self.continuation_packet(prior, "census")
        resumed = execution.execute(self.prepared, continuation=packet)
        self.assertEqual(resumed["reason"], "complete")
        self.assertEqual(resumed["partition"]["valid_finished"], [second["run_id"]])
        self.assertEqual(resumed["partition"]["reserved_unfinished"], [self.row["run_id"]])
        self.assertFalse(resumed["partition"]["untouched"])

    def test_continuation_packet_is_retained_and_audited(self):
        result_root = self.root / "results"
        result_root.mkdir()
        execution.durable_json(result_root / "batch-start.json", {
            "manifest_sha256": self.prepared["manifest_sha256"],
            "template_sha256": self.prepared["template_sha256"],
            "lanes": self.prepared["lanes"], "phase": "census",
            "budget_seconds": 100, "shared_host_affinity_is_proxy": True})
        execution.append_fsync(result_root / "attempts.jsonl", {"state": "reserved",
            "run_id": self.row["run_id"], "ordinal": 1, "lane": 0, "shard": "base-000"})
        execution.append_fsync(result_root / "attempts.jsonl", {"state": "cleanup_confirmed",
            "run_id": self.row["run_id"], "ordinal": 1, "lane": 0, "shard": "base-000"})
        self.stop_batch()
        prior = execution.audit(self.prepared)
        continuation = self.root / "continuation.json"
        continuation.write_text(json.dumps({
            "schema": "axiom-qf-uf-full-continuation-v1", "phase": "census",
            "manifest_sha256": self.prepared["manifest_sha256"],
            "template_sha256": self.prepared["template_sha256"],
            "prior_ledger_sha256": prior["ledger_sha256"],
            "prior_batch_sha256": sha(result_root / "batch-start.json"),
            "new_total_budget_seconds": 10, "allowed_run_ids": []}))
        report = execution.execute(self.prepared, continuation=continuation)
        self.assertEqual(report["partition"]["reserved_unfinished"], [self.row["run_id"]])
        retained = result_root / "continuations" / f"{sha(continuation)}.json"
        self.assertEqual(retained.read_bytes(), continuation.read_bytes())
        retained.write_text("corrupt")
        with self.assertRaisesRegex(RuntimeError, "retained continuation packet"):
            execution.audit(self.prepared)

    def test_audit_replays_tool_header_with_pinned_runtime_python(self):
        self.manifest["runtime_pins"] = {"python": {"path": str(self.python),
            "bytes": self.python.stat().st_size, "sha256": sha(self.python)}}
        for path in (execution.BENCH / "run.py", execution.BENCH / "exec_solver.py",
                     execution.BENCH / "checkpoint" / "reference_job.py",
                     execution.BENCH / "checkpoint" / "selection.py",
                     execution.HERE / "execution.py"):
            self.manifest["file_pins"].append({"path": str(path),
                "bytes": path.stat().st_size, "sha256": sha(path)})
        self.manifest_path.write_text(json.dumps(self.manifest))
        self.prepared["manifest_sha256"] = sha(self.manifest_path)
        self.retained_batch()
        with mock.patch.object(execution.run, "scope_from_membership", return_value=Path("/scope")):
            self.retained_terminal(self.row, "finished")
            report = execution.audit(self.prepared)
        self.assertEqual(report["partition"]["valid_finished"], [self.row["run_id"]])

    def test_retained_terminal_audit_scales_with_ledger_events(self):
        rows = [self.row, *(self.add_row(solver, 1, ordinal, "base-000")
                            for ordinal, solver in enumerate(("cvc5", "z3", "yices2"), 2))]
        self.save_schedule()
        self.retained_batch()

        class CountingEvents(list):
            visits = 0

            def __iter__(self):
                for event in super().__iter__():
                    self.visits += 1
                    yield event

        with mock.patch.object(execution.run, "scope_from_membership",
                               return_value=Path("/scope")):
            for row, state in zip(rows[:2], ("finished", "invalid_protocol")):
                self.retained_terminal(row, state)
            for count in (2, 4):
                if count == 4:
                    for row, state in zip(rows[2:], ("finished", "invalid_protocol")):
                        self.retained_terminal(row, state)
                events = CountingEvents(execution.ledger_events(
                    self.root / "results" / "attempts.jsonl"))
                with mock.patch.object(execution, "ledger_events", return_value=events):
                    report = execution.audit(self.prepared)
                self.assertLessEqual(events.visits, 2 * len(events))
                self.assertEqual(report["partition"], {
                    "valid_finished": [rows[index]["run_id"] for index in range(0, count, 2)],
                    "reserved_unfinished": [rows[index]["run_id"] for index in range(1, count, 2)],
                    "untouched": [row["run_id"] for row in rows[count:]]})
                self.assertEqual(report["invalid_protocol"],
                                 [rows[index]["run_id"] for index in range(1, count, 2)])
                self.assertEqual(len(report["records"]), count)
                for index, row in enumerate(rows[:count]):
                    classified = report["records"][row["run_id"]]["classification"]
                    self.assertEqual(classified["valid_finished"], index % 2 == 0)
                    self.assertEqual(classified["failure_category"],
                                     None if index % 2 == 0 else "invalid_protocol")

    def test_retained_terminals_reject_hash_artifact_and_order_mutations(self):
        second = self.add_row("cvc5", 1, 2, "base-000")
        self.save_schedule()
        self.retained_batch()
        ledger = self.root / "results" / "attempts.jsonl"
        with mock.patch.object(execution.run, "scope_from_membership",
                               return_value=Path("/scope")):
            first_path = self.retained_terminal(self.row, "finished")
            self.retained_terminal(second, "invalid_protocol")
            original = execution.ledger_events(ledger)
            self.assertEqual(len(execution.audit(self.prepared)["records"]), 2)
            for index, state in ((1, "finished"), (3, "invalid protocol terminal")):
                for replacement in ("0" * 64, None):
                    with self.subTest(index=index, replacement=replacement):
                        changed = copy.deepcopy(original)
                        if replacement is None:
                            changed[index].pop("record_sha256")
                        else:
                            changed[index]["record_sha256"] = replacement
                        ledger.write_text("".join(json.dumps(event) + "\n" for event in changed))
                        if replacement is None:
                            with self.assertRaises(KeyError):
                                execution.audit(self.prepared)
                        else:
                            with self.assertRaisesRegex(RuntimeError, state + " record differs"):
                                execution.audit(self.prepared)
            for changed in ((original[1], *original[1:]),
                            (*original, original[3]),
                            (*original, {**original[0], "state": "cleanup_confirmed"})):
                ledger.write_text("".join(json.dumps(event) + "\n" for event in changed))
                with self.assertRaisesRegex(RuntimeError, "terminal event without one reservation"):
                    execution.audit(self.prepared)
            ledger.write_text("".join(json.dumps(event) + "\n" for event in original))
            artifact = first_path.parent / "runner.stderr"
            artifact.unlink()
            with self.assertRaises(OSError):
                execution.audit(self.prepared)
            artifact.write_bytes(b"")
            record = json.loads(first_path.read_text())
            record["artifact_sha256"].pop("runner.stderr")
            execution.durable_json(first_path, record)
            changed = copy.deepcopy(original)
            changed[1]["record_sha256"] = sha(first_path)
            ledger.write_text("".join(json.dumps(event) + "\n" for event in changed))
            with self.assertRaisesRegex(RuntimeError, "finished record differs"):
                execution.audit(self.prepared)

    def test_retained_terminal_preflight_resumes_only_untouched_request(self):
        rows = [self.row, *(self.add_row(solver, 1, ordinal, "base-000")
                            for ordinal, solver in enumerate(("cvc5", "z3", "yices2"), 2))]
        self.save_schedule()
        result_root = self.retained_batch()
        ledger = result_root / "attempts.jsonl"
        with mock.patch.object(execution.run, "scope_from_membership",
                               return_value=Path("/scope")), \
             mock.patch.object(execution.run, "owned_scope",
                               return_value=(Path("/scope"), "solver shim")), \
             mock.patch.object(execution.run, "cgroup_state",
                               return_value={"populated": False, "pids": []}):
            self.retained_terminal(rows[0], "finished")
            self.retained_terminal(rows[1], "invalid_protocol")
            third = {"run_id": rows[2]["run_id"], "ordinal": rows[2]["ordinal"],
                     "lane": 0, "shard": rows[2]["shard"]}
            execution.append_fsync(ledger, {"state": "reserved", **third})
            execution.append_fsync(ledger, {"state": "cleanup_confirmed", **third})
            self.stop_batch()
            prior = execution.audit(self.prepared)
            self.assertEqual(prior["partition"], {
                "valid_finished": [rows[0]["run_id"]],
                "reserved_unfinished": [rows[1]["run_id"], rows[2]["run_id"]],
                "untouched": [rows[3]["run_id"]]})
            self.assertEqual(prior["cleanup_confirmed"], [rows[2]["run_id"]])
            packet_path = self.continuation_packet(prior, "census", budget=10)
            packet = execution._continuation(self.prepared, packet_path, prior)
            self.assertEqual(packet["allowed_run_ids"], [rows[3]["run_id"]])
            retained = result_root / "continuations" / f"{sha(packet_path)}.json"
            retained.parent.mkdir()
            execution.durable_copy(packet_path, retained)
            execution.append_fsync(ledger, {"state": "continuation",
                                            "packet_sha256": sha(packet_path),
                                            "prior_ledger_sha256": prior["ledger_sha256"]})
            fourth = {"run_id": rows[3]["run_id"], "ordinal": rows[3]["ordinal"],
                      "lane": 0, "shard": rows[3]["shard"]}
            execution.append_fsync(ledger, {"state": "reserved", **fourth})
            resumed = execution.audit(self.prepared)
        self.assertEqual(resumed["partition"], {
            "valid_finished": [rows[0]["run_id"]],
            "reserved_unfinished": [row["run_id"] for row in rows[1:]],
            "untouched": []})
        self.assertEqual(resumed["invalid_protocol"], [rows[1]["run_id"]])
        self.assertTrue(resumed["batch_open"])

    @unittest.skipUnless(os.environ.get("FULL_CORPUS_LIVE_SYNTHETIC") == "1",
                         "set FULL_CORPUS_LIVE_SYNTHETIC=1 in the dev shell")
    def test_live_synthetic_benchexec_one_request(self):
        self.live_fixture(1)
        report = execution.execute(self.prepared)
        self.assertEqual(report["reason"], "complete")
        self.assertEqual(report["partition"], {"valid_finished": [self.row["run_id"]],
                         "reserved_unfinished": [], "untouched": []})
        record = report["records"][self.row["run_id"]]
        self.assertEqual(record["classification"]["logical"], "sat")
        self.assertEqual(set(record["artifact_sha256"]), set(execution.ARTIFACTS))

    @unittest.skipUnless(os.environ.get("FULL_CORPUS_LIVE_SYNTHETIC") == "1",
                         "set FULL_CORPUS_LIVE_SYNTHETIC=1 in the dev shell")
    def test_live_synthetic_two_lanes(self):
        self.live_fixture(2)
        report = execution.execute(self.prepared)
        self.assertEqual(report["reason"], "complete")
        self.assertEqual(len(report["partition"]["valid_finished"]), 2)
        self.assertFalse(report["partition"]["reserved_unfinished"])
        observed = [report["records"][row["run_id"]]["scope_observation"]["observed_affinity"]
                    for row in self.manifest["requests"]]
        self.assertEqual(observed, self.prepared["lanes"])
        self.assertFalse(set(observed[0]) & set(observed[1]))

    def live_fixture(self, lane_count):
        available = os.sched_getaffinity(0)
        cores = []
        sibling_union = set()
        for core in sorted(available):
            if core not in sibling_union:
                cores.append(core)
                sibling_union.update(execution.run.parse_cpu_list(Path(
                    f"/sys/devices/system/cpu/cpu{core}/topology/thread_siblings_list").read_text().strip()))
                if len(cores) == 4 * lane_count:
                    break
        self.assertEqual(len(cores), 4 * lane_count)
        lanes = [cores[index:index + 4] for index in range(0, len(cores), 4)]
        shim = self.shim
        shim.write_text("\n".join([
            "import json, os, sys",
            "from pathlib import Path",
            "expected = list(map(int, sys.argv[2].split(',')))",
            "os.sched_setaffinity(0, expected)",
            "marker = {'expected_affinity': expected,",
            "          'observed_affinity': sorted(os.sched_getaffinity(0)),",
            "          'comparator_argv': sys.argv[3:],",
            "          'cgroup': Path('/proc/self/cgroup').read_text()}",
            "Path(sys.argv[1]).write_text(json.dumps(marker))",
            "os.execv(sys.argv[3], sys.argv[3:])",
            "",
        ]))
        solver = execution.BENCH / "synthetic_solver.py"
        if lane_count == 2:
            second = {**self.row, "ordinal": 2, "run_id": "full-00001-p1-cvc5",
                      "solver": "cvc5", "shard": "base-001",
                      "request": {**self.row["request"], "run_id": "full-00001-p1-cvc5",
                                  "cwd": str(self.root / "runs" / "full-00001-p1-cvc5")}}
            self.manifest["requests"].append(second)
            self.manifest["response_conventions"]["cvc5"] = CONVENTION
            self.template["schedule"]["rows"].append({key: value for key, value in second.items()
                                                          if key != "request"})
        for index, row in enumerate(self.manifest["requests"]):
            request = row["request"]
            lane = lanes[index]
            job_dir = self.root / "results" / row["run_id"]
            request.update({"argv": [sys.executable, str(shim),
                                     str(job_dir / "comparator-affinity.json"),
                                     ",".join(map(str, lane)), sys.executable,
                                     str(solver), "nominal", str(self.original)],
                            "physical_cores": lane,
                            "env": {"HOME": request["cwd"], "LANG": "C", "LC_ALL": "C",
                                    "PATH": os.environ["PATH"], "TMPDIR": request["cwd"]},
                            "wall_seconds": 3, "cpu_seconds": 3, "memory_bytes": 256_000_000,
                            "supervisor_deadline_seconds": 3, "cleanup_seconds": 2,
                            "probe_label": "nominal"})
            Path(request["cwd"]).mkdir(parents=True)
        self.prepared["lanes"] = lanes
        self.manifest["file_pins"] = [{"path": str(path), "bytes": path.stat().st_size,
                                        "sha256": sha(path)}
                                       for path in (shim, solver, execution.BENCH / "run.py",
                                                    execution.BENCH / "exec_solver.py",
                                                    Path(sys.executable).resolve())]
        self.template_path.write_text(json.dumps(self.template))
        self.prepared["template_sha256"] = sha(self.template_path)
        self.manifest_path.write_text(json.dumps(self.manifest))
        self.prepared["manifest_sha256"] = sha(self.manifest_path)


if __name__ == "__main__":
    unittest.main()
