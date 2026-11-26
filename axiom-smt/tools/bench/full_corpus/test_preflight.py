import hashlib
import io
import json
import os
from pathlib import Path
import sys
import tarfile
import tempfile
import unittest
from unittest import mock

import preflight


SOLVERS = ("axiom", "cvc5", "z3", "yices2", "opensmt")
HOST_MEMORY_BYTES = 128_000_000_000
CONVENTION = {"status_exit_codes": [0], "unsupported_exit_codes": [0, 1],
              "error_exit_codes": [0, 1]}


def pin(path):
    path = Path(path)
    resolved = path.resolve()
    result = {"path": str(path), "bytes": resolved.stat().st_size,
              "sha256": hashlib.sha256(resolved.read_bytes()).hexdigest()}
    if resolved != path:
        result["resolved_path"] = str(resolved)
    return result


class PreflightTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="full-corpus-preflight-")
        self.addCleanup(self.temp.cleanup)
        self.base = Path(self.temp.name)
        self.available_memory_kib = HOST_MEMORY_BYTES // 1024
        self.root = self.base / "run"
        self.root.mkdir()
        files = self.base / "files"
        files.mkdir()
        self.binary = {}
        for solver in SOLVERS:
            target = files / solver
            target.write_text(f"fixture {solver}\n")
            self.binary[solver] = target
        self.shim = files / "shim.py"
        self.shim.write_text("fixture shim\n")
        self.scorer = files / "score.py"
        self.scorer.write_text("fixture scorer\n")
        self.runexec = files / "runexec"
        self.runexec.write_text("fixture runexec\n")
        self.taskset = files / "taskset"
        self.taskset.write_text("fixture taskset\n")
        self.python = Path(sys.executable)
        originals = [
            ("fixture-a", "non-incremental/QF_UF/fixture/a.smt2",
             b"(set-logic QF_UF)\n(set-info :status sat)\n(check-sat)\n"),
            ("fixture-b", "non-incremental/QF_UF/fixture/b.smt2",
             b"(set-logic QF_UF)\n(set-info :status unsat)\n(check-sat)\n"),
        ]
        archive = files / "originals.tar"
        with tarfile.open(archive, "w") as output:
            for _, identity, raw in originals:
                entry = tarfile.TarInfo(identity)
                entry.size = len(raw)
                output.addfile(entry, io.BytesIO(raw))
        metadata = files / "metadata.json"
        metadata.write_text("fixture metadata\n")
        cases = [{"case_id": case_id, "identity": identity, "bytes": len(raw),
                  "sha256": hashlib.sha256(raw).hexdigest(),
                  "status_label": "sat" if case_id == "fixture-a" else "unsat"}
                 for case_id, identity, raw in originals]
        rows = []
        for ordinal, case in enumerate(cases):
            for solver in SOLVERS:
                rows.append({"ordinal": len(rows) + 1,
                             "run_id": f"{case['case_id']}-p1-{solver}",
                             "case_id": case["case_id"], "solver": solver,
                             "stage": "census", "pass": 1, "shard": f"base-{ordinal:03d}"})
        limits = {"wall_seconds": 20, "cpu_seconds": 80,
                  "memory_bytes": 30_000_000_000, "outer_seconds": 30,
                  "cleanup_seconds": 2, "whole_campaign_wall_seconds": 100}
        self.template = {
            "kind": "synthetic fixture", "source": {"archive": pin(archive), "metadata": pin(metadata)},
            "cases": cases, "schedule": {"rows": rows, "base_request_count": len(rows)},
            "base_limits": limits,
            "request_template": {"root": str(self.root), "solver_order": list(SOLVERS),
                                 "env": {"HOME": "{cwd}", "TMPDIR": "{cwd}",
                                         "LANG": "C", "LC_ALL": "C", "PATH": "/usr/bin"},
                                 "argv": {name: ["{binary}", "--fixture", "{original_file}"]
                                          for name in SOLVERS}},
            "comparators": {
                "m08_binary_closure": {name: {"binary": pin(self.binary[name])}
                                       for name in ("cvc5", "z3")},
                "qualified_binaries": {name: {"executable_sha256": pin(self.binary[name])["sha256"],
                                               "executable_bytes": pin(self.binary[name])["bytes"],
                                               "dynamic_dependencies": []}
                                       for name in ("yices2", "opensmt")},
                "qualified_closure": {name: {"dynamic_dependencies": [],
                                             "reader": str(self.taskset),
                                             "reader_sha256": pin(self.taskset)["sha256"]}
                                      for name in ("yices2", "opensmt")}}}
        self.template_path = self.base / "template.json"
        self.template_path.write_text(json.dumps(self.template))
        pins = [pin(path) for path in (self.python, self.shim, self.scorer,
                                       self.runexec, self.taskset, *self.binary.values())]
        runtime = {"python": pin(self.python), "runexec": pin(self.runexec),
                   "taskset": pin(self.taskset), "runexec_version": "fixture runexec 1"}
        self.manifest = {"synthetic_fixture": True, "template_path": str(self.template_path),
                         "template_sha256": pin(self.template_path)["sha256"],
                         "root": str(self.root), "source_pins": self.template["source"],
                         "selected_lanes": [[0, 1, 2, 3]], "file_pins": pins,
                         "runtime_pins": runtime, "scorer_path": str(self.scorer),
                         "affinity_shim": pin(self.shim),
                         "response_conventions": {name: CONVENTION for name in SOLVERS},
                         "requests": []}
        self._requests()
        self.manifest_path = self.base / "manifest.json"
        self._save()

    def _requests(self):
        self.manifest["requests"] = []
        for row in self.template["schedule"]["rows"]:
            run_id = row["run_id"]
            lane = self.manifest["selected_lanes"][int(row["shard"][-3:]) %
                                                    len(self.manifest["selected_lanes"])]
            cwd = self.root / "runs" / run_id
            case = next(case for case in self.template["cases"] if case["case_id"] == row["case_id"])
            original = self.root / "payloads" / case["identity"]
            request = {"run_id": run_id,
                       "argv": [str(self.python), str(self.shim),
                                str(self.root / "results" / run_id / "comparator-affinity.json"),
                                ",".join(map(str, lane)), str(self.binary[row["solver"]]),
                                "--fixture", str(original)],
                       "cwd": str(cwd), "output_dir": str(self.root / "results"),
                       "env": {"HOME": str(cwd), "TMPDIR": str(cwd),
                               "LANG": "C", "LC_ALL": "C", "PATH": "/usr/bin"},
                       "physical_cores": lane, "cpu_seconds": 80, "wall_seconds": 20,
                       "memory_bytes": 30_000_000_000,
                       "supervisor_deadline_seconds": 30, "cleanup_seconds": 2}
            self.manifest["requests"].append({**row, "request": request})

    def _save(self):
        self.manifest_path.write_text(json.dumps(self.manifest))

    def _host_probe(self, lane, _env):
        return {"host_memory_bytes": HOST_MEMORY_BYTES,
                "controllers": ["cpu", "memory"], "delegation": "BenchExec user systemd scope",
                "cgroup_path": "/fixture",
                "parent_limits": [{"path": "/fixture", "memory_max": "70000000000",
                                   "cpu_max": "max 100000"}],
                "physical_cores_requested": lane}

    def _preflight(self):
        real_which = preflight.shutil.which
        real_open = Path.open

        def open_file(path, *args, **kwargs):
            if path == Path("/proc/meminfo"):
                return io.StringIO(f"MemTotal: {HOST_MEMORY_BYTES // 1024} kB\n"
                                   f"MemAvailable: {self.available_memory_kib} kB\n")
            return real_open(path, *args, **kwargs)

        def which(name):
            return str({"runexec": self.runexec, "taskset": self.taskset}[name]) \
                if name in ("runexec", "taskset") else real_which(name)

        with mock.patch.object(preflight.Path, "open", new=open_file), \
             mock.patch.object(preflight.shutil, "which", side_effect=which), \
             mock.patch.object(preflight.subprocess, "run") as command, \
             mock.patch.object(preflight.run, "cgroup_preflight", side_effect=self._host_probe), \
             mock.patch.object(preflight.run, "check_physical_cores",
                               side_effect=getattr(self, "core_check",
                                                   lambda cores, allowed: [{core} for core in cores])), \
             mock.patch.object(preflight.os, "sched_getaffinity", return_value=set(range(8))):
            command.return_value.stdout = "fixture runexec 1\n"
            return preflight.preflight(self.manifest_path)

    def test_configured_protected_root_rejects_itself_and_descendants(self):
        for protected in (self.root, self.base):
            with self.subTest(protected=protected), mock.patch.dict(
                    os.environ, {"AXIOM_SMT_PROTECTED_ROOT": str(protected)}):
                with self.assertRaisesRegex(RuntimeError, "protected run root"):
                    self._preflight()
                self.assertFalse((self.root / "payloads").exists())

    def test_one_lane_materializes_and_checks_frozen_requests(self):
        prepared = self._preflight()
        self.assertEqual(prepared["lanes"], [[0, 1, 2, 3]])
        self.assertEqual(len(prepared["case_by_id"]), 2)
        self.assertTrue(prepared["host"]["shared_host_affinity_is_proxy"])
        self.assertEqual(prepared["host"]["available_memory_bytes"], HOST_MEMORY_BYTES)
        self.assertTrue((self.root / "payloads" / self.template["cases"][0]["identity"]).is_file())
        self.assertFalse((self.root / "results").exists())

    def test_two_lanes_use_disjoint_four_core_shards(self):
        self.manifest["selected_lanes"] = [[0, 1, 2, 3], [4, 5, 6, 7]]
        self._requests()
        self._save()
        prepared = self._preflight()
        self.assertEqual(prepared["lanes"], [[0, 1, 2, 3], [4, 5, 6, 7]])
        self.assertEqual(prepared["manifest"]["requests"][5]["request"]["physical_cores"],
                         [4, 5, 6, 7])

    def test_rejects_insufficient_available_memory_for_each_lane_count(self):
        for lanes in ([[0, 1, 2, 3]], [[0, 1, 2, 3], [4, 5, 6, 7]]):
            with self.subTest(lanes=lanes):
                self.manifest["selected_lanes"] = lanes
                self._requests()
                self._save()
                allowance = self.template["base_limits"]["memory_bytes"] * len(lanes)
                self.available_memory_kib = allowance // 1024 - 1
                with self.assertRaisesRegex(RuntimeError, "available memory below aggregate allowance"):
                    self._preflight()

    def test_rejects_archive_pin_and_materialized_payload_drift(self):
        self.manifest["source_pins"]["archive"]["sha256"] = "0" * 64
        self._save()
        with self.assertRaisesRegex(RuntimeError, "source pins differ"):
            self._preflight()
        self.manifest["source_pins"]["archive"]["sha256"] = pin(
            self.template["source"]["archive"]["path"])["sha256"]
        self._save()
        self._preflight()
        target = self.root / "payloads" / self.template["cases"][0]["identity"]
        target.write_text("changed")
        with self.assertRaisesRegex(RuntimeError, "materialized original differs"):
            self._preflight()

    def test_rejects_flags_and_qualified_binary_drift(self):
        self.manifest["requests"][0]["request"]["argv"][5] = "--changed"
        self._save()
        with self.assertRaisesRegex(RuntimeError, "solver argv or flags differ"):
            self._preflight()
        self._requests()
        self.manifest["file_pins"] = [entry for entry in self.manifest["file_pins"]
                                      if entry["path"] != str(self.binary["cvc5"])]
        self._save()
        with self.assertRaisesRegex(RuntimeError, "missing or duplicate file pin"):
            self._preflight()

    def test_rejects_altered_response_policy(self):
        self.manifest["response_conventions"]["z3"] = {
            **CONVENTION, "status_exit_codes": [0, 1]}
        self._save()
        with self.assertRaisesRegex(RuntimeError, "response policy differs"):
            self._preflight()

    def test_rejects_python_launch_alias(self):
        alias = self.base / "python-alias"
        alias.symlink_to(self.python)
        self.manifest["runtime_pins"]["python"] = pin(alias)
        self._save()
        with self.assertRaisesRegex(RuntimeError, "Python launch spelling differs"):
            self._preflight()

    def test_rejects_physical_siblings_and_aggregate_parent_limit(self):
        self.manifest["selected_lanes"] = [[0, 1, 2, 3], [4, 5, 6, 7]]
        self._requests()
        self._save()
        self.core_check = lambda cores, allowed: (_ for _ in ()).throw(
            RuntimeError("requested logical CPUs include siblings"))
        with self.assertRaisesRegex(RuntimeError, "siblings"):
            self._preflight()
        del self.core_check
        with mock.patch.object(self, "_host_probe", side_effect=lambda lane, env: {
                "host_memory_bytes": HOST_MEMORY_BYTES,
                "controllers": ["cpu", "memory"], "delegation": "BenchExec user systemd scope",
                "cgroup_path": "/fixture",
                "parent_limits": [{"path": "/fixture", "memory_max": "59000000000",
                                   "cpu_max": "max 100000"}]}):
            with self.assertRaisesRegex(RuntimeError, "aggregate allowance"):
                self._preflight()
        self.assertFalse((self.root / "results").exists())

    def test_second_lane_parent_limit_is_checked(self):
        self.manifest["selected_lanes"] = [[0, 1, 2, 3], [4, 5, 6, 7]]
        self._requests()
        self._save()
        original_probe = self._host_probe

        def probe(lane, env):
            observed = original_probe(lane, env)
            if lane[0] == 4:
                observed["parent_limits"][0]["memory_max"] = "59000000000"
            return observed

        with mock.patch.object(self, "_host_probe", side_effect=probe):
            with self.assertRaisesRegex(RuntimeError, "aggregate allowance"):
                self._preflight()

    def test_continuation_accepts_spent_cwd_only(self):
        prepared = self._preflight()
        first = self.manifest["requests"][0]
        spent_cwd = self.root / "runs" / first["run_id"]
        (spent_cwd / "solver-temp").write_text("spent")
        result_root = self.root / "results"
        result_root.mkdir()
        from execution import append_fsync, durable_json
        durable_json(result_root / "batch-start.json", {
            "manifest_sha256": prepared["manifest_sha256"],
            "template_sha256": prepared["template_sha256"],
            "lanes": prepared["lanes"], "phase": "census",
            "budget_seconds": self.template["base_limits"]["whole_campaign_wall_seconds"],
            "shared_host_affinity_is_proxy": True})
        append_fsync(result_root / "attempts.jsonl", {
            "state": "reserved", "run_id": first["run_id"],
            "ordinal": first["ordinal"], "lane": 0, "shard": first["shard"]})
        self._preflight()
        untouched = self.manifest["requests"][1]
        (self.root / "runs" / untouched["run_id"] / "solver-temp").write_text("unstarted")
        with self.assertRaisesRegex(RuntimeError, "occupied cwd"):
            self._preflight()


if __name__ == "__main__":
    unittest.main()
