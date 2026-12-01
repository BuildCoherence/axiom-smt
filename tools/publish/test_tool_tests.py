import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import tool_tests


class ToolRunnerTests(unittest.TestCase):
    def registry(self, root, tiers=None, fast_max_skipped=0):
        path = root / "tiers.json"
        classified = tiers or {p.relative_to(root).as_posix(): "fast" for p in tool_tests.modules(root)}
        path.write_text(json.dumps({"schema": 1, "fast_max_skipped": fast_max_skipped,
                                    "modules": classified,
                                    "full_inputs": sorted(name for name, tier in classified.items() if tier == "full")}))
        return path

    def test_module_result_records_failure_and_skip(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            module = root / "test_probe.py"
            module.write_text('import unittest\nclass Probe(unittest.TestCase):\n'
                              ' def test_skip(self): self.skipTest("dataset absent")\n'
                              ' def test_fail(self): self.assertEqual(1, 2)\n')
            output = root / "result.json"
            result = subprocess.run([sys.executable, str(Path(tool_tests.__file__)), "--module", str(module),
                                     "--out", str(output)], capture_output=True, text=True)
            self.assertNotEqual(result.returncode, 0)
            record = json.loads(output.read_text())
            self.assertEqual(record["tests"], 2)
            self.assertEqual(record["failures"], 1)
            self.assertEqual(len(record["skipped"]), 1)
            self.assertGreaterEqual(record["elapsed_seconds"], 0)

    def test_discovery_visits_the_shared_tool_tree_once(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            for name in ("tools/nested/test_one.py", "tools/publish/test_two.py"):
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text("")
            self.assertEqual([path.relative_to(root).as_posix() for path in tool_tests.modules(root)],
                             ["tools/nested/test_one.py", "tools/publish/test_two.py"])

    def test_skip_ceiling_cannot_hide_new_skips(self):
        records = [{"skipped": [{"test": "one", "reason": "dataset absent"}]}]
        self.assertEqual(tool_tests.check_ceiling(records, {"max_skipped": 1}), (1, True))
        self.assertEqual(tool_tests.check_ceiling(records, {"max_skipped": 0}), (1, False))
        for value in (-1, True, "1"):
            with self.assertRaises(ValueError):
                tool_tests.check_ceiling(records, {"max_skipped": value})

    def test_cli_excludes_exact_modules_without_importing_or_counting_skips(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            excluded = ["tools/bench/test_bv_product.py", "tools/publish/test_excluded.py"]
            markers = []
            for index, name in enumerate(excluded):
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                marker = root / f"excluded-{index}.imported"
                markers.append(marker)
                path.write_text('import unittest\nfrom pathlib import Path\n'
                                f'Path({str(marker)!r}).write_text("imported")\n'
                                'class Excluded(unittest.TestCase):\n'
                                ' def test_skip(self): self.skipTest("excluded must not be a skip")\n'
                                ' def test_fail(self): self.fail("excluded module executed")\n')
            kept = root / "tools/nested/test_kept.py"
            kept.parent.mkdir(parents=True)
            kept.write_text('import unittest\nclass Kept(unittest.TestCase):\n'
                            ' def test_pass(self): self.assertTrue(True)\n')
            ceiling = root / "ceiling.json"
            ceiling.write_text(json.dumps({"max_skipped": 0}))
            output = root / "results"
            command = [sys.executable, str(Path(tool_tests.__file__)), "--root", str(root),
                       "--out", str(output), "--ceiling", str(ceiling),
                       "--tiers", str(self.registry(root))]
            for name in excluded:
                command.extend(["--exclude-module", name])
            result = subprocess.run(command, capture_output=True, text=True)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            summary = json.loads((output / "summary.json").read_text())
            self.assertEqual(summary["excluded_modules"], excluded)
            self.assertEqual((summary["modules"], summary["tests"], summary["skipped"]), (1, 1, 0))
            self.assertTrue(summary["passed"])
            self.assertTrue(summary["skip_ceiling"])
            self.assertEqual([row["module"] for row in summary["records"]],
                             ["tools/nested/test_kept.py"])
            self.assertTrue(all(not marker.exists() for marker in markers))

    def test_default_cli_still_executes_bv_named_module(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            marker = root / "bv.imported"
            for name in ("tools/bench/test_bv_product.py", "tools/publish/test_kept.py"):
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                body = ('import unittest\nclass Probe(unittest.TestCase):\n'
                        ' def test_pass(self): self.assertTrue(True)\n')
                if path.stem == "test_bv_product":
                    body = f'from pathlib import Path\nPath({str(marker)!r}).write_text("imported")\n' + body
                path.write_text(body)
            output = root / "results"
            result = subprocess.run([sys.executable, str(Path(tool_tests.__file__)), "--root", str(root),
                                     "--out", str(output), "--tiers", str(self.registry(root))],
                                    capture_output=True, text=True)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            summary = json.loads((output / "summary.json").read_text())
            self.assertEqual(summary["excluded_modules"], [])
            self.assertEqual((summary["modules"], summary["tests"], summary["skipped"]), (2, 2, 0))
            self.assertTrue(summary["passed"])
            self.assertTrue(marker.exists())

    def test_cli_rejects_unknown_absolute_and_noncanonical_exclusions(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            module = root / "tools/publish/test_kept.py"
            module.parent.mkdir(parents=True)
            marker = root / "kept.imported"
            module.write_text(f'from pathlib import Path\nPath({str(marker)!r}).touch()\n')
            for index, name in enumerate(("tools/publish/test_missing.py", str(module),
                                          "../test_kept.py", "./tools/publish/test_kept.py",
                                          "tools/publish/../publish/test_kept.py")):
                with self.subTest(excluded=name):
                    output = root / f"results-{index}"
                    result = subprocess.run([sys.executable, str(Path(tool_tests.__file__)),
                                             "--root", str(root), "--out", str(output),
                                             "--exclude-module", name], capture_output=True, text=True)
                    self.assertNotEqual(result.returncode, 0)
                    self.assertIn("unknown excluded tool module", result.stderr)
                    self.assertFalse(output.exists())
                    self.assertFalse(marker.exists())

    def test_direct_module_cannot_be_combined_with_exclusions(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            marker = root / "probe.imported"
            module = root / "test_probe.py"
            module.write_text(f'from pathlib import Path\nPath({str(marker)!r}).touch()\n')
            output = root / "result.json"
            result = subprocess.run([sys.executable, str(Path(tool_tests.__file__)),
                                     "--module", str(module), "--out", str(output),
                                     "--exclude-module", "tools/bench/test_bv_product.py"],
                                    capture_output=True, text=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("--exclude-module cannot be combined with --module", result.stderr)
            self.assertFalse(output.exists())
            self.assertFalse(marker.exists())

    def test_full_and_fast_tiers_cover_modules_once_and_name_reused_omissions(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            tiers = {"tools/test_fast.py": "fast", "tools/test_full.py": "full",
                     "tools/test_skipped.py": "fast", "tools/bench/test_bv_product.py": "full"}
            markers = {}
            for name in tiers:
                module = root / name
                module.parent.mkdir(parents=True, exist_ok=True)
                marker = root / (module.stem + ".imports")
                markers[name] = marker
                module.write_text('import unittest\nfrom pathlib import Path\n'
                                  f'p=Path({str(marker)!r})\np.write_text(p.read_text()+"x" if p.exists() else "x")\n'
                                  'class Probe(unittest.TestCase):\n'
                                  + (' def test_probe(self): self.skipTest("allowed capability")\n'
                                     if "skipped" in name else ' def test_probe(self): self.assertTrue(True)\n'))
            registry = self.registry(root, tiers, fast_max_skipped=1)
            sha = "a" * 40
            summaries = {}
            for tier in ("fast", "full"):
                output = root / tier
                command = [sys.executable, str(Path(tool_tests.__file__)), "--root", str(root),
                           "--out", str(output), "--tiers", str(registry), "--tier", tier,
                           "--exclude-module", "tools/bench/test_bv_product.py"]
                if tier == "fast":
                    command.extend(["--reused-from", sha])
                result = subprocess.run(command, capture_output=True, text=True)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                summaries[tier] = json.loads((output / "summary.json").read_text())
                self.assertEqual(summaries[tier]["skipped"], 1)
                self.assertEqual(summaries[tier]["excluded_modules"], ["tools/bench/test_bv_product.py"])
                self.assertTrue(all(row["elapsed_seconds"] >= 0 for row in summaries[tier]["records"]))
                if tier == "fast":
                    self.assertIn("reused from " + sha, result.stdout)
                    self.assertFalse(markers["tools/test_full.py"].exists())
            self.assertEqual(summaries["fast"]["modules"], 2)
            self.assertEqual(summaries["fast"]["reused_modules"], ["tools/test_full.py"])
            self.assertEqual(summaries["fast"]["reused_from"], sha)
            self.assertEqual(summaries["fast"]["max_skipped"], 1)
            self.assertEqual(summaries["full"]["modules"], 3)
            self.assertEqual(summaries["full"]["reused_modules"], [])
            self.assertIsNone(summaries["full"]["reused_from"])
            self.assertEqual(markers["tools/test_fast.py"].read_text(), "xx")
            self.assertEqual(markers["tools/test_full.py"].read_text(), "x")
            self.assertFalse(markers["tools/bench/test_bv_product.py"].exists())

    def test_fast_tier_requires_valid_reuse_before_importing(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            module = root / "tools/test_full.py"
            module.parent.mkdir()
            marker = root / "imported"
            module.write_text(f'from pathlib import Path\nPath({str(marker)!r}).touch()\n')
            registry = self.registry(root, {"tools/test_full.py": "full"})
            for index, (tier, sha) in enumerate((("fast", None), ("fast", "abc"),
                                                ("fast", "A" * 40), ("full", "a" * 40))):
                with self.subTest(tier=tier, sha=sha):
                    output = root / str(index)
                    command = [sys.executable, str(Path(tool_tests.__file__)), "--root", str(root),
                               "--out", str(output), "--tiers", str(registry), "--tier", tier]
                    if sha is not None:
                        command.extend(["--reused-from", sha])
                    result = subprocess.run(command, capture_output=True, text=True)
                    self.assertNotEqual(result.returncode, 0)
                    self.assertIn("--reused-from", result.stderr)
                    self.assertFalse(output.exists())
                    self.assertFalse(marker.exists())

    def test_registry_refuses_unknown_stale_duplicate_and_invalid_entries_before_importing(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            module = root / "tools/test_probe.py"
            module.parent.mkdir()
            marker = root / "imported"
            module.write_text(f'from pathlib import Path\nPath({str(marker)!r}).touch()\n')
            valid = {"schema": 1, "fast_max_skipped": 0, "modules": {"tools/test_probe.py": "fast"},
                     "full_inputs": []}
            max_skipped = json.loads(Path(tool_tests.__file__).with_name("python-skips.json").read_text())["max_skipped"]
            plants = [dict(valid, modules={}),
                      dict(valid, modules={**valid["modules"], "tools/test_removed.py": "full"}),
                      dict(valid, modules={"./tools/test_probe.py": "fast"}),
                      dict(valid, modules={"tools/test_probe.py": "unknown"}),
                      dict(valid, schema=True), dict(valid, schema=2),
                      dict(valid, fast_max_skipped=True), dict(valid, fast_max_skipped=-1),
                      dict(valid, fast_max_skipped=max_skipped + 1), dict(valid, extra=True),
                      dict(valid, modules=[]), dict(valid, full_inputs={}),
                      dict(valid, full_inputs=["/tmp/foreign.py"]),
                      dict(valid, full_inputs=["tools/../foreign.py"]),
                      dict(valid, full_inputs=["tools/./probe.py"]),
                      dict(valid, full_inputs=["tools\\probe.py"]),
                      dict(valid, full_inputs=["tools/probe.py", "tools/probe.py"]),
                      dict(valid, modules={"tools/test_probe.py": "full"}), [], None]
            sources = [json.dumps(value) for value in plants]
            sources.extend(['{"schema":1,"schema":1,"fast_max_skipped":0,"modules":{},"full_inputs":[]}',
                            '{"schema":1,"fast_max_skipped":0,"modules":{"tools/test_probe.py":"fast",'
                            '"tools/test_probe.py":"full"},"full_inputs":[]}', '{'])
            registry = root / "tiers.json"
            for index, source in enumerate(sources):
                with self.subTest(source=source):
                    registry.write_text(source)
                    output = root / str(index)
                    result = subprocess.run([sys.executable, str(Path(tool_tests.__file__)),
                                             "--root", str(root), "--out", str(output),
                                             "--tiers", str(registry)], capture_output=True, text=True)
                    self.assertNotEqual(result.returncode, 0)
                    self.assertFalse(output.exists())
                    self.assertFalse(marker.exists())

    def test_fast_ceiling_is_enforced_without_hiding_omitted_modules(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            module = root / "tools/test_probe.py"
            module.parent.mkdir()
            module.write_text('import unittest\nclass Probe(unittest.TestCase):\n'
                              ' def test_probe(self): self.skipTest("new capability skip")\n')
            registry = self.registry(root)
            output = root / "results"
            result = subprocess.run([sys.executable, str(Path(tool_tests.__file__)), "--root", str(root),
                                     "--out", str(output), "--tiers", str(registry), "--tier", "fast"],
                                    capture_output=True, text=True)
            self.assertNotEqual(result.returncode, 0)
            summary = json.loads((output / "summary.json").read_text())
            self.assertEqual(summary["skipped"], 1)
            self.assertFalse(summary["skip_ceiling"])
            self.assertFalse(summary["passed"])
            self.assertEqual(summary["reused_modules"], [])

    def test_failed_import_receipt_is_current_and_timed(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            module = root / "tools/test_probe.py"
            module.parent.mkdir()
            module.write_text('raise RuntimeError("planted import error")\n')
            output = root / "results"
            output.mkdir()
            stale = {"module": "old", "tests": 100, "failures": 0, "errors": 0, "skipped": []}
            (output / "module-000.json").write_text(json.dumps(stale))
            result = subprocess.run([sys.executable, str(Path(tool_tests.__file__)), "--root", str(root),
                                     "--out", str(output), "--tiers", str(self.registry(root))],
                                    capture_output=True, text=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("planted import error", result.stderr)
            summary = json.loads((output / "summary.json").read_text())
            self.assertFalse(summary["passed"])
            self.assertEqual((summary["modules"], summary["tests"]), (1, 0))
            record = summary["records"][0]
            self.assertEqual(record["errors"], 1)
            self.assertEqual(record["module"], "tools/test_probe.py")
            self.assertGreaterEqual(record["elapsed_seconds"], 0)
            self.assertNotEqual(record["runner_returncode"], 0)

    def test_direct_module_rejects_tier_options_before_importing(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            marker = root / "imported"
            module = root / "test_probe.py"
            module.write_text(f'from pathlib import Path\nPath({str(marker)!r}).touch()\n')
            for index, flags in enumerate((["--tier", "full"], ["--tiers", "missing.json"],
                                           ["--reused-from", "a" * 40])):
                with self.subTest(flags=flags):
                    output = root / str(index)
                    result = subprocess.run([sys.executable, str(Path(tool_tests.__file__)),
                                             "--module", str(module), "--out", str(output), *flags],
                                            capture_output=True, text=True)
                    self.assertNotEqual(result.returncode, 0)
                    self.assertIn("tier selection cannot be combined", result.stderr)
                    self.assertFalse(output.exists())
                    self.assertFalse(marker.exists())
