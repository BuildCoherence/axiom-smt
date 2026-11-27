import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import tool_tests


class ToolRunnerTests(unittest.TestCase):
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
                       "--out", str(output), "--ceiling", str(ceiling)]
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
                                     "--out", str(output)], capture_output=True, text=True)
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
