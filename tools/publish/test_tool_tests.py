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

    def test_discovery_is_recursive_over_both_tool_roots(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            for name in ("axiom-smt/tools/nested/test_one.py", "tools/publish/test_two.py"):
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text("")
            self.assertEqual(len(tool_tests.modules(root)), 2)

    def test_skip_ceiling_cannot_hide_new_skips(self):
        records = [{"skipped": [{"test": "one", "reason": "dataset absent"}]}]
        self.assertEqual(tool_tests.check_ceiling(records, {"max_skipped": 1}), (1, True))
        self.assertEqual(tool_tests.check_ceiling(records, {"max_skipped": 0}), (1, False))
        for value in (-1, True, "1"):
            with self.assertRaises(ValueError):
                tool_tests.check_ceiling(records, {"max_skipped": value})
