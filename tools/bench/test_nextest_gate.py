#!/usr/bin/env python3
"""Tests for complete gate accounting and the worker sample."""

import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import nextest_gate as gate


def listing():
    suites = {}
    for binary in ("axiom-smt", "axiom-smt::cli_smoke"):
        suites[binary] = {
            "binary-id": binary, "binary-path": f"/target/{binary}-123",
            "status": "listed", "testcases": {
                "accepts": {"ignored": False, "filter-match": {"status": "matches"}},
                "optional": {"ignored": True, "filter-match": {
                    "status": "mismatch", "reason": "ignored"}},
            },
        }
    return {"rust-suites": suites, "test-count": 4}


class GateTests(unittest.TestCase):
    def test_complete_results_preserve_ignored_tests(self):
        results = {(binary, "accepts"): "passed" for binary in listing()["rust-suites"]}
        counts, _ = gate.summarize(listing(), results)
        self.assertEqual(counts, {"passed": 2, "failed": 0, "ignored": 2, "pending": 0})

    def test_missing_results_do_not_earn_credit(self):
        counts, _ = gate.summarize(listing(), {})
        self.assertEqual(counts["pending"], 2)
        self.assertEqual(counts["passed"], 0)

    def test_unexpected_and_ignored_results_are_rejected(self):
        for key in (("missing", "accepts"), ("axiom-smt", "optional")):
            with self.assertRaises(ValueError):
                gate.summarize(listing(), {key: "passed"})

    def test_filtered_binaries_and_tests_are_rejected(self):
        filtered = listing()
        filtered["rust-suites"]["axiom-smt"]["status"] = "skipped"
        with self.assertRaises(ValueError):
            gate.listed_cases(filtered)
        filtered = listing()
        filtered["rust-suites"]["axiom-smt"]["testcases"]["accepts"]["filter-match"] = {
            "status": "mismatch", "reason": "expression"}
        with self.assertRaises(ValueError):
            gate.listed_cases(filtered)

    def test_libtest_binary_identity_and_ignored_status(self):
        text = "Running unittests src/lib.rs (/target/axiom-smt-123)\n"
        text += "test accepts ... ok\ntest optional ... ignored, optional corpus\n"
        self.assertEqual(gate.libtest_cases(text, listing()), {
            ("axiom-smt", "accepts"): "passed", ("axiom-smt", "optional"): "ignored"})

    def test_junit_failures_and_duplicate_results(self):
        target = Path(__file__).resolve().parents[2] / "target"
        target.mkdir(exist_ok=True)
        with tempfile.TemporaryDirectory(dir=target) as temporary:
            path = Path(temporary) / "results.xml"
            case = '<testcase classname="axiom-smt" name="accepts"><failure/></testcase>'
            path.write_text(f"<testsuites>{case}</testsuites>")
            self.assertEqual(gate.junit_cases(path), {("axiom-smt", "accepts"): "failed"})
            path.write_text(f"<testsuites>{case}{case}</testsuites>")
            with self.assertRaises(ValueError):
                gate.junit_cases(path)

    def test_nested_libtest_results_are_counted_once(self):
        name = gate.NESTED_CHILD[1]
        text = "Running unittests src/lib.rs (/target/axiom-smt-123)\n"
        text += f"test {name} ... ok\n"
        text += "test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 3 filtered out; finished in 0.01s\n"
        text += f"test {name} ... ok\ntest optional ... ignored\n"
        self.assertEqual(gate.libtest_cases(text, listing()), {
            gate.NESTED_CHILD: "passed", ("axiom-smt", "optional"): "ignored"})
        with self.assertRaises(ValueError):
            gate.libtest_cases(text.replace("3 filtered out", "0 filtered out"), listing())
        with self.assertRaises(ValueError):
            gate.libtest_cases(text + f"test {name} ... FAILED\n", listing())
        with self.assertRaises(ValueError):
            gate.libtest_cases(text.replace(name, "accepts"), listing())

    def test_libtest_expected_error_annotation_preserves_test_name(self):
        text = "Running unittests src/lib.rs (/target/axiom-smt-123)\n"
        text += "test accepts - should panic ... ok\n"
        self.assertEqual(gate.libtest_cases(text, listing()), {("axiom-smt", "accepts"): "passed"})

    def test_smoke_sample_is_repeatable_and_covers_every_binary(self):
        expression, selected, binaries = gate.smoke_filter(listing(), 0.25)
        self.assertEqual((selected, binaries), (2, 2))
        self.assertIn("binary_id(=axiom-smt::cli_smoke)", expression)
        self.assertNotIn("optional", expression)
        self.assertEqual(gate.smoke_filter(listing(), 0.25), (expression, selected, binaries))
        for fraction in (0, 1.1):
            with self.assertRaises(ValueError):
                gate.smoke_filter(listing(), fraction)

    def test_smoke_large_catalog_uses_balanced_exact_selectors(self):
        inventory = listing()
        suite = inventory["rust-suites"]["axiom-smt"]
        inventory["rust-suites"] = {"axiom-smt": suite}
        suite["testcases"] = {
            f"module::long_assertion_name_{index:05d}": {
                "ignored": False, "filter-match": {"status": "matches"}}
            for index in range(2200)
        }
        inventory["test-count"] = 2200
        expression, selected, binaries = gate.smoke_filter(inventory, 1)
        self.assertEqual((selected, binaries), (2200, 1))
        self.assertFalse("test(/" in expression, "smoke selection must use exact selectors")
        self.assertEqual(expression.count("test(="), selected)
        depth = maximum = 0
        for char in expression:
            depth += (char == "(") - (char == ")")
            maximum = max(maximum, depth)
        self.assertEqual(depth, 0)
        self.assertLessEqual(maximum, 16)

    def test_smoke_exact_values_use_filterset_escapes(self):
        value = "a,b)c\\d\n\r\t/e"
        self.assertEqual(gate.filter_value(value), r"a\,b\)c\\d\n\r\t\/e")

    def test_cli_rejects_incomplete_execution_and_records_complete_results(self):
        target = Path(__file__).resolve().parents[2] / "target"
        target.mkdir(exist_ok=True)
        with tempfile.TemporaryDirectory(dir=target) as temporary:
            root = Path(temporary)
            inventory = root / "list.json"
            inventory.write_text(json.dumps(listing()))
            junit = root / "results.xml"
            junit.write_text("<testsuites/>\n")
            output = root / "counts.json"
            command = [sys.executable, str(Path(gate.__file__)), "summary",
                       str(inventory), str(junit), "--output", str(output)]
            result = subprocess.run(command, capture_output=True, text=True, timeout=10)
            self.assertEqual(result.returncode, 1, result.stderr)
            self.assertEqual(json.loads(output.read_text())["counts"]["pending"], 2)
            cases = "".join(f'<testcase classname="{binary}" name="accepts"/>'
                            for binary in listing()["rust-suites"])
            junit.write_text(f"<testsuites>{cases}</testsuites>\n")
            result = subprocess.run(command, capture_output=True, text=True, timeout=10)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(json.loads(output.read_text())["counts"], {
                "passed": 2, "failed": 0, "ignored": 2, "pending": 0})


if __name__ == "__main__":
    unittest.main()
