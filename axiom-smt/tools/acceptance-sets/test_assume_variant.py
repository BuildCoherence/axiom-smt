#!/usr/bin/env python3
"""Tests for assume_variant.py: the every-second-check transformation,
determinism, and the cases that stay a plain (check-sat)."""
import importlib.util
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

MODULE_PATH = Path(__file__).with_name("assume_variant.py")
spec = importlib.util.spec_from_file_location("assume_variant", MODULE_PATH)
assume = importlib.util.module_from_spec(spec)
spec.loader.exec_module(assume)

CHECKS_SPEC = importlib.util.spec_from_file_location(
    "script_checks", Path(__file__).with_name("script_checks.py"))
CHECKS = importlib.util.module_from_spec(CHECKS_SPEC)
CHECKS_SPEC.loader.exec_module(CHECKS)

FOUR_CHECKS = """\
(set-logic QF_UF)
(declare-fun c () Bool)
(assert c)
(check-sat)
(assert (not c))
(check-sat)
(assert c)
(check-sat)
(assert (not c))
(check-sat)
"""


class AssumeVariantTests(unittest.TestCase):
    def test_every_second_check_becomes_check_sat_assuming(self):
        out = assume.assume_variant(FOUR_CHECKS)
        lines = out.splitlines()
        # the 0-based even checks become check-sat-assuming; odd ones stay
        self.assertIn("(define-fun zz_assume_0 () Bool c)", lines)
        self.assertIn("(check-sat-assuming (zz_assume_0))", lines)
        self.assertIn("(define-fun zz_assume_2 () Bool c)", lines)
        self.assertIn("(check-sat-assuming (zz_assume_2))", lines)
        self.assertEqual(sum(1 for l in lines if l == "(check-sat)"), 2)
        self.assertEqual(CHECKS.check_script(out), [])

    def test_check_with_no_assert_line_before_stays_check_sat(self):
        text = "(set-logic QF_UF)\n(declare-fun c () Bool)\n" \
               "(push 1)\n(assert c)\n(pop 1)\n(check-sat)\n"
        out = assume.assume_variant(text)
        self.assertNotIn("check-sat-assuming", out)

    def test_the_named_assert_is_the_line_immediately_before(self):
        text = "(set-logic QF_UF)\n(declare-fun c () Bool)\n" \
               "(assert c)\n(assert (not c))\n(check-sat)\n"
        out = assume.assume_variant(text)
        self.assertIn("(define-fun zz_assume_0 () Bool (not c))", out)

    def test_same_input_gives_same_bytes(self):
        self.assertEqual(assume.assume_variant(FOUR_CHECKS),
                         assume.assume_variant(FOUR_CHECKS))

    def test_cli_writes_the_named_file(self):
        with tempfile.TemporaryDirectory() as directory:
            src = Path(directory) / "in.smt2"
            src.write_text(FOUR_CHECKS)
            out = Path(directory) / "out"
            subprocess.run([sys.executable, str(MODULE_PATH),
                            "--in", str(src), "--out", str(out),
                            "--name", "s9.smt2"], check=True,
                           capture_output=True)
            self.assertEqual((out / "s9.smt2").read_text(),
                              assume.assume_variant(FOUR_CHECKS))


if __name__ == "__main__":
    unittest.main()
