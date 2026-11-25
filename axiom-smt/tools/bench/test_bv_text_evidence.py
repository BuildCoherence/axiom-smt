#!/usr/bin/env python3
"""Portable offline checks for the BV evidence harness."""

import importlib.util
import unittest
import argparse
import tempfile
from unittest import mock
from pathlib import Path

PATH = Path(__file__).resolve().with_name("bv_text_evidence.py")
SPEC = importlib.util.spec_from_file_location("bv_text_evidence", PATH)
TOOL = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(TOOL)


class EvidenceTests(unittest.TestCase):
    def test_seeded_terms_cover_every_operator_and_requested_width(self):
        rows = TOOL.generate()
        self.assertEqual(len(rows), 1500)
        self.assertEqual(rows, TOOL.generate())
        operators = set(TOOL.CORE + TOOL.UNARY + TOOL.BINARY + ["concat"] + TOOL.INDEXED)
        self.assertEqual({r["operator"] for r in rows}, operators)
        self.assertEqual({r["width"] for r in rows}, set(range(1, 13)) | {33, 64, 65, 100})
        self.assertTrue(any("define-fun" in r["prefix"] for r in rows))
        self.assertTrue(any("(let ((x y) (y x))" in r["original"] for r in rows))

    def test_resource_command_keeps_paths_as_arguments(self):
        command = TOOL.bounded(["a path", "--flag", "literal;$(text)"], 120)
        self.assertEqual(command[-3:], ["a path", "--flag", "literal;$(text)"])
        self.assertEqual(command[4:8], ["timeout", "-s", "KILL", "120"])
        self.assertIn("ulimit -v 16000000", command[2])

    def test_malformed_probes_do_not_check_an_empty_query_after_a_parse_error(self):
        scripts = []
        def reference(_path, _name, script, _output):
            scripts.append(script)
            return {"exit": 1, "answers": [], "error": True}
        with tempfile.TemporaryDirectory() as directory:
            args = argparse.Namespace(output=directory, cvc5="cvc5", z3="z3")
            with mock.patch.object(TOOL, "solver", side_effect=reference):
                TOOL.malformed(args)
        self.assertTrue(scripts)
        self.assertTrue(all("(check-sat)" not in script for script in scripts))

    def test_hand_table_covers_vocabulary_at_one_and_above_sixty_four(self):
        rows = [r.split("\t") for r in (TOOL.FIXTURES / "hand.tsv").read_text().splitlines()]
        for op in set(TOOL.UNARY + TOOL.BINARY + ["concat"] + TOOL.INDEXED):
            selected = [r for r in rows if r[4] == op]
            self.assertGreaterEqual(len(selected), 2, op)
        self.assertGreaterEqual(len((TOOL.FIXTURES / "malformed.tsv").read_text().splitlines()), 70)


if __name__ == "__main__":
    unittest.main()
