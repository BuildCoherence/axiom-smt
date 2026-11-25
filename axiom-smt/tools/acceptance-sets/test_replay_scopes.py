#!/usr/bin/env python3
"""Tests for replay_scopes.py: determinism, the per-variant scope
sequences, the check map, and well-formedness of the transformed scripts
(balanced parentheses and command vocabulary via script_checks.py)."""
import importlib.util
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

MODULE_PATH = Path(__file__).with_name("replay_scopes.py")
spec = importlib.util.spec_from_file_location("replay_scopes", MODULE_PATH)
replay = importlib.util.module_from_spec(spec)
spec.loader.exec_module(replay)

CHECKS_SPEC = importlib.util.spec_from_file_location(
    "script_checks", Path(__file__).with_name("script_checks.py"))
CHECKS = importlib.util.module_from_spec(CHECKS_SPEC)
CHECKS_SPEC.loader.exec_module(CHECKS)

TWO_SCOPES = """\
(set-logic QF_UF)
(declare-fun f (Int Int) Int)
(push 1)
(assert (= (f 1 2) 0))
(check-sat)
(pop 1)
(push 1)
(assert (= (f 2 3) 1))
(check-sat)
(pop 1)
"""


def transform(variant, directory):
    script = Path(directory) / f"{variant}.smt2"
    map_path = Path(directory) / f"{variant}.map.json"
    stats = replay.transform_one(variant, TWO_SCOPES, str(map_path), str(script))
    return script.read_text(), json.loads(map_path.read_text()), stats


class ReplayScopesTests(unittest.TestCase):
    def test_scope_sequences_per_variant(self):
        gap1_text, _, gap1_stats = transform("GAP1", tempfile.mkdtemp())
        gap2_text, _, gap2_stats = transform("GAP2", tempfile.mkdtemp())
        rev_text, _, rev_stats = transform("REV", tempfile.mkdtemp())
        self.assertEqual(gap1_stats["trans_checks"], 3)  # s1 s2 s1
        self.assertEqual(gap2_stats["trans_checks"], 2)  # s1 s2, no replay
        self.assertEqual(rev_stats["trans_checks"], 4)   # s1 s2 s2 s1
        for text in (gap1_text, gap2_text, rev_text):
            self.assertEqual(CHECKS.check_script(text), [])

    def test_rev_replays_the_scopes_in_reverse(self):
        _, doc, _ = transform("REV", tempfile.mkdtemp())
        self.assertEqual([doc["map"][str(i)]["occ"] for i in range(1, 5)],
                         ["first", "first", "replay", "replay"])
        self.assertEqual(doc["map"]["3"]["scope"], 1)
        self.assertEqual(doc["map"]["4"]["scope"], 0)

    def test_map_has_one_entry_per_transformed_check(self):
        text, doc, stats = transform("GAP1", tempfile.mkdtemp())
        self.assertEqual(len(doc["map"]), stats["trans_checks"])
        for key, entry in doc["map"].items():
            self.assertEqual(set(entry),
                             {"scope", "occ", "changed_standing",
                              "scope_orig_first_check"})
        self.assertEqual(sum(1 for e in doc["map"].values()
                             if e["occ"] == "replay"),
                         stats["n_replays"])

    def test_two_transformations_give_identical_bytes(self):
        with tempfile.TemporaryDirectory() as directory:
            for i in range(2):
                for variant in ("GAP1", "GAP2", "REV"):
                    replay.transform_one(variant, TWO_SCOPES,
                                         str(Path(directory) / f"{i}.{variant}.map.json"),
                                         str(Path(directory) / f"{i}.{variant}.smt2"))
            for variant in ("GAP1", "GAP2", "REV"):
                self.assertEqual((Path(directory) / f"0.{variant}.smt2").read_bytes(),
                                  (Path(directory) / f"1.{variant}.smt2").read_bytes())
                self.assertEqual((Path(directory) / f"0.{variant}.map.json").read_bytes(),
                                  (Path(directory) / f"1.{variant}.map.json").read_bytes())

    def test_cli_plan_run_is_deterministic(self):
        with tempfile.TemporaryDirectory() as corpus, \
                tempfile.TemporaryDirectory() as a, \
                tempfile.TemporaryDirectory() as b:
            rel = "dir/t.smt2"
            (Path(corpus) / "dir").mkdir()
            (Path(corpus) / rel).write_text(TWO_SCOPES)
            plan = Path(corpus) / "plan.tsv"
            plan.write_text("GAP1\t" + rel + "\n")
            cmd = [sys.executable, str(MODULE_PATH),
                   "--plan", str(plan),
                   "--corpus-root", str(corpus)]
            for out in (a, b):
                subprocess.run(cmd + ["--out", out], check=True,
                               capture_output=True)
            self.assertEqual((Path(a) / "GAP1" / rel).read_bytes(),
                              (Path(b) / "GAP1" / rel).read_bytes())
            map_name = "map/" + "GAP1/" + rel + ".map.json"
            self.assertEqual((Path(a) / map_name).read_bytes(),
                              (Path(b) / map_name).read_bytes())


if __name__ == "__main__":
    unittest.main()
