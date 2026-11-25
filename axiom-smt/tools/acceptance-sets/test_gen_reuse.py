#!/usr/bin/env python3
"""Tests for gen_reuse.py: determinism, worker independence, small-count
well-formedness (balanced parentheses and command vocabulary via
script_checks.py; the full parse is the repo's own SMT-LIB reader)."""
import hashlib
import importlib.util
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

MODULE_PATH = Path(__file__).with_name("gen_reuse.py")
spec = importlib.util.spec_from_file_location("gen_reuse", MODULE_PATH)
gen_reuse = importlib.util.module_from_spec(spec)
spec.loader.exec_module(gen_reuse)

CHECKS_SPEC = importlib.util.spec_from_file_location(
    "script_checks", Path(__file__).with_name("script_checks.py"))
CHECKS = importlib.util.module_from_spec(CHECKS_SPEC)
CHECKS_SPEC.loader.exec_module(CHECKS)


def run_cli(*args):
    return subprocess.run([sys.executable, str(MODULE_PATH), *args],
                          check=True, capture_output=True, text=True)

# sha256 of the sorted (name, content digest) pairs of the 20 scripts
# generated from the first 20 lines of data/gen-seeds.txt
GEN_SEED_PREFIX_20_DIGEST = (
    "4517cf97f7a98132962dd48df07f5245e313b9740e02de0e20ab1cbc5c4b4c3c")


class GenReuseTests(unittest.TestCase):
    def test_same_seed_gives_same_bytes(self):
        seed = 1234
        with tempfile.TemporaryDirectory() as a, tempfile.TemporaryDirectory() as b:
            run_cli("--seed", str(seed), "--out", a)
            run_cli("--seed", str(seed), "--out", b)
            self.assertEqual((Path(a) / f"gen-{seed}.smt2").read_bytes(),
                             (Path(b) / f"gen-{seed}.smt2").read_bytes())

    def test_different_seed_gives_different_bytes(self):
        with tempfile.TemporaryDirectory() as directory:
            run_cli("--seed", "1", "--seed", "2", "--out", directory)
            one = (Path(directory) / "gen-1.smt2").read_bytes()
            two = (Path(directory) / "gen-2.smt2").read_bytes()
            self.assertNotEqual(one, two)

    def test_worker_count_does_not_change_the_bytes(self):
        seeds = [100, 101, 102, 103]
        args = []
        for s in seeds:
            args += ["--seed", str(s)]
        with tempfile.TemporaryDirectory() as a, tempfile.TemporaryDirectory() as b:
            run_cli(*args, "--out", a, "--workers", "1")
            run_cli(*args, "--out", b, "--workers", "4")
            for s in seeds:
                self.assertEqual((Path(a) / f"gen-{s}.smt2").read_bytes(),
                                 (Path(b) / f"gen-{s}.smt2").read_bytes())

    def test_small_count_run_is_well_formed(self):
        with tempfile.TemporaryDirectory() as directory:
            run_cli("--seed-range", "1", "20", "--out", directory)
            scripts = sorted(Path(directory).glob("gen-*.smt2"))
            self.assertEqual(len(scripts), 20)
            for script in scripts:
                problems = CHECKS.check_script(script.read_text())
                self.assertEqual(problems, [],
                                 f"{script.name}: {problems}")


    def test_seed_file_matches_repeatable_seeds(self):
        seeds = [100, 101, 102]
        with tempfile.TemporaryDirectory() as directory:
            seed_file = Path(directory) / "seeds.txt"
            seed_file.write_text("\n".join(str(s) for s in seeds) + "\n")
            run_cli("--seed-file", str(seed_file), "--out",
                    str(Path(directory) / "a"))
            args = []
            for s in seeds:
                args += ["--seed", str(s)]
            run_cli(*args, "--out", str(Path(directory) / "b"))
            for s in seeds:
                self.assertEqual(
                    (Path(directory) / "a" / f"gen-{s}.smt2").read_bytes(),
                    (Path(directory) / "b" / f"gen-{s}.smt2").read_bytes())

    def test_tracked_seed_prefix_digest_is_pinned(self):
        """The 20 scripts generated from the first 20 lines of
        data/gen-seeds.txt hash to a fixed digest: a change of the
        generator output or of the tracked seeds is visible here."""
        seeds_file = Path(__file__).with_name("data") / "gen-seeds.txt"
        with tempfile.TemporaryDirectory() as directory:
            run_cli("--seed-file", str(seeds_file), "--out", directory)
            names = [f"gen-{s}.smt2"
                     for s in seeds_file.read_text().splitlines()[:20]]
            pairs = sorted(
                (name, hashlib.sha256(
                    (Path(directory) / name).read_bytes()).hexdigest())
                for name in names)
            digest = hashlib.sha256(
                "\n".join(f"{n} {h}" for n, h in pairs).encode()).hexdigest()
            self.assertEqual(digest, GEN_SEED_PREFIX_20_DIGEST)


if __name__ == "__main__":
    unittest.main()
