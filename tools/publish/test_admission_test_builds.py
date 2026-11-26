from collections.abc import Callable
import importlib.util
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch


SOURCE = (Path(__file__).resolve().parents[2]
          / "axiom-smt/tools/bench/full_corpus/test_admission_inventory.py")
sys.path.insert(0, str(SOURCE.parent))
SPEC = importlib.util.spec_from_file_location("admission_build_fixture", SOURCE)
admission_tests = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(admission_tests)


class AdmissionBuildStorageTests(unittest.TestCase):
    def build_fixture(self, root: Path, fail_at: int | None = None
                      ) -> tuple[list[tuple[str, str, Path]], Callable[..., subprocess.CompletedProcess]]:
        calls: list[tuple[str, str, Path]] = []

        def cargo(command: list[str], *, cwd: Path, env: dict[str, str],
                  check: bool) -> subprocess.CompletedProcess:
            target = Path(command[command.index("--target-dir") + 1])
            executable = command[command.index("--bin") + 1]
            interface = "cli" if executable == "axiom-smt" else "native"
            proofs = "in" if "--features" in command else "out"
            calls.append((interface, proofs, target))
            self.assertTrue(check)
            self.assertEqual(Path(cwd), root)
            self.assertEqual(env["CARGO_PROFILE_DEV_DEBUG"], "0")
            self.assertEqual(env["CARGO_INCREMENTAL"], "0")
            self.assertEqual(env["CARGO_PROFILE_DEV_CODEGEN_UNITS"], "256")
            self.assertEqual(command[command.index("--jobs") + 1], "2")
            output = target / "debug" / executable
            output.parent.mkdir(parents=True, exist_ok=True)
            (output.parent / (executable + ".intermediate")).write_bytes(b"x" * 8192)
            retained = sum(path.stat().st_size for path in (root / "target").rglob("*")
                           if path.is_file())
            if retained > 24 * 1024:
                raise OSError(28, "constrained build storage exhausted")
            if len(calls) == fail_at:
                raise subprocess.CalledProcessError(101, command)
            output.write_text(f"#!{sys.executable}\nprint({interface + '-' + proofs!r})\n")
            output.chmod(0o751)
            return subprocess.CompletedProcess(command, 0)

        return calls, cargo

    def test_four_binaries_execute_after_completed_targets_are_removed(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "target").mkdir()
            unrelated = root / "target/unrelated"
            unrelated.write_bytes(b"keep")
            calls, cargo = self.build_fixture(root)

            class Subject(admission_tests.AdmissionInventoryTests):
                pass

            try:
                with patch.object(admission_tests, "SMT_ROOT", root), \
                        patch.object(admission_tests.subprocess, "run", side_effect=cargo), \
                        patch.dict(os.environ, {"CARGO_INCREMENTAL": "1"}):
                    Subject.setUpClass()
                self.assertEqual([(interface, proofs) for interface, proofs, _ in calls],
                                 [("cli", "out"), ("native", "out"), ("cli", "in"), ("native", "in")])
                self.assertTrue(all(not target.exists() for _, _, target in calls))
                self.assertEqual(set(Subject.binaries),
                                 {"cli-out", "native-out", "cli-in", "native-in"})
                for name, binary in Subject.binaries.items():
                    completed = subprocess.run([str(binary)], check=True, capture_output=True, text=True)
                    self.assertEqual(completed.stdout.strip(), name)
                    self.assertEqual(binary.stat().st_mode & 0o777, 0o751)
            finally:
                Subject.doClassCleanups()
            self.assertEqual(list((root / "target").iterdir()), [unrelated])
            self.assertEqual(unrelated.read_bytes(), b"keep")

    def test_partial_build_failure_propagates_and_cleans_only_owned_storage(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "target").mkdir()
            unrelated = root / "target/unrelated"
            unrelated.write_bytes(b"keep")
            calls, cargo = self.build_fixture(root, fail_at=4)

            class Subject(admission_tests.AdmissionInventoryTests):
                pass

            try:
                with patch.object(admission_tests, "SMT_ROOT", root), \
                        patch.object(admission_tests.subprocess, "run", side_effect=cargo):
                    with self.assertRaises(subprocess.CalledProcessError) as raised:
                        Subject.setUpClass()
                self.assertEqual(raised.exception.returncode, 101)
                self.assertEqual(len(calls), 4)
                self.assertFalse(calls[0][2].exists())
                self.assertTrue(calls[-1][2].exists())
            finally:
                Subject.doClassCleanups()
            self.assertEqual(list((root / "target").iterdir()), [unrelated])
            self.assertEqual(unrelated.read_bytes(), b"keep")
