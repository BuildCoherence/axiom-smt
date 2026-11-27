from contextlib import chdir
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import locations
import proof_adjudication


class ConfiguredInputsTests(unittest.TestCase):
    def test_historical_paths_resolve_without_mutating_attested_payloads(self):
        payload = {"path": "axiom-smt/tools/bench/native_consumer/src/replay.rs",
                   "sha256": "a" * 64, "bytes": 17}
        self.assertEqual(locations.resolve_paths(payload), {
            **payload, "path": str(locations.ROOT / "crates/native-consumer/src/replay.rs")})
        self.assertEqual(payload["path"], "axiom-smt/tools/bench/native_consumer/src/replay.rs")
        paths = {"axiom-smt/tools/bench/run.py": "tools/bench/run.py",
                 "axiom-smt/src/main.rs": "crates/axiom-smt/src/main.rs",
                 "axiom-smt/Cargo.lock": "Cargo.lock",
                 "axiom-smt/tools/bench/native_consumer/Cargo.lock": "Cargo.lock",
                 "axiom-smt/.cargo/config.toml": ".cargo/config.toml",
                 "tools/bench/native_consumer/replay_pinned.py": "tools/bench/native_consumer/replay_pinned.py"}
        for source, target in paths.items():
            with self.subTest(source=source):
                self.assertEqual(locations.path(source), locations.ROOT / target)
        for relative in ("Cargo.toml", "Cargo.lock", ".cargo/config.toml",
                         "crates/axiom-smt/Cargo.toml", "crates/native-consumer/src/replay.rs"):
            absolute = locations.ROOT / relative
            with self.subTest(relative=relative):
                self.assertEqual(locations.portable_paths(str(absolute)), relative)
                self.assertEqual(locations.path(locations.portable_paths(str(absolute))), absolute)
        self.assertEqual(locations.resolve_paths("unrelated.json"), "unrelated.json")

    def test_only_absent_roots_are_missing(self):
        with tempfile.TemporaryDirectory() as directory, patch.dict(
                os.environ, {"AXIOM_SMT_STATE": directory}):
            root = "${AXIOM_SMT_STATE}/toolchains/example"
            self.assertEqual(locations.missing_inputs(root), (root,))
            path = Path(directory) / "toolchains/example"
            path.mkdir(parents=True)
            self.assertEqual(locations.missing_inputs(root), ())
            path.rmdir()
            path.write_bytes(b"wrong kind")
            self.assertEqual(locations.missing_inputs(root), ())

    def test_executable_absence_override_and_wrong_present_input(self):
        with tempfile.TemporaryDirectory() as directory, patch.dict(
                os.environ, {"PATH": directory}, clear=True):
            executable = ("cvc5-static", "AXIOM_BENCH_CVC5_STATIC")
            self.assertEqual(locations.missing_inputs(executables=(executable,)),
                             ("cvc5-static (AXIOM_BENCH_CVC5_STATIC or PATH)",))
            stub = Path(directory) / "cvc5-static"
            stub.write_text("#!/bin/sh\nexit 1\n")
            stub.chmod(0o755)
            self.assertEqual(locations.missing_inputs(executables=(executable,)), ())
            with patch.dict(os.environ, {"AXIOM_BENCH_CVC5_STATIC": str(stub)}):
                self.assertEqual(locations.missing_inputs(executables=(executable,)), ())
            stub.unlink()
            with patch.dict(os.environ, {"AXIOM_BENCH_CVC5_STATIC": str(stub)}):
                self.assertEqual(len(locations.missing_inputs(executables=(executable,))), 1)

    def test_working_directory_file_is_not_a_path_executable(self):
        with tempfile.TemporaryDirectory() as directory, chdir(directory), patch.dict(
                os.environ, {"PATH": str(Path(directory) / "empty")}, clear=True):
            Path("cvc5-static").write_text("unconfigured")
            self.assertEqual(
                locations.missing_inputs(executables=(("cvc5-static", "AXIOM_BENCH_CVC5_STATIC"),)),
                ("cvc5-static (AXIOM_BENCH_CVC5_STATIC or PATH)",))
            with self.assertRaisesRegex(ValueError, "cvc5-static.*AXIOM_BENCH_CVC5_STATIC"):
                proof_adjudication.verify_pin({"path": "cvc5-static", "bytes": 0,
                                               "sha256": "0" * 64})

    def test_record_loading_is_lazy_but_pin_verification_names_missing_executable(self):
        with tempfile.TemporaryDirectory() as directory, patch.dict(
                os.environ, {"PATH": directory}, clear=True):
            for name, variable in (("cvc5-static", "AXIOM_BENCH_CVC5_STATIC"),
                                   ("ethos", "AXIOM_BENCH_ETHOS")):
                record = locations.resolve_paths({"path": "${" + variable + "}",
                                                  "bytes": 0, "sha256": "0" * 64})
                self.assertEqual(record["path"], name)
                with self.assertRaisesRegex(ValueError, name + ".*" + variable):
                    proof_adjudication.verify_pin(record)


if __name__ == "__main__":
    unittest.main()
