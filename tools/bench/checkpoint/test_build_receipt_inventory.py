import copy
from contextlib import redirect_stderr, redirect_stdout
import io
import json
import locations
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest
from unittest import mock

import build_receipt


REPO = Path(__file__).resolve().parents[3]
TEST_TARGET = REPO / "target"
TEST_TARGET.mkdir(parents=True, exist_ok=True)


class BuildEnvironmentTests(unittest.TestCase):
    def source_root(self, directory):
        root = Path(directory)
        for relative in ("flake.nix", "flake.lock", "nix/default-dev-shell.nix", *build_receipt.RUST_INPUTS):
            target = root / relative
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(REPO / relative, target)
        for member in ("axiom-smt", "native-consumer"):
            source = root / "crates" / member / "src/lib.rs"
            source.parent.mkdir(parents=True)
            source.write_text("pub fn value() {}\n")
        return root

    def test_workspace_profiles_configuration_and_member_sources_bind_inventory(self):
        with tempfile.TemporaryDirectory(dir=TEST_TARGET) as directory:
            root = self.source_root(directory)
            original = build_receipt.source_inventory(root)
            indexed = {row["path"] for row in original}
            self.assertLessEqual({"Cargo.toml", "Cargo.lock", "crates/native-consumer/src/lib.rs"}, indexed)
            for relative in ("Cargo.lock", build_receipt.RUSTC_WRAPPER, "crates/native-consumer/src/lib.rs"):
                path = root / relative
                before = path.read_bytes()
                try:
                    path.write_bytes(before + b"\n")
                    with self.subTest(relative=relative):
                        self.assertNotEqual(build_receipt.source_inventory(root), original)
                finally:
                    path.write_bytes(before)
            plants = (
                ("Cargo.toml", 'resolver = "2"', 'resolver = "3"', "workspace or profile"),
                ("Cargo.toml", 'lto = "fat"', 'lto = false', "workspace or profile"),
                ("Cargo.toml", '"crates/native-consumer"', '"crates/unreviewed"', "workspace or profile"),
                (build_receipt.CARGO_CONFIG, 'value = "."', 'value = "../outside"', "Cargo config"),
                ("crates/native-consumer/Cargo.toml", 'path = "../axiom-smt"', 'path = "../other"', "feature graph"),
            )
            for relative, before, after, error in plants:
                path = root / relative
                payload = path.read_text()
                try:
                    self.assertIn(before, payload)
                    path.write_text(payload.replace(before, after))
                    with self.subTest(relative=relative, after=after), self.assertRaisesRegex(ValueError, error):
                        build_receipt.source_inventory(root)
                finally:
                    path.write_text(payload)

    def test_symlink_inputs_and_unowned_build_targets_refuse_before_compilation(self):
        with tempfile.TemporaryDirectory(dir=TEST_TARGET) as directory:
            root = self.source_root(directory)
            source = root / "crates/native-consumer/src/lib.rs"
            payload = source.read_bytes()
            source.unlink()
            source.symlink_to(root / "crates/axiom-smt/src/lib.rs")
            with self.assertRaisesRegex(ValueError, "unsafe build input"):
                build_receipt.source_inventory(root)
            source.unlink()
            source.write_bytes(payload)
            scratch = root / "unowned"
            scratch.mkdir()
            sentinel = scratch / "sentinel"
            sentinel.write_text("preserve")
            with mock.patch.object(build_receipt, "SCRATCH", scratch), \
                    mock.patch.object(build_receipt.subprocess, "run", side_effect=AssertionError("compiler launched")), \
                    self.assertRaises((ValueError, OSError)):
                build_receipt.clean_build(root, [], {})
            self.assertEqual(sentinel.read_text(), "preserve")

    def test_real_source_inventory_includes_symmetry(self):
        missing = locations.missing_inputs(
            *(REPO / name for name in ('flake.nix', 'flake.lock', 'nix/default-dev-shell.nix')),
        )
        if missing:
            self.skipTest("configured repo-root build inputs are absent: " + ", ".join(missing))
        inventory = build_receipt.source_inventory(REPO)
        self.assertLessEqual(
            {"crates/axiom-smt/src/engine/symmetry.rs", "crates/axiom-smt/src/engine/strings/build.rs",
             build_receipt.BUILD_SCRIPT, build_receipt.LINKER_SCRIPT,
             build_receipt.CARGO_CONFIG, build_receipt.RUSTC_WRAPPER},
            {row["path"] for row in inventory})

    def test_mutable_rpath_removed_without_dropping_store_flags(self):
        mutable = REPO / "outputs/out/lib"
        flags = (f"-rpath {mutable} -L/nix/store/example-a/lib "
                 "-rpath /nix/store/example-b/lib:/nix/store/example-d/lib "
                 "-L/nix/store/example-c/lib")
        tools = {"linker": {"path": "/nix/store/example-cc/bin/cc"},
                 "rustc": {"path": "/nix/store/example-rust/bin/rustc"}}
        with mock.patch.dict(os.environ, {"PATH": "/nix/store/example/bin",
                                          "NIX_LDFLAGS": flags, "IN_NIX_SHELL": "impure",
                                          "outputs": "out", "out": str(mutable.parent)}, clear=True):
            environment = build_receipt.build_environment(tools)
        self.assertEqual(environment["NIX_LDFLAGS"].split(), [
            "-L/nix/store/example-a/lib", "-rpath",
            "/nix/store/example-b/lib:/nix/store/example-d/lib",
            "-L/nix/store/example-c/lib"])

    def test_unknown_or_malformed_rpath_rejected(self):
        tools = {"linker": {"path": "/nix/store/example-cc/bin/cc"},
                 "rustc": {"path": "/nix/store/example-rust/bin/rustc"}}
        for flags in ("-rpath /tmp/unreviewed/lib -L/nix/store/example/lib",
                      "-L/nix/store/example/lib -rpath",
                      "-rpath=/tmp/unreviewed/lib",
                      "-rpath /nix/store/../tmp/unreviewed/lib",
                      "-rpath /nix/store/example/lib:/tmp/unreviewed/lib",
                      f"-rpath /nix/store/example/lib:{REPO / 'outputs/out/lib'}",
                      "-rpath /nix/store/example/lib:$ORIGIN",
                      "-rpath /nix/store/example/lib:"):
            with self.subTest(flags=flags), mock.patch.dict(
                os.environ, {"PATH": "/nix/store/example/bin", "NIX_LDFLAGS": flags},
                clear=True
            ), self.assertRaises(ValueError):
                build_receipt.build_environment(tools)

    def test_dev_shell_out_rpath_removed_without_protocol_output(self):
        tools = {"linker": {"path": "/nix/store/example-cc/bin/cc"},
                 "rustc": {"path": "/nix/store/example-rust/bin/rustc"}}
        with tempfile.TemporaryDirectory(dir=TEST_TARGET) as directory:
            root = Path(directory)
            checkout = root / "checkouts" / root.name
            checkout.mkdir(parents=True)
            git_dir = root / ".git" / "worktrees" / checkout.name
            (checkout / ".git").write_text(f"gitdir: {git_dir}\n")
            shell_out = root / "outputs/out"
            flags = (f"-L/nix/store/example-a/lib -rpath {shell_out}/lib "
                     "-rpath /nix/store/example-b/lib -L/nix/store/example-c/lib")
            for mode in ("pure", "impure"):
                stdout, stderr = io.StringIO(), io.StringIO()
                with self.subTest(mode=mode), mock.patch.object(build_receipt, "REPO", checkout), \
                        mock.patch.dict(os.environ, {
                            "PATH": "/nix/store/example/bin", "IN_NIX_SHELL": mode,
                            "outputs": "out", "out": str(shell_out), "NIX_LDFLAGS": flags},
                            clear=True), redirect_stdout(stdout), redirect_stderr(stderr):
                    environment = build_receipt.build_environment(tools)
                    self.assertEqual(os.environ["NIX_LDFLAGS"], flags)
                self.assertEqual(environment["NIX_LDFLAGS"].split(), [
                    "-L/nix/store/example-a/lib", "-rpath", "/nix/store/example-b/lib",
                    "-L/nix/store/example-c/lib"])
                self.assertEqual(stdout.getvalue(), "")
                self.assertEqual(stderr.getvalue(), "")
                self.assertNotIn("out", environment)

    def test_other_mutable_rpaths_rejected_in_dev_shell(self):
        tools = {"linker": {"path": "/nix/store/example-cc/bin/cc"},
                 "rustc": {"path": "/nix/store/example-rust/bin/rustc"}}
        shell_out = REPO / "outputs/out"
        for directory in ("/tmp/unreviewed/lib", "/tmp/unreviewed/outputs/out/lib",
                          str(TEST_TARGET / "outputs/out/lib"),
                          f"{shell_out}/lib:/nix/store/example/lib",
                          f"/nix/store/example/lib:{shell_out}/lib"):
            with self.subTest(directory=directory), mock.patch.dict(os.environ, {
                    "PATH": "/nix/store/example/bin", "IN_NIX_SHELL": "impure",
                    "outputs": "out", "out": str(shell_out),
                    "NIX_LDFLAGS": f"-rpath {shell_out}/lib -rpath {directory}"}, clear=True), \
                    self.assertRaisesRegex(ValueError, "non-store NIX_LDFLAGS -rpath"):
                build_receipt.build_environment(tools)

    def test_unconfirmed_shell_output_rpath_rejected(self):
        tools = {"linker": {"path": "/nix/store/example-cc/bin/cc"},
                 "rustc": {"path": "/nix/store/example-rust/bin/rustc"}}
        shell_out = str(REPO / "outputs/out")
        changes = ({"out": "/tmp/unreviewed/outputs/out"},
                   {"out": str(TEST_TARGET / "../outputs/out")},
                   {"out": "outputs/out"}, {"out": ""},
                   {"IN_NIX_SHELL": ""}, {"outputs": ""})
        for change in changes:
            environment = {"PATH": "/nix/store/example/bin", "IN_NIX_SHELL": "impure",
                           "outputs": "out", "out": shell_out, **change}
            environment["NIX_LDFLAGS"] = f"-rpath {environment['out']}/lib"
            with self.subTest(change=change), mock.patch.dict(os.environ, environment, clear=True), \
                    self.assertRaisesRegex(ValueError, "non-store NIX_LDFLAGS -rpath"):
                build_receipt.build_environment(tools)


if __name__ == "__main__":
    unittest.main()
