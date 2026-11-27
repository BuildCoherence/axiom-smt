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


class BuildReceiptTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        missing = locations.missing_inputs(
            *(REPO / name for name in ('flake.nix', 'flake.lock', 'nix/default-dev-shell.nix')),
        )
        if missing:
            raise unittest.SkipTest("configured repo-root build inputs are absent: " + ", ".join(missing))
        cls.directory = tempfile.TemporaryDirectory(prefix="axiom-build-receipt-test-", dir=TEST_TARGET)
        cls.root = Path(cls.directory.name)
        cls.scratch = mock.patch.object(build_receipt, "SCRATCH", cls.root / "scratch")
        cls.scratch.start()
        cls.addClassCleanup(cls.scratch.stop)
        cls.addClassCleanup(cls.directory.cleanup)
        environment = build_receipt.build_environment
        cls.environment = mock.patch.object(
            build_receipt, "build_environment", side_effect=lambda tools: {
                **environment(tools), "GMP_MPFR_SYS_CACHE": str(cls.root / "gmp-cache")
            }
        )
        cls.environment.start()
        cls.addClassCleanup(cls.environment.stop)
        for relative in ("flake.nix", "flake.lock", "nix/default-dev-shell.nix",
                         *build_receipt.RUST_INPUTS):
            target = cls.root / relative
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(REPO / relative, target)
        sources = {
            "crates/axiom-smt/src/lib.rs": (
                "pub fn answer() -> &'static str { \"sat\" }\n"
                'pub fn features() -> String { format!("{}:{}", cfg!(feature="proofs"), cfg!(feature="certify")) }\n'
                'pub const VERSION: &str = env!("CARGO_PKG_VERSION");\n'
                '#[cfg(test)] mod test_only {\n'
                'use std::include_str as grab;\n'
                'const EXTRA: &str = grab!("missing.txt");\n'
                'const HOME: &str = env!(r"HOME");\n}\n'
            ),
            "crates/axiom-smt/src/main.rs": "fn main() { println!(\"{}:{}\", axiom_smt::answer(), axiom_smt::features()); }\n",
            "crates/native-consumer/src/lib.rs":
                "pub fn answer() -> &'static str { axiom_smt::answer() }\n",
            "crates/native-consumer/src/main.rs":
                "fn main() { println!(\"{}:{}\", axiom_native_consumer::answer(), axiom_smt::features()); }\n",
        }
        for relative, content in sources.items():
            path = cls.root / relative
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(content)
        for name in ("paired_preflight.py", "native_sidecar.py"):
            path = cls.root / "tools/bench" / name
            path.write_text("STATUS = 'sat'\n")
        cls.binaries = {}
        cls.receipts = {}
        for interface in ("cli", "native"):
            for proofs in ("out", "in"):
                for certify in ("out", "in"):
                    key = (interface, proofs, certify)
                    binary = cls.root / "outputs" / f"{interface}-{proofs}-{certify}"
                    receipt = binary.with_suffix(".json")
                    build_receipt.produce(cls.root, interface, proofs, certify, binary, receipt)
                    cls.binaries[key] = binary
                    cls.receipts[key] = receipt

    def record(self, key=("cli", "out", "out")):
        return locations.resolve_paths(json.loads(self.receipts[key].read_bytes()))

    def altered_receipt(self, change, key=("cli", "out", "out")):
        receipt = self.root / "outputs" / "altered.json"
        record = copy.deepcopy(self.record(key))
        change(record)
        receipt.write_text(json.dumps(record))
        return receipt

    def test_all_eight_builds_verify_from_fresh_checkout(self):
        for key in self.binaries:
            with self.subTest(key=key):
                result = build_receipt.verify(self.root, self.binaries[key], self.receipts[key])
                self.assertEqual(result["binary"]["sha256"], build_receipt.sha(self.binaries[key].read_bytes()))
                self.assertEqual(result["schema"], "axiom-smt-build-receipt-v2")
                self.assertEqual(result["proofs"], key[1])
                self.assertEqual(result["certify"], key[2])
                output = subprocess.check_output([str(self.binaries[key])], text=True).strip()
                self.assertEqual(output, f"sat:{str(key[1] == 'in').lower()}:{str(key[2] == 'in').lower()}")
                build_receipt.verify_runtime(self.root, self.binaries[key], self.receipts[key],
                                             build_receipt.sha(self.receipts[key].read_bytes()))

    def test_only_cli_binaries_are_linked_with_the_linker_script(self):
        for key, binary in self.binaries.items():
            with self.subTest(key=key):
                self.assertEqual(b"\0.text.hot.propagate\0" in binary.read_bytes(), key[0] == "cli")

    def test_undeclared_build_script_output_and_dependent_build_script_rejected(self):
        script = self.root / build_receipt.BUILD_SCRIPT
        original = script.read_text()
        try:
            script.write_text(original.replace("fn main() {", 'fn main() {\n    println!("cargo::rustc-cfg=extra");', 1))
            with self.assertRaisesRegex(ValueError, "undeclared build script output"):
                build_receipt.produce(self.root, "cli", "out", "out",
                                      self.root / "outputs/rejected", self.root / "outputs/rejected.json")
        finally:
            script.write_text(original)
        dependent = self.root / "crates/native-consumer/build.rs"
        try:
            dependent.write_text("fn main() {}\n")
            with self.assertRaisesRegex(ValueError, "build scripts need"):
                build_receipt.source_inventory(self.root)
        finally:
            dependent.unlink()

    def test_transitive_source_and_lock_drift_rejected(self):
        for relative in ("crates/axiom-smt/src/lib.rs", "crates/native-consumer/src/lib.rs",
                         build_receipt.BUILD_SCRIPT, build_receipt.LINKER_SCRIPT,
                         "Cargo.toml", "Cargo.lock", "flake.lock",
                         "nix/default-dev-shell.nix"):
            path = self.root / relative
            original = path.read_bytes()
            try:
                path.write_bytes(original + b"\n")
                with self.subTest(relative=relative), self.assertRaises(ValueError):
                    build_receipt.verify(self.root, self.binaries[("native", "out", "out")],
                                         self.receipts[("native", "out", "out")])
            finally:
                path.write_bytes(original)

    def test_attestation_script_drift_rejected(self):
        for name in ("paired_preflight.py", "native_sidecar.py"):
            script = self.root / "tools/bench" / name
            original = script.read_bytes()
            try:
                script.write_bytes(original + b"# changed\n")
                with self.subTest(script=name), self.assertRaisesRegex(ValueError, "source, toolchain"):
                    build_receipt.verify(self.root, self.binaries[("native", "out", "out")],
                                         self.receipts[("native", "out", "out")])
            finally:
                script.write_bytes(original)

    def test_unreviewed_cargo_config_and_dependency_graph_rejected(self):
        changes = (
            (build_receipt.CARGO_CONFIG, '\nUNREVIEWED = "value"\n', "Cargo config"),
            ("crates/axiom-smt/Cargo.toml", '\n[build-dependencies]\ncc = "1"\n', "generated build inputs"),
        )
        for relative, addition, error in changes:
            path = self.root / relative
            original = path.read_text()
            try:
                path.write_text(original + addition)
                with self.subTest(relative=relative), self.assertRaisesRegex(ValueError, error):
                    build_receipt.source_inventory(self.root)
            finally:
                path.write_text(original)
        path = self.root / "crates/axiom-smt/Cargo.toml"
        original = path.read_text()
        try:
            path.write_text(original.replace('version = "=0.5.1"', 'version = "=0.5.2"'))
            with self.assertRaisesRegex(ValueError, "dependency or feature graph"):
                build_receipt.source_inventory(self.root)
        finally:
            path.write_text(original)

    def test_explicit_cargo_target_mapping_rejected(self):
        for relative in ("crates/axiom-smt/Cargo.toml", "crates/native-consumer/Cargo.toml"):
            path = self.root / relative
            original = path.read_text()
            for target in ('\n[lib]\npath = "src/alternate.rs"\n',
                           '\n[[bin]]\nname = "alternate"\npath = "src/alternate.rs"\n'):
                try:
                    path.write_text(original + target)
                    with self.subTest(relative=relative, target=target), self.assertRaisesRegex(
                        ValueError, "target mapping"
                    ):
                        build_receipt.source_inventory(self.root)
                finally:
                    path.write_text(original)

    def test_changed_build_command_feature_environment_and_tool_rejected(self):
        changes = (
            lambda row: row["build"]["command"].append("--verbose"),
            lambda row: row["build"]["features"].append("proofs"),
            lambda row: row["build"]["environment"].update(RUSTFLAGS="-C target-cpu=native"),
            lambda row: row["toolchain"]["rustc"].update(sha256="0" * 64),
            lambda row: row.update(proofs="in"),
        )
        for change in changes:
            with self.subTest(change=change), self.assertRaises(ValueError):
                build_receipt.verify(self.root, self.binaries[("cli", "out", "out")],
                                     self.altered_receipt(change))

    def test_schema_missing_extra_and_invalid_modes_rejected(self):
        changes = [lambda row: row.update(schema="axiom-smt-build-receipt-v1"),
                   lambda row: row.update(extra=True)]
        changes.extend(lambda row, name=name: row.pop(name) for name in self.record())
        changes.extend(lambda row, name=name, mode=mode: row.update({name: mode})
                       for name in ("interface", "proofs", "certify")
                       for mode in (None, [], True, "enabled", "test-panic-injection"))
        for change in changes:
            altered = self.altered_receipt(change)
            with self.subTest(change=change):
                with self.assertRaises(ValueError):
                    build_receipt.verify(self.root, self.binaries[("cli", "out", "out")], altered)
                with self.assertRaises(ValueError):
                    build_receipt.verify_runtime(self.root, self.binaries[("cli", "out", "out")],
                                                 altered, build_receipt.sha(altered.read_bytes()))

    def test_feature_order_effective_features_and_injection_receipts_rejected(self):
        key = ("native", "in", "in")
        changes = (
            lambda row: row.update(certify="out"),
            lambda row: row["build"].update(features=["proofs", "certify"]),
            lambda row: row["build"]["effective_features"]["axiom-smt"].remove("certify"),
            lambda row: row["build"]["features"].append("axiom-smt/test-panic-injection"),
            lambda row: row["build"]["effective_features"]["axiom-smt"].append("test-panic-injection"),
            lambda row: row["build"]["command"].extend(["--features", "axiom-smt/test-panic-injection"]),
        )
        for change in changes:
            altered = self.altered_receipt(change, key)
            with self.subTest(change=change):
                with self.assertRaises(ValueError):
                    build_receipt.verify(self.root, self.binaries[key], altered)
                with self.assertRaises(ValueError):
                    build_receipt.verify_runtime(self.root, self.binaries[key], altered,
                                                 build_receipt.sha(altered.read_bytes()))

    def test_native_root_forwarding_mismatch_rejected(self):
        fixtures = {
            "crates/axiom-smt/Cargo.toml": ('certify = []', 'certify = ["test-panic-injection"]'),
            "crates/native-consumer/Cargo.toml": (
                'certify = ["axiom-smt/certify"]', 'certify = ["axiom-smt/proofs"]'),
        }
        for relative, (before, after) in fixtures.items():
            path = self.root / relative
            original = path.read_text()
            try:
                path.write_text(original.replace(before, after))
                with self.subTest(relative=relative), self.assertRaisesRegex(ValueError, "feature graph"):
                    build_receipt.produce(self.root, "native", "out", "in",
                                          self.root / "outputs/rejected", self.root / "outputs/rejected.json")
            finally:
                path.write_text(original)

    def test_certify_only_hidden_environment_input_rejected(self):
        source = self.root / "crates/axiom-smt/src/lib.rs"
        original = source.read_text()
        try:
            source.write_text(original + '#[cfg(feature="certify")]\n'
                              'pub const EXTRA: Option<&str> = option_env!(r"UNDECLARED_CERTIFY");\n')
            for interface in ("cli", "native"):
                binary = self.root / "outputs" / f"gated-{interface}"
                receipt = binary.with_suffix(".json")
                build_receipt.produce(self.root, interface, "out", "out", binary, receipt)
                with self.subTest(interface=interface), self.assertRaisesRegex(
                    ValueError, "environment inputs"
                ):
                    build_receipt.produce(self.root, interface, "out", "in",
                                          self.root / "outputs/rejected", self.root / "outputs/rejected.json")
        finally:
            source.write_text(original)

    def test_ambient_flags_cannot_enable_injection_in_release_receipt(self):
        source = self.root / "crates/axiom-smt/src/lib.rs"
        original = source.read_text()
        try:
            source.write_text(original.replace('{ "sat" }',
                '{ if cfg!(feature="test-panic-injection") { "injected" } else { "sat" } }'))
            binary = self.root / "outputs" / "without-injection"
            receipt = binary.with_suffix(".json")
            with mock.patch.dict(os.environ, {
                    "RUSTFLAGS": '--cfg feature="test-panic-injection"',
                    "CARGO_ENCODED_RUSTFLAGS": '--cfg\x1ffeature="test-panic-injection"',
                    "RUSTC_WRAPPER": "/unreviewed-wrapper"}):
                record = build_receipt.produce(self.root, "native", "out", "in", binary, receipt)
            self.assertEqual(subprocess.check_output([str(binary)], text=True).strip(), "sat:false:true")
            self.assertEqual(record["build"]["effective_features"]["axiom-smt"], ["certify", "default"])
        finally:
            source.write_text(original)

    def test_duplicate_receipt_fields_rejected(self):
        raw = self.receipts[("cli", "out", "out")].read_text()
        with self.assertRaisesRegex(ValueError, "duplicate receipt field"):
            build_receipt.receipt_record(raw.replace('{', '{"certify":"out",', 1).encode())

    def test_binary_and_path_substitution_rejected(self):
        binary = self.binaries[("cli", "out", "out")]
        substitute = self.root / "outputs" / "substitute"
        substitute.write_bytes(binary.read_bytes())
        with self.assertRaisesRegex(ValueError, "binary path"):
            build_receipt.verify(self.root, substitute, self.receipts[("cli", "out", "out")])
        original = binary.read_bytes()
        try:
            binary.write_bytes(original + b"tamper")
            with self.assertRaisesRegex(ValueError, "binary bytes"):
                build_receipt.verify(self.root, binary, self.receipts[("cli", "out", "out")])
        finally:
            binary.write_bytes(original)

    def test_external_receipt_pin_rejected(self):
        with self.assertRaisesRegex(ValueError, "external pin"):
            build_receipt.verify(self.root, self.binaries[("cli", "out", "out")],
                                 self.receipts[("cli", "out", "out")], "0" * 64)

    def test_runtime_receipt_is_independent_of_timed_path(self):
        key = ("native", "out", "out")
        binary, receipt = self.binaries[key], self.receipts[key]
        pin = build_receipt.sha(receipt.read_bytes())
        with mock.patch.dict(os.environ, {"PATH": "/no-build-tools", "LC_ALL": "C",
                                       "TMPDIR": str(self.root)}, clear=True), \
             mock.patch.object(build_receipt.subprocess, "run",
                               side_effect=AssertionError("runtime subprocess")), \
             mock.patch.object(build_receipt, "toolchain",
                               side_effect=AssertionError("runtime tool discovery")), \
             mock.patch.object(build_receipt, "clean_build",
                               side_effect=AssertionError("runtime rebuild")):
            record = build_receipt.verify_runtime(self.root, binary, receipt, pin)
            self.assertEqual(record["interface"], "native")
        for field in ("source", "build", "toolchain"):
            changed = copy.deepcopy(record)
            if field == "source":
                changed["source"][0]["sha256"] = "0" * 64
            elif field == "build":
                changed["build"]["command"].append("--verbose")
            else:
                changed["toolchain"]["rustc"]["sha256"] = "0" * 64
            altered = self.root / "outputs" / "runtime-altered.json"
            altered.write_text(json.dumps(changed))
            with self.subTest(field=field), self.assertRaises(ValueError):
                build_receipt.verify_runtime(self.root, binary, altered,
                                             build_receipt.sha(altered.read_bytes()))
        with self.assertRaisesRegex(ValueError, "external pin"):
            build_receipt.verify_runtime(self.root, binary, receipt, "0" * 64)

    def test_undeclared_include_and_environment_rejected(self):
        source = self.root / "crates/axiom-smt/src/lib.rs"
        original = source.read_text()
        external = self.root / "other.txt"
        external.write_text("unhashed")
        fixtures = [f'pub const EXTRA: &str = include_str!({json.dumps(str(external))});\n',
                    'pub const EXTRA: Option<&str> = option_env!("UNPINNED_ENV");\n',
                    'pub const EXTRA: &str = env!("CARGO_MANIFEST_DIR");\n']
        try:
            for fixture in fixtures:
                source.write_text(original + fixture)
                with self.subTest(fixture=fixture), self.assertRaisesRegex(ValueError, "release dep-info"):
                    build_receipt.produce(self.root, "cli", "out", "out",
                                          self.root / "outputs/rejected", self.root / "outputs/rejected.json")
        finally:
            source.write_text(original)
            external.unlink()

    def test_release_dep_info_rejects_regex_bypasses_in_all_eight_builds(self):
        source = self.root / "crates/axiom-smt/src/lib.rs"
        original = source.read_text()
        external = self.root / "unhashed input.txt"
        external.write_text("pub const EXTRA: &str = \"unhashed\";\n")
        literal = json.dumps(str(external))
        fixtures = {
            "spaced include": f"pub const EXTRA: &str = include_str ! ({literal});\n",
            "aliased include": f"use std::include_str as grab;\npub const EXTRA: &str = grab!({literal});\n",
            "raw env": 'pub const EXTRA: &str = env!(r"HOME");\n',
            "concat env": 'pub const EXTRA: &str = env!(concat!("HO", "ME"));\n',
            "external module": f"#[path = {literal}] pub mod external;\n",
        }
        environment = build_receipt.build_environment

        def with_home(tools):
            return {**environment(tools), "HOME": str(self.root)}

        try:
            with mock.patch.object(build_receipt, "build_environment", side_effect=with_home):
                for name, fixture in fixtures.items():
                    source.write_text(original + fixture)
                    build_receipt.source_inventory(self.root)
                    for interface, proofs, certify in self.binaries:
                        with self.subTest(fixture=name, interface=interface, proofs=proofs, certify=certify):
                            binary = self.root / "outputs/rejected"
                            receipt = binary.with_suffix(".json")
                            with self.assertRaisesRegex(ValueError, "release dep-info"):
                                build_receipt.produce(self.root, interface, proofs, certify, binary, receipt)
                            self.assertFalse(binary.exists())
                            self.assertFalse(receipt.exists())
        finally:
            source.write_text(original)
            external.unlink()

    def test_native_only_release_environment_input_rejected(self):
        source = self.root / "crates/native-consumer/src/main.rs"
        original = source.read_text()
        try:
            source.write_text(original + 'const EXTRA: Option<&str> = option_env!(r"UNDECLARED");\n')
            for proofs in ("out", "in"):
                with self.subTest(proofs=proofs), self.assertRaisesRegex(ValueError, "environment inputs"):
                    build_receipt.produce(self.root, "native", proofs, "out",
                                          self.root / "outputs/rejected", self.root / "outputs/rejected.json")
        finally:
            source.write_text(original)


class ReleaseDepInfoTests(unittest.TestCase):
    def test_workspace_relative_compiler_inputs_bind_the_workspace_checkout(self):
        with tempfile.TemporaryDirectory(dir=TEST_TARGET) as directory:
            root = Path(directory)
            manifest = root / "crates/axiom-smt/Cargo.toml"
            source = manifest.parent / "src/lib.rs"
            dep_info = root / "target/release/deps/axiom_smt-fixture.d"
            dep_info.parent.mkdir(parents=True)
            relative = "crates/axiom-smt/src/lib.rs"
            dep_info.write_text(f"{dep_info.with_suffix('.rlib')}: {relative}\n{relative}:\n")
            out = root / "target/release/build/axiom-smt-0000000000000000/out"
            out.mkdir(parents=True)
            (out.parent / "output").write_text("\n".join(build_receipt.build_script_output(root)) + "\n")
            messages = [
                {"reason": "compiler-artifact", "manifest_path": str(manifest), "features": [],
                 "target": {"name": "axiom_smt", "src_path": str(source)}},
                {"reason": "build-script-executed", "out_dir": str(out), "linked_libs": [],
                 "linked_paths": [], "cfgs": [], "env": []},
            ]
            spec = {"cwd": str(root), "environment": {"CARGO_TARGET_DIR": str(root / "target")},
                    "effective_features": {"axiom-smt": []}}
            output = "\n".join(json.dumps(row) for row in messages)
            build_receipt.check_release_inputs([{"path": relative}], spec, output)
            with self.assertRaisesRegex(ValueError, "unhashed release dep-info"):
                build_receipt.check_release_inputs([], spec, output)

    def test_paths_preserve_backslashes_and_normalize_escaped_spaces(self):
        with tempfile.TemporaryDirectory(dir=TEST_TARGET) as directory:
            root = Path(directory)
            source = root / "src" / "name with \\backslash#$.rs"
            source.parent.mkdir()
            source.write_text("")
            dep_info = root / "target.d"
            relative = "src/../src/" + source.name.replace(" ", "\\ ")
            dep_info.write_text(f"out: {relative}\n\n{relative}:\n\n"
                                "# env-dep:CARGO_PKG_VERSION=0.1.0\n"
                                "# env-dep:UNSET\n")
            files, names = build_receipt.dep_info_inputs(dep_info, root)
            self.assertEqual(files, {source.resolve()})
            self.assertEqual(names, {"CARGO_PKG_VERSION", "UNSET"})

    def test_missing_empty_and_incomplete_dep_info_rejected(self):
        with tempfile.TemporaryDirectory(dir=TEST_TARGET) as directory:
            root = Path(directory)
            manifest = root / "crates/axiom-smt/Cargo.toml"
            source = manifest.parent / "src/lib.rs"
            inventory = [{"path": "crates/axiom-smt/src/lib.rs"}]
            spec = {"cwd": str(root), "environment": {"CARGO_TARGET_DIR": str(root / "target")},
                    "effective_features": {"axiom-smt": []}}
            output = json.dumps({"reason": "compiler-artifact", "manifest_path": str(manifest),
                                 "features": [], "target": {"name": "axiom_smt", "src_path": str(source)}})
            with self.assertRaisesRegex(ValueError, "missing local release"):
                build_receipt.check_release_inputs(inventory, spec, "")
            with self.assertRaisesRegex(ValueError, "missing release dep-info"):
                build_receipt.check_release_inputs(inventory, spec, output)
            dep_info = root / "target/release/deps/axiom_smt-fixture.d"
            dep_info.parent.mkdir(parents=True)
            for content in ("", "out:\n", "out: \n", "invalid\n"):
                dep_info.write_text(content)
                with self.subTest(content=content), self.assertRaisesRegex(ValueError, "dep-info"):
                    build_receipt.check_release_inputs(inventory, spec, output)
            other = manifest.parent / "src/other.rs"
            inventory.append({"path": "crates/axiom-smt/src/other.rs"})
            dep_info.write_text(f"{dep_info.with_suffix('.rlib')}: {other}\n{other}:\n")
            with self.assertRaisesRegex(ValueError, "omits local target"):
                build_receipt.check_release_inputs(inventory, spec, output)

    def test_truncated_multiline_file_and_control_characters_rejected(self):
        with tempfile.TemporaryDirectory(dir=TEST_TARGET) as directory:
            root = Path(directory)
            dep_info = root / "target.d"
            for content in ("out: src/lib.rs\nunhashed\nsrc/lib.rs:\nunhashed:\n",
                            "out: src/lib.rs\nsrc/lib.rs:\nextra.rs:\n",
                            "out: src/lib.rs\r\nsrc/lib.rs:\n",
                            "out: src/lib.rs\tsuffix\nsrc/lib.rs\tsuffix:\n"):
                dep_info.write_text(content)
                with self.subTest(content=content), self.assertRaisesRegex(ValueError, "dep-info"):
                    build_receipt.dep_info_inputs(dep_info, root)


if __name__ == "__main__":
    unittest.main()
