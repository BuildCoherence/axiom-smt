import json
import os
from pathlib import Path
import shutil
import stat
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import ci_test_source as source


HELPER = Path(__file__).resolve().parents[2] / "axiom-smt/tools/bench/rustc_repro.py"
LIB = '''pub fn shared() -> usize { 42 }
pub const DATA: &str = include_str!("../data.txt");
#[cfg(test)] mod tests;
#[cfg(test)] mod ordinary;
#[cfg(test)] mod generated;
#[cfg(test)] mod engine;
'''
TESTS = r'''use super::{shared, DATA};
#[test]
fn original_paths_and_includes() {
    let original = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    assert_eq!(original, std::path::Path::new(&std::env::var("TEST_ORIGINAL_MANIFEST").unwrap()));
    assert_eq!(std::path::Path::new(env!("CARGO_MANIFEST_PATH")), original.join("Cargo.toml"));
    assert_eq!(DATA, "fixture\n");
    assert_eq!(include_str!("tests.rs"), std::fs::read_to_string(original.join("src/tests.rs")).unwrap());
    assert!(std::fs::read_to_string(original.join("src/generated.rs")).unwrap().contains("#[test]"));
    assert!(file!().ends_with("src/tests.rs"));
    assert_eq!(line!(), 11);
    assert_eq!(shared(), 42);
}
#[test]
fn self_spawn() {
    if std::env::var_os("CI_SOURCE_CHILD").is_some() { assert_eq!(shared(), 42); return; }
    let output = std::process::Command::new(std::env::current_exe().unwrap())
        .args(["--exact", "tests::self_spawn", "--nocapture"]).env("CI_SOURCE_CHILD", "1").output().unwrap();
    assert!(output.status.success(), "{:?}", output);
    assert!(String::from_utf8(output.stdout).unwrap().contains("1 passed"));
}
#[test] #[ignore] fn ignored_case() { panic!("ignored"); }
#[test] #[cfg(feature = "extra")] fn feature_case() { assert_eq!(shared(), 42); }
'''
GENERATED = r'''macro_rules! one {
    ($name:ident) => { #[test] fn $name() { assert_eq!(super::shared(), 42); } };
}
macro_rules! many {
    ($($name:ident),+ $(,)?) => { $( #[test] fn $name() { assert_eq!(super::shared(), 42); } )+ };
}
one!(one_case);
many!(many_first, many_second);
macro_rules! discard { ($($token:tt)*) => {}; }
discard!(#[test] fn not_an_item() {});
const TEXT: &str = r###"#[test] fn raw_string() {}"###;
const BYTE_TEXT: &[u8] = br##"#[test] fn raw_byte_string() {}"##;
const QUOTED: &str = "#[test] fn quoted_string() {}";
/* #[test] fn comment() {} /* nested */ */
#[cfg(any())]
impl Dummy { #[test] fn method_is_not_free() {} }
#[cfg(any())]
trait DummyTrait { #[test] fn method_is_not_free(); }
'''
ORDINARY = '''#[test] #[should_panic(expected = "expected")] fn expected_panic() { panic!("expected"); }
#[test] fn ordinary_case() { assert_eq!(super::shared(), 42); }
'''
MANIFEST = '''[package]
name = "axiom-smt"
version = "0.1.0"
edition = "2021"
[features]
default = []
extra = []
'''
LOCK = '''version = 4
[[package]]
name = "axiom-smt"
version = "0.1.0"
'''


class SourceCopiesTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory(prefix="axiom-ci-source-")
        self.home = Path(self.temporary.name)
        self.root = self.home / "original"
        self.package = self.root / "axiom-smt"
        self.package.mkdir(parents=True)
        self.write("Cargo.toml", MANIFEST)
        self.write("Cargo.lock", LOCK)
        self.write("src/lib.rs", LIB)
        self.write("src/tests.rs", TESTS)
        self.write("src/generated.rs", GENERATED)
        self.write("src/ordinary.rs", ORDINARY)
        self.write("src/engine/mod.rs", "pub mod encode;\n")
        self.write("src/engine/encode/mod.rs", "pub mod completion_tests;\npub mod induction_tests;\n")
        self.write("src/engine/encode/completion_tests.rs", "#[test] pub fn completion_support() { assert_eq!(crate::shared(), 42); }\n")
        self.write("src/engine/encode/induction_tests.rs", "#[test] fn uses_completion() { super::completion_tests::completion_support(); }\n")
        self.write("data.txt", "fixture\n")
        self.write("build.rs", 'fn main() { let root=std::env::var("CARGO_MANIFEST_DIR").unwrap(); assert_eq!(std::fs::read_to_string(std::path::Path::new(&root).join("data.txt")).unwrap(),"fixture\\n"); println!("cargo::rerun-if-changed=build.rs"); }\n')
        self.write(".cargo/config.toml", '[build]\nrustc-wrapper = "tools/bench/rustc_repro.py"\n')
        helper = self.package / "tools/bench/rustc_repro.py"
        helper.parent.mkdir(parents=True)
        shutil.copy2(HELPER, helper)
        self.env = dict(os.environ, CARGO_BUILD_JOBS="1", CARGO_INCREMENTAL="0",
                        TEST_ORIGINAL_MANIFEST=str(self.package), PYTHONDONTWRITEBYTECODE="1")
        for name in source.AMBIENT_COMPILER:
            self.env.pop(name, None)

    def tearDown(self):
        for current, _, _ in os.walk(self.root, followlinks=False):
            os.chmod(current, 0o700)
        self.temporary.cleanup()

    def write(self, name, text):
        path = self.package / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(text.encode())

    def build_binary(self, package, target, env, name):
        env = dict(env, CARGO_TARGET_DIR=str(target))
        result = subprocess.run(["cargo", "test", "--locked", "--offline", "--lib", "--features", "extra",
                                 "--no-run", "--message-format=json"], cwd=package, env=env,
                                capture_output=True, text=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        binaries = [row["executable"] for line in result.stdout.splitlines()
                    if (row := json.loads(line)).get("reason") == "compiler-artifact"
                    and row.get("executable") and row.get("profile", {}).get("test")]
        self.assertEqual(len(binaries), 1, result.stdout)
        artifact = self.home / name
        shutil.copy2(binaries[0], artifact)
        return artifact

    def listing(self, binary, ignored=False):
        command = [str(binary), "--list"]
        if ignored:
            command.append("--ignored")
        result = subprocess.run(command, env=self.env, capture_output=True, text=True, check=True)
        return {line[:-6] for line in result.stdout.splitlines() if line.endswith(": test")}

    def execute(self, binary):
        result = subprocess.run([str(binary), "--test-threads=1"], env=self.env,
                                capture_output=True, text=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        return result.stdout

    def test_real_libtest_roles_are_disjoint_complete_and_run_without_prepared_sources(self):
        before = source.inventory(self.package)
        baseline = self.build_binary(self.package, self.home / "ordinary-target", self.env, "ordinary")
        expected = self.listing(baseline)
        ignored = self.listing(baseline, True)
        self.assertEqual(len(expected), 11)
        self.assertEqual(ignored, {"tests::ignored_case"})
        self.execute(baseline)
        seen = set()
        skipped = set()
        for role in source.ROLES:
            directory = self.home / ("part-" + role)
            with source.prepare(self.root, directory, role) as prepared:
                self.assertEqual(prepared.package, prepared.root / "axiom-smt")
                self.assertIn(prepared.identity, str(prepared.target))
                binary = self.build_binary(prepared.package, prepared.target, prepared.environment(self.env), role)
                selected = self.listing(binary)
                selected_ignored = self.listing(binary, True)
                self.assertFalse(seen & selected)
                seen.update(selected)
                skipped.update(selected_ignored)
                self.assertEqual(prepared.assignments["src/engine/encode/completion_tests.rs"],
                                 prepared.assignments["src/engine/encode/induction_tests.rs"])
            self.assertFalse(directory.exists())
            self.execute(binary)
        self.assertEqual(seen, expected)
        self.assertEqual(skipped, ignored)
        self.assertEqual(source.inventory(self.package), before)
        self.assertFalse((self.package / "tools/bench/__pycache__").exists())

    def test_exact_spans_ignore_nonitems_and_preserve_all_other_bytes_and_newlines(self):
        text = '''// é #[test] fn nope() {}\nmod tests {\n  #[\n test\n ]\n fn selected() {}\n}\n''' + GENERATED
        sites = source.test_sites(text)
        self.assertEqual([(s.name, s.macro) for s in sites], [("selected", False), ("name", True), ("name", True)])
        rendered = source.render(text, sites)
        self.assertEqual(rendered.count("\n"), text.count("\n"))
        self.assertIn('r###"#[test] fn raw_string() {}"###', rendered)
        expected = text.replace("#[\n test\n ]", "#[cfg(any())]\n\n")
        expected = expected.replace("=> { #[test] fn $name", "=> { #[cfg(any())] fn $name")
        expected = expected.replace("$( #[test] fn $name", "$( #[cfg(any())] fn $name")
        self.assertEqual(rendered, expected)

    def test_stale_and_symlink_outputs_refuse_without_clobber(self):
        directory = self.home / "claimed"
        directory.mkdir()
        sentinel = directory / "sentinel"
        sentinel.write_text("keep")
        with self.assertRaises(FileExistsError):
            with source.prepare(self.root, directory, "a"):
                self.fail("stale output accepted")
        self.assertEqual(sentinel.read_text(), "keep")
        alias = self.home / "alias"
        alias.symlink_to(directory, target_is_directory=True)
        with self.assertRaises(ValueError):
            with source.prepare(self.root, alias, "a"):
                self.fail("symlink output accepted")
        self.assertEqual(sentinel.read_text(), "keep")

    def test_source_and_renderer_changes_change_compiler_input_identity(self):
        with source.prepare(self.root, self.home / "first", "a") as prepared:
            original = prepared.identity
        self.write("data.txt", "different fixture\n")
        with source.prepare(self.root, self.home / "second", "a") as prepared:
            changed = prepared.identity
            self.assertNotEqual(changed, original)
            self.assertEqual((prepared.package / "data.txt").read_text(), "different fixture\n")
        renderer = self.home / "renderer.py"
        renderer.write_bytes(Path(source.__file__).read_bytes() + b"\n")
        with patch.object(source, "__file__", str(renderer)):
            with source.prepare(self.root, self.home / "third", "a") as prepared:
                self.assertNotEqual(prepared.identity, changed)
        with source.prepare(self.root, self.home / "different-role", "b") as prepared:
            self.assertNotEqual(prepared.identity, changed)

    def test_unsupported_items_and_incomplete_inputs_leave_no_prepared_output(self):
        for text in ("#[test] static BAD: usize = 1;", "#[test(extra)] fn bad() {}", "mod broken {"):
            with self.subTest(text=text):
                self.write("src/bad.rs", text)
                directory = self.home / "incomplete"
                with self.assertRaises(ValueError):
                    with source.prepare(self.root, directory, "a"):
                        self.fail("invalid source accepted")
                self.assertFalse(directory.exists())
        (self.package / "src/bad.rs").unlink()
        with patch.object(source, "inventory", side_effect=[source.inventory(self.package), {}]):
            directory = self.home / "changed-during-copy"
            with self.assertRaisesRegex(ValueError, "source changed"):
                with source.prepare(self.root, directory, "a"):
                    self.fail("source race accepted")
            self.assertFalse(directory.exists())

        with patch.object(source, "wrapper_source", side_effect=OSError("adapter write failure")):
            directory = self.home / "interrupted-adapter"
            with self.assertRaises(OSError):
                with source.prepare(self.root, directory, "a"):
                    self.fail("incomplete adapter accepted")
            self.assertFalse(directory.exists())

    def test_readonly_original_modes_and_content_survive_and_own_copy_is_cleaned(self):
        for path in self.package.rglob("*"):
            path.chmod(0o555 if path.is_dir() or path == self.package / "tools/bench/rustc_repro.py" else 0o444)
        self.package.chmod(0o555)
        before = source.inventory(self.package)
        directory = self.home / "readonly-copy"
        with source.prepare(self.root, directory, "a") as prepared:
            self.assertEqual(stat.S_IMODE(prepared.package.stat().st_mode), 0o555)
            self.assertEqual(stat.S_IMODE((prepared.package / "data.txt").stat().st_mode), 0o444)
            binary = self.build_binary(prepared.package, prepared.target, prepared.environment(self.env), "readonly-binary")
        self.assertFalse(directory.exists())
        self.execute(binary)
        self.assertEqual(source.inventory(self.package), before)

    def test_input_symlink_and_nonregular_boundaries_and_target_exclusion(self):
        self.write("target/do-not-copy.rs", "unbalanced {")
        self.write("tools/bench/native_consumer/target/do-not-copy.rs", "unbalanced {")
        self.write("__pycache__/do-not-copy.pyc", "bytecode")
        alias = self.package / "fixture-link"
        alias.symlink_to("data.txt")
        with source.prepare(self.root, self.home / "links", "a") as prepared:
            self.assertTrue((prepared.package / "fixture-link").is_symlink())
            self.assertEqual((prepared.package / "fixture-link").read_text(), "fixture\n")
            self.assertFalse((prepared.package / "target").exists())
            self.assertFalse((prepared.package / "tools/bench/native_consumer/target").exists())
            self.assertFalse((prepared.package / "__pycache__").exists())
        alias.unlink()
        alias.symlink_to(self.home / "outside")
        with self.assertRaises(ValueError):
            with source.prepare(self.root, self.home / "escaping", "a"):
                self.fail("escaping link accepted")
        alias.unlink()
        pipe = self.package / "pipe"
        os.mkfifo(pipe)
        with self.assertRaises(ValueError):
            with source.prepare(self.root, self.home / "fifo", "a"):
                self.fail("FIFO accepted")

    def test_package_root_symlink_refuses_without_reading_or_copying_it(self):
        outside_root = self.home / "other-root"
        outside_root.mkdir()
        (outside_root / "axiom-smt").symlink_to(self.package, target_is_directory=True)
        before = source.inventory(self.package)
        directory = self.home / "escaped-package"
        with self.assertRaisesRegex(ValueError, "regular directory"):
            with source.prepare(outside_root, directory, "a"):
                self.fail("symlink package root accepted")
        self.assertFalse(directory.exists())
        self.assertEqual(source.inventory(self.package), before)

    def test_adapter_rewrites_only_exact_manifest_paths_and_preserves_arguments(self):
        probe = self.home / "compiler.py"
        probe.write_text('import json,os,sys\nprint(json.dumps({"args":sys.argv[1:],"directory":os.environ.get("CARGO_MANIFEST_DIR"),"manifest":os.environ.get("CARGO_MANIFEST_PATH")}))\n')
        before = source.inventory(self.package)
        with source.prepare(self.root, self.home / "adapter", "a") as prepared:
            for manifest in (str(prepared.package), "/registry/dependency"):
                env = dict(prepared.environment(self.env), CARGO_MANIFEST_DIR=manifest,
                           CARGO_MANIFEST_PATH=manifest + "/Cargo.toml")
                result = subprocess.run([str(prepared.root / "ci-rustc-wrapper.py"), sys.executable,
                                         str(probe), "space argument", "-C", "argument=value"],
                                        env=env, capture_output=True, text=True, check=True)
                record = json.loads(result.stdout)
                expected = str(self.package) if manifest == str(prepared.package) else manifest
                self.assertEqual(record["directory"], expected)
                self.assertEqual(record["manifest"], expected + "/Cargo.toml")
                self.assertEqual(record["args"][:3], ["space argument", "-C", "argument=value"])
                self.assertEqual(record["args"][-1], "--remap-path-prefix=" + str(prepared.root) + "=/axiom")
                self.assertIn("--remap-path-prefix=" + str(self.root) + "=/axiom", record["args"])
        self.assertEqual(source.inventory(self.package), before)

    def test_ambient_compiler_settings_and_source_nested_outputs_refuse(self):
        for name in source.AMBIENT_COMPILER:
            with self.subTest(name=name), patch.dict(os.environ, {name: "conflict"}):
                with self.assertRaises(ValueError):
                    with source.prepare(self.root, self.home / name, "a"):
                        self.fail("ambient compiler setting accepted")
        for directory in (self.root, self.package, self.package / "src/output"):
            with self.assertRaises(ValueError):
                with source.prepare(self.root, directory, "a"):
                    self.fail("source-nested output accepted")
        with self.assertRaises(ValueError):
            with source.prepare(self.root, self.home / "role", "d"):
                self.fail("unknown role accepted")


if __name__ == "__main__":
    unittest.main()
