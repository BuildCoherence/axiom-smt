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


HELPER = Path(__file__).resolve().parents[2] / "tools/bench/rustc_repro.py"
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
name = "axiom-native-consumer"
version = "0.1.0"
dependencies = ["axiom-smt"]
[[package]]
name = "axiom-smt"
version = "0.1.0"
'''


def reader_function(path, name):
    text = path.read_text()
    tokens = source.rust_tokens(text)
    groups = source.rust_group_ends(tokens)
    start = next(i for i, token in enumerate(tokens[:-1])
                 if token.value == "fn" and tokens[i + 1].value == name)
    opening = next(i for i in range(start, len(tokens)) if tokens[i].value == "{")
    return text[tokens[start].start:tokens[groups[opening] - 1].end]


def digest_reader_fixtures(case):
    package = HELPER.parents[2] / source.SOLVER
    readers = package / "src/certify/quantified_eval"
    fixture = "tests/fixtures/quantified-certification"
    shutil.copytree(package / fixture, case.package / fixture)
    with (case.package / "src/lib.rs").open("a") as output:
        for module, name in zip(("reference_reader", "corpus_reader"), source.DIGEST_READERS):
            output.write(f'#[cfg(test)] #[path = "{name.removeprefix("src/")}"] mod {module};\n')
    reference = r'''use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
type Result<T> = std::result::Result<T, String>;
fn require(condition: bool, message: &str) -> Result<()> {
    if condition { Ok(()) } else { Err(message.to_owned()) }
}
struct ManifestEntry { file: String, sha256: String, sat: bool }
struct Reference { sat: bool }
impl Reference {
    fn parse(text: &str) -> Result<Self> { Ok(Self { sat: text.contains(":status sat") }) }
}
'''
    reference += reader_function(readers / "reference_reader.rs", "directory") + "\n"
    reference += reader_function(readers / "reference_reader.rs", "read") + "\n"
    reference += r'''#[test] fn runtime_digest_reference_fixtures_keep_hash_and_status_guards() {
    let manifest = std::fs::read_to_string(directory().join("manifest.tsv")).unwrap();
    let mut count = 0;
    for row in manifest.lines().skip(1) {
        let values: Vec<_> = row.split('\t').collect();
        let mut entry = ManifestEntry { file: values[0].into(), sha256: values[1].into(), sat: values[2] == "sat" };
        assert_eq!(read(&entry).unwrap().sat, entry.sat);
        entry.sha256 = "0".repeat(64);
        assert_eq!(read(&entry).err().unwrap(), "fixture sha256 mismatch");
        entry.sha256 = values[1].into(); entry.sat = !entry.sat;
        assert_eq!(read(&entry).err().unwrap(), "file status differs from manifest");
        count += 1;
    }
    assert_eq!(count, 6);
}
'''
    corpus = r'''use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::fs;
type Result<T> = std::result::Result<T, String>;
#[derive(Debug)] enum RefusalKind { DigestMismatch, CountMismatch, InvalidFormat }
fn refusal(file: &Path, line: usize, kind: RefusalKind, detail: String) -> String {
    format!("{}:{line}: {kind:?}: {detail}", file.display())
}
fn require(file: &Path, line: usize, condition: bool, kind: RefusalKind, detail: &str) -> Result<()> {
    if condition { Ok(()) } else { Err(refusal(file, line, kind, detail.to_owned())) }
}
#[derive(Clone)] struct FileEntry { path: PathBuf, digest: String, lines: usize }
fn directory() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/quantified-certification/corpus")
}
'''
    corpus += reader_function(readers / "corpus_reader.rs", "checked_sources") + "\n"
    corpus += r'''#[test] fn runtime_digest_corpus_fixtures_keep_hash_and_line_guards() {
    let manifest = fs::read_to_string(directory().join("manifest.tsv")).unwrap();
    let entries: Vec<_> = manifest.lines().filter(|row| row.starts_with("file\t")).map(|row| {
        let values: Vec<_> = row.split('\t').collect();
        FileEntry { path: directory().join(values[1]), digest: values[2].into(), lines: values[3].parse().unwrap() }
    }).collect();
    assert_eq!(entries.len(), 240);
    assert_eq!(checked_sources(&entries).unwrap().len(), 240);
    let mut bad = entries[0].clone(); bad.digest = "0".repeat(64);
    assert!(checked_sources(&[bad]).unwrap_err().contains("file digest differs from manifest"));
    let mut bad = entries[0].clone(); bad.lines += 1;
    assert!(checked_sources(&[bad]).unwrap_err().contains("file line count differs from manifest"));
    let path = std::env::temp_dir().join(format!("axiom-runtime-digest-{}", std::process::id()));
    fs::write(&path, "changed fixture\n").unwrap();
    let mut bad = entries[0].clone(); bad.path = path.clone();
    let error = checked_sources(&[bad]).unwrap_err(); fs::remove_file(path).unwrap();
    assert!(error.contains("file digest differs from manifest"));
}
'''
    for name, text in zip(source.DIGEST_READERS, (reference, corpus)):
        case.write(name, text)


class SourceCopiesTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory(prefix="axiom-ci-source-")
        self.home = Path(self.temporary.name)
        self.root = self.home / "original"
        self.package = self.root / source.SOLVER
        self.package.mkdir(parents=True)
        self.write("Cargo.toml", MANIFEST)
        (self.root / "Cargo.toml").write_text('[workspace]\nmembers=["crates/axiom-smt","crates/native-consumer"]\nresolver="2"\n')
        (self.root / "Cargo.lock").write_text(LOCK)
        native = self.root / source.NATIVE
        (native / "src").mkdir(parents=True)
        (native / "Cargo.toml").write_text('[package]\nname="axiom-native-consumer"\nversion="0.1.0"\nedition="2021"\n[dependencies]\naxiom-smt={path="../axiom-smt"}\n')
        (native / "src/lib.rs").write_text('compile_error!("solver CI must not build the native consumer");\n')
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
        (self.root / ".cargo").mkdir()
        (self.root / ".cargo/config.toml").write_text('[build]\nrustc-wrapper = "tools/bench/rustc_repro.py"\n[env]\nAXIOM_SMT_WORKSPACE_ROOT={value=".",relative=true}\n')
        helper = self.root / "tools/bench/rustc_repro.py"
        helper.parent.mkdir(parents=True)
        shutil.copy2(HELPER, helper)
        self.env = dict(os.environ, CARGO_BUILD_JOBS="1", CARGO_INCREMENTAL="0",
                        TEST_ORIGINAL_MANIFEST=str(self.package), PYTHONDONTWRITEBYTECODE="1",
                        AXIOM_SMT_WORKSPACE_ROOT=str(self.root))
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
                self.assertEqual(prepared.package, prepared.root / source.SOLVER)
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
        self.assertFalse((self.root / "tools/bench/__pycache__").exists())

    def test_cross_file_test_helpers_keep_glob_shadowing_and_the_case_union(self):
        with (self.package / "src/lib.rs").open("a") as output:
            output.write("#[cfg(test)] mod elaboration;\n")
        prefix = "src/elaboration/bv_syntax/lowering/"
        self.write("src/elaboration/mod.rs", "pub mod bv_syntax;\n")
        self.write("src/elaboration/bv_syntax/mod.rs", "pub mod lowering;\n")
        self.write(prefix + "mod.rs", "mod pipe;\n")
        caller = prefix + "census/survey/cost.rs"
        helper = prefix + "census.rs"
        fallback = prefix + "pipe.rs"
        self.write(fallback, r'''#[test] #[ignore] fn whole_files() {
    std::fs::write(std::env::var("COHORT_ANSWER").unwrap(), "sat").unwrap();
}
#[path = "census.rs"] mod census;
''')
        self.write(helper, r'''use super::*;
#[test] #[ignore] fn whole_files() {
    std::fs::write(std::env::var("COHORT_ANSWER").unwrap(), "sat").unwrap();
    std::fs::write(std::env::var("COHORT_DIAGNOSTICS").unwrap(), "accepted").unwrap();
}
#[path = "census/survey.rs"] mod survey;
''')
        self.write(prefix + "census/survey.rs", r'''use super::*;
#[test] #[ignore] fn whole_files() {}
#[path = "survey/cost.rs"] mod cost;
''')
        self.write(caller, r'''use super::*;
#[test] fn answer_rows_require_the_census_diagnostics() {
    let directory = std::env::temp_dir().join(format!("cohort-helper-{}", std::process::id()));
    std::fs::create_dir(&directory).unwrap();
    let answer = directory.join("answer");
    let diagnostics = directory.join("diagnostics");
    std::env::set_var("COHORT_ANSWER", &answer);
    std::env::set_var("COHORT_DIAGNOSTICS", &diagnostics);
    super::super::whole_files();
    std::env::remove_var("COHORT_ANSWER");
    std::env::remove_var("COHORT_DIAGNOSTICS");
    let answer = std::fs::read_to_string(answer);
    let diagnostics = std::fs::read_to_string(diagnostics);
    std::fs::remove_dir_all(directory).unwrap();
    assert_eq!(answer.unwrap(), "sat");
    assert_eq!(diagnostics.unwrap(), "accepted");
}
#[test] #[ignore] fn whole_files() { assert_eq!(crate::shared(), 42); }
#[test] fn uses_local_helper() { whole_files(); }
''')
        before = source.inventory(self.package)
        wrong_cohort = tuple(cohort for cohort in source.COHORTS if caller not in cohort) + ((caller, fallback),)
        with patch.object(source, "COHORTS", wrong_cohort):
            _, groups = source.discover(self.package)
            self.assertNotEqual(groups[caller], groups[helper])
            directory = self.home / "wrong-helper"
            with source.prepare(self.root, directory, groups[caller]) as prepared:
                binary = self.build_binary(prepared.package, prepared.target, prepared.environment(self.env),
                                           "wrong-helper-binary")
            self.assertFalse(directory.exists())
            result = subprocess.run([str(binary), "--exact",
                                     "elaboration::bv_syntax::lowering::pipe::census::survey::cost::answer_rows_require_the_census_diagnostics"],
                                    env=self.env, capture_output=True, text=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("NotFound", result.stdout + result.stderr)
        baseline = self.build_binary(self.package, self.home / "helper-baseline-target", self.env, "helper-baseline")
        expected = self.listing(baseline)
        ignored = self.listing(baseline, True)
        self.assertEqual(len(expected), 17)
        self.assertEqual(len(ignored), 5)
        self.execute(baseline)
        seen = set()
        skipped = set()
        for role in source.ROLES:
            directory = self.home / ("helper-part-" + role)
            with source.prepare(self.root, directory, role) as prepared:
                binary = self.build_binary(prepared.package, prepared.target, prepared.environment(self.env),
                                           "helper-" + role)
                selected = self.listing(binary)
                self.assertFalse(seen & selected)
                seen.update(selected)
                skipped.update(self.listing(binary, True))
            self.assertFalse(directory.exists())
            self.execute(binary)
        self.assertEqual(seen, expected)
        self.assertEqual(skipped, ignored)
        self.assertEqual(source.inventory(self.package), before)

    def test_runtime_digest_archives_keep_actual_fixture_checks_after_source_cleanup(self):
        digest_reader_fixtures(self)
        before = source.inventory(self.package)
        sites, groups = source.discover(self.package)
        roles = {groups[name] for name in source.DIGEST_READERS}
        for role in sorted(roles):
            directory = self.home / ("digest-part-" + role)
            archive = self.home / ("digest-" + role + ".tar.zst")
            with source.prepare(self.root, directory, role) as prepared:
                command = ["cargo", "nextest", "archive", "--locked", "--offline", "--lib",
                           "--features", "extra", "--archive-file", str(archive)]
                completed = subprocess.run(command, cwd=prepared.package,
                                           env=prepared.environment(self.env), capture_output=True, text=True)
                self.assertEqual(completed.returncode, 0, completed.stdout + completed.stderr)
            self.assertFalse(directory.exists())
            command = ["cargo", "nextest", "run", "--archive-file", str(archive), "--workspace-remap",
                       str(self.root), "-E", "test(runtime_digest_)", "--test-threads", "1"]
            completed = subprocess.run(command, cwd=self.package, env=self.env, capture_output=True, text=True)
            self.assertEqual(completed.returncode, 0, completed.stdout + completed.stderr)
        self.assertEqual(source.inventory(self.package), before)

    def test_runtime_digest_tool_path_changes_identity_and_preserves_multicall_name(self):
        digest_reader_fixtures(self)
        executable = shutil.which("sha256sum")
        identities = []
        for name in ("first", "second"):
            tools = self.home / (name + "-tools")
            tools.mkdir()
            selected = tools / "sha256sum"
            selected.symlink_to(executable)
            with patch.object(source.shutil, "which", return_value=str(selected)):
                with source.prepare(self.root, self.home / name, "a") as prepared:
                    identities.append(prepared.identity)
                    for reader in source.DIGEST_READERS:
                        self.assertIn(('Command::new(' + json.dumps(str(selected)) + ')').encode(),
                                      (prepared.package / reader).read_bytes())
                    self.assertNotEqual(selected.resolve(), selected)
        self.assertNotEqual(*identities)

    def test_missing_digest_tool_and_unsupported_reader_mapping_leave_no_output(self):
        digest_reader_fixtures(self)
        nonexecutable = self.home / "nonexecutable-sha256sum"
        nonexecutable.write_text("unavailable")
        nonexecutable.chmod(0o644)
        for selected in (None, str(self.home / "missing-sha256sum"), str(nonexecutable)):
            with self.subTest(selected=selected), patch.object(source.shutil, "which", return_value=selected):
                directory = self.home / "unavailable-tool"
                with self.assertRaisesRegex(ValueError, "sha256sum"):
                    with source.prepare(self.root, directory, "a"):
                        self.fail("missing runtime digest tool accepted")
                self.assertFalse(directory.exists())
        reader = self.package / source.DIGEST_READERS[0]
        original = reader.read_bytes()
        for data in (original.replace(source.LEGACY_DIGEST_COMMAND, b'Command::new("different")'),
                     original + b"\n" + source.LEGACY_DIGEST_COMMAND):
            reader.write_bytes(data)
            directory = self.home / "unsupported-tool"
            with self.assertRaisesRegex(ValueError, "unsupported runtime digest command"):
                with source.prepare(self.root, directory, "a"):
                    self.fail("changed runtime digest command accepted")
            self.assertFalse(directory.exists())
        reader.unlink()
        with self.assertRaisesRegex(ValueError, "unsupported runtime digest command"):
            with source.prepare(self.root, self.home / "missing-reader", "a"):
                self.fail("incomplete runtime digest mapping accepted")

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

    def test_workspace_lock_configuration_and_native_inputs_are_bound_without_mutable_state(self):
        with source.prepare(self.root, self.home / "workspace-original", "a") as prepared:
            baseline = prepared.identity
            self.assertEqual((prepared.root / "Cargo.lock").read_bytes(), (self.root / "Cargo.lock").read_bytes())
            self.assertEqual((prepared.root / source.NATIVE / "src/lib.rs").read_bytes(),
                             (self.root / source.NATIVE / "src/lib.rs").read_bytes())
        for index, name in enumerate(("Cargo.toml", "Cargo.lock", ".cargo/config.toml",
                                      "crates/native-consumer/Cargo.toml", "crates/native-consumer/src/lib.rs")):
            path = self.root / name
            original = path.read_bytes()
            path.write_bytes(original + b"\n")
            try:
                with source.prepare(self.root, self.home / f"workspace-changed-{index}", "a") as prepared:
                    self.assertNotEqual(prepared.identity, baseline, name)
            finally:
                path.write_bytes(original)
        (self.root / ".direnv").mkdir()
        (self.root / ".direnv/ignored").write_text("mutable shell state")
        with source.prepare(self.root, self.home / "workspace-ignored", "a") as prepared:
            self.assertEqual(prepared.identity, baseline)
            self.assertFalse((prepared.root / ".direnv").exists())
        manifest = self.root / "Cargo.toml"
        manifest.write_text('[workspace]\nmembers=["crates/axiom-smt","../foreign"]\nresolver="2"\n')
        output = self.home / "unsupported-workspace"
        with self.assertRaisesRegex(ValueError, "workspace membership"):
            with source.prepare(self.root, output, "a"):
                self.fail("foreign workspace member accepted")
        self.assertFalse(output.exists())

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
        with patch.object(source, "inventory", side_effect=[source.inventory(self.root, source.WORKSPACE_INPUTS), {}]):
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
            path.chmod(0o555 if path.is_dir() else 0o444)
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
        (self.root / source.NATIVE / "target").mkdir()
        (self.root / source.NATIVE / "target/do-not-copy.rs").write_text("unbalanced {")
        (self.root / "target").mkdir()
        (self.root / "target/do-not-copy.rs").write_text("unbalanced {")
        (self.root / ".direnv").mkdir()
        (self.root / ".direnv/do-not-copy").write_text("mutable shell state")
        self.write("__pycache__/do-not-copy.pyc", "bytecode")
        alias = self.package / "fixture-link"
        alias.symlink_to("data.txt")
        with source.prepare(self.root, self.home / "links", "a") as prepared:
            self.assertTrue((prepared.package / "fixture-link").is_symlink())
            self.assertEqual((prepared.package / "fixture-link").read_text(), "fixture\n")
            self.assertFalse((prepared.package / "target").exists())
            self.assertFalse((prepared.root / source.NATIVE / "target").exists())
            self.assertFalse((prepared.root / "target").exists())
            self.assertFalse((prepared.root / ".direnv").exists())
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
        (outside_root / "crates").mkdir()
        (outside_root / source.SOLVER).symlink_to(self.package, target_is_directory=True)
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
                           CARGO_MANIFEST_PATH=manifest + "/Cargo.toml",
                           CARGO_PKG_NAME="dependency", CARGO_PKG_VERSION="1.0.0")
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
