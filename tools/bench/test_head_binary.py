import concurrent.futures
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile
import unittest
from unittest.mock import patch

import head_binary as cache
import rustc_repro


class HeadBinaryTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory(dir=os.environ.get("TMPDIR"))
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name) / "checkout"
        for name in (*cache.INPUTS, *cache.OPTIONAL_INPUTS, "crates/axiom-smt/src/main.rs",
                     "crates/native-consumer/src/main.rs"):
            path = self.root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(name + "\n")
        (self.root / 'Cargo.toml').write_text(
            '[workspace]\nmembers=["crates/axiom-smt", "crates/native-consumer"]\nresolver="2"\n')
        self.cache = Path(self.temporary.name) / "cache"
        self.binary = Path(self.temporary.name) / "binary"
        self.binary.write_bytes(b"release binary")
        runner = patch.object(cache, "RUN", self.root.parent / "run")
        runner.start()
        self.addCleanup(runner.stop)

    def key(self):
        return cache.source_key(cache.source_inputs(self.root), "certify")

    def test_environment_paths_require_named_absolute_values(self):
        with patch.dict(os.environ, {}, clear=True):
            self.assertIsNone(cache.environment_path("RUN", optional=True))
            with self.assertRaisesRegex(SystemExit, "AXIOM_BENCH_RUN"):
                cache.environment_path("RUN")
        with patch.dict(os.environ, AXIOM_BENCH_RUN="relative/run"):
            with self.assertRaisesRegex(SystemExit, "absolute"):
                cache.environment_path("RUN")
        with patch.dict(os.environ, AXIOM_BENCH_RUN=str(self.binary)):
            self.assertEqual(cache.environment_path("RUN"), self.binary)

    def test_document_change_keeps_key(self):
        before = self.key()
        (self.root / "crates/axiom-smt/README.md").write_text("updated documentation")
        self.assertEqual(before, self.key())

    def test_source_change_changes_key(self):
        before = self.key()
        (self.root / "crates/axiom-smt/src/main.rs").write_text("fn main() {}")
        self.assertNotEqual(before, self.key())

    def test_every_build_input_changes_key(self):
        for name in (*cache.INPUTS, *cache.OPTIONAL_INPUTS):
            with self.subTest(name=name):
                before = self.key()
                path = self.root / name
                path.write_bytes(path.read_bytes() + b"changed")
                self.assertNotEqual(before, self.key())

    def test_modes_and_file_boundaries_are_distinct(self):
        inputs = cache.source_inputs(self.root)
        self.assertNotEqual(cache.source_key(inputs, "default"),
                            cache.source_key(inputs, "certify"))
        self.assertNotEqual(cache.source_key({"a": b"bc"}, "certify"),
                            cache.source_key({"ab": b"c"}, "certify"))
        with self.assertRaises(ValueError):
            cache.source_key(inputs, "proofs")

    def test_missing_and_symlinked_inputs_are_refused(self):
        path = self.root / "flake.lock"
        path.unlink()
        with self.assertRaisesRegex(ValueError, "incomplete"):
            cache.source_inputs(self.root)
        path.symlink_to(self.binary)
        with self.assertRaisesRegex(ValueError, "symlink"):
            cache.source_inputs(self.root)

    def test_tree_location_does_not_enter_key(self):
        import shutil
        relocated = self.root.parent / "other root"
        shutil.copytree(self.root, relocated)
        self.assertEqual(self.key(), cache.source_key(cache.source_inputs(relocated), "certify"))

    def test_commit_archive_has_same_inputs_as_tree(self):
        stream = io.BytesIO()
        with tarfile.open(fileobj=stream, mode="w") as archive:
            for path in self.root.rglob("*"):
                if path.is_file():
                    archive.add(path, arcname=path.relative_to(self.root))
            info = tarfile.TarInfo("axiom-smt/README.md")
            info.size = 3
            archive.addfile(info, io.BytesIO(b"doc"))
        entries = b'\0'.join(path.name.encode() for path in self.root.iterdir()) + b'\0'
        results = [subprocess.CompletedProcess([], 0, "a" * 40 + "\n"),
                   subprocess.CompletedProcess([], 0, entries),
                   subprocess.CompletedProcess([], 0, stream.getvalue())]
        with patch.object(cache.subprocess, "run", side_effect=results):
            self.assertEqual(cache.source_inputs(self.root, "HEAD"), cache.source_inputs(self.root))

    def test_actual_commit_reads_each_layout_and_refuses_symlinked_input_parents(self):
        root = self.root.parent / 'history'
        root.mkdir()
        for name in (*cache.LEGACY_INPUTS, 'axiom-smt/src/main.rs'):
            path = root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(name)
        env = dict(os.environ, GIT_CONFIG_NOSYSTEM='1', GIT_CONFIG_GLOBAL=os.devnull)
        for role in ('AUTHOR', 'COMMITTER'):
            env['GIT_' + role + '_NAME'] = 'Synthetic'
            env['GIT_' + role + '_EMAIL'] = 'synthetic' + '@example.org'
        def git(*args):
            subprocess.run(['git', '-C', str(root), *args], env=env, check=True, capture_output=True)
        git('init', '-q', '-b', 'main')
        git('add', '.')
        git('commit', '-qm', 'old layout')
        legacy = cache.source_inputs(root)
        self.assertEqual(cache.source_inputs(root, 'HEAD'), legacy)
        shutil.rmtree(root / 'axiom-smt')
        shutil.copytree(self.root, root, dirs_exist_ok=True)
        git('add', '--all')
        git('commit', '-qm', 'workspace')
        self.assertEqual(cache.source_inputs(root, 'HEAD^'), legacy)
        self.assertEqual(cache.source_inputs(root, 'HEAD'), cache.source_inputs(root))
        shutil.rmtree(root / '.cargo')
        (root / '.cargo').symlink_to('missing')
        git('add', '--all')
        git('commit', '-qm', 'unsafe configuration')
        with self.assertRaisesRegex(ValueError, 'regular directory'):
            cache.source_inputs(root, 'HEAD')
        with self.assertRaisesRegex(ValueError, 'symlink'):
            cache.source_inputs(root)

    def test_publish_is_idempotent_and_refuses_different_bytes(self):
        inputs = cache.source_inputs(self.root)
        path = cache.publish(self.cache, inputs, "certify", self.binary)
        self.assertEqual(path.read_bytes(), self.binary.read_bytes())
        self.assertEqual(cache.publish(self.cache, inputs, "certify", self.binary), path)
        self.binary.write_bytes(b"different release")
        with self.assertRaisesRegex(ValueError, "different binary"):
            cache.publish(self.cache, inputs, "certify", self.binary)

    def test_cached_bytes_are_verified(self):
        inputs = cache.source_inputs(self.root)
        path = cache.publish(self.cache, inputs, "default", self.binary)
        path.write_bytes(b"changed")
        with self.assertRaisesRegex(ValueError, "does not match"):
            cache.publish(self.cache, inputs, "default", self.binary)

    def test_parallel_builds_run_once_under_lock(self):
        inputs = cache.source_inputs(self.root)

        def compiler(command, **kwargs):
            self.assertIn(str(cache.RUN), command)
            self.assertIn("--offline", command)
            output = Path(kwargs["env"]["CARGO_TARGET_DIR"]) / "release/axiom-smt"
            output.parent.mkdir(parents=True)
            output.write_bytes(self.binary.read_bytes())

        with patch.object(cache.subprocess, "run", side_effect=compiler) as run:
            with concurrent.futures.ThreadPoolExecutor(2) as pool:
                paths = list(pool.map(lambda _: cache.build(
                    self.cache, inputs, "certify", "20,52", 60, 16000000), range(2)))
        self.assertEqual(run.call_count, 1)
        self.assertEqual(paths[0], paths[1])
        self.assertEqual(paths[0].read_bytes(), self.binary.read_bytes())

    def test_build_error_does_not_publish(self):
        inputs = cache.source_inputs(self.root)
        with patch.object(cache.subprocess, "run", side_effect=subprocess.CalledProcessError(1, [])):
            with self.assertRaises(subprocess.CalledProcessError):
                cache.build(self.cache, inputs, "default", "20,52", 60, 16000000)
        self.assertFalse(cache.binary_path(self.cache, cache.source_key(inputs, "default")).exists())

    def test_wrapper_preserves_arguments_and_normalizes_paths(self):
        compiler = self.root.parent / "compiler with spaces"
        compiler.write_text(f"#!{sys.executable}\nimport json,sys\nprint(json.dumps(sys.argv[1:]))\n")
        compiler.chmod(0o755)
        args = ["--crate-name", "test", "-C", "link-arg=-Wl,-T,/root with spaces/hot-text.ld"]
        result = subprocess.run([sys.executable, rustc_repro.__file__, str(compiler), *args],
                                check=True, capture_output=True, text=True,
                                env=dict(os.environ, AXIOM_SMT_WORKSPACE_ROOT=str(self.root)))
        output = json.loads(result.stdout)
        self.assertEqual(output[:len(args)], args)
        self.assertTrue(all(flag.startswith("--remap-path-prefix=") for flag in output[len(args):]))
        self.assertTrue(any(flag.endswith("=/cargo-home") for flag in output))
        self.assertTrue(any(flag.endswith("=/axiom") for flag in output))

    def test_registry_inside_tree_has_last_mapping(self):
        flags = rustc_repro.remap_flags(self.root, self.root / "target/cargo-home", {})
        self.assertTrue(flags[-1].endswith("=/cargo-home"))

    def test_registry_and_vendor_dependency_paths_map_to_the_same_source_name(self):
        destinations = []
        for manifest in (self.root.parent / 'cargo/registry/src/index/toy-1.2.3',
                         self.root.parent / 'cargo-vendor-dir/toy-1.2.3',
                         self.root / 'cargo/registry/src/index/toy-1.2.3',
                         self.root / 'vendor/toy-1.2.3'):
            env = {'CARGO_MANIFEST_DIR': str(manifest), 'CARGO_PKG_NAME': 'toy', 'CARGO_PKG_VERSION': '1.2.3'}
            flags = rustc_repro.remap_flags(self.root, self.root.parent / 'cargo', env)
            destinations.append(flags[-1].split('=', 2)[-1])
        self.assertEqual(destinations, ['/cargo-home/registry/src/toy-1.2.3'] * 4)
        for member in ('axiom-smt', 'native-consumer'):
            flags = rustc_repro.remap_flags(self.root, self.root.parent / 'cargo', {
                'CARGO_MANIFEST_DIR': str(self.root / 'crates' / member)})
            self.assertFalse(any('registry/src/' in flag for flag in flags))

    def test_actual_nested_registry_and_vendor_builds_have_identical_bytes(self):
        binaries = []
        for directory in ('cargo/registry/src/index/toy-1.2.3', 'vendor/toy-1.2.3'):
            manifest = self.root / directory
            (manifest / 'src').mkdir(parents=True)
            source = manifest / 'src/main.rs'
            source.write_text('fn main() { println!("{}", file!()); }\n')
            output = manifest / 'program'
            env = dict(os.environ, AXIOM_SMT_WORKSPACE_ROOT=str(self.root),
                       CARGO_HOME=str(self.root / 'cargo'), CARGO_MANIFEST_DIR=str(manifest),
                       CARGO_PKG_NAME='toy', CARGO_PKG_VERSION='1.2.3')
            subprocess.run([sys.executable, rustc_repro.__file__, 'rustc', '--crate-name', 'toy',
                            str(source), '-C', 'opt-level=1', '-o', str(output)],
                           env=env, check=True, capture_output=True)
            self.assertEqual(subprocess.check_output([str(output)], text=True).strip(),
                             '/cargo-home/registry/src/toy-1.2.3/src/main.rs')
            binaries.append(output.read_bytes())
        self.assertEqual(*binaries)

    def test_legacy_inputs_keep_their_recipe_and_build_directory(self):
        legacy = {}
        for name in (*cache.LEGACY_INPUTS, 'axiom-smt/src/main.rs'):
            path = self.root.parent / 'legacy' / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(name)
            legacy[name] = name.encode()
        self.assertEqual(cache.source_inputs(self.root.parent / 'legacy'), legacy)
        def compiler(command, **kwargs):
            self.assertNotIn('--package', command)
            self.assertTrue(any(value.endswith('/checkout/axiom-smt') for value in command))
            output = Path(kwargs['env']['CARGO_TARGET_DIR']) / 'release/axiom-smt'
            output.parent.mkdir(parents=True)
            output.write_bytes(self.binary.read_bytes())
        with patch.object(cache.subprocess, 'run', side_effect=compiler):
            result = cache.build(self.cache, legacy, 'certify', '20,52', 60, 16000000)
        self.assertEqual(result.read_bytes(), self.binary.read_bytes())


if __name__ == "__main__":
    unittest.main()
