import argparse
import copy
import csv
import json
import os
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile
import unittest
from unittest.mock import patch

import build


class SubmissionTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory(dir=os.environ["TMPDIR"])
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)
        self.config = build.configuration(build.HERE / "participations.json")

    def config_path(self, config):
        path = self.root / "participations.json"
        build.write_json(path, config)
        return path

    def test_configuration_requires_all_tracks_once(self):
        for rows in (self.config["participations"][:-1],
                     self.config["participations"][:-1] + self.config["participations"][:1]):
            with self.subTest(rows=rows), self.assertRaisesRegex(ValueError, "each supported track"):
                build.configuration(self.config_path({"participations": rows}))

    def test_configuration_checks_profile_and_build_for_every_track(self):
        for index in range(5):
            for key in ("competition", "build"):
                config = copy.deepcopy(self.config)
                config["participations"][index][key] = "wrong"
                with self.subTest(index=index, key=key), self.assertRaisesRegex(ValueError, "wrong competition"):
                    build.configuration(self.config_path(config))

    def test_configuration_requires_nonempty_sorted_unique_logics(self):
        for logics in ([], ["QF_UF", "QF_UF"], ["QF_UF", "QF_BV"]):
            config = copy.deepcopy(self.config)
            config["participations"][0]["logics"] = logics
            with self.subTest(logics=logics), self.assertRaisesRegex(ValueError, "sorted and unique"):
                build.configuration(self.config_path(config))

    def test_participations_belong_to_official_track_divisions(self):
        divisions = json.loads((build.HERE.parent / "bench/smtcomp_2026_divisions.json").read_text())
        for row in self.config["participations"]:
            official = set().union(*map(set, divisions[row["track"]].values()))
            self.assertLessEqual(set(row["logics"]), official)
        with (build.HERE / "participations-evidence.tsv").open() as stream:
            entered = {(row["track"], row["logic"]) for row in csv.DictReader(stream, delimiter="\t")
                       if row["entered"] == "yes"}
        self.assertEqual({(row["track"], logic) for row in self.config["participations"]
                          for logic in row["logics"]}, entered)
        self.assertTrue(self.config["provisional"])

    def test_launchers_forward_build_track_and_arguments_with_spaces(self):
        root = self.root / "directory with spaces"
        (root / "lib").mkdir(parents=True)
        loader = root / "lib" / build.LOADER
        loader.write_text('#!/bin/sh\nprintf "%s\\n" "$@"\n')
        loader.chmod(0o755)
        for row in self.config["participations"]:
            path = root / ("run-" + row["competition"])
            path.write_text(build.launcher(row["competition"], row["build"]))
            path.chmod(0o755)
            result = subprocess.run([str(path), "/input with spaces.smt2"], check=True, text=True, capture_output=True)
            self.assertEqual(result.stdout.splitlines(), ["--inhibit-cache", "--inhibit-rpath", "",
                             "--library-path", str(root / "lib"),
                             str(root / "bin" / ("axiom-smt-" + row["build"])),
                             "--competition=" + row["competition"], "/input with spaces.smt2"])

    def test_solver_json_uses_root_parallel_command_and_pinned_archive(self):
        result = build.solver_json(self.config, "a" * 64)
        self.assertEqual(result["archive"]["h"], {"sha256": "a" * 64})
        self.assertEqual(result["command"]["binary"], "axiom-smt/run-parallel")
        for row, participation in zip(self.config["participations"], result["participations"]):
            self.assertEqual(participation["tracks"], [row["track"]])
            self.assertEqual(participation["logics"], row["logics"])
            if row["track"] == "Parallel":
                self.assertNotIn("command", participation)
            else:
                self.assertEqual(participation["command"]["binary"], "axiom-smt/run-" + row["competition"])
        self.assertFalse(result["final"])
        self.assertNotIn(chr(64), json.dumps(result))
        self.assertEqual(result["contacts"][0]["email"], "DEVELOPER_CONTACT_PLACEHOLDER")

    def ldd(self, text):
        return patch.object(build, "run", return_value=subprocess.CompletedProcess([], 0, stdout=text))

    def test_dependencies_resolve_library_and_loader(self):
        library = self.root / "libc.so.6"
        library.write_bytes(b"library")
        loader = self.root / build.LOADER
        loader.write_bytes(b"loader")
        with self.ldd(f"libc.so.6 => {library} (0x123)\n{loader} (0x456)\nlinux-vdso.so.1 (0x789)\n"):
            self.assertEqual(build.dependencies(self.root / "solver"), {"libc.so.6": library, build.LOADER: loader})

    def test_dependencies_reject_unresolved_library(self):
        with self.ldd("libc.so.6 => not found\n"), self.assertRaisesRegex(ValueError, "unresolved"):
            build.dependencies(self.root / "solver")

    def test_dependencies_accept_absolute_loader_alias(self):
        loader = self.root / build.LOADER
        loader.write_bytes(b"loader")
        with self.ldd(f"{loader} => {loader} (0x123)\n"):
            self.assertEqual(build.dependencies(self.root / "solver"), {build.LOADER: loader})

    def test_dependencies_reject_missing_loader(self):
        with self.ldd("linux-vdso.so.1 (0x123)\n"), self.assertRaisesRegex(ValueError, "dynamic loader"):
            build.dependencies(self.root / "solver")

    def test_dependencies_reject_non_basename(self):
        library = self.root / "libc.so.6"
        library.write_bytes(b"library")
        with self.ldd(f"/absolute/libc.so.6 => {library} (0x123)\n"), self.assertRaisesRegex(ValueError, "basename"):
            build.dependencies(self.root / "solver")

    def test_bundle_rejects_name_collision(self):
        first, second = self.root / "first", self.root / "second"
        first.write_bytes(b"first")
        second.write_bytes(b"second")
        with patch.object(build, "dependencies", side_effect=[{"libc.so.6": first}, {"libc.so.6": second}]), \
                self.assertRaisesRegex(ValueError, "conflicting"):
            build.bundle_libraries([first, second], self.root / "lib")

    def test_bundle_copies_shared_library_once_and_checks_transitive_closure(self):
        library = self.root / "library"
        library.write_bytes(b"library")
        for needed, success in (("libc.so.6", True), ("libmissing.so", False)):
            destination = self.root / needed
            with patch.object(build, "dependencies", return_value={"libc.so.6": library}), \
                    self.ldd(f"(NEEDED) Shared library: [{needed}]\n"):
                if success:
                    result = build.bundle_libraries([library, library], destination)
                    self.assertEqual(result["libc.so.6"]["sha256"], build.digest(library))
                    self.assertEqual((destination / "libc.so.6").read_bytes(), b"library")
                else:
                    with self.assertRaisesRegex(ValueError, "transitive"):
                        build.bundle_libraries([library], destination)

    def test_archive_is_deterministic_and_keeps_executable_permissions(self):
        root = self.root / "axiom-smt"
        root.mkdir()
        executable = root / "run"
        executable.write_text("executable\n")
        executable.chmod(0o755)
        first, second = self.root / "first.tar.gz", self.root / "second.tar.gz"
        build.write_archive(root, first)
        os.utime(executable, (12345, 12345))
        build.write_archive(root, second)
        self.assertEqual(first.read_bytes(), second.read_bytes())
        with tarfile.open(first) as archive:
            member = archive.getmember("axiom-smt/run")
            self.assertEqual((member.mode, member.uid, member.gid, member.mtime), (0o755, 0, 0, 0))

    def test_package_pins_members_archive_and_solver_json(self):
        binary = self.root / "solver"
        binary.write_bytes(b"solver")
        output = self.root / "output"
        def bundle(_, destination):
            destination.mkdir()
            return {}
        with patch.object(build, "bundle_libraries", side_effect=bundle):
            build.package({"default": binary, "certify": binary}, self.config, output, {"commit": "123456789"})
        archive = output / "axiom-smt.tar.gz"
        metadata = json.loads((output / "axiom-smt.json").read_text())
        self.assertEqual(metadata["archive"]["h"]["sha256"], build.digest(archive))
        with tarfile.open(archive) as extracted:
            hashes = json.load(extracted.extractfile("axiom-smt/hashes.json"))
            for name, expected in hashes.items():
                payload = extracted.extractfile("axiom-smt/" + name).read()
                self.assertEqual(build.hashlib.sha256(payload).hexdigest(), expected)

    def test_failed_package_leaves_no_published_output(self):
        binary = self.root / "solver"
        binary.write_bytes(b"solver")
        output = self.root / "output"
        with patch.object(build, "bundle_libraries", side_effect=ValueError("missing")), \
                self.assertRaisesRegex(ValueError, "missing"):
            build.package({"default": binary, "certify": binary}, self.config, output, {})
        self.assertFalse(output.exists())

    def test_existing_output_is_untouched(self):
        output = self.root / "output"
        output.mkdir()
        marker = output / "retained"
        marker.write_text("retained")
        with self.assertRaises(FileExistsError):
            build.package({}, self.config, output, {})
        with self.assertRaisesRegex(ValueError, "already exists"):
            build.build(build.HERE.parent.parent, self.root / "target", output, "123456789", "16")
        self.assertEqual(marker.read_text(), "retained")

    def test_paths_must_be_absolute(self):
        self.assertEqual(build.absolute_path(str(self.root)), self.root)
        with self.assertRaises(argparse.ArgumentTypeError):
            build.absolute_path("relative")

    def test_build_uses_offline_default_and_certify_and_records_payload_hashes(self):
        source = self.root / "source"
        (source / "tools/submission").mkdir(parents=True)
        (source / "crates/axiom-smt/src").mkdir(parents=True)
        (source / "crates/axiom-smt/src/main.rs").write_text("fn main() {}\n")
        (source / "crates/axiom-smt/Cargo.toml").write_text("solver manifest\n")
        (source / "Cargo.toml").write_text("manifest\n")
        (source / "Cargo.lock").write_text("lock\n")
        for name, content in build.submission_documents(build.HERE.parent.parent).items():
            (source / "tools/submission" / name).write_bytes(content)
        (source / "Cargo.lock").write_bytes((build.HERE.parent.parent / "Cargo.lock").read_bytes())
        build.write_json(source / "tools/submission/participations.json", self.config)
        target = self.root / "target"
        (target / "release").mkdir(parents=True)
        commands = []
        def run(command, **kwargs):
            commands.append(command)
            if "cargo" in command and "build" in command:
                self.assertEqual(kwargs["cwd"], source)
                self.assertEqual(kwargs["env"]["CARGO_TARGET_DIR"], str(target))
                payload = b"certify" if "--features" in command else b"default"
                (target / "release/axiom-smt").write_bytes(payload)
            return subprocess.CompletedProcess(command, 0, stdout="tool version\n")
        def bundle(_, destination):
            destination.mkdir()
            return {}
        output = self.root / "output"
        with patch.object(build, "run", side_effect=run), patch.object(build, "bundle_libraries", side_effect=bundle):
            build.build(source, target, output, "123456789", "16-19,48-51")
        self.assertEqual(commands[:2], [
            ["taskset", "-c", "16-19,48-51", "cargo", "build", "--package", "axiom-smt", "--release", "--no-default-features",
             "--bin", "axiom-smt", "--offline", "--locked"],
            ["taskset", "-c", "16-19,48-51", "cargo", "build", "--package", "axiom-smt", "--release", "--no-default-features",
             "--features", "certify", "--bin", "axiom-smt", "--offline", "--locked"]])
        with tarfile.open(output / "axiom-smt.tar.gz") as archive:
            receipt = json.load(archive.extractfile("axiom-smt/build-receipt.json"))
            self.assertEqual(receipt["commit"], "123456789")
            self.assertEqual(set(receipt["source_sha256"]), {
                "Cargo.toml", "Cargo.lock", "crates/axiom-smt/Cargo.toml", "crates/axiom-smt/src/main.rs"})
            for variant in ("default", "certify"):
                payload = archive.extractfile("axiom-smt/bin/axiom-smt-" + variant).read()
                self.assertEqual(payload, variant.encode())
                self.assertEqual(receipt["binaries"][variant], build.hashlib.sha256(payload).hexdigest())

    def test_cli_rejects_invalid_revision_before_build(self):
        result = subprocess.run([sys.executable, str(build.HERE / "build.py"),
                                 "--source-dir", str(self.root), "--target-dir", str(self.root / "target"),
                                 "--output", str(self.root / "output"), "--cores", "16", "--commit", "invalid"],
                                capture_output=True, text=True)
        self.assertEqual(result.returncode, 2)
        self.assertIn("hexadecimal revision", result.stderr)
        self.assertFalse((self.root / "output").exists())


if __name__ == "__main__":
    unittest.main()
