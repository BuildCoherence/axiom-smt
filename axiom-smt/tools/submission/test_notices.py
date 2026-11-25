import copy
import hashlib
import io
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
import notices


class NoticeTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory(dir=os.environ["TMPDIR"])
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.source = self.root / "source"
        self.source.mkdir()
        self.origin = "registry+https://github.com/rust-lang/crates.io-index"
        self.cache = self.root / "registry/cache/index/example-1.0.0.crate"
        self.cache.parent.mkdir(parents=True)
        manifest = self.root / "registry/src/index/example-1.0.0/Cargo.toml"
        self.metadata = {"packages": [{"name": "example", "version": "1.0.0",
                                     "source": self.origin, "manifest_path": str(manifest)},
                                    {"name": "root", "version": "1.0.0", "source": None}]}
        self.write_crate()

    def write_crate(self, license_expression="MIT", include_notice=True, crate_name="example"):
        buffer = io.BytesIO()
        manifest = f'[package]\nname = "{crate_name}"\nversion = "1.0.0"\n'
        if license_expression:
            manifest += f'license = "{license_expression}"\n'
        files = {"Cargo.toml": manifest.encode()}
        if include_notice:
            files["LICENSE-MIT"] = b"Synthetic license notice.\n"
            files["COPYING"] = b"Second synthetic license notice.\n"
        with tarfile.open(fileobj=buffer, mode="w:gz") as archive:
            for name, payload in files.items():
                member = tarfile.TarInfo("example-1.0.0/" + name)
                member.size = len(payload)
                archive.addfile(member, io.BytesIO(payload))
        self.cache.write_bytes(buffer.getvalue())
        self.lock = ('version = 4\n[[package]]\nname = "example"\nversion = "1.0.0"\n'
                     f'source = "{self.origin}"\nchecksum = "{build.digest(self.cache)}"\n')
        (self.source / "Cargo.lock").write_text(self.lock)

    def test_inventory_matches_locked_checksum_and_omits_author_metadata(self):
        self.metadata["packages"][0]["authors"] = ["EXCLUDED_AUTHOR_METADATA"]
        result = notices.inventory(self.source, self.metadata)
        self.assertIn(notices.LOCK_PREFIX + build.digest(self.source / "Cargo.lock"), result)
        self.assertIn("Third-party crates: 1\n", result)
        self.assertIn("Crate: example 1.0.0\nLicense: MIT\n", result)
        self.assertIn("Upstream notice: LICENSE-MIT SHA256 " + hashlib.sha256(b"Synthetic license notice.\n").hexdigest(), result)
        self.assertNotIn("EXCLUDED_AUTHOR_METADATA", result)
        self.assertEqual(result, notices.inventory(self.source, self.metadata))

    def test_inventory_rejects_missing_or_extra_metadata_package(self):
        for packages in ([], [*self.metadata["packages"], {"name": "extra", "version": "1", "source": self.origin}]):
            with self.subTest(packages=packages), self.assertRaisesRegex(ValueError, "complete locked"):
                notices.inventory(self.source, {"packages": packages})

    def test_inventory_preserves_every_upstream_notice_verbatim(self):
        result = notices.inventory(self.source, self.metadata)
        with tarfile.open(self.cache, mode="r:gz") as archive:
            for filename in ("LICENSE-MIT", "COPYING"):
                payload = archive.extractfile("example-1.0.0/" + filename).read().decode("utf-8")
                self.assertIn("----- BEGIN UPSTREAM NOTICE -----\n" + payload +
                              "\n----- END UPSTREAM NOTICE -----", result)

    def test_inventory_includes_target_specific_packages_without_filtering(self):
        self.metadata["packages"][0]["targets"] = [{"kind": ["custom-build"], "required-features": ["other-platform"]}]
        self.assertIn("Crate: example 1.0.0", notices.inventory(self.source, self.metadata))

    def test_inventory_rejects_unsupported_registry(self):
        origin = "registry+https://example.invalid/index"
        (self.source / "Cargo.lock").write_text(self.lock.replace(self.origin, origin))
        metadata = copy.deepcopy(self.metadata)
        metadata["packages"][0]["source"] = origin
        with self.assertRaisesRegex(ValueError, "only crates.io"):
            notices.inventory(self.source, metadata)

    def test_inventory_rejects_changed_cached_archive(self):
        self.cache.write_bytes(self.cache.read_bytes() + b"changed")
        with self.assertRaisesRegex(ValueError, "Cargo.lock checksum"):
            notices.inventory(self.source, self.metadata)

    def test_inventory_requires_upstream_identity_and_license(self):
        for kwargs in ({"license_expression": None}, {"crate_name": "wrong"}):
            self.write_crate(**kwargs)
            with self.subTest(kwargs=kwargs), self.assertRaisesRegex(ValueError, "identity or license"):
                notices.inventory(self.source, self.metadata)

    def test_inventory_requires_license_files(self):
        self.write_crate(include_notice=False)
        with self.assertRaisesRegex(ValueError, "no top-level license"):
            notices.inventory(self.source, self.metadata)

    def test_inventory_only_hashes_top_level_regular_notice_files(self):
        buffer = io.BytesIO()
        with tarfile.open(self.cache, mode="r:gz") as original, \
                tarfile.open(fileobj=buffer, mode="w:gz") as archive:
            for member in original.getmembers():
                archive.addfile(member, original.extractfile(member))
            for name in ("other-1.0.0/LICENSE-FOREIGN", "example-1.0.0/nested/LICENSE-NESTED"):
                member = tarfile.TarInfo(name)
                member.size = 7
                archive.addfile(member, io.BytesIO(b"ignored"))
            directory = tarfile.TarInfo("example-1.0.0/LICENSE-DIRECTORY")
            directory.type = tarfile.DIRTYPE
            archive.addfile(directory)
        self.cache.write_bytes(buffer.getvalue())
        (self.source / "Cargo.lock").write_text(
            self.lock.replace(self.lock.split('checksum = "')[1].split('"')[0], build.digest(self.cache)))
        result = notices.inventory(self.source, self.metadata)
        self.assertIn("Upstream notice: LICENSE-MIT", result)
        self.assertNotIn("LICENSE-FOREIGN", result)
        self.assertNotIn("LICENSE-NESTED", result)
        self.assertNotIn("LICENSE-DIRECTORY", result)

    def documents(self):
        directory = self.source / "tools/submission"
        directory.mkdir(parents=True)
        payloads = {"LICENSE": b"DEVELOPER DISTRIBUTION TERMS PLACEHOLDER\n",
                    "system-description.md": b"Description source\n",
                    "system-description.pdf": b"%PDF-1.7\nSynthetic PDF fixture\n",
                    "THIRD-PARTY-NOTICES.txt": notices.inventory(self.source, self.metadata).encode()}
        for name, payload in payloads.items():
            (directory / name).write_bytes(payload)
        return directory, payloads

    def test_documents_require_current_lock_and_nonempty_source(self):
        directory, payloads = self.documents()
        self.assertEqual(build.submission_documents(self.source), payloads)
        (self.source / "Cargo.lock").write_text(self.lock + "\n")
        with self.assertRaisesRegex(ValueError, "do not match Cargo.lock"):
            build.submission_documents(self.source)
        (self.source / "Cargo.lock").write_text(self.lock)
        (directory / "system-description.md").write_bytes(b" \n")
        with self.assertRaisesRegex(ValueError, "nonempty"):
            build.submission_documents(self.source)

    def test_documents_reject_missing_pdf_and_invalid_pdf(self):
        directory, _ = self.documents()
        (directory / "system-description.pdf").write_bytes(b"not a PDF")
        with self.assertRaisesRegex(ValueError, "must be a PDF"):
            build.submission_documents(self.source)
        (directory / "system-description.pdf").unlink()
        with self.assertRaises(FileNotFoundError):
            build.submission_documents(self.source)

    def test_package_archives_every_document_and_hashes_it(self):
        _, payloads = self.documents()
        config = build.configuration(build.HERE / "participations.json")
        binary = self.root / "binary"
        binary.write_bytes(b"binary")
        output = self.root / "package"
        def bundle(_, destination):
            destination.mkdir()
            return {}
        with patch.object(build, "bundle_libraries", side_effect=bundle):
            build.package({"default": binary, "certify": binary}, config, output, {}, payloads)
        with tarfile.open(output / "axiom-smt.tar.gz") as archive:
            hashes = json.load(archive.extractfile("axiom-smt/hashes.json"))
            for name, payload in payloads.items():
                self.assertEqual(archive.extractfile("axiom-smt/" + name).read(), payload)
                self.assertEqual(hashes[name], hashlib.sha256(payload).hexdigest())

    def test_missing_documents_leave_no_published_output(self):
        output = self.root / "package"
        with patch.object(build, "submission_documents", side_effect=FileNotFoundError("missing")), \
                self.assertRaises(FileNotFoundError):
            build.package({}, {}, output, {})
        self.assertFalse(output.exists())

    def test_cli_rejects_relative_paths_without_writing_output(self):
        for source, output in (("relative", str(self.root / "notices")), (str(self.source), "relative")):
            result = subprocess.run([sys.executable, str(build.HERE / "notices.py"),
                                     "--source-dir", source, "--output", output],
                                    capture_output=True, text=True)
            self.assertEqual(result.returncode, 2)
            self.assertIn("paths must be absolute", result.stderr)
            self.assertFalse((self.root / "notices").exists())


if __name__ == "__main__":
    unittest.main()
