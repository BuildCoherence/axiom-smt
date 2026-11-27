import copy
import json
from pathlib import Path
import shutil
import tempfile
import unittest
from unittest.mock import patch

import licenses


REAL_REPO = Path(licenses.__file__).resolve().parents[2]


class LicenseTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory(prefix="license-test-")
        self.addCleanup(self.temporary.cleanup)
        self.repo = Path(self.temporary.name)
        for name in ("LICENSE", "LICENSES/LGPL-3.0-or-later.txt", "tools/submission/LICENSE"):
            path = self.repo / name
            path.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(REAL_REPO / name, path)
        self.manifests = ("crates/axiom-smt/Cargo.toml", "crates/native-consumer/Cargo.toml")
        for name in self.manifests:
            path = self.repo / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text('[package]\nname = "fixture"\nlicense = "GPL-3.0-only"\npublish = false\n')
        (self.repo / "README.md").write_text(licenses.README_LICENSE)
        self.benchmark = "crates/axiom-smt/tests/fixtures/example.smt2"
        path = self.repo / self.benchmark
        path.parent.mkdir(parents=True)
        path.write_text('(set-info :source |Fixture author|)\n(set-info :license "CC-BY-4.0")\n(check-sat)\n')
        self.files = [self.benchmark]
        self.rows = [{"path": self.benchmark, "source": "fixture", "origin": "Fixture benchmark", "modified": True}]
        self.inventory()
        self.notices = b"Fixture dependency notices\n"
        (self.repo / licenses.SUBMISSION / "THIRD-PARTY-NOTICES.txt").write_bytes(self.notices)
        self.notice()
        self.renderer = patch.object(licenses, "render_third_party", return_value=self.notices)
        self.renderer.start()
        self.addCleanup(self.renderer.stop)

    def inventory(self):
        path = self.repo / licenses.INVENTORY
        path.parent.mkdir(parents=True, exist_ok=True)
        lines = ['schema = "axiom-smt-derived-fixtures/1"', '', '[[source]]', 'id = "fixture"',
                 'license = "CC-BY-4.0"', 'attribution = "Fixture author"', 'url = "https://example.org/fixture"', '']
        for row in sorted(self.rows, key=lambda item: item["path"]):
            lines.append('[[file]]')
            lines += [f'{key} = {str(value).lower() if type(value) is bool else json.dumps(value)}'
                      for key, value in row.items()]
            lines.append('')
        path.write_text('\n'.join(lines))

    def notice(self):
        (self.repo / "NOTICE").write_text(licenses.render_notice(self.repo, self.files))

    def test_license_set_passes(self):
        self.assertEqual(licenses.check(self.repo, self.files), {"benchmarks": 1, "attributed_files": 1})

    def test_noncommercial_benchmark_is_rejected(self):
        path = self.repo / "crates/axiom-smt/tests/fixtures/noncommercial.smt2"
        path.write_text('(set-info :license "https://creativecommons.org/licenses/by-nc/4.0/")\n')
        self.files.append(path.relative_to(self.repo).as_posix())
        with self.assertRaisesRegex(ValueError, "disallowed SMT-LIB license"):
            licenses.check(self.repo, self.files)

    def test_cc0_and_cc_by_uris_are_accepted(self):
        path = self.repo / self.benchmark
        for value in ("https://creativecommons.org/licenses/by/4.0/", "CC0-1.0",
                      "https://creativecommons.org/publicdomain/zero/1.0/"):
            path.write_text(f'(set-info :source |Fixture|)\n(set-info :license "{value}")\n')
            with self.subTest(value=value):
                self.assertEqual(licenses.check(self.repo, self.files)["benchmarks"], 1)

    def test_comments_and_strings_do_not_plant_metadata(self):
        path = self.repo / self.benchmark
        path.write_text('; (set-info :license "CC-BY-NC-4.0")\n'
                        '(echo "(set-info :license ""CC-BY-NC-4.0"")")\n'
                        '(set-info\n :source\n |Fixture|)\n(set-info :license "CC-BY-4.0")\n')
        self.assertEqual(licenses.check(self.repo, self.files)["benchmarks"], 1)

    def test_malformed_license_fails_closed(self):
        (self.repo / self.benchmark).write_text('(set-info :license "CC-BY-4.0" extra)\n')
        with self.assertRaisesRegex(ValueError, "malformed SMT-LIB"):
            licenses.check(self.repo, self.files)

    def test_other_cargo_license_and_publication_are_rejected(self):
        for name in self.manifests:
            path = self.repo / name
            original = path.read_text()
            for changed in (original.replace("GPL-3.0-only", "GPL-3.0-or-later"),
                            original.replace("publish = false", "publish = true")):
                try:
                    path.write_text(changed)
                    with self.subTest(name=name, changed=changed), self.assertRaisesRegex(ValueError, "Cargo license"):
                        licenses.check(self.repo, self.files)
                finally:
                    path.write_text(original)

    def test_license_copies_and_readme_disagreement_are_rejected(self):
        for name in ("LICENSE", "tools/submission/LICENSE", "LICENSES/LGPL-3.0-or-later.txt", "README.md"):
            path = self.repo / name
            original = path.read_bytes()
            try:
                path.write_bytes(original.replace(b"version 3", b"version 2") if name == "README.md" else original + b"changed\n")
                with self.subTest(name=name), self.assertRaises(ValueError):
                    licenses.check(self.repo, self.files)
            finally:
                path.write_bytes(original)

    def test_additional_readme_sections_preserve_license(self):
        (self.repo / "README.md").write_text('# axiom-smt\n\n## Status\n\n' + licenses.README_LICENSE + '\n## More\n')
        self.assertEqual(licenses.check(self.repo, self.files)["benchmarks"], 1)

    def test_stale_notices_are_rejected(self):
        for name in ("NOTICE", licenses.SUBMISSION + "/THIRD-PARTY-NOTICES.txt"):
            path = self.repo / name
            original = path.read_bytes()
            try:
                path.write_bytes(original + b"stale\n")
                with self.subTest(name=name), self.assertRaisesRegex(ValueError, "differs from regeneration"):
                    licenses.check(self.repo, self.files)
            finally:
                path.write_bytes(original)

    def test_new_source_metadata_requires_attribution(self):
        path = self.repo / "crates/axiom-smt/tests/fixtures/new.smt2"
        path.write_text('(set-info :source |New source|)\n')
        self.files.append(path.relative_to(self.repo).as_posix())
        with self.assertRaisesRegex(ValueError, "missing from attribution"):
            licenses.check(self.repo, self.files)

    def test_translated_array_requires_attribution(self):
        original = "crates/axiom-smt/tests/fixtures/array/orig/example.smt2"
        translated = "crates/axiom-smt/tests/fixtures/array/abstract/example.smt2"
        for name, content in ((original, '(set-info :source |Original|)\n'), (translated, '(check-sat)\n')):
            path = self.repo / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(content)
            self.files.append(name)
        self.rows.append({**self.rows[0], "path": original})
        self.inventory()
        with self.assertRaisesRegex(ValueError, "missing from attribution"):
            licenses.check(self.repo, self.files)

    def test_modified_original_cannot_keep_unmodified_mark(self):
        self.rows[0].update(modified=False, original_sha256=licenses.digest((self.repo / self.benchmark).read_bytes()))
        self.inventory()
        self.notice()
        self.assertEqual(licenses.check(self.repo, self.files)["benchmarks"], 1)
        path = self.repo / self.benchmark
        path.write_text(path.read_text() + '(check-sat)\n')
        with self.assertRaisesRegex(ValueError, "unmodified fixture differs"):
            licenses.check(self.repo, self.files)
        self.rows[0]["modified"] = True
        self.inventory()
        self.notice()
        self.assertEqual(licenses.check(self.repo, self.files)["benchmarks"], 1)

    def test_missing_and_duplicate_inventory_paths_are_rejected(self):
        self.rows.append(copy.deepcopy(self.rows[0]))
        self.inventory()
        with self.assertRaisesRegex(ValueError, "duplicate"):
            licenses.check(self.repo, self.files)


if __name__ == "__main__":
    unittest.main()
