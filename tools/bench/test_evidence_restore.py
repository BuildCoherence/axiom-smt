import contextlib
import hashlib
import io
import json
import os
from pathlib import Path
import shutil
import stat
import tempfile
import unittest
import uuid

import evidence_restore


def sha256(data):
    return hashlib.sha256(data).hexdigest()


class EvidenceRestoreTests(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory(prefix="evidence-restore-")
        self.addCleanup(directory.cleanup)
        self.base = Path(directory.name)
        self.home = self.base / "home"
        self.home.mkdir()
        self.root = self.base / "root"
        self.root.mkdir()
        self.data = self.base / "data"
        self.data.mkdir()
        self.bench = self.base / "bench"
        self.bench.mkdir()

    def make_source(self, rel, files):
        for relpath, content in files.items():
            path = self.home / rel / relpath
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(content)

    def make_template(self, cases):
        directory = self.bench / "full_corpus"
        directory.mkdir()
        (directory / "full-protocol-template.json").write_bytes(
            json.dumps({"cases": cases}).encode())

    def ensure(self, entries, names, root=None, **kwargs):
        with contextlib.redirect_stdout(io.StringIO()) as out:
            code = evidence_restore.ensure(names, entries=entries,
                                           home=lambda: self.home,
                                           root=lambda: root if root is not None else self.root,
                                           data=lambda: self.data,
                                           bench=lambda: self.bench,
                                           **kwargs)
        return code, out.getvalue()

    def check(self, entries, names=None, root=None):
        with contextlib.redirect_stdout(io.StringIO()) as out:
            code = evidence_restore.check(names=names, entries=entries,
                                          home=lambda: self.home,
                                          root=lambda: root if root is not None else self.root,
                                          data=lambda: self.data,
                                          bench=lambda: self.bench)
        return code, out.getvalue()

    def staging_leftovers(self, parent):
        return [path.name for path in parent.iterdir()
                if path.name.startswith(".restore-")]

    def test_absent_name_is_copied_and_verified(self):
        self.make_source("jobs/m01", {"a/b.txt": b"alpha", "c.json": b"gamma"})
        (self.home / "jobs/m01/empty").mkdir()
        entries = [("jobs/m01", "jobs/m01")]
        code, out = self.ensure(entries, ["jobs/m01"])
        self.assertEqual(code, 0)
        self.assertIn("restored: " + str(self.root / "jobs/m01")
                      + " (2 files", out)
        target = self.root / "jobs/m01"
        self.assertEqual((target / "a/b.txt").read_bytes(), b"alpha")
        self.assertEqual((target / "c.json").read_bytes(), b"gamma")
        self.assertTrue((target / "empty").is_dir())
        self.assertFalse((target / "empty").is_symlink())
        self.assertFalse(target.is_symlink())
        self.assertEqual(self.staging_leftovers(self.root / "jobs"), [])
        code, out = self.check(entries)
        self.assertEqual(code, 0)
        self.assertIn("present and verified", out)

    def test_empty_directory_is_filled(self):
        self.make_source("jobs/m07", {"p/x.smt2": b"one"})
        (self.root / "jobs/m07").mkdir(parents=True)
        entries = [("jobs/m07", "jobs/m07")]
        code, out = self.ensure(entries, ["jobs/m07"])
        self.assertEqual(code, 0)
        self.assertIn("restored:", out)
        target = self.root / "jobs/m07"
        self.assertTrue(target.is_dir())
        self.assertFalse(target.is_symlink())
        self.assertEqual((target / "p/x.smt2").read_bytes(), b"one")
        code, out = self.check(entries)
        self.assertEqual(code, 0)
        self.assertIn("present and verified", out)

    def test_non_empty_directory_is_refused_untouched(self):
        self.make_source("jobs/x", {"a": b"source"})
        target = self.root / "jobs/x"
        target.mkdir(parents=True)
        (target / "b").write_bytes(b"existing")
        entries = [("jobs/x", "jobs/x")]
        code, out = self.ensure(entries, ["jobs/x"])
        self.assertEqual(code, 1)
        self.assertIn("refused: " + str(target)
                      + " is an existing non-empty directory (left untouched)",
                      out)
        self.assertEqual((target / "b").read_bytes(), b"existing")
        self.assertFalse((target / "a").exists())
        self.assertEqual(self.staging_leftovers(self.root / "jobs"), [])

    def test_symbolic_link_is_refused_untouched(self):
        self.make_source("jobs/x", {"a": b"source"})
        link = self.root / "jobs/x"
        link.parent.mkdir(parents=True)
        link.symlink_to(self.home / "jobs/x")
        entries = [("jobs/x", "jobs/x")]
        code, out = self.ensure(entries, ["jobs/x"])
        self.assertEqual(code, 1)
        self.assertIn("refused: " + str(link)
                      + " is a symbolic link (left untouched)", out)
        self.assertTrue(link.is_symlink())
        self.assertEqual(link.readlink(), self.home / "jobs/x")
        self.assertEqual(self.staging_leftovers(self.root / "jobs"), [])

    def test_corrupted_source_fails_without_partial_root(self):
        good = b"good case"
        corrupted = b"corrupted bytes"
        self.make_template([
            {"case_id": "full-00001",
             "identity": "q/a.smt2",
             "sha256": sha256(good),
             "bytes": len(good)},
            {"case_id": "full-00002",
             "identity": "q/b.smt2",
             "sha256": sha256(b"other"),
             "bytes": len(corrupted)},
        ])
        (self.data / "extracted/q").mkdir(parents=True)
        (self.data / "extracted/q/a.smt2").write_bytes(good)
        (self.data / "extracted/q/b.smt2").write_bytes(corrupted)
        entries = [("jobs/full", None)]
        code, out = self.ensure(entries, ["jobs/full"])
        self.assertEqual(code, 1)
        self.assertIn("failed: " + str(self.root / "jobs/full"), out)
        self.assertIn("source differs from pin: q/b.smt2", out)
        self.assertFalse((self.root / "jobs/full").exists())
        self.assertEqual(self.staging_leftovers(self.root / "jobs"), [])

    def test_missing_source_is_reported(self):
        entries = [("jobs/gone", "jobs/absent")]
        code, out = self.ensure(entries, ["jobs/gone"])
        self.assertEqual(code, 1)
        self.assertIn("no source: " + str(self.root / "jobs/gone"), out)
        self.assertFalse((self.root / "jobs/gone").exists())
        code, out = self.check(entries)
        self.assertEqual(code, 1)
        self.assertIn(str(self.root / "jobs/gone")
                      + ": missing, no source", out)

    def test_second_ensure_is_a_no_op_and_verified(self):
        self.make_source("jobs/m01", {"a/b.txt": b"alpha"})
        entries = [("jobs/m01", "jobs/m01")]
        code, _ = self.ensure(entries, ["jobs/m01"])
        self.assertEqual(code, 0)
        file = self.root / "jobs/m01/a/b.txt"
        before = file.stat()
        code, out = self.ensure(entries, ["jobs/m01"])
        self.assertEqual(code, 0)
        self.assertIn("verified: " + str(self.root / "jobs/m01"), out)
        self.assertIn("ensured 1 of 1 entries", out)
        self.assertEqual(file.stat(), before)
        self.assertEqual(self.staging_leftovers(self.root / "jobs"), [])
        code, out = self.check(entries)
        self.assertEqual(code, 0)
        self.assertIn("present and verified", out)

    def test_dataset_entry_copies_template_listed_cases(self):
        cases = []
        for ordinal, name in enumerate(("a.smt2", "b.smt2", "c.smt2"), 1):
            content = b"case " + str(ordinal).encode()
            directory = self.data / "extracted" / "q"
            directory.mkdir(parents=True, exist_ok=True)
            (directory / name).write_bytes(content)
            cases.append({"case_id": f"full-{ordinal:05d}",
                          "identity": f"q/{name}",
                          "sha256": sha256(content),
                          "bytes": len(content)})
        self.make_template(cases)
        entries = [("jobs/full", None)]
        code, out = self.ensure(entries, ["jobs/full"])
        self.assertEqual(code, 0)
        self.assertIn("restored: " + str(self.root / "jobs/full")
                      + " (3 files", out)
        target = self.root / "jobs/full"
        self.assertEqual((target / "q/a.smt2").read_bytes(), b"case 1")
        self.assertEqual((target / "q/b.smt2").read_bytes(), b"case 2")
        self.assertEqual((target / "q/c.smt2").read_bytes(), b"case 3")
        code, out = self.check(entries)
        self.assertEqual(code, 0)
        self.assertIn("present and verified", out)

    def remove_restored(self, target):
        if target.is_dir() and not target.is_symlink():
            shutil.rmtree(target, ignore_errors=True)
        elif target.is_symlink() or target.exists():
            target.unlink()

    def test_parent_rule_accepts_top_level_under_real_tmp(self):
        real = Path("/tmp")
        self.assertTrue(evidence_restore._parent_safe(real / "name", real))

    def test_parent_rule_refuses_name_under_unowned_directory(self):
        real = Path("/tmp")
        unowned = [path for path in real.glob("systemd-private-*")
                   if path.is_dir() and not path.is_symlink()
                   and path.stat().st_uid != os.getuid()]
        if not unowned:
            self.skipTest("no unowned directory exists under the system "
                          "temporary directory")
        self.assertFalse(evidence_restore._parent_safe(unowned[0] / "name",
                                                       real))

    def test_top_level_name_is_restored_under_real_tmp(self):
        real = Path("/tmp")
        name = "evidence-restore-real-" + uuid.uuid4().hex
        target = real / name
        if target.exists() or target.is_symlink():
            self.skipTest(f"{target} already exists")
        self.addCleanup(self.remove_restored, target)
        self.make_source("real", {"f.txt": b"real tmp fixture"})
        entries = [(name, "real")]
        code, out = self.ensure(entries, [name], root=real)
        self.assertEqual(code, 0)
        self.assertIn("restored: " + str(target) + " (1 files", out)
        self.assertEqual((target / "f.txt").read_bytes(), b"real tmp fixture")
        code, out = self.check(entries, root=real)
        self.assertEqual(code, 0)
        self.assertIn("present and verified", out)

    def test_check_reports_symbolic_link_at_recorded_name(self):
        self.make_source("jobs/m01", {"a": b"alpha"})
        entries = [("jobs/m01", "jobs/m01"), ("jobs/m01-link", "jobs/m01")]
        code, _ = self.ensure(entries, ["jobs/m01"])
        self.assertEqual(code, 0)
        link = self.root / "jobs/m01-link"
        link.symlink_to(self.root / "jobs/m01")
        code, out = self.check(entries, names={"jobs/m01-link"})
        self.assertEqual(code, 1)
        self.assertIn(str(link) + ": is a symbolic link", out)
        self.assertNotIn("verified", out)
        self.assertTrue(link.is_symlink())

    def test_check_reports_symbolic_link_component_below_root(self):
        self.make_source("jobs/m01", {"a": b"alpha"})
        entries = [("jobs-real/m01", "jobs/m01"), ("jobs/m01", "jobs/m01")]
        code, _ = self.ensure(entries, ["jobs-real/m01"])
        self.assertEqual(code, 0)
        os.symlink(self.root / "jobs-real", self.root / "jobs")
        target = self.root / "jobs/m01"
        code, out = self.check(entries, names={"jobs/m01"})
        self.assertEqual(code, 1)
        self.assertIn(str(target) + ": is a symbolic link", out)
        self.assertNotIn("verified", out)

    def test_rename_failure_fails_cleanly_and_removes_staging(self):
        self.make_source("jobs/x", {"a": b"source"})
        target = self.root / "jobs/x"
        def replace(staging, name):
            target.mkdir(parents=True)
            (target / "appeared").write_bytes(b"too late")
            raise FileExistsError(17, "File exists")
        entries = [("jobs/x", "jobs/x")]
        code, out = self.ensure(entries, ["jobs/x"], rename=replace)
        self.assertEqual(code, 1)
        self.assertEqual(out.count("failed: " + str(target)), 1)
        self.assertEqual((target / "appeared").read_bytes(), b"too late")
        self.assertFalse((target / "a").exists())
        self.assertEqual(self.staging_leftovers(self.root / "jobs"), [])

    def test_restored_tree_carries_source_modes(self):
        self.make_source("jobs/m01", {"a/b.txt": b"alpha"})
        source = self.home / "jobs/m01"
        (source / "a/b.txt").chmod(0o604)
        source.chmod(0o755)
        single = self.home / "single.txt"
        single.write_bytes(b"one file")
        single.chmod(0o640)
        entries = [("jobs/m01", "jobs/m01"), ("file.bin", "single.txt")]
        code, _ = self.ensure(entries, ["jobs/m01", "file.bin"])
        self.assertEqual(code, 0)
        target = self.root / "jobs/m01"
        self.assertEqual(stat.S_IMODE(target.stat().st_mode), 0o755)
        self.assertEqual(stat.S_IMODE((target / "a/b.txt").stat().st_mode),
                         0o604)
        self.assertEqual(stat.S_IMODE((self.root / "file.bin").stat().st_mode),
                         0o640)




class RequiredRootsTests(unittest.TestCase):
    def test_required_roots_reject_unset_and_empty(self):
        from unittest.mock import patch
        for variable, function in (("AXIOM_SMT_DATA", evidence_restore.data_root),
                                   ("AXIOM_SMT_STATE", evidence_restore.evidence_home),
                                   ("AXIOM_SMT_STATE", evidence_restore.restore_root)):
            for value in (None, ""):
                with self.subTest(variable=variable, value=value), patch.dict(os.environ, {}, clear=True):
                    if value is not None:
                        os.environ[variable] = value
                    with self.assertRaisesRegex(SystemExit, variable + " is not set"):
                        function()

    def test_roots_and_explicit_restore_override(self):
        from unittest.mock import patch
        with tempfile.TemporaryDirectory() as temporary:
            base = Path(temporary)
            with patch.dict(os.environ, {"AXIOM_SMT_DATA": str(base / "data"),
                                         "AXIOM_SMT_STATE": str(base / "state")}, clear=True):
                self.assertEqual(evidence_restore.data_root(), base / "data")
                self.assertEqual(evidence_restore.evidence_home(), base / "state")
                self.assertEqual(evidence_restore.restore_root(), base / "state")
                os.environ["AXIOM_SMT_RESTORE_ROOT"] = str(base / "restore")
                self.assertEqual(evidence_restore.restore_root(), base / "restore")


if __name__ == "__main__":
    unittest.main()
