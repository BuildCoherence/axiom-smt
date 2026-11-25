"""Behavioral checks for the pinned benchmark ELF startup closure."""

from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

import runtime_elf_closure as closure


class RuntimeElfClosureTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.binary = Path(sys.executable).resolve(strict=True)
        cls.readelf = closure.readelf_tool()
        cls.expected = closure.inspect(cls.binary, {"LC_ALL": "C"}, cls.readelf)

    def test_real_elf_metadata_and_exact_derived_closure(self):
        rows = self.expected
        self.assertEqual(rows[0]["role"], "binary")
        self.assertEqual(rows[0]["path"], str(self.binary))
        self.assertTrue(rows[0]["elf"]["pt_interp"].startswith("/nix/store/"))
        self.assertIn("libc.so.6", rows[0]["elf"]["needed"])
        self.assertEqual(sum(row["role"] == "interpreter" for row in rows), 1)
        self.assertTrue(any(row["role"] == "library" for row in rows))
        closure.verify(self.binary, rows, {"LC_ALL": "C", "PATH": "/not-used",
                                           "TMPDIR": "/tmp/unused"}, self.readelf)

    def test_omitted_dependency_or_changed_metadata_or_alias_rejects(self):
        for changed in (self.expected[:-1],
                        [dict(self.expected[0], elf={**self.expected[0]["elf"],
                                                     "runpath": "/tmp/lib"}),
                         *self.expected[1:]],
                        [*self.expected[:1],
                         dict(self.expected[1], aliases=[{"name": "forged", "path": "/tmp/lib",
                                                          "realpath": "/tmp/lib", "links": []}]),
                         *self.expected[2:]]):
            with self.subTest(changed=changed):
                with self.assertRaisesRegex(ValueError, "differs from binary-derived"):
                    closure.verify(self.binary, changed, {"LC_ALL": "C"}, self.readelf)

    def test_loader_environment_injection_rejects(self):
        for name in ("LD_LIBRARY_PATH", "LD_PRELOAD", "LD_AUDIT", "GLIBC_TUNABLES"):
            with self.subTest(name=name):
                with self.assertRaisesRegex(ValueError, "loader-changing environment"):
                    closure.verify(self.binary, self.expected,
                                   {"LC_ALL": "C", name: "/tmp/injected"}, self.readelf)

    def test_embedded_mutable_runpath_rejected_while_directory_absent(self):
        with tempfile.TemporaryDirectory() as directory:
            mutable = Path(directory) / "outputs/out/lib"
            self.assertFalse(mutable.exists())
            for directory in (mutable, "/nix/store/../tmp/unreviewed/lib"):
                readelf_output = (
                    " 0x000000000000001d (RUNPATH) Library runpath: "
                    f"[{directory}:/nix/store/example/lib]\n")
                with self.subTest(directory=directory), \
                        patch.object(closure, "MUTABLE_RUNPATH", mutable), \
                        patch.object(closure, "_readelf", return_value=readelf_output), \
                        self.assertRaisesRegex(ValueError, "non-store ELF search path"):
                    closure._dynamic(self.readelf, self.binary)

    def test_mutable_runpath_and_system_preload_reject(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            mutable = root / "outputs/out/lib"
            preload = root / "ld.so.preload"
            with patch.object(closure, "MUTABLE_RUNPATH", mutable), \
                    patch.object(closure, "SYSTEM_PRELOAD", preload):
                mutable.parent.mkdir(parents=True)
                mutable.symlink_to(root / "missing")
                with self.assertRaisesRegex(ValueError, "mutable runtime library directory exists"):
                    closure.verify(self.binary, self.expected, {"LC_ALL": "C"}, self.readelf)
                mutable.unlink()
                preload.write_text("/tmp/inject.so\n")
                with self.assertRaisesRegex(ValueError, "system ELF preload file exists"):
                    closure.verify(self.binary, self.expected, {"LC_ALL": "C"}, self.readelf)
                preload.unlink()
                mutable.parent.rmdir()
                mutable.parent.symlink_to(root / "missing")
                with self.assertRaisesRegex(ValueError, "symlinked ancestor"):
                    closure.verify(self.binary, self.expected, {"LC_ALL": "C"}, self.readelf)


if __name__ == "__main__":
    unittest.main()
