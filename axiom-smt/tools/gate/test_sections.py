from pathlib import Path
import struct
import tempfile
import unittest

import sections


def elf(payload: bytes, *, bits: int = 64, endian: str = "<") -> bytes:
    names = b"\0.shstrtab\0.text\0.data\0.bss\0"
    header_size, entry_size = (64, 64) if bits == 64 else (52, 40)
    ident = b"\x7fELF" + bytes((2 if bits == 64 else 1, 1 if endian == "<" else 2, 1)) + b"\0" * 9
    header_fmt = "HHIQQQIHHHHHH" if bits == 64 else "HHIIIIIHHHHHH"
    section_fmt = "IIQQQQIIQQ" if bits == 64 else "IIIIIIIIII"
    count = 5
    start = header_size + entry_size * count
    header = struct.pack(endian + header_fmt, 2, 62, 1, 0, 0, header_size, 0,
                         header_size, 0, 0, entry_size, count, 1)
    rows = [(0,) * 10,
            (1, 3, 0, 0, start, len(names), 0, 0, 1, 0),
            (11, 1, 6, 0, start + len(names), len(payload), 0, 0, 1, 0),
            (17, 1, 3, 0, start + len(names) + len(payload), 3, 0, 0, 1, 0),
            (23, 8, 3, 0, 0, 8, 0, 0, 1, 0)]
    return ident + header + b"".join(struct.pack(endian + section_fmt, *row) for row in rows) + names + payload + b"xyz"


class SectionTests(unittest.TestCase):
    def test_reports_only_the_section_with_differing_bytes(self):
        with tempfile.TemporaryDirectory(prefix="gate-sections-test-") as directory:
            a, b = Path(directory) / "a", Path(directory) / "b"
            for bits, endian in ((64, "<"), (64, ">"), (32, "<"), (32, ">")):
                with self.subTest(bits=bits, endian=endian):
                    a.write_bytes(elf(b"abcde", bits=bits, endian=endian))
                    b.write_bytes(elf(b"abXde", bits=bits, endian=endian))
                    lines = sections.compare(a, b)
                    self.assertEqual(len(lines), 3)
                    self.assertTrue(lines[0].startswith("whole "))
                    self.assertTrue(lines[1].startswith(".text "))
                    self.assertIn("differing_bytes=1 executable=True", lines[1])
                    self.assertEqual(lines[2], "done")
                    self.assertEqual(sections.read_sections(a)[".bss"].data, b"")

    def test_invalid_or_truncated_elf_is_refused(self):
        with tempfile.TemporaryDirectory(prefix="gate-sections-test-") as directory:
            path = Path(directory) / "input"
            for data in (b"not ELF", elf(b"abc")[:-1]):
                with self.subTest(data=data[:8]):
                    path.write_bytes(data)
                    with self.assertRaises(ValueError):
                        sections.read_sections(path)


if __name__ == "__main__":
    unittest.main()
