#!/usr/bin/env python3
"""Compare the stored sections of two ELF files."""

import argparse
from dataclasses import dataclass
from pathlib import Path
import struct

from common import digest


SHT_NOBITS = 8
SHF_EXECINSTR = 4
SHN_XINDEX = 0xFFFF


@dataclass(frozen=True)
class Section:
    kind: int
    size: int
    flags: int
    data: bytes


def read_sections(path: Path) -> dict[str, Section]:
    data = path.read_bytes()
    if len(data) < 16 or data[:4] != b"\x7fELF":
        raise ValueError(f"{path}: not an ELF file")
    if data[4] not in (1, 2) or data[5] not in (1, 2):
        raise ValueError(f"{path}: unsupported ELF class or byte order")
    endian = "<" if data[5] == 1 else ">"
    header = struct.Struct(endian + ("HHIIIIIHHHHHH" if data[4] == 1 else "HHIQQQIHHHHHH"))
    section = struct.Struct(endian + ("IIIIIIIIII" if data[4] == 1 else "IIQQQQIIQQ"))

    def unpack(layout: struct.Struct, offset: int) -> tuple:
        if offset < 0 or offset + layout.size > len(data):
            raise ValueError(f"{path}: truncated ELF table")
        return layout.unpack_from(data, offset)

    def contents(offset: int, size: int) -> bytes:
        if offset < 0 or offset + size > len(data):
            raise ValueError(f"{path}: truncated ELF section")
        return data[offset:offset + size]

    fields = unpack(header, 16)
    offset, entry_size, count, strings_index = fields[5], fields[10], fields[11], fields[12]
    if offset == 0:
        if count or strings_index:
            raise ValueError(f"{path}: missing ELF section table")
        return {}
    if entry_size < section.size:
        raise ValueError(f"{path}: invalid ELF section entry size")
    first = unpack(section, offset)
    count = count or first[5]
    if strings_index == SHN_XINDEX:
        strings_index = first[6]
    if not 0 <= strings_index < count or count > (len(data) - offset) // entry_size:
        raise ValueError(f"{path}: invalid ELF section table")
    rows = [unpack(section, offset + index * entry_size) for index in range(count)]
    string_row = rows[strings_index]
    strings = contents(string_row[4], string_row[5]) if strings_index else b"\0"
    result = {}
    for row in rows[1:]:
        name_at, kind, flags, _, start, size = row[:6]
        end = strings.find(b"\0", name_at)
        if end < 0:
            raise ValueError(f"{path}: invalid ELF section name")
        name = strings[name_at:end].decode("utf-8", errors="replace")
        if name in result:
            raise ValueError(f"{path}: duplicate ELF section {name!r}")
        result[name] = Section(kind, size, flags, b"" if kind == SHT_NOBITS else contents(start, size))
    return result


def compare(a: Path, b: Path) -> list[str]:
    left, right = read_sections(a), read_sections(b)
    lines = [f"whole {digest(a)} {digest(b)}"]
    for name in sorted(left.keys() | right.keys()):
        if name not in left or name not in right:
            lines.append(f"{name:28} ONLY-IN-{'A' if name in left else 'B'}")
            continue
        sa, sb = left[name], right[name]
        if sa == sb:
            continue
        different = sum(x != y for x, y in zip(sa.data, sb.data)) + abs(len(sa.data) - len(sb.data))
        lines.append(f"{name:28} size {sa.size} vs {sb.size} differing_bytes={different} "
                     f"executable={bool((sa.flags | sb.flags) & SHF_EXECINSTR)} "
                     f"type={sa.kind}/{sb.kind} flags={sa.flags}/{sb.flags}")
    return lines + ["done"]


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("a", type=Path)
    parser.add_argument("b", type=Path)
    args = parser.parse_args()
    try:
        print("\n".join(compare(args.a, args.b)))
    except (OSError, ValueError) as error:
        parser.exit(1, f"sections: {error}\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
