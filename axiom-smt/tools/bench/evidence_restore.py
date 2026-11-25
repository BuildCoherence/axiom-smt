#!/usr/bin/env python3
"""Re-materialize recorded /tmp fixture roots as real directories.

Sealed records and bench fixtures record fixture roots under /tmp, which is
cleaned by age.  The persistent evidence home keeps durable copies of most
roots; the dataset keeps the full-originals case bytes, listed with their
sha256 pins in the full-protocol template.  This tool records one entry per
frozen root: the recorded name under the restore root and the source that
persists its bytes.  "check" reports one line per entry; "ensure" copies
the source into the recorded name only when the name is absent or an empty
directory, verifies every copied file against the source (and against the
template pin for the dataset entry), and refuses every other existing path
without touching it.  Copies stage in a sibling temporary directory and
rename at the end, so a failed entry leaves no partial root.
"""
import argparse
import hashlib
import json
import os
import shutil
import stat
import tempfile
from pathlib import Path

FULL_PROTOCOL_TEMPLATE = Path("full_corpus") / "full-protocol-template.json"

# (recorded name under the restore root, relative source under the evidence
# home); a None source marks the dataset entry, whose case list and sha256
# pins come from the full-protocol template next to this tool.
ENTRIES = [
    ("axiom-alethe-toolchain-v1", "tmp-salvage/axiom-alethe-toolchain-v1"),
    ("axiom-checkpoint-conversion", "tmp-salvage/axiom-checkpoint-conversion"),
    ("axiom-comparator-qualification-run-007",
     "tmp-salvage/axiom-comparator-qualification-run-007"),
    ("axiom-diag-build-p6ljhde_", "tmp-salvage/axiom-diag-build-p6ljhde_"),
    ("axiom-goel-filter-final-brvn1xfw",
     "tmp-salvage/axiom-goel-filter-final-brvn1xfw"),
    ("axiom-goel-instr-target", "tmp-salvage/axiom-goel-instr-target"),
    ("axiom-goel-instr2-target", "tmp-salvage/axiom-goel-instr2-target"),
    ("axiom-goel-profile-6.15", "tmp-salvage/axiom-goel-profile-6.15"),
    ("axiom-goel-profile-target", "tmp-salvage/axiom-goel-profile-target"),
    ("axiom-smt-jobs/checkpoint-028-alethe-carcara-selected-v1",
     "tmp-salvage/axiom-smt-jobs/checkpoint-028-alethe-carcara-selected-v1"),
    ("axiom-smt-jobs/checkpoint-028-alethe-carcara-synthetic-v1",
     "tmp-salvage/axiom-smt-jobs/checkpoint-028-alethe-carcara-synthetic-v1"),
    ("axiom-smt-jobs/checkpoint-028-cpc-ethos-selected-binary-synthetic-v2",
     "tmp-salvage/axiom-smt-jobs/checkpoint-028-cpc-ethos-selected-binary-synthetic-v2"),
    ("axiom-smt-jobs/checkpoint-028-cpc-ethos-synthetic-v1",
     "tmp-salvage/axiom-smt-jobs/checkpoint-028-cpc-ethos-synthetic-v1"),
    ("axiom-smt-jobs/checkpoint-028-cpc-ethos-v1",
     "tmp-salvage/axiom-smt-jobs/checkpoint-028-cpc-ethos-v1"),
    ("axiom-smt-jobs/checkpoint-028-verit-carcara-selected-v1",
     "tmp-salvage/axiom-smt-jobs/checkpoint-028-verit-carcara-selected-v1"),
    ("axiom-smt-jobs/checkpoint-028-verit-carcara-selected-v1.audit.json",
     "tmp-salvage/axiom-smt-jobs/checkpoint-028-verit-carcara-selected-v1.audit.json"),
    ("axiom-smt-jobs/checkpoint-028-verit-carcara-synthetic-v1",
     "tmp-salvage/axiom-smt-jobs/checkpoint-028-verit-carcara-synthetic-v1"),
    ("axiom-smt-jobs/checkpoint-028-verit-certificate-selected-check-v1",
     "tmp-salvage/axiom-smt-jobs/checkpoint-028-verit-certificate-selected-check-v1"),
    ("axiom-smt-jobs/checkpoint-028-verit-certificate-selected-check-v1.audit.json",
     "tmp-salvage/axiom-smt-jobs/checkpoint-028-verit-certificate-selected-check-v1.audit.json"),
    ("axiom-smt-jobs/checkpoint-028-verit-certificate-synthetic-check-v2",
     "tmp-salvage/axiom-smt-jobs/checkpoint-028-verit-certificate-synthetic-check-v2"),
    ("axiom-smt-jobs/checkpoint-028-verit-certificate-synthetic-producer-v3",
     "tmp-salvage/axiom-smt-jobs/checkpoint-028-verit-certificate-synthetic-producer-v3"),
    ("axiom-smt-jobs/m01-TiQS8rkR", "recovered/axiom-smt-jobs/m01-TiQS8rkR"),
    ("axiom-smt-jobs/m07-KgaR2k32", "recovered/axiom-smt-jobs/m07-KgaR2k32"),
    ("axiom-smt-jobs/m08-6713d13d8-three-solver",
     "tmp-salvage/axiom-smt-jobs/m08-6713d13d8-three-solver"),
    ("axiom-smt-jobs/qf-uf-checkpoint-attestation-v17",
     "tmp-salvage/axiom-smt-jobs/qf-uf-checkpoint-attestation-v17"),
    ("axiom-smt-jobs/qf-uf-checkpoint-attestation-v19",
     "tmp-salvage/axiom-smt-jobs/qf-uf-checkpoint-attestation-v19"),
    ("axiom-smt-jobs/qf-uf-checkpoint-attestation-v4",
     "tmp-salvage/axiom-smt-jobs/qf-uf-checkpoint-attestation-v4"),
    ("axiom-smt-jobs/qf-uf-checkpoint-attestation-v7",
     "tmp-salvage/axiom-smt-jobs/qf-uf-checkpoint-attestation-v7"),
    ("axiom-smt-jobs/qf-uf-checkpoint-reference-v1",
     "tmp-salvage/axiom-smt-jobs/qf-uf-checkpoint-reference-v1"),
    ("axiom-smt-jobs/qf-uf-full-originals-v1", None),
    ("axiom-smt-selected-builds-v17", "tmp-salvage/axiom-smt-selected-builds-v17"),
    ("axiom-smt-selected-builds-v19", "tmp-salvage/axiom-smt-selected-builds-v19"),
    ("axiom-verit-toolchain-v1", "tmp-salvage/axiom-verit-toolchain-v1"),
]


def required_root(variable):
    value = os.environ.get(variable)
    if not value:
        raise SystemExit(f"{variable} is not set: point it at the required root")
    return Path(value)


def evidence_home():
    return required_root("AXIOM_SMT_STATE")


def data_root():
    return required_root("AXIOM_SMT_DATA")


def restore_root():
    value = os.environ.get("AXIOM_SMT_RESTORE_ROOT")
    return Path(value) if value else required_root("AXIOM_SMT_STATE")


def bench_dir():
    return Path(__file__).resolve().parent


def digest_file(path):
    value = hashlib.sha256()
    with Path(path).open("rb") as source:
        for block in iter(lambda: source.read(1024 * 1024), b""):
            value.update(block)
    return value.hexdigest()


def entry(name, entries=ENTRIES):
    for recorded, rel in entries:
        if recorded == name:
            return recorded, rel
    raise KeyError(f"unknown entry: {name}")


def listing(name, entries, home, data, bench):
    """(relative path, source path, expected sha256) per source entry.

    Every source file and every source directory is listed, so the copied
    tree matches the source tree exactly.  The expected sha256 is None for
    evidence entries, where the source itself is the pin, and the template
    pin for the dataset entry.
    """
    recorded, rel = entry(name, entries)
    if rel is not None:
        source = home / rel
        rows = []
        if source.is_file():
            rows.append((source.name, source, None))
        elif source.is_dir():
            for path in sorted(source.rglob("*")):
                if path.is_symlink():
                    continue
                if path.is_file() or path.is_dir():
                    rows.append((path.relative_to(source).as_posix(), path, None))
        return rows
    template = json.loads((bench / FULL_PROTOCOL_TEMPLATE).read_bytes())
    return [(case["identity"], data / "extracted" / case["identity"], case["sha256"])
            for case in template["cases"]]


def source_available(name, entries, home, data, bench):
    recorded, rel = entry(name, entries)
    if rel is not None:
        return (home / rel).exists()
    return all(source.is_file() for _, source, _ in listing(name, entries, home, data, bench))


def first_differing(target, rows):
    """Relative path of the first file or directory missing, linked, or
    digest-off."""
    for rel, source, expected in rows:
        path = target / rel
        if path.is_symlink():
            return rel
        if source.is_dir():
            if not path.is_dir():
                return rel
            continue
        if not path.is_file():
            return rel
        if expected is None:
            expected = digest_file(source)
        if digest_file(path) != expected:
            return rel
    return None

def _first_linked_component(target, root):
    """First component of the target's path, from the restore root down,
    that is a symbolic link, or None."""
    current = root
    for component in target.relative_to(root).parts:
        current /= component
        if current.is_symlink():
            return current
    return None


def check(names=None, entries=ENTRIES, home=evidence_home, root=restore_root,
          data=data_root, bench=bench_dir):
    """Print one line per entry; non-zero status when any entry is not
    present and verified."""
    bad = 0
    for name, rel in entries:
        if names is not None and name not in names:
            continue
        root_dir = root()
        target = root_dir / name
        source_home = home() if rel is not None else None
        source_data = data() if rel is None else None
        rows = listing(name, entries, source_home, source_data, bench())
        if _first_linked_component(target, root_dir) is not None:
            state = "is a symbolic link"
        elif not target.exists():
            state = ("missing, source available" if
                     source_available(name, entries, source_home, source_data, bench()) else
                     "missing, no source")
        elif not rows:
            state = "present, unverified (no source)"
        else:
            problem = first_differing(target, rows)
            state = (f"present, differs ({problem})" if problem else
                     "present and verified")
        print(f"{target}: {state}")
        if state != "present and verified":
            bad += 1
    return 1 if bad else 0

def _parent_safe(target, root):
    """A recorded name directly under the restore root is restorable when the
    restore root is a directory owned by the user or owned by root with the
    sticky bit set (the system temporary directory); every other unowned
    parent, and any linked component anywhere in the parent path, is
    refused."""
    current = Path("/")
    for component in target.parent.parts:
        current /= component
        if current.is_symlink():
            return False
    parent = target.parent
    if not parent.is_dir():
        return True
    owner = parent.stat().st_uid
    if owner == os.getuid():
        return True
    return (parent == root and owner == 0 and
            bool(parent.stat().st_mode & stat.S_ISVTX))


def ensure(names, entries=ENTRIES, home=evidence_home, root=restore_root,
           data=data_root, bench=bench_dir, rename=os.replace):
    """Copy each named entry's source into its recorded name when the name
    is absent or an empty directory; refuse and leave untouched anything
    else; stage in a sibling temporary directory and rename at the end."""
    problems = 0
    restored = 0
    for name in names:
        target = root() / name
        _recorded, rel = entry(name, entries)
        source_home = home() if rel is not None else None
        source_data = data() if rel is None else None
        rows = listing(name, entries, source_home, source_data, bench())
        is_file_entry = rel is not None and (source_home / rel).is_file()
        if target.is_symlink():
            print(f"refused: {target} is a symbolic link (left untouched)")
            problems += 1
            continue
        if target.exists():
            empty = target.is_dir() and not any(target.iterdir())
            if not empty:
                if (target.is_dir() and rows and
                        source_available(name, entries, source_home, source_data, bench()) and
                        first_differing(target, rows) is None):
                    print(f"verified: {target} already present (no copy)")
                    restored += 1
                    continue
                if target.is_file():
                    reason = "an existing file"
                elif target.is_dir():
                    reason = "an existing non-empty directory"
                else:
                    reason = "an existing path"
                print(f"refused: {target} is {reason} (left untouched)")
                problems += 1
                continue
            if is_file_entry:
                print(f"refused: {target} is an empty directory where a file "
                      f"is recorded (left untouched)")
                problems += 1
                continue
        if not _parent_safe(target, root()):
            print(f"refused: {target} has a linked or unowned parent "
                  f"(left untouched)")
            problems += 1
            continue
        if not source_available(name, entries, source_home, source_data, bench()):
            print(f"no source: {target} is not restored")
            problems += 1
            continue
        source_root = home() / rel if rel is not None else None
        parent = target.parent
        parent.mkdir(parents=True, exist_ok=True)
        if is_file_entry:
            descriptor, staging = tempfile.mkstemp(prefix=".restore-", dir=parent)
            os.close(descriptor)
        else:
            staging = tempfile.mkdtemp(prefix=".restore-", dir=parent)
        staging = Path(staging)
        copied_bytes = 0
        file_count = 0
        directory_count = 0
        try:
            for relpath, source, expected in rows:
                if is_file_entry:
                    destination = staging
                else:
                    destination = staging / relpath
                    destination.parent.mkdir(parents=True, exist_ok=True)
                if source.is_dir():
                    destination.mkdir()
                    destination.chmod(stat.S_IMODE(source.lstat().st_mode))
                    directory_count += 1
                    continue
                source_digest = digest_file(source)
                if expected is not None and source_digest != expected:
                    raise ValueError(f"source differs from pin: {relpath}")
                shutil.copy2(source, destination)
                if digest_file(destination) != source_digest:
                    raise ValueError(f"copied file differs: {relpath}")
                copied_bytes += source.stat().st_size
                file_count += 1
            if source_root is not None and source_root.is_dir():
                staging.chmod(stat.S_IMODE(source_root.lstat().st_mode))
            rename(staging, target)
        except (OSError, ValueError) as error:
            shutil.rmtree(staging) if staging.is_dir() else staging.unlink()
            print(f"failed: {target} ({error}); no partial root left")
            problems += 1
            continue
        restored += 1
        print(f"restored: {target} ({file_count} files, {directory_count} "
              f"directories, {copied_bytes} bytes, all verified)")
    print(f"ensured {restored} of {len(names)} entries")
    return 0 if not problems else 1


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    parser_check = sub.add_parser("check", help="report one line per entry")
    parser_check.add_argument("entries", nargs="*",
                              help="recorded names (default: all entries)")
    parser_ensure = sub.add_parser("ensure",
                                   help="copy sources into absent or empty "
                                        "recorded names")
    parser_ensure.add_argument("names", nargs="*",
                               help="recorded names to restore")
    parser_ensure.add_argument("--all", action="store_true",
                               help="restore every entry")
    args = parser.parse_args(argv)
    if args.command == "check":
        return check(names=set(args.entries) if args.entries else None)
    names = list(args.names)
    if args.all:
        names = [name for name, _ in ENTRIES]
    if not names:
        parser_ensure.error("name entries or use --all")
    return ensure(names)


if __name__ == "__main__":
    raise SystemExit(main())
