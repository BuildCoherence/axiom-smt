#!/usr/bin/env python3
"""Build an offline SMT-COMP archive from a prepared source checkout."""

import argparse
import gzip
import hashlib
import io
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tarfile
import tempfile

from notices import HEADER, LOCK_PREFIX


HERE = Path(__file__).resolve().parent
TRACKS = {
    "SingleQuery": ("single-query", "certify"),
    "Incremental": ("incremental", "default"),
    "ModelValidation": ("model-validation", "certify"),
    "UnsatCore": ("unsat-core", "certify"),
    "Parallel": ("parallel", "certify"),
}
LOADER = "ld-linux-x86-64.so.2"
PLACEHOLDER_URL = "https://example.invalid/DEVELOPER_PLACEHOLDER"


def digest(path):
    with Path(path).open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()


def run(command, **kwargs):
    return subprocess.run(command, check=True, text=True, **kwargs)


def configuration(path):
    data = json.loads(path.read_text())
    rows = data["participations"]
    if len(rows) != len(TRACKS) or {row["track"] for row in rows} != set(TRACKS):
        raise ValueError("participations must name each supported track exactly once")
    for row in rows:
        if (row["competition"], row["build"]) != TRACKS[row["track"]]:
            raise ValueError("participation uses the wrong competition profile or build")
        logics = row["logics"]
        if not logics or logics != sorted(set(logics)):
            raise ValueError("participation logics must be nonempty, sorted and unique")
    return data


def dependencies(binary):
    output = run(["ldd", str(binary)], capture_output=True).stdout
    result = {}
    for line in output.splitlines():
        if "not found" in line:
            raise ValueError("unresolved shared library")
        match = re.search(r"(?:=>\s+)?(/\S+)\s+\(", line)
        if match:
            path = Path(match[1]).resolve(strict=True)
            name = line.split("=>", 1)[0].strip() if "=>" in line else Path(match[1]).name
            if Path(name).is_absolute() and Path(name).name == LOADER:
                name = LOADER
            if Path(name).name != name:
                raise ValueError("shared library name must be a basename")
            result[name] = path
    if LOADER not in result:
        raise ValueError("expected the x86-64 GNU dynamic loader")
    return result


def bundle_libraries(binaries, destination):
    libraries = {}
    for binary in binaries:
        for name, source in dependencies(binary).items():
            if name in libraries and digest(libraries[name]) != digest(source):
                raise ValueError("conflicting shared library basenames")
            libraries[name] = source
    destination.mkdir()
    for name, source in sorted(libraries.items()):
        shutil.copyfile(source, destination / name)
        (destination / name).chmod(0o755)
    for binary in [*binaries, *destination.iterdir()]:
        dynamic = run(["readelf", "--dynamic", str(binary)], capture_output=True).stdout
        needed = re.findall(r"\(NEEDED\).*?\[([^]]+)\]", dynamic)
        if any(name not in libraries for name in needed):
            raise ValueError("archive lacks a transitive shared library")
    return {name: {"source": str(source), "sha256": digest(source)}
            for name, source in sorted(libraries.items())}


def launcher(competition, build):
    return (
        "#!/bin/sh\nset -eu\n"
        'root=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)\n'
        f'exec "$root/lib/{LOADER}" --inhibit-cache --inhibit-rpath "" '
        f'--library-path "$root/lib" "$root/bin/axiom-smt-{build}" '
        f'--competition={competition} "$@"\n'
    )


def solver_json(config, archive_hash):
    participations = []
    for row in config["participations"]:
        item = {"tracks": [row["track"]], "logics": row["logics"]}
        if row["track"] != "Parallel":
            item["command"] = {"binary": f"axiom-smt/run-{row['competition']}", "arguments": []}
        participations.append(item)
    return {
        "name": "axiom-smt",
        "contributors": [{"name": "DEVELOPER_CONTRIBUTORS_PLACEHOLDER"}],
        "contacts": [{"name": "DEVELOPER_CONTACT_PLACEHOLDER", "email": "DEVELOPER_CONTACT_PLACEHOLDER"}],
        "website": PLACEHOLDER_URL + "/website",
        "system_description": PLACEHOLDER_URL + "/system-description",
        "solver_type": "Standalone",
        "archive": {"url": PLACEHOLDER_URL + "/axiom-smt.tar.gz", "h": {"sha256": archive_hash}},
        "command": {"binary": "axiom-smt/run-parallel", "arguments": []},
        "participations": participations,
        "competitive": True,
        "final": False,
    }


def write_json(path, value):
    path.write_text(json.dumps(value, sort_keys=True, indent=2) + "\n")


def write_archive(root, output):
    with output.open("wb") as raw, gzip.GzipFile(fileobj=raw, mode="wb", mtime=0, filename="") as zipped:
        with tarfile.open(fileobj=zipped, mode="w") as archive:
            for path in sorted(root.rglob("*")):
                if path.is_file():
                    payload = path.read_bytes()
                    info = tarfile.TarInfo(str(path.relative_to(root.parent)))
                    info.size = len(payload)
                    info.mode = 0o755 if path.stat().st_mode & 0o111 else 0o644
                    archive.addfile(info, io.BytesIO(payload))


def submission_documents(source):
    directory = source / "tools/submission"
    names = ("system-description.md", "THIRD-PARTY-NOTICES.txt", "LICENSE")
    documents = {name: (directory / name).read_bytes() for name in names}
    notices = documents["THIRD-PARTY-NOTICES.txt"].decode()
    if not notices.startswith(HEADER + "\n" + LOCK_PREFIX + digest(source / "Cargo.lock") + "\n"):
        raise ValueError("dependency notices do not match Cargo.lock")
    if any(not content.strip() for content in documents.values()):
        raise ValueError("submission documents must be nonempty")
    return documents


def package(binaries, config, output, receipt, documents=None):
    output.mkdir()
    try:
        if documents is None:
            documents = submission_documents(HERE.parent.parent)
        with tempfile.TemporaryDirectory(prefix=".package-", dir=output) as staging:
            root = Path(staging) / "axiom-smt"
            (root / "bin").mkdir(parents=True)
            for build, binary in binaries.items():
                target = root / "bin" / f"axiom-smt-{build}"
                shutil.copyfile(binary, target)
                target.chmod(0o755)
            receipt["libraries"] = bundle_libraries(list(binaries.values()), root / "lib")
            for row in config["participations"]:
                path = root / f"run-{row['competition']}"
                path.write_text(launcher(row["competition"], row["build"]))
                path.chmod(0o755)
            write_json(root / "participations.json", config)
            for name, content in documents.items():
                (root / name).write_bytes(content)
            write_json(root / "build-receipt.json", receipt)
            hashes = {str(path.relative_to(root)): digest(path)
                      for path in sorted(root.rglob("*")) if path.is_file()}
            write_json(root / "hashes.json", hashes)
            archive = output / "axiom-smt.tar.gz"
            write_archive(root, archive)
        write_json(output / "axiom-smt.json", solver_json(config, digest(archive)))
        write_json(output / "archive-sha256.json", {archive.name: digest(archive)})
    except BaseException:
        shutil.rmtree(output)
        raise


def build(source, target, output, commit, cores):
    config = configuration(source / "tools/submission/participations.json")
    if output.exists():
        raise ValueError("output directory already exists")
    documents = submission_documents(source)
    env = os.environ.copy()
    env["CARGO_TARGET_DIR"] = str(target)
    with tempfile.TemporaryDirectory(prefix=".binaries-", dir=output.parent) as staging:
        binaries = {}
        for variant in ("default", "certify"):
            command = ["taskset", "-c", cores, "cargo", "build", "--package", "axiom-smt", "--release", "--no-default-features"]
            if variant == "certify":
                command += ["--features", "certify"]
            command += ["--bin", "axiom-smt", "--offline", "--locked"]
            run(command, cwd=source, env=env)
            binary = Path(staging) / variant
            shutil.copyfile(target / "release/axiom-smt", binary)
            binaries[variant] = binary
        sources = [source / name for name in (
            "Cargo.toml", "Cargo.lock", ".cargo/config.toml", "tools/bench/rustc_repro.py",
            "crates/axiom-smt/Cargo.toml", "crates/native-consumer/Cargo.toml",
            "crates/axiom-smt/build.rs", "crates/axiom-smt/hot-text.ld",
        )]
        sources.extend(sorted((source / "crates/axiom-smt/src").rglob("*")))
        receipt = {
            "commit": commit,
            "source_sha256": {str(p.relative_to(source)): digest(p) for p in sources if p.is_file()},
            "binaries": {name: digest(path) for name, path in binaries.items()},
            "rustc": run(["rustc", "--version", "--verbose"], capture_output=True).stdout,
            "cargo": run(["cargo", "--version"], capture_output=True).stdout.strip(),
            "provisional": config["provisional"],
        }
        package(binaries, config, output, receipt, documents)


def absolute_path(value):
    path = Path(value)
    if not path.is_absolute():
        raise argparse.ArgumentTypeError("path must be absolute")
    return path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-dir", type=absolute_path, required=True)
    parser.add_argument("--target-dir", type=absolute_path, required=True)
    parser.add_argument("--output", type=absolute_path, required=True)
    parser.add_argument("--commit", required=True, help="revision of the prepared source checkout")
    parser.add_argument("--cores", required=True)
    args = parser.parse_args()
    if not re.fullmatch(r"[0-9a-f]{9,40}", args.commit):
        parser.error("commit must be a hexadecimal revision")
    build(args.source_dir, args.target_dir, args.output, args.commit, args.cores)


if __name__ == "__main__":
    main()
