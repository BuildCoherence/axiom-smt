#!/usr/bin/env python3
"""Inventory locked third-party licenses from checksum-verified offline crate archives."""

import argparse
import hashlib
import io
import json
from pathlib import Path
import subprocess
import tarfile
import tomllib


HEADER = "Axiom-SMT third-party dependency notices"
LOCK_PREFIX = "Cargo.lock SHA256: "


def inventory(source, metadata):
    lock = (source / "Cargo.lock").read_bytes()
    locked = {(p["name"], p["version"], p.get("source")): p
              for p in tomllib.loads(lock.decode())["package"] if p.get("source")}
    packages = {(p["name"], p["version"], p["source"]): p
                for p in metadata["packages"] if p["source"]}
    if set(packages) != set(locked):
        raise ValueError("metadata does not cover the complete locked dependency graph")
    lines = [HEADER, LOCK_PREFIX + hashlib.sha256(lock).hexdigest(),
             f"Third-party crates: {len(locked)}", "",
             "Scope: every external package in Cargo.lock, including build and target-specific packages.",
             "License expressions are upstream declarations; no alternative license is selected here.",
             "Upstream license and copyright notices are reproduced verbatim below their hashes.",
             "These notices do not select solver distribution terms or establish complete compliance.",
             "Native runtime libraries and Rust's standard library are outside the Cargo lock graph.", ""]
    for key, package in sorted(packages.items()):
        name, version, origin = key
        if origin != "registry+https://github.com/rust-lang/crates.io-index":
            raise ValueError("only crates.io archives are supported")
        root = Path(package["manifest_path"]).parent
        archive_path = root.parent.parent.parent / "cache" / root.parent.name / (root.name + ".crate")
        archive_bytes = archive_path.read_bytes()
        if hashlib.sha256(archive_bytes).hexdigest() != locked[key]["checksum"]:
            raise ValueError("cached crate archive does not match Cargo.lock checksum")
        with tarfile.open(fileobj=io.BytesIO(archive_bytes), mode="r:gz") as archive:
            prefix = f"{name}-{version}/"
            manifest = tomllib.loads(archive.extractfile(prefix + "Cargo.toml").read().decode())["package"]
            license_expression = manifest.get("license")
            if not license_expression or (manifest["name"], manifest["version"]) != (name, version):
                raise ValueError("crate manifest lacks matching identity or license declaration")
            license_files = sorted((m for m in archive.getmembers() if m.isfile()
                                    and m.name.startswith(prefix)
                                    and "/" not in m.name[len(prefix):]
                                    and m.name[len(prefix):].upper().startswith(("LICENSE", "COPYING", "NOTICE", "COPYRIGHT"))),
                                   key=lambda member: member.name)
            if not license_files:
                raise ValueError("crate archive contains no top-level license notices")
            lines += [f"Crate: {name} {version}", f"License: {license_expression}",
                      f"Source: https://crates.io/crates/{name}/{version}",
                      f"Crate SHA256: {locked[key]['checksum']}"]
            for member in license_files:
                payload = archive.extractfile(member).read()
                lines.append(f"Upstream notice: {member.name[len(prefix):]} SHA256 {hashlib.sha256(payload).hexdigest()}")
                lines.extend(["----- BEGIN UPSTREAM NOTICE -----", payload.decode("utf-8"),
                              "----- END UPSTREAM NOTICE -----"])
            lines.append("")
    return "\n".join(lines) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-dir", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    if not args.source_dir.is_absolute() or not args.output.is_absolute():
        parser.error("paths must be absolute")
    metadata = subprocess.run(["cargo", "metadata", "--locked", "--offline", "--format-version", "1"],
                              cwd=args.source_dir, check=True, text=True, capture_output=True)
    args.output.write_text(inventory(args.source_dir, json.loads(metadata.stdout)))


if __name__ == "__main__":
    main()
