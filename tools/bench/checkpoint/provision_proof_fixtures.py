#!/usr/bin/env python3
"""Provision the separate tiny CPC test toolchain from pinned upstream assets."""

import argparse
import hashlib
import io
import json
import os
from pathlib import Path
import locations
from urllib.request import urlopen
import zipfile

import proof_adjudication as proof


ROOT = locations.path("${AXIOM_SMT_STATE}/toolchains/checkpoint-conversion")
ASSETS = {
    "cvc5": {
        "url": "https://github.com/cvc5/cvc5/releases/download/cvc5-1.3.2/cvc5-Linux-x86_64-static.zip",
        "sha256": "1060daaf507edef9d0a68e399cfc0e9038150bccb9e2d34d081d50a7687544d2",
        "archive": ROOT / "cvc5-1.3.2-static.zip",
        "binary": ROOT / "cvc5-1.3.2-release" / "cvc5",
    },
    "ethos": {
        "url": "https://github.com/cvc5/ethos/releases/download/ethos-0.2.4/ethos-linux-x86_64.zip",
        "sha256": "1582fd32d7ef8ae7b8d82b3da92fcc542939a4941402a9a71cf8b33a06a3d8bc",
        "archive": ROOT / "ethos-linux-x86_64-0.2.4.zip",
        "binary": ROOT / "ethos-0.2.4" / "ethos",
    },
}
SIGNATURE_BASE = "https://raw.githubusercontent.com/cvc5/cvc5/cvc5-1.3.2/proofs/eo/cpc/"


def sha(data):
    return hashlib.sha256(data).hexdigest()


def get(url, limit):
    with urlopen(url, timeout=30) as response:
        data = response.read(limit + 1)
    if len(data) > limit:
        raise ValueError(f"download cap: {url}")
    return data


def install_zip(name, asset, download):
    destination = asset["binary"]
    archive_path = asset["archive"]
    if not archive_path.exists():
        if not download:
            raise FileNotFoundError(f"{archive_path}; rerun with --download")
        data = get(asset["url"], 100 * 1024 * 1024)
        archive_path.parent.mkdir(parents=True, exist_ok=True)
        archive_path.write_bytes(data)
    else:
        data = archive_path.read_bytes()
    if sha(data) != asset["sha256"]:
        raise ValueError(f"{name} release archive hash drift")
    with zipfile.ZipFile(io.BytesIO(data)) as archive:
        entries = [item for item in archive.infolist() if Path(item.filename).name == name and not item.is_dir()]
        if len(entries) != 1 or entries[0].file_size > 100 * 1024 * 1024:
            raise ValueError(f"unexpected {name} release archive")
        binary = archive.read(entries[0])
    if destination.exists():
        if destination.read_bytes() != binary:
            raise ValueError(f"{name} release binary drift")
    else:
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(binary)
        destination.chmod(0o755)
    if name == "ethos":
        proof.verify_pin({**proof.EXPECTED_CHECKER, "path": str(destination)})
    else:
        proof.verify_pin({**proof.SYNTHETIC_PRODUCER, "path": str(destination)})


def install_signatures(packet, download):
    root = proof.EXPECTED_SIGNATURE_ROOT
    for pin in packet["signature"]["files"]:
        path = Path(pin["path"])
        if path != root / path.relative_to(root):
            raise ValueError("signature path drift")
        if not path.exists():
            if not download:
                raise FileNotFoundError(f"{path}; rerun with --download")
            data = get(SIGNATURE_BASE + path.relative_to(root).as_posix(), 300_000)
            if len(data) != pin["bytes"] or sha(data) != pin["sha256"]:
                raise ValueError(f"signature download hash drift: {path}")
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
        proof.verify_pin(pin)
    proof.signature_closure(packet)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--download", action="store_true")
    args = parser.parse_args()
    packet = locations.resolve_paths(json.loads(proof.PACKET.read_text()))
    if packet["signature"]["root"] != str(proof.EXPECTED_SIGNATURE_ROOT):
        raise ValueError("signature root drift")
    for name, asset in ASSETS.items():
        install_zip(name, asset, args.download)
    install_signatures(packet, args.download)
    output_parent = proof.SYNTHETIC_JOB_ROOT.parent
    output_parent.mkdir(mode=0o700, exist_ok=True)
    proof.no_link_components(output_parent)
    if output_parent.stat().st_uid != os.getuid():
        raise ValueError("unowned synthetic output parent")
    print(json.dumps({"state": "tiny_proof_toolchain_verified",
                      "cvc5": str(ASSETS["cvc5"]["binary"]),
                      "ethos": str(ASSETS["ethos"]["binary"]),
                      "signature_manifest_sha256": proof.EXPECTED_SIGNATURE_SHA256}, sort_keys=True))


if __name__ == "__main__":
    main()
