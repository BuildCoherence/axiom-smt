#!/usr/bin/env python3
"""Check project license agreement and regenerate fixture attribution notices."""

import argparse
import hashlib
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import tomllib


LICENSE_ID = "GPL-3.0-only"
GPL_SHA256 = "e6037104443f9a7829b2aa7c5370d0789a7bda3ca65a0b904cdc0c2e285d9195"
LGPL_SHA256 = "a853c2ffec17057872340eee242ae4d96cbf2b520ae27d903e1b2fef1a5f9d1c"
INVENTORY = "tools/publish/smtlib-derived.toml"
SUBMISSION = "axiom-smt/tools/submission"
README_LICENSE = """## License

axiom-smt is free software under the GNU General Public License, version 3. Coherence Labs also offers a commercial
license for uses the GPL does not allow; contact contact@coherencelabs.net. axiom-smt links GMP (LGPL-3.0-or-later)
through the `rug` crate; see NOTICE. Contributions need the contributor agreement in CLA.md.

Credits: SMT-LIB 2025 benchmark fixtures (CC BY 4.0; [non-incremental record](https://doi.org/10.5281/zenodo.16740866),
[incremental record](https://doi.org/10.5281/zenodo.15493096)), SMT-COMP 2026 data and scrambler, Dolmen, and BenchExec.
"""
NOTICE_HEADER = """axiom-smt notices

Copyright Coherence Labs.

axiom-smt is licensed under the GNU General Public License, version 3 (GPL-3.0-only); see LICENSE.
Third-party components and the attributed benchmark material retain their separate licenses.
Coherence Labs also offers a commercial license for uses the GPL does not allow; contact contact@coherencelabs.net.

GMP and Rust bindings

axiom-smt statically links GMP 6.3.0 through rug 1.27.0 and gmp-mpfr-sys 1.6.7 under LGPL-3.0-or-later.
The selected rug features are integer and rational; MPFR and MPC are not built.
Recipients may modify GMP and recombine or relink axiom-smt with the modified GMP under the applicable licenses.
The LGPL also permits reverse engineering for debugging modifications to the library.
GMP source: https://gmplib.org/download/gmp/gmp-6.3.0.tar.xz
The exact crate-bundled GMP sources are included in https://crates.io/api/v1/crates/gmp-mpfr-sys/1.6.7/download .
GNU GPLv3: LICENSE; GNU LGPLv3: LICENSES/LGPL-3.0-or-later.txt .
The source build supplies application source for rebuilding and relinking; a commercial license does not replace
third-party license obligations.
Rust dependency licenses and upstream notices: axiom-smt/tools/submission/THIRD-PARTY-NOTICES.txt .

Benchmark fixture attribution

SMT-LIB 2025 non-incremental release: https://doi.org/10.5281/zenodo.16740866
SMT-LIB 2025 incremental release: https://doi.org/10.5281/zenodo.15493096
The entries below identify each source and each modified or translated copy. Original attribution metadata remains
in the source fixtures. CC BY 4.0: https://creativecommons.org/licenses/by/4.0/ .
Project-generated fixtures are identified separately and use the project license.
"""
TOKEN = re.compile(r';[^\r\n]*|"(?:[^"]|"")*"|\|[^|]*\||[()]|[^\s();"|]+', re.DOTALL)
ALLOWED_BENCHMARK_LICENSES = frozenset({
    "cc-by-4.0", "cc0-1.0", "https://creativecommons.org/licenses/by/4.0",
    "http://creativecommons.org/licenses/by/4.0", "https://creativecommons.org/publicdomain/zero/1.0",
    "http://creativecommons.org/publicdomain/zero/1.0",
})


def digest(payload: bytes) -> str:
    return hashlib.sha256(payload).hexdigest()


def tracked_files(repo: Path) -> list[str]:
    result = subprocess.run(["git", "-C", str(repo), "ls-files", "-z"], check=True, capture_output=True)
    return result.stdout.decode().rstrip("\0").split("\0")


def info_values(payload: str, key: str) -> list[str]:
    tokens = [match[0] for match in TOKEN.finditer(payload) if not match[0].startswith(";")]
    values = []
    for index in range(len(tokens) - 2):
        if tokens[index:index + 3] != ["(", "set-info", ":" + key]:
            continue
        if index + 4 >= len(tokens) or tokens[index + 4] != ")":
            raise ValueError(f"malformed SMT-LIB :{key} metadata")
        value = tokens[index + 3]
        if value.startswith('"') and value.endswith('"'):
            value = value[1:-1].replace('""', '"')
        elif value.startswith("|") and value.endswith("|"):
            value = value[1:-1]
        values.append(value)
    return values


def benchmark_metadata(repo: Path, files: list[str]) -> set[str]:
    sourced = set()
    for name in sorted(path for path in files if path.endswith(".smt2")):
        path = repo / name
        if path.is_symlink() or not path.is_file():
            raise ValueError(f"missing or unsafe benchmark: {name}")
        payload = path.read_text()
        for value in info_values(payload, "license"):
            if value.casefold().rstrip("/") not in ALLOWED_BENCHMARK_LICENSES:
                raise ValueError(f"disallowed SMT-LIB license: {name}")
        if info_values(payload, "source"):
            sourced.add(name)
    return sourced


def fixture_inventory(repo: Path, files: list[str]) -> tuple[dict[str, dict], list[dict]]:
    payload = tomllib.loads((repo / INVENTORY).read_text())
    if set(payload) != {"schema", "source", "file"} or payload["schema"] != "axiom-smt-derived-fixtures/1":
        raise ValueError("invalid derived-fixture inventory schema")
    sources = {}
    for row in payload["source"]:
        if (set(row) != {"id", "license", "attribution", "url"} or
                any(type(value) is not str or not value for value in row.values()) or
                row["id"] in sources or row["license"] not in {"CC-BY-4.0", LICENSE_ID}):
            raise ValueError("invalid or duplicate fixture attribution source")
        sources[row["id"]] = row
    rows = payload["file"]
    names = set()
    for row in rows:
        if (set(row) - {"path", "source", "origin", "modified", "original_sha256"} or
                not {"path", "source", "origin", "modified"} <= set(row) or
                any(type(row[key]) is not str or not row[key] for key in ("path", "source", "origin")) or
                type(row["modified"]) is not bool or row["source"] not in sources):
            raise ValueError("invalid derived-fixture inventory row")
        name = row["path"]
        if name in names or name not in files or Path(name).is_absolute() or ".." in Path(name).parts:
            raise ValueError("duplicate, missing or unsafe derived-fixture path")
        if not row["modified"] and (
                not re.fullmatch(r"[0-9a-f]{64}", row.get("original_sha256", "")) or
                digest((repo / name).read_bytes()) != row["original_sha256"]):
            raise ValueError(f"unmodified fixture differs from recorded original: {name}")
        names.add(name)
    required = benchmark_metadata(repo, files)
    for name in list(required):
        if "/array/orig/" in name:
            stem = Path(name).stem
            prefix = name.split("/orig/", 1)[0]
            required.update(path for path in files
                            if path.startswith(prefix + "/") and Path(path).stem == stem)
    missing = sorted(required - names)
    if missing:
        raise ValueError(f"derived fixture missing from attribution inventory: {missing[0]}")
    if [row["path"] for row in rows] != sorted(names):
        raise ValueError("derived fixture inventory must be sorted by path")
    return sources, rows


def render_notice(repo: Path, files: list[str]) -> str:
    sources, rows = fixture_inventory(repo, files)
    lines = [NOTICE_HEADER.rstrip(), ""]
    for source in sorted(sources.values(), key=lambda row: row["id"]):
        lines += [f'{source["id"]}: {source["attribution"]}',
                  f'License: {source["license"]}; source: {source["url"]}', ""]
    lines += ["File | Attribution source | Modification | Original", ""]
    for row in rows:
        mark = "modified/translated" if row["modified"] else "unmodified"
        lines.append(f'{row["path"]} | {row["source"]} | {mark} | {row["origin"]}')
    return "\n".join(lines) + "\n"


def readme_license(payload: str) -> str:
    match = re.search(r"^## License\n.*?(?=^## |\Z)", payload, re.MULTILINE | re.DOTALL)
    if match is None:
        raise ValueError("README has no License section")
    return match[0].rstrip() + "\n"


def check_agreement(repo: Path) -> None:
    license_bytes = (repo / "LICENSE").read_bytes()
    if digest(license_bytes) != GPL_SHA256:
        raise ValueError("LICENSE differs from verbatim GNU GPLv3")
    if (repo / SUBMISSION / "LICENSE").read_bytes() != license_bytes:
        raise ValueError("submission LICENSE differs from root LICENSE")
    if digest((repo / "LICENSES/LGPL-3.0-or-later.txt").read_bytes()) != LGPL_SHA256:
        raise ValueError("LGPL document differs from verbatim GNU LGPLv3")
    for relative in ("axiom-smt/Cargo.toml", "axiom-smt/tools/bench/native_consumer/Cargo.toml"):
        package = tomllib.loads((repo / relative).read_text())["package"]
        if package.get("license") != LICENSE_ID or package.get("publish") is not False:
            raise ValueError(f"Cargo license or publication policy disagrees: {relative}")
    if readme_license((repo / "README.md").read_text()) != README_LICENSE:
        raise ValueError("README License section disagrees with project license policy")


def render_third_party(repo: Path) -> bytes:
    with tempfile.TemporaryDirectory(prefix="license-notices-") as temporary:
        output = Path(temporary) / "THIRD-PARTY-NOTICES.txt"
        subprocess.run([sys.executable, str(repo / SUBMISSION / "notices.py"),
                        "--source-dir", str(repo / "axiom-smt"), "--output", str(output)], check=True)
        return output.read_bytes()


def check(repo: Path, files: list[str] | None = None) -> dict[str, int]:
    files = tracked_files(repo) if files is None else files
    check_agreement(repo)
    notice = render_notice(repo, files)
    if (repo / "NOTICE").read_text() != notice:
        raise ValueError("NOTICE differs from regeneration")
    if (repo / SUBMISSION / "THIRD-PARTY-NOTICES.txt").read_bytes() != render_third_party(repo):
        raise ValueError("THIRD-PARTY-NOTICES.txt differs from regeneration")
    _, rows = fixture_inventory(repo, files)
    return {"benchmarks": sum(name.endswith(".smt2") for name in files), "attributed_files": len(rows)}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path(__file__).resolve().parents[2])
    parser.add_argument("--write", action="store_true", help="regenerate NOTICE and third-party notices before checking")
    args = parser.parse_args()
    repo = args.repo.resolve()
    try:
        files = tracked_files(repo)
        if args.write:
            (repo / "NOTICE").write_text(render_notice(repo, files))
            (repo / SUBMISSION / "THIRD-PARTY-NOTICES.txt").write_bytes(render_third_party(repo))
        result = check(repo, files)
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as error:
        print(f"license check: FAIL: {error}", file=sys.stderr)
        return 1
    print(f'license check: PASS; benchmarks {result["benchmarks"]}; attributed files {result["attributed_files"]}')
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
