#!/usr/bin/env python3
"""Execute README solver and Session examples against this checkout."""

import argparse
import json
from pathlib import Path
import re
import subprocess
import tempfile


FENCE = re.compile(r"^```([^\n]*)\n(.*?)^```[ \t]*$", re.MULTILINE | re.DOTALL)


def examples(text):
    fences = [(match.group(1).strip(), match.group(2)) for match in FENCE.finditer(text)]
    result = []
    for index, (kind, body) in enumerate(fences):
        if kind in ("smt2", "smtlib", "smtlib2") or (kind == "rust" and "Session" in body):
            if index + 1 == len(fences) or fences[index + 1][0] not in ("text", "output"):
                raise ValueError("README example needs a following text/output fence")
            result.append((kind, body, fences[index + 1][1]))
    return result


def check(root, execute=subprocess.run):
    selected = examples((root / "README.md").read_text())
    with tempfile.TemporaryDirectory(prefix="axiom-readme-") as temporary:
        scratch = Path(temporary)
        for index, (kind, body, expected) in enumerate(selected):
            if kind in ("smt2", "smtlib", "smtlib2"):
                case = scratch / f"example-{index}.smt2"
                case.write_text(body)
                command = ["cargo", "run", "--quiet", "--manifest-path", str(root / "crates/axiom-smt/Cargo.toml"),
                           "--package", "axiom-smt", "--no-default-features", "--features", "certify",
                           "--bin", "axiom-smt", "--", str(case)]
                cwd = root
            else:
                cwd = scratch / f"example-{index}"
                (cwd / "src").mkdir(parents=True)
                crate = json.dumps(str(root / "crates/axiom-smt"))
                (cwd / "Cargo.toml").write_text(
                    '[package]\nname = "readme-example"\nversion = "0.0.0"\nedition = "2021"\n'
                    + '[dependencies]\naxiom-smt = { path = ' + crate + ', features = ["certify"] }\n')
                (cwd / "src/main.rs").write_text(body)
                command = ["cargo", "run", "--quiet", "--manifest-path", str(cwd / "Cargo.toml")]
            completed = execute(command, cwd=cwd, capture_output=True, text=True)
            if completed.returncode or completed.stdout.strip() != expected.strip():
                raise ValueError(f"README example {index + 1} failed or output differs")
    print(f"README examples: {len(selected)} passed")
    return len(selected)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[2])
    args = parser.parse_args()
    check(args.root.resolve())


if __name__ == "__main__":
    main()
