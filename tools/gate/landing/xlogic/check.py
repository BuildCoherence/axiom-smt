#!/usr/bin/env python3
"""Check pinned cross-logic samples against a candidate's answers."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import runtime


TIMEOUT_SECONDS = 20
MAX_WORKERS = 4


def check(binary: Path, cpus: list[str], sample: Path) -> int:
    locations = runtime.load()
    root = locations.cross_logic
    files = json.loads(sample.read_text())["files"]
    if not files or not cpus:
        raise ValueError("cross-logic sample and CPU list must be nonempty")
    for row in files:
        path = Path(row["path"])
        if path.is_absolute() or ".." in path.parts:
            raise ValueError("cross-logic sample path must be relative")
        path = root / path
        if not path.is_file() or hashlib.sha256(path.read_bytes()).hexdigest() != row["sha256"]:
            raise ValueError(f"cross-logic answers: SAMPLE BROKEN: missing or changed {row['path']}")
    environment = runtime.solver_env()

    def run(job):
        index, row = job
        proc = subprocess.run(["timeout", "-s", "9", str(TIMEOUT_SECONDS), "taskset", "-c",
                               cpus[index % len(cpus)], str(binary), "--competition",
                               str(root / row["path"])], capture_output=True, text=True, env=environment)
        answer = proc.stdout.strip().split("\n")[0] if proc.stdout.strip() else f"rc{proc.returncode}"
        return dict(row, answer=answer)

    with ThreadPoolExecutor(min(MAX_WORKERS, len(cpus))) as pool:
        results = list(pool.map(run, enumerate(files)))
    first_lost = [row for row in results if row["answer"] not in ("sat", "unsat")]
    retried = [run((0, {key: value for key, value in row.items() if key != "answer"}))
               for row in first_lost]
    results = [row for row in results if row["answer"] in ("sat", "unsat")] + retried
    wrong = [row for row in results if row["answer"] in ("sat", "unsat") and row["status"]
             and row["answer"] != row["status"]]
    lost = [row for row in retried if row["answer"] not in ("sat", "unsat")]
    output = locations.state / "landing-checks"
    output.mkdir(parents=True, exist_ok=True)
    (output / f"check-{binary.name}.json").write_text(json.dumps(
        dict(binary=str(binary), wrong=wrong, lost=lost), indent=1) + "\n")
    by_logic = Counter(row["logic"] for row in lost)
    print(f"cross-logic answers: files {len(results)} wrong {len(wrong)} lost {len(lost)} (retried alone {len(first_lost)})"
          + (f" ({', '.join(f'{logic} {count}' for logic, count in sorted(by_logic.items()))})" if lost else "")
          + (" WRONG: " + " ".join(Path(row["path"]).name for row in wrong) if wrong else ""))
    return int(bool(wrong))


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("cpus")
    parser.add_argument("--sample", type=Path, default=HERE / "sample.json")
    args = parser.parse_args()
    try:
        return check(args.binary.resolve(), args.cpus.split(","), args.sample)
    except (OSError, ValueError, KeyError, subprocess.SubprocessError) as error:
        print(f"cross-logic answers: FAILED {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
