#!/usr/bin/env python3
import argparse
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def command(argv):
    result = subprocess.run(argv, capture_output=True, text=True, check=False)
    if result.returncode != 0 or (result.stderr and not result.stderr.startswith("phase\t")):
        raise RuntimeError(f"{argv[0]} rejected fixture: {result.stderr}")
    return result.stdout


def fixture(name):
    return HERE / "fixtures" / name


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--cli", type=Path, required=True)
    parser.add_argument("--native", type=Path, required=True)
    parser.add_argument("--proof-mode", choices=("disabled", "enabled"), required=True)
    args = parser.parse_args()
    cli = str(args.cli.resolve())
    native = str(args.native.resolve())
    proof_arg = ["--proofs"] if args.proof_mode == "enabled" else []
    actual_values = command([cli, *proof_arg, str(fixture("value_shape_with_queries.smt2"))])
    if actual_values != "sat\n(((b true) true) ((b false) false))\n":
        raise AssertionError(f"real CLI value response differs: {actual_values!r}")
    incomplete = subprocess.run(
        [cli, "--capture-cli", *proof_arg, str(fixture("value_shape_with_queries.smt2"))],
        capture_output=True, text=True, check=False,
    )
    if "event\t6\tresult-dependent\t6765742d76616c7565" not in incomplete.stdout or not incomplete.stdout.endswith("end\tincomplete\t1\n"):
        raise AssertionError("source get-value was not explicitly capture-incomplete")
    for name, expected_status, requested in (("value_shape", "Sat", [1, 3]), ("unsat_shape", "Unsat", [])):
        source = fixture(f"{name}.smt2")
        capture = command([cli, "--capture-cli", *proof_arg, str(source)])
        query = next(line.split("\t") for line in capture.splitlines() if line.startswith("query\t"))
        if query[-1] != str(int(args.proof_mode == "enabled")):
            raise AssertionError("CLI proof mode differs")
        if command([cli, *proof_arg, str(source)]) != expected_status.lower() + "\n":
            raise AssertionError("CLI logical status differs")
        with tempfile.TemporaryDirectory(prefix="axiom-native-fixture-") as directory:
            path = Path(directory) / "trace.tsv"
            disabled_capture = fixture(f"{name}.capture.tsv")
            path.write_text(command([native, "compile", str(source), str(disabled_capture)]))
            argv = [native, "replay", str(source), str(path), "solve", args.proof_mode]
            if requested:
                argv.append(",".join(map(str, requested)))
            rows = command(argv).splitlines()
        prepared = next(line.split("\t") for line in rows if line.startswith("prepared\t"))
        status = next(line.split("\t") for line in rows if line.startswith("status\t"))
        if status != ["status", "0", expected_status] or prepared[2:4] != query[3:5] or prepared[-1] != args.proof_mode.capitalize():
            raise AssertionError("native snapshot or status differs from same-mode CLI capture")
        if requested:
            values = [(int(parts[2]), bytes.fromhex(parts[3]).decode()) for line in rows if line.startswith("value\t") for parts in [line.split("\t")]]
            if values != [(1, "true"), (3, "false")]:
                raise AssertionError("native typed get_value differs from real CLI values")
    print(f"real CLI/native fixture agreement: {args.proof_mode}")


if __name__ == "__main__":
    main()
