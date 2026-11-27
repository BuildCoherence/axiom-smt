#!/usr/bin/env python3
"""Regenerate the five generated acceptance sets from the tracked data.

Inputs are only the seed lists and the replay plan tracked in data/
plus the corpus root given as an argument. Layout under <out-root>:

  gen/gen-<seed>.smt2         data/gen-seeds.txt, 4622 seeds
  genb/m-<seed>.smt2         data/genb-seeds.txt, 3488 seeds
  assume-a/s<seed>.smt2      seeds 700000..700999
  assume-b/s<seed>.smt2      seeds 700000..700999
  replay/<variant>/<rel>     data/replay-plan.tsv, 356 (variant, rel)
  replay/map/<variant>/<rel>.map.json

Usage:
  regen_sets.py --out-root DIR --corpus-root DIR [--workers K]
"""
import argparse
import importlib.util
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent


def run(cmd):
    r = subprocess.run([str(c) for c in cmd])
    if r.returncode != 0:
        sys.exit(f"failed (exit {r.returncode}): {' '.join(map(str, cmd))}")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out-root", required=True,
                    help="root under which gen/, genb/, assume-a/, "
                         "assume-b/, replay/ are written")
    ap.add_argument("--corpus-root", required=True,
                    help="root the replay plan's rel paths name into "
                         "(it holds incremental/QF_UF/)")
    ap.add_argument("--workers", type=int, default=4,
                    help="concurrent writers for the generators")
    args = ap.parse_args()
    out = Path(args.out_root)
    out.mkdir(parents=True, exist_ok=True)
    py = sys.executable

    run([py, HERE / "gen_reuse.py", "--seed-file",
         HERE / "data/gen-seeds.txt", "--out", out / "gen",
         "--workers", str(args.workers)])
    run([py, HERE / "gen_gapped.py", "--seed-file",
         HERE / "data/genb-seeds.txt", "--out", out / "genb",
         "--workers", str(args.workers)])

    spec = importlib.util.spec_from_file_location(
        "assume_variant", HERE / "assume_variant.py")
    assume_mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(assume_mod)
    for base_tool, name, prefix in (("gen_reuse.py", "assume-a", "gen"),
                                    ("gen_gapped.py", "assume-b", "m")):
        with tempfile.TemporaryDirectory() as base_dir:
            run([py, HERE / base_tool, "--seed-range", "700000", "1000",
                 "--out", base_dir, "--workers", str(args.workers)])
            target = out / name
            target.mkdir(parents=True, exist_ok=True)
            for seed in range(700000, 701000):
                src = Path(base_dir) / f"{prefix}-{seed}.smt2"
                (target / f"s{seed}.smt2").write_text(
                    assume_mod.assume_variant(src.read_text()))

    run([py, HERE / "replay_scopes.py", "--plan",
         HERE / "data/replay-plan.tsv", "--corpus-root", args.corpus_root,
         "--out", out / "replay"])

    for d in ("gen", "genb", "assume-a", "assume-b"):
        print(d, len(list((out / d).glob("*.smt2"))), "scripts")
    replay = out / "replay"
    print("replay", len(list(replay.rglob("*.smt2"))), "scripts,",
          len(list((replay / "map").rglob("*.map.json"))), "maps")


if __name__ == "__main__":
    main()
