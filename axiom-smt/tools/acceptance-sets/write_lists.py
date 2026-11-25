#!/usr/bin/env python3
"""Write the acceptance script lists with paths relative to a root.

A list file holds one line per script:
    tag <TAB> path [<TAB> shape]
The source lists (the frozen ones) name every script by an absolute path.
This tool rewrites each path relative to the root that set lives under, so
a set regenerated elsewhere is found by the same list:

  gen.tsv, quick-gen.tsv          gen/<tag>.smt2          under --out-root
  genb.tsv, quick-genb.tsv        genb/<tag>.smt2        under --out-root
  assume.tsv, quick-assume.tsv    assume-a|assume-b/<...> or assume-hand/<...>
                                   under --out-root
  hand.tsv                        hand|ite|controls|new-argument/<...>
                                   under --out-root
  corpus-91.tsv, corpus-rest.tsv  rel path                under --corpus-root
  breadth.tsv                     rel path (+ shape)      under --breadth-root

The real corpus and breadth sets stay where they are; the lists name them
by path relative to the given roots.

Usage:
  write_lists.py --source-lists DIR --out-root DIR --corpus-root DIR
                 --breadth-root DIR --out DIR
writes the ten lists into DIR; every rewritten path is checked to exist.
"""
import argparse
import sys
from pathlib import Path

LISTS = ("gen.tsv", "genb.tsv", "assume.tsv", "hand.tsv", "breadth.tsv",
         "corpus-91.tsv", "corpus-rest.tsv", "quick-gen.tsv",
         "quick-genb.tsv", "quick-assume.tsv")


def under(path, root):
    """path relative to root; path must be strictly inside root."""
    rel = path.relative_to(root)
    return str(rel)


def target_for(name, tag, source, out_root, corpus_root, breadth_root):
    """the (absolute) file the tag must name for list <name>."""
    if name in ("corpus-91.tsv", "corpus-rest.tsv"):
        return Path(corpus_root) / under(Path(source), Path(corpus_root))
    if name == "breadth.tsv":
        return Path(breadth_root) / under(Path(source), Path(breadth_root))
    if name in ("gen.tsv", "quick-gen.tsv"):
        return Path(out_root) / "gen" / (tag + ".smt2")
    if name in ("genb.tsv", "quick-genb.tsv"):
        return Path(out_root) / "genb" / (tag + ".smt2")
    if name in ("assume.tsv", "quick-assume.tsv"):
        if tag.startswith(("a-s", "b-s")):
            return (Path(out_root) / ("assume-a" if tag.startswith("a")
                                      else "assume-b")
                    / (tag[2:] + ".smt2"))
        return Path(out_root) / "assume-hand" / (tag[2:] + ".smt2")
    # hand.tsv
    if tag.startswith("ite-"):
        return Path(out_root) / "ite" / (tag[4:] + ".smt2")
    if tag.startswith("control-"):
        return Path(out_root) / "controls" / (tag[len("control-"):] + ".smt2")
    if tag.startswith("na-"):
        return Path(out_root) / "new-argument" / (tag[3:] + ".smt2")
    return Path(out_root) / "hand" / (tag + ".smt2")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-lists", required=True,
                        help="directory of the frozen list files")
    parser.add_argument("--out-root", required=True,
                        help="root of the generated and hand sets")
    parser.add_argument("--corpus-root", required=True,
                        help="root the corpus rel paths name into")
    parser.add_argument("--breadth-root", required=True,
                        help="root the breadth rel paths name into")
    parser.add_argument("--out", required=True,
                        help="directory to write the lists into")
    args = parser.parse_args()
    source = Path(args.source_lists)
    out = Path(args.out)
    out.mkdir(parents=True, exist_ok=True)
    missing = []
    for name in LISTS:
        lines = []
        for line in (source / name).read_text().splitlines():
            if not line:
                continue
            cols = line.split("\t")
            tag = cols[0]
            target = target_for(name, tag, cols[1], args.out_root,
                                args.corpus_root, args.breadth_root)
            if not target.is_file():
                missing.append((name, tag, str(target)))
                continue
            root = (Path(args.breadth_root) if name == "breadth.tsv"
                    else Path(args.corpus_root)
                    if name in ("corpus-91.tsv", "corpus-rest.tsv")
                    else Path(args.out_root))
            lines.append([tag, str(target.relative_to(root))]
                         + cols[2:])
        (out / name).write_text("\n".join("\t".join(cols)
                                          for cols in lines) + "\n")
        print(f"{name}: {len(lines)}")
    if missing:
        print(f"{len(missing)} named files missing; first: {missing[0]}",
              file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
