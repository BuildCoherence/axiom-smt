# acceptance-sets

The tracked generators behind the engine's acceptance script sets. Each tool is one command-line program with explicit
inputs (`--seed` / `--seed-file` / `--plan` and `--out`, or the equivalent), deterministic (same inputs, same bytes, any
number of worker processes), and free of machine-specific paths: the real corpus and breadth roots are arguments.

## Tools

| tool                | makes                                                                                                                                                                                     | inputs                                                                                                                         |
| ------------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------ |
| `gen_reuse.py`      | one QF_UF incremental script per seed: `gen-<seed>.smt2`, 5 functions, depth 3, reuse-across-checks pool                                                                                  | `--seed N` (repeatable) or `--seed-range START COUNT` or `--seed-file PATH` (one integer per line), `--out DIR`, `--workers K` |
| `gen_gapped.py`     | one QF_UF incremental script per seed: `m-<seed>.smt2`, 9 kinds / 3 gap patterns                                                                                                          | same                                                                                                                           |
| `assume_variant.py` | the assumption variant of one script: every second `(check-sat)` becomes a `(check-sat-assuming)`, the assert on the line before it named `zz_assume_<k>` by a nullary Boolean define-fun | `--in FILE --out DIR [--name NAME]`                                                                                            |
| `replay_scopes.py`  | the scope-replay transformation (GAP1 / GAP2 / REV) of corpus scripts, plus the per-check map `map/<variant>/<rel>.map.json`                                                              | `--variant V --rel R ...` or `--plan FILE` (lines `variant<TAB>rel`), `--corpus-root DIR`, `--out DIR`                         |
| `write_lists.py`    | the ten acceptance list files (same columns as the frozen lists) with paths relative to the given roots                                                                                   | `--source-lists DIR --out-root DIR --corpus-root DIR --breadth-root DIR --out DIR`                                             |
| `regen_sets.py`     | all five generated sets in one command, from the tracked data in `data/` alone                                                                                                            | `--out-root DIR --corpus-root DIR [--workers K]`                                                                               |
| `script_checks.py`  | shared well-formedness checks for the scripts (balanced parentheses, never-negative depth, top-level command vocabulary, push/pop balance); used by the tests                             | module                                                                                                                         |

## The tracked seed data (`data/`)

| file                   | rows | content                                                                               |
| ---------------------- | ---- | ------------------------------------------------------------------------------------- |
| `data/gen-seeds.txt`   | 4622 | the gen set's seeds, one integer per line, sorted                                     |
| `data/genb-seeds.txt`  | 3488 | the genb set's seeds, one integer per line, sorted                                    |
| `data/replay-plan.tsv` | 356  | the replay set's plan, `variant<TAB>rel`, in the form `replay_scopes.py --plan` reads |

## The generated sets: seeds, parameters, digests

Digest = sha256 over the sorted `(relative path, content digest)` pairs of the set, computed on the REGENERATED set
(what a reader reproduces from the tracked data).

| set      | scripts                | made by                                         | seeds / parameters                                                           | digest (regenerated)                                                                            |
| -------- | ---------------------- | ----------------------------------------------- | ---------------------------------------------------------------------------- | ----------------------------------------------------------------------------------------------- |
| gen      | 4622                   | `gen_reuse.py --seed-file data/gen-seeds.txt`   | the 4622 tracked seeds                                                       | `62b122e6672b94a324bcff22c8ce4b9070b77807c1605c7f90d881a0195d9987`                              |
| genb     | 3488                   | `gen_gapped.py --seed-file data/genb-seeds.txt` | the 3488 tracked seeds                                                       | `65d5dea8cdeb951034325c10202edca6015a9ef9cda351d0d82725078fe0bbec`                              |
| assume-a | 1000                   | `gen_reuse.py` + `assume_variant.py`            | seeds 700000..700999, named `s<seed>.smt2`                                   | `3704df10eee7fe9cde637cf1ee677cba4b0a0a7c6d32b878330df8ec6e67806c`                              |
| assume-b | 1000                   | `gen_gapped.py` + `assume_variant.py`           | seeds 700000..700999, named `s<seed>.smt2`                                   | `892c6586083e677e0890bf53607e32cdff8687316accc5d8ef88f136d58f2c10`                              |
| replay   | 356 scripts + 356 maps | `replay_scopes.py --plan data/replay-plan.tsv`  | the 356 tracked `(variant, rel)` pairs; corpus root named by `--corpus-root` | `9740b4c3d25e253a5a3cc020bd788c4fcf09b3f12e08353bbec8da5c345b8430` (scripts, `<variant>/<rel>`) |

Reproduction against the copies the set stood as when the engine's wrong answers were found: the regenerated gen bodies
are byte-equal to the present gen copies' bodies for 4622 of 4622 scripts; every script of genb (3488), assume-a (1000),
assume-b (1000), and replay (356 scripts and 356 maps) is byte-equal to the present copy. The gen copies alone carry
lines the tools do not emit: a per-script oracle header above the body (a tag line, one line per failing check, a
generator line); generation is not judging, so the generator emits the body only, and the regenerated gen set's digest
is the body-only digest. The present genb, assume, and replay files carry no such lines.

## The small sets (tracked as data, `sets/`)

| dir                 | files | kB  | sha256(sorted rel,digest)                                          |
| ------------------- | ----- | --- | ------------------------------------------------------------------ |
| `sets/hand`         | 166   | 85  | `276954781eefeb8ee39e8bd1a787d4763e0c68db4a98ac3cc862d1b6305df1a7` |
| `sets/ite`          | 15    | 5   | `acc4f58705d2460429920fb45e49b7dfe99baccdd5c8503192aad868ebd5efe5` |
| `sets/controls`     | 2     | <1  | `07ac28bd70a9c02fcc8398df2abfe12e0d2f7258b94d989d7fc095e144e93a66` |
| `sets/new-argument` | 16    | 6   | `602235c705693884538b363c36893093b5eff044c20d459ff7b536ae4b90fefe` |
| `sets/assume-hand`  | 48    | 29  | `ae02b544d65c53995a038e2783a6c2aed5e4f4d840187ac7e8349acce4994dbd` |
| `sets/reduced`      | 13    | 4   | `bf92b595a8fa68df6ccab7f0dd7c428311b7fa4a58c1ced73305f165fada2027` |

260 files, 134 kB in total. `sets/reduced` holds the per-kind reduced scripts (7 from the boolarg pop/reuse run, 6 from
the ite-u / app-bool run); every one was cross-checked against the reduced script cited in its run's report before
tracking.

## The real corpus and breadth sets

They stay where they are; the tools take the roots as arguments, and the lists and the replay plan name their scripts by
path relative to those roots. The dataset layout, relative to a dataset root:

- corpus: `extracted/incremental/QF_UF` (1,778 scripts; corpus-91: 91, corpus-rest: 1687)
- breadth: `extracted/non-incremental/QF_UF` (the breadth list's 357 entries name into it)

The list rows and the `data/replay-plan.tsv` rel paths start with `incremental/QF_UF/`, so the `--corpus-root` argument
is the dataset root's `extracted` directory, and `--breadth-root` is `extracted/non-incremental/QF_UF`. Set
`AXIOM_SMT_DATA` to the dataset root and `AXIOM_SMT_STATE` to a writable state root for generated sets and lists.

## Regenerating everything

The five generated sets, from the tracked data alone:

```sh
cd <this directory>
python3 regen_sets.py --out-root "$AXIOM_SMT_STATE/acceptance-sets" \
    --corpus-root "$AXIOM_SMT_DATA/extracted" --workers 4
```

lays out `gen` (4622 scripts), `genb` (3488), `assume-a` (1000), `assume-b` (1000), and `replay` (356 scripts + 356
maps) under `$AXIOM_SMT_STATE/acceptance-sets` in under a minute on 4 pinned cores.

The small sets are already tracked under `sets/`. The ten acceptance lists are written from the frozen source lists
(which name every script by an absolute path) against a root holding the sets:

```sh
python3 write_lists.py --source-lists <frozen lists dir> \
    --out-root "$AXIOM_SMT_STATE/acceptance-sets" \
    --corpus-root "$AXIOM_SMT_DATA/extracted" \
    --breadth-root "$AXIOM_SMT_DATA/extracted/non-incremental/QF_UF" \
    --out "$AXIOM_SMT_STATE/acceptance-lists"
```

## Tests

`python3 -m unittest discover -s <this directory> -p "test_*.py"` — 23 tests: determinism (same seed same bytes,
different seeds different), worker-count independence, small-count runs well-formed by the repo's own checks
(`script_checks.py`: balanced parentheses, command vocabulary; the full SMT-LIB parse is the engine's reader, which the
acceptance command runs), the replay scope sequences and maps, the assume transformation, the list writer's columns,
relative paths, and missing-file failure, the `--seed-file` option against repeatable `--seed`, and a pinned digest of
the 20 scripts generated from the first 20 lines of each tracked seed file (a change of a generator's output is seen).

Lint/format: the pinned Python environment ships no dedicated Python linter or formatter, and the repository gates its
Python tools on `python -m py_compile` (passes for every file here) plus the test suite; line lengths follow the
neighbouring tools (max 94).
