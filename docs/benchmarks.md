# Benchmark methods

The README reports local measurements on the SMT-COMP 2026 Single Query selection. axiom-smt did not enter that
competition. These measurements use its 24-second scoring view, with a fixed sample in most divisions; they are not
official standings. The [2026 rules](https://smt-comp.github.io/2026/rules.pdf) and
[official results](https://smt-comp.github.io/2026/results/) describe the competition.

## Selection, limits and scoring

The Measurement Spec is [sq2026-24s](../bench/specs/sq2026-24s.toml). Its
[file list](../bench/specs/sq2026-24s.tsv) records division, logic, path, scrambled input SHA-256 and expected status.
It includes every QF_Equality file (QF_UF and QF_AX) and every QF_Datatypes file. Each other division has a seeded sample
of 600 files, stratified by logic: at least the smaller of 10 and the logic's size, with the rest allocated in proportion
to official scored logic sizes. The seed is 22731074. Inputs come from SMT-LIB 2025 and use the pinned official
scrambler, revision `2f2dbcd`, with `-term_annot pattern -seed 22731074`.

An answer must finish within 24 seconds of wall time to score. The runner kills at 25 seconds, allows 25 CPU seconds
per allocated core and limits memory to 8 GiB per run. axiom-smt uses one core; SMTInterpol and Z3-GEX have four cores
per run, and the other locally measured entrants have one. The extra second is a kill allowance, not extra scoring
time. Timeouts, memory exhaustion, crashes, errors and unanswered files do not count as decided. The time and memory
budgets apply to each file; the sample is fixed, rather than extended until a desired score is reached.

The [Best Overall Scorer](../tools/bench/best_overall_score.py) applies the 2026 scoring rules. In a division of size
`N`, points are `decided_share² × log10(N)`, or `−2 × log10(N)` after a scored wrong answer. For a sampled division,
the decided count is estimated by multiplying each logic's observed decided fraction by its official scored size and
summing across logics. The denominator and logarithmic weight remain the full official division size. Scores from
full divisions are exact counts; sampled scores and the all-division total are labeled estimates. No sampling
uncertainty interval is currently reported.

This view orders equal points by total scored wall time. Ties involving an official result remain indicative because
its wall time was measured elsewhere. Share of best divides axiom-smt's points by the best compared solver's positive
points; share of winner instead uses the division's official winner as measured locally. The sum of division winners
is a comparison assembled from different entrants, not one solver's score.

Scored figures use repetition 1 of axiom-smt and each rerun entrant (the entrant's same-session rows for QF_Equality);
repetitions 2 and 3 serve the timing claim rule, drift check and wrong-answer rule described below.

## Machine and compared solvers

The [machine record](../bench/machines/tr9970x-1.toml) gives an AMD Ryzen Threadripper 9970X, 32 physical cores,
64 logical CPUs, 269,537,447,936 bytes of RAM and the `powersave` governor. The machine is shared. The first campaign
held 18 run slots; other users' processes were not excluded. Single-core runs reserve both hardware threads of a
physical core and use one. Per-point records retain kernel, load at start and end, slots held, solver identity,
arguments and build features. This is not a dedicated competition machine.

Two comparisons appear side by side in the README:

- The headline, chart and **2026 winner (measured here)** columns compare against local runs of each division's first
  eligible entry in the official 24-second standings. They use the same listed files and wall-time and memory limits
  as axiom-smt, restricted to logics the entrant entered in 2026. Yices2's QF_Equality rows were rerun with axiom-smt in
  the same session; the other winners were measured in a separate session. The core allocations above still differ.
- The **first score** columns retain the earlier family comparison. Yices2 is local; other entries there come from
  official per-file results under the 24-second view and carry the label **official result, other hardware,
  indicative**. Those official values do not feed the current headline or chart. Local winner measurements do not
  silently replace this earlier comparison.

The local roster is Yices2, Bitwuzla, Bitwuzla-MachBV, cvc5, cvc5-cvc5-xyz, QiuQi, SMTInterpol, Z3-alpha2, Z3-GEX,
Z3-Noodler and Z3-Z3++. A point's `divisions` and `official_24s_winner` fields distinguish additional local entrants
from official division winners. Each point pins its binary and source archive hashes and its actual entry name;
[solvers.toml](../bench/solvers.toml) also identifies the Yices2 submission version and build date.

The first-score roster selects one entry per family by highest total official 24-second points. It strips `-base` and
`-debug` suffixes, groups `Bitwuzla-*` with Bitwuzla, `cvc5-cvc5-xyz` with cvc5, and `OpenSMT-SMTS-seq` with OpenSMT.
Other entry names remain separate. The complete roster and source values are in the
[official division rows](../bench/official/2026/sq-24s-divisions.tsv). The roster includes entries the competition did
not rank: `z3-BooledASS-base`, for example, is non-competing. The best compared solver can therefore differ from the
official winner. Tables use 2026 entry names rather than inferred upstream versions.

For QF_Equality, the rerun entrant's mean CPU total across repetitions is divided by its reference total on the same
files. A ratio outside the inclusive 0.85–1.15 band flags drift and suppresses the timing claim. The QF_UF lead sentence
also requires axiom-smt to decide the entire logic and beat the rerun entrant on both CPU and wall time in every
repetition, with no wrong or disputed QF_Equality answer and no `comparison-void` flag.

An optional `capture_score.py export --winner-check ENTRY:DIVISION` check binds a same-session winner rerun to its
separate-session reference: identical binary, archive, arguments, core allocation, spec, machine and file set. Its drift
ratio uses correctly decided reference files taking 0.5–20 CPU seconds, inclusive; it also records an all-files ratio.
An out-of-band `winner-drift` flag suppresses winner headline claims and hollows the all-divisions chart mark. The raw
rerun rows remain evidence and can dispute an answer; they never replace the winner's separate-session score. The
README discloses a winner check only when the selected full data point carries one.

The local-winner export also checks each division for launch or compatibility failures on files the entrant decided
officially within 24 seconds. If more than 1% of those files crash, error or give the opposite answer locally, that
division receives a `fallback:DIVISION` flag. Unknowns and timeouts alone do not trigger this rule. The exporter retains
the raw rows; the current renderer does not enforce a switch to official values for this flag. Such a flagged
comparison needs investigation before it can support a local-winner claim.

## Answer checking and outcomes

The Answer Certifier checks candidate SAT models against the original assertions before printing, in every build.
The benchmarked `certify` build also checks UNSAT evidence. The UNSAT Evidence Level varies by route: some refutations
are checked in full; others check theory lemmas while trusting learned Boolean clauses. A failed check yields
`unknown` or an error. This internal check is separate from checking exported models with Dolmen: current benchmark
SAT rows say `model=unchecked`, and the README discloses that external model checking has not run.

Rows retain the logical answer, execution end, expected status, verdict, model-check status, CPU and wall time, and
peak memory. Verdicts mean:

| Verdict       | Meaning                                                                                                                                                     |
| ------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `correct`     | The answer agrees with a known `:status`.                                                                                                                   |
| `wrong`       | It contradicts a known `:status`.                                                                                                                           |
| `disputed`    | With no known status, axiom-smt contradicts a locally run compared solver.                                                                                  |
| `unconfirmed` | A `sat` or `unsat` answer has no known status and no applicable contradiction. It counts as decided under the scoring rules, not as independently verified. |
| `undecided`   | No completed `sat` or `unsat` answer.                                                                                                                       |

Under the D14 rule, a wrong or disputed axiom-smt answer in any repetition counts against that file until settled,
including disagreements found in raw winner-check reruns. The division gets the wrong-answer penalty; the file is not
quietly removed. `bench/wrong-answers.toml`, when present, records such axiom-smt cases, and rendering refuses an
unregistered one. Compared-solver wrong answers remain visible with **wrong answer (official rules applied)** and a
link to their rows. Report a possible contradiction through the
[wrong-answer form](https://github.com/BuildCoherence/axiom-smt/issues/new?template=wrong-answer.yml).

The support table counts repetition 1 outcomes. Its merged “not decided” column includes unknowns, timeouts, memory
exhaustion and crashes or errors; the row's `answer` and `end` fields retain that distinction. Support labels describe
the files run, not completeness for every formula in the logic. Model, core and push/pop cells come from the committed
[participation summary](../tools/submission/participations-evidence.tsv); “yes” means at least one validated result,
not complete support. The summary's referenced raw `cells/` payloads are not included in this repository.

## Recompute or rerun

With Python 3.11 or later, from the repository root:

```sh
python3 tools/bench/report.py --check
```

This verifies point row hashes and counts, recomputes the generated README blocks and chart, and compares them with
the committed outputs. It does not execute solvers or independently establish answer correctness. To write fresh
generated outputs after changing benchmark data, run `python3 tools/bench/report.py` without `--check`.

The scorer's separate official replay checks published division scores, errors and winners. Obtain the organizer
payloads named by [SOURCE.toml](../bench/official/2026/SOURCE.toml), plus the other track archives and standings needed
by the replay; then run:

```sh
python3 tools/bench/verify_best_overall_2026.py --help
python3 tools/bench/verify_best_overall_2026.py "$OFFICIAL_RESULTS"
```

A one-command `reproduce` is not implemented. A solver rerun needs the scrambled input bytes matching the list hashes,
the measured commit and features, and the exact entrant packages and arguments in the points. Raw capture journals,
binary archives and the full benchmark corpus are not bundled with the scored rows. Linux x86_64, Nix, cgroup v2
delegation and a user systemd session are needed by the benchmark runner. Start with its environment and the available
commands:

```sh
nix develop .#bench
python3 tools/bench/materialize_2026_selection.py --help
python3 tools/bench/qfe_session.py run --help
python3 tools/bench/qfe_session.py summary --help
python3 tools/bench/capture_score.py verify --help
python3 tools/bench/capture_score.py export --help
```

`materialize_2026_selection.py` reconstructs the official selection from organizer metadata and benchmark archives;
scrambling and matching the Measurement Spec's sample hashes are additional steps. `qfe_session.py run` measures a
configured same-session comparison on prepared inputs, and `summary` reads its verified results. The capture tools
verify and export retained full-campaign evidence. These are separate tools, not an automated reconstruction of an
arbitrary historical point. Do not treat an upstream solver with a similar version string as the pinned binary.

## History

Measurements in this imported repository begin with the recorded data points below. There is no reconstructed
pre-import performance curve. Data points and their row files are add-only. Corrections belong in
`bench/corrections.toml` when needed, identifying the old point and its replacement or retraction; old evidence stays
listed. Comparisons across different specs, machines or solver rosters need a break in the series, not a conversion
factor. Scoped QF_Equality reruns update that division in the latest view but do not create a new full-suite chart mark.

The following inventory is generated from every committed point JSON, including any corrected point. It is a snapshot;
`report.py --check` currently checks the README and chart, not this inventory. Rebuild it when points change.

<!-- generated:data_points -->

| Data point                                                                                                                                     | Kind / scope                                                                              |                                                                                          Rows | Flags / correction                |
| ---------------------------------------------------------------------------------------------------------------------------------------------- | ----------------------------------------------------------------------------------------- | --------------------------------------------------------------------------------------------: | --------------------------------- |
| [20261128T023756Z-sq2026-24s-yices2-a643da127cec](../bench/points/2026/20261128T023756Z-sq2026-24s-yices2-a643da127cec.json)                   | reference: full selection                                                                 |        [12148](../bench/points/2026/20261128T023756Z-sq2026-24s-yices2-a643da127cec.rows.tsv) | none                              |
| [20261128T031253Z-sq2026-24s-8238d8f1ed4d](../bench/points/2026/20261128T031253Z-sq2026-24s-8238d8f1ed4d.json)                                 | axiom: full selection                                                                     |               [19168](../bench/points/2026/20261128T031253Z-sq2026-24s-8238d8f1ed4d.rows.tsv) | models-unchecked, official-bridge |
| [20261128T223206Z-sq2026-24s-8238d8f1ed4d-qfe](../bench/points/2026/20261128T223206Z-sq2026-24s-8238d8f1ed4d-qfe.json)                         | axiom: QF_Equality                                                                        |            [8424](../bench/points/2026/20261128T223206Z-sq2026-24s-8238d8f1ed4d-qfe.rows.tsv) | models-unchecked                  |
| [20261129T023041Z-sq2026-24s-bitwuzla-71d4f8b7b245](../bench/points/2026/20261129T023041Z-sq2026-24s-bitwuzla-71d4f8b7b245.json)               | reference: Bitvec, FPArith, QF_Equality+Bitvec, QF_FPArith                                |       [2400](../bench/points/2026/20261129T023041Z-sq2026-24s-bitwuzla-71d4f8b7b245.rows.tsv) | none                              |
| [20261129T023041Z-sq2026-24s-cvc5-4c62d48fee2f](../bench/points/2026/20261129T023041Z-sq2026-24s-cvc5-4c62d48fee2f.json)                       | reference: Equality+LinearArith, Equality+MachineArith, Equality+NonLinearArith           |           [1800](../bench/points/2026/20261129T023041Z-sq2026-24s-cvc5-4c62d48fee2f.rows.tsv) | none                              |
| [20261129T023041Z-sq2026-24s-cvc5-cvc5-xyz-fda36b8a9b06](../bench/points/2026/20261129T023041Z-sq2026-24s-cvc5-cvc5-xyz-fda36b8a9b06.json)     | reference: Equality, Equality+LinearArith, Equality+MachineArith, QF_Datatypes            |  [2344](../bench/points/2026/20261129T023041Z-sq2026-24s-cvc5-cvc5-xyz-fda36b8a9b06.rows.tsv) | none                              |
| [20261129T023041Z-sq2026-24s-qiuqi-c9b1447d14d6](../bench/points/2026/20261129T023041Z-sq2026-24s-qiuqi-c9b1447d14d6.json)                     | reference: QF_LinearIntArith                                                              |           [600](../bench/points/2026/20261129T023041Z-sq2026-24s-qiuqi-c9b1447d14d6.rows.tsv) | none                              |
| [20261129T023041Z-sq2026-24s-z3-alpha2-cd15a4e26b56](../bench/points/2026/20261129T023041Z-sq2026-24s-z3-alpha2-cd15a4e26b56.json)             | reference: Arith, QF_Equality+NonLinearArith, QF_NonLinearIntArith, QF_NonLinearRealArith |      [2400](../bench/points/2026/20261129T023041Z-sq2026-24s-z3-alpha2-cd15a4e26b56.rows.tsv) | none                              |
| [20261129T023041Z-sq2026-24s-z3-z3-f7ce938d2647](../bench/points/2026/20261129T023041Z-sq2026-24s-z3-z3-f7ce938d2647.json)                     | reference: QF_Datatypes                                                                   |           [544](../bench/points/2026/20261129T023041Z-sq2026-24s-z3-z3-f7ce938d2647.rows.tsv) | none                              |
| [20261129T023043Z-sq2026-24s-z3-noodler-227edac69c70](../bench/points/2026/20261129T023043Z-sq2026-24s-z3-noodler-227edac69c70.json)           | reference: QF_Strings                                                                     |      [600](../bench/points/2026/20261129T023043Z-sq2026-24s-z3-noodler-227edac69c70.rows.tsv) | none                              |
| [20261129T023045Z-sq2026-24s-bitwuzla-machbv-af8057e779f6](../bench/points/2026/20261129T023045Z-sq2026-24s-bitwuzla-machbv-af8057e779f6.json) | reference: QF_Bitvec                                                                      | [600](../bench/points/2026/20261129T023045Z-sq2026-24s-bitwuzla-machbv-af8057e779f6.rows.tsv) | none                              |
| [20261129T035452Z-sq2026-24s-smtinterpol-4fafde1f23d1](../bench/points/2026/20261129T035452Z-sq2026-24s-smtinterpol-4fafde1f23d1.json)         | reference: QF_Equality+LinearArith                                                        |     [600](../bench/points/2026/20261129T035452Z-sq2026-24s-smtinterpol-4fafde1f23d1.rows.tsv) | cores-4                           |
| [20261129T035452Z-sq2026-24s-z3-gex-55ab90f2102e](../bench/points/2026/20261129T035452Z-sq2026-24s-z3-gex-55ab90f2102e.json)                   | reference: Arith, QF_NonLinearIntArith, QF_NonLinearRealArith                             |         [1800](../bench/points/2026/20261129T035452Z-sq2026-24s-z3-gex-55ab90f2102e.rows.tsv) | cores-4                           |
| [20261201T001630Z-sq2026-24s-yices2-a643da127cec](../bench/points/2026/20261201T001630Z-sq2026-24s-yices2-a643da127cec.json)                   | reference: QF_Equality                                                                    |         [1404](../bench/points/2026/20261201T001630Z-sq2026-24s-yices2-a643da127cec.rows.tsv) | none                              |
| [20261201T001757Z-sq2026-24s-d56d0419047e](../bench/points/2026/20261201T001757Z-sq2026-24s-d56d0419047e.json)                                 | axiom: full selection                                                                     |               [19168](../bench/points/2026/20261201T001757Z-sq2026-24s-d56d0419047e.rows.tsv) | models-unchecked, official-bridge |
| [20261201T020257Z-sq2026-24s-d56d0419047e-qfe](../bench/points/2026/20261201T020257Z-sq2026-24s-d56d0419047e-qfe.json)                         | axiom: QF_Equality                                                                        |            [8424](../bench/points/2026/20261201T020257Z-sq2026-24s-d56d0419047e-qfe.rows.tsv) | models-unchecked                  |

<!-- end:data_points -->
