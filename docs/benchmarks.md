# Benchmark methods

The README reports local measurements on the SMT-COMP 2026 Single Query selection. axiom-smt did not enter that
competition. These measurements use its 24-second scoring view, with a fixed sample in most divisions; they are not
official standings. The [2026 rules](https://smt-comp.github.io/2026/rules.pdf) and
[official results](https://smt-comp.github.io/2026/results/) describe the competition.

## Held-out validation and verification

Two aggregate audit receipts record exact scores, confidence intervals, per-division and per-logic counts, solver pins,
and source-row SHA-256 hashes. The [Dec 27 receipt](../bench/audits/2026-12-27-heldout-audit.json) compares frozen
Dec 8 `383d941fec2f` and Dec 27 `47c3b8b43e07`; the
[Dec 3 receipt](../bench/audits/2026-12-03-scientific-hardening.json) compares frozen Nov 28 `8238d8f1ed4d` and Dec 3
`b2436a8c97b0`. All four builds use `certify`. Raw solver outputs and the benchmark corpus are not bundled with the
receipts. Audit results are separate from the fixed-sample points in the inventory below.

### Blind generalization, 2026-12-27

The sample has the same design as the Dec 3 one below: 4,405 paths across the 17 sampled divisions, stratified by logic
and drawn from the 33,673 paths outside the 12,148-file sample, with seed 20261227 for selection and scrambling. No path
or original file content overlaps the fixed sample. The launch method, limits and pairing are also the same.

| Files                    | Divisions |         Dec 8 points |        Dec 27 points |                 Gain | Fixed-sample gain, same weights |
| ------------------------ | --------: | -------------------: | -------------------: | -------------------: | ------------------------------: |
| All 4,405                |        17 | 25.12 [24.53, 25.70] | 32.90 [32.32, 33.49] | +7.78 [+7.37, +8.19] |                           +7.39 |
| 3,141 never drawn before |        14 | 21.32 [20.57, 22.07] | 26.26 [25.52, 27.00] | +4.94 [+4.44, +5.44] |                           +6.28 |

The Dec 3 sample had already drawn 1,264 of these files, including every one in Bitvec, QF_Equality+NonLinearArith and
QF_LinearRealArith. The second row leaves them out, so it covers the other 14 divisions, and its point totals are not
comparable with the first row. The gain differs from the fixed-sample gain by +0.40 [-0.17, +0.97] on all files and by
-1.34 [-1.96, -0.72] on the never-drawn files. In the first row, 2.29 points of the gain come from Bitvec (8 files) and
QF_Equality+NonLinearArith (31 files), where the few files outside the fixed sample stand for a whole division.

The full 45,821-file population forecast moves from 30.77 [30.33, 31.22] to **38.02 [37.57, 38.47]**, a gain of
+7.25 [+6.94, +7.55]. It is built as described below and uses all 4,405 files. The fixed sample alone gives 39.36
[38.98, 39.74]. There were no wrong or disputed answers. Two Dec 8 and 34 Dec 27 scored answers have no known or
published reference answer.

### Full-division comparisons, 2026-12-27

axiom-smt `47c3b8b43e07` and the 2026 winner ran on all 8,166 files of Arith, Bitvec, Equality, FPArith, QF_FPArith and
QF_LinearIntArith. The [README table](../README.md#status) gives the results, and the `census` points in the inventory
below hold the rows. Each file ran as a pair on the same cores in random order, with the usual limits and inputs. Every
solver had one core except Z3-GEX, which had four, as in its other runs here.

axiom-smt is credited only with answers confirmed by a known status or by a compared solver's answer on the same input
bytes; the winner is credited with all its solves in the logics it entered. axiom-smt beats the winner in Arith, Bitvec,
Equality and QF_LinearIntArith, and ties Bitwuzla in FPArith and QF_FPArith. If agreement with a published SMT-COMP
answer also counts as confirmation, FPArith becomes 1,131 vs. 1,086 and QF_FPArith 1,405 vs. 1,370. Of axiom-smt's
QF_FPArith solves, 15 are in QF_UFFPDTNIRA, which Bitwuzla did not enter. No solver gave a wrong or disputed answer.

Some leads depend on one benchmark family. Counting published answers as confirmation, axiom-smt leads Arith by 90
solves, with a lead of 104 on the 120 files of `LIA/20250213-Frobenius`; on the other 1,135 files Z3-GEX leads by 14.
Without its most favorable family, axiom-smt leads by 4 in Bitvec, 10 in QF_LinearIntArith and 28 in Equality.

The one-core session was interrupted twice and resumed from completed pairs. In 95 pairs, a one-core run's wall time
exceeded its CPU time by more than half a second; other work was loading the machine for some of them. Leaving those
pairs out keeps all four leads and puts axiom-smt one solve ahead in FPArith and in QF_FPArith.

### Blind generalization, 2026-12-03

A deterministic logic-stratified sample contains 4,405 paths across all 17 sampled divisions, drawn from 33,673 paths
unseen in the original 12,148-file sample. Both selection and the pinned official scrambler use fresh seed 20261203.
Path overlap is zero. Two files have original bytes identical to training files, leaving 4,403 with new original bytes;
path disjointness does not establish semantic novelty. The frozen solvers ran in randomized interleaved pairs on the
same physical core, with direct BenchExec launches, one core each, 24 seconds scored, 25 seconds to kill, and 8 GiB.

| Comparison                           |        Nov 28 points |         Dec 3 points |                  Gain |
| ------------------------------------ | -------------------: | -------------------: | --------------------: |
| Blind target, 17 divisions           | 13.71 [13.20, 14.22] | 23.32 [22.77, 23.87] | +9.62 [+9.16, +10.07] |
| Full 45,821-file population forecast | 18.77 [18.36, 19.18] | 27.94 [27.52, 28.35] |  +9.17 [+8.82, +9.51] |

The original in-sample gain reweighted to the same unseen-logic weights is +9.48 points. Blind scores use those unseen
weights and the official full-division logarithmic weights. The full-population forecast combines historical seen
outcomes with estimates of the unseen remainder and adds the two historical census divisions; it is not a fresh
45,821-file measurement. Brackets are approximate 95% finite-population sampling intervals, with within-file covariance
for gains. They exclude timing, session, scramble and answer-correctness uncertainty. The blind run had zero wrong
answers, zero disputes and zero raw-response contradictions. Scores include one Nov 28 and four Dec 3 decisions without
known or published reference truth; zero observed contradictions does not independently confirm those answers.

The timeout check used 600 of these blind paths: 100 each from FPArith, QF_FPArith, QF_NonLinearRealArith,
QF_NonLinearIntArith, QF_Strings and Arith. Both solvers ran with a 60-second scoring limit and 65-second kill allowance;
the table counts answers completed by each wall-time cutoff within those runs.

| Cutoff     | Nov 28 decided / 600 | Dec 3 decided / 600 |
| ---------- | -------------------: | ------------------: |
| 10 seconds |                  235 |                 440 |
| 24 seconds |                  247 |                 455 |
| 60 seconds |                  260 |                 465 |

Dec 3 leads in every one of the six divisions at every cutoff. No 24-second cliff was observed in this subset; this
does not prove its absence on every FP input. Wrong and disputed counts remain zero.

### Complete FPArith comparison, 2026-12-03

All 1,178 FPArith files, including the original 600 and 578 unseen paths, ran against pinned Bitwuzla 0.9.1-dev in the
same session, with randomized interleaving and the direct-launch limits above. All original input hashes are distinct.
Corroboration means agreement with a known status, a published reference answer, or the paired reference answer.

| Logic     |     Files | axiom-smt corroborated | Bitwuzla corroborated |
| --------- | --------: | ---------------------: | --------------------: |
| BVFP      |       208 |                    190 |                   203 |
| BVFPLRA   |       266 |                    253 |                   266 |
| FP        |       664 |                    611 |                   582 |
| FPLRA     |        40 |                     33 |                    36 |
| **Total** | **1,178** |              **1,087** |             **1,087** |

The full division is an exact corroborated tie: **2.614983 points each** under
`log10(1178) × (decided / 1178)²`. Pure FP leads by 29 solves; BVFP and BVFPLRA trail by 13 each, and FPLRA by three.
Including nine uncorroborated unknown-status answers gives axiom-smt 1,096 solves and 2.658465 points against
Bitwuzla's 1,087 and 2.614983. Those nine do not establish a corroborated win. Both variants have zero wrong or disputed
answers. With them excluded, both solve 1,050 files, each solves 37 exclusively, and neither solves 54.

In the Dec 3 measurement, QF_Datatypes was also a full census, 544/544 files (axiom-smt trails Z3-Z3++ on QF_DT alone, 249/344 vs. 315/344 scored
solves; its division lead comes from 199/200 QF_UFDT solves, which Z3-Z3++ did not enter). The division-level lead does
not imply a lead on pure QF_DT.

### External model and answer checks

Exactly 3,785 unique SAT paths from the Dec 3 capture were replayed for models. Official SMT-COMP Dolmen validated
**2,942/2,942 supported emitted models**, with **zero invalid**: 2,916 non-string QF models plus 26 valid models in
inputs labeled `FP`, out of 27 emitted in that logic. These cases do not establish quantified-model support.
Dolmen refused another 522 emitted models with `E:fo-model` in non-QF logics. The other 321 paths emitted no model:
319 string-route replays answered SAT but failed to emit one, and two replays answered unknown.

The initial pass had 2,940 valid models. Two QF_BV/QF_RDL cases initially exhausted the native stack; both validated
after applying the official launcher's stack-limit setting to the unchanged input/model pairs. Thus the final count is
2,942 valid and 522 unsupported.
Model emission used ModelValidation mode, whose checking route differs from certified SingleQuery; these are artifact
replays, not claims that identical solver routes ran. Unsupported or missing models are not external validations.

All ten previously unconfirmed answers received independent Bitwuzla, cvc5 and Z3 checks: 30 initial attempts at 300
seconds plus six retries at 600 seconds, for 36 total. There were **zero contradictions**, but none independently
confirmed an answer; all ten remain unconfirmed. The three UF models were also unsupported by Dolmen. These external
checks do not silently promote the model status in the original committed capture rows.

## Selection, limits and scoring

The Measurement Spec is [sq2026-24s](../bench/specs/sq2026-24s.toml). Its
[file list](../bench/specs/sq2026-24s.tsv) records division, logic, path, scrambled input SHA-256 and expected status.
It includes every QF_Equality file (QF_UF and QF_AX) and every QF_Datatypes file. Each other division has a seeded sample
of 600 files, stratified by logic: at least the smaller of 10 and the logic's size, with the rest allocated in proportion
to official scored logic sizes. The seed is 22731074. Inputs come from SMT-LIB 2025 and use the pinned official
scrambler, revision `2f2dbcd`, with `-term_annot pattern -seed 22731074`.

The [2026-12-27 point](../bench/points/2026/20261227T140259Z-sq2026-24s-47c3b8b43e07.json) measures commit `47c3b8b43e07` with `certify`. It used 12 concurrent one-core runs, compared with 18 in the earlier full-suite points, to preserve memory headroom on the shared machine. The fixed file list, scrambled inputs, and per-file limits are unchanged.

An answer must finish within 24 seconds of wall time to score. The runner kills at 25 seconds, allows 25 CPU seconds
per allocated core and limits memory to 8 GiB per run. axiom-smt uses one core; SMTInterpol and Z3-GEX have four cores
per run, and the other locally measured entrants have one. The extra second is a kill allowance, not extra scoring
time. Timeouts, memory exhaustion, crashes, errors and unanswered files do not count as decided. The time and memory
budgets apply to each file; the sample is fixed, rather than extended until a desired score is reached.

An answer printed during a timeout, memory exhaustion or crash earns no solve. The importer retains the raw output
for contradiction checks and requires matching failed adapter status and valid resource accounting. A wrong or
disputed raw axiom-smt answer still incurs the division penalty, including when the execution did not complete.

The [Best Overall Scorer](../tools/bench/best_overall_score.py) applies the 2026 scoring rules. In a division of size
`N`, points are `decided_share² × log10(N)`, or `−2 × log10(N)` after a scored wrong answer. For a sampled division,
the decided count is estimated by multiplying each logic's observed decided fraction by its official scored size and
summing across logics. The denominator and logarithmic weight remain the full official division size. Scores from
full divisions are exact counts; sampled scores and the all-division total are labeled estimates.

Brackets give approximate 95% confidence intervals for file sampling. Each logic contributes its sample variance
with finite-population correction; division intervals transform the clipped decided-share interval through the squared
score. Total intervals use the delta method and sum independent logic-stratum variances. A census has zero sampling
variance; a non-census stratum with one observation has no estimable interval. These normal approximations can be
unreliable for sparse or constant samples and cover neither timing variation nor correctness uncertainty.

A sampled division earns headline "beats" wording only when its paired score-gain interval excludes zero and the
advantage survives excluding uncorroborated answers. Pairing requires identical input paths and SHA-256 hashes and
uses covariance between solvers on each file. A full-division comparison needs no sampling interval, but still excludes
uncorroborated answers for this claim. A higher estimate alone remains labeled a higher sampled estimate.
The headline also requires a positive lower bound from a distribution-free paired decided-share interval. For logic
weights `W_h`, its margin is `sqrt(log(40) / 2 × sum(4 × W_h² / n_h))`, summing non-census strata only. Each paired
contribution lies in `[-1, 1]`; independent strata and
[Hoeffding's inequality for sampling without replacement, Theorems 2 and 4](https://www.cs.rpi.edu/academics/courses/spring06/random/hoefding.pdf)
give this conservative two-sided 95% bound. Score ordering has the same sign as decided-share ordering. This extra
check protects sparse and constant samples; it is separate from the displayed approximate Wald/delta intervals. Bounds
apply per division, conditional on fixed file outcomes, without a simultaneous guarantee across divisions. See
[NIST's discussion of small-sample and boundary intervals](https://www.itl.nist.gov/div898/handbook/prc/section2/prc241.htm).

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
  The full-division table uses the winner rows in its own `census` points instead.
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
SAT rows say `model=unchecked`. Separate external validation does not change these committed row records.

Rows retain the logical answer, execution end, expected status, verdict, model-check status, CPU and wall time, and
peak memory. Verdicts mean:

| Verdict       | Meaning                                                                                                                                                     |
| ------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `correct`     | The answer agrees with a known `:status`.                                                                                                                   |
| `wrong`       | It contradicts a known `:status`.                                                                                                                           |
| `disputed`    | With no known status, axiom-smt contradicts a completed reference answer in any committed local point on the same path and input SHA-256.                   |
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

Cross-checks use all committed local reference points, including answers beyond the headline's 24-second scoring
limit. Contradictions remain evidence even when a reference answer earns no score. Unknowns, refusals, failed runs,
and different input bytes do not corroborate or dispute an answer.

The runner records a clean `unsupported` response as `end=unsupported`. For an ambiguous `(error "command failed")`
response, it requires a separate native probe of the same binary and declared logic to explicitly confirm an
unsupported-logic diagnostic. The probe's input, output, binary hash, and timing are retained separately from the
measured run. A generic error on a supported logic remains an error; resource and cleanup failures retain priority.
Unsupported outcomes render as `refused` and supply no logical answer.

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
factor. A `census` point covers every file of one division for axiom-smt and the 2026 winner. It feeds the full-division
table and leaves the sampled scores unchanged. Scoped QF_Equality reruns update that division in the latest view but do
not create a new full-suite chart mark.

The following inventory is generated from every committed point JSON, including any corrected point.
`report.py --check` verifies this inventory alongside the README and SVGs; regenerate them when points change.

<!-- generated:data_points -->

| Data point                                                                                                                                                     | Kind / scope                                                                              |                                                                                                   Rows | Flags / correction                |
| -------------------------------------------------------------------------------------------------------------------------------------------------------------- | ----------------------------------------------------------------------------------------- | -----------------------------------------------------------------------------------------------------: | --------------------------------- |
| [20261128T023756Z-sq2026-24s-yices2-a643da127cec](../bench/points/2026/20261128T023756Z-sq2026-24s-yices2-a643da127cec.json)                                   | reference: full selection                                                                 |                 [12148](../bench/points/2026/20261128T023756Z-sq2026-24s-yices2-a643da127cec.rows.tsv) | none                              |
| [20261128T031253Z-sq2026-24s-8238d8f1ed4d](../bench/points/2026/20261128T031253Z-sq2026-24s-8238d8f1ed4d.json)                                                 | axiom: full selection                                                                     |                        [19168](../bench/points/2026/20261128T031253Z-sq2026-24s-8238d8f1ed4d.rows.tsv) | models-unchecked, official-bridge |
| [20261128T223206Z-sq2026-24s-8238d8f1ed4d-qfe](../bench/points/2026/20261128T223206Z-sq2026-24s-8238d8f1ed4d-qfe.json)                                         | axiom: QF_Equality                                                                        |                     [8424](../bench/points/2026/20261128T223206Z-sq2026-24s-8238d8f1ed4d-qfe.rows.tsv) | models-unchecked                  |
| [20261129T023041Z-sq2026-24s-bitwuzla-71d4f8b7b245](../bench/points/2026/20261129T023041Z-sq2026-24s-bitwuzla-71d4f8b7b245.json)                               | reference: Bitvec, FPArith, QF_Equality+Bitvec, QF_FPArith                                |                [2400](../bench/points/2026/20261129T023041Z-sq2026-24s-bitwuzla-71d4f8b7b245.rows.tsv) | none                              |
| [20261129T023041Z-sq2026-24s-cvc5-4c62d48fee2f](../bench/points/2026/20261129T023041Z-sq2026-24s-cvc5-4c62d48fee2f.json)                                       | reference: Equality+LinearArith, Equality+MachineArith, Equality+NonLinearArith           |                    [1800](../bench/points/2026/20261129T023041Z-sq2026-24s-cvc5-4c62d48fee2f.rows.tsv) | none                              |
| [20261129T023041Z-sq2026-24s-cvc5-cvc5-xyz-fda36b8a9b06](../bench/points/2026/20261129T023041Z-sq2026-24s-cvc5-cvc5-xyz-fda36b8a9b06.json)                     | reference: Equality, Equality+LinearArith, Equality+MachineArith, QF_Datatypes            |           [2344](../bench/points/2026/20261129T023041Z-sq2026-24s-cvc5-cvc5-xyz-fda36b8a9b06.rows.tsv) | none                              |
| [20261129T023041Z-sq2026-24s-qiuqi-c9b1447d14d6](../bench/points/2026/20261129T023041Z-sq2026-24s-qiuqi-c9b1447d14d6.json)                                     | reference: QF_LinearIntArith                                                              |                    [600](../bench/points/2026/20261129T023041Z-sq2026-24s-qiuqi-c9b1447d14d6.rows.tsv) | none                              |
| [20261129T023041Z-sq2026-24s-z3-alpha2-cd15a4e26b56](../bench/points/2026/20261129T023041Z-sq2026-24s-z3-alpha2-cd15a4e26b56.json)                             | reference: Arith, QF_Equality+NonLinearArith, QF_NonLinearIntArith, QF_NonLinearRealArith |               [2400](../bench/points/2026/20261129T023041Z-sq2026-24s-z3-alpha2-cd15a4e26b56.rows.tsv) | none                              |
| [20261129T023041Z-sq2026-24s-z3-z3-f7ce938d2647](../bench/points/2026/20261129T023041Z-sq2026-24s-z3-z3-f7ce938d2647.json)                                     | reference: QF_Datatypes                                                                   |                    [544](../bench/points/2026/20261129T023041Z-sq2026-24s-z3-z3-f7ce938d2647.rows.tsv) | none                              |
| [20261129T023043Z-sq2026-24s-z3-noodler-227edac69c70](../bench/points/2026/20261129T023043Z-sq2026-24s-z3-noodler-227edac69c70.json)                           | reference: QF_Strings                                                                     |               [600](../bench/points/2026/20261129T023043Z-sq2026-24s-z3-noodler-227edac69c70.rows.tsv) | none                              |
| [20261129T023045Z-sq2026-24s-bitwuzla-machbv-af8057e779f6](../bench/points/2026/20261129T023045Z-sq2026-24s-bitwuzla-machbv-af8057e779f6.json)                 | reference: QF_Bitvec                                                                      |          [600](../bench/points/2026/20261129T023045Z-sq2026-24s-bitwuzla-machbv-af8057e779f6.rows.tsv) | none                              |
| [20261129T035452Z-sq2026-24s-smtinterpol-4fafde1f23d1](../bench/points/2026/20261129T035452Z-sq2026-24s-smtinterpol-4fafde1f23d1.json)                         | reference: QF_Equality+LinearArith                                                        |              [600](../bench/points/2026/20261129T035452Z-sq2026-24s-smtinterpol-4fafde1f23d1.rows.tsv) | cores-4                           |
| [20261129T035452Z-sq2026-24s-z3-gex-55ab90f2102e](../bench/points/2026/20261129T035452Z-sq2026-24s-z3-gex-55ab90f2102e.json)                                   | reference: Arith, QF_NonLinearIntArith, QF_NonLinearRealArith                             |                  [1800](../bench/points/2026/20261129T035452Z-sq2026-24s-z3-gex-55ab90f2102e.rows.tsv) | cores-4                           |
| [20261201T001630Z-sq2026-24s-yices2-a643da127cec](../bench/points/2026/20261201T001630Z-sq2026-24s-yices2-a643da127cec.json)                                   | reference: full selection                                                                 |                  [1404](../bench/points/2026/20261201T001630Z-sq2026-24s-yices2-a643da127cec.rows.tsv) | none                              |
| [20261201T001757Z-sq2026-24s-d56d0419047e](../bench/points/2026/20261201T001757Z-sq2026-24s-d56d0419047e.json)                                                 | axiom: full selection                                                                     |                        [19168](../bench/points/2026/20261201T001757Z-sq2026-24s-d56d0419047e.rows.tsv) | models-unchecked, official-bridge |
| [20261201T020257Z-sq2026-24s-d56d0419047e-qfe](../bench/points/2026/20261201T020257Z-sq2026-24s-d56d0419047e-qfe.json)                                         | axiom: QF_Equality                                                                        |                     [8424](../bench/points/2026/20261201T020257Z-sq2026-24s-d56d0419047e-qfe.rows.tsv) | models-unchecked                  |
| [20261203T105138Z-sq2026-24s-yices2-a643da127cec](../bench/points/2026/20261203T105138Z-sq2026-24s-yices2-a643da127cec.json)                                   | reference: full selection                                                                 |                  [1404](../bench/points/2026/20261203T105138Z-sq2026-24s-yices2-a643da127cec.rows.tsv) | none                              |
| [20261203T105306Z-sq2026-24s-b2436a8c97b0](../bench/points/2026/20261203T105306Z-sq2026-24s-b2436a8c97b0.json)                                                 | axiom: full selection                                                                     |                        [19168](../bench/points/2026/20261203T105306Z-sq2026-24s-b2436a8c97b0.rows.tsv) | models-unchecked, official-bridge |
| [20261203T123624Z-sq2026-24s-b2436a8c97b0-qfe](../bench/points/2026/20261203T123624Z-sq2026-24s-b2436a8c97b0-qfe.json)                                         | axiom: QF_Equality                                                                        |                     [8424](../bench/points/2026/20261203T123624Z-sq2026-24s-b2436a8c97b0-qfe.rows.tsv) | models-unchecked                  |
| [20261208T141948Z-sq2026-24s-yices2-a643da127cec](../bench/points/2026/20261208T141948Z-sq2026-24s-yices2-a643da127cec.json)                                   | reference: full selection                                                                 |                  [1404](../bench/points/2026/20261208T141948Z-sq2026-24s-yices2-a643da127cec.rows.tsv) | none                              |
| [20261208T142112Z-sq2026-24s-383d941fec2f](../bench/points/2026/20261208T142112Z-sq2026-24s-383d941fec2f.json)                                                 | axiom: full selection                                                                     |                        [19168](../bench/points/2026/20261208T142112Z-sq2026-24s-383d941fec2f.rows.tsv) | models-unchecked, official-bridge |
| [20261208T155405Z-sq2026-24s-z3-booledass-base-4f7324cf63c3](../bench/points/2026/20261208T155405Z-sq2026-24s-z3-booledass-base-4f7324cf63c3.json)             | reference: full selection                                                                 |      [12148](../bench/points/2026/20261208T155405Z-sq2026-24s-z3-booledass-base-4f7324cf63c3.rows.tsv) | none                              |
| [20261208T172553Z-sq2026-24s-cvc5-4c62d48fee2f](../bench/points/2026/20261208T172553Z-sq2026-24s-cvc5-4c62d48fee2f.json)                                       | reference: full selection                                                                 |                   [12148](../bench/points/2026/20261208T172553Z-sq2026-24s-cvc5-4c62d48fee2f.rows.tsv) | none                              |
| [20261227T140132Z-sq2026-24s-yices2-a643da127cec](../bench/points/2026/20261227T140132Z-sq2026-24s-yices2-a643da127cec.json)                                   | reference: full selection                                                                 |                  [1404](../bench/points/2026/20261227T140132Z-sq2026-24s-yices2-a643da127cec.rows.tsv) | none                              |
| [20261227T140259Z-sq2026-24s-47c3b8b43e07](../bench/points/2026/20261227T140259Z-sq2026-24s-47c3b8b43e07.json)                                                 | axiom: full selection                                                                     |                        [19168](../bench/points/2026/20261227T140259Z-sq2026-24s-47c3b8b43e07.rows.tsv) | models-unchecked, official-bridge |
| [20261227T201916Z-sq2026-24s-47c3b8b43e07-census-bitvec](../bench/points/2026/20261227T201916Z-sq2026-24s-47c3b8b43e07-census-bitvec.json)                     | census: Bitvec                                                                            |           [1216](../bench/points/2026/20261227T201916Z-sq2026-24s-47c3b8b43e07-census-bitvec.rows.tsv) | models-unchecked                  |
| [20261227T201916Z-sq2026-24s-47c3b8b43e07-census-equality](../bench/points/2026/20261227T201916Z-sq2026-24s-47c3b8b43e07-census-equality.json)                 | census: Equality                                                                          |         [3368](../bench/points/2026/20261227T201916Z-sq2026-24s-47c3b8b43e07-census-equality.rows.tsv) | models-unchecked                  |
| [20261227T201916Z-sq2026-24s-47c3b8b43e07-census-fparith](../bench/points/2026/20261227T201916Z-sq2026-24s-47c3b8b43e07-census-fparith.json)                   | census: FPArith                                                                           |          [2356](../bench/points/2026/20261227T201916Z-sq2026-24s-47c3b8b43e07-census-fparith.rows.tsv) | models-unchecked                  |
| [20261227T201916Z-sq2026-24s-47c3b8b43e07-census-qffparith](../bench/points/2026/20261227T201916Z-sq2026-24s-47c3b8b43e07-census-qffparith.json)               | census: QF_FPArith                                                                        |        [2952](../bench/points/2026/20261227T201916Z-sq2026-24s-47c3b8b43e07-census-qffparith.rows.tsv) | models-unchecked                  |
| [20261227T201916Z-sq2026-24s-47c3b8b43e07-census-qflinearintarith](../bench/points/2026/20261227T201916Z-sq2026-24s-47c3b8b43e07-census-qflinearintarith.json) | census: QF_LinearIntArith                                                                 | [3930](../bench/points/2026/20261227T201916Z-sq2026-24s-47c3b8b43e07-census-qflinearintarith.rows.tsv) | models-unchecked                  |
| [20261227T224055Z-sq2026-24s-47c3b8b43e07-census-arith](../bench/points/2026/20261227T224055Z-sq2026-24s-47c3b8b43e07-census-arith.json)                       | census: Arith                                                                             |            [2510](../bench/points/2026/20261227T224055Z-sq2026-24s-47c3b8b43e07-census-arith.rows.tsv) | models-unchecked                  |

<!-- end:data_points -->
