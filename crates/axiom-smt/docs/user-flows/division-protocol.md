---
type: user-flow
provides:
  - "[Compare SMT solvers](../user-stories/compare-solvers.md)"
tested-by: best-overall-official-2026-replay, best-overall-splice-tests, smtcomp-2026-selection-materialization, smtcomp-2026-selection-negative-tests, reference-fleet-tests, reference-fleet-smoke, reference-x11-tests, reference-x11-official-smoke, division-admission-tests, division-admission-2025-inventory, division-gate-tests, division-pilot-tests, division-pilot-qf-uf-replay, division-sweep-tests, division-sweep-qf-uf-real-receipts
---

# Materialize, measure, and score SMT-COMP division outcomes

An SMT solver developer starts with the SMT-LIB 2025 release archives and the pinned SMT-COMP 2026 organizer files. The
developer runs commands from the workspace root. The developer runs `tools/bench/materialize_2026_selection.py` with
`--source-dir`, `--archive-root`, and a new
`--output` directory; `--fetch` can obtain the pinned organizer files. The command checks organizer hashes, selected
identities, published division counts, release archives, and each selected input byte before exposing
`selection-manifest.json` and `inputs/` under the output directory.

The manifest records source and selection hashes, each input hash, a deterministic development or holdout assignment,
and three fixed scrambler seeds. The raw selection retains unknown-status Single Query disagreements and marks them
unscored, so the developer can reproduce both exact inputs and published scoring populations. A missing, duplicate, or
changed organizer record or archive member, or a count mismatch, stops materialization without a final output directory.
The developer corrects the source evidence and reruns into a new output directory.

The developer prepares a job JSON file with absolute solver bindings, selected input paths and hashes, and one resource
envelope. The `tools/bench/reference_fleet.py` command accepts `--job`, an unused `--output` directory, and an
optional `--fleet` file. Its default fleet pins cvc5, Z3, OpenSMT, CaDiCaL, and Kissat. The command checks each binary
and input hash before launching a compatible SMT or CNF pair through the existing BenchExec runner.

The developer reads `summary.json` and each `qualification.json` beside the retained runner output. Records carry
binary, configuration, command, input, resource, and runtime hashes with execution status, logical answer, CPU time,
wall time, and peak memory. SMT-LIB and DIMACS results use separate answer and exit conventions. A missing or changed
pin records an unavailable or drift status without launching. An unsupported refusal, crash, timeout, or malformed
response has no logical answer. Ambiguous command errors retain `unsupported` only after the runner confirms the same
binary's declared-logic refusal in a separate native probe. A harness failure stops further launches. The command
rejects a reused output path. The developer corrects the binding or input evidence and starts a new job directory for
another attempt.

For a 2026 comparison, the developer also supplies `--selection-manifest` and `--published-source-dir`, and gives each
SMT case its selected `official_id`. The command checks the manifest's input hash and the five pinned organizer result
archives before running. It writes `published-reference.json` with each published row's source commit and hashes,
division coverage, unrepresented entrants and track gaps, and local comparison status. The fleet names cvc5 and Z3 as
breadth references, OpenSMT as an arithmetic specialist, and CaDiCaL and Kissat as separate X1 SAT references. Its
current single-answer SMT runner qualifies Single Query samples; the other 2026 tracks remain visible as gaps. A missing
or drifted local reference retains its distinct published result while the affected local division ranking stays
unverified pending a matched run. Changed official inputs or source archives reject the comparison before launch.

For a bounded limit comparison, the developer supplies selected Single Query candidate cases and invokes the same
command with `--x11 --max-cases N`, the selection manifest, and the pinned published source directory. The command
selects a deterministic sample across candidate divisions and their available published result and time strata. It runs
the same pinned cases and solvers at 60 and 1,200 second wall and CPU limits with the same cores and memory limit. The
developer reads `x11-calibration.json` and both retained `qualification.json` records for each pair. The report records
source row hashes, exact binary and input pins, resource identities, local answers and costs, sampled division orders,
inversions, published top entrant outcomes, and uncertainty. A missing top published standings entrant, a pin or runner
failure, an unknown selected status, or an unmatched pair leaves the affected division unverified. The bounded sample
does not establish a full competition ranking; the developer expands candidate coverage and reruns into a new output
directory when needed.

For a matched two-limit campaign, the developer runs `tools/bench/x11_campaign.py` with the selection
manifest, a selected-set file of QF_UF paths, the scrambled root, the scrambler binary, a seed, and a new unused
`--output`. The command replays the pinned scramble for every selected identity, verifies the output bytes, and writes
`transform-receipts.json` and `admission.json` with the selection and transform hashes and per-input statuses before any
solver launches. The developer then freezes the campaign through the coordinator's plan function with the pinned
reference fleet, the candidate and its build receipt, the cores, and the memory limit. The plan retains a
counterbalanced interleaved schedule running each selected member and solver at both the 60 and 1,200 second limits,
plus the published fallback rows admitted against original identities. The coordinator's campaign runner executes the
complete schedule in one pass, pinning each request's binary, input, and resource hashes through the existing BenchExec
supervisor, and writes `rows.tsv.gz`, a summary with the matched matrix, per-limit sequential, parallel, sat, unsat, and
24-second views, the pairwise orders at both limits with any inversion or tie transition and its per-instance witnesses,
and an independent score audit recomputed directly from the raw qualifications. A missing published leader, an unknown
selected status, a wrong answer, or an audit mismatch leaves the verified flag false and the affected ranking
unverified. A harness failure stops further launches; the developer reruns into a new output directory, which the runner
requires to be unused.

An SMT solver developer supplies the [Best Overall Scorer](../../../../docs/GLOSSARY.md#best-overall-scorer) with a JSON
file containing selected benchmark identities, division entrants, per-instance outcomes and resource limits. The
`tools/bench/best_overall_score.py` command reads that file and emits JSON standings. It does not launch
solvers.

The input names a solver's participation in each division, including whether the entrant is competitive and which
submitted base solver a derived entrant uses. Missing outcomes count as unsolved. The scorer removes unknown-status
Single Query and Parallel instances on which solvers sound on known-status inputs disagree. It counts correct answers,
errors and time under the relevant track rules, then computes a contribution for each competitive division and ranks
eligible entrants by total points and the time tie-break.

The developer may pass `--splice` with per-instance results to replace a solver's published outcomes. Model Validation
and Unsat Core splices require an explicit artifact validation class. Malformed or unvalidated artifacts receive no
credit; invalid artifacts count as errors. A splice may state an error probability for an illustrative risk-adjusted
score. The result leaves risk-adjusted points unset when a solved splice omits that probability; nominal official points
remain separate.

The developer inspects all eight principal Best Overall rankings, division contributions, error counts and winners in
the emitted standings. Published sat, unsat and 24-second views are also present where the track defines them. An
invalid identity, negative time, impossible answer count or unclassified spliced artifact stops scoring with an error. A
changed selection or outcome is scored through a new input file; the scorer does not alter retained results.

Before a division enters the competition configuration, the developer inventories the whole SMT-LIB 2025 release. The
`tools/bench/all_logic_admission.py freeze` command takes `--release-root`, `--organizer-dir` with the pinned
organizer files, the candidate `--binary`, and a new `--output` directory. It checks the release and organizer hashes,
records the 2026 tracks that selected each benchmark, probes which logics the candidate accepts at `set-logic`, and pins
the admission profile, the competition Dolmen, and the candidate in `protocol.json`.

The developer then runs `all_logic_admission.py run --output DIR --jobs N`. Each release archive splits into shards by
member order, and every archive member and every declared benchmark gets one row, including unsafe, duplicate,
undeclared, and missing members. A row records four independent axes. Source validity combines a lexical scan with
Dolmen typechecking: `valid`, `malformed`, `outside-declared-logic`, or `unadjudicated` when the two disagree, Dolmen
gives a diagnostic the tool does not recognize, or a budget ends. The command profile is `fits`, `outside`, or
`unadjudicated`; it follows the official scrambler, which rewrites `declare-const` to `declare-fun` and accepts only the
`set-option` pairs `:print-success false` and `:produce-unsat-cores true`. Candidate capability is `supported`,
`unsupported`, or `unadjudicated`. Execution is `complete`, `resource`, `harness`, or `unstarted`. Inputs in accepted
logics are prepared with `--capture-cli`, which never solves; a status line during preparation is a harness failure.
Preparation evidence does not count as solved admission. `summary.json` counts every row per logic and keeps every row
in the denominator.

A rerun continues unfinished shards only. An archive with a shard that exhausts its bounded attempts keeps its unread
declared rows as harness failures, and an unrun archive keeps them as unstarted. A changed candidate, inventory code,
profile, validator, organizer file, or archive stops the run before any launch.

The developer evaluates a division with `tools/bench/division_gate.py --input gate.json --output report.json`,
optionally taking the population from a complete inventory with `--inventory DIR`. The input names one track and
division, the predeclared error bound `p` with its event, method, confidence, population, and declaration time, the
retained runs, and the fuzz, certificate, and cross-mode receipts. A fuzz case whose classification names a wrong
answer, a disagreement, or an invalid model or value counts as a disagreement. A malformed or unsatisfying model fails
cross-mode consistency on every track; outside Model Validation, a Dolmen-valid model also checks a SAT answer. The
model path runs the competition's Dolmen with the competition's flags and the model on standard input, and classifies
its result as SMT-COMP does: exit 0 is a valid model whatever Dolmen warns, exit 2 a validator timeout, and any other
exit an unsatisfying model when Dolmen's final error line is `E:bad-model`, otherwise a parsing error. A parsing error
leaves the SAT answer unchecked, and the gate counts one from Dolmen's parse exit 3 as malformed. The command evaluates
the six [Division Entry Gate](../GLOSSARY.md#division-entry-gate) conditions independently. Each reports `pass`, `fail`,
or `incomplete` with reasons, evidence IDs, and required, scheduled, and finished counts; a broken receipt fails only
its own condition. The expected-value condition projects `s` over named strata, counting unsupported, unknown, and
missing outcomes as unsolved, and tests `s²(1−p) > 2p` in exact arithmetic. It fails when `p` is postdated, zero,
malformed, or below the bound implied by the independent originals; repeated seeds do not add trials. Coverage follows
the division's required logics, so a QF_UF-only population leaves QF_Equality incomplete. `division_entered` is true
only when all six conditions pass on evidence marked as a retained run; a fixture never enters, and a bounded pilot is
reported separately.

The developer checks the gate's pipeline on a bounded pilot before any division campaign. The
`tools/bench/division_pilot.py freeze` command takes the complete inventory, one `--scrambled SEED=ROOT` per
scrambler seed, the default and certify builds, and the declared `--p`. It picks four SAT and four UNSAT QF_UF originals
from distinct families by label hash, pins each scrambled input and both builds, and hashes the risk declaration in
`protocol.json` before any run. `division_pilot.py run` runs the default build once per original and seed under the 60
second sweep limit and the memory limit, reruns each UNSAT answer on the certify build, and validates each SAT model
through `full_corpus/model_validation.py`. A changed input or build is refused, logged in `ledger.jsonl`, and leaves no
receipt, so the entry stays missing. The developer plants faults with `fault-run`, `fault-model`, `core`, and
`bind-fuzz`, each writing a real run's evidence into its own directory under `faults/`. `division_pilot.py report`
evaluates the base receipts, or one named fault laid over them, and `division_pilot.py replay` re-derives every retained
report from the receipts and exits nonzero on any mismatch. With `--unsat-core-binary` at freeze,
`division_pilot.py candidate-cores` rewrites each UNSAT entry into the Unsat Core track's form, with the core option
after `:print-success`, every assertion named `smtcomp1`, `smtcomp2`, and so on, and `(get-unsat-core)` after
`(check-sat)`. It runs the unsat-core build with `--competition=unsat-core` and re-solves the returned core's assertions
with cvc5 and Z3. A response that is not one UNSAT core list is kept as an error receipt. A pilot never enters a
division: its report keeps `division_entered` false and states the pilot verdict separately. The component's structure
is recorded in the [division gate architecture](../../../../tools/bench/docs/architecture-division-gate.md).

Before a sweep that runs every row at every seed, the developer checks SMT-COMP's own scrambler with
`tools/bench/division_scramble.py validate`, passing `--scrambler`, `--originals`, one `--scrambled SEED=ROOT`
per retained seed root, and a new `--output` receipt. It runs `scrambler -term_annot pattern -seed SEED` with a 1 GiB
stack on each retained seed input's original and exits nonzero, naming each file, unless every byte matches.
`division_scramble.py scramble` takes the same roots for the three gate seeds, the complete `--inventory`, and the clean
`--validation` receipt; it writes each row's absent seed input into its seed root, re-checks any it finds, and keeps
each refusal as a receipt row, so the row's input stays absent.

For a division sweep on real receipts, the developer runs `tools/bench/division_sweep.py freeze` with the
complete inventory, `--originals` naming the root that holds each original file, one `--scrambled SEED=ROOT` per seed,
both builds, and the declared `--p`. The command pins every original of the logic, the three seed inputs of each row the
track selected, both builds, and the hashed risk declaration before any run; a missing input is pinned as absent and its
row stays in the denominator. With `--scrambler`, `--scrambler-validation`, and `--scramble-receipt`, it refuses a
validation that did not reproduce every file or a receipt from another scrambler, pins the scrambler's hash and both
receipts, and schedules every row at every seed. `division_sweep.py run` runs every pinned input once under the 60
second limit, one job per core: originals in plain `--competition` mode, because the track profile refuses their
`set-info` commands, and seed inputs in `--competition=single-query` mode. It then reruns each UNSAT answer on the
certify build and validates each SAT model through the model path, one validation per core. The first wrong answer, from
either build, stops every later launch and is logged in `ledger.jsonl`. With `--long-runs` at freeze, `run --stage long`
repeats each selected row's primary-seed input at the 1,200 second selection limit, and the gate reads those runs as the
selection-limit stage. With `--unsat-core-binary` and `--core-sample N`, freeze declares the first N selected UNSAT rows
in SHA-256 order of their identity. `run --stage cores` sends each through the Unsat Core track's path and re-solves the
returned core with cvc5 and Z3, all under the 1,200 second limit; a core either calls SAT stops the stage.
`division_sweep.py adopt-models --from DIR` takes an earlier sweep's model report only when it pins this sweep's default
build, the same input bytes, and the same Dolmen closure. `division_sweep.py bind-fuzz --ledger PATH` binds fuzz ledgers
whose every candidate run used the default build. `division_sweep.py report` evaluates the six conditions, counting a
wrong answer from any sweep run, and `division_sweep.py replay` re-derives the retained verdicts from the receipts.
