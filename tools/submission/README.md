---
type: sop
---

# Build an SMT-COMP submission archive

The solver maintainer prepares a reviewed source checkout, its revision, an offline prover toolchain, and an unused
output directory. The prepared revision needs one successful on-demand run of the CI workflow (`workflow_dispatch`),
which adds the BV product, two-worker, real-binary admission and eight-way build-receipt checks that relay pushes omit.
When hosted CI is unavailable, run `tools/gate/gate.py --full-matrix`, `python3 tools/publish/ci_checks.py weekly`, and
`python3 -m unittest test_bv_product` from `tools/bench`. Run the builder inside that toolchain; it needs Python 3.11 or
newer, Cargo, taskset, ldd, and readelf. The toolchain must target x86-64 GNU/Linux. No network access is used.

1. Regenerate [THIRD-PARTY-NOTICES.txt](THIRD-PARTY-NOTICES.txt) with
   `python3 /ABSOLUTE/CHECKOUT/tools/submission/notices.py --source-dir /ABSOLUTE/CHECKOUT --output /ABSOLUTE/CHECKOUT/tools/submission/THIRD-PARTY-NOTICES.txt`.
   The generator uses locked, offline Cargo metadata and checksum-verified cached crate archives. It inventories every
   locked external package, including build and target-specific packages, without copying author metadata. Missing
   archives, graph differences, missing license declarations or missing notice files stop generation. The file records
   declared license expressions, upstream notice hashes, and verbatim upstream license and copyright texts. Upstream
   legal attributions are retained; package author metadata is excluded. Review redistribution obligations separately
   before distribution.
2. Review [system-description.md](system-description.md). Complete the required author/affiliation and website fields
   before submission. The archive's [LICENSE](LICENSE) is the GNU General Public License, version 3, matching the
   repository [LICENSE](../../LICENSE). Third-party terms remain independently applicable; see the repository
   [NOTICE](../../NOTICE) for GMP's LGPL terms and fixture attribution. The builder packages the description source;
   it does not read or include a PDF.
3. Regenerate [participations.json](participations.json) and its [evidence table](participations-evidence.tsv) with
   [participations.py](participations.py) using the command below. The generator probes every official track/logic pair
   with packaged binaries, replays each applicable organizer CI fixture, and checks up to ten selection files per pair
   with a twenty-second solver limit. Model Validation SAT responses require Dolmen acceptance; Unsat Core UNSAT
   responses require a well-formed core containing only source assertion names. A core that cvc5 finds satisfiable
   excludes the pair; an unconfirmed core remains entered with a warning and an unconfirmed-response count. Files
   without a declared status use cvc5 as the reference. Core subsets use single-query reference mode, with a five-minute
   retry when the twenty-second check is undecided. Unconfirmed decided responses receive a five-minute cvc5 retry, then
   a five-minute Z3 check when supplied. Inspect excluded pairs and the added/removed entries in the output evidence.
   The `provisional` field stays true; entries require developer review. Admitted logics can contain fragments that
   return `unknown`; membership does not claim complete decision support.
4. Use the generator's `package-final` directory for the archive with validated binaries and generated metadata. For
   separate packaging, [build.py](build.py) accepts absolute `--source-dir` (the workspace checkout root),
   `--target-dir`, and `--output` paths, plus `--commit` and `--cores`. The caller supplies the prepared revision; the
   builder records that label and hashes the solver source. It does not inspect history or verify the label against it.
5. Inspect `axiom-smt.tar.gz`, `axiom-smt.json`, and `archive-sha256.json` in the output. The archive contains both
   release binaries, the GNU loader and transitive shared libraries, five executable launchers, participation data, a
   build receipt, the system-description source, dependency notices, the LICENSE, and hashes of every
   payload file except the hash manifest itself. Incremental uses the default binary. Single Query, Model Validation,
   Unsat Core, and Parallel use the certify binary.
6. Replace the five developer placeholder groups: contributors, contact, website, system description, and archive URL.
   Keep the archive hash from the build. No actual contact address is supplied by the builder. Validate the JSON against
   the official 2026 schema and test each participation in the organizers' Ubuntu 24.04 environment before submitting.
   `final` remains false; publishing and distribution terms are separate maintainer actions.

The root JSON command selects Parallel. Other participations select their own launcher. Each launcher computes its
archive directory, invokes the bundled loader with only bundled libraries, and forwards arguments unchanged to the
appropriate `--competition` profile. The runner appends the benchmark filename.

## System description

The archive carries [system-description.md](system-description.md). A submission that requires a PDF needs a separately
reviewed rendering of that source with the same GPL license statement; the builder neither generates nor includes it.
The submission metadata's description URL remains a developer placeholder.

## Re-derive participations

The generator needs rootless Podman, the cached Ubuntu rootfs and fixture evidence from the submission packaging
verification, the official selection manifest and adjacent inputs, the scrambler, Dolmen, and cvc5. It uses private
container state, disables container networking, and mounts only the package and inputs read-only. Run it inside the
offline toolchain with absolute paths:

```sh
python3 /ABSOLUTE/CHECKOUT/tools/submission/participations.py \
  --source-dir /ABSOLUTE/CHECKOUT \
  --target-dir /ABSOLUTE/CHECKOUT/target/submission \
  --output /ABSOLUTE/EVIDENCE/derivation \
  --container-state /ABSOLUTE/CHECKOUT/.submission-container \
  --prior-evidence /ABSOLUTE/EVIDENCE/submitpkg1-out \
  --selection-manifest /ABSOLUTE/SELECTION/selection-manifest.json \
  --scrambler /ABSOLUTE/TOOLS/scrambler \
  --dolmen /ABSOLUTE/TOOLS/dolmen \
  --reference /ABSOLUTE/TOOLS/cvc5 \
  --z3 /ABSOLUTE/TOOLS/z3-bin \
  --commit PREPARED_HEXADECIMAL_REVISION --cores ASSIGNED_CPUS
```

The prior evidence directory contains `ubuntu24.04-rootfs.tar`, `logs/official-ci-replay.json`, and
`benchmarks/official-ci/`. The generator builds with [build.py](build.py) unless `--package` names an existing archive.
It verifies the prepared revision label, solver source hashes, and payload hashes before probing. Competition errors
hide diagnostic detail; an ordinary-protocol probe of the same build identifies unsupported-logic errors. The generator
verifies the original CI fixture bytes and extends their track/status templates to each new candidate logic. Official CI
tests SQ with SAT and UNSAT fixtures, MV with SAT fixtures, and skips the other three tracks. CI requires the expected
answer exactly: an `unknown` response fails these fixtures even though it is sound.

The output contains per-cell commands and raw responses, validation results, the participation delta, and a final
archive with the generated configuration and the same frozen binaries. Wrong answers, protocol errors, fixture failures,
invalid models, and missing, malformed, foreign-name or reference-satisfiable cores after UNSAT exclude a pair. A core
reference that returns unknown, times out or fails leaves the pair entered with an unconfirmed-response count and a
`core unconfirmed by reference` warning. A decided answer without a reference verdict also remains entered. Preparation
failures are harness warnings and leave the pair entered when its remaining checks pass. A timeout or an `unknown`
response does not assert a logical answer. Artifact refusal after `unknown` supplies no model or core. Inspect every
exclusion and warning before developer review; the generator does not fix solver findings.

Input preparation has a separate five-minute cap for large Incremental files. Prepared scripts stay in raw files; the
JSON logs record their hashes and paths. This preparation limit does not extend the twenty-second solver screen. The
evidence table distinguishes selected inputs from executed solver runs when preparation fails.

Use an unused output directory. After an interrupted run, `--resume` reuses results only when command, input, binary,
rootfs, and saved-output hashes match. Missing or truncated logs force a rerun. A different final package requires an
unused output directory. Configuration publication follows validation and final packaging. Run
[test_participations.py](test_participations.py) alongside the existing builder tests with an absolute writable
`TMPDIR`. For a bounded policy refresh, repeat `--only TRACK:LOGIC` with `--resume`. The generator requires complete
evidence with matching frozen inputs for other cells. Preserve the previous final package elsewhere before refreshing
its metadata.

For a bounded solver revision refresh, add `--refresh` to `--only` and `--resume`. Copy the complete earlier evidence
and per-cell results into an unused output directory, leaving its unpacked and final package directories absent. Keep
the earlier package and raw logs at their original paths. The generator requires the same rootfs, official divisions,
selection manifest, CI source pins, and fixture coverage. Refreshed cells use the new package; retained cells keep their
original embedded command identities. The output's top-level identity describes the new package. This mixed evidence
supports a bounded review; regenerate all cells without `--only` for a single-revision submission freeze. An existing
final archive must match both participation data and the current binary receipt.

For `build.py`, the output directory must not exist. The builder refuses missing or empty documents and notices whose recorded lockfile hash differs from Cargo.lock. It packages the reviewed documents; it does
not generate a PDF or certify legal compliance. A configuration, document, build, or
dependency error stops packaging. Packaging failures remove the incomplete output; existing output is preserved. Correct
the cause and rerun with an unused directory. Tar entries, ordering, ownership, permissions, and gzip timestamps are
deterministic for identical payload bytes. The build receipt includes compiler versions and binary hashes; identical
source alone does not pin the toolchain.

Run [test_build.py](test_build.py) and [test_notices.py](test_notices.py) with `TMPDIR` set to an absolute writable
scratch directory. They check track/build binding, launchers, library and document refusals, locked notice provenance,
deterministic archiving, hashes, and failure cleanup. Existing submission metadata keeps the description URL as a
developer placeholder; the builder does not choose its eventual public URL.
