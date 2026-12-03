---
type: user-flow
provides:
  - "[Compare SMT solvers](../user-stories/compare-solvers.md)"
tested-by: benchmark-runner-tests
---

# Inspect the frozen QF_UF diagnostic

The retained [M08 manifest](../../../../tools/bench/evidence/m08_manifest.json) supplies the diagnostic case identities and
comparator pins used by checkpoint selection and the full-corpus protocol. Dataset locations resolve from
`AXIOM_SMT_DATA`; retained job and toolchain locations resolve from `AXIOM_SMT_STATE`.

The frozen M08 launcher, profile source, report and per-run results are retired. The manifest preserves historical
release source hashes as provenance; those hashes do not certify a build from this checkout. Missing external payloads,
executables, or retained job records prevent replay and audit. They must be supplied with the recorded bytes before a
tool can verify them.

A solver developer compares new measurements through the [benchmark runner](../../../../tools/bench/run.py), retaining raw
outputs, resource accounting and the exact input identities. The runner tests check output classification independently
of the retired diagnostic launch environment.

A clean unsupported-logic refusal remains an `unsupported` outcome without a logical answer. An ambiguous command
failure receives that classification only when a separate native probe of the same binary and declared logic reports
an explicit unsupported-logic diagnostic. The retained probe evidence is separate from the original measurement.
Timeouts, memory limits, invalid accounting, and failed cleanup retain their own failure status.
