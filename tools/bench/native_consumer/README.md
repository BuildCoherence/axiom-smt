# Native checkpoint trace preparation

`axiom-native-consumer compile INPUT CAPTURE` prepares one selected original using the public `axiom-smt` reader,
command interpreter, elaborator, and Session views. `CAPTURE` is the actual `axiom-smt --capture-cli INPUT` version 1
record. The compiler validates every accepted source event and every query row against that capture. It never runs a
solver check. A complete capture with a defined Boolean symbol whose expansion is not a nullary declared literal fails
with `UNREPRESENTABLE:defined-symbol assumption expands to nonliteral native assumption`. Substituting a temporary
assertion would change the input. Sort aliases fail with `UNREPRESENTABLE:sort aliases require native trace support`;
trace version 1 has no sort-alias operation. `axiom-native-consumer validate INPUT TRACE` parses and validates a
plain-text trace against the original's byte length; the manifest verifies the exact original and compressed trace
hashes.

The line-oriented `axiom-smt-native-trace\t1` format uses tabs. `sort`, `decl`, `definition`, and `term` rows assign
stable, zero-based term or one-based source symbol indices. Sort 0 is `Bool`. Term rows are in child-before-parent
order, carry an operator, result sort, and comma-separated child indices. An `apply:N` operator references declaration
N. The rows precede operations in the file for compact tables; the replay consumer constructs each term when its first
operation references it. Every assertion, including one retired before a check, has an operation and a typed root.
Definitions and `let` are expanded during preparation; only the resulting typed term DAG is constructed in native
replay. A `definition` row retains the source form's span and signature, while assertion and assumption origins retain
expansion IDs.

`origin` rows connect each assertion and ordered assumption to its exact source span and typed root. They retain
definition call spans, `let` binder name/value/scope spans, and bound-name substitution spans. The rows have no native
semantic effect. The validator rejects missing, duplicated, or misattached origins.

Each `op` row has source ordinal, command, byte span in the pinned original, optional source ID, raw CLI generation
before/after, normalized native generation before/after, and command data. Source IDs advance across scope retirement
and resets. Scope operations preserve the original counts; pop, reset, and reset-assertions retire symbols and
assertions according to the public Session rules. Metadata operations have empty semantic data. Assertion data is
`root,name-hex-or--,expansion-ids`. Check data is
`check-id,raw-mutation-epoch,normalized-native-mutation-epoch,timeout-ms-or--:assumptions`; assumptions are ordered
`term-id:negation-bit:expansion-ids` triples, including repeats and opposites; expansion IDs within one assumption use
`+` separators. `Trace::parse` validates ordering, identities, scopes, references, types, origin expansion agreement,
and generation transitions before replay. Scope depth is checked with arithmetic and populated scope frames only, so a
compact large push count does not allocate one validator frame per level.

The trace's typed check retains the per-query timeout. Proof mode is a launch configuration, not a source operation. The
manifest pins the preparation CLI's disabled proof mode; the CLI query comparison checks that observed bit. A native
replay may request compiled-out, compiled-in disabled, or enabled proof mode and must pair that request with a CLI
capture in the same mode. It must not use the preparation mode as a fixed replay instruction.

The raw generation and mutation epoch come from the source preparation Session. Each accepted `define-fun` registration
advances those raw values. Native replay only constructs the expanded typed terms and does not register a definition.
Its generation therefore omits each source-only registration; the trace retains both values and the definition operation
that accounts for the difference. The native mutation epoch is the last native mutation's generation, so a definition
after a check does not turn that check's generation into a native mutation.

`compile_selection.py --inputs DIR --cli PATH --compiler PATH --output DIR` verifies the frozen selection SHA,
`selection.py` and runner pins, safe member identities, and each original's size and SHA before invoking capture-only
CLI. It also rebuilds the frozen selection using `selection.py`'s verifier; in an isolated checkout, the `M08` source
path is set to the already frozen canonical path so checkout location alone cannot change the comparison. It requires an
empty output directory and installs the complete manifest and deterministic gzip traces after all cases are accounted
for. The manifest retains all 68 identities, original hashes, compiler source hash, capture hashes, trace bytes and
hashes, operation counts, or bounded observed preflight failure records. `preflight-incomplete` means the actual CLI
capture rejected, stopped, or otherwise did not produce a complete snapshot; it is never used for a compiler mismatch. A
compiler or capture comparison error stops the batch without publishing a new manifest. No status or timing label from
the selection is treated as a solver result.

## Build features and receipts

Run these commands from the repository root in its dev environment:

```sh
cargo build --release --no-default-features --package axiom-native-consumer
cargo build --release --no-default-features --package axiom-native-consumer --features proofs
cargo build --release --no-default-features --package axiom-native-consumer --features certify
cargo build --release --no-default-features --package axiom-native-consumer --features proofs,certify
```

Both packages have empty default feature lists. Native `proofs` forwards `axiom-smt/proofs`; native `certify` forwards
`axiom-smt/certify`. These features are independent. Proof mode remains a separate Session configuration when `proofs`
is compiled in. Cargo unifies dependency features across consumers, so feature selection applies to the linked solver
crate rather than an individual Session. Native artifacts from these commands are under
`target/release/`. The root workspace supplies the shared release profile and lockfile.

Run ordinary native feature tests separately from builds with the explicit dependency injection feature:

```sh
cargo test --no-default-features --package axiom-native-consumer --test certify
cargo test --no-default-features --package axiom-native-consumer --features certify --test certify
cargo test --no-default-features --package axiom-native-consumer --features proofs,certify --test certify
cargo test --no-default-features --package axiom-native-consumer --features certify,axiom-smt/test-panic-injection --test certify
```

The `certify` tests inspect Cargo's resolved features for both packages, including explicit dependency injection. Public
certificate veto and recovery require the solver's certified Session implementation and its public behavior tests. The
injection feature has no native forwarding alias and is excluded from ordinary release receipts.

Version 2 build receipts require explicit `proofs` and `certify` dimensions, each `out` or `in`. `build.features`
contains sorted requested features; `build.effective_features` records the sorted resolved features per local package.
Native builds include the solver's empty `default` feature because the path dependency enables dependency defaults.
Release compiler artifacts must report exactly those effective features. Receipt verification rejects version 1, missing
or extra fields, feature forwarding drift, hidden release inputs, and test-only injection features. `verify_runtime`
checks the externally pinned receipt, current source, recorded build specification, tool bytes, and binary identity
without launching build tools.

Receipt builds hash and copy the solver's `build.rs` and `hot-text.ld`. The build script may give Cargo only its two
`rerun-if-changed` lines and the linker-script argument for the solver's own binaries; any other output fails the
receipt. Cargo applies that argument to the emitting package only, so CLI binaries are linked with the script and native
binaries are not.

The receipt binds the root workspace manifest, shared lockfile, Cargo configuration, and both packages' source trees.
The root profiles apply to both packages. Unexpected workspace members, profile settings, dependency forwarding, or
Cargo configuration require a renewed build-closure review. Retained attestations authorize their recorded source
inventory only; changed source or layout requires fresh receipts and attestation before a selected solve.

Produce and freshly rebuild all eight interface/feature combinations:

```sh
for interface in cli native; do
  for proofs in out in; do
    for certify in out in; do
      name="$interface-$proofs-$certify"
      python3 tools/bench/checkpoint/build_receipt.py produce \
        --interface "$interface" --proofs "$proofs" --certify "$certify" \
        --binary "target/receipts/$name" --receipt "target/receipts/$name.json"
      python3 tools/bench/checkpoint/build_receipt.py verify \
        --binary "target/receipts/$name" --receipt "target/receipts/$name.json"
    done
  done
done
```

Receipt scratch uses `target/axiom-smt-build-receipt-v2`; receipt builds use an isolated Cargo home and
target. Receipt builds pass an explicit environment. In a Nix dev shell, the builder removes exactly the
`-rpath $out/lib` pair when `$out` names the worktree or linked main checkout's `outputs/out`; stderr records the
removal. Other mutable or unknown rpaths and hidden release inputs remain rejected. The commands above need no
environment wrapper. Consumers must bind the explicit `certify` mode when selecting a receipt.

## Typed replay

`axiom-native-consumer replay INPUT TRACE prepare|solve disabled|enabled [TERM_IDS]` consumes a validated plain trace
through public `Session` handles. It constructs terms at first use, follows scoped symbol identities, and compares each
actual `PreparedCheck::snapshot()` to the trace's normalized live signature, assertions, ordered assumptions, typed DAG,
generation, mutation epoch, timeout, and requested proof mode. The source-only `define-fun` operation advances the
trace's raw generation but makes no native registration. `prepare` emits `prepared` rows without running checks or
emitting statuses. `solve` consumes the same `PreparedCheck`, after snapshot comparison, and emits `status` only for
successful public checks. A public `Unknown` includes its reason; a pre-capture stop has a `stopped` row and no invented
snapshot. `TERM_IDS` evaluates typed terms in a SAT model; source `get-value` and `get-model` remain capture-incomplete,
so these observations are separate fixture evidence, not strict source replay.

Replay remains fail-fast by default: a check error exits 1 without a replay transcript; an ordinary check unwind reaches
the host. In `solve` mode, `--continue-after-error` records `error\tCHECK_ID\tKIND\tPHASE`, publishes no prepared,
status, or value row for that check, and continues with the same Session. `Internal` and `Unusable` retain their phase;
`Input` and `OriginalProofUnavailable` use `-`. Replay emits its complete transcript and phase costs, then exits 1 if
any error row occurred. Admission, trace validation, model evaluation, and recovery failures still terminate replay. The
pinned wrapper and its callers retain their existing fail-fast invocation and protocol.

The separate `--competition-checks` option selects the existing public `Session::check_prepared_competition` API. That
library method contains unwinding, commits `Unknown(IncompleteReasoning)`, and reports that a rebuild is required. The
consumer calls `Session::rebuild_after_check_panic` on the same Session before the next operation. The consumer contains
no panic catcher. This option changes the selected native entry point; ordinary native checks keep their unwinding
behavior. An incomplete result is a successful unknown check and alone does not change the exit code. Both options
require `solve`; they may accompany `TERM_IDS` in either order. The trace format remains version 1.

Run the recovery tests explicitly in a hook build:

```sh
cargo test --no-default-features --package axiom-native-consumer \
  --features certify,axiom-smt/test-panic-injection --test recovery -- --include-ignored
AXIOM_SMT_TEST_CERTIFICATE=sat-model cargo test --no-default-features \
  --package axiom-native-consumer --features certify,axiom-smt/test-panic-injection \
  --lib replay::deep_tests::internal_recovery_keeps_original_context_handles -- --ignored --exact
AXIOM_SMT_TEST_PANIC=check cargo test --no-default-features \
  --package axiom-native-consumer --features certify,axiom-smt/test-panic-injection \
  --lib replay::deep_tests::incomplete_recovery_keeps_original_context_handles -- --ignored --exact
```

The raw Rust command uses `INPUT` only for its byte length when parsing the trace. Strict selected-source identity
requires `replay_pinned.py`, which hashes the exact original and trace before invoking it. The Rust output is a typed
replay protocol, not the bare lowercase status token consumed by the frozen benchmark runner. The paired consumer owns
that runner adapter and same-mode CLI corpus comparisons.

`replay_pinned.py --inputs DIR --binary PATH --output DIR --case checkpoint-NNN --mode prepare` verifies the closed
trace manifest, frozen selection, exact original bytes, compressed trace, plain trace, client source, and binary SHA-256
before invoking the Rust client. The legacy `--all --mode prepare` route accounts for all 68 selected identities using
the current disabled capture: 67 native preparations and one malformed CLI preflight entry. It carries
`attestation: legacy-disabled-prepare-only` and cannot solve. For a selected preparation in any of the three build/mode
pairs, pass `--case`, `--capture PATH`, `--bundle PATH`, `--bundle-sha256 HEX`, `--build-receipt PATH`, and
`--build-receipt-sha256 HEX`, plus `--disabled-capture PATH` for enabled mode. `--proof-mode enabled` requires a
proofs-build binary; a compiled-out binary refuses it. Single-case selected preparation requires these attestation
inputs; only legacy `--all` may omit them. Real selected solve is closed until the paired preflight publishes a verified
attestation root that the later adapter pins independently. A caller-supplied bundle and its SHA cannot authorize a
selected solve. Synthetic fixture tests exercise the selected solve route in process without launching a selected
original.

The earlier 62/68 v5 no-solve inventory and `checkpoint/traces/manifest.json` remain historical evidence. They attest
older source bytes and do not authorize a selected solve with the current `checkpoint/traces-v2/manifest.json` and
`checkpoint/selected-attestation-pin-v2.json`.

The version 1 selected bundle is one JSON object per case/mode with exact fields `schema`, `case_id`, `identity`,
`selection_sha256`, `manifest_sha256`, `original_sha256`, `plain_trace_sha256`, `packed_trace_sha256`, `capture_sha256`,
`disabled_capture_sha256`, `proof_mode`, `build_mode`, `native_binary_sha256`, `native_build_receipt_sha256`,
`cli_binary_sha256`, and `cli_build_receipt_sha256`. Its schema value is `axiom-smt-selected-attestation-bundle-v1`;
build mode is `compiled-out`, `compiled-in-disabled`, or `enabled`. The supplied bundle SHA is checked against caller
input; the future attestation root must supply the independent pin. Preparation verifies the native receipt by a clean
byte-identical rebuild under the build environment. The selected solve route rechecks the externally pinned receipt SHA,
exact current source inventory, recorded build specification and absolute tool bytes, and binary path/bytes/hash without
discovering build tools or comparing its restricted timed environment with the receipt's build environment. The current
CLI capture is checked against exact original bytes and complete query count. Enabled capture must match the same
proofs-build disabled capture byte for byte except every query proof-mode bit; preparation compiles the disabled
companion through the public native compiler and requires the frozen typed trace exactly. Selected solve relies on that
externally pinned preparation and checks the capture bytes without recompiling. The bundle's CLI build and capture pins
are supplied by the paired preflight; its exact bundle SHA must be retained by the later caller. A fixture bundle does
not authorize a selected original.

The wrapper writes `<case>.sidecar.json` with schema `axiom-smt-native-replay-sidecar-v3`. It fsyncs a pending record
and its directory before replay or capture compilation, then writes each final record to a same-directory temporary
file, fsyncs it, atomically replaces the sidecar, and fsyncs the directory. Newly created output directories have their
parents fsynced. A successful final record emits `axiom-smt-native-replay-ack-v1` with the final sidecar SHA-256 only
after these steps succeed. A visible record without that acknowledgment may be provisional. The sidecar carries exact
identities, raw child return code and signal, byte-preserving base64 stdout and stderr, and measured `global_setup_ns`,
`trace_setup_ns`, `typed_construction_ns`, `check_artifacts_ns`, and `output_ns`. Typed construction includes term
creation, declarations, assertions, and scope mutations. Check and artifact cost includes query admission, snapshot
capture and comparison, the solver check, and required original model or proof work. A signal-terminated child has
`external-termination`; a positive child exit has `client-error`; both retain raw output and leave unavailable phases
`null`. A pending sidecar preserves known identities if termination prevents a child result. A later supervisor measures
whole-process cost, including wrapper startup, metadata checks, transport, and output; these phase values do not
substitute for that measurement or support a CLI speed claim.

Each native replay or capture compiler child has a 64 MiB aggregate stdout/stderr cap enforced while it runs. An
overflow stops the child process group, records retained raw bytes and an explicit output-limit failure, and emits no
success acknowledgment. The wrapper reads only the bounded retained transcript into its sidecar.

Representative one-check fixtures use the same sidecar schema with `source_kind: fixture` and nullable selected-manifest
pins. Run
`replay_pinned.py --fixture-input INPUT --fixture-capture CAPTURE --fixture-trace TRACE --binary PATH --output DIR --mode solve --proof-mode disabled|enabled`.
`CAPTURE` must be an actual complete one-check CLI capture for `INPUT` in the requested proof mode. In enabled mode,
also supply `--fixture-disabled-capture DISABLED_CAPTURE` from the same input. The wrapper checks exact input bytes in
both captures and requires the enabled capture to equal the disabled capture byte for byte except the single query
proof-mode field changing from `0` to `1`. It compiles the disabled capture with the native compiler and requires the
resulting trace bytes to equal `TRACE` before it starts a native solve. This normalization is recorded as
`query-proof-mode-0-to-1` with both capture hashes; disabled mode records `none` and its one capture hash in both
capture fields. Fixture sidecars also pin the input, trace, client source, and binary hashes. A fixture validation
failure leaves the replay child unstarted. Compiler signal termination is `external-termination`, a positive compiler
exit is `compiler-error`, and a zero-exit compiler with unexpected stderr is `compiler-protocol-error`; these retain raw
compile stdout, stderr, return code, signal, and measured setup while leaving replay status and unavailable phases
empty. This fixture route supports paired SAT/UNSAT evidence; it does not add selected cases or authorize a selected
solve.
