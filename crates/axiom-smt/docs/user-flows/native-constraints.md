---
type: user-flow
provides:
  - "[Construct and solve constraints](../user-stories/construct-and-solve-constraints.md)"
# prettier-ignore
tested-by: native-solving, native-reuse, session-model-recovery, session-check-outcomes, runtime-memory, native-memory-recovery, certify-public, native-certify, session-named-core, native-arrays, native-bit-vector-admission, array-models, checked-bit-vector, session-quantified, session-quantified-mixed, checked-uf-bit-vector, cli-incremental-equality-bit-vector, cli-floating-point
---

# Construct native QF_UF, QF_AX, and QF_BV constraints

A Rust caller creates a default QF_UF `Session`, declares live uninterpreted sorts and functions, constructs ground
terms, and asserts Boolean constraints. The caller invokes `check` with optional temporary Boolean-symbol assumptions
and a timeout or cancellation signal. The session returns `Sat`, `Unsat`, or `Unknown` with a stop,
incomplete-reasoning, or certificate-rejection cause. `UnknownReason::CertificateRejected` is available in every build.
It identifies a certificate or original BV model veto and signals a solver soundness defect rather than known
incompleteness. The result owns no model, core, or proof.

## Submit floating-point input

The native Session has no FP or RoundingMode sorts. A caller needing FP input uses the
[CLI SAT fragment](cli.md#solve-the-sat-fragment-of-floating-point-scripts). That route retains the original FP syntax,
uses a private BV Session, and independently evaluates the printed FP model before SAT publication. Its private BV terms
do not supply native FP admission, temporary FP assumptions, or original FP model handles.

## Construct admitted QF_BV input

A Rust caller creates a `Session` with `SessionConfig { logic: Logic::QfBv, proof_mode: ProofMode::Disabled }`, or
selects `Logic::QfBv` with `set_logic` before declarations, assertions, and scopes. The caller interns a positive width
with `bit_vector_sort`, declares Boolean or bit-vector constants, constructs literals with `bit_vector_literal`, and
applies `BitVectorOperator` values with `bit_vector_apply`. The textual `elaborate` and `define_fun` entry points use
the same exact BV preparation rules as the CLI. Nonconstant uninterpreted functions and uninterpreted sorts are refused
in this logic.

`Logic::Bv` also admits typed `forall` and `exists` over Boolean and BV sorts, including nonrecursive quantified
definitions. Both builds return `Sat` only after evaluating every original assertion and assumption against the returned
model. Finite enumeration permits binder widths at most 12 and products at most 4096, with 4096 assignments shared
across the check. A single existential witness or universal counterexample can decide its quantifier at any admitted
width; nested quantifiers still require exact evaluation. Unfinished evaluation or search returns
`UnknownReason::IncompleteReasoning` without answer artifacts.

Both builds return quantified `Unsat` only after checking substituted instances, fresh witnesses, and the resulting BV
refutation at `Lemma` evidence. Popping or resetting a scope retires its quantified assertions and answer artifacts.
Ground queries capture `Logic::QfBv` and use its existing solver and evidence checks. Proof-enabled configuration
refuses `Logic::Bv`.

`bit_vector_literal` accepts a nonnegative decimal value that fits its width. The textual entry also accepts `#b`, `#x`,
and `(_ bvN w)` literals. Widths and indexed parameters are unsigned 32-bit metadata; zero widths and arithmetic
overflow are errors. Admission allocates no width-sized bit arrays. `bit_vector_width` returns a live sort's exact
width.

A term view exposes `Operator::BitVector` with an owner-bound `BitVectorOperation`. `bit_vector_descriptor` retrieves
its exact operator, ordered argument sorts, result sort, result width, or exact decimal literal. `BitVectorOperator`
retains extraction bounds, extension and repetition counts, and rotation direction and count. Core Boolean and equality
operators retain their existing public variants. Native associative arguments normalize to binary nodes as the textual
entry does. Different signed and unsigned operations remain distinct.

The [CLI admission vocabulary](cli.md#admit-qf_bv-input) lists the same 51 admitted operator kinds. Unsupported
operators, invalid widths or indices, and ill-sorted terms return input errors before mutation. The caller can correct
and retry the command with preceding declarations and assertions intact. Failed proof configuration also preserves the
existing Session. Opaque handles reject another owner and become stale after full reset. A `QuerySnapshot` owns captured
BV descriptors and width metadata, including unused definitions, so those records remain available after the Session
resets.

Both default and `certify` builds solve a checked bounded QF_BV slice through `check` and `check_prepared`. Before
returning `Sat`, an independent BV evaluator verifies the completed model against the original assertions and temporary
assumptions. The model completes unused Boolean and BV constants. Before returning `Unsat`, the solver checks root
normalization, operator circuits, and the terminal with accepted `Lemma` evidence, which trusts CDCL. Within the solving
bounds, empty queries return `Sat`; false assertions and contradictory temporary assumptions return `Unsat`.

Solving bounds widths at 4096 bits. Query lowering checks index capacity and uses fallible storage reservations. Root
work and retained wire-reference growth poll the check's deadline, cancellation, and attached memory governor; they have
no fixed query-term, root-visit, or retained-slot cutoff. A failed reservation for query storage reports memory
exhaustion, subject to stop priority. Circuit construction and operation comparison follow the check's timeout,
cancellation, and attached runtime memory pressure instead of fixed variable, clause, or work counts. Comparison storage
reservations report memory exhaustion on failure, subject to stop priority. Packed literal indices retain their
representation bound. `distinct` supports at most three operands. Larger admitted shapes and oversized widths including
unused declarations return

`CheckStatus::Unknown(UnknownReason::IncompleteReasoning)`. Stops preserve `UnknownReason::Stopped` and their causes. A
certificate or original-model veto returns `UnknownReason::CertificateRejected`. Unknown results expose no answer

artifacts. A malformed completed model or foreign capture returns an internal error; a subsequent valid check recovers.

In each BV logic, controlled preparation with an authenticated Boolean textual assumption beyond literals returns
`IncompleteReasoning` when checked and exposes no `PreparedCheck::snapshot`. That response retires the prior model.
Native `Term` assumptions remain Boolean-symbol literals. Uncontrolled `prepare_query_inputs` rejects unsupported
textual assumptions with `InvalidTextualAssumption`.

After `Sat`, `current_model_handle`, `get_value`, `serialize_value`, and `serialize_model` expose the checked original
model. Evaluation supports original definitions and live terms built after the check. Values retain their exact width. A
value request beyond the width bound returns `ModelAccessError::InvalidValueTerm` without retiring the committed model.

`ProofMode::Enabled` with `Logic::QfBv` returns `SessionError::UnsupportedProofLogic(Logic::QfBv)`; the caller selects
non-proof mode. `reset()` returns to QF_UF defaults.

The `native-bit-vector-admission` [native fixtures](../../tests/native_bit_vector_admission.rs) verify exact values and
indexed identities, snapshot ownership across reset, the full vocabulary, malformed forms, unchanged state on every
rejection, checked answers, stop priority, and named proof-mode rejection. QF_UF retains its existing solving path. The
`checked-bit-vector` [paired CLI and Session tests](../../tests/checked_bit_vector.rs) verify checked one-bit and
multi-bit SAT and UNSAT, overflow and comparisons, three distinct BV1 values, incomplete bounds and shapes, temporary
assumptions, original models and values, stop recovery, and explicit proof rejection.

With `Logic::QfUfBv`, `declare` also accepts functions over Boolean and bit-vector sorts, and `apply` builds their
applications. A check with a live function of positive arity takes the [QF_UFBV route](cli.md#admit-qf_ufbv-input);
`declare_sort` succeeds; terms, definitions, and aliases over that sort retain its exact identity. Checks return
`IncompleteReasoning` while the sort remains live. The `checked-uf-bit-vector`
[paired CLI and Session tests](../../tests/checked_uf_bit_vector.rs) cover the native side. With `Logic::QfAbv` or
`Logic::QfAufbv`, array sorts over Boolean and bit-vector sorts take the
[QF_ABV route](cli.md#admit-qf_abv-and-qf_aufbv-input). An array-sorted `get_value` request returns
`ModelAccessError::Input(SessionError::UnsupportedModelQuery)` and preserves the current model for scalar requests. The
[incremental fixtures](../../tests/cli_incremental_equality_bit_vector.rs) cover controlled refusals, rejected
uncontrolled captures, scope recovery, and model lifetime.

## Construct quantified UF and array bit-vector input

A Rust caller selects `Logic::UfBv` or `Logic::Aufbv` with proofs disabled. Both extend Boolean and bit-vector
quantification with scalar UF signatures. The shared command path under `Logic::Aufbv` also admits ground arrays with
Boolean or bit-vector index and element sorts. Array binders return an input error. `Logic::Abv` preserves the native
array family and maps ground captures to `Logic::QfAbv`; the CLI spelling `ABV` remains unsupported.

Query snapshots freeze every live array role with its index and element descriptors. Those identities survive pop,
reset, and later declarations that reuse a source name. A checked ground reconstruction preserves those roles and each
UF signature. Both builds require a composite receipt before quantified `Unsat`; its sealed ground decision derives the
function and array lists internally and retains the checked BV or UF terminal. A UF receipt matches its private roots,
declarations, and arena epoch.

Quantified `Sat` requires independent evaluation of every original assertion and assumption against total scalar
constants, UF tables, and array values. The BV scalar enumeration bounds still apply. `serialize_model` prints the
accepted tables and arrays; scalar value queries use the same off-row defaults. Unsupported function or array shapes and
unfinished evaluation return `IncompleteReasoning` without model or core artifacts. Popping the quantified scope
restores ordinary QF_UFBV or QF_AUFBV ground checks. Proof-enabled configurations remain refused.

The [native mixed tests](../../src/session/tests/quantified_mixed_tests.rs) cover scoped answers, frozen roles, and
array-binder errors. The [sealed ground tests](../../src/session/quantified_bv_ground_tests.rs) cover capture and
receipt binding, role identity, unchecked-result rejection, and decoded defaults. The
[quantified search tests](../../src/engine/quantified/bit_vector_uf_array_tests.rs) cover checked refutations and models
against original UF and array constraints.

## Solve QF_AX constraints

For QF_AX, the caller selects `Logic::QfAx` with `ProofMode::Disabled`, declares uninterpreted index and element sorts,
then constructs arrays with `Session::declare_array_sort`, `Session::select`, and `Session::store`. These constructors
return `SessionError::ArrayLogicRequired` under another logic. The admitted fragment contains ground, flat arrays with
uninterpreted index and element sorts; the two sorts may coincide. Nested arrays, interpreted sorts, constant arrays,
and nonconstant uninterpreted functions remain unsupported. Nonrecursive function definitions can use array sort
aliases. The [CLI](cli.md) also accepts this array fragment after an explicit `(set-logic QF_AX)`.

The Session reduces each array check's live assertions and temporary assumptions into a separate QF_UF capture.
Generated instances never enter `Session::assertions` or later original inputs. Before `Sat`, the Session lifts the
QF_UF model, preserves values by sort, and independently evaluates every original assertion and assumption. The
committed result retains the accepted array candidate and a cache of requested values. Before `Unsat`, every build
requires accepted array-instance matching and QF_UF `Lemma` evidence.

Admission refusals and exhausted admission or reduction bounds return typed `UnknownReason::Array` causes. Lift
refusals, refused or unfinished evaluation, and instance-matching failures also return their typed array cause; stops
retain their ordinary stop reason. These outcomes publish no `Sat` or `Unsat` status or model artifact, and a later
supported check can answer.

A lifted candidate that makes an original assertion or assumption false returns
`CheckStatus::Unknown(UnknownReason::InternalFault(CheckPhase::OriginalEvaluation))` in `Ok`. It records the same
internal fault and cold-rebuild state as QF_UF. The typed unknown remains current, with no check statistics or model.
The next check rebuilds; another fault on that cold check also answers this typed unknown and latches the Session
unusable. Later checks return `CheckError::Unusable` until full reset. The named test
`array_session_swapped_lift_rows_are_internal_faults_and_cold_failure_latches` swaps lifted array rows and checks the
public competition entry point, stale handle rejection, recovery, and the cold fault latch.

An array `Sat` result supplies an opaque model handle. `serialize_model` defines every live user constant from the
accepted candidate; generated array operators and witness declarations are excluded. Arrays serialize as finite `store`
chains over constant arrays, and scalar abstract values carry their sort. `get_value` evaluates live ground terms using
the independent array evaluator; `serialize_value` prints those values. `get_value_readback` accepts the printed values,
array operations, simultaneous `let`, and live function definitions without changing assertions. Foreign, stale, and
retired model values are rejected. The `array-models` [integration tests](../../tests/array_models.rs)
`array_models_native_values_readback_and_lifetimes` and `array_models_cli_prints_models_and_ground_values` verify these
paths, unconstrained declarations, and model lifetime checks.

Printing and readback use the exact declaration map retained by the certifier, including its last-entry rule.
Noncanonical Boolean carriers are refused before any model or value evaluation. The private
[readback tests](../../src/session/array_model.rs)
`array_model_duplicate_entries_use_certified_last_value_for_all_readback`,
`array_model_duplicate_entries_do_not_expose_overridden_abstract_values`, and
`array_model_rejects_noncanonical_boolean_values_before_readback` check accepted candidates through native and textual
readback, including a computed Boolean expression.

Enabling unsat cores returns `SessionError::UnsupportedArrayUnsatCores`; core access returns
`NamedCoreAccessError::UnsupportedArrayLogic`. Proof-enabled QF_AX configuration returns
`SessionError::UnsupportedProofLogic`, or `SessionError::ProofsUnavailable` when the build lacks proofs.

The Session keeps one witness cache per term `Context`. Repeated checks of the same problem add no terms or declarations
after the first reduction. Pop retires scoped names and retains append-only terms; cached witnesses and instances bound
growth by distinct compared pairs. Pop and `reset_assertions` preserve the cache, and a full reset clears it. Temporary
assumptions, generated instances, and witness declarations never become later original assertions.

## Solve QF_UF constraints

For QF_UF, the Rust caller opts into optimized UNSAT checking with the crate's non-default `certify` dependency feature.
The dependency declaration can use `axiom-smt = { path = "path/to/axiom-smt", features = ["certify"] }`. Cargo unifies
dependency features across the build, so opt-in applies to the linked crate and all its Sessions. No per-Session
configuration or runtime flag selects checking. The independent `proofs` feature controls original proof capability. A
build with both features uses original proof checking for `ProofMode::Enabled` and certified optimized checking for
`ProofMode::Disabled`.

The certified optimized QF_UF engine commits UNSAT with the actual accepted `Lemma` evidence level, which trusts CDCL.
Rejected, missing, or unfinished certificates return `UnknownReason::CertificateRejected` and expose no answer artifact.
Feature-off QF_UF optimized checks also require the checked terminal and retain mandatory SAT model validation.

The following CLI measurements compare the production CLI release artifacts on
`non-incremental/QF_UF/PEQ/PEQ014_size11.smt2` (input SHA-256:
`53fca12dc06816124b37d0a016ee865355148c40dea8aa01bc5207c7bba22855`). The certify artifact uses
`cargo build --release --locked --features certify --bin axiom-smt` (binary SHA-256:
`452957e9480f237410300049f83ef9e4e87a8c16a86f122d1e032383e4cbf476`); the default artifact uses
`cargo build --release --locked --bin axiom-smt` (binary SHA-256:
`218bf83a875e026eb924ee1e3470d25b950531a464d5bd10fe348c5ae642c0b7`). The feature definitions are in
[`Cargo.toml`](../../Cargo.toml), and the CLI options and runtime limits are in [`src/main.rs`](../../src/main.rs). Each
artifact runs three times, sequentially, pinned to CPU 56 with `--competition` and a 120-second external wall limit. The
effective memory ceiling is `30000000000` bytes. CPU seconds are user plus system CPU time; wall seconds are elapsed
time; peak RSS is the GNU `time` maximum resident set size converted from KiB to MiB.

| Artifact  | Run | Status and termination | CPU seconds | Wall seconds | Peak RSS (MiB) |
| --------- | --- | ---------------------- | ----------- | ------------ | -------------- |
| `certify` | 1   | `unsat; exit 0`        | `56.92`     | `57.12`      | `57.30`        |
| `certify` | 2   | `unsat; exit 0`        | `56.18`     | `56.38`      | `56.91`        |
| `certify` | 3   | `unsat; exit 0`        | `55.98`     | `56.17`      | `56.86`        |
| `default` | 1   | `unsat; exit 0`        | `53.99`     | `54.18`      | `35.57`        |
| `default` | 2   | `unsat; exit 0`        | `53.84`     | `54.02`      | `34.07`        |
| `default` | 3   | `unsat; exit 0`        | `56.88`     | `57.09`      | `34.58`        |

An additional development forward comparison used [`qbench.py`](../../../../tools/bench/qbench.py) `ab` on
[`sets/dev.txt`](../../../../tools/bench/sets/dev.txt) (set SHA-256:
`ab74e2a9273fb13d547e2b9de2556b3e3b60d8bcde8329483b42bb6ee8ce5812`), with
`--variant orig --timeout 60 --cpus 56 --start-order 0`. The same production default artifact was the base and the
production certify artifact was the candidate; pairs ran sequentially on CPU 56. Boundary measurements used a 120-second
limit and two repetitions. At 60 seconds, default solved 345/345 inputs and certify solved 345/345; the comparison found
zero real status mismatches. This forward comparison is development evidence, not a matched BenchExec result. Aggregate
CPU was 89.6622 seconds for default and 148.6675 seconds for certify (+65.81%); aggregate wall was 90.0771 and 149.3465
seconds, respectively.

These CLI observations apply to the named inputs and artifacts; they do not measure a native caller's application.

A check attached to the internal competition runtime can return
`UnknownReason::Stopped(StopReason::ResourceExhausted(ResourceKind::Memory))`. Attached Sessions share one runtime
pressure signal. The runtime also compares a finite soft address-space limit with `VmSize`, independently of its
cgroup/RSS accounting, using the same headroom and recovery reserve. Reset preserves that attachment. A check that
already observed pressure retains its stop. Memory finalization discards the query-local answer, releases lowering
scratch, live-term and name caches, and drops retained proof search. Queued checking-sink and encoder disposal completes
before the result commits; retired state remains accounted until deallocation. Memory stops expose no model, core,
value, or proof and never latch the Session unusable. A late memory stop supersedes ordinary incompleteness; a
certificate veto retains its rejection reason while shedding completes.

After shedding, a later admitted check recaptures exact live originals only when pressure clears and 128 MiB of
additional space is available beyond the stop reserve. The stopped check is never replayed. Original declarations,
definitions, assertions, scopes, options, and term handles remain usable; temporary assumptions remain query-local. A
stopped recapture returns reasoned `Unknown` and sets `Session::competition_memory_rebuild_failed()`. The competition
CLI then ends unsuccessfully without further answers. Native callers can attempt a later check when the reserve becomes
available. Ordinary native Sessions do not create a competition memory governor. Native callers retain their calling
thread; the hidden runtime bridge is internal and is not a public configuration API.

After a validated QF_UF `Sat` or `Unsat` check, the session retains one checked backend. A later check in the same
assertion environment with compatible, weaker assumptions can consume prior checked theory work. An incompatible
assumption set or changed assertion environment starts from current inputs under that check's original limits. A stopped
check leaves no retained backend; a later valid check can proceed. Native reuse and recovery are exercised by
[`native_reuse.rs`](../../tests/native_reuse.rs) and the public-check cases in [`session.rs`](../../src/session.rs).

Before a ground UF check returns `Unsat`, every build independently binds encoded clauses to the captured assertions;
the search's learned clauses and its final contradiction are trusted at Lemma level. A rejected binding returns
`Unknown` and cannot establish cached UNSAT state. Cached reuse requires the supporting scope's live identity, including
after a pop and a new push at the same depth.

Before the default QF_UF check returns `Sat`, the session reconstructs the captured candidate and completes every live
user declaration, including wholly unused constants and functions. The Answer Certifier independently evaluates the
exact original assertions and temporary assumptions. The result commits with a prebuilt total model; obtaining a handle
and retrieving that model performs no deferred semantic construction.

After QF_UF `Sat`, the caller obtains the current opaque model handle and calls `get_value` for any live ground term
built from symbols captured by that check, including terms constructed after the check. Values expose their sort and,
for Boolean values, their truth value. Constructing terms leaves the answer current. A new check response or a
successful declaration, assertion, scope change, or reset retires the old model handle. Admitting a check with
`prepare_controlled_query` and dropping it preserves the prior result and model handle; an uncontrolled `prepare_query`
capture clears them. Rejecting a foreign or superseded prepared check also preserves the current result. The caller may
use `serialize_model` to retrieve all live declarations as one complete SMT-LIB model string. Rendering returns the
complete string or an error. A rendering error leaves the committed SAT result, handle, and model intact; a later valid
model request succeeds.

Malformed assumptions and terms return input errors. A QF_UF SAT reconstruction, completion, certification,
original-evaluation, or backend artifact fault returns `CheckError::Internal(phase)` and exposes no current result,
statistics, or model handle. The session discards suspect retained search state. A certificate veto also discards that
state. The next check rebuilds from live original inputs.

On the QF_UF path, if the first cold check after this purge encounters an internal fault, it returns
`CheckError::Internal(phase)` for that fault and latches the session unusable. Every later check returns
`CheckError::Unusable(phase)` with the rebuild-failure phase before search. `Session::is_unusable()` reports the latch.
`reset()` and `reset_with_config()` rebuild the Context and IR arena and clear the latch; `reset_assertions()` and
`pop()` preserve it. Timeout, cancellation, resource exhaustion including `IdentityCapacity` and `Memory`, and input
errors never latch the session. A stopped cold check returns reasoned `Unknown`; a later valid check remains usable. In
proof-enabled mode, an `Unsat` result is committed only after the retained terminal and its used original assertions and
discharged assumptions pass independent checking. A build without the `proofs` feature rejects proof-enabled session
configuration.

A caller that needs named unsat cores enables them with `set_produce_unsat_cores(true)` before the check, names
assertions, and keeps the check's query from `PreparedCheck::snapshot`; `produce_unsat_cores()` reports the setting.
`reset_assertions()` keeps it, while `reset()` and `reset_with_config()` clear it. The setting changes no check result.
In a `certify` build, `checked_unsat_core` takes that query, the SMT-LIB text of the live declarations, definitions, and
assertions, and limits. It returns the original `AssertionId` values of named assertions, in source order, refuted with
the unnamed background: the shrunk core, or else every live name. A quantified UF check first probes original support
retained from its accepted ground refutation, then tries chunk and individual deletion. Each accepted reduction requires
an isolated re-solve through the checked quantified loop; undecided probes keep the larger set. The walk gets half the
caller's timeout, or one second per live name without a timeout. Each probe gets a quarter of the remaining walk
allowance. Without a checked reduction, the source-bound full list uses the current accepted refutation. A quantified BV
core requires an isolated checked BV re-solve of the full original list; a failed re-solve returns
`NamedCoreRefusal::Unverified`. It refuses with a `NamedCoreRefusal` and no ids when the setting is off at the check or
now, before any check, after `sat` or `unknown`, after a check with temporary assumptions, after any later mutation, for
another check's query, and when the route has no checked full-list fallback and neither list re-solves `unsat`. Source
validation accepts only `set-logic`, `set-option`, `set-info`, supported declaration and definition commands, and
`assert`. Every other command, including `check-sat` and scope changes, returns `NamedCoreRefusal::SourceMismatch`
before either solve pass. Malformed source, missing textual assertion originals, or a mismatch with the query's
assertion bodies and names, definition originals, or sort and declaration signatures also returns `SourceMismatch`.
Comparison preserves input order and ignores source locations. Builds without `certify` have no core retrieval.

The `session-named-core` [Session tests](../../src/session/tests/named_core_tests.rs) check source-ordered original ids,
the refusals, the option across both resets, and which names a self-check releases.

A Session configured with `Logic::Uf` also asserts quantified formulas. `Session::forall` and `Session::exists` bind one
variable of a sort over a Boolean body, and `Session::bound_variable` names the variable of an enclosing quantifier by
de Bruijn index, innermost zero. `Session::pattern` wraps a quantifier body with one trigger group. Each builder applies
a reserved declaration that no scope pops; `Session::quantified_operator` names the operator a declaration spells, and a
Boolean bound variable is no assumption literal. An assertion must be closed: an unbound variable returns
`SessionError::OpenAssertion`, a variable whose sort differs from its binder's returns a sort mismatch, and the session
is unchanged. Under `Logic::QfUf`, quantified syntax returns `SessionError::QuantifierOutsideLogic`. Each assertion
keeps its term; the check captures its original syntax. A quantified check never returns `Sat`. With `certify`, it
returns `Unsat` only for a refutation the quantified checker accepted; a refused one returns
`UnknownReason::CertificateRejected` and the next check rebuilds. Without `certify`, it returns
`UnknownReason::IncompleteReasoning`. `get_value` of a term holding quantified syntax returns
`ModelAccessError::Input(SessionError::UnsupportedModelQuery)` and keeps the handle. `checked_unsat_core` after a
quantified `Unsat` returns a checked reduced core or its validated full-list fallback in source order. Proof mode
refuses `Logic::Uf` with `SessionError::UnsupportedProofLogic`.

The `session-quantified` [Session tests](../../src/session/tests/quantified_tests.rs) cover the binder builders and
their reserved declarations, open and mis-sorted assertions, the logic refusal, captured originals against an
independent reader, `let` under binders, the refused model query, checked `Unsat` with and without assumptions,
`Unknown` for a satisfiable script, and a false original or assumption vetoed through the finalizer with the next check
recovering.

[Native solving tests](../../tests/native_solving.rs) exercise `sat_handle_exists_only_for_prebuilt_certified_model` and
`totalization_covers_unused_sort_constant_function_and_boolean_uf`. Private [Session tests](../../src/session.rs)
exercise `missing_altered_or_inconsistent_reconstruction_never_publishes_sat_and_next_check_recovers` and
`model_render_fault_preserves_committed_handle_and_retry` through injected reconstruction and rendering failures.

Private [Session tests](../../src/session.rs) exercise
`certificate_veto_discards_conclusive_proposals_without_publishing_artifacts`, including a retained proof backend and
next-check recovery. `proof_incomplete_keeps_reason_under_late_stop_and_discards_search` checks the dormant proof
outcome. `failed_rebuild_latches_unusable_session_until_full_reset` checks error phases, both full resets, and partial
resets. `stops_and_input_errors_do_not_latch_failed_rebuild` checks nonfatal recovery. The private finalizer injection
complements the public producer faults. Paired [CLI adapter tests](../../src/main.rs) check the reason and error
spellings.

[Public Session tests](../../tests/certify_public.rs) exercise the selected backend with accepted encoding and symmetry
fixtures, resource stops, and original proof modes. In the explicit injection build,
`public_session_fault_subprocess_matrix_vetoes_and_recovers` isolates six one-shot faults in child processes and checks
artifact absence, stale model rejection, scopes, resets, and next-check recovery.
[Session certify tests](../../src/session/tests/certify_tests.rs) verify actual accepted `Lemma` evidence, cold-rebuild
state, named-core denial, and the fixed-size public-path producer census.
`checked_boolean_term_alias_assumptions_reach_public_answer_ingress` verifies checked UNSAT for authenticated Boolean
term aliases under temporary assumptions and ordinary assertions.
`selected_repeated_memory_stops_account_retired_allocations_and_drain_disposal` measures real process RSS and swap while
retired storage waits on the existing disposal worker, then checks repeated memory finalization and recovery.

[Native consumer tests](../../../native-consumer/tests/certify.rs) exercise
`native_selected_encodings_and_proof_modes_accept_without_injection` in all four native feature combinations.
`native_certify_fault_subprocess_matrix_vetoes_and_recovers` runs explicitly with `axiom-smt/test-panic-injection`,
isolating six producer faults and a temporary-assumption case. The checks cover exact `CertificateRejected`, stale model
and proof denial, recovery after the one-shot veto, scope removal, and resets. Original proof mode accepts UNSAT
independently in the combined-feature build.

The `runtime-memory` [runtime test](../../src/runtime_memory.rs)
`shared_governor_stops_sessions_survives_reset_and_recovers` checks two attached Sessions, reset retention, and recovery
after pressure clears; `memory_priority_and_counter_stops_follow_the_same_poll` checks Memory stop priority.

The `native-memory-recovery` [Session tests](../../src/session.rs)
`memory_stop_sheds_before_commit_and_recaptures_exact_originals` and
`finalizer_sheds_late_memory_for_incomplete_and_certificate_veto` check completed disposal, exact-original recovery, and
late-stop priority in both backends. The [runtime tests](../../src/runtime_memory.rs)
`resume_margin_gates_exact_recapture_without_stopping_fresh_search` and
`larger_worker_stack_reserves_stop_and_recapture_space_in_both_scopes` check the extra recapture reserve and larger
configured worker-stack accounting.

The `native-arrays` [Session tests](../../src/session/array/tests.rs) check the native constructors, every admission
refusal, exhausted bounds, temporary assumptions, named unsupported operations, and next-check recovery.
`array_session_read_over_write_is_checked_unsat_in_every_build` requires matched instances and accepted `Lemma`
evidence. `array_session_false_original_assertion_vetoes_sat_and_model_then_recovers` and
`array_session_false_temporary_assumption_vetoes_sat_and_model_then_recovers` check both original-evaluation vetoes.
`array_session_altered_lemma_withholds_unsat_then_corrected_check_succeeds` and
`array_session_uf_certificate_veto_is_mandatory_in_every_build_and_recovers` check both UNSAT gates.
`array_session_one_hundred_repeated_checks_add_no_terms_or_declarations` measures the storage policy, and
`array_session_pop_never_promotes_generated_lemmas_or_witnesses_to_originals` checks scope isolation.
