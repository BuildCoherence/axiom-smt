---
type: architecture
component: axiom-smt-worker
lifecycle: implemented
shape: [pipeline]
summary: "The worker component owns immutable Worker Bases, private replay, checked Lemma Exchange, and scoped two-worker arbitration for one captured check."
owns:
  - crates/axiom-smt/src/engine/worker/**
---

# Worker — `crates/axiom-smt/src/engine/worker`

Architecture document: rationale settled before implementation is cited, not restated; a "<key> § N" reference resolves
against the matching cites key.

The worker component owns immutable [Worker Base](GLOSSARY.md#worker-base)s, private replay, checked
[Lemma Exchange](GLOSSARY.md#lemma-exchange), and scoped two-worker arbitration for one captured check.

```mermaid
flowchart LR
    CORE["src/engine"]:::neighbour -->|"base::BaseLit, base::BaseLit::from_encoder, base::BaseAtom, base::BaseClause, base::BaseTerm, base::BaseVariable, base::BaseError, base::FrozenEncoding, base::WorkerBase, base::WorkerBase::freeze"| C
    subgraph this["src/engine/worker"]
        C["Worker"]:::component
    end
    C -->|"frozen capture graphs, checked artifacts, reconstruction state, typed atom identities, hash collections"| CORE
    C -->|"private solver allocation, signed literals, checked artifact admission, Boolean search"| SAT["src/engine/sat"]:::neighbour
    C -->|"typed term and atom bindings, private equality state"| TH["src/engine/theory"]:::neighbour
    C -->|"theory-lemma rules, ordered original-term witnesses"| CERT["src/certify"]:::neighbour
    C -->|"check start, timeout, memory signal, worker cancellation, stop reasons"| CONTROL["src/check_control.rs"]:::neighbour
    C -->|"immutable capture identity, scope and assumption context, cancellation tokens"| QUERY["src/query.rs"]:::neighbour
    C -->|"term operators, sorts, declaration identities"| TERM["src/term.rs"]:::neighbour
    classDef component fill:#cfe2f3,stroke:#2b6cb0,stroke-width:2px,color:#000;
    classDef neighbour fill:#eeeeee,stroke:#999999,color:#000;
    classDef external fill:#fff2cc,stroke:#d6b656,color:#000;
```

**Figure 1** — The figure shows the worker component and its one-hop consumers and dependencies.

## 1. Boundary

### Owns

| Area               | Files                      | Responsibility                                                                                                                                                  |
| ------------------ | -------------------------- | --------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| Worker bases       | `base.rs`                  | The base retains immutable captures, detached term recipes, canonical clauses, semantic atom mappings, provenance, and reconstruction state.                    |
| Worker replay      | `instance.rs`              | Worker replay materializes private SAT and [Theory Hub](GLOSSARY.md#theory-hub) state through checked atom and literal translations.                            |
| Lemma exchange     | `exchange.rs`              | The exchange carries accepted theory lemmas between checked workers over base atom identities through bounded channels.                                         |
| Worker arbitration | `coordinator.rs`, `mod.rs` | The [Arbiter](GLOSSARY.md#arbiter) serializes [Candidate](GLOSSARY.md#candidate) validation and orders terminal outcomes. The module declares the worker units. |
| Scoped run         | `scoped.rs`                | The run starts two workers under one check deadline and applies arbiter commands before returning after every started worker joins.                             |

### Does not own

- **Base construction and checked search** — `axiom-smt-engine-core` owns `crates/axiom-smt/src/engine/encode.rs` and
  `crates/axiom-smt/src/engine/encode/worker_check.rs`. The encoder records the base and runs the checking certificate sink.
- **SAT search and literals** — `axiom-smt-sat` owns private Boolean search, signed literals, and artifact admission.
- **Theory identity** — `axiom-smt-theory` owns shared theory identity, reversible equality reasoning, and closed
  clause-bound EUF witness export.
- **Certificate acceptance** — no architecture document covers `crates/axiom-smt/src/certify/`; that directory owns independent
  theory-witness validation.
- **Check control and capture** — no architecture document covers `crates/axiom-smt/src/check_control.rs` or
  `crates/axiom-smt/src/query.rs`; those files own stop origins and query identity.

### Dependency direction

The engine core and worker component import each other, and base types live here because private replay shares their
immutable capture. The component, `build_worker_base`,
and the engine core's checked-worker run compile only under the non-default Cargo feature `two-worker`.
`build_worker_base` has callers only in tests, and the checked-worker run compiles only in test builds. The weekly
hosted run tests the feature.

## 2. Seams

Every symbol not listed is internal to this component.

| Seam                          | Consumer    | Counterpart           | Contract                                                                                                                         |
| ----------------------------- | ----------- | --------------------- | -------------------------------------------------------------------------------------------------------------------------------- |
| `base::BaseLit`               | Engine core | axiom-smt-engine-core | Names a signed base variable independently of a worker allocation.                                                               |
| `base::BaseLit::from_encoder` | Engine core | axiom-smt-engine-core | Preserves the encoder literal's variable and polarity in the base numbering.                                                     |
| `base::BaseAtom`              | Engine core | axiom-smt-engine-core | Carries a Hub-registered atom, its kind, and its signed base binding.                                                            |
| `base::BaseClause`            | Engine core | axiom-smt-engine-core | Carries the ordered clause literals and the clause's artifact identity.                                                          |
| `base::BaseTerm`              | Engine core | axiom-smt-engine-core | Carries a detached typed term recipe with ordered arguments and its optional base literal.                                       |
| `base::BaseVariable`          | Engine core | axiom-smt-engine-core | Distinguishes constants, definitions, and semantic atoms in the frozen encoding.                                                 |
| `base::BaseError`             | Engine core | axiom-smt-engine-core | Distinguishes stopped construction, invalid artifacts, incompatible captures, and malformed literal or atom bindings.            |
| `base::FrozenEncoding`        | Engine core | axiom-smt-engine-core | Transfers detached term recipes, clauses, assumptions, atom bindings, checked artifacts, and reconstruction state into the base. |
| `base::WorkerBase`            | Engine core | axiom-smt-engine-core | Owns one immutable capture and its common clause context; replay consumers share the same base identity.                         |
| `base::WorkerBase::freeze`    | Engine core | axiom-smt-engine-core | Validates the checked ledger, literal bounds, and atom bindings before publishing the immutable base.                            |

## 3. Operational shape

### Pipeline

Worker replay and the engine core's checked run independently consume the base, and replay has only its own tests as
consumers. No shipped path calls Lemma Exchange, the arbiter, or the scoped run.

1. Base freeze validates the checked ledger, literal bounds, and atom bindings before publishing the immutable capture
   and common clause context.
2. Worker replay rebuilds detached term recipes, clauses, and ordered assumptions inside private solvers through checked
   atom and literal maps.
3. The scoped run starts both workers under the check's one deadline before the arbiter processes their events.
4. Partial startup cleanup stops and joins started workers, preserving their failure or unwinding before permitting
   fallback after a start error.
5. Lemma Exchange holds offers until checker acceptance, sends accepted lemmas through bounded outboxes over base atom
   identities, translates arrivals, and brackets imports.
6. Incoming lemmas are taken in capacity-bounded batches, with stop polls before each take and between full batches.
7. Parent stop observation precedes processing each received worker event and entering queued validation.
8. Candidate arbitration serializes validation commands and orders failure, the check's stop, selected candidates, then
   reasoned unknown.
9. Candidate validation polls the check's control, returns at its stop, and never waits for a worker.
10. Run completion joins every started worker, retains the selected unwinding payload, and forgets all other unwinding
    payloads before returning.

## 4. Invariants

### I-1. Worker bases publish only Hub-registered atoms under their exact capture and common clause context.

A base that accepts another capture imports clauses under changed scopes or assumptions. A base that publishes auxiliary
identities or symmetry choices admits unsound worker clauses.

Guard: test:worker_base_atoms_round_trip_and_auxiliaries_have_no_atom,
test:worker_base_rejects_changed_scope_assumptions_and_capture. See: § 3 "Base freeze",
[architecture-engine-core.md § 3 "Worker base construction"](architecture-engine-core.md#3-operational-shape).

### I-2. Worker translations preserve atom identity and polarity and reject incompatible base or worker identities before publication or import.

A worker that equates private variable numbers imports a different atom or check context. A worker that publishes
constants, definitions, or private auxiliaries exports clauses without semantic atom identities.

Guard: test:private_and_definition_literals_are_not_publishable,
test:scope_or_assumption_change_rejects_old_worker_import. See: § 3 "Worker replay".

### I-3. Lemma Exchange sends a clause only after the exporting worker's checker accepts it.

An exchange that sends a held clause before the exporting checker accepts it circulates rejected reasoning.

Guard: test:lemma_its_checker_rejects_is_not_exported. See: § 3 "Lemma Exchange",
[architecture-engine-core.md I-16](architecture-engine-core.md#i-16-checked-worker-import-requires-receiver-preflight-and-checker-acceptance-before-sat-admission).

### I-4. The arbiter validates one candidate at a time and orders failure, the check's stop, selection, then reasoned unknown.

Concurrent candidate validation can select incompatible results. Publication over failure or the check's stop admits
rejected evidence. A parent that omits the check-stop poll before recording the last join can publish after
cancellation.

Guard: test:every_reachable_state_keeps_the_arbitration_rules,
test:users_stop_before_publication_outranks_the_selected_candidate. See: § 3 "Candidate arbitration".

### I-5. The scoped run joins every started worker before returning, and worker controls measure the check's original deadline.

A return before every started worker joins can hide its failure. A worker control that restarts its clock extends the
check's deadline.

Guard: test:partial_start_preserves_checked_failure_after_join,
test:one_original_deadline_governs_both_workers_and_the_parent. See: § 3 "The scoped run".

### I-6. Workers signal exit before stopping peers, and the parent stops workers on acceptance, failure, or the check's stop.

A worker that stops its peer before signalling exit can strand the parent. The parent stops the loser on acceptance and
both workers on failure or the check's stop. A parent that reports an internal stop as the check's stop cancels a check
without user cancellation.

Guard: test:exit_guard_signals_the_exit_before_it_stops_the_peer,
test:loser_is_stopped_by_its_internal_flag_and_the_users_token_stays_unset. See: § 3 "The scoped run", I-4.

### I-7. Partial startup preserves worker failure or unwinding; the run forgets every unselected unwinding payload.

A run that replaces a worker's failure with a start error permits fallback and commits an answer after rejected
reasoning. A cleanup that drops an unselected payload can unwind and abort the process.

Guard: test:partial_start_preserves_unwinding_after_join, test:parent_unwinding_forgets_worker_payload_without_aborting.
See: § 3 "Partial startup cleanup", § 3 "Run completion".

### I-8. The parent applies an observed check stop before validation; validation polls that control and never waits for workers.

A parent that enters queued validation after observing stop delays its searching peer's cancellation. A validator that
waits for a worker can deadlock the joins.

Guard: test:observed_stop_precedes_queued_validation_and_joins_both_workers. See: § 3 "Parent stop observation", I-4.

## 5. Decisions and alternatives

- **The two-worker run uses scoped standard threads and bounded standard channels behind a pure arbiter.** A search
  occupies an operating-system thread, and a scope cannot return while a borrowed worker lives. The arbiter starts no
  thread. Rejected: an asynchronous runtime for the workers, which cannot bound the stopping of blocking work; shared
  ownership of the base as the thread-lifetime mechanism, which permits a worker to outlive its check.
- **Lemmas travel directly between workers through one bounded queue each way; the parent holds no lemma-queue
  endpoint.** Direct queues keep exchange moving during parent validation and expose the end of the peer's search to the
  sender. Rejected: parent forwarding, which introduces an uncounted second-queue loss, suspends exchange during
  validation, and keeps copying witnesses after the peer's search ends. A bounded queue in each direction limits pending
  witnesses without adding another forwarding stage.
