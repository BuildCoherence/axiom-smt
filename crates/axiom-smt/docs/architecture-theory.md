---
type: architecture
component: axiom-smt-theory
lifecycle: implemented
shape: [pipeline]
summary: "The Theory Hub coordinates shared theory identity, reversible equality reasoning, and closed clause-bound EUF witness export for the engine."
owns:
  - crates/axiom-smt/src/engine/theory/**
  - crates/axiom-smt/src/engine/euf/**
  - crates/axiom-smt/src/engine/theory.rs
---

# Theory Hub — `crates/axiom-smt/src/engine/theory`

> Architecture document: rationale settled before implementation is cited, not restated; a "<key> § N" reference resolves
> against the matching cites key.

The [Theory Hub](GLOSSARY.md#theory-hub) coordinates shared theory identity, reversible equality reasoning, and closed
clause-bound EUF witness export for the engine.

```mermaid
flowchart LR
    S["src/session.rs"]:::neighbour -->|"euf::EufStats"| C
    B["src/bin/axiom-sat.rs"]:::neighbour -->|"theory::NoTheory"| C
    SAT["src/engine/sat"]:::neighbour -->|"theory::Theory, theory::Theory::certificate_payload, theory::TheoryCtx, theory::TheoryRequests, theory::FinalCheck, theory::LemmaKind, theory::CallbackError, theory::TheoryValue, theory::TheoryValueKind, theory::Theory::preferred_phase, theory::NoTheory"| C
    EC["src/engine"]:::neighbour -->|"euf::EufStats, euf::Euf, euf::FuncId, euf::NodeId, theory::TheoryHub::saved_disequalities, theory::Theory, theory::TheoryCtx, theory::TheoryRequests, theory::FinalCheck, theory::TheoryValueKind, theory::NoTheory, theory::lia::integer_problem::solve_integer_problem, theory::lia::integer_problem::IntegerProblem, theory::lia::integer_problem::IntegerNode, theory::lia::integer_problem::IntegerOutcome, theory::lia::integer_problem::IntegerIncomplete, theory::lia::integer_problem::IntegerPolicy"| C
    W["src/engine/worker"]:::neighbour -->|"euf::FuncId, euf::NodeId"| C
    E["src/elaboration/real_syntax"]:::neighbour -->|"lra::join::SearchPolicy, lra::join::check_lowered_for_core, lra::join::check_lowered_model, lra::join::check_lowered_default_model, lra::join::check_lowered_refinement_model, lra::integer_join::check_integer, lra::integer_join::check_integer_saved_phases, lra::integer_join::check_integer_lazily, lra::integer_join::check_integer_default_lazily, lra::integer_join::check_integer_for_core, lra::integer_join::check_integer_full, lra::integer_join::Branching, lra::integer_join::check_integer_full_with_branching, lra::integer_join::check_integer_default, lra::integer_join::IntegerPreparation, lra::integer_join::IntegerPreparation::new, lra::integer_join::IntegerPreparation::check, lra::integer_join::NativeIntegerSearch, lra::integer_join::NativeIntegerSearch::new, lra::integer_join::NativeIntegerSearch::advance, lra::integer_join::NativeIntegerSearch::with_preparation, lra::integer_join::NativeIntegerSearch::into_preparation, lra::integer_join::NativeIntegerSearch::completed, lra::integer_join::CheckedIntegerSearch, lra::integer_join::CheckedIntegerSearch::new, lra::integer_join::CheckedIntegerSearch::advance, lra::integer_join::CheckedIntegerSearch::with_preparation, lra::integer_join::CheckedIntegerSearch::into_preparation"| C
    F["src/script_route/ufla/finite_domain.rs"]:::neighbour -->|"euf::Euf, euf::FuncId, euf::NodeId, theory::Theory, theory::TheoryCtx, theory::TheoryRequests"| C
    G["src/script_route/ufla.rs and src/script_route/ufla/combination.rs"]:::neighbour -->|"lra::combination::run, lra::combination::run_with_predicates, lra::combination::Preparation, lra::combination::Preparation::new, lra::combination::run_reusing, lra::combination::Interface, lra::combination::Predicate, lra::combination::Domain, lra::combination::Run"| C
    subgraph this["src/engine/theory"]
        C["Theory Hub"]:::component
    end
    C -->|"ir::AtomId, ir::AtomKind, ir::IrId, ir::LocalAtomKind, hash::FxHashMap, hash::FxHashSet, hash::FxHasher, datatype::plugin::DatatypePlugin, lra::atoms::AtomSolver, lra::atoms::AtomTable, lra::atoms::AtomTable::row_count, lra::atoms::AtomTable::has_equality_atoms, lra::atoms::AtomSolver::use_blands_rule, lra::atoms::AtomSolver::split_disequalities_lazily, lra::atoms::AtomSolver::intern_root, lra::atoms::AtomSolver::uses_difference, lra::atoms::AtomSolver::enable_difference, lra::atoms::AtomSolver::path_propagations, lra::atoms::AtomSolver::preferred_phase, lra::atoms::AtomSolver::integer_patch, lra::atoms::solver::DifferenceIncomplete"| EC
    C -->|"reader::SExprReader, reader::SExpr"| R["src/reader.rs"]:::neighbour
    C -->|"Session constants for the integer problem"| S
    C -->|"a certificate sink that certifies nothing"| CE["src/certify"]:::neighbour
    C -->|"lit::LBool, lit::Lit, lit::Var, sat::extension::ExtensionCtx, sat::extension::ExtensionVar, sat::extension::AssignmentId, sat::extension::AssignmentReason, sat::extension::ExtensionEntry, the SAT search over the integer problem"| SAT
    classDef component fill:#cfe2f3,stroke:#2b6cb0,stroke-width:2px,color:#000;
    classDef neighbour fill:#eeeeee,stroke:#999999,color:#000;
    classDef external fill:#fff2cc,stroke:#d6b656,color:#000;
```

**Figure 1** — The figure shows the Theory Hub and its one-hop neighbours.

## 1. Boundary

### Owns

| Area                | Files                              | Responsibility                                                                                                                                     |
| ------------------- | ---------------------------------- | -------------------------------------------------------------------------------------------------------------------------------------------------- |
| Theory coordination | `euf/**`, `theory.rs`, `theory/**` | The Theory Hub owns shared theory identity, reversible equality reasoning, static plugin coordination, and closed clause-bound EUF witness export. |

### Does not own

- **Engine encoding and orchestration** — the encoder, IR arena, and artifact streams belong to `axiom-smt-engine-core`.
  That component owns the Boolean encoding and the checked answer artifacts.
- **Worker replay** — `axiom-smt-worker` owns private solver replay and checked translation of base atom identities.
- **SAT search and literals** — the CDCL search and the literal type belong to `axiom-smt-sat`. The Theory Hub consumes
  SAT literals and the extension context but owns no search or literal.
- **Certificate checking rules** — `crates/axiom-smt/src/certify/` validates the exported EUF witnesses and per-witness
  equality state. No architecture doc covers that directory; its tests hold those rules.

### Dependency direction

The Theory Hub owns the shared theory identity the engine core and the SAT core both bind. Neither imports theory state
into its own storage. The EUF witness export is closed and clause-bound, so the certifier reads only the exported
evidence. Public arithmetic routes use the arithmetic joins. Numeric UF scripts also use a private combined search to
propose models and congruence instances.

## 2. Seams

Every symbol not listed is internal to this component.

| Seam                                     | Consumer    | Counterpart           | Contract                                                                                                                                                                                               |
| ---------------------------------------- | ----------- | --------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------ |
| `theory::TheoryHub::saved_disequalities` | Engine core | axiom-smt-engine-core | Reads explicit disequalities from saved operand roots and false equality nodes under caller control, with fallible reservation. These hints guide quantified proposals and convey no checked evidence. |

| Seam                                                  | Consumer                                                                                                                                           | Counterpart                                      | Contract                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                            |
| ----------------------------------------------------- | -------------------------------------------------------------------------------------------------------------------------------------------------- | ------------------------------------------------ | --------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `euf::EufStats`                                       | `crates/axiom-smt/src/session.rs`, Engine core                                                                                                     | unowned, axiom-smt-engine-core                   | Reports equality-reasoning counters.                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                |
| `euf::Euf`                                            | Engine core, `crates/axiom-smt/src/script_route/ufla/finite_domain.rs`                                                                             | axiom-smt-engine-core, unowned                   | Names a congruence-closure state owned by its consumer.                                                                                                                                                                                                                                                                                                                                                                                                                                                                                             |
| `euf::FuncId`                                         | Engine core, Worker, `crates/axiom-smt/src/script_route/ufla/finite_domain.rs`                                                                     | axiom-smt-engine-core, axiom-smt-worker, unowned | Names one EUF function node the engine binds and compares.                                                                                                                                                                                                                                                                                                                                                                                                                                                                                          |
| `euf::NodeId`                                         | Engine core, Worker, `crates/axiom-smt/src/script_route/ufla/finite_domain.rs`                                                                     | axiom-smt-engine-core, axiom-smt-worker, unowned | Names one EUF congruence node the engine binds and compares.                                                                                                                                                                                                                                                                                                                                                                                                                                                                                        |
| `theory::NoTheory`                                    | `crates/axiom-smt/src/bin/axiom-sat.rs`, SAT core, Engine core                                                                                     | unowned, axiom-smt-sat, axiom-smt-engine-core    | Runs the SAT core without theory consequences. Holds no certificate bindings.                                                                                                                                                                                                                                                                                                                                                                                                                                                                       |
| `theory::Theory`                                      | SAT core, Engine core, `crates/axiom-smt/src/script_route/ufla/finite_domain.rs`                                                                   | axiom-smt-sat, axiom-smt-engine-core, unowned    | Delivers fixed-point assignments and restores theory levels during SAT backtracking. A default-off constant opts a theory into Exact Choices.                                                                                                                                                                                                                                                                                                                                                                                                       |
| `theory::Theory::preferred_phase`                     | SAT core                                                                                                                                           | axiom-smt-sat                                    | Returns an optional polarity for the selected Boolean variable. The query changes no assignments, clauses, callback requests, or acceptance state.                                                                                                                                                                                                                                                                                                                                                                                                  |
| `theory::Theory::certificate_payload`                 | SAT core                                                                                                                                           | axiom-smt-sat                                    | Returns a closed `certify::TheoryPayload` for the exact submitted theory clause. Missing evidence returns `None`; the disabled sink never requests a payload.                                                                                                                                                                                                                                                                                                                                                                                       |
| `theory::TheoryCtx`                                   | SAT core, Engine core, `crates/axiom-smt/src/script_route/ufla/finite_domain.rs`                                                                   | axiom-smt-sat, axiom-smt-engine-core, unowned    | Queues theory consequences without mutating the SAT trail during a callback. An attached SAT choice context receives [Exact Choice](GLOSSARY.md#exact-choice)s and choice conflicts only during search callbacks.                                                                                                                                                                                                                                                                                                                                   |
| `theory::TheoryRequests`                              | SAT core, Engine core, `crates/axiom-smt/src/script_route/ufla/finite_domain.rs`                                                                   | axiom-smt-sat, axiom-smt-engine-core, unowned    | Retains one callback’s consequences until SAT applies them.                                                                                                                                                                                                                                                                                                                                                                                                                                                                                         |
| `theory::FinalCheck`                                  | SAT core, Engine core                                                                                                                              | axiom-smt-sat, axiom-smt-engine-core             | Distinguishes complete acceptance, requested progress, and reasoned incompleteness.                                                                                                                                                                                                                                                                                                                                                                                                                                                                 |
| `theory::LemmaKind`                                   | SAT core                                                                                                                                           | axiom-smt-sat                                    | Distinguishes clauses submitted without a [Validity Guard](GLOSSARY.md#validity-guard), [Guarded Clause](GLOSSARY.md#guarded-clause)s under a global Validity Guard, and Guarded Clauses under an assumption Validity Guard.                                                                                                                                                                                                                                                                                                                        |
| `theory::CallbackError`                               | SAT core                                                                                                                                           | axiom-smt-sat                                    | Identifies a rejected callback request, Exact Choice, or choice conflict before SAT applies it.                                                                                                                                                                                                                                                                                                                                                                                                                                                     |
| `theory::TheoryValue`                                 | SAT core                                                                                                                                           | axiom-smt-sat                                    | Carries one typed theory value with its sort.                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                       |
| `theory::TheoryValueKind`                             | SAT core, Engine core                                                                                                                              | axiom-smt-sat, axiom-smt-engine-core             | Distinguishes Boolean, equivalence-class, and exact Real values.                                                                                                                                                                                                                                                                                                                                                                                                                                                                                    |
| `theory::lia::integer_problem::solve_integer_problem` | Engine core                                                                                                                                        | axiom-smt-engine-core                            | Solves one linear integer problem by branch and bound in the Hub's arithmetic plugin, under the caller's control and per-attempt branch bound. Pivot exhaustion doubles the next attempt's pivot allowance. It answers an integral model, unsat, or the typed incompleteness, never a panic. Its unsat carries no certificate. The caller selects least-fill or first-eligible simplex pivots with `IntegerPolicy`.                                                                                                                                 |
| `theory::lia::integer_problem::IntegerPolicy`         | Engine core                                                                                                                                        | axiom-smt-engine-core                            | Selects the integer model search order. Least-fill is the ordinary strings policy; first-eligible is a bounded candidate recovery after a word-construction decline.                                                                                                                                                                                                                                                                                                                                                                                |
| `theory::lia::integer_problem::IntegerProblem`        | Engine core                                                                                                                                        | axiom-smt-engine-core                            | Carries the integer variables, the linear atoms over them, the Boolean structure over the atoms, and the asserted nodes.                                                                                                                                                                                                                                                                                                                                                                                                                            |
| `theory::lia::integer_problem::IntegerNode`           | Engine core                                                                                                                                        | axiom-smt-engine-core                            | Names one node of the problem's Boolean structure: an atom, or a negation, conjunction or disjunction of earlier nodes.                                                                                                                                                                                                                                                                                                                                                                                                                             |
| `theory::lia::integer_problem::IntegerOutcome`        | Engine core                                                                                                                                        | axiom-smt-engine-core                            | Distinguishes an exact model of every variable, unsat, and the typed incompleteness.                                                                                                                                                                                                                                                                                                                                                                                                                                                                |
| `theory::lia::integer_problem::IntegerIncomplete`     | Engine core                                                                                                                                        | axiom-smt-engine-core                            | Distinguishes the branch bound, the pivot bound, a stop, and every other incompleteness.                                                                                                                                                                                                                                                                                                                                                                                                                                                            |
| `lra::join::SearchPolicy`                             | `crates/axiom-smt/src/elaboration/real_syntax/lowering/driver.rs`                                                                                  | unowned                                          | Separates first-attempt work, model phases, checked bound propagation, and lazy disequality splits. Original CERTIFY QF_LRA and QF_RDL routes and CERTIFY pure-real quantified arithmetic producer queries opt into propagation; a QF_RDL policy also keeps the checked difference graph for its model-phase search. The quantified final checker retains its original policy. Only the real factor cover's model proposals split disequalities lazily, in both attempts.                                                                           |
| `lra::join::check_lowered_for_core`                   | `crates/axiom-smt/src/elaboration/real_syntax/lowering/driver.rs`                                                                                  | unowned                                          | Runs the certified join and returns its decision with optional candidate positions of original assertion roots. `QF_LRA` and `QF_RDL` callers supply separate model-phase and width-scaled first-attempt policies, permitting one fresh first-eligible retry on typed pivot exhaustion.                                                                                                                                                                                                                                                             |
| `lra::join::check_lowered_model`                      | `crates/axiom-smt/src/elaboration/real_syntax/lowering/driver.rs`                                                                                  | unowned                                          | Runs checked Real arithmetic, including empty assertions and problems without Real variables, and returns the evaluated model beside a SAT decision. `QF_LRA` and `QF_RDL` callers supply separate model-phase and width-scaled first-attempt policies, permitting one fresh first-eligible retry on typed pivot exhaustion.                                                                                                                                                                                                                        |
| `lra::join::check_lowered_default_model`              | `crates/axiom-smt/src/elaboration/real_syntax/lowering/driver.rs`                                                                                  | unowned                                          | Returns an exactly evaluated model or a solver refutation. `QF_LRA` and `QF_RDL` callers supply separate model-phase and width-scaled first-attempt policies, permitting one fresh first-eligible retry on typed pivot exhaustion.                                                                                                                                                                                                                                                                                                                  |
| `lra::integer_join::check_integer`                    | `crates/axiom-smt/src/elaboration/real_syntax/int_lowering/pipe.rs`                                                                                | unowned                                          | Runs checked integer arithmetic in either build. Only checker-accepted refutations return `CheckedUnsat`.                                                                                                                                                                                                                                                                                                                                                                                                                                           |
| `lra::integer_join::check_integer_saved_phases`       | `crates/axiom-smt/src/elaboration/real_syntax/int_lowering/pipe.rs`                                                                                | unowned                                          | Runs checked integer arithmetic with saved SAT phases for quantified candidates; proof and original-model checks retain their ordinary contracts.                                                                                                                                                                                                                                                                                                                                                                                                   |
| `lra::integer_join::check_integer_lazily`             | `crates/axiom-smt/src/elaboration/real_syntax/int_lowering/pipe.rs`                                                                                | unowned                                          | Runs checked integer arithmetic for a model proposal: disequalities split only once the model takes their excluded value. Only checker-accepted refutations return `CheckedUnsat`.                                                                                                                                                                                                                                                                                                                                                                  |
| `lra::integer_join::check_integer_default_lazily`     | `crates/axiom-smt/src/elaboration/real_syntax/int_lowering/pipe.rs`                                                                                | unowned                                          | Runs the default integer schedule for a model proposal with the same lazy disequality splits.                                                                                                                                                                                                                                                                                                                                                                                                                                                       |
| `lra::integer_join::check_integer_for_core`           | `crates/axiom-smt/src/elaboration/real_syntax/int_lowering/pipe.rs`                                                                                | unowned                                          | Runs the certified integer join and returns its result with optional candidate positions of backend assertion roots.                                                                                                                                                                                                                                                                                                                                                                                                                                |
| `lra::integer_join::check_integer_default`            | `crates/axiom-smt/src/elaboration/real_syntax/int_lowering/pipe.rs`                                                                                | unowned                                          | Returns a default integer result. The first outer check retains the existing schedule. Session controls may select native search after unproductive checks. The default build alternates capped native and selected difference searches with doubling work allowances. Positive branch exhaustion permits one first-eligible model probe with half of the caller's branch allowance, rounded up. An inconclusive probe retains the original limit. Stops and internal errors propagate. Completed probes add their counters to the retained result. |
| `lra::integer_join::NativeIntegerSearch`              | `crates/axiom-smt/src/elaboration/real_syntax/int_lowering/rewrite_search.rs`, `crates/axiom-smt/src/elaboration/real_syntax/int_lowering/pipe.rs` | unowned, unowned                                 | Retains one integer problem and the two model-search passes.                                                                                                                                                                                                                                                                                                                                                                                                                                                                                        |
| `lra::integer_join::NativeIntegerSearch::new`         | `crates/axiom-smt/src/elaboration/real_syntax/int_lowering/rewrite_search.rs`, `crates/axiom-smt/src/elaboration/real_syntax/int_lowering/pipe.rs` | unowned, unowned                                 | Captures the problem and the branch and pivot allowances.                                                                                                                                                                                                                                                                                                                                                                                                                                                                                           |
| `lra::integer_join::NativeIntegerSearch::advance`     | `crates/axiom-smt/src/elaboration/real_syntax/int_lowering/rewrite_search.rs`, `crates/axiom-smt/src/elaboration/real_syntax/int_lowering/pipe.rs` | unowned, unowned                                 | Resumes after a local polling-work stop under a fresh child control. Completed results carry no certified refutation authority.                                                                                                                                                                                                                                                                                                                                                                                                                     |
| `lra::integer_join::CheckedIntegerSearch`             | `crates/axiom-smt/src/elaboration/real_syntax/int_lowering/pipe.rs`                                                                                | unowned                                          | Owns the original integer arm's checked Lemma search across local work slices.                                                                                                                                                                                                                                                                                                                                                                                                                                                                      |
| `lra::integer_join::CheckedIntegerSearch::new`        | `crates/axiom-smt/src/elaboration/real_syntax/int_lowering/pipe.rs`                                                                                | unowned                                          | Captures the original problem and the branch and pivot allowances.                                                                                                                                                                                                                                                                                                                                                                                                                                                                                  |
| `lra::integer_join::CheckedIntegerSearch::advance`    | `crates/axiom-smt/src/elaboration/real_syntax/int_lowering/pipe.rs`                                                                                | unowned                                          | Resumes a locally stopped attempt with its reserved splits and unchanged allowances. Global stops and terminal results end the owner.                                                                                                                                                                                                                                                                                                                                                                                                               |
| `lra::join::check_lowered_refinement_model`           | `crates/axiom-smt/src/elaboration/real_syntax/lowering/driver.rs`                                                                                  | unowned                                          | Runs the certified join on original roots and trailing lemma roots. Lemma atoms bind with lemma sources, never with original sources.                                                                                                                                                                                                                                                                                                                                                                                                               |

| Seam                                    | Consumer                                                                                             | Counterpart      | Contract                                                                                                                                        |
| --------------------------------------- | ---------------------------------------------------------------------------------------------------- | ---------------- | ----------------------------------------------------------------------------------------------------------------------------------------------- |
| `lra::combination::run`                 | `crates/axiom-smt/src/script_route/ufla/combination.rs`                                              | unowned          | Searches scalar numeric UF plus linear arithmetic with source-derived integrality. Results confer no refutation authority.                      |
| `lra::combination::Preparation`         | `crates/axiom-smt/src/script_route/ufla.rs`, `crates/axiom-smt/src/script_route/ufla/combination.rs` | unowned, unowned | Owns bounded immutable numeric preparation across combination queries.                                                                          |
| `lra::combination::Preparation::new`    | `crates/axiom-smt/src/script_route/ufla.rs`, `crates/axiom-smt/src/script_route/ufla/combination.rs` | unowned, unowned | Creates an empty numeric-combination preparation owner.                                                                                         |
| `lra::combination::run_reusing`         | `crates/axiom-smt/src/script_route/ufla/combination.rs`                                              | unowned          | Reuses matching numeric preparation while rebuilding current query metadata, solver and evidence owners. Results grant no refutation authority. |
| `lra::combination::Interface`           | `crates/axiom-smt/src/script_route/ufla/combination.rs`                                              | unowned          | Carries one typed numeric term, its source-derived column, function identity, and earlier argument positions.                                   |
| `lra::combination::Domain`              | `crates/axiom-smt/src/script_route/ufla/combination.rs`                                              | unowned          | Distinguishes integer columns from Real columns.                                                                                                |
| `lra::combination::Run`                 | `crates/axiom-smt/src/script_route/ufla/combination.rs`                                              | unowned          | Returns an exact candidate model or source congruence pairs for separate checked replay.                                                        |
| `lra::combination::run_with_predicates` | `crates/axiom-smt/src/script_route/ufla/combination.rs`                                              | unowned          | Searches numeric interfaces and Boolean predicates with shared numeric arguments. Results confer no refutation authority.                       |
| `lra::combination::Predicate`           | `crates/axiom-smt/src/script_route/ufla/combination.rs`                                              | unowned          | Carries a Boolean function identity, ordered numeric argument positions, and an arithmetic truth atom.                                          |

| Seam                                                        | Consumer                                                                                                                                           | Counterpart      | Contract                                                                                                                                   |
| ----------------------------------------------------------- | -------------------------------------------------------------------------------------------------------------------------------------------------- | ---------------- | ------------------------------------------------------------------------------------------------------------------------------------------ |
| `lra::integer_join::IntegerPreparation`                     | `crates/axiom-smt/src/elaboration/real_syntax/int_lowering/pipe.rs`, `crates/axiom-smt/src/elaboration/real_syntax/int_lowering/rewrite_search.rs` | unowned, unowned | Owns reusable immutable arithmetic preparation across integer checks. Search and evidence owners remain fresh.                             |
| `lra::integer_join::IntegerPreparation::new`                | `crates/axiom-smt/src/elaboration/real_syntax/int_lowering/pipe.rs`, `crates/axiom-smt/src/elaboration/real_syntax/int_lowering/rewrite_search.rs` | unowned, unowned | Creates an empty preparation cache.                                                                                                        |
| `lra::integer_join::IntegerPreparation::check`              | `crates/axiom-smt/src/elaboration/real_syntax/int_lowering/pipe.rs`                                                                                | unowned          | Prepares the caller's current problem and selects a fresh default or checked Lemma search under the caller's limits.                       |
| `lra::integer_join::NativeIntegerSearch::with_preparation`  | `crates/axiom-smt/src/elaboration/real_syntax/int_lowering/pipe.rs`, `crates/axiom-smt/src/elaboration/real_syntax/int_lowering/rewrite_search.rs` | unowned, unowned | Transfers immutable preparation into a fresh native search. The first advance prepares current input under its child control.              |
| `lra::integer_join::NativeIntegerSearch::into_preparation`  | `crates/axiom-smt/src/elaboration/real_syntax/int_lowering/pipe.rs`, `crates/axiom-smt/src/elaboration/real_syntax/int_lowering/rewrite_search.rs` | unowned, unowned | Drops search owners and returns immutable preparation after a completed check. Unstarted searches preserve their untouched cache.          |
| `lra::integer_join::NativeIntegerSearch::completed`         | `crates/axiom-smt/src/elaboration/real_syntax/int_lowering/rewrite_search.rs`                                                                      | unowned          | Reports whether the owner reached a terminal result, including completion at a child work boundary.                                        |
| `lra::integer_join::CheckedIntegerSearch::with_preparation` | `crates/axiom-smt/src/elaboration/real_syntax/int_lowering/pipe.rs`                                                                                | unowned          | Transfers immutable preparation into a fresh checked Lemma search. The first advance prepares current input under its child control.       |
| `lra::integer_join::CheckedIntegerSearch::into_preparation` | `crates/axiom-smt/src/elaboration/real_syntax/int_lowering/pipe.rs`                                                                                | unowned          | Drops checked search owners before returning completed preparation. Partial, globally stopped, or defective preparation supplies no cache. |

Arithmetic support candidates confer no evidence for assertion subsets. The caller checks reduced queries through fresh
checked solves before releasing cores.

| Seam                                                   | Consumer                                                                            | Counterpart | Contract                                                                                                                                                                                        |
| ------------------------------------------------------ | ----------------------------------------------------------------------------------- | ----------- | ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `lra::integer_join::check_integer_full`                | `crates/axiom-smt/src/elaboration/real_syntax/int_lowering/pipe.rs`                 | unowned     | Runs integer arithmetic with complete Boolean checking in every build. `FullUnsat` carries the accepted empty-clause receipt bound to the caller's query and round.                             |
| `lra::integer_join::Branching`                         | `crates/axiom-smt/src/elaboration/real_syntax/int_lowering/nonlinear_refutation.rs` | unowned     | Selects integer split candidates for one check. `Combinations` permits equality-row combinations. `Variables` uses original integer coordinates.                                                |
| `lra::integer_join::check_integer_full_with_branching` | `crates/axiom-smt/src/elaboration/real_syntax/int_lowering/nonlinear_refutation.rs` | unowned     | Runs Full integer arithmetic with the caller's typed split policy and unchanged receipt contract. `Variables` omits combination preparation and selection, bound propagation, and model phases. |

## 3. Operational shape

### Pipeline

1. CDCL handoff validates ordered semantic witnesses
   against actual raw clauses under bound control.
2. Theory final check runs each active plugin at final effort and aggregates `Done`, `Progress`, or `Incomplete` for SAT
   candidate acceptance.
3. Model readout copies owned typed Theory Hub values after SAT accepts a complete satisfying assignment and before
   the solver is disposed.

Checked difference joins select the incremental graph under their profile policy; path implications carry independently checked Farkas witnesses.
Full-proof searches retain simplex.
Bounded integer offset-disequality proposals precede Boolean splitting and require exact validation against every asserted literal.
Unsupported or exhausted proposals retain the split path and confer no UNSAT authority.
Duplicate arithmetic clauses receive fresh checked RUP identities in Full searches; deleting an older identity preserves the replacement's ancestry.

Numeric combination queries may retain immutable arithmetic columns, matching atom prefixes and forms through a separate
preparation owner. Each query rebuilds interfaces, integer membership, Boolean roots, solver state and evidence owners.
Stopped, inconclusive or invalid queries discard preparation; retained arenas obey the integer preparation size bound.
Predicate combination queries prepare fresh input and declarations.
Both combination paths defer a disequality split until the arithmetic model takes its excluded value.
Final checks revisit the active disequalities, and the original model judge still validates any candidate.

Before an ordinary SAT decision, an enabled arithmetic plugin may supply a phase through the selected variable’s
existing alias bindings. The query reads one inequality’s maintained symbolic value and translates its physical
polarity. The first exact QF_LRA or QF_RDL attempt opts in through `SearchPolicy`; a QF_RDL attempt still selects the checked
difference graph when its profile admits it, and the graph then supplies no preference.
Controlled all-integer plugins with combination branching also enable model phases; numeric combination and first-eligible retries disable those phases.
The query copies no model and requests no logical progress. Other theories and difference graphs provide no preference.

Original `QF_LRA` and `QF_RDL` routes and pure-real quantified arithmetic producers in CERTIFY enable same-form bound propagation
after installing the checking sink and arithmetic witnesses. Quantified producers also bound their first attempt before
a fresh retry. The final quantified checker retains its original policy.
Controlled all-integer plugins with combination branching enable same-form propagation in both builds, except numeric combination and DEFAULT difference searches.
Nonlinear variable-branching Full searches retain disabled propagation and model phases.
Quantified integer candidates retain least-fill pivots and checked propagation, with saved SAT phases instead of arithmetic-model preferences.
Factor-cover linearizations, Real and integer, split disequalities only once the model takes their excluded value.
Other constructors retain their selected propagation policy. Same-form propagation never runs beside DEFAULT difference propagation. Bound scans preserve exact
endpoint strictness and infer only targets whose registered negation has bounds. The producer never asserts an equality
target or uses a disequality antecedent. One optional allowance bounds scans and owned reasons across callbacks and
backtracking. Over a difference graph without equality atoms it renews at each callback while arithmetic conflicts make
up at least two fifths of the backjumps. Proposal construction skips already-asserted true targets; changed targets
retain earlier delivered antecedents under tagged keys.
`MAX_LIVE_REASONS` bounds live records; backtracking releases payload capacity without reusing issued keys or refunding optional work.
Namespace exhaustion stops issuance before any key can alias discarded evidence.
The explanation binding authenticates propagation witnesses separately from actual conflicts, with direct key lookup and
per-level record cleanup. Consumed implication clauses use the existing independent Farkas check.

After checked UNSAT, the arithmetic core join collects bounded candidate root positions. A private Boolean replay uses
guarded original roots and consumed arithmetic clauses to collect failed assumptions. Unsupported replay shapes use
bounded source ancestry instead. Ordinary arithmetic checks omit collection. The refinement join encodes lemma roots
after the original roots and admits each lemma root's unit clause as a lemma step. Refinement callers select checked
arithmetic for `Lemma` evidence in every build. Ordinary arithmetic retains its build policy.

The native ground UFIDL round selects the Full integer join. Its consumer admits exact Boolean clauses and checked
arithmetic explanations before allocating accepted identities, checks ordered RUP and retains immutable parent ancestry
through deletion. Only an accepted full-scope empty clause produces a receipt. The join preserves that receipt and
checks the caller's control before returning. The separate Lemma specialization retains no Boolean proof history.

For integer problems with finite value lists and pairwise exclusions, the arithmetic checker can find a
contradiction before search. It reads the lists and exclusions from original assertion roots and checks that a
clique has more variables than the union of their possible values. Every list and every required edge contributes
a premise. Full mode requires live units for those premises and derives the empty clause by ordered RUP against
their checked exclusion clause. An unsuccessful clique search leaves the ordinary solver in charge.

The arithmetic checker also expands asserted binary sum equations with total one when every variable has an
asserted nonnegative lower bound. Any subset of distinct leaves in one expansion sums to at most one. A leaf
forced to one excludes its siblings, and a sole remaining leaf must equal one. The checker combines these bounds
with the Boolean assertion structure, retaining a requirement from a disjunction only when the other alternative
is impossible. A contradiction uses all assertion roots as premises under the same unit and ordered RUP checks in
Full mode. Incomplete expansion or inconclusive bounds leave the ordinary search available.

`QF_LRA` callers select a least-fill attempt whose work allowance scales quadratically with the lowered input size. Its
pivot allowance is divided by the widest input form, counting both sides. The join retries typed pivot exhaustion with
one fresh first-eligible attempt under the same caller control. Each attempt owns separate Boolean, arithmetic, and
certificate state. The selected attempt supplies the decision, model, and support.

Integer final checks that would branch first look for integer cuts at the first branch and at doubling branch counts.
The plugin eliminates asserted equalities by unimodular steps and rewrites each asserted inequality over the remaining
symbols. A rewritten inequality whose integer coefficients share a factor rounds its bound into a cut. When none does,
single-variable asserted bounds replace the variables whose coefficients its largest coefficients do not divide before
rounding. When the search finds no cut once branching has begun, Gomory cuts are read off the rows of fractional
basic variables. Cuts that refute nothing are followed by rounds of Gomory cuts, each read off the tableau the previous
round's cuts leave. A Farkas conflict over the asserted bounds and the cuts
becomes a cut conflict; checked plugins record each cut's combination of bounds and earlier cuts, in the order the cuts
were made.
Cut searches that refute nothing change no state. Graph searches and mixed numeric inputs skip the cut search.

Controlled integer joins try bounded model patching after independent coordinate rounding fails, before the unit-cube
probe. Patching runs at the first fractional check and at doubling branch counts. The returned point must satisfy every
asserted literal exactly before model readout retains it. Inconclusive proposals preserve ordinary split search.
Uncontrolled construction omits this probe. Both builds retain original-model validation before SAT publication.

Controlled all-integer joins with `Branching::Combinations` prepare bounded primitive forms from equality-row
combinations before sealing arithmetic rows. Empty combination sets may use accurate proper continued-fraction
approximations of two-variable integer inequalities. Their coefficient squares remain below the original maximum
coefficient magnitude, and Legendre's bound rejects coarse approximations. `Branching::Variables` omits preparation and selection.
Nonlinear refinement selects `Variables` for its Full search. Other callers retain `Combinations`. The combinations
supply only split directions. A final integer check selects adjacent endpoints around a fractional form value at the
current rational point. The split consumes the ordinary branch allowance and follows the existing split admission and
rational conflict checks. Derived equations grant no assertion authority. Uncontrolled construction preserves its input
atom census without speculative preparation.

The default integer join retries positive branch exhaustion with one first-eligible model search. Both attempts share
prepared input and check control but own fresh Boolean and arithmetic search state. The retry permits half of the
caller's integer branch allowance, rounded up. Each attempt keeps the caller's pivot bound. Only an integral SAT model
replaces the original result. An inconclusive probe preserves the primary typed limit; stops and internal errors
propagate. Completed attempts accumulate their counters. The caller still evaluates the model against the bound
originals.

Incremental integer callers may retain a synthetic-column arena and affine forms between checks. Preparation rebuilds
atoms, Boolean nodes, assertion roots, and integer metadata from the current problem. Synthetic column indices retain
their declaration identities across variable-count changes. Each query freezes and checks its reachable nodes before
search. Preparation computes missing forms through the ordinary form builder. Each default or checked Lemma search
creates fresh solver and evidence owners. No assignments, learned clauses, or asserted roots survive between queries.
Stopped or defective checks discard preparation. Completed checks discard arenas exceeding twice their current reachable
node count. Incremental original and rewritten arms own separate preparation caches. Their first advances rebuild
current inputs under the existing child controls. Completed continuations drop their search owners before returning
immutable preparation. Unstarted arms preserve untouched preparation; abandoned partial searches discard their
preparation. Cold, core, and Full callers retain their separate paths.

The rewritten integer path retains each completed native setup across local polling-work stops. A continuation binds the
same input to a fresh child control. The continuation preserves learned clauses, arithmetic state, split records, branch
allowance, and pivot counters. A global stop or a terminal result ends the native search. The native owner retains a
completed result across a local stop during readout. The next slice processes that result without resuming a terminal
branch or pivot refusal. Positive primary branch exhaustion creates a separate first-eligible search with the ordinary
secondary allowance. The caller retains a completed native model or hint across fresh Full searches. Every Full search
still creates its own checked receipt.

The original integer arm in `crates/axiom-smt/src/elaboration/real_syntax/int_lowering/pipe.rs` also consumes the native
continuation seams. Each rewritten turn caps preparation and search separately with sibling controls. Each stage gets q
work permits; the original turn gets 2q. The next rewritten turn increases q fourfold. Both rewritten stages preserve
enclosing work caps and global stops. Bounded controls charge polls and completed arithmetic assertion or rollback
batches. The hub reads existing assertion-trail lengths before and after each complete batch. The debit covers every
enclosing work cap without polling inside atomic updates. The next poll observes exhaustion; one batch may overrun a
local cap. Unbounded controls skip this counting. The original arm retains native or checked Lemma search across local
work stops. Checked continuations replay source metadata under the fresh control. Each reserved integer split retains
its complete clause and witness. The plugin requeues interrupted split admissions through the ordinary independent
witness check before further feasibility work. Root-satisfied clauses need no replay because root assignments survive
resumed solves. Replay preserves the branch allowance and counts each split reservation once. A pending terminal result
retries model readout without another solve. Full searches keep fresh owners.

The default integer join profiles canonical difference atoms before capping native search. A query without non-unary
simplex rows skips graph setup. The selector retains variable, small-input, equality-free, and atom-density limits. The
default integer join starts with native search under `INITIAL_SEARCH_WORK`. Capped searches alternate native and
selected difference backends with doubling SAT-poll and cumulative-pivot allowances. Each slice shares its allowance
across the primary search and first-eligible model probe. Ordinary incomplete results retire their backend; caller stops
terminate the schedule. An ineligible difference profile leaves native search unsliced; no discarded native prefix
precedes the ordinary search. All completed attempts add their counters to the retained result. Graph-disabled search
levels allocate no path-explanation marks. Mixed integer/Real inputs and general linear rows retain simplex. Selected
graphs check feasibility and propose bounded incident-path consequences with saved antecedents. Integer branching
retains strict difference forms when their concrete graph values are fractional. Original model evaluation remains the
publication judge. Arithmetic-capable routes retain proportional usefulness counters across checks and SAT levels. Each
outer check freezes its mode in shared control. Only a decisive difference search counts as useful. Unproductive
histories increasingly select uncapped native search, with periodic difference probes. Resetting assertions resets the
policy; control captures share the current observation. The first outer check retains the full schedule. Checked joins
retain their existing arithmetic and certificate paths.

The main `QF_UFLIA`, `QF_UFLRA`, and `QF_UFIDL` drivers retain their native checks. They first try ordinary refinement
with input-sized polling work and half of the remaining check time. A scalar numeric remainder may use one combined CDCL
search. Search and checked replay share input-sized polling work and one quarter of any remaining parent timeout. The
combined allowance doubles the initial refinement allowance. Nested polling controls charge every enclosing work slice.
Expiry preserves the parent for ordinary refinement. Shared numeric values suggest equality choices; explained EUF
merges supply conditional arithmetic clauses. Integer feasibility rotates with suggestions. A deferred feasibility check
returns incomplete, and the outer loop resumes after root-only atom insertion. Integral columns follow source sorts.
Each check records congruence pairs, including merges made before a conflict.

The driver independently judges a combined model on parsed assertions. A combined refutation supplies only congruence
records for one existing admitted arithmetic refinement round. Binding and Lemma evidence remain required in both
builds. Unknown, refused models, and inconclusive replay leave the remaining check control to ordinary refinement.
Nested drivers and core-enabled checks keep their existing paths.

Ground nonlinear checks may first propose models through Bool-result predicates with numeric arguments. The proposal
retains source-owned Boolean identities and links separate EUF literals to arithmetic truth atoms. The hub shares
numeric argument equalities and propagates predicate truth through existing Boolean equality classes. The proposal
decodes Bool function rows and admits only models evaluated against every original assertion. Unpublished refutations,
unsupported arithmetic, and stopped probes preserve ordinary refinement. Core-enabled checks retain their existing path.

The string-length integer path starts with a pivot allowance derived from the input nodes and atoms. Typed pivot
exhaustion restarts that path with double the pivot allowance under the same parent control. Each attempt retains the
caller's branch bound and pivot policy.

## 4. Invariants

### I-1. Equality reasoning restores each decision level before search resumes after backtracking.

An equality merge that survives its SAT level can turn a satisfiable branch into a false conflict. A stale signature
entry can re-apply that merge after undo.

Guard: test:backtracking_restores_classes_table_and_forest, test:randomized_differential_against_naive_closure. See:
[architecture-sat.md § 3 "CDCL search"](architecture-sat.md#3-operational-shape).

### I-2. Final check publishes SAT only after the equality graph and every active theory plugin return `Done`.

A candidate accepted after conflict absence alone can expose an unchecked model.

Guard: test:hub_final_incomplete_dominates_done_and_preserves_reason,
test:stop_during_final_check_wins_without_candidate_and_recovers. See: § 3 "Theory final check".

### I-3. The equality theory explains a propagation only with earlier delivered true literals.

A later assignment used as an antecedent can make a learned clause depend on the propagation it explains.

Guard: test:equality_literals_assigned_earlier_short_cut_explanations. See:
[architecture-sat.md § 3 "CDCL search"](architecture-sat.md#3-operational-shape).

### I-4. One owner binds each persistent typed atom; additional theory participants register as observers.

Conflicting local literals or owners make theory explanations and values depend on registration order. An untyped
equality atom aliases terms from different sorts.

Guard: test:hub_shared_atom_identity_rejects_conflicting_owner,
test:uf_compact_identities_reject_conflicts_without_changing_bindings. See:
[architecture-engine-core.md § 3 "Atom projection"](architecture-engine-core.md#3-operational-shape).

### I-5. The equality theory preserves original forest-edge support when contracting explanations.

If an explanation replaces original congruence edges with an endpoint obligation, a delivered shortcut can omit an
original premise. The equality theory then emits an invalid clause.

Guard: test:congruence_runs_keep_original_support_with_delivered_shortcuts,
test:captured_peq012_size6_explanation_entails_its_equality. See: § 3 "CDCL handoff".

### I-6. The certified join grants an original source only to nodes that the original roots reach.

A lemma node bound as an original source lets a route's theory lemma pass as an input assertion. A wrong lemma then
refutes a satisfiable script, and a core names a lemma as an input.

Guard: test:lemma_nodes_do_not_gain_original_authority, test:a_lemma_step_names_its_lemma_root_only. See: § 2
`lra::join::check_lowered_refinement_model`.

### I-7. The native UFIDL refutation publishes only with a current Full receipt.

The native UFIDL path publishes UNSAT only after independent checking accepts its complete refutation for the live
original assertions. A missing, rejected, incomplete, or foreign receipt prevents publication in every build.

Guard: test:native_singleton_contradiction_has_full_authority_and_replays_all_names,
test:full_publication_refuses_missing_or_mismatched_authority. See: § 2 `lra::integer_join::check_integer_full`.

### I-8. A bounded arithmetic attempt charges pivots across callbacks and backtracking.

If a callback or a backtrack refunds pivots, a bounded attempt can consume unbounded work before the first-eligible
retry.

Guard: test:attempt_pivots_accumulate_across_callbacks_and_backtracking. See: § 3 "Pipeline".

### I-9. Numeric model combination proposes candidates without granting refutation authority.

Equality suggestions are choices, and merge clauses remain private search data. A [Candidate](GLOSSARY.md#candidate)
gains authority only after original model evaluation or a separately admitted, bound refinement refutation.

Guard: type:Candidate, type:Refinement. See: § 3 "Pipeline".

### I-10. Arithmetic branch selection reads direct bounds matching the asserted literals after assertions and backtracking.

A stale endpoint changes the integer split and can alter the search, model, or stop. Missing rollback retains bounds
from a discarded branch.

Guard: test:incremental_bounds_match_scans_through_assertions_and_scopes,
test:incremental_bounds_preserve_branch_choices_across_backtracking. See: § 3 "Theory final check".

### I-11. A native continuation preserves the allowances and input of its stopped attempt.

If a local polling-work stop refunds branches or changes the input, repeated slices can exceed the caller's allowance or
solve another problem. A global stop ends the native search.

Guard: test:native_continuation_retains_splits_without_refunding_the_branch_allowance,
test:native_resume_rejects_another_input_and_a_global_interruption. See: § 2
`lra::integer_join::NativeIntegerSearch::advance`.

### I-12. A checked continuation preserves reserved integer splits through clause admission.

If a local stop interrupts split production or consumption, the continuation replays the complete clause through the
independent checker. Replay neither refunds branches nor charges another reservation. A semantic refusal or a global
stop prevents continuation.

Guard: test:checked_continuation_replays_binary_cuts_at_every_poll_with_the_same_branch_allowance,
test:checked_continuation_replays_all_three_disequality_literals_at_every_poll. See: § 3 "Pipeline".

### I-13. Arithmetic path propagation preserves true antecedents and restores graph state at every SAT level.

Every implication retains its asserted path premises. Backtracking removes edges, potentials, and pending propagation
from the discarded levels. Saved explanations remain owned while their SAT level remains live. Otherwise a learned
clause can depend on an unrelated assignment or a retracted edge.

Guard: test:path_propagation_preserves_strictness_and_conditional_reasons,
test:default_graph_propagates_conditional_literals_across_searches.

### I-14. Native bound propagation consumes only owned independently checked implication clauses.

Opted-in Real searches use a checking sink or check each reason before enqueueing. Evidence refutes delivered
antecedents plus the target’s registered negation. Tagged owned reasons restore with SAT levels. Consumption
authenticates the captured explanation binding and clause. Missing or refused evidence cannot justify an accepted
clause.

Guard: test:propagation_authentication_requires_the_captured_explanation_binding,
test:production_sink_refuses_bad_endpoint_without_recomputes. See: § 3 "Pipeline".

### I-15. Arithmetic preparation retains immutable columns and forms but never query search or evidence state.

If a query reuses preparation, the join rebuilds its atom, Boolean, root, and integer metadata from that query's
problem. Every query creates fresh solver and evidence owners. Reused column identifiers keep their numeric positions;
no assignment, learned clause, or assertion survives between queries.

Guard: type:IntegerPreparation. See: § 3 "Pipeline".

### I-16. Integer row combinations choose splits without asserting their derived equations.

Every emitted pair uses primitive integer terms and adjacent integer endpoints. Existing split admission and rational
conflict checks establish its authority independently of the row-combination heuristic.
Continued-fraction directions grant no equation authority; the existing split checker validates their adjacent integer endpoints.

Guard: test:a_derived_form_refutes_unbounded_integer_parity_with_one_checked_split,
test:checked_splits_preserve_sat_with_inactive_fractional_row_combinations,
test:near_parallel_bands_refute_with_checked_splits_and_preserve_inactive_sat. See: § 3 "Pipeline".

## 5. Decisions and alternatives

- **Full integer refutations use consumer-minted identities and ordered RUP.** Immutable parent records preserve
  original occurrence support after clause deletion. The existing Lemma path keeps its static storage policy. Rejected:
  trusted terminals and producer root unions, which establish neither a complete Boolean refutation nor its
  dependencies.

- **The engine core coordinates equality through one statically dispatched Theory Hub.** A shared decision trail lets
  theory propagation, conflicts, and backtracking participate in CDCL search. The `QF_UF` route uses a monomorphized
  `UfOnly` mode without a plugin collection or event loop. Rejected: trait objects, which add hot-path dispatch;
  duplicate plugin-local identity, which permits ownership drift; routing default checks through the separate proof
  search path, whose ownership and explanation costs follow a different contract. One owner for each shared identity
  keeps a single-theory query such as `QF_UF` free of plugin-collection and event-loop costs, and dispatch is
  specialized further if measured Hub dispatch cost crosses its bound.
- **The Theory Hub aggregates `FinalCheck<R>` while the session keeps one coarse incomplete reason.** Applied work
  resumes search before the callback result becomes terminal. The generic reason preserves theory-local detail inside
  composed theories without expanding the session API. Rejected: request emptiness or Boolean acceptance — neither
  represents reasoned incompleteness. Rejected: public plugin-reason variants — they couple the session API to engine
  internals.
- **EUF exports ordered contradiction witnesses from recorded explanation relations.** The exporter replays
  request-local `Explainer` relations without changing explanation literals. Stalled replay starts independent closure
  over clause-atom subterms. One `TheoryLemma` carries one exact reason clause. The disabled specialization builds
  neither witness indexes nor certificate term maps and leaves the recorder empty. Rejected: disabling contraction under
  certify, which changes learned clauses and search. Rejected: hardening recursive tree witnesses, which lack
  memoization and time out. Rejected: cross-lemma sharing, which violates the frozen submission contract. Rejected:
  closure over every live node, which makes unrelated solver state part of the export cost. Rejected: designated
  conclusion slots, which duplicate clause interpretation across consumers. Rejected: mutable EUF node identities in
  certificates, which couple checking to solver state. Argument: closed export in
  [cvc5's proof equality engine](https://github.com/cvc5/cvc5/blob/main/src/theory/uf/proof_equality_engine.cpp), and
  recursive explanations in [Nieuwenhuis–Oliveras](https://www.cs.upc.edu/~oliveras/rta05.pdf).
