---
type: glossary
---

# Axiom SMT Glossary

The Axiom SMT context names solver operations, checked answers, and measurement concepts used across native callers,
benchmark tools, and user journeys.

## Terms

### Certified Rewrite Rule

- **Type:** Value Type
- **Definition:** A declarative rewrite proved before merge whose concrete source, target, scope, and side conditions
  the Answer Certifier validates at run time.

### Theory Hub

- **Type:** Object Type
- **Definition:** The Theory Hub is the Axiom SMT engine component that owns shared theory identity, the equality graph,
  and theory plugins behind the SAT engine's single theory interface.

### Proof Clause ID

- **Type:** Value Type
- **Definition:** A Proof Clause ID is a monotonic identity for one immutable SAT proof clause within a certificate
  consumer’s lifetime. Deletion, physical storage compaction, and solver rebuild never reuse the identity. It differs
  from a clause storage offset, an artifact identity, and a certificate-stream step identity; it does not establish
  certificate acceptance.

### Pass Discipline

- **Type:** Value Type
- **Definition:** A Pass Discipline is a preprocessing pass's declared validity class: `Local`, `Scoped`, or
  `SingleQuery`. The class determines whether an artifact depends on explicit inputs, one session scope, or one exact
  captured query.

### Provenance Set

- **Type:** Value Type
- **Definition:** A Provenance Set is the validated, duplicate-free set of original assertion occurrences that support
  one derived artifact. It excludes assumptions and reconstruction records and does not establish proof validity.

### Exact Choice

- **Type:** Value Type
- **Definition:** An Exact Choice is a SAT-owned assignment of one exact rational value to one registered variable,
  justified by an owned artifact reason and retracted with its SAT level. It never enters Boolean learning.

### Antecedent List

- **Type:** Value Type
- **Definition:** An Antecedent List is an immutable artifact dependency record that names, in one record, every
  artifact a derived clause or reason depends on. Its exact source support and validity context are derived from those
  artifacts on demand. The compatibility checks that a parent pair makes when it is formed are made for an Antecedent
  List before an answer is returned.

### Validity Guard

- **Type:** Value Type
- **Definition:** A Validity Guard is a theory callback's claim that a clause it submits holds in every solve of the
  solver or while one current assumption holds. The theory interface issues a Validity Guard inside one callback, for an
  assumption only when that assumption is current and true, and accepts it only in that callback. A callback also needs
  a Validity Guard to reserve an atom.
- **Aliases to avoid:** guard (bare; `Guard:` in an architecture document is the Invariant Guard field, and an
  artifact's physical guards are selector literals)

### Guarded Clause

- **Type:** Value Type
- **Definition:** A Guarded Clause is a clause that a theory callback submits during SAT search under a Validity Guard.
  Under an assumption Validity Guard the theory interface appends that assumption's negation, so the clause is satisfied
  whenever the assumption is false. A clause that a callback submits without a Validity Guard is not a Guarded Clause;
  it names no atom reserved in the same callback.
- **Aliases to avoid:** guard clause (the early-return programming idiom)
- **Relationships:**
  - links-to: [Validity Guard] `1`

### Division Entry Gate

- **Type:** Value Type
- **Definition:** The Division Entry Gate is the condition set whose complete evidence admits one Axiom SMT division to
  the competition configuration. Its six conditions are admission, a known-status sweep, fuzzing, certificates,
  cross-mode consistency and an expected-value test over a predeclared error bound; a bounded pilot does not establish
  its complete evidence.

### Checked Structural Recipe

- **Type:** Value Type
- **Definition:** A checked structural recipe is the owned evidence the structural capture stores for a retained
  checking owner: the copied `QF_UF` introduction and metadata, the accepted raw clause's artifact and its owned
  ancestry, the Transient Links, and the root-normalization record. It stays rederivable after the construction indexes
  and the encoder are destroyed.

### Capture Carrier

- **Type:** Value Type
- **Definition:** A Capture Carrier is the structural capture graph sealed under one check transaction with its sealed
  record counts, held by the retained checking owner, and validated against the transaction of the next attaching check.

### Transient Link

- **Type:** Value Type
- **Definition:** A transient link is the owned record the structural capture stores tying one stored transient clause
  to the accepted submission that introduced it: the stored artifact's identity, the introduction record's index, and
  the stored clause’s raw literals or root-unit target.

### Structural Audit

- **Type:** Action Type
- **Definition:** The post-capture pass that reads the captured graph's records and links and rejects a forward,
  out-of-range, wrong-kind, unowned, foreign, or pending defect.

### Worker Base

- **Type:** Value Type
- **Definition:** A Worker Base is one immutable check capture with detached term recipes, canonical clauses, semantic
  atom bindings, provenance, and reconstruction state.

### Lemma Exchange

- **Type:** Object Type
- **Definition:** A Lemma Exchange is a worker's state for holding, translating, and transferring accepted theory lemmas
  over common base atom identities through bounded channels.

### Arbiter

- **Type:** Object Type
- **Definition:** An Arbiter is the worker component's state machine that serializes candidate validation and orders
  failures, the check's stop, selected candidates, and reasoned unknown.

### Candidate

- **Type:** Value Type
- **Definition:** A Candidate is a proposed solver answer with evidence awaiting independent validation before
  publication.

### Eager Array Reduction

- **Type:** Action Type
- **Definition:** The operation that adds every required read-over-write and extensionality instance before
  uninterpreted-function search on an admitted ground array problem.

### Extensionality Witness

- **Type:** Value Type
- **Definition:** An index constant reserved for one compared array pair, at which unequal arrays have unequal selected
  elements.
