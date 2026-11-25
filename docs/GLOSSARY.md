---
type: glossary
---

# Repository glossary

Terms shared by the benchmark, publication, and solver documentation. A committed measurement record is a data point;
bare points mean Best Overall score points. Data point and compared solver remain plain phrases.

## Terms

### Measurement Spec

- **Type:** Object Type
- **Definition:** The immutable file pair (`bench/specs/<id>.toml` and its list) that fixes a published run's benchmark
  selection and sample, input preparation, build features, limits, resources, scoring view, and compared-solver roster.
  Data points measured under different specs never share a chart line.
- **Aliases to avoid:** profile (already used by Cargo, nextest, and CLI tracks), benchmark set (development lists in
  `tools/bench/sets/`), Measurement Basis (the simplex solver already uses basis)
- **Relationships:**
  - selected-by: [Headline Set]

### Headline Set

- **Type:** Object Type
- **Definition:** The configuration (`bench/headline.toml`) naming which metrics, on which Measurement Spec, lead the
  README, in what order, against which compared solvers, with which sentence templates, chart panels, and support-table
  status thresholds. The headline set is configuration.
- **Aliases to avoid:** headline results (the measured data, rather than the configuration)
- **Relationships:**
  - selects: [Measurement Spec]

### Publication Scan

- **Type:** Action Type
- **Definition:** The fail-closed check that every commit passes before it leaves the workstation and that CI and both
  relay ends repeat: secret scanning, a deny-list over files, decompressed contents, and full history, an identity
  allowlist, refusal of unopened binaries, and reviewed false-positive entries.
- **Aliases to avoid:** secret scan (only one part of the check)
- **Relationships:** None.

### Architecture Component

- **Type:** Object Type
- **Definition:** The code area documented by one architecture document, exactly the set of paths matched by that
  document's `owns` globs.
- **Aliases to avoid:** module, service (a possible Operational shape rather than this category)
- **Relationships:**
  - identified-by: [Component Slug]

### Component Slug

- **Type:** Value Type
- **Definition:** The repository-unique, lowercase kebab-case identifier in an architecture document's `component`
  field. It remains stable across code moves and names the namespace of invariant citations such as `<slug>-i<n>`.
- **Aliases to avoid:** component name (the prose heading), filename
- **Relationships:**
  - property-of: [Architecture Component]

### Seam

- **Type:** Interface
- **Definition:** A contract at an Architecture Component's boundary that consumers outside its `owns` globs or its
  deployer depend on. Each exported symbol, command, route, shared relation, or other consumed contract occupies one row
  of the document's Seams section; unlisted and test-only uses are internal.
- **Aliases to avoid:** API, export (mechanisms that may have no consumer outside the boundary)
- **Relationships:**
  - property-of: [Architecture Component]

### Counterpart

- **Type:** Value Type
- **Definition:** The Seam-table value naming a Seam's far side: its Component Slug when a live architecture document
  owns it, `unowned` for repository code without one, or `external` for a party outside the repository, including the
  deployer. Multiple far sides are comma-separated; the value never names the document's own slug.
- **Aliases to avoid:** consumer (the adjacent prose column), dependency edge
- **Relationships:**
  - property-of: [Seam]
  - names: [Component Slug]

### Operational shape

- **Type:** Value Type
- **Definition:** The mechanism an Architecture Component runs: `pipeline`, `service`, `store`, `surface`, or `library`.
  The `shape` frontmatter lists one to three in order of primacy; `library` is exclusive, and the declared shapes
  determine the operational sections and figures.
- **Aliases to avoid:** component type, run sequence
- **Relationships:**
  - property-of: [Architecture Component]

### Invariant

- **Type:** Object Type
- **Definition:** A rule about an Architecture Component recorded under a stable, never-reused `I-<n>` identifier, a
  normative sentence, an optional explanation of what breaks, and up to two Invariant Guards. Citations outside the
  document qualify the identifier with its Component Slug as `<slug>-i<n>`.
- **Aliases to avoid:** assertion, guarantee (too generic)
- **Relationships:**
  - property-of: [Architecture Component]
  - detected-by: [Invariant Guard]

### Invariant Guard

- **Type:** Value Type
- **Definition:** The named mechanism that detects an Invariant violation, written as `test:<name>`, `lint:<name>`,
  `schema:<constraint>`, `type:<construct>`, or `none` in the final `Guard:` paragraph. A guard detects a violation; a
  construct that makes the violation unrepresentable removes the need for that Invariant.
- **Aliases to avoid:** enforcement, test coverage, pin
- **Relationships:**
  - property-of: [Invariant]

### Orientation

- **Type:** Value Type
- **Definition:** The unheaded first block of an architecture document, readable in about a minute: the summary sentence
  verbatim, the component context diagram, and its Figure 1 caption.
- **Aliases to avoid:** introduction, overview, summary (the frontmatter field)
- **Relationships:**
  - property-of: [Architecture Component]

### Best Overall Scorer

- **Type:** Object Type
- **Definition:** The Axiom SMT tool that computes SMT-COMP Best Overall division contributions and track rankings from
  selected per-instance outcomes without launching solvers. It keeps official nominal points distinct from an optional
  expected-value estimate based on stated error probabilities.
- **Aliases to avoid:** None.
- **Relationships:** None.

### Answer Certifier

- **Type:** Object Type
- **Definition:** The always-built independent Axiom SMT module that evaluates candidate models and validates configured
  certificate evidence before an answer is published.
- **Aliases to avoid:** None.
- **Relationships:** None.

### UNSAT Evidence Level

- **Type:** Value Type
- **Definition:** The immutable strength of checked evidence behind an UNSAT answer: Full, Lemma level, or Trusted; it
  never exceeds the evidence actually checked.
- **Aliases to avoid:** None.
- **Relationships:** None.
