<style>
@page { size: A4; margin: 14mm 15mm; }
body { font: 10pt/1.2 "DejaVu Serif", serif; color: #111; }
h1 { font-size: 17pt; margin: 0 0 5pt; }
h2 { font-size: 11pt; margin: 9pt 0 4pt; }
p { margin: 5pt 0; }
table { border-collapse: collapse; width: 100%; font-size: 9pt; }
th, td { border-bottom: 1px solid #bbb; padding: 3pt; text-align: left; vertical-align: top; }
code { font: 9pt "DejaVu Sans Mono", monospace; }
.page { break-before: page; }
</style>

# Axiom-SMT: SMT-COMP 2026 system description

**Authors and affiliations: DEVELOPER_COMPLETION_REQUIRED.** Website: DEVELOPER_WEBSITE_REQUIRED. Distribution/source
URL: DEVELOPER_DISTRIBUTION_URL_REQUIRED. License: GNU General Public License, version 3 (GPL-3.0-only).

## Architecture and answer checking

Axiom-SMT is a standalone Rust SMT solver with an SMT-LIB 2.6 command-line interface and its own conflict-driven
clause-learning SAT core and theory implementations. A theory hub coordinates equality reasoning and theory callbacks;
whole-script drivers handle arithmetic, strings, datatypes and quantified combinations. Captured assertions retain their
source and scope identities through lowering, abstraction, search and reconstruction.

Every published `sat` or `unsat` in the `certify` build requires an independent check binding the answer to the parsed
assertions. SAT publication requires original-assertion model evaluation or an independent quantified-model judgment; an
abstract model alone is insufficient. UNSAT publication requires the route's checked refutation and independently
validated reductions and premises. Checking strength varies: `Full` checks Boolean reverse unit propagation, whereas
`Lemma` checks theory evidence and trusts learned Boolean clauses. Both release builds validate SAT candidates, and
several refutation bindings are mandatory in both builds.

Exact arithmetic uses `num-bigint` and `rug` with GMP; the locked dependencies are recorded in
`THIRD-PARTY-NOTICES.txt`. The distributed solver invokes no external SAT or SMT executable.

## Tracks and resource control

| Track            | Build   | Execution                                                                |
| ---------------- | ------- | ------------------------------------------------------------------------ |
| Single Query     | certify | One check, status only.                                                  |
| Incremental      | default | Repeated checks and scoped push/pop; responses flush immediately.        |
| Model Validation | certify | A model is available only after a current SAT answer.                    |
| Unsat Core       | certify | A checked core must be ready before UNSAT is published.                  |
| Parallel         | certify | The single-query solver; no solver portfolio or worker pool is launched. |

Competition profiles validate command order, options and artifact requests; malformed commands terminate execution.
Incremental checks in `LIA`, `QF_LIA`, `QF_ALIA`, `QF_AUFLIA`, `QF_ANIA`, `QF_UFNIA` and `BV` receive the larger of 2.5
seconds and 1% of the remaining 1,200-second script allowance, subject to an existing smaller limit. A check timeout
yields `unknown` and leaves the incremental session usable. An eligible Incremental `QF_UFBV` or `QF_AUFBV` check with
live uninterpreted scalar sorts can retry an unknown through an independently bound relaxation replacing uninterpreted
applications by fresh typed values. Only a checked refutation within the remaining check time can publish UNSAT through
this fallback.

Unsat Core preparation uses a share of the remaining time for checked re-solving and shrinking. Named assertions
identify core members, while unnamed assertions remain background constraints. An independently checked full-list
fallback is permitted; cores need not be minimal. Missing core support or inconclusive preparation changes the track's
UNSAT result to `unknown`.

<div class="page"></div>

## Ground theory routes

**Equality, arrays, bit-vectors and datatypes.** Ground equality uses congruence closure and CDCL. Bit-vectors are
compiled to Boolean circuits; function and array abstractions refine with checked congruence, read/write and
extensionality instances under the check's resource control. Datatype combinations use dedicated reasoning and
original-model validation.

**Arithmetic.** Linear Real and Integer lanes use exact arithmetic. Nonlinear routes combine bounded model searches,
linear abstractions and checked refinements; an initial linear relaxation can refute the original problem. Exact
evaluation of the original assertions gates nonlinear SAT publication. Supported UF/arithmetic and array/arithmetic
combinations refine their abstractions with independently bound instances.

**Strings and regular languages.** String routes combine word equations, membership automata, length arithmetic and
checked Boolean reductions. Nonconstant positive patterns, definitions and integer `div`/`mod` extend candidate
construction; every candidate still passes independent evaluation of the parsed assertions. Equation-defined `RegLan`
values and ground regular-language equalities or disequalities use checked language comparisons and original-assertion
validation. Checked existing refutation paths alone authorize UNSAT; bounded search, unsupported forms and the
evaluator's word-length cap can leave a check unknown.

**Floating point.** Supported floating-point operations, including fused multiply-add, use word-blasted SAT candidates
and an independent original-assertion evaluator. A bare literal false assertion in these logics answers UNSAT through
the existing checked arithmetic path. Every other floating-point refutation remains unknown.

## Quantified reasoning and ground checks

**Equality abstraction.** Selected quantified equality/arithmetic combinations preserve Boolean structure and equality
while replacing theory operations by uninterpreted functions. Only an independently bound, checked refutation of that
abstraction can establish UNSAT; its models never establish SAT.

**Quantified bit-vectors.** Counterexample-guided instantiation produces ground queries with checked refutations.
Candidates are checked against the original assertions; a supplementary pure-BV SAT judge can instead check a refutation
of the negated, model-substituted original conjunction. That symbolic judge does not cover general functions or arrays.

**Quantified arithmetic.** Pure linear arithmetic uses counterexample-guided instantiation in the style of Reynolds et
al. (2017), including model-guided arithmetic substitutions and recursive searches for nested counterexamples.
Refutations require checked instantiation, Skolem evidence and a bound ground arithmetic refutation. SAT is available
only when an independent judge validates the original quantified assertions and any witnesses; no general quantifier
elimination or completeness claim is made.

**Ground checks under quantified logics.** In certify Single Query, selected quantified logics send checks whose live
assertions and reached definitions are quantifier-free to matching ground lanes, preserving their answer checks. Some
additional combinations admit only the empty retained query; unsupported ground sorts and operations remain unknown.

## Limits and distribution

Admission and the generated participation lists describe supported fragments, not complete decision procedures.
Unsupported forms and exhausted search or resource allowances yield `unknown`; illegal input follows the profile's error
protocol. Models and cores are route-specific; the submitted profiles expose no public SMT-LIB proof format. The
archive's `LICENSE` is the GNU General Public License, version 3; third-party terms remain independently applicable.

Reynolds et al. (2017): _Solving Quantified Linear Arithmetic via Counterexample-Guided Instantiation_, FMSD.
