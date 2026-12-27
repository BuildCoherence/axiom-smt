---
type: user-flow
provides:
  - "[Construct and solve constraints](../user-stories/construct-and-solve-constraints.md)"
# prettier-ignore
tested-by: cli-smoke, cli-model, cli-protocol, cli-capture, cli-proof-export, session-model-recovery, cli-model-response, cli-check-outcomes, cli-competition, cli-competition-panic-matrix, session-competition-panic-recovery, cli-sort-aliases, cli-track-profiles, cli-stack, runtime-memory, cli-competition-memory-recovery, cli-certify, session-monotone-unsat, cli-monotone-unsat, cli-unsat-core, cli-unsat-core-track, cli-qf-ax, cli-unsupported-logics, cli-bit-vector-admission, native-bit-vector-admission, array-models, cli-qf-dt, session-array-cores, checked-bit-vector, cli-qf-s, cli-quantified, cli-arithmetic-logics, cli-arithmetic-unsat-core, cli-uf-arrays-arithmetic, datatype-model-print, checked-uf-bit-vector, cli-quantified-bv, cli-quantified-mixed, cli-incremental-equality-bit-vector, cli-reset-assertions, cli-floating-point, cli-uf-nonlinear, cli-quantified-arithmetic, cli-mixed-integer-bit-vector, cli-mixed-real-bit-vector, cli-incremental-budget, cli-incremental-arrays, equality-projection
---

# Submit QF_UF, QF_AX, QF_BV, QF_UFBV, QF_ABV, QF_AUFBV, QF_DT, QF_UFDT, QF_S, QF_SLIA, and QF_SNIA scripts from the CLI

An SMT evaluation runner invokes `axiom-smt` with a benchmark file, or opens the process with no file to send an
incremental SMT-LIB stream on stdin. The runner may select `--competition` to suppress all stderr output, including
`--stats`. Without `--competition`, `--stats` writes available check statistics on stderr as one attribute-list line
while stdout stays unchanged. A proof-enabled build also accepts `--proofs`; a build without that feature rejects the
request before reading input. For input comparison, the runner may invoke `--capture-cli` with a file or finite stdin
stream. That mode records the actual accepted command order and prepared check inputs without executing a check or
emitting a logical status. It emits one versioned record with exact input bytes, source operation identities, live
signature, ordered assertions and assumptions, and expanded typed terms. Rejected, unsupported, result-dependent,
stopped, and missing-capture paths produce an incomplete record and unsuccessful exit, so they cannot be treated as
matched input. To compare the search of two builds, the runner may add `--search-trace=PATH`, optionally with
`--search-trace-conflicts=N`. The solver then writes a versioned trace file with doubling checkpoint rows and one end
row that hashes its decisions, learned clauses, theory lemmas, and restarts; stdout and stderr stay unchanged, and an
unwritable path fails startup.

## Refute equality abstractions in certify builds

`UFLIA`, `UFLRA`, and `UFIDL` retain their arithmetic route. `BV`, `UFBV`, and `AUFBV` retain their native BV route.
These routes do not fall back to equality abstraction.

For any logic admitted by both script routes, certify builds select UF/array arithmetic for ordinary checks. With core
production enabled, the runner selects a core-capable UF/array driver when available and equality abstraction otherwise.
Outside the SingleQuery ground dispatch below, each check uses one driver and one check budget; an `unknown` answer does
not start another route. Default builds retain their UF/array routing.

The runner selects `UFLIRA`, `UFNRA`, `UFNIA`, `UFNIRA`, `AUFNIRA`, `AUFLIA`, `AUFLIRA`, `AUFNIA`, `UFDT`, `UFDTLIA`,
`UFDTLIRA`, `UFDTNIA`, `UFDTNIRA`, `AUFDTLIA`, `AUFDTLIRA`, `AUFDTNIRA`, `ABV`, `UFBVDT`, `UFBVLIA`, `UFBVDTLIA`,
`UFBVDTNIA`, `UFBVDTNIRA`, `AUFBVDTLIA`, `AUFBVDTNIA`, `AUFBVDTNIRA`, `UFFPDTNIRA`, `AUFFPDTNIRA`, `UFBVFPDTNIRA`, or
`AUFBVFPDTNIRA` at start mode. In certify builds these logics
admit typed declarations, assertions, nonrecursive definitions, quantifiers, sort aliases, and nonparametric datatypes.
N-ary `=>` associates right, `xor` associates left, and `=` chains adjacent equalities. `distinct` compares every pair.
Boolean structure and equality can establish `unsat` even when theory operations remain uninterpreted. In the four
floating-point logics, floating-point sorts, rounding modes, literals, and operations all stay uninterpreted, so a
refutation never relies on floating-point semantics. Before
publication, an independent reader matches every captured term and assertion to the parsed commands, including names,
token kinds, binding scopes, sorts, literals, indices, and ordered operands. A mismatch answers `unknown`. Every
published refutation is checked against a fresh abstraction bound to the original typed query. An inconclusive
abstraction answers `unknown`; an abstract run never publishes `sat`, models, values, or proofs.

If eager definition expansion reaches its depth bound, the runner may retry after independently checked removal of
unused definitions. All assertions and declarations remain in their original scopes and order. The retry validates
retained commands; omitted bodies are not expanded or type-checked. Live deep definitions still yield `unknown`. Core
probes and the final original-name replay use the same preparation. The
[projection tests](../../src/script_route/equality/projection_tests.rs) cover these outcomes and refusal paths.

For certify `--competition=single-query`, a live quantifier-free check in the following logics first tries its existing
ground lane. That lane retains its independent source binding, SAT judge, and checked UNSAT requirements.

| Selected logic                                   | Ground lane                                          |
| ------------------------------------------------ | ---------------------------------------------------- |
| `ABV`                                            | `QF_ABV`                                             |
| `AUFLIA`, `AUFNIA`                               | `QF_AUFLIA`, `QF_AUFNIA`, respectively               |
| `UFDT`, `UFDTLIA`, `UFDTLIRA`                    | `QF_UFDT`, `QF_UFDTLIA`, `QF_UFDTLIRA`, respectively |
| `UFBVDT`, `UFBVDTLIA`, `UFBVDTNIA`, `UFBVDTNIRA` | `QF_UFBVDT`                                          |
| `UFBVLIA`                                        | `QF_UFBVLIA`                                         |
| `AUFBVDTLIA`                                     | `QF_AUFBVLIA`                                        |
| `AUFBVDTNIA`, `AUFBVDTNIRA`                      | `QF_AUFBVNIA`                                        |

An unsupported retained sort or symbol leaves the ground lane inconclusive; wider numeric or datatype vocabulary is not
erased. Unused definitions may be omitted only after an independent lexical dependency check. A live quantifier keeps
the original route. `AUFLIRA`, `UFNIRA`, `UFDTNIRA`, `AUFDTLIA`, `AUFDTLIRA`, and `AUFDTNIRA` have no matching ground
lane: an empty retained query uses the existing empty ground model, and other checks retain equality abstraction. Thus
these six logics gain empty-query `sat` only. An inconclusive or failed ground solve falls through to checked equality
abstraction using the same check control and remaining time. Default builds and other competition profiles retain their
existing behavior. `tests/cli_quantified_arithmetic.rs` checks empty fixtures, ground models, unsupported sorts, live
quantifiers, and profile isolation.

In the certify single-query profile, a quantified `UFDT` query using only free sorts, Booleans, constants, and
uninterpreted functions can return `sat` after a finite table search. The checker evaluates every original assertion
over nonempty domains, including all required quantifier instances. This path reports status only. Datatype
declarations are excluded.

In the certify single-query profile, `ABV` can also return `sat` for some formulas containing
`(exists ((v E)) (= a (store b i v)))`, including nested array element sorts. Either equality orientation is accepted;
the binder's name must not occur in `a`, `b`, or `i`. In the same profile, `ABV` can also return `sat` for a single
bit-vector existential with one direct unsigned upper bound on the bound variable, finitely many excluded values, and
no other body term mentioning the bound variable. A returned model must satisfy every original assertion; unsupported
forms and incomplete searches return `unknown`.

In the certify single-query profile, on wider logics whose original source stays in the pure word vocabulary —
nullary declarations with Boolean or bit-vector results, quantifier binders over Boolean or bit-vector sorts, and at
least one bit-vector term — the runner may return `sat` after the original passes typed validation: the live
commands are replayed through the checked bit-vector route, whose own original-model check is mandatory. Unsupported
or incomplete originals retain the existing path; this proposal publishes only `sat`, never `unsat`, and default
builds and other profiles are unchanged.

The runner can use `push`, `pop`, `reset`, and `reset-assertions`; each check rebuilds the abstraction from the live
scope. Literals supplied to `check-sat-assuming` apply to that query only. With core production enabled before
`set-logic`, `get-unsat-core` removes names when the smaller subset still has a checked refutation. UFDT checks may
propose a first subset from accepted quantified-proof support mapped through the bound original assertion roster. The
hint authorizes nothing: a fresh original-source replay must refute it, or shrinking starts from the full set. Every
candidate and the final replay include unnamed background and definitions and repeat the independent input match. The
selected original names print only after a fresh checked replay; an inconclusive final replay falls back to a fresh
replay of the full name list. An inconclusive full replay refuses the core request. Shrinking gets half the extraction
timeout, or 100 milliseconds per name without a timeout. Nonfinal probes get a quarter of the remaining shrink
allowance.

FP sorts or operations, recursive definitions, parametric sorts or datatypes, and `match` yield `unknown` on this route.
Default builds retain their existing logic admission. The [public route tests](../../src/script_route/tests.rs),
[binding tests](../../src/script_route/equality/tests.rs), and
[CLI admission tests](../../tests/cli_unsupported_logics.rs) check these outcomes.

## Solve QF_AX queries

The runner selects arrays with `(set-logic QF_AX)` in start mode, declares uninterpreted index and element sorts, then
declares constants of `(Array I E)` and asserts ground constraints using `select` and `store`. Flat arrays, array-valued
`ite`, equality, disequality, and simultaneous `let` are admitted. A zero-arity sort alias can name an array sort and
serve as a function definition's parameter or result sort. Each SAT answer independently evaluates every original
constraint, and each UNSAT answer matches all generated array instances and checks the reduced QF_UF certificate,
including in the default build. The runner receives the same flushed status lines and silent competition stderr.
`tests/cli_qf_ax.rs` checks these behaviors through the shipped CLI and checks the same assertion through retained
command lowering. `tests/cli_unsupported_logics.rs` verifies admission and refusal across the division logics. Version 1
capture cannot register the implicit array vocabulary: capture of an array signature produces an incomplete record and
unsuccessful exit without a logical status, so it cannot establish matched array input.

Nested arrays, Boolean index or element sorts, and nonconstant uninterpreted functions yield `unknown`; a following
`get-info :reason-unknown` reports `array-reduction-incomplete`. Constant array syntax in assertions remains
unsupported. After a current SAT result with model production enabled, `get-model` prints the independently accepted
lifted model. It defines every live user constant; array values use finite `store` chains over
`((as const (Array I E)) default)`. Scalar values use sort-qualified abstract values. `get-value` evaluates ground
array, scalar, and Boolean terms in the same model. Its result-only readback accepts the printed values, `select`,
`store`, and constant array values without adding them to the assertion language. The model-validation competition
profile accepts `get-model`; ordinary and bare competition streams also accept `get-value`. The `array-models`
[integration tests](../../tests/array_models.rs) exercise `array_models_cli_prints_models_and_ground_values` through
both CLI entry points and verify readback and model lifetimes through the native API.

A lifted candidate that makes an original assertion or assumption false answers `unknown` with
`:reason-unknown internal-error`. The Session records an internal fault, retires model access and statistics, and
requires a cold rebuild before another check. A second internal fault on that cold check latches the Session unusable
until full reset. The process exits unsuccessfully; competition mode stops before the next command. The
[CLI outcome tests](../../src/main.rs)
`cli_array_internal_fault_is_flushed_unknown_with_internal_reason_and_failure_status` and
`cli_array_internal_fault_stops_competition_before_the_next_form` check flushing, the reason, failure accounting, and
the actual competition command drain.

The certify build answers named unsat cores for QF_AX as for QF_UF; `:produce-unsat-cores` set in start mode before
`(set-logic QF_AX)` stays set across the logic selection. Other builds report `UnsupportedArrayLogic` to
`get-unsat-core` and `UnsupportedArrayUnsatCores` to the option after the logic. Inline array sorts in function
definitions remain unsupported; the runner uses array sort aliases for their parameters and results. QF_AX with
`--proofs` is refused. `reset-assertions` preserves QF_AX, while a full `reset` restores implicit QF_UF and permits a
new start-mode logic selection.

## Solve floating-point scripts

The runner selects `QF_FP`, `QF_BVFP`, `QF_ABVFP`, `QF_FPLRA`, `QF_BVFPLRA`, `QF_ABVFPLRA`, `QF_UFFP`, `QF_AUFBVFP`,
`QF_UFFPDTNIRA`, `FP`, `BVFP`, `ABVFP`, `FPLRA`, or `BVFPLRA` before declarations. The script route admits Boolean, RoundingMode,
and bit-vector constants, FP formats with exponent widths 2 through 15 and total width at most 128, sort aliases,
function definitions, simultaneous `let`, and scoped assertions. Numeric indices require numeral tokens; strings do not
stand for symbols or BV literals. Quoted user identifiers remain supported. It supports FP triples, special values,
classification, comparisons, sign operations, add/subtract, multiply, divide, square root, roundToIntegral, min/max,
bit-pattern reinterpretation, rounded FP format conversion, and signed or unsigned conversions between FP and BV.
FP-to-BV conversion rounds to an integer before checking the signed or unsigned target range. The target width is 1
through 128; NaN, infinity, and out-of-range results remain refused. BV evaluation supports signed division, remainder
and modulus, including zero divisors, and left-associated `bvadd`, `bvmul`, `bvand`, `bvor`, and `bvxor` applications.
Arithmetic supports all five rounding modes. The FP/Real logics additionally admit Real constants, exact decimal and
rational literals, arithmetic, comparisons, Real-valued ite, finite `fp.to_real`, and Real-to-FP conversion under all
five rounding modes. Direct equalities propagate recognized rational constants before search. Remaining Real variables
use signed 64-bit numerators and denominators from 1 through 65536. Arithmetic widens intermediate numerators and
denominators through 4096 bits; literals admit at most 1024 characters. Exhausted bounds produce unknown. The array
fragment admits BV indices, BV elements with widths 1 through 128, Boolean and FP elements, array constants, select,
store, equality, and array-valued ite. FP array indices and input constant-array constructors remain refused.

`FP`, `BVFP`, `ABVFP`, `FPLRA`, and `BVFPLRA` can return SAT when every quantifier normalizes to an existential in positive
polarity. The route substitutes fresh witnesses for positive existentials and negative universals. The independent
evaluator checks each original quantified body with typed witnesses and evaluates every original assertion before SAT.
For `ABVFP`, the search can read nested bit-vector arrays and write updated rows back at the same outer index.
It restores the nested array sorts before checking the model and witnesses against the original assertions.
Printed models contain declared constants and omit internal witnesses. A uniform array can also settle a quantified
condition when a true disjunct or false conjunct has the same value for every bound index. Stored exceptions prevent
this shortcut. Unsupported quantifiers and nesting beyond 512 levels can produce unknown. The
combined ground logic names use the same original evaluator and supported sort fragment; nonnullary UF, datatypes,
and integers remain unsupported by this ground route. In both builds, a live assertion whose body is the bare Boolean
constant `false` returns UNSAT through the existing checked arithmetic path. A declaration, definition, or label named
`false` does not supply that constant. The unsat-core competition profile still answers `unknown` for the literal false assertion.
Supported FP contradictions can also return UNSAT through complete bounded original-domain evaluation or conservative
source-to-BV projection with a fresh native checked Lemma-or-better refutation. The projection includes exact bounded
arithmetic and conversion circuits. Its exact pass uses the remaining deadline after unsuccessful candidate search;
a bounded conservative pass can refute the query before that search.
This route makes no Full LRAT claim.

Each check lowers the live assertions to the owned BV/SAT pipeline. Before publishing SAT, a separate exact-rational
evaluator rereads every original assertion against the printed model. With model production enabled, `get-model` prints
FP triples, exact SMT-LIB rational Real values, named RoundingMode values, and arrays as constant defaults plus finite
stores. The independent evaluator checks reads, writes, conditional arrays, and extensional equality over the finite
index domain; `get-value` evaluates terms against the same accepted model. `push`, `pop`, `reset-assertions`, global
declarations, and full `reset` retire or restore models with their scopes.

Abstract SAT, restricted candidate-search exhaustion, incomplete original-domain coverage, and unchecked BV refutations
remain `unknown`. Unsupported operators or sorts, unsupported quantifiers, exceptional FP-to-BV or FP-to-Real conversions,
Real division by zero, and evaluator refusals also answer
`unknown`; `get-info :reason-unknown` reports incomplete reasoning. Opposite signed-zero arguments to min/max are
refused because their result is underspecified. FP assumptions and proof production remain unavailable. The native
Session does not expose FP sorts; the CLI route owns the original syntax and the independent model boundary.

`tests/cli_fp.rs` exercises the shipped route, model printing, scopes, refusals, SAT publication, and checked contradictions;
`tests/cli_fp_entry.rs` exercises the literal-false UNSAT, its scopes, and its exclusions. The `certify::fp::tests` and
`engine::fp::tests` fixtures check exact evaluation and small-format arithmetic lowering.

## Admit QF_BV input

A runner selects `(set-logic QF_BV)` before declarations or assertions, then submits `check-sat` or
`check-sat-assuming`. Both default and `certify` builds solve a checked bounded slice. Before publishing `sat`, an
independent BV evaluator checks the original assertions and temporary assumptions against the completed model. Before
publishing `unsat`, the solver checks root normalization, operator circuits, and the terminal with `Lemma` evidence,
which trusts CDCL. Within the solving bounds, false assertions and contradictory assumptions return `unsat`. The
evaluator compares Boolean `distinct` operands pairwise; three or more Boolean values cannot all differ.

Ground bit-vector solving supports widths above 4096 bits under the check's resource limits. Query lowering checks index
capacity and uses fallible storage reservations. Root
work and retained wire-reference growth poll the check's deadline, cancellation, and attached memory governor; they have
no fixed query-term, root-visit, or retained-slot cutoff. A failed reservation for query storage reports memory
exhaustion, subject to stop priority. Circuit construction and operation comparison follow the check's timeout,
cancellation, and memory pressure instead of fixed variable, clause, or work counts. Comparison storage reservations
report memory exhaustion on failure, subject to stop priority. Packed literal indices retain their representation bound.
`distinct` supports at most three operands. A larger admitted shape returns `unknown`; `(get-info :reason-unknown)`
reports `(:reason-unknown incomplete)`.

Timeout, cancellation, and resource stops retain their stop reasons. No answer artifact accompanies `unknown`. Memory
pressure while an assertion is lowered withholds that assertion instead of rejecting it; until its scope level is popped, checks return
`unknown` with `(:reason-unknown memout)`.

After `sat`, a runner with `:produce-models true` can request `get-model` and `get-value`, including expressions using
original definitions and terms constructed after the check. Values use exact fixed-width BV literals. A value request
that exceeds the width bound returns an error and leaves the current model available. A certificate or original-model
veto returns `unknown` with reason `certificate-rejected`; malformed completed models or foreign captures produce an
internal error. A subsequent valid check rebuilds from the original inputs.

The runner declares Boolean or `(_ BitVec w)` constants and may use nonrecursive `define-fun`, simultaneous `let`, and
zero-parameter sort aliases. Widths and indices are exact unsigned 32-bit metadata. A width must be positive; admission
does not allocate storage proportional to that width. Binary literals retain their digit count as width, hexadecimal
literals retain four bits per digit, and `(_ bvN w)` requires the exact nonnegative value to fit `w`. Leading zero bits
are retained in the width.

The admitted vocabulary contains these 51 operator kinds, alongside the three literal syntaxes:

| Family             | Operators                                                                                             |
| ------------------ | ----------------------------------------------------------------------------------------------------- |
| Core               | `not`, `and`, `or`, `xor`, `=>`, `=`, `distinct`, `ite`                                               |
| Word arithmetic    | `bvneg`, `bvadd`, `bvsub`, `bvmul`, `bvudiv`, `bvurem`, `bvsdiv`, `bvsrem`, `bvsmod`                  |
| Bitwise and shifts | `bvnot`, `bvand`, `bvor`, `bvxor`, `bvnand`, `bvnor`, `bvxnor`, `bvcomp`, `bvshl`, `bvlshr`, `bvashr` |
| Shape              | `concat`, indexed `extract`, `repeat`, `zero_extend`, `sign_extend`, `rotate_left`, `rotate_right`    |
| Comparison         | `bvult`, `bvule`, `bvugt`, `bvuge`, `bvslt`, `bvsle`, `bvsgt`, `bvsge`                                |
| Overflow           | `bvnego`, `bvuaddo`, `bvsaddo`, `bvusubo`, `bvssubo`, `bvumulo`, `bvsmulo`, `bvsdivo`                 |

Extraction requires `0 <= low <= high < width`. Repetition requires a positive count. Extension and rotation allow zero;
result widths must fit the width representation. Signed and unsigned operators, rotation direction, and every index
retain distinct identities. Associative surface applications lower from the left; implication lowers from the right, and
n-ary equality becomes adjacent equalities joined by conjunction.

In each BV logic, a well-typed Boolean assumption beyond literals makes only that `check-sat-assuming` return `unknown`
with `(:reason-unknown incomplete)`. The Session retires the preceding model and exposes no answer artifact. The next
check uses the live assertions and its own assumptions. Non-Boolean assumptions remain input errors.

An invalid width, literal, index, argument sort, or unsupported operator produces a named input error before changing
Session state. Uninterpreted sorts, nonconstant uninterpreted functions, arrays, quantifiers, integer conversions, and
operators outside this vocabulary are refused. The runner corrects the rejected command and resubmits it; ordinary mode
preserves preceding accepted input. Competition mode stops on the first error. `(reset)` restores QF_UF defaults; a
later BV script selects QF_BV again.

A proof-enabled CLI invoked with `--proofs` rejects QF_BV with `UnsupportedProofLogic(QfBv)` at logic selection. The
runner uses non-proof mode for BV input. A build without proof support continues to reject `--proofs` before reading
input. `--capture-cli` explicitly refuses BV and writes an incomplete capture record; it does not serialize a BV query
as QF_UF.

The `cli-bit-vector-admission` [CLI fixtures](../../tests/cli_bit_vector_admission.rs) exercise literal and indexed
syntax, definitions, aliases, checked answers, false assertions, assumptions, refusal recovery, capture refusal, and
proof-mode rejection. The `native-bit-vector-admission`
[shared command and native fixtures](../../tests/native_bit_vector_admission.rs) check exact identities, the full
vocabulary, malformed forms, and unchanged Session state after rejection. The `checked-bit-vector`
[paired CLI and Session tests](../../tests/checked_bit_vector.rs) check one-bit and multi-bit answers, overflow and
comparison models, three distinct BV1 values, incomplete bounds and shapes, temporary assumptions, model and value
requests, recovery, and explicit proof rejection.

## Admit QF_UFBV input

A runner selects `(set-logic QF_UFBV)` and submits bit-vector input plus `declare-fun` declarations whose argument and
result sorts are Boolean or `(_ BitVec w)`. Definitions may apply those functions. A script with no live function of
positive arity takes the QF_BV path unchanged.

Both default and `certify` builds solve a function query in a private context. Before any refutation counts, a binding
check compares every lowered node with its captured term: sort, function, operator, literal bits, and child order.
Applications become fresh constants, each distinct from every original symbol and from one another. Refinement adds
congruence lemmas; an independent checker re-derives the abstraction and every lemma, and a refutation publishes `unsat`
with `Lemma` evidence. Before publishing `sat`, the original assertions and assumptions are evaluated on the printed
function tables. A rejected binding, reduction, or model returns `unknown` with reason `certificate-rejected`.

After `sat`, `get-model` prints each function as an `ite` table over its argument tuples with a default value.
`get-value` evaluates applications, including tuples outside the table, on those printed tables. A `declare-sort` keeps
the native check incomplete while that declaration remains live. Terms, declarations, definitions, and aliases over
declared sorts elaborate with their exact sort identities. For an ordinary CLI `check-sat`, both builds can complete an
`unknown` with the existing checked datatype/BV refutation. The source shadow preserves live commands and assertion
scopes. Before reduction, a separate matcher compares the publisher graph with the independently elaborated native
snapshot: sorts, declarations, operators, literals, ordered operands, and root occurrences. The reduced-query binding
and checked replay must then accept before publishing `unsat`. This fallback publishes no `sat` or model. Unsupported
sources remain `unknown`; popping the declaring scope removes the native refusal. Proofs, core-producing checks, and
`check-sat-assuming` retain native behavior. The fallback uses the remaining check timeout; native statistics describe
the native attempt. Integer or array sorts in a declaration are refused. Unsat assumptions, `--proofs`, and
`--capture-cli` are refused as for QF_BV. Named cores use the `certify` artifact and the bit-vector core path described
below.

The `checked-uf-bit-vector` [paired CLI and Session tests](../../tests/checked_uf_bit_vector.rs) check 50 reference
cases with read-back models, arities 1 to 13, widths 1 to 4096, merged-function and argument-order shapes, uninterpreted
sorts, definitions, scopes, assumptions, value requests, stops, and refusals.

## Admit QF_ABV and QF_AUFBV input

A runner selects `(set-logic QF_ABV)` or `(set-logic QF_AUFBV)` and submits bit-vector input over
`(Array (_ BitVec i) (_ BitVec e))` or Boolean index and element sorts, with `select`, `store`, array `=`, and array
`ite`. QF_AUFBV adds the QF_UFBV functions. Array parameters of `define-fun`, `let`-bound arrays, and arrays declared in
a pushed scope elaborate as other terms do. An n-ary array equality becomes adjacent binary equalities joined by
conjunction through the existing checked route.

Both builds take the [QF_UFBV route](#admit-qf_ufbv-input). Each select and array equality becomes a fresh constant, and
each store and equality adds generated reads, all fresh against one another and against every original symbol.
Refinement adds read congruence along store, ite, and equality paths, read-over-write, and extensionality lemmas. The
independent checker re-derives each lemma from its record, and a refutation publishes `unsat` with `Lemma` evidence.
Before publishing `sat`, the original assertions and assumptions are evaluated on the printed arrays and tables.

After `sat`, `get-model` prints each array as `store` rows over `((as const (Array …)) 0)`; selects and stores are not
printed. `get-value` evaluates scalar terms, including selects. An array-sorted value request reports
`Input(UnsupportedModelQuery)` and preserves the current model for scalar value requests. A `distinct` over arrays,
nested arrays, a function over or into arrays, and a `declare-sort` keep the native route incomplete. For ordinary CLI
checks, QF_AUFBV can complete that `unknown` with a checked refutation over BV-indexed, BV-element arrays returned by
functions of declared sorts. The independent source matcher checks array roles and signatures; the reduction preserves
array sorts, selects, stores, equality and conditionals, then uses the existing checked QF_AUFBV refutation. A
satisfiable reduced query remains `unknown`; native SAT still requires the original model evaluator with total arrays.
Array `distinct`, nested arrays and declared-sort array indices remain `unknown` with `(:reason-unknown incomplete)`;
`as const` in input is refused. Unsat assumptions, `--proofs`, and `--capture-cli` are refused as for QF_BV. Named cores
use the `certify` artifact and the bit-vector core path described below. The
[Session tests](../../src/session/uf_bit_vector_tests.rs) cover the design-review scripts, planted producer faults,
refused forms, definitions, scopes, printed arrays, and stops. The
[incremental CLI tests](../../tests/cli_incremental_equality_bit_vector.rs) cover equality chains, query-local
assumption refusals, declared-sort scope recovery, sort errors, and named array-value refusals.

## Solve mixed bit-vector and real input

A runner selects `QF_BVLRA` and submits exact rational arithmetic alongside fixed-width words. Both builds judge SAT
models against the original assertions. Word variables, literals, equality, distinctness, and conditional words can
publish `unsat` after independent source binding and a fresh certified arithmetic replay. Widths, literal bits, and
conditional guards come from the live originals. Operator circuits, ordered word comparisons, conversions, functions,
and arrays do not publish mixed candidate refutations.

The [mixed real CLI tests](../../tests/cli_mixed_real_bit_vector.rs) cover rational models, full-width words,
conditional guards, scopes, and checked refutations. The [admission tests](../../tests/cli_mixed_admission.rs) cover
shadowing, literal reduction, live definitions, and refused fragments.

## Solve mixed bit-vector and integer input

A runner selects `QF_UFBVLIA`, `QF_AUFBVLIA`, or `QF_AUFBVNIA` and submits Int terms, linear integer arithmetic, Bool/BV
functions, and Int/BV arrays. Unsigned `bv2nat` and `ubv_to_int` preserve the full bit-vector value. Indexed `int2bv`
and `nat2bv` use Euclidean remainder modulo the result width, including negative integers. The integer side of
`QF_AUFBVNIA` must be linear; nonlinear integer products return `unknown`.

Commands before the first mixed term retain the existing native BV protocol. Both builds can replay the original
commands through the checked BV route. Mixed search represents BV values as bounded unsigned integers, combines the
existing word circuits with integer arithmetic search, and restores original model sorts. Before publishing `sat`, the
independent judge reads the printed model and evaluates every original assertion. The judge binds BV model domains to
original declarations, including array indices and function results. BV-index arrays compare over their finite index
domains. A failed candidate or an unproved mixed refutation returns `unknown`. Original commands accepted by the
existing checked BV route can publish `unsat`. In every mixed logic, a fully read live assertion that independently
expands to `false` can also publish with a checked Full false-terminal receipt. Expansion respects lexical bindings,
simultaneous `let`, and live definitions; a false subterm supplies no refutation. `push`, `pop`, `get-model`, and scalar
`get-value` preserve original sorts and assertion scopes. A rejected prefix mutation leaves later mixed checks
incomplete until a full reset.

Real terms remain unsupported in these integer logics. Other unsupported terms return `unknown` at checks. The
[mixed CLI tests](../../tests/cli_mixed_integer_bit_vector.rs) cover conversions, large integers, functions, arrays,
overflow, scopes, and unpublished refutations. The
[incremental CLI tests](../../tests/cli_incremental_equality_bit_vector.rs) retain the existing BV prefix coverage.

## Solve QF_UF queries

For QF_UF, the runner opts into optimized UNSAT checking by building
`cargo build --package axiom-smt --release --features certify --bin axiom-smt` from the workspace root and selecting
that artifact. The CLI retains its commands and
competition protocol. For QF_UF, a feature-off artifact retains its disabled UNSAT certificate specialization and
mandatory SAT model validation. A `proofs,certify` artifact uses original proof checking with `--proofs` and certified
optimized checking without `--proofs`.

The certified optimized engine returns `unknown` for rejected, missing, or unfinished certificates. Normal and bare
competition streams report `(:reason-unknown certificate-rejected)` through `(get-info :reason-unknown)`. Competition
track profiles reject that command. A veto exposes no model, value, core, or proof. The next admitted check rebuilds
from live originals; scopes and temporary assumptions retain their ordinary behavior. Timeout, cancellation, resource
exhaustion, and ordinary reasoning incompleteness retain their own causes.

`(set-logic UF)` in start mode selects the quantified logic and keeps the options set before it. Its assertions may hold
`forall` and `exists` binder lists over declared sorts and `Bool`, `let` under binders, and `:pattern` trigger groups on
a quantifier body; other attributes there are read and ignored. Nonrecursive `define-fun` bodies admit these forms,
including references to formal parameters under binders. Applications expand with capture-safe substitution and use the
same quantified path as direct assertions. Definitions retire with their scope. An unused quantified definition permits
a ground SAT check and model query; reading its quantified value remains an error that keeps the model. A check of
quantified assertions never answers `sat`. The certify artifact answers `unsat` only after the quantified checker
accepts the refutation, its assumptions included. A refused refutation answers `unknown` with reason
`certificate-rejected`, and the next check rebuilds. A satisfiable or unfinished search answers `unknown` with reason
`incomplete`, and so does every quantified check of an artifact without `certify`. `get-value` of a term holding
quantified syntax is an error that keeps the current model. `get-unsat-core` after a quantified `unsat` writes a checked
subset of live names in source order. The first proposal uses originals from the accepted ground refutation's support.
The request then tries deleting chunks and individual names; every accepted reduction requires a fresh checked re-solve
with the unnamed background through the quantified loop. An undecided probe keeps the larger set. The walk gets half the
caller's timeout, or one second per live name without a timeout. Each probe gets a quarter of the remaining walk
allowance. When no reduction is checked, the validated full list uses the current check's accepted refutation.
`--proofs` with `(set-logic UF)` writes an error naming `UnsupportedProofLogic(Uf)`. `--capture-cli` records a
quantified check as a `check-record` gap naming `quantified syntax is not captured`. Under `QF_UF`, quantifiers remain
unsupported.

`(set-logic BV)` admits the same ground vocabulary and declarations as `QF_BV`, plus typed `forall` and `exists` over
Boolean and BV sorts. Nonrecursive definitions and simultaneous `let` retain their meaning under binders. Ground checks
use the existing checked BV route. Both builds publish quantified `sat` only after evaluating all original assertions
and assumptions against the printed model. Finite enumeration permits widths at most 12 and products at most 4096, with
4096 assignments shared across the check. A single existential witness or universal counterexample may decide its
quantifier at any admitted width; nested quantifiers still require exact evaluation. If finite evaluation exceeds its
budget, pure BV models can instead pass an independent symbolic check of every original
assertion and assumption. This check substitutes the model's scalar values, negates the conjunction, and requires a
checked ground or quantified BV refutation. Model certification repeats the same check. A bounded or unfinished validation keeps
the answer unknown. Universal-prefix scalar UFBV queries can use the fixed-table check below. Array models retain finite evaluation limits.

Universal-prefix BV formulas may also find model proposals through ground instances and counterexamples while retaining
shared bodies. The original-model check still authorizes publication. The
[native quantified BV tests](../../src/engine/quantified/bit_vector_tests.rs) cover shared universal bodies, independent
prefixes, false assumptions, and wide constant bindings.

Both builds publish quantified `unsat` only after checking substituted instances, fresh witnesses, and a bound BV
refutation at `Lemma` evidence. The certify build prints every live named original in source order as its core, after an
isolated check of those originals through the same quantified route. After `sat`, model production exposes the checked
original model. Unfinished search or evaluation answers `unknown` with reason `incomplete` and exposes no model or core.
`pop`, `reset-assertions`, and full `reset` retire assertions and artifacts with their scopes. `--proofs` refuses `BV`
with `UnsupportedProofLogic(Bv)`; `--capture-cli` refuses it as unsupported bit-vector capture.

## Solve quantified UFBV and AUFBV input

The runner selects `(set-logic UFBV)` or `(set-logic AUFBV)` before declarations. Both admit `forall` and `exists` over
Boolean and bit-vector sorts, including definitions and simultaneous `let`. UFBV adds functions over those scalar sorts.
AUFBV also admits ground arrays with Boolean or bit-vector index and element sorts, reads, stores, equality, and
array-valued conditionals. Array binders remain input errors. `(set-logic ABV)` uses equality abstraction in certify
builds and remains unsupported in the default build.

Both builds publish quantified `unsat` only after checking the instance lemmas and fresh witnesses. A sealed ground
decision derives its function and array identities from frozen query support, checks the private lowering, and uses the
existing checked QF_UFBV or QF_AUFBV route. It retains the receipt for those exact private roots, declarations, and
arena epoch. Caller-supplied roles, a foreign receipt, and an unchecked native result cannot authorize an answer.

Before quantified `sat`, the independent judge evaluates every original assertion and assumption against total UF tables
and array values. Universal-prefix UFBV queries can also retain shared bodies while searching ground instances for a
total scalar-function model. If finite evaluation cannot finish, an independent check substitutes every function table
and its default into every original assertion and assumption, then requires a checked refutation of their negated
conjunction. The scalar quantifier bounds described for BV still apply. After `sat`, `get-model` prints those
function tables and array defaults with finite stores; scalar `get-value` uses the same interpretations, including
off-row defaults. Functions over or into arrays, nested arrays, and unfinished search or evaluation return `unknown`
without model access. Proof export and CLI capture remain refused. Scopes and resets retire originals and model handles
as in BV. Certify cores retain the full original name list only after an isolated checked quantified re-solve.

The [mixed quantified CLI tests](../../tests/cli_quantified_mixed.rs) cover checked answers across scopes, array and UF
models, refusals, and unknown results without models. The
[typed capture tests](../../src/engine/quantified/bit_vector_roundtrip_tests.rs) cover quoted names, shadowing, exact UF
signatures, and frozen array roles.

The following measurements compare the production CLI release artifacts on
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

These observations apply to the named inputs and CLI artifacts.

Solver-bearing competition runs preflight Linux memory accounting before reading input. If accounting is unavailable,
the CLI exits unsuccessfully and silently. `--competition=parallel` selects a local resource-constrained benchmarking
target of 128 GB, exactly 128,000,000,000 bytes. Bare `--competition`, Single Query, Incremental, and Model Validation
select a 30 GB ceiling, exactly 30,000,000,000 bytes. These local ceilings intentionally differ from the official
[SMT-COMP 2026 execution configuration](https://github.com/SMT-COMP/smt-comp.github.io/blob/6e327cced1289e0925bb444de23ebc24f45db6a0/smtcomp/defs.py#L1451-L1458),
which sets 30,720 MiB for ordinary tracks and 1,024,000 MiB for Parallel. The CLI samples finite cgroup limits across
the process's ancestor chain. Each finite limit applies to its own cgroup's whole usage, including sibling usage. The
selected track ceiling applies to the run's own usage only: when the process's own cgroup holds no other process, to
that cgroup's usage against the smaller of the ceiling and the cgroup's limit, and otherwise to the process's RSS and
swap. The CLI keeps watching ancestors whose limits are unlimited at discovery. It rechecks those limits about once per
second and uses cgroup accounting when a limit becomes finite. Near a limit, accounting subtracts clean reclaimable file
cache from cgroup usage and reserves the configured solver worker stack plus a fixed 128 MiB non-solver allowance below
each limit and the ceiling. Without a finite cgroup limit, accounting applies the selected ceiling to the process's RSS
and swap. Independently, it compares a finite soft address-space limit from `/proc/self/limits` with `VmSize`, using the
same headroom and recovery reserve even when cgroup accounting is active. Sampling runs on the main thread while the

solver worker runs; short runs can finish before the first sample. Accounting includes retired state until deallocation
completes. Transient accounting errors preserve the previous pressure level; repeated errors cause a memory stop. A
caught monitor panic clears pressure in a finite cgroup and leaves the kernel limit as the backstop. In process-only
accounting, a caught monitor panic causes a memory stop. Neither panic writes competition diagnostics.

A memory stop discards the query-local answer, releases lowering scratch, live-term and name caches, and drops retained
proof search before the session commits `unknown`. Queued checking-sink and encoder disposal completes before that
commit. The response exposes no model, core, value, or proof; bare competition mode reports `:reason-unknown memout`. A
late memory stop supersedes ordinary incompleteness. A certificate veto retains its rejection reason while shedding
still completes. Reset commands preserve monitoring.

A later admitted check recaptures the exact live originals when pressure clears and 128 MiB of additional space is
available beyond the stop reserve. The stopped check is never replayed. Declarations, definitions, assertion
occurrences, scopes, options, and live original term handles survive shedding; temporary assumptions remain query-local.
If exact recapture stops, the check commits a reasoned `unknown` and the competition process ends unsuccessfully without
further answers. A recapture error also ends the run unsuccessfully without further answers.

The runner may select `--competition=single-query`, `--competition=incremental`, `--competition=model-validation`, or
`--competition=parallel`. Bare `--competition` retains its unprofiled command behavior. Track flags enforce the SMT-COMP
command order before executing a command. Every track accepts a supported `set-logic` followed by a status-only script
without option prefixes or an artifact request. EOF may terminate this bare form, including Incremental. This admits the
organizers' bare SAT and UNSAT CI fixtures. Optional options retain their track-specific values and order. Single Query
and Parallel accept `(set-option :print-success false)`, then `(set-logic QF_UF)` or `(set-logic QF_AX)`, and exactly
one `check-sat`. Model Validation accepts `(set-option :print-success false)`, `(set-option :produce-models true)`, then
a supported `set-logic`, exactly one `check-sat`, and one `get-model` while that SAT result remains current. Both QF_UF
and QF_AX serve this profile. Incremental accepts `(set-option :print-success true)`, then `(set-logic QF_UF)` or
`(set-logic QF_AX)`, one or more checks, and `exit`; each `push` or `pop` uses numeral `1`. The trace executor supplies
the print-success option and sends its own `exit`. Every track uses the existing single solver; Parallel does not create
a worker pool.

| Profile                     | Check time limit and recovery                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                 |
| --------------------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `--competition=incremental` | With `LIA`, `QF_LIA`, `QF_NIA`, `QF_ALIA`, `QF_AUFLIA`, `QF_ANIA`, `QF_UFNIA`, or `BV` selected, each check receives 1% of the remaining total-resource allowance, measured from process start. A positive remaining allowance scales the slice proportionally; an exhausted allowance gives a zero slice. Other, absent, and unknown logics receive no additional track limit. An existing smaller limit wins. A timeout returns `unknown`, retires the check's model and core, and permits later commands and fresh checks. |
| Other profiles              | No additional track time limit applies.                                                                                                                                                                                                                                                                                                                                                                                                                                                                                       |

The total-resource assumption defaults to 1,200 seconds for Incremental and Unsat Core. The startup option
`--competition-time-limit-ms=N` overrides it with a positive integer number of milliseconds; it requires one of those
tracks. The option rejects zero, malformed values, overflow and duplicates before reading input. The existing
`--incremental-time-scale=N` divides the selected total once on Incremental and retains its positive, unique,
incremental-only validation. Both tracks measure elapsed time from process start. This assumption schedules checks and
core preparation; an external runner can impose the process wall-clock limit.

The [incremental budget tests](../../tests/cli_incremental_budget.rs) exercise scoped continuation after timeouts and
profile isolation.

These QF_UF prefixes also accept QF_BV at logic selection, subject to the BV declaration restrictions. Single Query,
Parallel, and Incremental BV checks publish checked bounded answers. Model Validation retrieves the checked model after
a BV `sat` result. The CLI admission fixtures exercise these outcomes.

After logic selection, tracks admit `set-info`, zero-arity `declare-sort` and `define-sort`, `declare-fun`,
`define-fun`, and unnamed assertions. Tracks reject `declare-const`, reset commands, assuming checks, other options, and
artifact requests outside the selected track. An illegal command changes neither Session nor profile state, emits
`(error "command failed")`, and ends the run without a later status. An invalid track value, including `unsat-core` in a
build without `certify`, or duplicate track selection fails silently before input. Track mode cannot be combined with
`--capture-cli`. At EOF, a missing check fails. Enabling artifact production requires its artifact request; the
Incremental print-success header requires the trace executor's exit. Omitting the artifact option after print-success
permits a status-only script. Artifact requests still require the production option and a current result. An exit
terminates the stdin stream without waiting for EOF; trailing input already buffered is rejected. For file input,
trailing commands are rejected throughout the remaining file. Statistics stay silent under every competition flag.

The certify artifact also runs the Unsat Core track, since the core self-check exists only there. Builds without
`certify` compile without the track and refuse `--competition=unsat-core` silently. For core extraction, the track
requires `(set-option :print-success false)`, `(set-option :produce-unsat-cores true)`, then `set-logic` with `QF_UF`,
`UF`, `BV`, `UFBV`, `AUFBV`, `QF_AX`, `QF_BV`, `QF_UFBV`, `QF_ABV`, `QF_AUFBV`, `QF_DT`, `QF_UFDT`, `QF_UFIDL`,
`QF_UFLIA`, `QF_UFLRA`, `QF_AUFLIA`, `QF_LRA`, `QF_RDL`, `QF_LIA`, `QF_IDL`, `LRA`, `LIA`, `QF_UFDTLIA`, `QF_UFDTLIRA`,
`QF_UFDTNIA`, `QF_UFBVDT`, `QF_S`, `QF_SLIA`, or `QF_SNIA`, exactly one `check-sat`, and one `get-unsat-core` after the
check. Before publishing `unsat`, the track prepares and retains a checked core. A disabled option, missing core path,
or failed preparation replaces `unsat` with `unknown`. The later core request writes the retained names without solving
again. It admits assertions named at their root and unnamed assertions; unnamed assertions stay in every re-solve and
never appear in a core. A name below the root or on a definition, a second check, and a second core request are illegal
commands. For QF_UF and QF_AX, preparation shrinks the first core until its share of the time ends, each probe capped in
conflicts, then re-solves the result through the checked route in a fresh session. It writes, in source order, the
shrunk core's names, or the full name list when only that list re-solves `unsat`. Names other than simple symbols are
written quoted. After `sat`, `unknown`, or a later assertion, the request writes `(error "command failed")` and ends the
run unsuccessfully. A QF_UF or QF_AX check answers `unknown` when neither list re-solves `unsat`. A quantified UF core
uses the checked reduction or full-list fallback described above. A quantified BV, UFBV, or AUFBV core uses the full
original list only when an isolated quantified re-solve certifies it; otherwise the check answers `unknown`. Arithmetic
cores use the checked full-list fallback described below. Preparation gets the track's remaining total-resource
allowance after reserving one twentieth of the remaining time; the profile rejects a second check. The budget is
refreshed after the initial refutation. Routed core preparation uses that remaining budget for its deletion walk and
checked replay. Native QF_UF and QF_AX preparation also uses the remaining preparation budget: selector deletion may
return a valid partial core when its time ends, so a successful short attempt would truncate minimization. Other native
Session preparation starts with a slice covering two fresh replays, each granted twice the elapsed run time or at least
100 milliseconds. A failed sliced attempt doubles its slice within the remaining preparation budget; a successful
checked core ends preparation. Each attempt gives shrinking half and the re-solve the rest, except that bit-vector hints
with live functions of positive arity may use three quarters before replay. Checked full-list fallbacks avoid requiring
successful minimization before publication. Plain SMT-LIB keeps extraction at `get-unsat-core` with its configured
limits.

For QF_AX, shrinking runs on the query the array route refuted: the named assertions with the generated array lemmas as
unnamed background. The re-solve takes the array route, so a written core matches every generated array instance and
checks the reduced QF_UF certificate. For QF_BV, QF_UFBV, QF_ABV and QF_AUFBV, the bit-vector route lowers outside the
selector encoder, so shrinking first solves the route's bit-vector CNF again, unchecked, with each named assertion's
root guarded by a selector of its own, within shrinking's share: the selectors the refutation used, trimmed by deletion
on their cone, are a first core and only a hint. With a finite timeout, plain bit-vector hint generation and deletion
share half the caller's allowance. Hints with live functions of positive arity may use three quarters, reserving a
quarter for checked replay. Both hint deadlines are bounded by one second per named assertion, with one name's allowance
for an empty list. With live functions or arrays, the first core uses the checked refuting round's lowered roots;
congruence and array lemmas stay unnamed background. Function captures trim the first core under the same deadline. A
second seed may reverse the full selector order and undergo the same trimming within that deadline; only a smaller core
replaces the first hint. A hint whose every name proved necessary is the candidate; a strictly reduced function hint
also proceeds directly to checked replay. Otherwise shrinking drops runs of names from the hint, or from the full list
when the hint found no core, until its share ends, re-solving each reduced script in a fresh session through the
bit-vector route's checked decision; a run doubles after `unsat` and halves after any other answer, a single name whose
removal is not `unsat` stays, and each probe gets at most a quarter of the caller's half-budget, with a one-second
minimum clipped to the remaining walk time; a probe stopped at its share counts as undecided. The re-solve takes the
bit-vector route too, so a hint is never written unless the checked route refutes it. A bit-vector core that the
re-solve cannot refute is written as the full name list, which the check itself refuted through the same route; a full
list that re-solves `sat` releases no core.

For QF_DT and QF_UFDT, the datatype route answers the core from the forms it read. The first core holds the named
assertions that the check's checked refutation rests on. Each probe drops a run of names and solves the rest afresh
through the checked datatype engine, capped in solver polls at eight times the check's conflicts. An `unsat` probe's own
refutation becomes the next core; after a `sat` or undecided probe the run is halved, and a single name stays. The
result is re-solved from the same forms through the datatype route's checked `unsat` in the time left. A result that
does not re-solve so is replaced by the full name list, which the check itself refuted through the same route, so a
routed core request after a current `unsat` never writes an error.

A script whose start-mode `set-logic` names `QF_DT` or `QF_UFDT` is answered by the datatype engine instead of the
Session, in every build, in the plain protocol, under `--competition`, and on the Single Query track. The route reads
the script's declarations and assertions and decides each `check-sat` on everything asserted so far. It prints `sat`
only after an independent evaluator finds every assertion true on the engine's model; a false assertion vetoes the
answer with an internal-error response and no status, and the next `check-sat` decides again. It prints `unsat` only
when the engine's own checker accepted every learned clause and theory lemma down to the empty clause. A stop at the
timeout or cancellation prints `unknown`, and `(get-info :reason-unknown)` names the cause. After a `sat`, and with
`:produce-models` true, `get-model` prints the model the evaluator found every assertion true on, as `define-fun`s: each
constant and uninterpreted function the assertions read, with values as finite constructor terms (a nullary constructor
of a parametric datatype as `(as C T)`), uninterpreted-sort elements as `(as @m<i>_<k> U)`, and functions as `ite`
tables over `x!0`, `x!1`, …; and each selector as a `define-fun` of its own name that gives, on the other constructors,
the values the evaluator used. `get-value` prints each requested term with its value on the same model. Before a check,
after `unsat` or `unknown`, and after any later declaration or assertion, both commands receive
`(error "no current sat model")`; with `:produce-models` false they receive `(error ":produce-models is false")`, and on
the Model Validation track the `get-model` after a `sat` is the one the profile admits. In the certify build with
`:produce-unsat-cores` set in start mode, `get-unsat-core` answers with a named unsat core. `get-assignment`,
`get-assertions`, `get-proof`, `get-unsat-assumptions`, `check-sat-assuming`, `push`, `pop`, and `get-unsat-core` on a
run without cores each receive an error naming the command and the logic, and the run continues outside competition
mode. Any other command that depends on the logic and that the datatype engine does not read, such as `define-sort`,
receives an error naming the command and the logic; input the datatype syntax does not cover receives an error naming
the logic. Options, information requests, `echo`, and `exit` keep their ordinary behavior, and start-mode options are
refused after `set-logic` as for any logic. With `--proofs`, `set-logic` refuses both logics. A routed check records no
statistics: `--stats` writes nothing for it, and `(get-info :all-statistics)` answers that no check result is current.
`reset` returns to start mode, where any supported logic can be set.

The runner selects `QF_UFDTLIA`, `QF_UFDTLIRA`, `QF_UFDTNIA`, or `QF_UFBVDT` to combine monomorphic datatype
declarations with numeric terms and uninterpreted functions. Constructors can contain datatype, Boolean, integer, Real,
or bit-vector fields. Each check searches for a candidate using the arithmetic or UFBV route and reconstructs finite
constructor values and total function tables. Before publishing `sat`, the independent judge reads the printed model and
evaluates every original assertion, including constructors, testers, selectors, and numeric operations. A selector on
another constructor needs an explicit, consistently typed model interpretation. Abstract model values have distinct
names across uninterpreted sorts. `get-model` and `get-value` read the accepted model; a later mutation invalidates it.
Scoped assertions, declarations, definitions, and zero-parameter sort aliases follow the UFLA command path.

For these combinations, an `unsat` answer requires a checked refutation of unchanged pure arithmetic or BV assertions,
or a separately admitted combined round. The combined round checks constructor disjointness, injectivity and matching
selectors against the typed original declarations. Its free datatype codes have sufficient capacity after expansion; the
candidate's tester constraints never enter that round. The LIRA round relaxes integers to Real; NIA products remain free
in the checked linear Integer lane. A rejected or unfinished round returns `unknown`. Parametric declarations remain
outside this reader. For QF_UFDTLIA, QF_UFDTLIRA and QF_UFBVDT, named cores shrink by deleting chunks of original
assertions and checking each remaining subset through the same datatype refutation route. Unnamed background and
definitions remain in every replay. Shrinking gets half the extraction allowance; a reduced core is returned only after
a fresh checked replay in the remaining time. An inconclusive reduction falls back to a fresh checked replay of all live
names. QF_UFDTNIA retains the checked full-list replay. Lemmas never become core names. Assumptions and proofs remain
unavailable. The [combination tests](../../src/script_route/ufla/datatype/tests.rs),
[refutation tests](../../src/script_route/ufla/datatype/publishing/tests.rs) and
[judge tests](../../src/script_route/ufla/judge/datatype_tests.rs) cover numeric fields, nested records, constructor
identity, selectors, total model printing, values, checked refutations, capacity admission and fresh core replay.

`QF_LIRA` and `QF_NIRA` select this same existing Real-relaxation route for its supported arithmetic subset in both
builds. An `unsat` answer retains the independently admitted refutation; a `sat` answer requires integral reconstructed
Int values and independent evaluation of every original assertion. Int model values print as integers and Real values as
exact reals. A fractional Real candidate for an Int constant can leave a mixed query `unknown`; it never establishes
`sat`. These labels add no mixed nonlinear search. Scripts containing `to_int` or `is_int` applications answer `unknown`
before candidate search or refutation fallback. Existing typed `to_real` injection remains available. SingleQuery,
ModelValidation, Parallel and original-only named cores use the same checks. The
[CLI arithmetic tests](../../tests/cli_arithmetic_logics.rs) cover admission, sort distinctions, conversion refusal and
model printing.

Every script route accepts `(reset-assertions)`: it empties the bottom assertion level and removes every pushed level,
including local declarations and definitions. The selected logic and option settings survive; previous models and cores
do not. With `:global-declarations true`, declarations and definitions survive both `pop` and `reset-assertions`,
including definitions introduced by `:named`. Their asserting formulas are still removed. Named references outside a
family's reader still answer `unknown`. An unavailable stack operation or a failed declaration, definition, assertion,
or reset on a script route makes later checks answer `unknown` with reason `incomplete`; full `reset` clears this state.
An unsupported logic selection also makes later checks incomplete, including on the ordinary protocol. Native commands
rejected atomically preserve the existing session. Result-query refusals alone do not change the assertions. Incomplete
sessions expose no previous model, core, or proof.

With `certify` and core production enabled before logic selection, `QF_S`, `QF_SLIA` and `QF_SNIA` accept
`(assert (! body :named symbol))` with exactly one root attribute. Names preserve their quoted spelling and source
order. Duplicate decoded names, nested or definition annotations, collisions with declarations, and names used as terms
or bindings are refused. String literals with the same spelling are independent of names. The route retains the
annotated forms and uses one peel for the initial check and every replay. Re-wrapping the peeled body must reproduce the
retained form; the strings engine binds its lowering to those peeled forms.

A checked string UNSAT result authorizes the current full name list. Shrinking retains every unnamed assertion and
replays selected forms through fresh checked strings solves. Only checked UNSAT removes names. A separate final replay
checks a reduced list; an inconclusive replay returns the original full list. New original checks and routed mutations
retire the old authority; only a checked UNSAT result establishes it. The shared walk reserves half its allowance for
shrinking and the rest for the final replay. Each non-final probe receives at most twice the initial check time, with
the existing 100 ms minimum. A plain core request without a timeout uses that same finite allowance for the whole
request. Replays observe the process memory-stop signal. Default builds and option-off runs retain their annotation and
core refusals.

A script whose start-mode `set-logic` names `QF_S`, `QF_SLIA`, or `QF_SNIA` is answered through the same route by the
strings driver, in every build, in the plain protocol, under `--competition`, and on the Single Query track. The driver
retains parsed declarations, nonrecursive definitions and assertions, expands `let` and definition calls, and
independently binds each expansion to its parsed source. It decides each `check-sat` on everything asserted so far. It
prints `sat` only after the independent string evaluator reads the unexpanded assertions with lexical scopes and finds
every assertion true on the model. A model that evaluation refuses prints `unknown`. The conjunctive word path prints
`unsat` only with independently bound inputs and a closure certificate its checker accepted: a membership closure, or
the rewrite of a `str.replace_all` letter chain, its pinned endpoint, and its `str.contains` needle into memberships of
the source. An independent character-map check binds each inverse membership class to those replacement steps. Other
closure memberships must match source assertions under consistent variable renaming and independently derived positive
variable equalities; an unmatched result prints `unknown`. A script with `Int` constants, string lengths, or linear
integer arithmetic over them, beside memberships of variables and of concatenations of variables and words, is answered
by a length kernel: each variable's lengths are read off its membership automaton, the integer solver chooses the
lengths, and a word of each chosen length is the model. It prints `sat` only after every original assertion evaluates
true on those words and integers. Length-kernel refutations publish only when a separately bound positive string subset
has a checked closure. The projection converts literal pins into singleton memberships and discards irrelevant
conjuncts; its models never establish SAT. Other length refutations print `unknown` with reason `incomplete`. An `unsat`
that rests on the integer step, on a case split, or on an assertion folded to false also prints `unknown` with reason
`incomplete`. Input the strings readers do not cover, such as a conversion outside the extended layer, `str.replace_all`
outside the checked letter chain, a nonlinear integer term, or a recursive definition, prints `unknown` with reason
`incomplete` rather than an error. The status-only refusals, the `--proofs` refusal, the statistics answer, and `reset`
are as for QF_DT.

Positive `str.contains`, `str.prefixof` and `str.suffixof`, and `str.replace` and `str.indexof` with nonconstant
patterns, can propose concatenation witnesses. Integer `div` and `mod` use exact constraints for nonzero constant
divisors and bounded quotient candidates otherwise. Each proposed model must satisfy the parsed assertions under
independent evaluation. These candidate translations supply no accepted refutation. A non-chain-free conjunction may
also try a length candidate before returning `unknown`.

A script may declare `RegLan` constants defined by positive conjunctive equalities. Acyclic definitions retain their
additional equations, and ground regex equalities and disequalities use checked language comparisons. The solver
validates language values alongside string values against the original assertions before printing `sat`. Cyclic or
undefined language values print `unknown`. A failed or incomplete ground comparison remains an atom for the other string
routes. Explicit `RegLan` declarations are refused under `--competition=single-query`.

A script with free `Bool` constants, `and`, `or`, `not`, `ite`, `=>`, `xor`, Boolean `=` or `distinct` over string
equations and memberships, or string disequations, is answered by a Boolean layer over the same kernels. The owned SAT
engine searches the script's propositional skeleton, the kernels check each assignment's string literals, and each
refuted assignment is blocked by a clause. A disequation of a variable and a word is checked as a negative membership;
any other disequation is judged by the original check. It prints `sat` only after every original assertion evaluates
true under the kernels' words and the assignment's Boolean values. It prints `unsat` only when independent checks bind
the initial clauses and each theory query to the assertions, every blocking clause is the one a checker-accepted closure
justifies, and the SAT engine's refutation passes reverse unit propagation from the skeleton's clauses and those
blocking clauses, in every build. An assignment the kernels do not refute, or more than 4,096 assignments, prints
`unknown` with reason `incomplete`; a stop prints `unknown` with the stop's reason.

Positive word equations can pin variables through aliases and empty concatenation operands. A checked contradiction
between a pin and a signed membership can print `unsat`. The clause retains every query equation and every fixing
premise; pins obtained through cancellation do not justify an answer.

An extended skeleton answers a script the Boolean layer's skeleton does not read. It takes `Int` constants, string
lengths, and linear integer atoms. It also takes `str.substr`, `str.at`, `str.indexof`, `str.replace`, `str.to_int`, and
`str.from_int`, and `str.contains`, `str.prefixof`, and `str.suffixof` of a word. Each extended term stands for a fresh
variable, and its reduction joins the skeleton as clauses. Each assignment's lengths and integers are solved first, then
words of those lengths. When no lengths tried give words, the first clash's equations and the length conditions that
place it join the skeleton as a clause, so later assignments avoid that clash at any lengths. It prints `sat` only after
every original assertion evaluates true on the words, the integers, and the assignment's Boolean values. It prints
`unsat` when an independent checker binds the original assertions and fresh definitions, checks every initial clause
against its eager reduction schema, and accepts the terminal refutation by reverse unit propagation. An integer or
length conflict's clause joins that refutation only when an independent check refutes the lengths and integers of its
negated literals. The lazy reductions of `str.indexof`, `str.replace`, `str.to_int` and `str.from_int` join it only when
that checker re-derives each whole group. A string fold can also support a closure when its registered definition
independently evaluates to the claimed word under positive fixing equations. Every query position must match its checked
literal meaning or a checked fold, and every fixing premise must remain in the clause. Integer-valued folds do not
justify string closures. Unsupported reductions, unbound closure clauses, alignment conflicts, and conflicts that check
does not refute keep a refutation `unknown` with reason `incomplete`. More than 4,096 assignments also prints `unknown`
with reason `incomplete`. A declaration whose quoted name spells a numeral, `true` or `false` is outside the strings
route, so its script never answers through it.

A script whose start-mode `set-logic` names `QF_LRA`, `QF_RDL`, `QF_LIA`, `QF_IDL`, `LRA` or `LIA` is answered on the
same route by the arithmetic lanes, with the same status-only commands, refusals, statistics and `reset`, in every
build, except that `push`, `pop`, `get-model` and `get-value` are served. The certify build also answers
`get-unsat-core` when cores are enabled: after an `unsat` the certifier checked, and before any further command, it
prints in source order the live named assertions a checked replay of the live script still refutes, or every live name
when no smaller list replays checked; an assertion a `pop` closed is never named, and any other request receives an
error. `QF_LRA` and `QF_RDL` go to the Real lane and `QF_LIA` and `QF_IDL` to the integer lane. `LRA` and `LIA` use the
matching quantifier-free lane for ground checks. Quantified linear assertions and reached definitions use a bounded
instance loop. In both builds, `unsat` requires checked substitution, fresh typed witnesses, and an independently bound
LIA or LRA refutation at Lemma level. The instance loop never establishes `sat`; a remaining quantified obligation
prints `unknown` with reason `incomplete`. The instance loop leaves integer division and modulo unsupported. Popping its
scope allows subsequent ground checks to answer again. `NIA` and `NRA` admit existential checks through their nonlinear
ground lanes. When their live assertions and reached definitions are quantifier-free, checks use the matching `QF_NIA`
or `QF_NRA` lane, including its source-bound refutations. Live quantified assertions retain the bounded instance-loop
behavior. Certify builds admit selected UF combinations through equality abstraction.

`UFLIA`, `UFLRA` and `UFIDL` admit typed quantifiers, nullary uninterpreted sorts and uninterpreted function signatures.
These logics use the same command validation and assertion scopes. An undecided check answers `unknown`. Pattern
annotations retain typed terms in their binder scopes; the bounded loop selects instances independently of those hints.
Quantified refutations publish `unsat` only after checked instantiation, source-sort-preserving purification, derived
congruence and a bound Lemma arithmetic refutation in both builds. Remaining quantified obligations answer `unknown`.
Ground numeric and Boolean UF checks use the UF lane's original-model evaluator and checked refutations in both builds.
Their models retain function definitions and support `get-value` of constants; a subsequent command invalidates model
access. Ground user-sort checks may remain unknown. The certify build serves original-only named cores after checked
replay. Boolean function arguments, mixed Int/Real signatures, arrays, datatypes and integer division remain outside
this lane.

In `LIA`, `LRA`, `NIA`, `NRA`, and numeric constant-only `UFLIA`, `UFLRA`, and `UFIDL` checks, positive existential
binders may establish `sat`. A negated universal has existential polarity. The route replaces binders with fresh witness
constants, solves the ground candidate, then substitutes explicit values into every original assertion and binder body.
An independent source reader resolves the original tokens, including local names, definitions, and literal kinds. The
exact evaluator must accept every substituted assertion and witness body. Universal obligations, mixed alternation,
missing witnesses, and unsupported exact values remain `unknown`. Rational and Boolean witnesses are supported;
algebraic witness text currently remains `unknown`. `get-model` exposes declared constants only. Ground candidate UNSAT
adds no quantified UNSAT authority.

`push n` opens n assertion levels and `pop n` closes the last n with every declaration, definition and assertion read on
them; a `pop` past the open levels, or without a numeral, receives an error naming the logic and closes none. Each
`check-sat` decides the live script: the live assertions and the live declarations and definitions they reach, through
the symbol a definition declares or a `:named` label inside its body. A symbol whose declaration was popped is
undeclared, so a check that names it prints `unknown`, and the name may be declared again. The route prints `sat` only
after the exact evaluation of every live original assertion on the lane's model is true; a model the evaluation refuses,
or a defect of the lane, gives an internal-error response and no status, and the next `check-sat` decides again. In the
certify build it prints `unsat` only when the certifier has checked every theory conflict (its Farkas combination and
structural check) down to the refutation; in the default build `unsat` is the solver's refutation, without a
certificate, for ground checks in the pure arithmetic logics. Quantified arithmetic and the three quantified UF
arithmetic logics always use the checked path. A form the lane does not admit (a nonlinear product, a sum in a
difference logic, or a declared sort or uninterpreted function in a pure arithmetic logic), a bound of the lane, the
timeout or cancellation prints `unknown`, and `(get-info :reason-unknown)` names `incomplete` or the stop. After a
`sat`, and before any further declaration, definition, assertion, `push`, `pop` or `check-sat`, `get-model` prints one
`(define-fun |name| () Sort value)` for each constant of the evaluated model, with exactly the value the evaluation
judged: an Int as a numeral or `(- n)`, a Real as `n.0`, `(/ n.0 d.0)` or either under `(- …)`, never a float, and a
Bool as `true` or `false`. A declared constant no live assertion reaches is not in that model and is not printed.
`get-value` prints the value of each requested constant of the model; any other term, or a constant outside the model,
receives an error naming the logic. Without `:produce-models true` both receive an error naming the option; after
`unsat` or `unknown`, or once the `sat` no longer stands, both receive an error that no SAT model is current. On the
Model Validation track the scrambled benchmark's `get-model` prints that model. With `--proofs`, `set-logic` refuses
these logics. `QF_LIRA` and `QF_NIRA` use the Real-relaxation subset described above.

A script whose start-mode `set-logic` names `QF_UFLRA`, `QF_UFLIA`, `QF_UFIDL`, `QF_AUFLIA` or `QF_ALIA` is answered on
the same route by refinement over the arithmetic lanes, in every build, with the arithmetic logics' commands, refusals,
statistics, `reset` and `--proofs` refusal: `push`, `pop`, `get-model` and `get-value` are served. `QF_UFIDL` first
tries finite-domain integer equalities, disequalities, and disjunctions of numeral equalities as a model candidate. A
failed attempt falls back to arithmetic refinement, and every candidate passes the same printed-model evaluation. After
a failed candidate, ground integer applications with numeral arguments, finite numeral-equality lists, singletons and
binary disequalities can enter the native refutation path. The independent binding checks preserve original occurrences
through purification and integer lowering. Both builds require the Full consumer's accepted empty clause and current
query receipt before this path publishes `unsat`; the existing refinement fallback retains its Lemma contract. Rejected
native evidence causes an internal error; stopped or incomplete checking supplies no native answer. `QF_UFLRA` goes to
the Real lane. The other four first try a Real relaxation when no integer-only operator and no array term occurs. The
route rounds its scalar candidate to integers and checks every abstract assertion again. A falsified candidate fixes one
fractional scalar to its nearest integer before another Real solve; a refuted fix is retried once at the scalar's other
integer neighbour, so each scalar takes at most two values. Before the check's first such retry, the integer lane gets
the round, bounded by the time the check has taken so far. Its satisfiable answer supplies the candidate; each later
round then goes to it first under the same bound, and the first round it misses returns the check to the relaxation. A
bounded refutation ends the relaxation and sends the same round to the admitted integer lane; the bounded refutation
publishes nothing. A refused or unfinished relaxation goes to the integer lane with the original abstraction, and the
check's later rounds stay there. Each `check-sat` reads the live script. Every function application, every select of a
number and every equality between arrays stands for a fresh constant, the lane decides that abstraction, and each
candidate that breaks congruence, read over write, read congruence along asserted array equalities, or extensionality
adds the instance it breaks before the lane decides again. The route prints `sat` only after every live assertion, read
as parsed, evaluates true on the printed model: each application through its printed table at its argument values, and
arrays compared by value. Each scalar congruence instance is requested as a record, and a checked kernel derives its
clauses. Array discovery retains composite clauses and records the elementary read-over-write, read-congruence,
array-equality orientation, and extensionality instances needed to reconstruct a conflict. The kernel derives both
implications between a reversed binary array equality and its canonical orientation. Nested-array conflicts project each
path edge at the endpoint pair's witness until the equalities have scalar values. Each projection uses existing
extensionality and read-congruence records. An unpublished array refutation triggers a fresh arithmetic replay over the
original assertions and clauses derived from those records. Only a checked replay can publish `unsat`. Before the lane
decides a round that can publish `unsat`, the route walks the printed abstraction against the term graph and re-derives
every lemma from its record. The lane binds each lemma to its lowered form beside the original assertions, never as one
of them. The integer lane partitions every backend assertion into an original root, a definition, or a record clause. It
compares the complete definition multiset and every lemma with their independent reconstruction, including claims
exposed only by lemmas. Before either the native path or refinement publishes `unsat`, an independent reader compares
the live parsed assertions with the refuted graph node by node, preserving operators, exact numerals, sorts, function
and array identities, ordered arguments, and assertion occurrences. A mismatch returns `unknown`. Named-core replays
require the same comparison against their selected live commands. The refinement fallback prints `unsat` only for a
refutation of such a round at the Lemma level, which checked arithmetic earns in both default and certify builds.
Bounded integer rounds and Real relaxations publish no refutation; a bounded refutation or an exhausted relaxation hands
the round to the admitted integer lane. An array refutation whose records cannot reconstruct a checked refutation,
insufficient evidence, a model the evaluation refuses, a publishing lane's `unknown` or defect, 256 rounds, or a round
that adds no instance ends that refinement attempt. Main `QF_UFLIA`, `QF_UFLRA`, and `QF_UFIDL` checks first allow
refinement at most N cooperative polls, where N is the term graph's node count, at least one. A configured timeout also
caps that attempt at half the remaining check time. An unfinished attempt may try combined equality and arithmetic
search for scalar numeric functions. Combined search and checked replay retain 2N³ polls, capped by one quarter of the
remaining check time when a timeout is configured. An unfinished combined attempt leaves the parent check available for
ordinary refinement. SAT retains the original model judgment. A combined refutation supplies congruence records for one
admitted, independently bound refinement round at Lemma in both builds. Inconclusive combined search or replay returns
to ordinary refinement with the remaining time. Competition Incremental `QF_UFLIA` and `QF_UFLRA` numeric combination
checks retain matching immutable arithmetic preparation across scopes. Every check rebuilds its current interfaces,
integer membership, Boolean roots, search and evidence. Source rebinding and model judgment remain mandatory. Stopped or
inconclusive combination checks discard retained preparation. Predicate combination retains fresh preparation.
Competition Incremental `QF_AUFLIA` and `QF_ALIA` status checks can propose the latest complete model and up to two
earlier models after reading the current script. Shared declaration signatures and function-row arities must match.
Removed declarations are discarded, and new declarations receive default values. The proposal is printed with current
sorts and judged against every live original assertion. An accepted earlier proposal becomes the latest proposal. If no
proposal passes, ordinary refinement resumes. These Incremental checks also retain immutable integer-lowering
preparation and theory requests whose typed source prefix still matches and whose terms remain reachable from current
assertions. Function-signature changes discard retained requests. Each check rebuilds its arithmetic roots, search and
evidence. A stopped refinement discards array requests; the arithmetic preparation applies its own invalidation.
Generated terms are remapped, and the kernel derives retained requests with fresh witness numbers. Discovery reuses the
compact search hints; only replay with kernel-derived clauses can publish a refutation. Current source binding and model
judgment remain mandatory. An invalid retained request or an inconclusive seeded search returns to cold refinement with
the remaining check budget. Other tracks retain their existing model selection. Combined search still excludes Boolean
function signatures, arrays, nested drivers and core checks. An undecided final attempt prints `unknown`, and
`(get-info :reason-unknown)` names `incomplete`; timeout or cancellation names the stop.

Ground linear checks with free-sort declarations can also use the existing datatype model reconstruction when the
arithmetic reader refuses them. Scalar free-sort signatures and zero-parameter aliases are supported; the printed
model must satisfy every original assertion. Constant values remain available, and popping the declarations restores
the ordinary arithmetic path. A failed trial retains the original refusal.

Shapes the evaluation does not judge exactly also print `unknown` with reason `incomplete`: a function returning an
array, an array whose element is `Bool` or `Real` or that nests deeper than `(Array Int (Array Int Int))`, an index other than
`Int`, an `Int` term under `QF_UFLRA` or a `Real` term under the other four, an array-valued `ite`, a qualified or
indexed operator such as a constant array, and a `:named` label or `define-fun` name that an earlier declaration,
definition or label already holds. A command the route does not read, such as `define-const`, receives an error naming
the command and the logic. After a `sat`, `get-model` prints every declared constant, an array as
`(store … ((as const (Array Int Int)) d) …)`, then every declared function as a total `ite` table over the parameters
`x!1`, `x!2`, … with a default value; `get-value` prints the value of each requested constant. On the Model Validation
track the scrambled benchmark's `get-model` prints that model.

Without core production, `ALIA` and `ANIA` use the `QF_ALIA` and `QF_ANIA` UF/array routes in both builds. Each check
retains all live assertions and the definitions they reach, including through other definitions or named terms. A
reachable `forall` or `exists` outside the nonlinear witness path below answers `unknown` before ground solving. Unused
definitions are omitted. `push`, `pop`, and `reset-assertions` determine the live commands; a popped quantified
assertion no longer prevents a ground check. Ground checks keep the same original-assertion model judge and checked
refutation evidence requirements. An independent read checks the projection against original live command occurrences
before solving. Only unreachable definitions and global label carriers with an unshadowed literal `true` disjunct may be
omitted. Every retained root is independently bound to its original parsed assertion before an `unsat` answer is
published.

`UFNIA`, `AUFNIRA`, `UFDTNIA`, and `UFNRA` use the same independently checked ground projection. `UFNIA` and `AUFNIRA`
read the existing integer UF/array fragment; `UFNRA` reads the real fragment. `UFDTNIA` reads the existing integer
datatype fragment. Unused functions with Boolean arguments and built-in Boolean or numeric signatures are omitted only
after the independent binding reader verifies their signatures and proves that no retained assertion or definition
references them. Mixed integer/real expressions outside those readers answer `unknown`. Unsupported sort declarations
are retained until the check, which answers `unknown`; popping their scope restores earlier ground checks.

In both builds, ground nonlinear checks without unsat-core production first try a bounded combined search for Boolean
function results with numeric arguments. Numeric argument equalities participate in congruence, and predicate truth
participates in the Boolean equality graph. Printed function tables must satisfy every original parsed assertion before
this proposal publishes `sat`. A stopped search, unsupported arithmetic, refutation, or rejected model preserves the
ordinary path. Boolean arguments retain their existing encoding path.

This proposal supports integer `div` and `mod` with nonzero constant divisors. Quotients follow Euclidean division;
remainders stay nonnegative and smaller than the divisor's absolute value. Zero and symbolic divisors retain the
ordinary path.

Nonlinear UF/array checks then try exact substitutions from unconditional affine equalities. Fixed integer, real and
Boolean constants simplify function arguments and literal guards; chained equalities propagate until stable. Known
function results at constant arguments also simplify arithmetic and guards. Their point constraints retain consistent
function values in the proposed model. This trial uses a source-sized work allowance and the existing arithmetic bit
limit. Fixed constants return to the proposed model before the original parsed commands judge it. A stopped or
inconclusive trial, a rejected model, or a trial refutation falls through without publishing an answer. Only a judged
model supplies `sat`.

The integer nonlinear UF/array route then tries coefficient reduction beneath integer `mod` with a positive literal
modulus, including the ground projections above and matching SingleQuery ground lanes. The trial refinement receives at
most 20 seconds, capped by one quarter of the remaining check time when a timeout is configured. A candidate must pass
the model judge against the original parsed commands. An unchanged trial, a rejected model, `unknown`, or a trial
refutation falls through to the existing refinement; the trial publishes only `sat`.

`QF_UFNIA`, `QF_UFNRA`, `QF_ANIA`, and `QF_AUFNIA` use the same UF/array route. An inconclusive linear round tries the
existing nonlinear arithmetic model search over the complete abstraction, including its refinement lemmas. Integer
logics use `QF_NIA`; `QF_UFNRA` uses `QF_NRA`. Products are evaluated exactly by the original printed-model judge, with
functions read through their tables and arrays compared by value. Integer nonlinear refutations can publish `unsat`
when an independent interval proof refutes the exact admitted abstraction text and satisfies the requested evidence
level. Refused admission, a missing interval proof, or a stopped check leaves that refutation `unknown`; Real nonlinear
refutations also remain `unknown`. A linear round can still publish an existing checked refutation. The same scoped
aliases, assertions, model commands, and model invalidation apply. Unsupported shapes and algebraic values the UF/array
judge cannot read exactly return `unknown`.

`ANIA`, `UFNIA`, `AUFNIRA`, and `UFNRA` also try witnesses in both builds, including Incremental checks without core
production. The negated `forall` must be asserted directly as `(assert (not (forall (...) body)))`; a nested or
annotated term does not enter this path. Fresh constants supply the bound variables to a ground UF/array check. The
original assertions must pass the printed-model judge with explicit witness values bound by `let`. The judge preserves
definition and local scopes. Witness values must have the declared Boolean, integer, or real sort. Public models and
constant values omit the fresh constants. A remaining quantifier, an unsupported binder, a rejected model, or a ground
refutation supplies no SAT answer. This path publishes no UNSAT answer.

In certify builds, `UFNIA` and `UFNRA` also try the checked equality abstraction when a live quantifier remains and the
witness path supplies no SAT answer. Each check replays the original live command levels into a fresh equality driver.
Only a checked refutation publishes `unsat`; an inconclusive, refused or stopped abstraction answers `unknown`. After
`unsat`, model and value requests require a new SAT check. Default builds do not enter this fallback.

The UFLA route accepts `define-sort` aliases with zero or more sort parameters. An alias can name another alias or an
admitted array sort. Constant declarations, function signatures, and definition parameters and results use the expanded
sort; models and values print that expanded sort. Aliases follow `push` and `pop` scopes. A live name cannot be
redefined; after its scope is popped, the name can be reused. An unknown sort, malformed definition, or incorrect alias
arity is refused without installing the definition. A rejected definition preserves the current model. The competition
track profiles retain their zero-parameter alias restriction. The route accepts a zero-arity `declare-sort` while the
sort remains unused. The first use in a declaration, definition or alias returns `unknown` with the declared sort
reason. Declared sorts and aliases share a scoped sort namespace; term symbols occupy a separate namespace. Malformed
declarations, nonzero arities and repeated sort names are refused without changing the current model.

`QF_NIA` and `QF_NRA` use the arithmetic script route with the same scoped declarations, definitions, assertions,
`push`, `pop`, and model commands. On `QF_NIA`, the first check of a script that has opened no level enters a
time-shared candidate search. Before the bit-vector probes, a separable polynomial equality over three integer constants
can use finite value tables with up to 1,024 samples per constant. Every proposed model must satisfy all original
assertions; overflow or exhausted work can leave this attempt inconclusive. Its bit-vector part seeks a model whose
variables fit 4, then 8 signed bits, then 16 in
the time those two leave. After an unsuccessful 4-bit attempt, a source with at most 64 symbols and no `div` or `mod`
also gets one 16-bit model attempt of at most six seconds before the 8-bit attempt, within the same time share.
The encoding keeps every operation exact and permits numerals of at most 64 signed bits, for at most 45 seconds
(`SEARCH_TIME`), or half the check's remaining time; a memory stop or cancellation of the
check also stops a width's search. It prints `sat` only when the original assertions all evaluate true on the decoded
model; a search that finds none answers nothing, and the check continues as follows. An interval proof bound to the
parsed assertions can also establish `unsat` before model search. Its replay verifies any polynomial identity used to
combine nonnegative comparisons or reduce terms under established polynomial equalities.
Replay also checks any univariate sign inferred over established finite bounds,
including endpoint strictness. Each check solves a linear
abstraction that shares one fresh constant per distinct nonlinear term. Incremental status checks on `QF_NIA` may retain
the first abstraction's lowering and backend preparation. Every check rebuilds current roots, independently binds the
current source, and evaluates the current nonlinear assertions before publishing a model. Later refinement rounds use
fresh preparation. Single Query and Model Validation retain their existing nonlinear search. During early Real model
search, optional rational substitution gets a 100 millisecond child deadline within the shared budget. Algebraic
construction can still try if substitution finds no model. On `QF_NRA` the abstraction
prints each constant composite term as its value. The route prints `sat` only when the original assertions all evaluate
true with exact products and divisions on the resulting model. At a zero divisor, nonlinear arithmetic chooses total
interpretations for division and modulus from the candidate, sharing a value for equal numerator values. Inactive
conditional branches impose no preference on these unspecified values. Models print binary builtin definitions for the
chosen interpretations; nonzero divisors retain their intrinsic arithmetic meaning. The UF and array route preserves
these interpretations through reconstruction and independently evaluates the original assertions on the printed model. A
spurious candidate adds refinement lemmas at its model point and searches again. Integer refinement stops after
`REFINEMENT_ROUNDS` more searches. Real refinement preserves the original-model searches after that initial prefix; if
they find no model, checked refinement continues up to `CHECKED_REFINEMENT_ROUNDS`. When the initial rounds end on
`QF_NRA`, or a later abstraction is incomplete after an earlier spurious model, a model search starts from that model
and assigns the symbols in the order the assertions first mention them, each Real one at a sample point of a cell cut by
the real roots of the atom polynomials. When that search cannot run past its symbol cap or finds no point, a local
search starts from the last spurious model and moves one symbol at a time into a cell where a false comparison holds,
keeping the move that leaves the fewest conjuncts false. When neither finds a point and a conjunct is an equality in one
symbol of degree two or more, each real root of it is tried as that symbol's value: the searches propose the other
symbols against a rational stand-in, and the root is kept only when every original assertion evaluates true with the
root itself, each comparison decided by the exact sign of a polynomial at the root. A pinned proposal also treats
conjuncts over that symbol alone as true; the exact guard re-decides them at the root. When one root does not suffice, a
bounded search tries combinations for at most eight algebraic coordinates, including coordinates defined linearly from
the nonlinear roots. If the first orientation finds no point, it can try other existing orientations within the same
work allowance; each coordinate is selected at most once. When all those attempts fail, a parameter grid can try more
free-coordinate values within 100 milliseconds and 100,000 work units, capped by the remaining shared budget. Its root
reconstruction and original-assertion checks share those limits. The grid can retain a defining equality that is linear
in a free parameter, completing that parameter from sampled coordinates before reconstructing the roots. Each later
coordinate comes from eliminating the earlier roots from its equality. Reconstruction can combine a mutually dependent
pair of linear coordinate definitions before eliminating the earlier roots. Exact rational multiples of pure quadratic
roots can share an elimination variable. Every original assertion is decided again at the selected combination.
A sign uses exact rational interval bounds; exact zero
uses a resultant identity and a proven bound excluding nonzero roots. An unresolved sign or a cap refuses the proposal.
Each algebraic model value prints independently as `(root-of-with-interval (coeffs c0 ... cn) a b)` with integer
coefficients by ascending degree and integer bounds, divided by a power of two `(/ ... d)` when the root's integer
bounds must be scaled to isolate it. Every search prints `sat` only when every original assertion evaluates true on the
point it finds. The first abstraction's refutation prints `unsat` on both logics, because every model of the originals
extends to the abstraction. Both builds publish it only after a binding check maps each original node to its abstract
image; on `QF_NRA` that check reads the preparation the refutation was lowered from and binds each constant composite to
a numeral of the same exact value. On `QF_NRA`, a refinement refutation publishes `unsat` only after independent schema
checking binds every added lemma to the same captured query and preparation, and a Lemma-level linear contradiction
passes in both builds. Supported claims cover binary Real products and nonzero-fixed Real division. Integer refinement
refutations still yield `unknown`. A refused binding, a spent refinement, an unavailable exact evaluation, or a later
incomplete abstraction whose original-model search finds no point prints `unknown` and leaves no current model unless
the continuation below finds a judged model. These logics never publish an unsat core. Synthetic constants are absent
from the public model. The CLI arithmetic tests cover both nonlinear logics and scoped model publication. Integer
candidate search permits `ABSTRACTION_BRANCHES` splits in its primary attempt. After positive branch exhaustion, the
default build tries a separate bounded integer model search. Only a point satisfying every original assertion produces
`sat`; an unsuccessful attempt retains the original `unknown` cause. Certify builds leave that exhausted attempt
inconclusive.

Under `--competition=single-query` and `--competition=model-validation`, an otherwise inconclusive `QF_NIA` check
continues bounded model search if it is the first check and no assertion level was ever opened. It retries 4 and 8
signed bits with 60 and 120 seconds, then tries 16, 20, 24 and 32 bits with 180, 240, 300 and 120 seconds. A final
64-bit attempt uses the remaining check time, or runs until stopped when no timeout is configured. Each allocation
includes encoding and is capped by the check's remaining timeout. Memory pressure and cancellation stop the
continuation. Every candidate still passes the independent evaluation of the original assertions; a bounded refutation
never answers `unsat`. Incremental retains its existing first-check 45-second search without continuation. Other
profiles and later checks retain their existing search policy.

The bounded integer candidate search admits Euclidean `div` and `mod`. For a nonzero divisor, it requires `n = d*q + r`
and `0 <= r < |d|`. At zero, division and modulus receive independent total interpretations, each shared by equal
numerator values. Before trying bit-vector widths, a div/mod query gives the existing integer abstraction up to
`DIVISION_PROBE_TIME`, bounded by half the search share, to find a model. Only an independently evaluated SAT candidate
is kept; a probe timeout stays local, and a miss continues the width search with the unused share. These interpretations
pass through the existing original-model evaluation, UF reconstruction, and printed-model judge before `sat` is
published. A bounded search that finds no model leaves the existing abstraction and checked refutation path in control.

Every solver-bearing CLI mode constructs its Session, reads input, runs checks, and emits artifacts on one named
`smt-solver` worker thread. The worker reserves at least 256 MiB of stack. On Linux, a larger finite soft `RLIMIT_STACK`
sets the worker's stack size; an unlimited soft limit retains the minimum. Explicit sizing takes precedence over
`RUST_MIN_STACK`. Help and version requests run on the main thread. If stack-limit inspection or worker creation fails,
the process exits unsuccessfully without a logical status. Competition mode keeps that failure silent. Native library
callers continue using their calling thread.

On Linux with glibc, the CLI requests one malloc arena before starting a single solver worker. The CLI preserves the
operator's allocator configuration whenever `MALLOC_ARENA_MAX` or `GLIBC_TUNABLES` is set, including an empty value.
Capture mode and native library callers retain their allocator configuration. An unsuccessful allocator request does not
prevent startup.

The CLI reads bytes into a located command reader, so a command may cross input chunks or UTF-8 boundaries. It applies
QF_UF or explicitly selected QF_AX or QF_BV declarations, definitions, assertions, scopes, and resets in order. Selected
`set-info` accepts unused attributes with or without a value, including nested values. Recognized attributes retain
their validation. Metadata, including `:status`, does not determine a result. Each `check-sat` or `check-sat-assuming`
uses the native session check and writes one complete `sat`, `unsat`, or `unknown` line as soon as the check completes.
The CLI buffers competition responses before publishing them and flushes each status line while stdin remains open.
`check-sat-assuming` accepts declared or defined nullary Boolean symbols and their direct negations, with repeated or
opposing entries; a compound source assumption is rejected. With default `:print-success` false, successful input-state
commands and `exit` produce no acknowledgment. Turning it on emits `success` for the enabling command itself and later
successful commands; turning it off suppresses its own acknowledgment. On stdin, `exit` terminates without waiting for
EOF. A one-check benchmark therefore yields one status token on stdout.

Well-formed nested assertions and definitions have no fixed source-depth cutoff. Invalid nested forms retain located
errors and leave the prior session state available. Definition expansion and checks still obey their work and stop
limits.

For QF_UF, the runner introduces a zero-arity sort alias with `(define-sort A () U)` after declaring the target sort
`U`. An alias can also name `Bool` or an existing alias. The runner uses the alias in constant and function
declarations, function parameter and result sorts, and assertions through those symbols. The alias denotes the target
sort; models and captured signatures retain the target's canonical identity and name. Proof-enabled checks also accept
alias spellings in function definitions. Sort names and function names occupy separate namespaces. A visible sort name
cannot be redeclared or shadowed, including inside a pushed scope. `pop` removes aliases introduced in the popped scopes
and permits reuse of those names without retiring a surviving target. `reset-assertions` and `reset` remove all aliases.
Nonzero sort parameters, malformed aliases, unknown targets, and sort-name collisions fail with located errors before
changing session state or invalidating the prior result. Native routes do not implement `:global-declarations true`;
their aliases follow the supported local declaration scope policy. Selecting a native logic after requesting global mode
is refused, and later checks answer `unknown` with reason `incomplete`.

The runner can set `:global-declarations` and `:produce-models` only in start mode. Script routes support both values of
`:global-declarations`; its default is false, restored by full `reset`. It may set solver-specific `:timeout` before any
check: zero means no limit, and a positive millisecond value limits each subsequent check. Declarations, definitions,
assertions, their replay after `pop` or `reset-assertions`, and `get-model` and `get-value` requests never consult it,
so a short timeout cannot fail them. It can read back all selected options. `get-info :name` and `:version` identify the
solver, while `:reason-unknown` is available only after a current `unknown` check. It reports `timeout`, `cancelled`,
`memout`, or `resourceout` for stops, `incomplete` for unfinished reasoning, and `certificate-rejected` for a
certificate or original BV model veto. The veto signals a solver soundness defect and exposes no model, core, or proof.
Array refusals or unfinished array checks report `array-reduction-incomplete`; a false original after lifting reports
`internal-error`. `:all-statistics` is available while current check statistics exist, which an array internal fault
retires. It returns that check's phase times in seconds and, when the default engine runs, its size and search counters
as one attribute list. `reset-assertions` keeps option settings, and full `reset` restores their defaults. `--proofs`
remains the startup proof choice after reset; it never enables `get-proof` output.

For a single-check validation run, the runner can pass `--proofs --proof-output=PATH` to a proofs-enabled build. It
creates an empty regular proof file at `PATH` before launch. On an exportable `unsat`, the CLI writes a flat Alethe
certificate from its retained source, learned, theory, and terminal proof graph, flushes it, then emits `unsat`. The
certificate shares repeated compound terms through global Alethe `:named` references while preserving source assertion
orientation. Export size follows the term DAG and the proof's literal and identifier bytes, within the existing command
and artifact byte caps. The runner checks that file against the exact original input with an independent Alethe checker
after the solver exits. The export currently covers a bounded Boolean and equality fragment; unsupported derivations
fail with a diagnostic, no logical status, unsuccessful exit, and an empty proof file. Under `--competition`, an
unwinding export panic also ends the run without a logical status and leaves the predeclared destination present and
empty. A missing, nonempty, symlink, or nonregular destination also fails without an `unsat` response. A second check in
this mode produces a protocol error and unsuccessful exit. Outside competition mode, later model and value requests
still use the first check's committed result. `sat` and `unknown` have no proof artifact. `--proof-output` does not
enable SMT-LIB `get-proof`.

For QF_UF model queries, the runner sets `:produce-models true` before leaving start mode; the option is false by
default, `get-option :produce-models` reports its current value, and a full `reset` restores false. After a current
`sat`, `get-model` returns one total `define-fun` for each live user declaration, including unused constants and
functions. Before the default QF_UF check publishes `sat`, the session reconstructs and completes the candidate over the
captured live signature. The Answer Certifier independently evaluates the exact original assertions and temporary
assumptions. The committed result owns the prebuilt total model. The CLI buffers the complete `get-model` text before
writing its response. A model rendering failure emits one protocol error without a model prefix; the committed SAT
result remains available for a later valid model request. This buffering covers semantic rendering failures; an
operating-system write failure can interrupt stdout. `get-value` returns pairs in request order. Values of uninterpreted
sorts use qualified abstract values such as `(as @m1_7_1_0 |U|)`. The runner can use a returned value in a later
`get-value` on the same result, including inside a new function application; an assertion or assumption cannot use it.

For named unsat cores, the runner selects the certify artifact; other builds refuse the core option and command. The
runner sets `(set-option :produce-unsat-cores true)` in start mode and names assertions at their root with
`(! term :named n)`; unnamed assertions stay as background in every re-solve and never appear in a core. The option is
false by default and `get-option` reports it. Setting it after start mode fails with a protocol error and leaves the
option unchanged; for QF_UF and QF_AX, `reset-assertions` keeps it, and full `reset` restores false. For QF_UF and
QF_AX, after an assumption-free `check-sat` answers `unsat`, `get-unsat-core` shrinks a core, spending on each probe at
most eight times the first core's conflicts, and re-solves it through the checked route in a fresh session built from
the live declarations, definitions, and assertions; a QF_AX re-solve takes the array route, and a QF_DT or QF_UFDT core
is shrunk and re-solved on the datatype route from the forms it read. It writes the names in source order, or the full
list of live names when only that list re-solves `unsat`, as one list that quotes names other than simple symbols. Only
assertions live at the check appear, so names popped before the check never do. A QF_BV, QF_UFBV, QF_ABV or QF_AUFBV
request shrinks and re-solves through the bit-vector route as on the track, and writes the full list of live names where
the track does; without a timeout its probes have no time limit. The request writes a protocol error and no names before
any check, after `sat` or `unknown`, after `check-sat-assuming`, after any assertion, declaration, definition, `push`,
`pop`, or reset since the check, when the option is false, or when the route has no checked full-list fallback and
neither list re-solves `unsat`. Repeating the request while the check stays current writes the same core, unless a
timeout ended the shrinking. `get-unsat-assumptions` stays a separate command and answers `unsupported`. Outside the
Unsat Core track, `:timeout` bounds the core request as one budget. Shrinking generally gets half; bit-vector hints with
live functions of positive arity may use three quarters before checked replay, as on the track. Without a timeout, eight
times the first core's conflicts bound the whole shrink pass. Under bare `--competition`, a refused request writes
`(error "command failed")` and ends the run.

QF_UFIDL graph discovery retries with a larger bounded work allowance when its first search finds no seed. A seed
contains original assertion positions and must pass the existing fresh Full check before becoming refutation support.
QF_UFIDL core checks require native Full evidence. Ordinary checks can use the existing Lemma fallback. The certify
artifact serves a core only after a current native Full refutation. Core mode also admits arithmetic inequalities to
that producer; ordinary checks retain the finite-domain native admission and the Lemma fallback. Deletion shrinking uses
the track's remaining time share and re-solves each selection through the same Full producer. Non-final probes share the
arithmetic core policy's bound relative to the accepted check's elapsed time. The final Full recheck retains the
remaining request budget. Names bind to live original assertion occurrences, preserving quoted labels, duplicate
formulas and referenced nested binding owners. Ambiguous ownership refuses the request. Reduced, whole-list and empty
selections each require a fresh Full refutation of exactly the selected original assertions and unnamed background. A
stopped or unsuccessful replay releases no names. Mutation attempts and new checks invalidate the receipt, including
refused checks and zero-level stack operations.

For QF_UFLIA, QF_UFLRA and QF_AUFLIA, the certify artifact enables named cores through the same start-mode option in
plain streams, bare competition mode, and the Unsat Core track. The current check requires the existing admitted
refinement route's Lemma evidence. Deletion shrinking rebuilds each selected original script, including declarations,
definitions, and unnamed background, and re-derives refinement lemmas in an isolated checked solve. Reduced, whole-list,
and empty cores require a successful fresh checked refutation before publication. SAT, incomplete, stopped, or rejected
replays release no core. Names retain their source order, quoting, occurrence ownership, and referenced binding owners;
ambiguous ownership refuses the request. Mutation attempts and new checks invalidate core authority. QF_ALIA does not
serve named cores.

For QF_LRA, QF_RDL, QF_LIA, QF_IDL, LRA and LIA, the option set before `set-logic` enables named cores in plain streams,
bare `--competition`, and the Unsat Core track. The current `unsat` check must carry the arithmetic lane's checked
refutation. A reduced core is re-solved through the same checked arithmetic route from the original declarations,
definitions and selected assertions, with all unnamed assertions kept. It writes only top-level assertion names, in
source order and with their original quoting. A referenced named binding keeps its owning top-level assertion; ambiguous
names or binding scopes, including names inside definitions, keep the full captured name list. If the final fresh check
is stopped or fails, the request returns that full list, backed by the current initial checked refutation. Before a
check, after `sat` or `unknown`, after an assertion, declaration or definition, or after `reset`, the request has no
current core and writes a protocol error without names. The core option and start-mode rules remain the same. Each seed
or deletion probe receives at most the larger of 100 milliseconds and twice the initial checked run's elapsed time. In
the four quantifier-free arithmetic logics, the request allowance is twice that probe allowance per removable name, with
at least one name's allowance. A smaller caller deadline takes precedence. Shrinking receives half the remaining request
allowance; the final fresh check receives the rest, with the same cancellation and process memory signal as the check.
Syntax size does not select an unlimited replay path. Scheduling delays can retain extra names.

A malformed command emits a located `(error "...")` response on stdout and leaves its prior semantic state available for
later commands. Under `--competition` the first ordinary command or check error ends the run, so no later command
executes and no later status is emitted. Competition protocol errors use `(error "command failed")` without echoing
source names or diagnostic text. The CLI catches unwinding panics during elaboration, admitted checks, model and value
requests, unsupported core and proof requests, and proof export. An elaboration or artifact-request panic ends the run
silently without a status or partial response for that command. A check panic commits exactly one `unknown` through the
session finalizer, with `:reason-unknown incomplete`, and flushes that status before recovery. Recovery replaces derived
capture, lowering, model-access, and retained search caches, then validates a fresh capture from exact live originals.
The original declarations, definitions, assertion occurrences, scopes, options, and generation remain available;
temporary check assumptions do not become assertions. The next command executes only after recovery succeeds. A recovery
error or panic ends the run unsuccessfully without further answers, even if a later command requests `reset`. A
proof-export panic clears the already opened destination to zero length without deleting the file, and ends the run
without publishing `unsat`. The panic hook emits no response. An incomplete form at EOF emits an error; its source
location remains available outside competition mode. Model queries fail with a protocol error when model production is
disabled or no current SAT result exists; `:all-statistics` fails the same way before any check, after an array internal
fault, and after a mutation, scope change, or reset. Changing `:produce-models` after start mode fails without changing
the option; a new check response, mutation, scope retirement, or reset invalidates earlier abstract values. A check
rejected before responding preserves the prior result and its model and values. Other unsupported result, option, and
information requests emit `unsupported`; they do not produce a logical status. A check rejected by the native session
emits a protocol error instead of `unknown`. A QF_UF SAT reconstruction, completion, original-evaluation, or backend
artifact defect emits an internal-error response, publishes no logical status or artifact, and discards suspect retained
search state. The next check rebuilds from live inputs. If that first cold check encounters another internal fault, it
reports that fault's phase and latches the session unusable. Later checks emit `(error "session unusable; use (reset)")`
without search. Full `(reset)` clears the latch; `reset-assertions` and `pop` do not. Stops and input errors never latch
the session. A certificate veto also discards retained search state before the next cold check. With `--proofs`, `unsat`
is emitted only after independent checking of the retained terminal against the used original assertions and discharged
assumptions. The process exits unsuccessfully if any command or check failed.

Model completeness and original-input satisfaction run through [CLI model tests](../../tests/cli_model.rs), including
`cli_get_model_emits_one_complete_total_user_model` with wholly unused declarations. Private Session tests exercise
`model_render_fault_preserves_committed_handle_and_retry` and
`missing_altered_or_inconsistent_reconstruction_never_publishes_sat_and_next_check_recovers`. The
[CLI response test](../../src/main.rs) `cli_model_error_has_no_model_prefix_and_later_valid_request_uses_current_sat`
exercises the protocol error and complete retry response.

[CLI outcome tests](../../src/main.rs) exercise `cli_unknown_causes_and_internal_errors_have_distinct_responses` through
the status and reason response adapters. Paired private [Session tests](../../src/session.rs) inject the veto through
the single finalizer and exercise `failed_rebuild_latches_unusable_session_until_full_reset` and
`stops_and_input_errors_do_not_latch_failed_rebuild`. The veto test includes a retained proof backend and late
cancellation. These private injections complement the public certificate producer faults.

[Certify CLI tests](../../tests/cli_certify.rs) run six one-shot producer faults through the real binary with the
explicit `certify,test-panic-injection` test build. `public_certificate_faults_report_exact_cause_and_recover` checks
exact rejection and recovery in normal and bare competition streams. `veto_exposes_no_model_value_core_or_proof` checks
artifact denial. `veto_recovers_across_scopes_assumptions_and_reset` and
`competition_incremental_veto_preserves_profile_and_recovery` check reuse and profile behavior.
`public_cli_encodings_are_accepted_without_faults` checks accepted encoding and symmetry paths.
`certificate_fault_environment_is_inert_without_both_features` verifies ordinary artifacts ignore the injection
variable. `original_proof_runtime_ignores_certificate_faults` checks independent original proof mode.

[Competition CLI tests](../../tests/cli_competition.rs) exercise
`competition_stats_is_silent_and_explicit_statistics_remain_available`,
`competition_reachable_errors_have_no_status_tokens_and_stop_answers`, and
`competition_file_error_does_not_echo_token_bearing_source_path`.
`competition_elaboration_panic_terminates_silently_without_status_or_artifact` runs in release subprocesses with the
`test-panic-injection` feature. `competition_elaboration_panic_leaves_predeclared_proof_empty` checks the proof file.
`default_build_ignores_panic_injection_environment` exercises ordinary builds.
[Competition output tests](../../src/competition_output.rs) exercise
`competition_output_discards_uncommitted_response_on_panic`, `competition_error_text_cannot_echo_status_tokens`, and
`status_transaction_publishes_one_complete_line_and_flush`. The existing
`stats_flag_echoes_each_check_on_stderr_and_leaves_stdout_alone` fixture preserves developer statistics behavior.

The `cli-competition-panic-matrix` release subprocess suite extends the dedicated disabled `test-panic-injection`
feature with one-shot comma-separated sites, including `check-before-answer` before an engine answer exists.
`competition_panic_injection_matrix_terminates_artifact_requests` covers elaboration, model, unsupported core and proof
requests, and both ordinary and abstract-value readback value requests.
`competition_check_panic_rebuild_matches_exact_original_fresh_run` compares recovery with fresh runs through
definitions, assertion occurrences, nested scopes, repeated or opposing assumptions, model evaluation, and
`reset-assertions`. Both check sites run through the recovery, failed-rebuild, artifact-after-unknown,
proof-destination, and developer-diagnostic fixtures. `competition_check_panic_failed_rebuild_stops_all_later_answers`
verifies termination after recovery panics. `competition_check_panic_unknown_exposes_no_model_core_value_or_proof`
verifies artifact requests after `unknown`. `competition_proof_export_panic_clears_partial_destination_without_deleting`
checks the proof-export, check, and failed recovery paths against a predeclared proof file.
`developer_check_panic_keeps_default_diagnostics` preserves ordinary panic behavior. The
`session-competition-panic-recovery` private Session test
`competition_panic_recovery_preserves_named_core_state_and_admission_epochs` enables named cores and retains named
assertions. It compares all durable state with a fresh session, normalizing distinct context ownership, after ordinary
and poisoned-state recovery. The test verifies assertion inventories and sources, name counts, scope identities,
declarations, definitions, options, query generation, mutation epoch, and allocation counters. Recovery preserves exact
original handles within the affected session. The test verifies that admission preserves the prior core token until an
`unknown` response supersedes it, then makes a subsequent assumption-free UNSAT result eligible for a named core. The
pre-answer site poisons IR and live-term-cache locks while lowering scratch is lent; recovery replaces the poisoned
locks. The matrix runs without proofs and with proofs, including `--stats` and the startup `--proofs` mode.

The `cli-sort-aliases` fixtures in [CLI protocol tests](../../tests/cli_protocol.rs) exercise
`cli_zero_arity_sort_aliases_support_scoped_definitions_and_assertions` and
`cli_rejected_sort_alias_preserves_model_and_competition_stops`, with both ordinary and proof-enabled checks.
[Command tests](../../tests/commands.rs) cover alias chains, separate namespaces, name collisions, pop and reset,
nonzero parameters, located failures, and unchanged committed results. [CLI capture tests](../../tests/cli_capture.rs)
exercise `sort_alias_capture_keeps_canonical_sort_identity`.

The `cli-track-profiles` [subprocess fixtures](../../tests/cli_track_profiles.rs) exercise legal track transcripts,
optional prefixes, forbidden commands, current-model requirements, completion checks, silent arguments and statistics,
post-exit input, and incremental response flushing while stdin remains open.

The `cli-unsat-core` [CLI tests](../../tests/cli_unsat_core.rs) run the certify binary on plain scripts. They cover a
golden core, a QF_DT core with the option and the route's status-only refusal without it, the core option's start-mode
rule and reset behavior, errors without a core after `sat`, `unknown`, an assumption check, a stack change, or with the
option off, names across `push` and `pop`, quantified reductions and full-list fallbacks with quoted names and unnamed
background, and names through preprocessing and inprocessing; each printed core is refuted again by a Single Query run.
The `cli-unsat-core-track` [CLI tests](../../tests/cli_unsat_core_track.rs) run the certify binary on the track. They
cover golden cores, each refuted again by a Single Query run, shrinking, quoting, unnamed assertions, a QF_AX core, a
QF_BV core and a QF_BV script whose names are all Boolean, QF_DT and QF_UFDT cores whose kept assertions alone answer
`unsat` and whose remainder answers `sat`, file input, and illegal commands. The `cli-qf-ax`
[CLI tests](../../tests/cli_qf_ax.rs) cover the option set before `(set-logic QF_AX)` answering a core, and the refusals
after the logic. The `session-array-cores` [array session tests](../../src/session/array/tests.rs) cover the array core
base, its refusal for another check, and the array route's self-check answers.
[Live-script tests](../../src/unsat_core_track_tests.rs) cover the script the re-solve reads across `push`, `pop`, and
both resets. [Session tests](../../src/session/tests/named_core_tests.rs) cover stale or foreign queries, unmatched
sources, a spent budget, and which names a self-check releases; for QF_BV, the replayed logic, the deletion walk's kept
names after `sat`, undecided, and stopped probes, the full-list fallback when the re-solve refutes no shrunk core or has
no budget left, a Boolean-named check that never reaches the IR shrink pass, and the hint: its core with unnamed
assertions asserted, repeated and `false` names, its cone, a necessary hint released unwalked, a hint walked from its
own names, the walk without a hint and its deadline, and a wrong hint released as the full name list.
[Hint tests](../../src/engine/bv_compose/root_hint_tests.rs) cover the hint's trimming by deletion. The track tests also
print QF_UFBV, QF_ABV and QF_AUFBV cores and refute their kept assertions through Single Query. The session tests cover
those logics' replay, function and array re-solves, hard unnamed assertions and assumptions, checked-round hints,
stopped and rejected hints, and the full-list fallback.
[Dormant-track tests](../../tests/cli_unsat_core_track_dormant.rs) verify that a binary without `certify` refuses the
track silently and answers `unsupported` to the core option and command.

The `cli-quantified` [CLI tests](../../tests/cli_quantified.rs) run fifteen UF reference scripts, each bound to its
digest and the status cvc5 and Z3 agree on, plain and under `--competition`. Every refuted script answers `unsat` in the
certify binary and `unknown` without `certify`, and no script answers `sat`. They also cover the `incomplete` reason, a
refused quantified `get-value` that keeps the model, quantifiers under `QF_UF`, the `--capture-cli` refusal, the
full-list core of a quantified `unsat`, and the `--proofs` refusal.

The [quantified definition tests](../../tests/cli_quantified_definitions.rs) compare definitions with direct assertions,
including nested binders, parameters, let values, triggers, named uses, scope retirement, and safe model queries.
Template tests compare expanded native terms with direct elaboration to detect variable capture.

The `cli-stack` [packaged CLI tests](../../tests/cli_stack.rs) exercise
`packaged_cli_uses_explicit_stack_in_every_solver_mode` under reduced, larger, and unlimited soft stack limits.
`competition_worker_spawn_failure_is_silent_and_unsuccessful` constrains the child address space to prevent worker
creation and checks every competition mode's silent unsuccessful exit. The same limit also covers silent rejection of
`--competition=bogus` before worker creation. `packaged_cli_depth_50000_pipeline_matrix` covers stdin and file input,
ordinary and competition solving, developer statistics, proof-enabled solving, capture, and rejected or malformed input
at depth 50,000. `packaged_cli_depth_50000_track_matrix` covers every delivered competition track at that depth.
`packaged_cli_depth_50000_proof_export` covers proof export through ordinary, competition, and applicable track modes.
The [in-process CLI tests](../../src/main.rs) `depth_50000_pipeline_on_eight_mib_stack` and
`depth_50000_capture_and_rejection_on_eight_mib_stack` exercise the native pipeline, artifact access, capture,
rejection, and Session destruction on an 8 MiB thread.

The `runtime-memory` [runtime tests](../../src/runtime_memory.rs) exercise finite cgroup ancestry and changed limits,
`clean_active_file_cache_is_reclaimable_but_dirty_and_writeback_are_charged`,
`headroom_boundary_reads_stat_only_at_threshold_and_invalid_stat_uses_raw_current`,
`finite_limit_without_swap_accounting_is_retained`,
`sample_errors_preserve_previous_level_until_three_consecutive_failures`, and
`reader_panic_clears_finite_scope_stops_sampling_and_keeps_process_only_pressure`. The [CLI tests](../../src/main.rs)
`competition_runtime_startup_fails_before_input_in_subprocess`,
`competition_memory_poll_publishes_memout_without_artifact`, and
`competition_monitor_worker_panic_is_silent_and_exit_mid_sample_does_not_wait` check fail-closed startup, silent
`memout` output, and monitor panic exits. Startup failure covers bare competition mode and every delivered track.
`competition_single_query_memout_obeys_profile`, `competition_parallel_memout_obeys_profile`,
`competition_incremental_memout_obeys_profile`, and `competition_model_validation_memout_obeys_profile` inject governor
pressure through both sampling seams and exercise each track's commands after `unknown`. Track profiles reject
`get-info`; bare competition mode reports `:reason-unknown memout`. Incremental commands continue through `push` and
`pop`; the next check reports `unknown` when exact recapture stops, and the run ends unsuccessfully. Model Validation
rejects `get-model` after `unknown` with one error response and unsuccessful exit.

The `cli-competition-memory-recovery` [CLI test](../../src/main.rs)
`competition_failed_memory_recapture_stops_after_reasoned_unknown` verifies reasoned `unknown` and termination after
unsuccessful exact-state recapture. The [Session tests](../../src/session.rs)
`memory_stop_sheds_before_commit_and_recaptures_exact_originals` and
`finalizer_sheds_late_memory_for_incomplete_and_certificate_veto` verify released cache storage, completed disposal,
exact-original recovery, and late-stop priority in both backends. The [runtime tests](../../src/runtime_memory.rs)
`resume_margin_gates_exact_recapture_without_stopping_fresh_search` and
`larger_worker_stack_reserves_stop_and_recapture_space_in_both_scopes` verify the separate recovery threshold and
configured worker-stack reserve in cgroup and process-only accounting. The latter covers both selected track ceilings,
smaller and larger cgroup limits, and stop and resume boundaries.
`parallel_ceiling_allows_usage_above_ordinary_budget_in_both_scopes` verifies the ceiling distinction in both accounting
scopes. `ordinary_budget_memout_at_reduced_ceiling_in_subprocess` and
`parallel_budget_memout_at_reduced_ceiling_in_subprocess` exercise both governor sampling seams under reduced cgroup
ceilings, verifying memory stops, model absence, reset monitoring, and recovery. On Linux, they also measure real
process allocation under a reduced process-only ceiling. `unlimited_ancestor_becomes_finite_after_discovery` and
`process_only_governor_detects_late_finite_limit_and_resume_margin` verify late-finite limit activation, pressure, and
the resume margin. `late_finite_limit_uses_selected_track_ceiling_and_lower_cgroup_limit` verifies both selected track
ceilings and lower finite cgroup limits after late activation, with eager and deferred discovery and with or without an
already-finite child. `shared_finite_parent_stops_at_its_own_limit_and_owned_cgroup_at_the_ceiling`,
`shared_own_cgroup_applies_the_ceiling_to_process_usage_and_keeps_its_own_limit`,
`finite_ancestors_without_own_cgroup_apply_the_ceiling_to_process_usage`,
`shared_own_cgroup_keeps_process_usage_after_late_or_deferred_activation`, and
`unlimited_parent_is_ignored_and_owned_finite_cgroup_stops_at_the_ceiling` verify that sibling usage above the ceiling
under a larger finite parent does not stop the run, that a finite parent still stops it at its own limit, and that the
ceiling applies to the own cgroup or to process usage when the own cgroup is shared or absent.
`ancestor_limit_removed_after_discovery_ignores_its_usage_above_the_ceiling`,
`shared_own_cgroup_without_process_status_stops_after_repeated_errors`,
`long_process_status_is_read_whole_on_the_shared_path`, and `unreadable_process_status_does_not_fail_cgroup_discovery`
cover a removed ancestor limit, a missing or long process status on the shared path, and discovery without a readable
process status. The [proof test](../../src/conflict.rs)
`deep_retained_learned_chain_checks_and_drops_on_eight_mib_stack` exercises a long learned proof during memory shedding.

Before a ground UF `unsat` answer, every build independently checks the encoded clauses against captured assertions; the
search's learned clauses and its final contradiction are trusted at Lemma level. A failed binding returns `unknown` and
establishes no cached UNSAT state.

After an assumption-free `unsat` answer, the runner can add assertions or repeat `check-sat`. A session without
`certify` answers `unsat` without another engine call while the earlier assertions remain live and proof mode is
disabled. Reuse validates the supporting scope's live identity. A `pop` that removes supporting assertions,
`reset-assertions`, or `reset` removes this state. Temporary assumptions never establish this state. A check answered
from this state reports only `:time` and `:prepare-time`; engine counters do not exist for that check. Proof-enabled
sessions and `certify` builds check fresh evidence for each answer. Competition track profiles reject `get-info`;
ordinary sessions and bare `--competition` can request statistics.

The `session-monotone-unsat` [Session fixtures](../../src/session/tests/monotone_unsat_tests.rs) verify search-call
counts, scope support, temporary assumptions, resets, stop priority, recovery, and current evidence. The
`cli-monotone-unsat` [protocol fixtures](../../tests/cli_protocol.rs) verify the statistics shape, status tokens,
`print-success`, `reason-unknown`, and unsupported evidence commands. The
[track fixtures](../../tests/cli_track_profiles.rs) verify competition profile restrictions after repeated UNSAT checks.

The `cli-qf-dt` [CLI tests](../../tests/cli_qf_dt.rs) run the binary on QF_DT and QF_UFDT scripts. They cover `sat`,
`unsat`, `unknown` at the timeout with its reason, repeated checks, the competition and Single Query transcripts, the
Model Validation transcript of a model with a datatype constant, an uninterpreted element, a function and both
selectors' values on another constructor, `get-value`, the model refused after `unknown`, after `unsat` and without
`:produce-models`, each refused command followed by a check that still answers, start mode, start-mode options, `reset`,
statistics, and input the datatype syntax refuses. A proofs build covers the `--proofs` refusal, and a
`test-panic-injection` build corrupts the engine's model once to show the vetoed `sat` and the next check's answer.
[Route tests](../../src/script_route/tests.rs) cover every refused command, the model and values of a `sat` and their
refusal before a check, after `unsat` and after a later assertion, a `get-value` without terms or with an undeclared
one, a logic-dependent command the engine does not read, a stopped or failed check, a model the evaluation refuses, and
the evidence an `unsat` answer requires. For named cores they cover the first core read from the checked refutation, a
shrunk core, names kept because their removal is satisfiable, unnamed background assertions, the request before a check,
after `sat` and after a later assertion, and the full name list when the core cannot be re-solved within its budget or
its re-solve does not refute it. The `datatype-model-print` [printer tests](../../src/engine/datatype/print/tests.rs)
solve datatype scripts and check the printed recursive values, qualified nullary constructors, distinct uninterpreted
elements, function tables, wrong-constructor selector values and `get-value` values, and that the printed definitions
substituted for the declarations keep the script SAT while one altered value makes it UNSAT.
[Driver tests](../../src/script_route/datatype_tests.rs) pin the first core to the names the check's refutation rests
on. [Logic admission tests](../../tests/cli_unsupported_logics.rs) verify admission and refusal across the 2026 division
logics. The `cli-arithmetic-logics` [CLI tests](../../tests/cli_arithmetic_logics.rs) run the binary on QF_LRA, QF_RDL,
QF_LIA and QF_IDL scripts. LIA and LRA cases cover ground answers, nested quantifier scopes, quantified definitions,
model and core invalidation, and ground answers after pop. Nonlinear existential checks use checked witnesses; other
nonlinear quantified logics follow their build's admission policy. The tests cover `sat` and `unsat` in each logic, a
later check that reads later assertions, an assertion popped before a check that no longer reaches it, a popped
declaration that is gone and may be declared again, the competition transcript across `push` and `pop`, the exact
`get-model` and `get-value` text in each logic and on the Model Validation track, the `:produce-models` error, no model
after `unknown`, `unknown` for a form outside the lane and at the timeout with its reason, the competition transcript,
each refused command followed by a check that still answers, and the neighbouring logics' refusal. A proofs build covers
the `--proofs` refusal, and a `test-panic-injection` build raises a lane's model once to show the evaluation's veto and
the next check's answer. The [quantified arithmetic tests](../../tests/cli_quantified_arithmetic.rs) cover checked
integer and real refutations, counterexample-selected instances, binder sorts and scopes, original-name collisions, and
isolated named-core replay. [Driver tests](../../src/elaboration/real_syntax/script_tests.rs) cover each lane outcome's
answer, the difference logics' fragment, the printing of the kept commands, and the live script a check reads.
[Route tests](../../src/script_route/tests.rs) cover the levels a check reads across `push` and `pop`, a popped
declaration, a `pop` past the open levels, the exact model and values each logic prints, a model read only while its
`sat` stands, and no model after `unknown`. The `cli-arithmetic-unsat-core`
[packaged CLI tests](../../tests/cli_arithmetic_unsat_core.rs) cover the four logics' plain, bare competition and Unsat
Core track requests, replay every reduced subset with its original background, integer-only refutations, protected
quoted and nested aliases, full fallback, stale requests, and refusal in a build without `certify`.
[Selection tests](../../src/script_route/named_core_tests.rs) cover source-to-name mapping, protected owners through
fresh arithmetic checks, SAT and inconclusive deletion probes, a final-check veto, and a stopped recheck of unchanged
assertions. The `cli-uf-arrays-arithmetic` [CLI tests](../../tests/cli_uf_arrays_arithmetic.rs) run the binary on
QF_UFLRA, QF_UFLIA, QF_UFIDL, QF_AUFLIA and QF_ALIA scripts. They cover `sat` in each logic, `unsat` for the
unsatisfiable scalar QF_UFLRA, QF_UFLIA, and QF_UFIDL scripts and checked QF_AUFLIA and QF_ALIA array refutations in
both builds, the plain protocol and `--competition`, `push` and `pop`, the total model on the Model Validation track,
`get-value`, free-sort scalar models and scoped aliases, and `unknown` for an array over a declared sort, a `Bool`
element and an `Int` term under `QF_UFLRA`,
scoped sort aliases on the Incremental track, and identical models and values with aliases or explicit sorts. A proofs
build covers the `--proofs` refusal. [Sort alias tests](../../src/script_route/ufla_sort_tests.rs) cover nested and
parameterized expansion, signatures and definitions, scope reuse, malformed definitions, unknown sorts, redefinition,
and preservation of a model after a refused definition. [Driver tests](../../src/script_route/ufla_tests.rs) cover a
congruence conflict refined to a model, read over write, extensionality, store chains, two stores of one class, a read
that moves from a base to its store, nested arrays, functions over arrays and over Booleans, the printed model, a
checked integer congruence refutation, an application judged through its printed table, a printed model the judge
refuses, equal arrays in two spellings that are not distinct, an input constant spelled like a generated name, the
refused shapes, macro parameters of one position and two sorts, reused labels and definition names, and a stopped check.
[Refutation tests](../../src/script_route/ufla_unsat_tests.rs) cover `unsat` at the required level only, the kernel's
clauses against hand-written ones, refused records and lemma lists, and refused abstraction texts. A test-only hook on
the refinement round perturbs a printed coefficient or drops a lemma premise, and the round is not admitted. Native
integer rounds also reach this hook; candidates decided within the Real relaxation do not.
[Finite-domain tests](../../src/script_route/ufla/finite_domain/tests.rs) cover intersecting integer lists, congruence,
disequalities, numeric function-table collisions, unsupported shapes, cancellation, popped assertions, and rejection of
a corrupted candidate by the original printed-model evaluator.
[Refinement tests](../../src/script_route/ufla/refine_tests.rs) cover integer rounding, rejected rounded candidates,
Real-valued models, integer-only operators and array terms, shared terms, witnesses, and the integer fallback that later
rounds keep. [Logic admission tests](../../tests/cli_unsupported_logics.rs) verify admission and refusal across the 2026
division logics.

The `cli-qf-s` [CLI tests](../../tests/cli_qf_s.rs) run the binary on QF_S scripts. They cover `sat`, `unsat` from a
membership closure and from a letter-chain rewrite, `unknown` with its reason for input outside the readers and for a
closure without a certificate, repeated checks, `let`, escaped literals and doubled quotes, the competition and Single
Query transcripts, each refused command followed by a check that still answers, start mode, `reset`, and statistics. A
proofs build covers the `--proofs` refusal, and a `test-panic-injection` build plants a false original into a `sat`
script to show the vetoed answer. The same tests run QF_SLIA and QF_SNIA scripts: `sat` and `unsat` from the word
fragment; `sat` for `Int` declarations and lengths, `unknown` from an empty membership beside a length, and `unknown`
for an `unsat` only the integer step reached; `unknown` with reason `incomplete` and a successful exit for conversions,
`str.replace_all` under a length, and nonlinear integer terms, in the plain protocol and under `--competition`; `sat`
for `str.at` of a variable equal to a word; a refused command naming QF_SLIA; and a false original planted into a
QF_SLIA `sat` script and into a length `sat` script. They also run scripts with Boolean structure: free Booleans,
Boolean equalities with equations, disjunctions refuted by two closures, `ite`, `=>` and `xor`, disequations of a
variable and a word and of two variables, a QF_SLIA Boolean defined by an equation, a checked unary-language commutativity
refutation, a different-language query remaining `unknown`, and a false original planted into a Boolean `sat` script.

The `cli-reset-assertions` [protocol tests](../../tests/cli_reset_assertions.rs) cover every script family, global
declarations and definitions across pop and reset, retained named definitions, model and core invalidation,
failed-command continuation, native transactional refusals, unsupported logic selection, and full reset recovery.

The [submission CLI fixtures](../../tests/cli_submission.rs) verify bare status scripts on every track, optional
artifact production, and trivial arithmetic SAT/UNSAT. Empty arithmetic assertions return SAT only after original
evaluation; with model production enabled, an empty model prints as an empty SMT-LIB definition list.

In competition mode, every command's complete arity is checked before profile or route state changes. A malformed routed
command, including `(set-logic QF_LRA extra)` or `(check-sat false)`, emits one error, exits unsuccessfully, and
publishes no status for that command or any later command. Arithmetic commands are validated against the live scope when
received: an undeclared symbol, malformed term, or sort error stops execution before the next check. Forms outside the
arithmetic reasoning lane remain eligible for `unknown`; operand types and quantified scopes are still checked, and
unsupported reasoning does not hide a later invalid command. The
[submission CLI fixtures](../../tests/cli_submission.rs) cover these errors, scoped declarations, definition signatures,
and valid unsupported arithmetic, while preserving the organizers' bare headers.

The `cli-uf-nonlinear` [CLI tests](../../tests/cli_uf_nonlinear.rs) cover the four nonlinear UF/array logic names on
Single Query and Model Validation tracks, scoped aliases and assertions on Incremental, and model retirement after an
inconclusive nonlinear check. [Driver tests](../../src/script_route/ufla/nonlinear_tests.rs) cover exact function and
array candidates, checked integer interval refutations, withheld unsupported or forged nonlinear refutations,
requested evidence levels, preserved checked linear refutations, linear-logic refusal of nonlinear search,
cancellation, and false products or function tables rejected by the original judge.

## Admit QF_BVLRA input

A runner selects `(set-logic QF_BVLRA)` and supplies Boolean combinations of bit-vector and linear Real constraints. The
Real lane keeps exact rational constants, arithmetic, and `ite` expressions. A SAT answer requires every live original
assertion to evaluate true on the printed model, including the exact rational values and word widths. After SAT,
`get-model` and `get-value` read that model. Assertions, declarations, and aliases follow `push`, `pop`, and both
resets; a later mutation retires the model.

A refutation requires a checked native replay, an independently expanded live false root, or the source-bound word
fragment and fresh certified arithmetic replay described in
[Solve mixed bit-vector and real input](#solve-mixed-bit-vector-and-real-input). Other mixed candidate refutations
answer `unknown`. The `cli-mixed-real-bit-vector` [CLI tests](../../tests/cli_mixed_real_bit_vector.rs) cover rational
guards, word circuits, function tables, generated-name collisions, scopes, resets, model values, native refutations, and
checked mixed refutations.
