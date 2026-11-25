# axiom-smt CLI

`axiom-smt [--proofs] [--competition[=<track>]] [--stats] [FILE]` reads an SMT-LIB 2.6 stream from `FILE` or, when
omitted, stdin. It handles commands incrementally and flushes each response before reading more input. `--competition`
suppresses diagnostics on stderr and ends the run at the first failed command, so no later check answers for a weakened
problem; protocol responses, including errors, remain on stdout. `--stats` writes each available
`get-info :all-statistics` response to stderr as one line after its status, except under competition mode, where
statistics remain silent; stdout is unchanged. `--proofs` selects checked native proof mode at startup and after `reset`
in builds compiled with `proofs`. Without that feature, startup rejects `--proofs`. SMT-LIB `get-proof` remains
unsupported; `--proof-output=PATH` exports a bounded-fragment Alethe certificate. `--search-trace=PATH` writes a hash of
the SAT search trace to `PATH` without changing stdout or stderr; `--search-trace-conflicts=N` ends that trace after `N`
conflicts while solving continues.

`--competition=<track>` selects `single-query`, `incremental`, `model-validation`, or `parallel`; a build with `certify`
also admits `unsat-core`. Bare `--competition` keeps its unprofiled behavior. Single Query and Parallel require
`:print-success false`, then `set-logic`, and exactly one `check-sat`. Model Validation adds `:produce-models true`
before `set-logic` and requires one `get-model` after a current SAT result. Incremental requires `:print-success true`
before `set-logic`, permits repeated checks and `push 1`/`pop 1`, and requires `exit`. All responses flush immediately.
Every track uses one solver. After the prefix, tracks admit metadata, zero-arity sort declarations and aliases, function
declarations and definitions, and unnamed assertions, except for the Unsat Core track's named assertions and core
request described below. `declare-const`, reset commands, assuming checks, extra options, and other artifacts fail.
Profile rejection emits `(error "command failed")` and terminates without executing later commands. Invalid track
syntax, `unsat-core` without the `certify` feature, and combining a track with `--capture-cli` fail silently. A stdin
`exit` terminates without waiting for EOF, rejecting any trailing input already buffered; file mode checks the whole
remaining tail.

Single Query, Parallel, and Incremental admit QF_UF, QF_AX, QF_BV, and UF. Model Validation also admits QF_AX and
returns its validated array model. QF_BV checks can answer `sat` or `unsat` within the supported solving bounds; a
current SAT result exposes the validated model. In a `certify` build, UF can also answer `sat` after an independent
finite-model check and serve the resulting model. An incomplete check answers `unknown` and has no model to request.

`axiom-smt --capture-cli [--proofs] [FILE]` runs the same reader and command dispatcher as the CLI, records accepted
operations and prepared check snapshots, and exits without executing checks. It reads the complete input before emitting
one versioned record on stdout. No `sat`, `unsat`, or `unknown` result line is emitted. Rejected, unsupported,
result-dependent, stopped, or missing-check input gives an `end\tincomplete` record and a nonzero exit status. A full
input hash can be computed from the exact decoded `input` bytes with a standard SHA-256 tool.

Capture version 1 is a UTF-8, tab-separated line format. `input` holds the entire input as lowercase hex. Every `event`
row has ordinal, status, hex command name, raw session generation before and after dispatch, optional stable source ID,
hex detail, and exact command bytes as hex. Status is `accepted`, `rejected`, `unsupported`, `result-dependent`, or
`stopped`; a `gap` row marks an incomplete record. For each accepted check, `query` gives the check ID, event ordinal,
captured generation, mutation epoch, timeout milliseconds or `-`, and proof-mode bit. `qsort`, `qdecl`, and `qdef` list
the live signature in order using source-registration IDs; Boolean sort is ID 0. `qassert` retains assertion ID,
optional name, normalized root, exact source bytes, and definition expansion IDs. `qassume` retains input ordinal,
negation bit, normalized root, exact source bytes, and expansion IDs, including repetitions. `qterm` gives a per-query
postorder DAG index, operator, sort ID, and comma-separated child indices. Optional text is `-` when absent and
lowercase hex when present; an empty string remains an empty field. The final `end` row states `complete` or
`incomplete` and the number of captured checks. Source IDs persist across scopes and resets, so a same-spelling
redeclaration has a new ID. The source operations and expanded typed DAG are separate comparison inputs; raw owner
handles never enter the record.

This is a selected **QF_UF and QF_AX** profile. `QF_UF` may be set explicitly in start mode or used implicitly. `QF_AX`
must be selected explicitly with `(set-logic QF_AX)`. It adds `(Array I E)`, `select`, and `store` for ground, flat
arrays over declared uninterpreted index and element sorts; the two sorts may coincide. Array sort aliases work in
nonrecursive function definitions. Array-valued `ite`, simultaneous `let`, equality, and disequality are supported.
Every array SAT answer evaluates the original constraints; every array UNSAT answer checks the generated instances and
the reduced QF_UF certificate in both default and `certify` builds. Nested arrays, Boolean index or element sorts, and
nonconstant uninterpreted functions yield `unknown` with `array-reduction-incomplete`. Constant array syntax in
assertions, quantifiers outside `UF`, other theories, recursive definitions, and unlisted commands remain outside the
profile. Array definitions spell their parameter and result sorts with aliases rather than inline sort applications. A
lifted model that makes an original false records an internal fault and answers `unknown` with
`:reason-unknown internal-error`, without model access or check statistics. The process exits unsuccessfully;
competition stops before the next command. The Session rebuilds before its next check, and a second internal fault on
that cold check latches it unusable until full reset.

`(set-logic QF_BV)` also admits Boolean and bit-vector input with positive exact widths, literals, indexed operators,
definitions, and sort aliases. Both default and `certify` builds solve a checked bounded slice: SAT requires independent
evaluation of the original assertions and assumptions, and UNSAT requires checked lowering and terminal evidence at
Lemma level. Within those bounds, false assertions and contradictory assumptions return `unsat`; SAT exposes the
validated model and values. Unsupported shapes or incomplete checks return `unknown`. Both QF_AX and QF_BV reject
`--proofs`. BV capture is explicitly incomplete. The [CLI flow](user-flows/cli.md#admit-qf_bv-input) lists the BV
vocabulary and input restrictions; the term table below describes the QF_UF and QF_AX solving profile.

`(set-logic UF)` in start mode adds `forall` and `exists` over `Bool` and declared uninterpreted sorts of arity zero,
with `:pattern` trigger groups on quantifier bodies, including nonrecursive `define-fun` bodies. Definition applications
use capture-safe substitution and the same quantified elaboration as direct assertions. In a `certify` build, quantified
checks can answer `unsat` after a checked refutation or `sat` after an independent finite-model check; inconclusive
checks answer `unknown`. Ground UF checks can also answer `sat`. `UF` rejects `--proofs`.

| Command                        | Accepted form and behavior                                                                                                                                                                                           |
| ------------------------------ | -------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `set-logic`                    | `QF_UF`, `QF_AX`, `QF_BV`, or `UF` in start mode; `QF_LRA`, `QF_RDL`, `QF_LIA` and `QF_IDL` through the arithmetic script route ([CLI flow](user-flows/cli.md))                                                      |
| `declare-sort`                 | `(declare-sort s 0)`                                                                                                                                                                                                 |
| `define-sort`                  | Zero-arity aliases of existing sorts, including `(Array I E)` under QF_AX                                                                                                                                            |
| `declare-const`, `declare-fun` | Live constants; QF_UF also admits uninterpreted functions with declared argument/result sorts, including Boolean arguments and results                                                                               |
| `define-fun`                   | Nonrecursive, well-sorted definitions over the selected terms; zero or more parameters, with ground expansion at applications                                                                                        |
| `assert`                       | Ground Boolean term; `(! term :named name)` preserves and scopes the decoded name                                                                                                                                    |
| `check-sat`                    | `sat`, `unsat`, or `unknown` from the native session                                                                                                                                                                 |
| `check-sat-assuming`           | A list of declared or defined nullary Boolean symbols, or their direct `(not symbol)` forms; repeated and opposing occurrences are allowed. Compound source assumptions are rejected.                                |
| `push`, `pop`                  | Numeral count; declarations, definitions, and named assertions retire with their scope                                                                                                                               |
| `reset-assertions`             | Clears assertions, scopes, and local symbols; keeps option settings                                                                                                                                                  |
| `reset`                        | Clears session state and restores option defaults; retains the startup `--proofs` choice                                                                                                                             |
| `get-model`, `get-value`       | Require `:produce-models true` and a current `sat`; QF_UF and QF_AX return the validated model and values; arrays use `const`/`store` syntax                                                                         |
| `get-unsat-core`               | With `certify`, enabled core production and a current checked UNSAT result: QF_UF, QF_AX, the four arithmetic logics and QF_S/QF_SLIA/QF_SNIA; see the [CLI flow](user-flows/cli.md) for re-solve and fallback rules |
| `set-option`, `get-option`     | Selected options below                                                                                                                                                                                               |
| `set-info`, `get-info`         | Selected information below                                                                                                                                                                                           |
| `exit`                         | Ends the stream immediately                                                                                                                                                                                          |

| Term form                              | Arity and sorts                                                                                |
| -------------------------------------- | ---------------------------------------------------------------------------------------------- |
| `true`, `false`                        | Boolean constants                                                                              |
| Declared/defined symbol or application | Exact declared arity and sorts; result may also be an admitted array sort under QF_AX          |
| `not`                                  | One `Bool`                                                                                     |
| `and`, `or`, `=>`, `xor`               | At least two `Bool` arguments                                                                  |
| `=`                                    | At least two arguments of one sort, including `Bool`                                           |
| `distinct`                             | At least two arguments of one sort, including `Bool`                                           |
| `ite`                                  | `Bool` condition and two branches of the same sort, including admitted array sorts under QF_AX |
| `select`                               | Under QF_AX: `(Array I E)` and `I` arguments, result `E`                                       |
| `store`                                | Under QF_AX: `(Array I E)`, `I`, and `E` arguments, result `(Array I E)`                       |
| `let`                                  | Simultaneous local bindings in a ground term                                                   |
| `! ... :named`                         | Ground Boolean assertion identity; names eligible assertions for checked cores with `certify`  |

Under `QF_AX`, `get-model` and `get-value` after a current SAT result with model production enabled return the accepted
lifted model with `const`/`store` array values. With `certify`, the core option set before logic selection enables
checked QF_AX cores; the reduced core's re-solve takes the array route. A full `reset` restores implicit `QF_UF`;
`reset-assertions` preserves the selected logic. Single Query, Parallel, and ordinary competition mode admit QF_AX with
the same command-order rules and silent stderr. `tests/cli_qf_ax.rs` exercises these paths, both array lowering
policies, and the core option's command order; `tests/cli_unsupported_logics.rs` checks every other refused division
logic. Version 1 `--capture-cli` cannot register the implicit array vocabulary; capture of an array signature remains
incomplete, exits unsuccessfully, and emits no logical status.

| Option                 | Default | `set-option` / `get-option` behavior                                                                                                                                         |
| ---------------------- | ------- | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `:print-success`       | `false` | Boolean; takes effect on its own response. Only successful command acknowledgments are suppressed when false.                                                                |
| `:produce-models`      | `false` | Boolean, start mode only; enables `get-model` and `get-value`.                                                                                                               |
| `:produce-unsat-cores` | `false` | With `certify`, Boolean in start mode; enables cores for QF_UF, QF_AX, the four arithmetic logics and QF_S/QF_SLIA/QF_SNIA. `get-option` reports it; full `reset` clears it. |
| `:global-declarations` | `false` | Setting false is accepted in start mode; true is unsupported. `get-option` returns false.                                                                                    |
| `:timeout`             | `0`     | Solver-specific per-check milliseconds. Zero removes the timeout; positive values become native `CheckLimits.timeout`. `get-option` returns the current numeral.             |

The `certify` build serves named QF_UF, QF_AX, QF_LRA, QF_RDL, QF_LIA, QF_IDL, QF_S, QF_SLIA and QF_SNIA cores in plain
and bare competition streams and on the Unsat Core track. Unnamed assertions remain background in every re-solve and
never appear in a core. The track requires `:print-success false`, `:produce-unsat-cores true`, `set-logic`, exactly one
`check-sat`, and one `get-unsat-core` after UNSAT. Core names appear in source order. Reduced arithmetic cores receive
an independent checked re-solve; when no reduced list passes its final check, the request retains the full list backed
by the current initial checked refutation. Referenced named bindings protect their owning assertions, and ambiguous
bindings retain the full list. An ineligible request returns an error without names. Builds without `certify` refuse the
core option and command. String cores accept one root `:named` attribute and refuse label aliases, duplicate decoded
names and nested annotations. Fresh checked subset replays retain unnamed background; an inconclusive final replay
returns the original full list. The [CLI flow](user-flows/cli.md) gives the complete command, time, memory and budget
rules for string core requests.

`set-info` accepts `:smt-lib-version` (decimal), `:source` (string or quoted symbol), `:category` (`"crafted"`,
`"random"`, or `"industrial"`), `:license` (string), and `:status` (`sat`, `unsat`, or `unknown`). These values are
metadata; `:status` never supplies a check result. Other keyword attributes are accepted and ignored, with an optional
value that may be nested. `get-info` accepts `:name`, `:version`, `:reason-unknown`, and `:all-statistics`.
`:reason-unknown` requires a current `unknown` check. It returns `incomplete`, `timeout`, `cancelled`, `memout`,
`resourceout`, `certificate-rejected`, `array-reduction-incomplete`, or `internal-error` according to the native reason.
`:all-statistics` requires current check statistics, which an array internal fault retires, and returns one attribute
per statistic of that check, such as `(:time 0.004211 :prepare-time 0.000180 ...)`. Times are decimal seconds truncated
to the microsecond, and counters are numerals. Every check with statistics reports `:time`, from admission to the
committed status, and `:prepare-time`, the snapshot capture. For QF_UF, after an assumption-free UNSAT answer, a
repeated or extended check answered from session state reports only these two times, without engine keys. This shortcut
applies when proof mode is disabled and the build has no `certify` feature. A check decided by the default engine also
reports pass times `:dag-time`, `:encode-time`, `:symmetry-time`, `:eq-learn-time`, `:search-time`, `:model-time`, and
`:validate-time`; sizes `:dag-nodes`, `:vars`, `:clauses` given to the SAT solver, `:symmetry-clauses`, and
`:learned-equalities`; the SAT counters `:decisions`, `:propagations`, `:conflicts`, `:restarts`, `:learned-clauses`,
`:theory-propagations`, `:theory-conflicts`, `:theory-lemmas`, `:reductions`, `:mode-switches`, `:rephases`,
`:explanations`, and `:minimized-literals`; and the congruence-closure counters `:euf-merges`, `:euf-congruences`,
`:euf-propagations`, `:euf-conflicts`, and `:euf-explanations`.

Successful state-changing commands emit `success` only while `:print-success` is true. Checks, model values, option
values, information, `unsupported`, and `(error "...")` responses are emitted regardless of that option. Unsupported
command, option, and information requests emit `unsupported`; malformed or invalid requests emit a located error and
leave prior semantic state available to later commands. The process exits unsuccessfully if a command fails. `get-proof`
and `:produce-proofs` are unsupported, even in a `--proofs` run. With a proofs-enabled build,
`--proofs --proof-output=PATH` writes a bounded-fragment Alethe UNSAT certificate to a predeclared empty regular file
for independent post-exit validation. It accepts one check per process and fails without a logical status when the proof
shape cannot be exported.

The selected syntax and response rules follow the
[SMT-LIB 2.6 reference](https://smt-lib.org/papers/smt-lib-reference-v2.6-r2024-09-20.pdf), including its restriction of
`:all-statistics` to the sat and unsat modes. The zero-means-unlimited timeout convention follows the
[Z3 parameter reference](https://microsoft.github.io/z3guide/programming/Parameters/); `:timeout` is solver-specific
rather than a standard 2.6 option.
