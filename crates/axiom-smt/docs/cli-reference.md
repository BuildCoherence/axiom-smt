# axiom-smt CLI

`axiom-smt [OPTIONS] [FILE]` reads SMT-LIB 2.6 from `FILE` or, when omitted, standard input. It handles commands
incrementally and flushes each response before reading more input. The default logic is QF_UF. Select another admitted
logic with `set-logic` before declarations, assertions, or checks. Admission does not imply complete solving support:
unsupported terms, incomplete reasoning, and resource limits can produce `unknown`.

## Command-line options

| Option                          | Default   | Behavior                                                                                                                                                                                                      |
| ------------------------------- | --------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `--help`, `-h`                  | Off       | Prints usage and exits successfully. Must be the only argument.                                                                                                                                               |
| `--version`, `-V`               | Off       | Prints `axiom-smt` and the package version, then exits successfully. Must be the only argument.                                                                                                               |
| `--competition`                 | Off       | Suppresses stderr diagnostics and stops after the first failed command. Protocol responses remain on stdout; error responses become `(error "command failed")`.                                               |
| `--competition=TRACK`           | No track  | Selects `single-query`, `incremental`, `model-validation`, or `parallel`; `unsat-core` requires a `certify` build. Includes bare competition behavior and enforces the selected command profile below.        |
| `--competition-time-limit-ms=N` | `1200000` | Positive integer total-resource assumption for Incremental or Unsat Core, measured from process start. It schedules checks and core preparation; it does not impose a process wall-clock limit.               |
| `--incremental-time-scale=N`    | `1`       | Positive integer divisor of the Incremental total-resource assumption; requires `--competition=incremental`.                                                                                                  |
| `--stats`                       | Off       | Writes each available check's `get-info :all-statistics` response to stderr as one line after the status. Silent under every competition flag; stdout is unchanged.                                           |
| `--proofs`                      | Off       | Enables checked native proof mode at startup and after `reset`. Requires a `proofs` build; only QF_UF admits this mode.                                                                                       |
| `--proof-output=PATH`           | None      | Exports one bounded-fragment Alethe certificate after UNSAT. Requires `--proofs`, a `proofs` build, and an existing empty regular destination file; incompatible with capture. Accepts one check per process. |
| `--capture-cli`                 | Off       | Records input and prepared checks without solving; incompatible with a named competition track, search tracing, or proof export.                                                                              |
| `--search-trace=PATH`           | None      | Writes a hash of the SAT search trace to the file. Requires solving.                                                                                                                                          |
| `--search-trace-conflicts=N`    | No cutoff | Positive integer conflict count at which trace recording ends; solving continues. Requires `--search-trace`.                                                                                                  |

Value options use the `--name=value` spelling; a separate value argument is not accepted. Time, scale, conflict-count,
and path options reject duplicates. At most one input file is allowed. There is no `--` separator, and `-` is not a
stdin filename. Unknown options fail before input is read. Competition track selection cannot be repeated or combined
with bare `--competition`. Without competition, diagnostics go to stderr. Competition argument errors are silent.

Exit status is `0` for a completed stream, including ordinary `unknown` answers, or standalone help/version output;
`1` for argument, input, protocol, startup, I/O, or internal-check failures, and for incomplete capture; and `101` if
an uncaught solver-thread panic reaches the process boundary. SAT and UNSAT are stdout results, not distinct exit codes.
An external signal or resource runner can terminate the process independently.

## Competition profiles

Every track accepts a supported `set-logic` followed by a status-only script without an option prefix. EOF can end
this form, including Incremental. Supplied prefix options must use the selected track's order and values:

| Track                      | Optional prefix before `set-logic`                                  | Checks and artifacts                                                                                                                    |
| -------------------------- | ------------------------------------------------------------------- | --------------------------------------------------------------------------------------------------------------------------------------- |
| `single-query`, `parallel` | `(set-option :print-success false)`                                 | Exactly one `check-sat`; no artifact request.                                                                                           |
| `model-validation`         | `:print-success false`, then optionally `:produce-models true`      | Exactly one `check-sat`; enabling models requires one `get-model` after a current SAT result.                                           |
| `incremental`              | `(set-option :print-success true)`                                  | One or more checks; `push` and `pop` take `1`. Supplying the print-success prefix requires `exit`; the prefix-free form may end at EOF. |
| `unsat-core`               | `:print-success false`, then optionally `:produce-unsat-cores true` | Exactly one `check-sat`; enabling cores requires one `get-unsat-core` after a checked UNSAT result. Requires `certify`.                 |

Artifact options are `set-option` commands and can only follow the print-success prefix. After logic selection,
tracks admit `set-info`, zero-arity `declare-sort` and `define-sort`, `declare-fun`, nonrecursive `define-fun`, datatype
declarations, and unnamed assertions. Unsat Core also permits assertions named at their root. `declare-const`, reset
commands, assuming checks, extra options, and artifacts outside the selected track fail. The executor still checks
whether a command and its terms are supported by the selected logic. Every track uses one solver; Parallel does not
create a worker pool.

On Unsat Core, a candidate UNSAT answer becomes `unknown` unless core production is enabled and checked core
preparation succeeds, including in a prefix-free status-only script.

Profile rejection prints `(error "command failed")` and ends the run before later commands execute. A missing check,
required artifact, or required exit also fails. A stdin `exit` terminates without waiting for EOF and rejects trailing
input already buffered; file mode checks the whole remaining tail. Original files starting with `set-logic` are
accepted: the official scrambler's option prefix is not required for a status-only run.

For Incremental, LIA, QF_LIA, QF_NIA, QF_ALIA, QF_AUFLIA, QF_ANIA, QF_UFNIA, and BV each give a check one hundredth
of the remaining total-resource allowance; a smaller `:timeout` wins. Other admitted logics receive no extra
Incremental check cap. A timeout answers `unknown` and permits later checks. Unsat Core reserves one twentieth of its
remaining allowance for publishing the answer and uses the rest for checked core preparation. The
[CLI flow](user-flows/cli.md) gives the extraction and recovery rules.

## Logic admission

Both default and `certify` builds admit the following names. Each family solves a bounded subset; consult the
[CLI flow](user-flows/cli.md) for operators, models, quantifiers, and restrictions.

| Family                         | Admitted logic names                                                                                                                                                |
| ------------------------------ | ------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| Native equality and arrays     | `QF_UF`, `QF_AX`, `UF`                                                                                                                                              |
| Bit-vectors and combinations   | `QF_BV`, `QF_UFBV`, `QF_ABV`, `QF_AUFBV`, `QF_UFBVLIA`, `QF_AUFBVLIA`, `QF_AUFBVNIA`, `BV`, `UFBV`, `AUFBV`                                                         |
| Arithmetic                     | `QF_LRA`, `QF_RDL`, `QF_LIA`, `QF_IDL`, `QF_NIA`, `QF_NRA`, `LRA`, `LIA`, `NIA`, `NRA`, `UFLIA`, `UFLRA`, `UFIDL`                                                   |
| UF, arrays, and arithmetic     | `QF_UFLRA`, `QF_UFLIA`, `QF_UFIDL`, `QF_AUFLIA`, `QF_ALIA`, `QF_UFNIA`, `QF_UFNRA`, `QF_ANIA`, `QF_AUFNIA`, `QF_BVLRA`, `ALIA`, `ANIA`, `UFNIA`, `UFNRA`, `AUFNIRA` |
| Datatypes and mixed arithmetic | `QF_DT`, `QF_UFDT`, `QF_LIRA`, `QF_NIRA`, `QF_UFDTLIA`, `QF_UFDTLIRA`, `QF_UFDTNIA`, `QF_UFBVDT`, `UFDTNIA`                                                         |
| Strings                        | `QF_S`, `QF_SLIA`, `QF_SNIA`                                                                                                                                        |
| Floating point                 | `QF_FP`, `QF_BVFP`, `QF_ABVFP`, `QF_UFFP`, `QF_AUFBVFP`, `QF_FPLRA`, `QF_BVFPLRA`, `QF_ABVFPLRA`, `QF_UFFPDTNIRA`, `FP`, `BVFP`, `ABVFP`, `FPLRA`, `BVFPLRA`        |

A `certify` build additionally admits `UFLIRA`, `UFNIRA`, `AUFLIA`, `AUFLIRA`, `AUFNIA`, `UFDT`, `UFDTLIA`,
`UFDTLIRA`, `UFDTNIRA`, `AUFDTLIA`, `AUFDTLIRA`, `AUFDTNIRA`, `ABV`, `UFBVDT`, `UFBVLIA`, `UFBVDTLIA`,
`UFBVDTNIA`, `UFBVDTNIRA`, `AUFBVDTLIA`, `AUFBVDTNIA`, `AUFBVDTNIRA`, `UFFPDTNIRA`, `AUFFPDTNIRA`, `UFBVFPDTNIRA`,
and `AUFBVFPDTNIRA` through checked equality abstraction.
Admitted logic names are shared across tracks; each track further restricts commands and artifact requests.

### Library logic admission

The library command dispatcher accepts exactly `QF_UF`, `QF_AX`, `UF`, `QF_BV`, `QF_UFBV`, `QF_UFBVLIA`, `QF_ABV`,
`QF_AUFBV`, `QF_AUFBVLIA`, `QF_AUFBVNIA`, `BV`, `UFBV`, and `AUFBV` for `set-logic`. Other admitted CLI logics use
script routes outside that dispatcher. In particular, `ABV` is a CLI route in a `certify` build, not an admitted library
`set-logic` name. Library callers must apply the returned `SetLogic` request to the session configuration, as in the
[README example](../../../README.md#install-and-use).

## Capture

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

## Native commands and terms

The following command and term tables describe the native QF_UF and QF_AX profile. Other admitted families have the
restrictions in the [CLI flow](user-flows/cli.md). `QF_UF` may be set explicitly in start mode or used implicitly. `QF_AX`
must be selected explicitly with `(set-logic QF_AX)`. It adds `(Array I E)`, `select`, and `store` for ground, flat
arrays over declared uninterpreted index and element sorts; the two sorts may coincide. Array sort aliases work in
nonrecursive function definitions. Array-valued `ite`, simultaneous `let`, equality, and disequality are supported.
Every array SAT answer evaluates the original constraints; every array UNSAT answer checks the generated instances and
the reduced QF_UF certificate in both default and `certify` builds. Nested arrays, Boolean index or element sorts, and
nonconstant uninterpreted functions yield `unknown` with `array-reduction-incomplete`. Constant array syntax in
assertions and recursive definitions remain outside this QF_AX profile. Array definitions spell their parameter and
result sorts with aliases rather than inline sort applications. A lifted model that makes an original false records an
internal fault and answers `unknown` with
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

| Command                        | Accepted form and behavior                                                                                                                                                            |
| ------------------------------ | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `set-logic`                    | In start mode; see the complete logic admission list above                                                                                                                            |
| `declare-sort`                 | `(declare-sort s 0)`                                                                                                                                                                  |
| `define-sort`                  | Zero-arity aliases of existing sorts, including `(Array I E)` under QF_AX                                                                                                             |
| `declare-const`, `declare-fun` | Live constants; QF_UF also admits uninterpreted functions with declared argument/result sorts, including Boolean arguments and results                                                |
| `define-fun`                   | Nonrecursive, well-sorted definitions over the selected terms; zero or more parameters, with ground expansion at applications                                                         |
| `assert`                       | Ground Boolean term; `(! term :named name)` preserves and scopes the decoded name                                                                                                     |
| `check-sat`                    | `sat`, `unsat`, or `unknown` from the native session                                                                                                                                  |
| `check-sat-assuming`           | A list of declared or defined nullary Boolean symbols, or their direct `(not symbol)` forms; repeated and opposing occurrences are allowed. Compound source assumptions are rejected. |
| `push`, `pop`                  | Numeral count; declarations, definitions, and named assertions retire with their scope                                                                                                |
| `reset-assertions`             | Clears assertions, scopes, and local symbols; keeps option settings                                                                                                                   |
| `reset`                        | Clears session state and restores option defaults; retains the startup `--proofs` choice                                                                                              |
| `get-model`, `get-value`       | Require `:produce-models true` and a current `sat`; QF_UF and QF_AX return the validated model and values; arrays use `const`/`store` syntax                                          |
| `get-unsat-core`               | With `certify`, enabled core production and a current checked UNSAT result; see core details below                                                                                    |
| `set-option`, `get-option`     | Selected options below                                                                                                                                                                |
| `set-info`, `get-info`         | Selected information below                                                                                                                                                            |
| `exit`                         | Ends the stream immediately                                                                                                                                                           |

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
policies, and the core option's command order; `tests/cli_unsupported_logics.rs` checks admission across division
logics. Version 1 `--capture-cli` cannot register the implicit array vocabulary; capture of an array signature remains
incomplete, exits unsuccessfully, and emits no logical status.

## SMT-LIB options and information

| Option                 | Default | `set-option` / `get-option` behavior                                                                                                                             |
| ---------------------- | ------- | ---------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `:print-success`       | `false` | Boolean; takes effect on its own response. Only successful command acknowledgments are suppressed when false.                                                    |
| `:produce-models`      | `false` | Boolean, start mode only; enables `get-model` and `get-value`.                                                                                                   |
| `:produce-unsat-cores` | `false` | With `certify`, Boolean in start mode; enables checked cores where supported. `get-option` reports it; full `reset` clears it.                                   |
| `:global-declarations` | `false` | Boolean in start mode. True keeps routed declarations across pop/reset-assertions; native-only logics refuse it at selection. `get-option` returns the setting.  |
| `:timeout`             | `0`     | Solver-specific per-check milliseconds. Zero removes the timeout; positive values become native `CheckLimits.timeout`. `get-option` returns the current numeral. |

With `certify`, named cores are available for native QF_UF, QF_AX, UF, QF_BV, QF_UFBV, QF_ABV, QF_AUFBV, BV,
UFBV, and AUFBV, and for routed arithmetic, datatype, string, and equality families with a checked core path. Core
availability can be narrower than logic admission. Enable `:produce-unsat-cores` before `set-logic`; a request requires
a current checked UNSAT result. Unnamed assertions stay in every re-solve and never appear in the core. Names appear in
source order; a checked full-list fallback may be returned when reduction does not succeed. An unavailable or
inconclusive core request returns an error without names. The Unsat Core track prepares the core before publishing
`unsat`; a disabled option, absent core path, or failed preparation changes that answer to `unknown`.

The [CLI flow](user-flows/cli.md) describes each family's core, model, assumption, and scope rules. For example, string
cores refuse duplicate decoded names and nested annotations; equality abstraction may serve checked UNSAT and cores
without serving a general model. `get-model` and `get-value` always require model production and a current SAT model.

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

## Responses and proof export

Successful state-changing commands emit `success` only while `:print-success` is true. Checks, model values, option
values, information, `unsupported`, and `(error "...")` responses are emitted regardless of that option. Unsupported
command, option, and information requests emit `unsupported`; malformed or invalid requests emit a located error outside
competition. Plain mode can continue after an error, but a failed state-changing command can make later checks
`unknown` and invalidate artifact access until recovery or reset. The process exits unsuccessfully if a command fails. `get-proof`
and `:produce-proofs` are unsupported, even in a `--proofs` run. With a proofs-enabled build,
`--proofs --proof-output=PATH` writes a bounded-fragment Alethe UNSAT certificate to a predeclared empty regular file
for independent post-exit validation. It accepts one check per process and fails without a logical status when the proof
shape cannot be exported.

The accepted language is a subset of
[SMT-LIB 2.6](https://smt-lib.org/papers/smt-lib-reference-v2.6-r2024-09-20.pdf). The `:timeout` option is solver-specific;
zero means unlimited. `:all-statistics` is available when the current check retained statistics, including after an
ordinary `unknown` answer.
