# Dormant bit-vector text fixtures

These fixtures exercise crate-private preparation. Public commands continue to refuse bit-vector input.

- `hand.tsv`: prefix commands, term, expected sort (`Bool` or `BV`), expected width, root operator.
- `malformed.tsv`: complete script, expected typed error kind, start byte, exclusive end byte.
- `generated.tsv`: prefix commands, original term, prepared term printed through shared lets, cvc5 answer, Z3 answer.

The generated corpus has 1,500 closed terms. Seed: `0x6b76`. Widths: 1–12, 33, 64, 65, 100. It includes every supported
operator, zero divisors, parallel and shadowing lets, parameterized definitions, and accepted associative forms. Both
solver columns record `unsat` for disagreement between original and printed terms. Boolean disagreement uses `xor`;
vector disagreement uses `distinct`. The formula `(_ bv1 65)` retains an exact value without allocating by width.

Run the in-crate tests with `cargo test --lib bv_syntax`. The ignored `print_sample` test consumes `BV_TEXT_TERMS` and
writes `BV_TEXT_PRINTED`. The ignored `whole_file_sample` test consumes a newline-delimited `BV_TEXT_PATHS` file and
appends rows to `BV_TEXT_OUTPUT`; `BV_TEXT_NODE_BUDGET` optionally bounds each preparation. These tests alone enter the
new reader.

Reference evidence can be regenerated with
`tools/bench/bv_text_evidence.py confirm --binary TEST_BINARY --output OUTPUT_DIRECTORY --fixture tests/fixtures/bv-text/generated.tsv`.
Supply `--cvc5` and `--z3`, or set `AXIOM_BENCH_CVC5` and `AXIOM_BENCH_Z3`. The `malformed` mode checks every malformed
script separately. Solver runs have a 120-second kill timeout and a 16,000,000 KiB virtual-memory limit. The library
mode uses four processes with a 300-second timeout per file, the same memory limit, and a resumable `library.tsv`
done-list.

Eight malformed rows are accepted by at least one reference tool: Z3 accepts two out-of-range decimal literals, a
declared sort and three operands of `bvxnor`; cvc5 accepts two quantified Boolean scripts; both accept duplicate let
binders and `push`. These remain refusals. The decimal-literal rule requires the value to fit; `QF_BV` excludes
quantifiers and declared sorts; `bvxnor` has binary arity; simultaneous let binders must be distinct. The file driver
refuses `push` by its non-incremental contract. Malformed probes request no satisfiability answer, avoiding a vacuous
answer after a discarded assertion. The width type is `u32`, with checked result-width arithmetic.

Core `=>`, `=` and `distinct` retain their n-ary source forms. Their standard attributes are respectively
right-associative, chainable and pairwise. The left-associative operators become binary left-nested nodes: `and`, `or`,
`xor`, `concat`, `bvand`, `bvor`, `bvxor`, `bvadd`, `bvmul`. The original operator identities remain unchanged
throughout preparation.

The test-gated lowering consumes prepared graphs and their environment through the existing IR constructors. `bvneg` and
the five division operators have no engine kind and receive typed refusals. The three shifts lower to their own kinds.
`bvcomp` receives a separate refusal because the composed path excludes it. Equality chains become adjacent binary
equalities joined by conjunction; implications nest right; distinctness retains all operands in one node. Definitions
substitute their prepared bodies. Only declared constants become variables. Constants pass exact,
least-significant-first bits to the IR store.

The file pipe freezes the lowered roots and calls the composed compiler and decision path with request budgets and
control. The source freezer accepts every nonzero width and refuses word-valued `ite`. The compiler refuses shape and
bitwise kinds. The trusted operation table refuses distinctness above three operands. Widths within `BV_WIDTH_BOUND` use
the bounded checker; wider operations use the controlled circuit compare before SAT clause insertion. The independent
evaluator checks candidate roots and every decoded node against the frozen source. The path carries word values as bits
and exact integers. The evaluator lacks the three shifts, so a shift-containing SAT candidate receives a typed refusal.
The delivered `bvsdivo` circuit is refused above 64 bits until its exact constant repair lands. UNSAT still requires
every operation check. Stopped or incomplete runs produce no answer. A failed lowering can leave declarations, sorts,
and nodes in the caller's scratch context and arena; discard those stores before retrying.

`lower-problems.tsv` pins the seeded problem index, original script SHA256, pipe answer, both reference answers, and
both model write-back answers (`-` for unsat). The generator's `problems` mode uses seed `0x62766c`, widths 1–4, 1–12
assertions, arithmetic, all eight comparisons, all eight overflow predicates, and Boolean structure. It includes shared
lets, parameterized definitions, normalized quoted names, and declaration order different from name order. The generated
scripts and returned model assertions stay in the chosen evidence directory.

Run `cargo test --lib elaboration::bv_syntax::lowering` for the hand cases. The ignored
`elaboration::bv_syntax::lowering::pipe::whole_files` test reads `BV_LOWER_PATHS`, appends one complete row per file to
`BV_LOWER_OUTPUT`, and skips completed paths on rerun. Set `BV_LOWER_DECIDE=1` to request checked answers;
`BV_LOWER_NODE_BUDGET` and `BV_LOWER_SECONDS` bound work. Rows contain path, status, prepared-graph blocking categories,
serialized model assertions, and the primary typed refusal or phase metrics. Missing-kind categories follow every
argument lowered; circuit and model categories follow output dependencies after definition substitution. Tabs and
newlines within quoted names are escaped in the row and restored before solver write-back.

`tools/bench/bv_lower_evidence.py confirm --binary TEST_BINARY --output OUTPUT_DIRECTORY` generates and compares 3,000
problems by default. Supply both solvers with `--cvc5` and `--z3`, or `AXIOM_BENCH_CVC5` and `AXIOM_BENCH_Z3`.
`--fixture tests/fixtures/bv-text/lower-problems.tsv` writes the compact result table. `library --paths PATH_LIST`
reads, lowers, and compiles every listed file; `decide --paths PATH_LIST` decides the compiled candidates with a
60-second kill timeout. Both modes resume from their per-file JSONL rows. Reference runs use a 120-second kill timeout
and 16,000,000 KiB virtual-memory limit. Reference disagreement or an abnormal end is retained explicitly; a wrong
answer or model stops comparison.

`tools/bench/bv_lower_mutations.py --tree REPOSITORY --output OUTPUT_DIRECTORY` changes one lowering behavior at a time,
requires its named test to fail, and restores and verifies the exact original bytes after each alteration.

The generator's `wide` mode uses seed `0x627677`, widths 5–64 and 100 problems each at widths 65, 100, and 257. Every
width includes SAT and UNSAT witnesses. Shift problems are UNSAT because the supplied model evaluator lacks shift kinds.
The generator exercises `bvsdivo` through width 64 and uses addition for its wider slots.
`bv_lower_evidence.py confirm --generation-mode wide` compares the original problems and model equalities with both
solvers. `wide-problems.tsv` pins the same seven columns as the small-problem fixture.

`BV_WIDE_AIG_VARS`, `BV_WIDE_AIG_CLAUSES`, and `BV_WIDE_AIG_WORK` select request circuit budgets. `BV_WIDE_COMPARE_WORK`
bounds each controlled operation compare; `BV_WIDE_MODEL_NODES` bounds the independent evaluator table, including
decoded-value equality checks. The defaults come from the existing pipe and compare budgets. No width limit replaces the
removed source limit.

`bv_wide_library.py --binary TEST_BINARY --paths PATH_LIST --output OUTPUT_DIRECTORY` decides files on one core each,
with a 60-second kill timeout and the same memory limit. `--cores` selects the worker cores. Both reference runs use 60
seconds; `--references` reuses matching original-file hashes from an earlier run. Complete JSONL rows make the run
resumable. Rows record compile, operation-check, search, and model-check time, gate count, and child peak memory.

`bv_wide_mutations.py --tree REPOSITORY --output OUTPUT_DIRECTORY` plants the ten wide-path faults, requires named
behavioral failures, and restores each source byte for byte.
