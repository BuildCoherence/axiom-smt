# String reference vectors

Independent expected answers for the concrete-word and exact-integer kernels of the SMT-LIB Strings theory, computed by
`tools/bench/string_reference_vectors.py` from plain-Python definitions that share nothing with the Rust kernels, then
confirmed row by row by cvc5 and by Z3. Ground truth for the `certify::strings` kernels. The tracked fixture holds every
generated row:

op: one of the 17 catalog operations (`++`, `len`, `at`, `substr`, `indexof`, `contains`, `prefixof`, `suffixof`, `<`,
`<=`, `replace`, `replace_all`, `is_digit`, `to_int`, `from_int`, `to_code`, `from_code`); args: space-separated, a word
as a code-point list (`[97,98]`) or an integer as decimal (possibly beyond any machine word); expected: a word `[..]`,
an integer, or `true`/`false`; cvc5 / z3: solver verdicts, `true` when the ground assertion answers sat and its negation
unsat, blank when unanswered, `false` on a disagreement.

Header: `#` lines (schema, tool sha256, seed, alphabet, per-operation word sets, integer range, cvc5/z3 version + binary
sha256 + flags, row count, arg format), then one column-name line, then one row per record. The exhaustive sweep covers
every word of length at most 3 over the alphabet `{0x30, 0x31, 0x41}` for the word-plus-integer operations and length at
most 2 for the multi-word operations, over every integer argument from `-2` to `5`, plus boundary rows (the last code
point and out-of-alphabet code points, the power-of-two integer boundaries `2^31`, `2^32`, `2^32 + 0x41`, and `2^63`
with their off-by-one neighbours and the negatives where the argument may be negative, indices and lengths beyond
`2^64`, leading zeros, 40-digit integers, and the empty word used everywhere).

Regenerate: `generate` (offline, no solvers, byte-deterministic), `confirm` (fill cvc5/z3 by row; solvers via
AXIOM_BENCH_CVC5 / AXIOM_BENCH_Z3), `--selftest` (offline recompute of every expectation plus hand values, no solver). A
row a solver does not answer stays blank and is counted; a row whose expectation a solver contradicts is a disagreement
and is reported in full rather than averaged away.

## Regex membership vectors

`regex_membership_vectors.tsv` is the second, independent table: for a concrete word, is the whole word in the language
of the given regular expression? It is computed by `tools/bench/regex_membership_vectors.py` from a plain-Python
bounded-set definition (the language of each expression as the set of words up to the length bound, built bottom-up, the
complement taken inside the bounded universe) that shares nothing with the interval interpreter of the Rust evaluator,
then confirmed row by row by cvc5 and by Z3 as a ground query on `(str.in_re word expression)`.

Columns: expression in SMT-LIB syntax, the word as a code-point list, the expected membership, and the cvc5 / z3
verdicts (`true` / `false` / blank, as above). The corpus is every depth-1 and depth-2 expression over a stated leaf set
using all fifteen `re.*` constructors (powers and loop bounds `0`..`3`, one reversed loop, one reversed range, one range
with a two-letter endpoint) against every word of length at most 4 over `{a, b}` plus words with one code point outside
that pair; the alphabet is `{a, b}` plus one code point past it so that `re.comp` and `re.allchar` are tested beyond the
small alphabet.

The tracked fixture holds the unique rows (identical `(expression, word, expected)` rows emitted once). A Rust test
reads it, parses the SMT-LIB expression column with a reader written in the test, and confirms every row by the
`certify::regex_membership` evaluator, failing on a malformed row, an unknown constructor, or a row count below the
header's. A second test reads the NFA reference table (`../nfa/reference-vectors.tsv`) and confirms every `member` row
through the same evaluator.

Regenerate: `generate` (offline, no solvers, byte-deterministic), `confirm` (fill cvc5/z3 by row), `--selftest` (offline
recompute, no solver). As with the string table, a row a solver does not answer stays blank and is counted; a row whose
expectation a solver contradicts is a disagreement and is reported in full.
