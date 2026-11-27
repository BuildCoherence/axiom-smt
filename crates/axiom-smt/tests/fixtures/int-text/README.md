# Integer arithmetic preparation fixtures

Seed: 0x51A7E5. Run python3 regenerate.py in this directory to regenerate terms.tsv. Python's standard-library generator
emits 2,000 terms: 1,000 LIA, 500 UFLIA, 250 IDL and 250 UFIDL. Each row contains an id, logic, native term, oracle term
and form family. IDL rows use bounds or unit differences.

The Rust evidence driver prepares the native term, prints the stored graph and freshly renamed prepared definition
bodies, and emits a solver script asserting that the original term differs from its prepared print or any exact constant
annotation differs from the printed node. Every portable script must be unsat under both reference solvers. A solver
error or absent answer is separate evidence.

Divisibility rows retain the exact native index and a native print artifact. Their oracle column independently spells
divisible(n,t) as (= (mod t n) 0). This translation is only for the reference check. It does not rewrite preparation.

Regenerate solver scripts with the ignored integer_generated_evidence Rust test, setting ARITHMETIC_OUTPUT to an
evidence directory. The ordinary fixture test pins row ids, logic counts and form coverage. The library-count fixture
records one complete reader outcome per archive member, independently of solver status.
