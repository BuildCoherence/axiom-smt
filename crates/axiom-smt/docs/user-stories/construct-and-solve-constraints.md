---
type: user-story
---

# Construct and solve constraints

As an SMT evaluation runner or Rust crate caller, I want to submit constraints through a CLI or native Rust API and
receive sound results, so that I can use the same solver in competition workflows and applications.

The CLI and Rust API share the logical meaning of supported operations. Results identify supported capabilities and
preserve the original query's meaning when reporting models, unsat cores, or proofs. The CLI supports benchmark files
and interactive command streams; Rust callers construct expressions directly.
