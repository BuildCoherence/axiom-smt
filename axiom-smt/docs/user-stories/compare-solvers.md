---
type: user-story
---

# Compare SMT solvers

As an SMT solver developer, I want to compare candidate solvers on the same benchmark inputs under recorded resource
limits, so that I can identify real gains and regressions with evidence I can inspect.

The comparison preserves each solver's answer, execution outcome, resource measurements, and raw output. A failed or
incomplete execution does not count as a successful answer. Comparisons need enough run identity and invocation context
to distinguish independent measurements and reproduce their conditions.
