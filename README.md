# axiom-smt

## Status

<!-- generated:headline -->
In our runs, scored the way SMT-COMP 2026 scores Best Overall (Single Query, 24-second view) on the SMT-COMP 2026 Single Query benchmarks, axiom-smt ranks second of the 7 solvers in our QF_Equality comparison; it did not enter SMT-COMP 2026. Yices2 ran on our machine in the same session; the other 5 are placed by their official SMT-COMP 2026 results on other hardware, which we treat as indicative. Across all 19 divisions, sampled outside QF_Equality and QF_Datatypes, it scores an estimated 18.82 points; z3-BooledASS, the best single solver we compare with, scores 29.59 (official result, other hardware, indicative).
<!-- end:headline -->

A division's points are (decided share)² × log10(division size), negative after a wrong answer; share of best is
axiom-smt's points over the best compared solver's; QF_Equality is QF_UF plus QF_AX.

<!-- generated:chart -->
<picture>
  <source media="(prefers-color-scheme: dark)" srcset="bench/chart/share-dark.svg">
  <img alt="Share of best per measured commit" src="bench/chart/share-light.svg">
</picture>

Share of best for QF_Equality and for all divisions together, one mark per measured commit; measurements begin on 2026-11-28. The all-divisions mark compares with official SMT-COMP 2026 results on other hardware and is indicative.
<!-- end:chart -->

<!-- generated:divisions -->
| Division | Files run | axiom-smt points | Yices2 (measured here) | Best compared solver | Source of best | Share of best | Rank | Tie: wall and CPU time |
| --- | ---: | ---: | ---: | --- | --- | ---: | --- | --- |
| QF_Equality | 1,404 of 1,404 | 3.15 | 3.15 | Yices2 3.15 | measured here | 1.00 | second of 7 | wall 68.4 s vs 42.2 s, CPU 65.4 s vs 39.7 s (Yices2) |
| QF_Datatypes | 544 of 544 | 1.84 | not entered | Z3-Z3++ 0.87 | official, other hardware | 2.12 | first of 6 |  |
| QF_Equality+LinearArith | 600 of 1,874 | 1.95 (estimate) | 2.56 | z3-BooledASS 2.67 | official, other hardware | 0.73 | sixth of 6 |  |
| QF_Equality+Bitvec | 600 of 2,617 | 1.80 (estimate) | 2.56 | bitwuzla-dandelion-base 2.64 | official, other hardware | 0.68 | fifth of 8 |  |
| QF_Bitvec | 600 of 2,540 | 2.00 (estimate) | −6.81, [wrong answer (official rules applied)](bench/points/2026/20261128T023756Z-sq2026-24s-yices2-a643da127cec.rows.tsv) | Bitwuzla-MachBV 3.04 | official, other hardware | 0.66 | sixth of 13 |  |
| Bitvec | 600 of 608 | 1.19 (estimate) | not entered | Bitwuzla-fixed 2.22 | official, other hardware | 0.54 | sixth of 8 |  |
| QF_LinearRealArith | 600 of 766 | 1.01 (estimate) | 2.01 | Yices2 2.01 | measured here | 0.50 | sixth of 8 |  |
| Equality | 600 of 1,684 | 0.07 (estimate) | 0.01 | cvc5-cvc5-xyz 0.17 | official, other hardware | 0.44 | second of 6 |  |
| QF_Strings | 600 of 7,633 | 1.52 (estimate) | not entered | Z3-Noodler 3.46 | official, other hardware | 0.44 | fifth of 6 |  |
| QF_LinearIntArith | 600 of 1,965 | 0.96 (estimate) | 2.26 | Yices2 2.26 | measured here | 0.42 | eighth of 10 |  |
| QF_NonLinearRealArith | 600 of 1,020 | 0.83 (estimate) | 2.15 | Z3-GEX 2.31 | official, other hardware | 0.36 | eighth of 10 |  |
| QF_Equality+NonLinearArith | 600 of 631 | 0.43 (estimate) | 1.20 | Z3-alpha2 1.24 | official, other hardware | 0.34 | fifth of 7 |  |
| Equality+LinearArith | 600 of 6,438 | 0.58 (estimate) | not entered | z3-BooledASS-base 2.08 | official, other hardware | 0.28 | fourth of 5 |  |
| Equality+NonLinearArith | 600 of 4,152 | 0.30 (estimate) | not entered | z3-BooledASS 1.46 | official, other hardware | 0.21 | fourth of 5 |  |
| Arith | 600 of 1,255 | 0.40 (estimate) | not entered | Z3-GEX 2.08 | official, other hardware | 0.19 | seventh of 10 |  |
| QF_NonLinearIntArith | 600 of 2,857 | 0.36 (estimate) | 1.85 | Z3-GEX 1.94 | official, other hardware | 0.19 | eighth of 10 |  |
| QF_FPArith | 600 of 1,476 | 0.36 (estimate) | not entered | bitwuzla-dandelion-base 2.66 | official, other hardware | 0.13 | sixth of 7 |  |
| Equality+MachineArith | 600 of 5,179 | 0.07 (estimate) | not entered | z3-BooledASS-base 0.95 | official, other hardware | 0.08 | fifth of 7 |  |
| FPArith | 600 of 1,178 | 0.00 (estimate) | not entered | Bitwuzla 2.52 | official, other hardware | 0.00 | seventh of 7 |  |

**Total:** axiom-smt 18.82 (estimate, measured here). Best single compared solver, z3-BooledASS: 29.59 (official result, other hardware, indicative). Best compared solver in each division, summed: 39.72 (mixed: measured here where noted, otherwise official result, other hardware, indicative).

**Measured on:** SMT-COMP 2026 Single Query selection (SMT-LIB 2025), spec `sq2026-24s`, 12,148 files; 24 s scored (killed at 25 s), 8 GiB, one core per run; AMD Ryzen Threadripper 9970X 32-Cores, a shared machine running 18 runs at once. axiom-smt commit `8238d8f1ed4d`, `certify` build. Compared: Yices2 (SMT-COMP 2026 submission, measured here on 2026-11-28, QF_Equality rerun in the same session); every other solver from the official SMT-COMP 2026 results on the competition's hardware and limits (indicative: their times are not comparable with ours). Data point of 2026-11-28.
<!-- end:divisions -->

## How answers are checked

## Support by logic

## Install and use

## Reproduce the numbers

## What we are improving next

## How these numbers relate to SMT-COMP

## License

axiom-smt is free software under the GNU General Public License, version 3. Coherence Labs also offers a commercial
license for uses the GPL does not allow; contact contact@coherencelabs.net. axiom-smt links GMP (LGPL-3.0-or-later)
through the `rug` crate; see NOTICE. Contributions need the contributor agreement in CLA.md.

Credits: SMT-LIB 2025 benchmark fixtures (CC BY 4.0; [non-incremental record](https://doi.org/10.5281/zenodo.16740866),
[incremental record](https://doi.org/10.5281/zenodo.15493096)), SMT-COMP 2026 data and scrambler, Dolmen, and BenchExec.
