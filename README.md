# axiom-smt

axiom-smt is an SMT solver written in Rust, with its own CDCL SAT solver. It reads SMT-LIB 2.6 from a file or standard
input and answers `sat`, `unsat` or `unknown`. It is not finished: we are hill climbing on the numbers below in the open,
and each mark on the chart is a measured commit. In the latest run, on the SMT-COMP 2026 Single Query benchmarks (every
QF_Equality and QF_Datatypes file, a fixed sample elsewhere) with a 24-second limit,
<!-- generated:full_logics -->it decides every QF_AX and QF_UF file; <!-- end:full_logics --><!-- generated:scope -->against the best SMT-COMP 2026 entrant measured here (each division's winner, plus QiuQi) it is on par in 8 more logics and partial in 57 logics, and it decides no file yet in 21 logics<!-- end:scope -->.

## Status

<!-- generated:headline -->
In our runs, scored the way SMT-COMP 2026 scores Best Overall (Single Query, 24-second view) on the SMT-COMP 2026 Single Query benchmarks, with each division's SMT-COMP 2026 winner run on our machine on the same files and wall-time limit, axiom-smt ties the QF_Equality winner, Yices2, on points and ranks behind it on wall time (measured here, same session); it did not enter SMT-COMP 2026. Of the other 18 divisions, it scores above the winner in QF_Datatypes (Z3-Z3++) and trails it in the other 17 (measured here). Across all 19 divisions, sampled outside QF_Equality and QF_Datatypes, it scores an estimated 26.16 points; the division winners score 40.76 together (measured here). SMTInterpol and Z3-GEX ran with 4 cores per run; every other solver, axiom-smt included, ran on one.
<!-- end:headline -->

A division's points are (decided share)² × log10(division size), or −2 × log10(division size) after any wrong answer;
share of best is axiom-smt's points over the best compared solver's; QF_Equality is QF_UF plus QF_AX.

<!-- generated:chart -->
<picture>
  <source media="(prefers-color-scheme: dark)" srcset="bench/chart/share-dark.svg">
  <img alt="Share of best per measured commit" src="bench/chart/share-light.svg">
</picture>

One mark per measured commit; measurements begin on 2026-11-28. QF_Equality: axiom-smt's points over its 2026 winner's (Yices2, measured here). All divisions: axiom-smt's total over the 19 division winners' points summed (measured here).
<!-- end:chart -->

<!-- generated:divisions -->
| Division | Files run | axiom-smt points | 2026 winner (measured here) | Share of winner | Against the winner | Yices2 (measured here) | Best compared solver (first score) | Source of best | Share of best | Rank |
| --- | ---: | ---: | --- | ---: | --- | ---: | --- | --- | ---: | --- |
| QF_Equality | 1,404 of 1,404 | 3.15 | Yices2 3.15 | 1.00 | ties on points, behind on wall time | 3.15 | Yices2 3.15 | measured here | 1.00 | second of 7 |
| QF_Datatypes | 544 of 544 | 1.86 | Z3-Z3++ 0.92 | 2.02 | beats | not in its 2026 entry | Z3-Z3++ 0.87 | official result, other hardware, indicative | 2.14 | first of 6 |
| QF_Strings | 600 of 7,633 | 3.43 (estimate) | Z3-Noodler 3.48 | 0.99 | trails | not in its 2026 entry | Z3-Noodler 3.46 | official result, other hardware, indicative | 0.99 | second of 6 |
| QF_Bitvec | 600 of 2,540 | 2.81 (estimate) | Bitwuzla-MachBV 3.20 | 0.88 | trails | −6.81, [wrong answer (official rules applied)](bench/points/2026/20261128T023756Z-sq2026-24s-yices2-a643da127cec.rows.tsv) | Bitwuzla 3.00 | official result, other hardware, indicative | 0.94 | fourth of 13 |
| QF_Equality+LinearArith | 600 of 1,874 | 1.96 (estimate) | SMTInterpol 2.69 (4 cores) | 0.73 | trails | 2.56 | z3-BooledASS-base 2.67 | official result, other hardware, indicative | 0.73 | sixth of 6 |
| QF_Equality+Bitvec | 600 of 2,617 | 1.91 (estimate) | Bitwuzla 2.76 | 0.69 | trails | 2.56 | bitwuzla-dandelion-base 2.64 | official result, other hardware, indicative | 0.72 | fifth of 8 |
| FPArith | 600 of 1,178 | 1.76 (estimate) | Bitwuzla 2.58 | 0.68 | trails | not in its 2026 entry | Bitwuzla 2.52 | official result, other hardware, indicative | 0.70 | third of 7 |
| QF_FPArith | 600 of 1,476 | 1.76 (estimate) | Bitwuzla 2.72 | 0.65 | trails | not in its 2026 entry | bitwuzla-dandelion-base 2.66 | official result, other hardware, indicative | 0.66 | fourth of 7 |
| Bitvec | 600 of 608 | 1.44 (estimate) | Bitwuzla 2.24 | 0.64 | trails | not in its 2026 entry | Bitwuzla 2.20 | official result, other hardware, indicative | 0.66 | fourth of 8 |
| QF_LinearRealArith | 600 of 766 | 1.18 (estimate) | Yices2 2.01 | 0.59 | trails | 2.01 | Yices2 2.01 | measured here | 0.59 | sixth of 8 |
| QF_LinearIntArith | 600 of 1,965 | 1.20 (estimate) | Yices2 2.26 | 0.53 | trails | 2.26 | Yices2 2.26 | measured here | 0.53 | eighth of 10 |
| Equality | 600 of 1,684 | 0.07 (estimate) | cvc5-cvc5-xyz 0.15 | 0.47 | trails | 0.01 | cvc5 0.16 | official result, other hardware, indicative | 0.44 | second of 6 |
| QF_NonLinearRealArith | 600 of 1,020 | 1.04 (estimate) | Z3-GEX 2.41 (4 cores) | 0.43 | trails | 2.15 | Z3-GEX 2.31 | official result, other hardware, indicative | 0.45 | eighth of 10 |
| QF_Equality+NonLinearArith | 600 of 631 | 0.44 (estimate) | Z3-alpha2 1.34 | 0.32 | trails | 1.20 | Z3-alpha2 1.24 | official result, other hardware, indicative | 0.35 | fifth of 7 |
| Arith | 600 of 1,255 | 0.67 (estimate) | Z3-GEX 2.31 (4 cores) | 0.29 | trails | not in its 2026 entry | Z3-GEX 2.08 | official result, other hardware, indicative | 0.32 | seventh of 10 |
| Equality+LinearArith | 600 of 6,438 | 0.59 (estimate) | cvc5 2.04 | 0.29 | trails | not in its 2026 entry | z3-BooledASS-base 2.08 | official result, other hardware, indicative | 0.28 | fourth of 5 |
| QF_NonLinearIntArith | 600 of 2,857 | 0.53 (estimate) | Z3-GEX 2.18 (4 cores) | 0.24 | trails | 1.85 | Z3-GEX 1.94 | official result, other hardware, indicative | 0.27 | eighth of 10 |
| Equality+NonLinearArith | 600 of 4,152 | 0.30 (estimate) | cvc5 1.35 | 0.22 | trails | not in its 2026 entry | z3-BooledASS-base 1.46 | official result, other hardware, indicative | 0.21 | fourth of 5 |
| Equality+MachineArith | 600 of 5,179 | 0.07 (estimate) | cvc5 0.96 | 0.08 | trails | not in its 2026 entry | z3-BooledASS-base 0.95 | official result, other hardware, indicative | 0.08 | fifth of 7 |

Points marked (estimate) come from the sample; the others are exact. 2026 winner: the division's first eligible entry in the official SMT-COMP 2026 24-second standings, run here on the same files as axiom-smt and scored only in the logics it entered in 2026. Share of winner is axiom-smt's points over the winner's; against the winner compares points, then wall time. SMTInterpol and Z3-GEX ran with 4 cores per run; every other solver, axiom-smt included, ran on one. The first score's columns follow: ranks place axiom-smt (measured here) among one entry per compared solver family; except Yices2, those entries are placed by official result, other hardware, indicative. An entry named -base is the base solver that SMT-COMP 2026 ran beside a derived entry, outside its competitive ranking. "Not in its 2026 entry" means Yices2 did not enter that division in SMT-COMP 2026.

QF_Equality: tied on points with Yices2 (measured here, same session); Yices2 ranks ahead on wall time: Yices2 21.0 s wall and 19.3 s CPU, axiom-smt 31.3 s wall and 29.5 s CPU, over the files decided within 24 seconds.

**Total:** axiom-smt 26.16 (estimate, measured here). Each division's 2026 winner, summed: 40.76 (measured here). First score: best single compared solver, z3-BooledASS-base: 29.57 (official result, other hardware, indicative). Best compared solver in each division, summed: 39.65 (mixed: measured here where noted, otherwise official result, other hardware, indicative).

**Measured on:** SMT-COMP 2026 Single Query selection (SMT-LIB 2025), spec `sq2026-24s`, 12,148 files; 24 s scored (killed at 25 s), 8 GiB, 1 core per run; AMD Ryzen Threadripper 9970X 32-Cores, a shared machine running 18 runs at once. axiom-smt commit `d56d0419047e`, `certify` build, run as `axiom-smt --competition=single-query FILE`. Compared: Yices2 2.7.0 (build of 2026-06-08), the SMT-COMP 2026 submission, measured here on 2026-11-28 with QF_Equality rerun in the same session, Yices2 2.7.0 (build of 2026-06-08), the SMT-COMP 2026 submission, measured here on 2026-12-01 with QF_Equality rerun in the same session; the division winners Bitwuzla, Bitwuzla-MachBV, cvc5, cvc5-cvc5-xyz, SMTInterpol, Z3-alpha2, Z3-GEX, Z3-Noodler and Z3-Z3++, plus QiuQi, each the SMT-COMP 2026 submission, measured here on 2026-11-29 in a separate session, 18 runs at once, with the same files, wall-time and memory limits; in the first score's columns, every other solver from the official SMT-COMP 2026 results on the competition's hardware and limits (indicative: their times are not comparable with ours). `sat` models were not checked by Dolmen in this run. Data point of 2026-12-01. QF_Equality comes from the later data point of 2026-12-01: commit `d56d0419047e`, `certify` build, run as `axiom-smt --competition=single-query FILE`, with Yices2 in the same session, 4 runs at once, each solver binary started by BenchExec with no wrapper inside the measured time.
<!-- end:divisions -->

## How answers are checked

- **Before printing.** Every `sat` answer's model is checked against the original assertions, in every build. The
  `certify` build, which is the one benchmarked here and the one `nix run` uses, also checks every `unsat` answer:
  for some logics it re-checks the whole Boolean refutation, for others it checks the theory steps and trusts the
  learned clauses. When a check fails, axiom-smt does not print `sat` or `unsat`; it prints `unknown` or an error.
- **In every benchmark run.** Each answer is compared with the file's `:status` and with the answers of the compared
  solvers we ran on the same machine. An answer that contradicts a known status scores as it would in SMT-COMP, making
  its division's points negative, and its division and logic rows link to its record in `bench/wrong-answers.toml`. An
  answer that contradicts a compared solver on a file with no known status counts against axiom-smt until it is
  settled; one that nothing contradicts counts as decided, as in SMT-COMP. Checking `sat` models with
  [Dolmen](https://github.com/Gbury/dolmen) in every run is planned; the "Measured on" line says whether a run did.
- **Before a change lands.** Every solver change must pass a wrong-answer check on a fixed sample across logics, run on
  the `certify` build.
- **Proofs.** A build with the `proofs` feature can write an Alethe proof of a QF_UF `unsat` answer, for a bounded
  fragment: `axiom-smt --proofs --proof-output=PATH file.smt2`, where PATH is an existing empty file and the input has
  one `check-sat`. `get-proof` is not supported.

If you find a wrong answer, please report it with the
[wrong-answer form](https://github.com/BuildCoherence/axiom-smt/issues/new?template=wrong-answer.yml).
Reports are tracked under [soundness](https://github.com/BuildCoherence/axiom-smt/labels/soundness).
For security problems, see [SECURITY.md](SECURITY.md).

## Support by logic

<!-- generated:support -->
Columns: files run; answers decided by axiom-smt (sat / unsat) and by the best compared solver on the same files within 24 seconds; files axiom-smt did not decide (unknown, timeout, memout, crash or error; the data point rows give each cause); and a status. `on par`: at least 95% of the best compared solver's decided files; `partial`: some files decided, below that; `none yet`: no file decided; `refused`: axiom-smt declares the logic unsupported. A division is on par when its share of winner is at least 95%. The best compared solver is the SMT-COMP 2026 entrant measured here that decides the most files in that logic among those that entered it in 2026: each division's winner, plus QiuQi. Models, unsat cores and push/pop come from the SMT-COMP 2026 entry check in `tools/submission/participations-evidence.tsv`: `yes`, it validated at least one model, unsat core or incremental answer in that logic; `untested`, the logic is accepted but nothing was validated; `no`, not supported; `-`, that track has no such logic. `yes` does not mean every file is decided.

<details open>
<summary><b>QF_Equality</b> (2 logics): on par</summary>

| Logic | Files run | axiom-smt sat / unsat | Best compared | Not decided | Models | Unsat cores | Push/pop | Status |
| --- | ---: | ---: | --- | ---: | --- | --- | --- | --- |
| QF_AX | 300 | 142 / 158 | 300 (Yices2, measured here) | 0 | yes | yes | - | on par |
| QF_UF | 1,104 | 467 / 637 | 1,104 (Yices2, measured here) | 0 | yes | yes | yes | on par |

</details>
<details>
<summary><b>QF_Datatypes</b> (2 logics): on par</summary>

| Logic | Files run | axiom-smt sat / unsat | Best compared | Not decided | Models | Unsat cores | Push/pop | Status |
| --- | ---: | ---: | --- | ---: | --- | --- | --- | --- |
| QF_DT | 344 | 55 / 194 | 315 (Z3-Z3++, measured here) | 95 | yes | yes | - | partial |
| QF_UFDT | 200 | 99 / 100 | 29 (cvc5-cvc5-xyz, measured here) | 1 | yes | yes | - | on par |

</details>
<details>
<summary><b>QF_Strings</b> (3 logics): on par</summary>

| Logic | Files run | axiom-smt sat / unsat | Best compared | Not decided | Models | Unsat cores | Push/pop | Status |
| --- | ---: | ---: | --- | ---: | --- | --- | --- | --- |
| QF_S | 191 | 40 / 122 | 162 (Z3-Noodler, measured here) | 29 | - | yes | - | on par |
| QF_SLIA | 394 | 264 / 123 | 391 (Z3-Noodler, measured here) | 7 | - | yes | - | on par |
| QF_SNIA | 15 | 15 / 0 | 15 (Z3-Noodler, measured here) | 0 | - | untested | - | on par |

</details>
<details>
<summary><b>QF_Bitvec</b> (1 logic): partial</summary>

| Logic | Files run | axiom-smt sat / unsat | Best compared | Not decided | Models | Unsat cores | Push/pop | Status |
| --- | ---: | ---: | --- | ---: | --- | --- | --- | --- |
| QF_BV | 600 | 263 / 282 | 582 (Bitwuzla-MachBV, measured here) | 55 | yes | untested | yes | partial |

</details>
<details>
<summary><b>QF_Equality+LinearArith</b> (7 logics): partial</summary>

| Logic | Files run | axiom-smt sat / unsat | Best compared | Not decided | Models | Unsat cores | Push/pop | Status |
| --- | ---: | ---: | --- | ---: | --- | --- | --- | --- |
| QF_ALIA | 60 | 4 / 27 | 59 (SMTInterpol, measured here) | 29 | yes | untested | yes | partial |
| QF_AUFLIA | 154 | 72 / 65 | 154 (Yices2, measured here) | 17 | yes | untested | yes | partial |
| QF_UFDTLIA | 32 | 1 / 0 | 13 (SMTInterpol, measured here) | 31 | yes | untested | - | partial |
| QF_UFDTLIRA | 9 | 4 / 3 | 9 (SMTInterpol, measured here) | 2 | yes | yes | - | partial |
| QF_UFIDL | 95 | 34 / 8 | 64 (SMTInterpol, measured here) | 53 | yes | untested | - | partial |
| QF_UFLIA | 95 | 69 / 16 | 90 (Yices2, measured here) | 10 | yes | untested | yes | partial |
| QF_UFLRA | 155 | 86 / 66 | 155 (Yices2, measured here) | 3 | yes | yes | yes | on par |

</details>
<details>
<summary><b>QF_Equality+Bitvec</b> (4 logics): partial</summary>

| Logic | Files run | axiom-smt sat / unsat | Best compared | Not decided | Models | Unsat cores | Push/pop | Status |
| --- | ---: | ---: | --- | ---: | --- | --- | --- | --- |
| QF_ABV | 420 | 268 / 124 | 417 (Bitwuzla, measured here) | 28 | yes | yes | yes | partial |
| QF_AUFBV | 26 | 7 / 8 | 17 (Yices2, measured here) | 11 | yes | yes | yes | partial |
| QF_UFBV | 128 | 10 / 19 | 94 (Bitwuzla, measured here) | 99 | yes | yes | yes | partial |
| QF_UFBVDT | 26 | 0 / 0 | none entered | 26 | yes | untested | - | none yet |

</details>
<details>
<summary><b>FPArith</b> (4 logics): partial</summary>

| Logic | Files run | axiom-smt sat / unsat | Best compared | Not decided | Models | Unsat cores | Push/pop | Status |
| --- | ---: | ---: | --- | ---: | --- | --- | --- | --- |
| BVFP | 109 | 71 / 1 | 106 (Bitwuzla, measured here) | 37 | - | untested | yes | partial |
| BVFPLRA | 136 | 76 / 15 | 136 (Bitwuzla, measured here) | 45 | - | untested | yes | partial |
| FP | 326 | 23 / 251 | 283 (Bitwuzla, measured here) | 52 | - | untested | - | on par |
| FPLRA | 29 | 14 / 0 | 25 (Bitwuzla, measured here) | 15 | - | untested | - | partial |

</details>
<details>
<summary><b>QF_FPArith</b> (8 logics): partial</summary>

| Logic | Files run | axiom-smt sat / unsat | Best compared | Not decided | Models | Unsat cores | Push/pop | Status |
| --- | ---: | ---: | --- | ---: | --- | --- | --- | --- |
| QF_ABVFP | 198 | 42 / 125 | 198 (Bitwuzla, measured here) | 31 | yes | untested | yes | partial |
| QF_ABVFPLRA | 19 | 2 / 0 | 19 (Bitwuzla, measured here) | 17 | untested | untested | yes | partial |
| QF_AUFBVFP | 1 | 0 / 0 | 1 (Bitwuzla, measured here) | 1 | untested | untested | - | none yet |
| QF_BVFP | 191 | 91 / 85 | 189 (Bitwuzla, measured here) | 15 | yes | untested | yes | partial |
| QF_BVFPLRA | 37 | 18 / 5 | 35 (Bitwuzla, measured here) | 14 | yes | untested | yes | partial |
| QF_FP | 109 | 32 / 8 | 78 (Bitwuzla, measured here) | 69 | yes | untested | yes | partial |
| QF_FPLRA | 30 | 22 / 0 | 27 (Bitwuzla, measured here) | 8 | yes | untested | - | partial |
| QF_UFFPDTNIRA | 15 | 0 / 0 | none entered | 15 | untested | untested | - | none yet |

</details>
<details>
<summary><b>Bitvec</b> (1 logic): partial</summary>

| Logic | Files run | axiom-smt sat / unsat | Best compared | Not decided | Models | Unsat cores | Push/pop | Status |
| --- | ---: | ---: | --- | ---: | --- | --- | --- | --- |
| BV | 600 | 101 / 331 | 538 (Bitwuzla, measured here) | 168 | - | yes | yes | partial |

</details>
<details>
<summary><b>QF_LinearRealArith</b> (2 logics): partial</summary>

| Logic | Files run | axiom-smt sat / unsat | Best compared | Not decided | Models | Unsat cores | Push/pop | Status |
| --- | ---: | ---: | --- | ---: | --- | --- | --- | --- |
| QF_LRA | 403 | 136 / 112 | 337 (Yices2, measured here) | 155 | yes | yes | yes | partial |
| QF_RDL | 197 | 57 / 79 | 164 (Yices2, measured here) | 61 | yes | untested | - | partial |

</details>
<details>
<summary><b>QF_LinearIntArith</b> (3 logics): partial</summary>

| Logic | Files run | axiom-smt sat / unsat | Best compared | Not decided | Models | Unsat cores | Push/pop | Status |
| --- | ---: | ---: | --- | ---: | --- | --- | --- | --- |
| QF_IDL | 198 | 39 / 53 | 151 (Yices2, measured here) | 106 | yes | untested | - | partial |
| QF_LIA | 395 | 198 / 68 | 340 (Yices2, measured here) | 129 | yes | yes | yes | partial |
| QF_LIRA | 7 | 0 / 3 | 6 (Yices2, measured here) | 4 | untested | yes | - | partial |

</details>
<details>
<summary><b>Equality</b> (2 logics): partial</summary>

| Logic | Files run | axiom-smt sat / unsat | Best compared | Not decided | Models | Unsat cores | Push/pop | Status |
| --- | ---: | ---: | --- | ---: | --- | --- | --- | --- |
| UF | 344 | 35 / 35 | 75 (cvc5-cvc5-xyz, measured here) | 274 | - | yes | yes | partial |
| UFDT | 256 | 0 / 19 | 55 (cvc5-cvc5-xyz, measured here) | 237 | - | yes | - | partial |

</details>
<details>
<summary><b>QF_NonLinearRealArith</b> (1 logic): partial</summary>

| Logic | Files run | axiom-smt sat / unsat | Best compared | Not decided | Models | Unsat cores | Push/pop | Status |
| --- | ---: | ---: | --- | ---: | --- | --- | --- | --- |
| QF_NRA | 600 | 183 / 169 | 537 (Z3-GEX, measured here) | 248 | yes | untested | - | partial |

</details>
<details>
<summary><b>QF_Equality+NonLinearArith</b> (5 logics): partial</summary>

| Logic | Files run | axiom-smt sat / unsat | Best compared | Not decided | Models | Unsat cores | Push/pop | Status |
| --- | ---: | ---: | --- | ---: | --- | --- | --- | --- |
| QF_ANIA | 149 | 67 / 6 | 100 (Yices2, measured here) | 76 | yes | untested | yes | partial |
| QF_AUFNIA | 9 | 1 / 0 | 9 (Yices2, measured here) | 8 | untested | untested | - | partial |
| QF_UFDTNIA | 80 | 0 / 0 | 52 (Z3-alpha2, measured here) | 80 | yes | untested | - | none yet |
| QF_UFNIA | 314 | 133 / 5 | 237 (Yices2, measured here) | 176 | yes | untested | yes | partial |
| QF_UFNRA | 48 | 23 / 0 | 45 (Yices2, measured here) | 25 | yes | untested | yes | partial |

</details>
<details>
<summary><b>Arith</b> (4 logics): partial</summary>

| Logic | Files run | axiom-smt sat / unsat | Best compared | Not decided | Models | Unsat cores | Push/pop | Status |
| --- | ---: | ---: | --- | ---: | --- | --- | --- | --- |
| LIA | 144 | 43 / 35 | 108 (Z3-alpha2, measured here) | 66 | - | yes | yes | partial |
| LRA | 279 | 51 / 100 | 249 (Z3-GEX, measured here) | 128 | - | untested | yes | partial |
| NIA | 123 | 17 / 30 | 114 (Z3-alpha2, measured here) | 76 | - | untested | - | partial |
| NRA | 54 | 0 / 0 | 53 (Z3-GEX, measured here) | 54 | - | untested | - | none yet |

</details>
<details>
<summary><b>Equality+LinearArith</b> (10 logics): partial</summary>

| Logic | Files run | axiom-smt sat / unsat | Best compared | Not decided | Models | Unsat cores | Push/pop | Status |
| --- | ---: | ---: | --- | ---: | --- | --- | --- | --- |
| ALIA | 65 | 7 / 0 | 12 (cvc5, measured here) | 58 | - | untested | yes | partial |
| AUFDTLIA | 33 | 0 / 1 | 23 (cvc5, measured here) | 32 | - | untested | - | partial |
| AUFDTLIRA | 115 | 0 / 64 | 103 (cvc5, measured here) | 51 | - | yes | - | partial |
| AUFLIA | 67 | 1 / 33 | 52 (cvc5, measured here) | 33 | - | yes | - | partial |
| AUFLIRA | 68 | 0 / 44 | 60 (cvc5, measured here) | 24 | - | yes | - | partial |
| UFDTLIA | 53 | 0 / 13 | 39 (cvc5, measured here) | 40 | - | untested | - | partial |
| UFDTLIRA | 94 | 0 / 56 | 83 (cvc5, measured here) | 38 | - | yes | - | partial |
| UFIDL | 12 | 0 / 6 | 6 (cvc5, measured here) | 6 | - | yes | - | on par |
| UFLIA | 86 | 0 / 6 | 52 (cvc5, measured here) | 80 | - | yes | - | partial |
| UFLRA | 7 | 0 / 2 | 2 (cvc5, measured here) | 5 | - | yes | untested | on par |

</details>
<details>
<summary><b>QF_NonLinearIntArith</b> (2 logics): partial</summary>

| Logic | Files run | axiom-smt sat / unsat | Best compared | Not decided | Models | Unsat cores | Push/pop | Status |
| --- | ---: | ---: | --- | ---: | --- | --- | --- | --- |
| QF_NIA | 598 | 207 / 27 | 475 (Z3-GEX, measured here) | 364 | yes | untested | yes | partial |
| QF_NIRA | 2 | 0 / 0 | 1 (Z3-GEX, measured here) | 2 | untested | untested | - | none yet |

</details>
<details>
<summary><b>Equality+NonLinearArith</b> (8 logics): partial</summary>

| Logic | Files run | axiom-smt sat / unsat | Best compared | Not decided | Models | Unsat cores | Push/pop | Status |
| --- | ---: | ---: | --- | ---: | --- | --- | --- | --- |
| ANIA | 20 | 1 / 0 | 3 (cvc5, measured here) | 19 | - | untested | yes | partial |
| AUFDTNIRA | 79 | 0 / 42 | 59 (cvc5, measured here) | 37 | - | yes | - | partial |
| AUFNIA | 3 | 0 / 0 | 0 (cvc5, measured here) | 3 | - | untested | - | none yet |
| AUFNIRA | 48 | 0 / 4 | 10 (cvc5, measured here) | 44 | - | yes | untested | partial |
| UFDTNIA | 74 | 0 / 6 | 56 (cvc5, measured here) | 68 | - | untested | untested | partial |
| UFDTNIRA | 112 | 0 / 70 | 103 (cvc5, measured here) | 42 | - | untested | - | partial |
| UFNIA | 221 | 19 / 25 | 108 (cvc5, measured here) | 177 | - | untested | yes | partial |
| UFNIRA | 43 | 0 / 0 | 20 (cvc5, measured here) | 43 | - | yes | - | none yet |

</details>
<details>
<summary><b>Equality+MachineArith</b> (19 logics): partial</summary>

| Logic | Files run | axiom-smt sat / unsat | Best compared | Not decided | Models | Unsat cores | Push/pop | Status |
| --- | ---: | ---: | --- | ---: | --- | --- | --- | --- |
| ABV | 84 | 0 / 1 | 25 (cvc5-cvc5-xyz, measured here) | 83 | - | untested | - | partial |
| ABVFP | 15 | 0 / 0 | 10 (cvc5, measured here) | 15 | - | no | - | none yet |
| ABVFPLRA | 16 | 0 / 0 | 8 (cvc5, measured here) | 16 | - | no | no | none yet |
| AUFBV | 55 | 0 / 0 | 9 (cvc5, measured here) | 55 | - | untested | - | none yet |
| AUFBVDTLIA | 56 | 0 / 1 | 14 (cvc5-cvc5-xyz, measured here) | 55 | - | untested | - | partial |
| AUFBVDTNIA | 35 | 0 / 21 | 32 (cvc5, measured here) | 14 | - | untested | - | partial |
| AUFBVDTNIRA | 85 | 0 / 29 | 51 (cvc5, measured here) | 56 | - | untested | - | partial |
| AUFBVFP | 15 | 0 / 0 | 6 (cvc5, measured here) | 15 | - | no | - | none yet |
| AUFBVFPDTNIRA | 20 | 0 / 0 | 11 (cvc5, measured here) | 20 | - | no | - | none yet |
| AUFFPDTNIRA | 23 | 0 / 0 | 20 (cvc5, measured here) | 23 | - | no | - | none yet |
| UFBV | 22 | 0 / 1 | 8 (cvc5, measured here) | 21 | - | untested | - | partial |
| UFBVDT | 1 | 0 / 0 | 0 (cvc5, measured here) | 1 | - | untested | - | none yet |
| UFBVDTLIA | 12 | 0 / 0 | 12 (cvc5, measured here) | 12 | - | untested | - | none yet |
| UFBVDTNIA | 23 | 0 / 0 | 23 (cvc5, measured here) | 23 | - | untested | - | none yet |
| UFBVDTNIRA | 53 | 0 / 22 | 42 (cvc5, measured here) | 31 | - | untested | - | partial |
| UFBVFP | 2 | 0 / 0 | 1 (cvc5, measured here) | 2 | - | no | - | none yet |
| UFBVFPDTNIRA | 17 | 0 / 0 | 11 (cvc5, measured here) | 17 | - | no | - | none yet |
| UFBVLIA | 27 | 0 / 0 | 0 (cvc5, measured here) | 27 | - | untested | - | none yet |
| UFFPDTNIRA | 39 | 0 / 0 | 37 (cvc5, measured here) | 39 | - | no | - | none yet |

</details>
<!-- end:support -->

## Install and use

With Nix on Linux x86_64 (this runs the `certify` build):

```sh
nix run github:BuildCoherence/axiom-smt -- file.smt2
```

With Cargo (the pinned toolchain is Rust 1.94; building GMP needs a C compiler, make, m4 and, on GNU/Linux, diffutils;
the Linux linker script requires GNU ld or LLD):

```sh
cargo install --locked --git https://github.com/BuildCoherence/axiom-smt --features certify --bin axiom-smt axiom-smt
```

Tested platform: Linux x86_64.

A small problem:

```smt2
(set-logic QF_UF)
(declare-sort U 0)
(declare-fun f (U) U)
(declare-const a U)
(assert (= (f (f (f a))) a))
(assert (= (f (f (f (f (f a))))) a))
(assert (not (= (f a) a)))
(check-sat)
```

axiom-smt prints:

```text
unsat
```

From Rust, add the dependency (the API may change):

```toml
axiom-smt = { git = "https://github.com/BuildCoherence/axiom-smt", features = ["certify"] }
```

```rust
use axiom_smt::command::{execute, CommandOutcomeKind, CommandRequest};
use axiom_smt::query::{CheckLimits, SessionConfig};
use axiom_smt::reader::{ReadOutcome, SExprReader};
use axiom_smt::session::{CheckStatus, Session};

fn main() {
    let script = "(set-logic QF_UF) (declare-const p Bool) (assert (and p (not p))) (check-sat)";
    let mut reader = SExprReader::new("example.smt2");
    reader.feed(script.as_bytes()).unwrap();
    reader.finish();
    let mut session = Session::new();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        match execute(&mut session, form, CheckLimits::default()).unwrap().kind {
            CommandOutcomeKind::Request(CommandRequest::SetLogic(logic)) => {
                let config = SessionConfig { logic, ..SessionConfig::default() };
                session.reset_with_config(config).unwrap();
            }
            CommandOutcomeKind::Request(CommandRequest::Check(check)) => {
                match session.check_prepared(check).unwrap() {
                    CheckStatus::Sat => println!("sat"),
                    CheckStatus::Unsat => println!("unsat"),
                    CheckStatus::Unknown(_) => println!("unknown"),
                }
            }
            _ => {}
        }
    }
}
```

It prints:

```text
unsat
```

Through the library, `set-logic` accepts QF_UF, QF_AX, UF and the bit-vector logic names listed in the
[CLI reference's library section](crates/axiom-smt/docs/cli-reference.md#library-logic-admission). Other admitted logics use the command line's script routes;
accepting a logic name does not mean every formula in it can be decided.

Issues are welcome. The [contributor agreement](CLA.md) is a draft, is not final, and is not open for signature;
outside code contributions are closed until it is final. See [CONTRIBUTING.md](CONTRIBUTING.md).

## Reproduce the numbers

A one-command `reproduce` is not built yet. The scored rows and metadata needed to recompute the numbers are in this repository: each data
point in `bench/points/` names the measured commit and build, the measured compared solver's binary hash, the machine
and the spec, which holds the limits (`bench/specs/sq2026-24s.toml`) and the file list with input hashes
(`bench/specs/sq2026-24s.tsv`); its rows hold every run's answer and times. `bench/official/2026/` holds the official
results used, pinned by hash. `python3 tools/bench/report.py --check` (Python 3.11 or later) recomputes every generated
number in this README and the chart from those files and fails if any differs. Re-running the solvers also needs the
benchmark inputs and pinned solver packages; see [benchmark methods and reproduction](docs/benchmarks.md).

## What we are improving next

- Match Yices2's time on QF_UF and QF_AX.
- Decide more files in floating-point and quantified logics.
- Run the remaining entrants locally to replace the indicative official results in the first-score columns.
- Check every `sat` model with Dolmen in each benchmark run.
- Add a `reproduce` command that rebuilds a data point's commit and reruns it.

## How these numbers relate to SMT-COMP

These are local measurements using the SMT-COMP 2026 scoring formula, selection and scrambled inputs in its 24-second
view, with a fixed sample outside QF_Equality and QF_Datatypes; division winners run on the same shared machine,
SMTInterpol and Z3-GEX with four cores per run and the others with one.
The first-score columns also use labeled official results from other hardware where local runs are absent, so those
comparisons are indicative; our measurements are not official SMT-COMP results (see [benchmark methods](docs/benchmarks.md)).

## License

axiom-smt is free software under the GNU General Public License, version 3. Coherence Labs also offers a commercial
license for uses the GPL does not allow; contact contact@coherencelabs.net. axiom-smt links GMP (LGPL-3.0-or-later)
through the `rug` crate; see NOTICE. Contributions need the contributor agreement in CLA.md.

Credits: SMT-LIB 2025 benchmark fixtures (CC BY 4.0; [non-incremental record](https://doi.org/10.5281/zenodo.16740866),
[incremental record](https://doi.org/10.5281/zenodo.15493096)), SMT-COMP 2026 data and scrambler, Dolmen, and BenchExec.
