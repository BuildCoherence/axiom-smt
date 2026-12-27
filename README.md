# axiom-smt

axiom-smt is an SMT solver written in Rust, with its own CDCL SAT solver. It reads SMT-LIB 2.6 from a file or standard
input and answers `sat`, `unsat`, or `unknown`. It is not finished: we are hill climbing on the numbers below in the open,
and each mark on the chart is a measured commit. In the latest run, on the SMT-COMP 2026 Single Query benchmarks (every
QF_Equality and QF_Datatypes file, a fixed sample elsewhere) with a 24-second limit,
<!-- generated:full_logics -->it decides every QF_AUFBVFP, QF_AX, QF_DT, QF_UF, QF_UFDT, and QF_UFFPDTNIRA file; <!-- end:full_logics --><!-- generated:scope -->against the best SMT-COMP 2026 entrant measured here (each division's winner, plus QiuQi) it is on par in 34 more logics and partial in 39 logics, and it decides no file yet in 6 logics; it refuses 3 logics<!-- end:scope -->.

## Status

<!-- generated:headline -->
- **Overall score:** 39.36 / 40.76 points (axiom-smt 95% CI [38.98, 39.74]) (**97%** of the 19 division winners summed) under the SMT-COMP 2026 Best Overall (Single Query, 24-second view) formula, up from 31.40 (**77%**) on 2026-12-08; axiom-smt did not enter SMT-COMP 2026.
- **Same-machine single-solver baselines:** on the exact same machine, file list, and 24-second / 8 GiB / 1-core limits, axiom-smt (**39.36** [38.98, 39.74], 9,513 / 12,148 solved, 0 wrong) leads SMT-COMP 2026 Z3 (`z3-BooledASS-base` 4.17.0: **30.88** [30.41, 31.36], 8,500 / 12,148 solved, 0 wrong) and SMT-COMP 2026 cvc5 (1.3.5.dev+smtcomp2026: **29.52** [29.07, 29.97], 8,307 / 12,148 solved, 0 wrong).
- **Division highlights:** With every file of the division run, axiom-smt beats the 2026 winner in Equality (409 vs. 386 of 1,684 files, cvc5-cvc5-xyz), QF_LinearIntArith (1,665 vs. 1,616 of 1,965 files, Yices2), Arith (1,139 vs. 1,060 of 1,255 files, Z3-GEX), and Bitvec (555 vs. 545 of 608 files, Bitwuzla); it ties the 2026 winner in QF_FPArith (1,370 vs. 1,370 of 1,476 files, Bitwuzla) and FPArith (1,086 vs. 1,086 of 1,178 files, Bitwuzla). On the main file list, axiom-smt beats the 2026 winner in QF_Datatypes (2.74 vs. 0.92, Z3-Z3++), has a higher sampled estimate in QF_Strings (3.83 vs. 3.48, Z3-Noodler; corroborated advantage not established), and ties Yices2 on points in QF_Equality (3.15 vs. 3.15, behind on wall time); trails in the other 10 divisions.
- **Measurement basis:** every 2026 division winner below ran on the same AMD Ryzen Threadripper 9970X 32-Cores under identical 24-second / 8 GiB limits (measured here; SMTInterpol and Z3-GEX ran with 4 cores per run; every other solver, including axiom-smt, ran on 1 core; QF_Equality and QF_Datatypes are full divisions; the other 17 divisions use fixed 600-file samples).
<!-- end:headline -->

A division's points are (decided share)² × log10(division size), or −2 × log10(division size) after any wrong answer;
QF_Equality is QF_UF plus QF_AX.

<!-- generated:chart -->
<picture>
  <source media="(prefers-color-scheme: dark)" srcset="bench/chart/divisions-dark.svg">
  <img alt="axiom-smt score per division as percentage of SMT-COMP 2026 winner" src="bench/chart/divisions-light.svg">
</picture>

Every division sorted by % of its SMT-COMP 2026 winner (measured here). Solid bars show 2026-12-27; hollow markers show the previous full run (2026-12-08). Bars above 100% are capped at the right edge with their exact percentage labeled. Bars and percentages use the main file list; labels that mention all files give the result of the full-division comparison below.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="bench/chart/share-dark.svg">
  <img alt="Progress over measured commits by theory family and overall" src="bench/chart/share-light.svg">
</picture>

One mark per measured full commit beginning on 2026-11-28. Bold line: total across all 19 divisions over the summed 2026 winners (measured here). Thinner lines group the divisions into five theory families. Dashed horizontal lines mark full-suite single-solver baselines measured on the same machine (Z3 30.88, cvc5 29.52).
<!-- end:chart -->

<!-- generated:divisions -->
| Division | Files | axiom-smt | Z3 | cvc5 | 2026 Winner | % of Winner | Change |
| --- | ---: | ---: | ---: | ---: | --- | ---: | ---: |
| QF_Datatypes | 544 / 544 | 2.74 | 0.13 | 0.12 | Z3-Z3++ (0.92 [0.92, 0.92]) | 298% | +71 pp |
| Equality | 600 / 1,684 | 0.27\* [0.22, 0.33] | 0.07\* | 0.15\* | cvc5-cvc5-xyz (0.15 [0.12, 0.19]) | 179% | +85 pp |
| QF_LinearIntArith | 600 / 1,965 | 2.68\* [2.57, 2.79] | 1.87\* | 1.48\* | Yices2 (2.26 [2.13, 2.40]) | 118% | +49 pp |
| Arith | 600 / 1,255 | 2.74\* [2.66, 2.82] | 2.22\* | 1.54\* | Z3-GEX (2.31 [2.21, 2.42], 4 cores) | 118% | +81 pp |
| QF_FPArith | 600 / 1,476 | 3.04\* [2.99, 3.09] | 1.46\* | 2.11\* | Bitwuzla (2.72 [2.64, 2.80]) | 112% | +25 pp |
| FPArith | 600 / 1,178 | 2.86\* [2.80, 2.93] | 1.64\* | 2.40\* | Bitwuzla (2.58 [2.49, 2.67]) | 111% | +10 pp |
| QF_Strings | 600 / 7,633 | 3.83\* [3.78, 3.88] | 1.43\* | 1.44\* | Z3-Noodler (3.48 [3.36, 3.60]) | 110% | +12 pp |
| Bitvec | 600 / 608 | 2.39\* [2.38, 2.40] | 1.34\* | 1.33\* | Bitwuzla (2.24 [2.22, 2.25]) | 107% | +11 pp |
| QF_Equality | 1,404 / 1,404 | 3.15 | 3.14 | 3.13 | Yices2 (3.15) | 100% | 0 pp |
| QF_Equality+LinearArith | 600 / 1,874 | 2.47\* [2.37, 2.57] | 2.82\* | 2.47\* | SMTInterpol (2.69 [2.60, 2.79], 4 cores) | 92% | +17 pp |
| QF_Bitvec | 600 / 2,540 | 2.93\* [2.82, 3.05] | 1.68\* | 2.29\* | Bitwuzla-MachBV (3.20 [3.13, 3.28]) | 92% | +1 pp |
| Equality+MachineArith | 600 / 5,179 | 0.87\* [0.76, 0.98] | 0.93\* | 0.97\* | cvc5 (0.96 [0.85, 1.09]) | 90% | +74 pp |
| QF_LinearRealArith | 600 / 766 | 1.66\* [1.60, 1.74] | 1.46\* | 1.49\* | Yices2 (2.01 [1.94, 2.08]) | 83% | +19 pp |
| QF_Equality+Bitvec | 600 / 2,617 | 2.14\* [2.04, 2.24] | 2.30\* | 1.74\* | Bitwuzla (2.76 [2.66, 2.86]) | 78% | +3 pp |
| QF_NonLinearIntArith | 600 / 2,857 | 1.65\* [1.50, 1.82] | 1.91\* | 0.59\* | Z3-GEX (2.18 [2.02, 2.34], 4 cores) | 76% | +2 pp |
| QF_NonLinearRealArith | 600 / 1,020 | 1.78\* [1.69, 1.89] | 1.76\* | 2.00\* | Z3-GEX (2.41 [2.33, 2.50], 4 cores) | 74% | +8 pp |
| QF_Equality+NonLinearArith | 600 / 631 | 0.83\* [0.80, 0.85] | 1.23\* | 0.88\* | Z3-alpha2 (1.34 [1.31, 1.37]) | 62% | +26 pp |
| Equality+LinearArith | 600 / 6,438 | 0.84\* [0.72, 0.97] | 2.09\* | 2.04\* | cvc5 (2.04 [1.88, 2.21]) | 41% | +9 pp |
| Equality+NonLinearArith | 600 / 4,152 | 0.48\* [0.40, 0.57] | 1.40\* | 1.35\* | cvc5 (1.35 [1.21, 1.50]) | 36% | +12 pp |
| **Total** | **12,148 / 45,821** | **39.36**\* [38.98, 39.74] | **30.88**\* [30.41, 31.36] | **29.52**\* [29.07, 29.97] | **40.76** [40.33, 41.19] (19 winners) | **97%** | **+20 pp** |

\*Estimated from the fixed sample; unmarked rows are exact full-division scores. Brackets show approximate 95% finite-population intervals for file sampling only. Change is the percentage-point shift in % of winner since 2026-12-08. Single-solver baselines (Z3 (`z3-BooledASS-base` 4.17.0, 8,500 sample solves) and cvc5 (`cvc5` 1.3.5.dev+smtcomp2026, 8,307 sample solves)) ran on the exact same machine, file list, and 1-core / 24-second / 8 GiB limits with zero wrong answers (axiom-smt decided 9,513 sample files; SMT-COMP Best Overall weights each division by (decided share)² × log10(division size)). Under the official SMT-COMP 2026 first-line parser (smtcomp/tool.py), 18 Equality+MachineArith files where Z3 emitted WARNING lines before unsat count as undecided (30.88 points); crediting all 18 gives Z3 31.02 points, still below axiom-smt (39.36). 2026 Winner: the division's first eligible entry in the official SMT-COMP 2026 24-second standings, run here on the same files as axiom-smt and scored only in the logics it entered in 2026.

QF_Equality: tied on points with Yices2 (measured here, same session); Yices2 ranks ahead on wall time: Yices2 45.3 s wall and 41.5 s CPU, axiom-smt 56.8 s wall and 53.1 s CPU, over the files decided within 24 seconds.

Full-division comparisons: axiom-smt and the 2026 winner on every file of the division, run as randomized interleaved pairs on the same cores.

| Division | Files | axiom-smt solves | 2026 winner solves | axiom-smt points | Winner points | Result |
| --- | ---: | ---: | --- | ---: | ---: | --- |
| [Equality](bench/points/2026/20261227T201916Z-sq2026-24s-47c3b8b43e07-census-equality.rows.tsv) | 1,684 | 409 | 386 (cvc5-cvc5-xyz) | 0.190 | 0.170 | beats |
| [QF_LinearIntArith](bench/points/2026/20261227T201916Z-sq2026-24s-47c3b8b43e07-census-qflinearintarith.rows.tsv) | 1,965 | 1,665 | 1,616 (Yices2) | 2.365 | 2.227 | beats |
| [Arith](bench/points/2026/20261227T224055Z-sq2026-24s-47c3b8b43e07-census-arith.rows.tsv) | 1,255 | 1,139 | 1,060 (Z3-GEX, 4 cores) | 2.552 | 2.211 | beats |
| [QF_FPArith](bench/points/2026/20261227T201916Z-sq2026-24s-47c3b8b43e07-census-qffparith.rows.tsv) | 1,476 | 1,370 | 1,370 (Bitwuzla) | 2.730 | 2.730 | ties |
| [FPArith](bench/points/2026/20261227T201916Z-sq2026-24s-47c3b8b43e07-census-fparith.rows.tsv) | 1,178 | 1,086 | 1,086 (Bitwuzla) | 2.610 | 2.610 | ties |
| [Bitvec](bench/points/2026/20261227T201916Z-sq2026-24s-47c3b8b43e07-census-bitvec.rows.tsv) | 608 | 555 | 545 (Bitwuzla) | 2.320 | 2.237 | beats |

In this table, axiom-smt solves and points count only answers confirmed by a known status or by a compared solver on the same input (not counted: 66 in Equality, 26 in QF_LinearIntArith, 12 in Arith, 39 in QF_FPArith, 54 in FPArith, and 9 in Bitvec); every solve of the winner counts. The main table and total keep the fixed samples, so results stay comparable between commits.
<!-- end:divisions -->

How answers are confirmed, and how the margins split by benchmark family, is described in
[full-division comparisons](docs/benchmarks.md#full-division-comparisons-2026-12-27). FPArith was also a tie on the
2026-12-03 commit, at [1,087 solves each](docs/benchmarks.md#complete-fparith-comparison-2026-12-03).

QF_Datatypes (544/544 files): axiom-smt decides 344/344 QF_DT files, versus 315/344 for Z3-Z3++, and
200/200 QF_UFDT files, a logic Z3-Z3++ did not enter.

<!-- generated:division_details -->
<details>
<summary>Full comparison including official SMT-COMP 2026 ranks (other hardware, indicative)</summary>

| Division | axiom-smt | Yices2 (measured here) | Best compared solver (first score) | Source of best | Share of best | Rank |
| --- | ---: | ---: | --- | --- | ---: | --- |
| QF_Datatypes | 2.74 | not in its 2026 entry | Z3-Z3++ 0.87 | official result, other hardware, indicative | 316% | first of 6 |
| Equality | 0.27 (estimate) | 0.01 | cvc5 0.16 | official result, other hardware, indicative | 167% | first of 6 |
| QF_LinearIntArith | 2.68 (estimate) | 2.26 | Yices2 2.26 | measured here | 118% | first of 10 |
| Arith | 2.74 (estimate) | not in its 2026 entry | Z3-GEX 2.08 | official result, other hardware, indicative | 132% | first of 10 |
| QF_FPArith | 3.04 (estimate) | not in its 2026 entry | bitwuzla-dandelion-base 2.66 | official result, other hardware, indicative | 114% | first of 7 |
| FPArith | 2.86 (estimate) | not in its 2026 entry | Bitwuzla 2.52 | official result, other hardware, indicative | 114% | first of 7 |
| QF_Strings | 3.83 (estimate) | not in its 2026 entry | Z3-Noodler 3.46 | official result, other hardware, indicative | 111% | first of 6 |
| Bitvec | 2.39 (estimate) | not in its 2026 entry | Bitwuzla 2.20 | official result, other hardware, indicative | 109% | first of 8 |
| QF_Equality | 3.15 | 3.15 | Yices2 3.15 | measured here | 100% | second of 7 |
| QF_Equality+LinearArith | 2.47 (estimate) | 2.56 | z3-BooledASS-base 2.67 | official result, other hardware, indicative | 92% | fourth of 6 |
| QF_Bitvec | 2.93 (estimate) | −6.81, [wrong answer (official rules applied)](bench/points/2026/20261128T023756Z-sq2026-24s-yices2-a643da127cec.rows.tsv) | Bitwuzla 3.00 | official result, other hardware, indicative | 98% | third of 13 |
| Equality+MachineArith | 0.87 (estimate) | not in its 2026 entry | z3-BooledASS-base 0.95 | official result, other hardware, indicative | 92% | third of 7 |
| QF_LinearRealArith | 1.66 (estimate) | 2.01 | Yices2 2.01 | measured here | 83% | second of 8 |
| QF_Equality+Bitvec | 2.14 (estimate) | 2.56 | bitwuzla-dandelion-base 2.64 | official result, other hardware, indicative | 81% | fifth of 8 |
| QF_NonLinearIntArith | 1.65 (estimate) | 1.85 | Z3-GEX 1.94 | official result, other hardware, indicative | 85% | sixth of 10 |
| QF_NonLinearRealArith | 1.78 (estimate) | 2.15 | Z3-GEX 2.31 | official result, other hardware, indicative | 77% | fifth of 10 |
| QF_Equality+NonLinearArith | 0.83 (estimate) | 1.20 | Z3-alpha2 1.24 | official result, other hardware, indicative | 67% | fifth of 7 |
| Equality+LinearArith | 0.84 (estimate) | not in its 2026 entry | z3-BooledASS-base 2.08 | official result, other hardware, indicative | 40% | fourth of 5 |
| Equality+NonLinearArith | 0.48 (estimate) | not in its 2026 entry | z3-BooledASS-base 1.46 | official result, other hardware, indicative | 33% | third of 5 |

Ranks place axiom-smt (measured here) among one entry per compared solver family; except Yices2, those entries are placed by official result, other hardware, indicative. An entry named `-base` is the base solver that SMT-COMP 2026 ran beside a derived entry, outside its competitive ranking. "Not in its 2026 entry" means Yices2 did not enter that division in SMT-COMP 2026.

**First-score totals:** best single compared solver, z3-BooledASS-base: 29.57 (official result, other hardware, indicative). Best compared solver in each division, summed: 39.65 (mixed: measured here where noted, otherwise official result, other hardware, indicative).

</details>

**Measured on:** SMT-COMP 2026 Single Query selection (SMT-LIB 2025), spec `sq2026-24s`, 12,148 files; 24 s scored (killed at 25 s), 8 GiB, 1 core per run; AMD Ryzen Threadripper 9970X 32-Cores, a shared machine running 12 runs at once. axiom-smt commit `47c3b8b43e07`, `certify` build, run as `axiom-smt --competition=single-query FILE`. Compared: Yices2 2.7.0 (build of 2026-06-08), the SMT-COMP 2026 submission, measured here on 2026-11-28 and 2026-12-27 with QF_Equality rerun in the same session; the division winners Bitwuzla, Bitwuzla-MachBV, cvc5, cvc5-cvc5-xyz, SMTInterpol, Z3-alpha2, Z3-GEX, Z3-Noodler, and Z3-Z3++, plus QiuQi, each the SMT-COMP 2026 submission, measured here on 2026-11-29 in a separate session, 18 runs at once, with the same files, wall-time, and memory limits; in the collapsed indicative-rank table, every other solver from the official SMT-COMP 2026 results on the competition's hardware and limits (indicative: their times are not comparable with ours). `sat` models were not checked by Dolmen in this run. Data point of 2026-12-27.
<!-- end:division_details -->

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
- **External replays.** The `sat` answers of commit `b2436a8c97b0` were replayed through SMT-COMP's Dolmen model
  checker: 2,942/2,942 supported emitted models were valid, with zero invalid (2,916 in non-string quantifier-free
  logics, plus 26 of the 27 emitted in logic FP). Dolmen does not support the other 522 emitted models, which come from
  quantified logics, and 321 `sat` paths emitted no model, mostly in QF_Strings. Ten previously unconfirmed answers also
  went to Bitwuzla, cvc5, and Z3 in 36 long-timeout checks (300–600 seconds): there were zero contradictions, but none
  confirmed an answer, so all ten remain unconfirmed.
- **Before a change lands.** Every solver change must pass a wrong-answer check on a fixed sample across logics, run on
  the `certify` build.
- **Proofs.** A build with the `proofs` feature can write an Alethe proof of a QF_UF `unsat` answer, for a bounded
  fragment: `axiom-smt --proofs --proof-output=PATH file.smt2`, where PATH is an existing empty file and the input has
  one `check-sat`. `get-proof` is not supported.

If you find a wrong answer, please report it with the
[wrong-answer form](https://github.com/BuildCoherence/axiom-smt/issues/new?template=wrong-answer.yml).
Reports are tracked under [soundness](https://github.com/BuildCoherence/axiom-smt/labels/soundness).
For security problems, see [SECURITY.md](SECURITY.md).

## Benchmark methodology

Most divisions above are scored on a fixed sample, so further checks measure whether progress on that sample carries
over to new files and how much it depends on the 24-second limit. Each compares two frozen `certify` builds, run in
randomized interleaved pairs on the same core. Brackets are approximate 95% finite-population sampling intervals.

- **Held-out files, 2026-12-27.** Dec 8 (`383d941fec2f`) and Dec 27 (`47c3b8b43e07`) ran on 4,405 files across 17
  divisions, none of them in the fixed sample. The gain is **+7.78 [7.37, 8.19]** points, against +7.39 for the fixed
  sample reweighted to the same logics. Of these files, 1,264 had also been drawn for the Dec 3 check below. On the
  3,141 never drawn before, which cover 14 divisions, the gain is **+4.94 [4.44, 5.44]** against +6.28. No answer was
  wrong or disputed. Combining the fixed sample with the held-out files puts the full 45,821-file population at
  **38.02 [37.57, 38.47]** points, compared with 39.36 from the fixed sample alone.
- **Held-out files, 2026-12-03.** Nov 28 (`8238d8f1ed4d`) and Dec 3 (`b2436a8c97b0`) ran on a separate draw of 4,405
  files from the same 17 divisions. The gain was +9.62 [9.16, 10.07] points, against +9.48 for the reweighted fixed
  sample, with no wrong or disputed answers. The full-population forecast moved from 18.77 to 27.94.
- **Timeout sensitivity.** On 600 of the Dec 3 held-out files, 100 in each of six divisions, both builds ran with a
  60-second limit and were counted at three cutoffs. Nov 28 → Dec 3 decided 235 → 440 at 10 seconds, 247 → 455 at 24
  seconds, and 260 → 465 at 60 seconds. No 24-second cliff was observed in this subset.

Methods and qualifications are in
[held-out validation and verification](docs/benchmarks.md#held-out-validation-and-verification). The
[Dec 27](bench/audits/2026-12-27-heldout-audit.json) and [Dec 3](bench/audits/2026-12-03-scientific-hardening.json)
audit receipts record exact scores, intervals, per-logic counts, solver pins, and source-row hashes.

## Support by logic

<!-- generated:support -->
Columns: files run; answers decided by axiom-smt (sat / unsat) and by the best compared solver on the same files within 24 seconds; files axiom-smt did not decide (unknown, timeout, memout, crash, or error; the data point rows give each cause); and a status. `on par`: at least 95% of the best compared solver's decided files; `partial`: some files decided, below that; `none yet`: no file decided; `refused`: axiom-smt declares the logic unsupported. A division is on par when its share of winner is at least 95%. The best compared solver is the SMT-COMP 2026 entrant measured here that decides the most files in that logic among those that entered it in 2026: each division's winner, plus QiuQi. Models, unsat cores, and push/pop come from the SMT-COMP 2026 entry check in `tools/submission/participations-evidence.tsv`: `yes`, it validated at least one model, unsat core, or incremental answer in that logic; `untested`, the logic is accepted but nothing was validated; `no`, not supported; `-`, that track has no such logic. `yes` does not mean every file is decided.

<details>
<summary><b>QF_Datatypes</b> (2 logics): on par</summary>

| Logic | Files run | axiom-smt sat / unsat | Best compared | Not decided | Models | Unsat cores | Push/pop | Status |
| --- | ---: | ---: | --- | ---: | --- | --- | --- | --- |
| QF_DT | 344 | 56 / 288 | 315 (Z3-Z3++, measured here) | 0 | yes | yes | - | on par |
| QF_UFDT | 200 | 100 / 100 | 29 (cvc5-cvc5-xyz, measured here) | 0 | yes | yes | - | on par |

</details>
<details>
<summary><b>Equality</b> (2 logics): on par</summary>

| Logic | Files run | axiom-smt sat / unsat | Best compared | Not decided | Models | Unsat cores | Push/pop | Status |
| --- | ---: | ---: | --- | ---: | --- | --- | --- | --- |
| UF | 344 | 40 / 63 | 75 (cvc5-cvc5-xyz, measured here) | 241 | - | yes | yes | on par |
| UFDT | 256 | 23 / 48 | 55 (cvc5-cvc5-xyz, measured here) | 185 | - | yes | - | on par |

</details>
<details>
<summary><b>QF_LinearIntArith</b> (3 logics): on par</summary>

| Logic | Files run | axiom-smt sat / unsat | Best compared | Not decided | Models | Unsat cores | Push/pop | Status |
| --- | ---: | ---: | --- | ---: | --- | --- | --- | --- |
| QF_IDL | 198 | 86 / 71 | 151 (Yices2, measured here) | 41 | yes | untested | - | on par |
| QF_LIA | 395 | 264 / 114 | 340 (Yices2, measured here) | 17 | yes | yes | yes | on par |
| QF_LIRA | 7 | 1 / 3 | 6 (Yices2, measured here) | 3 | untested | yes | - | partial |

</details>
<details>
<summary><b>Arith</b> (4 logics): on par</summary>

| Logic | Files run | axiom-smt sat / unsat | Best compared | Not decided | Models | Unsat cores | Push/pop | Status |
| --- | ---: | ---: | --- | ---: | --- | --- | --- | --- |
| LIA | 144 | 92 / 46 | 108 (Z3-alpha2, measured here) | 6 | - | yes | yes | on par |
| LRA | 279 | 115 / 152 | 249 (Z3-GEX, measured here) | 12 | - | untested | yes | on par |
| NIA | 123 | 29 / 77 | 114 (Z3-alpha2, measured here) | 17 | - | untested | - | partial |
| NRA | 54 | 0 / 53 | 53 (Z3-GEX, measured here) | 1 | - | untested | - | on par |

</details>
<details>
<summary><b>QF_FPArith</b> (8 logics): on par</summary>

| Logic | Files run | axiom-smt sat / unsat | Best compared | Not decided | Models | Unsat cores | Push/pop | Status |
| --- | ---: | ---: | --- | ---: | --- | --- | --- | --- |
| QF_ABVFP | 198 | 43 / 154 | 198 (Bitwuzla, measured here) | 1 | yes | untested | yes | on par |
| QF_ABVFPLRA | 19 | 15 / 3 | 19 (Bitwuzla, measured here) | 1 | untested | untested | yes | partial |
| QF_AUFBVFP | 1 | 1 / 0 | 1 (Bitwuzla, measured here) | 0 | untested | untested | - | on par |
| QF_BVFP | 191 | 91 / 99 | 189 (Bitwuzla, measured here) | 1 | yes | untested | yes | on par |
| QF_BVFPLRA | 37 | 22 / 12 | 35 (Bitwuzla, measured here) | 3 | yes | untested | yes | on par |
| QF_FP | 109 | 56 / 46 | 78 (Bitwuzla, measured here) | 7 | yes | untested | yes | on par |
| QF_FPLRA | 30 | 29 / 1 | 27 (Bitwuzla, measured here) | 0 | yes | untested | - | on par |
| QF_UFFPDTNIRA | 15 | 3 / 12 | none entered | 0 | untested | untested | - | on par |

</details>
<details>
<summary><b>FPArith</b> (4 logics): on par</summary>

| Logic | Files run | axiom-smt sat / unsat | Best compared | Not decided | Models | Unsat cores | Push/pop | Status |
| --- | ---: | ---: | --- | ---: | --- | --- | --- | --- |
| BVFP | 109 | 101 / 5 | 106 (Bitwuzla, measured here) | 3 | - | untested | yes | on par |
| BVFPLRA | 136 | 119 / 17 | 136 (Bitwuzla, measured here) | 0 | - | untested | yes | on par |
| FP | 326 | 37 / 272 | 283 (Bitwuzla, measured here) | 17 | - | untested | - | on par |
| FPLRA | 29 | 25 / 4 | 25 (Bitwuzla, measured here) | 0 | - | untested | - | on par |

</details>
<details>
<summary><b>QF_Strings</b> (3 logics): on par</summary>

| Logic | Files run | axiom-smt sat / unsat | Best compared | Not decided | Models | Unsat cores | Push/pop | Status |
| --- | ---: | ---: | --- | ---: | --- | --- | --- | --- |
| QF_S | 191 | 40 / 147 | 162 (Z3-Noodler, measured here) | 4 | - | yes | - | on par |
| QF_SLIA | 394 | 267 / 127 | 391 (Z3-Noodler, measured here) | 0 | - | yes | - | on par |
| QF_SNIA | 15 | 15 / 0 | 15 (Z3-Noodler, measured here) | 0 | - | untested | - | on par |

</details>
<details>
<summary><b>Bitvec</b> (1 logic): on par</summary>

| Logic | Files run | axiom-smt sat / unsat | Best compared | Not decided | Models | Unsat cores | Push/pop | Status |
| --- | ---: | ---: | --- | ---: | --- | --- | --- | --- |
| BV | 600 | 136 / 420 | 538 (Bitwuzla, measured here) | 44 | - | yes | yes | on par |

</details>
<details open>
<summary><b>QF_Equality</b> (2 logics): on par</summary>

| Logic | Files run | axiom-smt sat / unsat | Best compared | Not decided | Models | Unsat cores | Push/pop | Status |
| --- | ---: | ---: | --- | ---: | --- | --- | --- | --- |
| QF_AX | 300 | 142 / 158 | 300 (Yices2, measured here) | 0 | yes | yes | - | on par |
| QF_UF | 1,104 | 467 / 637 | 1,104 (Yices2, measured here) | 0 | yes | yes | yes | on par |

</details>
<details>
<summary><b>QF_Equality+LinearArith</b> (7 logics): partial</summary>

| Logic | Files run | axiom-smt sat / unsat | Best compared | Not decided | Models | Unsat cores | Push/pop | Status |
| --- | ---: | ---: | --- | ---: | --- | --- | --- | --- |
| QF_ALIA | 60 | 28 / 27 | 59 (SMTInterpol, measured here) | 5 | yes | untested | yes | partial |
| QF_AUFLIA | 154 | 74 / 69 | 154 (Yices2, measured here) | 11 | yes | untested | yes | partial |
| QF_UFDTLIA | 32 | 2 / 0 | 13 (SMTInterpol, measured here) | 30 | yes | untested | - | partial |
| QF_UFDTLIRA | 9 | 5 / 3 | 9 (SMTInterpol, measured here) | 1 | yes | yes | - | partial |
| QF_UFIDL | 95 | 35 / 28 | 64 (SMTInterpol, measured here) | 32 | yes | untested | - | on par |
| QF_UFLIA | 95 | 71 / 19 | 90 (Yices2, measured here) | 5 | yes | untested | yes | on par |
| QF_UFLRA | 155 | 87 / 66 | 155 (Yices2, measured here) | 2 | yes | yes | yes | on par |

</details>
<details>
<summary><b>QF_Bitvec</b> (1 logic): partial</summary>

| Logic | Files run | axiom-smt sat / unsat | Best compared | Not decided | Models | Unsat cores | Push/pop | Status |
| --- | ---: | ---: | --- | ---: | --- | --- | --- | --- |
| QF_BV | 600 | 267 / 290 | 582 (Bitwuzla-MachBV, measured here) | 43 | yes | untested | yes | on par |

</details>
<details>
<summary><b>Equality+MachineArith</b> (19 logics): partial</summary>

| Logic | Files run | axiom-smt sat / unsat | Best compared | Not decided | Models | Unsat cores | Push/pop | Status |
| --- | ---: | ---: | --- | ---: | --- | --- | --- | --- |
| ABV | 84 | 59 / 16 | 25 (cvc5-cvc5-xyz, measured here) | 9 | - | untested | - | on par |
| ABVFP | 15 | 15 / 0 | 10 (cvc5, measured here) | 0 | - | no | - | on par |
| ABVFPLRA | 16 | 0 / 0 | 8 (cvc5, measured here) | 16 | - | no | no | refused |
| AUFBV | 55 | 0 / 7 | 9 (cvc5, measured here) | 48 | - | untested | - | partial |
| AUFBVDTLIA | 56 | 1 / 1 | 14 (cvc5-cvc5-xyz, measured here) | 54 | - | untested | - | partial |
| AUFBVDTNIA | 35 | 0 / 24 | 32 (cvc5, measured here) | 11 | - | untested | - | partial |
| AUFBVDTNIRA | 85 | 0 / 33 | 51 (cvc5, measured here) | 52 | - | untested | - | partial |
| AUFBVFP | 15 | 0 / 0 | 6 (cvc5, measured here) | 15 | - | no | - | refused |
| AUFBVFPDTNIRA | 20 | 0 / 3 | 11 (cvc5, measured here) | 17 | - | no | - | partial |
| AUFFPDTNIRA | 23 | 0 / 15 | 20 (cvc5, measured here) | 8 | - | no | - | partial |
| UFBV | 22 | 6 / 8 | 8 (cvc5, measured here) | 8 | - | untested | - | on par |
| UFBVDT | 1 | 0 / 0 | 0 (cvc5, measured here) | 1 | - | untested | - | none yet |
| UFBVDTLIA | 12 | 0 / 12 | 12 (cvc5, measured here) | 0 | - | untested | - | on par |
| UFBVDTNIA | 23 | 0 / 23 | 23 (cvc5, measured here) | 0 | - | untested | - | on par |
| UFBVDTNIRA | 53 | 0 / 36 | 42 (cvc5, measured here) | 17 | - | untested | - | partial |
| UFBVFP | 2 | 0 / 0 | 1 (cvc5, measured here) | 2 | - | no | - | refused |
| UFBVFPDTNIRA | 17 | 0 / 6 | 11 (cvc5, measured here) | 11 | - | no | - | partial |
| UFBVLIA | 27 | 0 / 0 | 0 (cvc5, measured here) | 27 | - | untested | - | none yet |
| UFFPDTNIRA | 39 | 0 / 24 | 37 (cvc5, measured here) | 15 | - | no | - | partial |

</details>
<details>
<summary><b>QF_LinearRealArith</b> (2 logics): partial</summary>

| Logic | Files run | axiom-smt sat / unsat | Best compared | Not decided | Models | Unsat cores | Push/pop | Status |
| --- | ---: | ---: | --- | ---: | --- | --- | --- | --- |
| QF_LRA | 403 | 185 / 116 | 337 (Yices2, measured here) | 102 | yes | yes | yes | partial |
| QF_RDL | 197 | 75 / 80 | 164 (Yices2, measured here) | 42 | yes | untested | - | partial |

</details>
<details>
<summary><b>QF_Equality+Bitvec</b> (4 logics): partial</summary>

| Logic | Files run | axiom-smt sat / unsat | Best compared | Not decided | Models | Unsat cores | Push/pop | Status |
| --- | ---: | ---: | --- | ---: | --- | --- | --- | --- |
| QF_ABV | 420 | 277 / 130 | 417 (Bitwuzla, measured here) | 13 | yes | yes | yes | on par |
| QF_AUFBV | 26 | 7 / 8 | 17 (Yices2, measured here) | 11 | yes | yes | yes | partial |
| QF_UFBV | 128 | 17 / 23 | 94 (Bitwuzla, measured here) | 88 | yes | yes | yes | partial |
| QF_UFBVDT | 26 | 0 / 0 | none entered | 26 | yes | untested | - | none yet |

</details>
<details>
<summary><b>QF_NonLinearIntArith</b> (2 logics): partial</summary>

| Logic | Files run | axiom-smt sat / unsat | Best compared | Not decided | Models | Unsat cores | Push/pop | Status |
| --- | ---: | ---: | --- | ---: | --- | --- | --- | --- |
| QF_NIA | 598 | 303 / 111 | 475 (Z3-GEX, measured here) | 184 | yes | untested | yes | partial |
| QF_NIRA | 2 | 0 / 0 | 1 (Z3-GEX, measured here) | 2 | untested | untested | - | none yet |

</details>
<details>
<summary><b>QF_NonLinearRealArith</b> (1 logic): partial</summary>

| Logic | Files run | axiom-smt sat / unsat | Best compared | Not decided | Models | Unsat cores | Push/pop | Status |
| --- | ---: | ---: | --- | ---: | --- | --- | --- | --- |
| QF_NRA | 600 | 253 / 209 | 537 (Z3-GEX, measured here) | 138 | yes | untested | - | partial |

</details>
<details>
<summary><b>QF_Equality+NonLinearArith</b> (5 logics): partial</summary>

| Logic | Files run | axiom-smt sat / unsat | Best compared | Not decided | Models | Unsat cores | Push/pop | Status |
| --- | ---: | ---: | --- | ---: | --- | --- | --- | --- |
| QF_ANIA | 149 | 108 / 11 | 100 (Yices2, measured here) | 30 | yes | untested | yes | on par |
| QF_AUFNIA | 9 | 0 / 0 | 9 (Yices2, measured here) | 9 | untested | untested | - | none yet |
| QF_UFDTNIA | 80 | 1 / 0 | 52 (Z3-alpha2, measured here) | 79 | yes | untested | - | partial |
| QF_UFNIA | 314 | 135 / 45 | 237 (Yices2, measured here) | 134 | yes | untested | yes | partial |
| QF_UFNRA | 48 | 24 / 0 | 45 (Yices2, measured here) | 24 | yes | untested | yes | partial |

</details>
<details>
<summary><b>Equality+LinearArith</b> (10 logics): partial</summary>

| Logic | Files run | axiom-smt sat / unsat | Best compared | Not decided | Models | Unsat cores | Push/pop | Status |
| --- | ---: | ---: | --- | ---: | --- | --- | --- | --- |
| ALIA | 65 | 20 / 9 | 12 (cvc5, measured here) | 36 | - | untested | yes | on par |
| AUFDTLIA | 33 | 0 / 5 | 23 (cvc5, measured here) | 28 | - | untested | - | partial |
| AUFDTLIRA | 115 | 0 / 71 | 103 (cvc5, measured here) | 44 | - | yes | - | partial |
| AUFLIA | 67 | 1 / 38 | 52 (cvc5, measured here) | 28 | - | yes | - | partial |
| AUFLIRA | 68 | 0 / 45 | 60 (cvc5, measured here) | 23 | - | yes | - | partial |
| UFDTLIA | 53 | 0 / 14 | 39 (cvc5, measured here) | 39 | - | untested | - | partial |
| UFDTLIRA | 94 | 0 / 56 | 83 (cvc5, measured here) | 38 | - | yes | - | partial |
| UFIDL | 12 | 0 / 6 | 6 (cvc5, measured here) | 6 | - | yes | - | on par |
| UFLIA | 86 | 0 / 11 | 52 (cvc5, measured here) | 75 | - | yes | - | partial |
| UFLRA | 7 | 0 / 2 | 2 (cvc5, measured here) | 5 | - | yes | untested | on par |

</details>
<details>
<summary><b>Equality+NonLinearArith</b> (8 logics): partial</summary>

| Logic | Files run | axiom-smt sat / unsat | Best compared | Not decided | Models | Unsat cores | Push/pop | Status |
| --- | ---: | ---: | --- | ---: | --- | --- | --- | --- |
| ANIA | 20 | 1 / 0 | 3 (cvc5, measured here) | 19 | - | untested | yes | partial |
| AUFDTNIRA | 79 | 0 / 42 | 59 (cvc5, measured here) | 37 | - | yes | - | partial |
| AUFNIA | 3 | 0 / 0 | 0 (cvc5, measured here) | 3 | - | untested | - | none yet |
| AUFNIRA | 48 | 0 / 4 | 10 (cvc5, measured here) | 44 | - | yes | untested | partial |
| UFDTNIA | 74 | 0 / 7 | 56 (cvc5, measured here) | 67 | - | untested | untested | partial |
| UFDTNIRA | 112 | 0 / 71 | 103 (cvc5, measured here) | 41 | - | untested | - | partial |
| UFNIA | 221 | 19 / 52 | 108 (cvc5, measured here) | 150 | - | untested | yes | partial |
| UFNIRA | 43 | 3 / 14 | 20 (cvc5, measured here) | 26 | - | yes | - | partial |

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

Issues and bug reports are welcome. We do not accept outside code contributions. See [CONTRIBUTING.md](CONTRIBUTING.md).

## Reproduce the numbers

A one-command `reproduce` is not built yet. The scored rows and metadata needed to recompute the numbers are in this repository: each data
point in `bench/points/` names the measured commit and build, the measured compared solver's binary hash, the machine
and the spec, which holds the limits (`bench/specs/sq2026-24s.toml`) and the file list with input hashes
(`bench/specs/sq2026-24s.tsv`); its rows hold every run's answer and times. `bench/official/2026/` holds the official
results used, pinned by hash. `python3 tools/bench/report.py --check` (Python 3.11 or later) recomputes every generated
number in this README and the charts from those files and fails if any differs. Re-running the solvers also needs the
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
through the `rug` crate; see NOTICE.

Credits: SMT-LIB 2025 benchmark fixtures (CC BY 4.0; [non-incremental record](https://doi.org/10.5281/zenodo.16740866),
[incremental record](https://doi.org/10.5281/zenodo.15493096)), SMT-COMP 2026 data and scrambler, Dolmen, and BenchExec.
