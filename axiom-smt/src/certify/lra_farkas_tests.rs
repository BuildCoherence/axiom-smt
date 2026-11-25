use std::time::Duration;

use super::*;
use crate::check_control::CheckControl;
use crate::query::CheckLimits;

fn rat(s: &str) -> ExactRational {
    ExactRational::parse(s).unwrap()
}

fn bound(tag: u32, variable: u32, side: LraSide, value: &str, strict: bool) -> LraBound {
    LraBound {
        tag,
        variable,
        side,
        value: rat(value),
        strict,
    }
}

fn premise(tag: u32, multiplier: &str) -> LraPremise {
    LraPremise {
        tag,
        multiplier: rat(multiplier),
    }
}

fn row(slack: u32, terms: &[(u32, &str)]) -> LraRow {
    LraRow {
        slack,
        terms: terms
            .iter()
            .map(|&(variable, coeff)| LraRowTerm {
                variable,
                coefficient: rat(coeff),
            })
            .collect(),
    }
}

fn control() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

fn unlimited() -> usize {
    usize::MAX
}

fn check(rows: &[LraRow], bounds: &[LraBound], conflict: &[LraPremise]) -> LraFarkasOutcome {
    super::check(rows, bounds, conflict, &control(), unlimited())
}

// --- smallest conflicts ----------------------------------------------------

#[test]
fn lower_and_upper_bounds_conflict_and_not() {
    // x <= 1 and x >= 2 is a conflict.
    let bounds = [
        bound(1, 1, LraSide::Upper, "1", false),
        bound(2, 1, LraSide::Lower, "2", false),
    ];
    let conflict = [premise(1, "1"), premise(2, "1")];
    assert_eq!(check(&[], &bounds, &conflict), LraFarkasOutcome::Accepted);

    // x <= 1 and x >= 1 is not a conflict: the right side is zero with no strict premise.
    let bounds = [
        bound(1, 1, LraSide::Upper, "1", false),
        bound(2, 1, LraSide::Lower, "1", false),
    ];
    let conflict = [premise(1, "1"), premise(2, "1")];
    assert_eq!(
        check(&[], &bounds, &conflict),
        LraFarkasOutcome::Refused(LraFarkasRefusal::RightSideZeroNoStrict)
    );
}

#[test]
fn strict_upper_and_lower_conflict() {
    // x < 1 and x >= 1 is a conflict: the right side is zero and a premise is strict.
    let bounds = [
        bound(1, 1, LraSide::Upper, "1", true),
        bound(2, 1, LraSide::Lower, "1", false),
    ];
    let conflict = [premise(1, "1"), premise(2, "1")];
    assert_eq!(check(&[], &bounds, &conflict), LraFarkasOutcome::Accepted);
}

#[test]
fn two_rows_whose_sum_cancels() {
    // Two distinct slacks, both defined as x, whose bounds cancel on x.
    let rows = [row(10, &[(1, "1")]), row(11, &[(1, "1")])];
    let bounds = [
        bound(1, 10, LraSide::Upper, "1", false),
        bound(2, 11, LraSide::Lower, "2", false),
    ];
    let conflict = [premise(1, "1"), premise(2, "1")];
    assert_eq!(check(&rows, &bounds, &conflict), LraFarkasOutcome::Accepted);
}

#[test]
fn rationals_beyond_64_bits() {
    // The bound constants exceed 64-bit range, so the exact integer path carries them.
    let bounds = [
        bound(1, 1, LraSide::Upper, "12345678901234567890123", false),
        bound(2, 1, LraSide::Lower, "12345678901234567890124", false),
    ];
    let conflict = [premise(1, "1"), premise(2, "1")];
    assert_eq!(check(&[], &bounds, &conflict), LraFarkasOutcome::Accepted);

    // A wide multiplier beyond 64-bit range is carried exactly too.
    let conflict = [
        premise(1, "12345678901234567890123"),
        premise(2, "12345678901234567890123"),
    ];
    assert_eq!(check(&[], &bounds, &conflict), LraFarkasOutcome::Accepted);
}

#[test]
fn slack_bound_against_variable_bounds() {
    // A bound on the slack s = x alongside a bound on x itself; the slack is expanded and
    // the two contributions cancel on x.
    let rows = [row(2, &[(1, "1")])];
    let bounds = [
        bound(1, 2, LraSide::Upper, "1", false),
        bound(2, 1, LraSide::Lower, "2", false),
    ];
    let conflict = [premise(1, "1"), premise(2, "1")];
    assert_eq!(check(&rows, &bounds, &conflict), LraFarkasOutcome::Accepted);
}

// --- one test per refusal reason -------------------------------------------

#[test]
fn empty_conflict_is_refused() {
    let bounds = [bound(1, 1, LraSide::Upper, "1", false)];
    assert_eq!(
        check(&[], &bounds, &[]),
        LraFarkasOutcome::Refused(LraFarkasRefusal::EmptyConflict)
    );
}

#[test]
fn non_positive_multiplier_is_refused() {
    let bounds = [bound(1, 1, LraSide::Upper, "1", false)];
    let conflict = [premise(1, "-3")];
    assert_eq!(
        check(&[], &bounds, &conflict),
        LraFarkasOutcome::Refused(LraFarkasRefusal::NonPositiveMultiplier { tag: 1 })
    );
}

#[test]
fn unknown_tag_is_refused() {
    let bounds = [bound(1, 1, LraSide::Upper, "1", false)];
    let conflict = [premise(99, "1")];
    assert_eq!(
        check(&[], &bounds, &conflict),
        LraFarkasOutcome::Refused(LraFarkasRefusal::UnknownTag { tag: 99 })
    );
}

#[test]
fn ambiguous_tag_is_refused() {
    let bounds = [
        bound(1, 1, LraSide::Upper, "1", false),
        bound(1, 2, LraSide::Lower, "2", false),
    ];
    let conflict = [premise(1, "1")];
    assert_eq!(
        check(&[], &bounds, &conflict),
        LraFarkasOutcome::Refused(LraFarkasRefusal::AmbiguousTag { tag: 1 })
    );
}

#[test]
fn duplicate_tag_is_refused() {
    let bounds = [
        bound(1, 1, LraSide::Upper, "1", false),
        bound(2, 1, LraSide::Lower, "2", false),
    ];
    let conflict = [premise(1, "1"), premise(1, "1")];
    assert_eq!(
        check(&[], &bounds, &conflict),
        LraFarkasOutcome::Refused(LraFarkasRefusal::DuplicateTag { tag: 1 })
    );
}

#[test]
fn duplicate_slack_is_refused() {
    let rows = [row(1, &[(2, "1")]), row(1, &[(3, "1")])];
    let bounds = [bound(1, 2, LraSide::Upper, "1", false)];
    let conflict = [premise(1, "1")];
    assert_eq!(
        check(&rows, &bounds, &conflict),
        LraFarkasOutcome::Refused(LraFarkasRefusal::DuplicateSlack { slack: 1 })
    );
}

#[test]
fn slack_named_by_a_row_term_is_refused() {
    // Slack 1 is a problem variable of this row; slack 2's row term names it.
    let rows = [row(1, &[(2, "1")]), row(2, &[(1, "1")])];
    let bounds = [bound(1, 3, LraSide::Upper, "1", false)];
    let conflict = [premise(1, "1")];
    assert_eq!(
        check(&rows, &bounds, &conflict),
        LraFarkasOutcome::Refused(LraFarkasRefusal::SlackInRow { slack: 1 })
    );
}

#[test]
fn residual_coefficient_is_refused() {
    let bounds = [bound(1, 1, LraSide::Upper, "1", false)];
    let conflict = [premise(1, "1")];
    assert_eq!(
        check(&[], &bounds, &conflict),
        LraFarkasOutcome::Refused(LraFarkasRefusal::ResidualCoefficient {
            variable: 1,
            coefficient: rat("1"),
        })
    );
}

#[test]
fn positive_right_side_is_refused() {
    let bounds = [
        bound(1, 1, LraSide::Upper, "2", false),
        bound(2, 1, LraSide::Lower, "1", false),
    ];
    let conflict = [premise(1, "1"), premise(2, "1")];
    assert_eq!(
        check(&[], &bounds, &conflict),
        LraFarkasOutcome::Refused(LraFarkasRefusal::RightSidePositive { value: rat("1") })
    );
}

#[test]
fn zero_right_side_without_strict_is_refused() {
    let bounds = [
        bound(1, 1, LraSide::Upper, "1", false),
        bound(2, 1, LraSide::Lower, "1", false),
    ];
    let conflict = [premise(1, "1"), premise(2, "1")];
    assert_eq!(
        check(&[], &bounds, &conflict),
        LraFarkasOutcome::Refused(LraFarkasRefusal::RightSideZeroNoStrict)
    );
}

// --- work budget and cooperative stop --------------------------------------

#[test]
fn work_budget_ends_in_incomplete() {
    // Two left-side terms; a budget of one is exhausted on the second.
    let bounds = [
        bound(1, 1, LraSide::Upper, "1", false),
        bound(2, 1, LraSide::Lower, "2", false),
    ];
    let conflict = [premise(1, "1"), premise(2, "1")];
    assert_eq!(
        super::check(&[], &bounds, &conflict, &control(), 1),
        LraFarkasOutcome::Incomplete
    );
    // A budget that covers every term still reaches the verdict.
    assert_eq!(
        super::check(&[], &bounds, &conflict, &control(), 2),
        LraFarkasOutcome::Accepted
    );
}

#[test]
fn cooperative_stop_is_reported() {
    let bounds = [
        bound(1, 1, LraSide::Upper, "1", false),
        bound(2, 1, LraSide::Lower, "2", false),
    ];
    let conflict = [premise(1, "1"), premise(2, "1")];
    let limits = CheckLimits {
        timeout: Some(Duration::from_secs(1)),
        ..CheckLimits::default()
    };
    let control = CheckControl::with_test_clock(&limits, || Duration::from_secs(100));
    assert_eq!(
        super::check(&[], &bounds, &conflict, &control, unlimited()),
        LraFarkasOutcome::Stopped(StopReason::TimedOut)
    );
}

// --- alteration witnesses: each pins the outcome one specific mutation breaks ---

#[test]
fn alter_strictly_positive() {
    // A zero multiplier must be refused; a non-negative test would accept it.
    let bounds = [bound(1, 1, LraSide::Upper, "1", false)];
    let conflict = [premise(1, "0")];
    assert_eq!(
        check(&[], &bounds, &conflict),
        LraFarkasOutcome::Refused(LraFarkasRefusal::NonPositiveMultiplier { tag: 1 })
    );
}

#[test]
fn alter_zero_test_on_one_variable_skipped() {
    // A lone nonzero coefficient must be named; skipping one variable hides it.
    let bounds = [bound(1, 1, LraSide::Upper, "1", false)];
    let conflict = [premise(1, "1")];
    assert_eq!(
        check(&[], &bounds, &conflict),
        LraFarkasOutcome::Refused(LraFarkasRefusal::ResidualCoefficient {
            variable: 1,
            coefficient: rat("1"),
        })
    );
}

#[test]
fn alter_lower_bound_not_negated() {
    // The lower bound's sign is what cancels the upper bound; dropping the negation fails.
    let bounds = [
        bound(1, 1, LraSide::Upper, "1", false),
        bound(2, 1, LraSide::Lower, "2", false),
    ];
    let conflict = [premise(1, "1"), premise(2, "1")];
    assert_eq!(check(&[], &bounds, &conflict), LraFarkasOutcome::Accepted);
}

#[test]
fn alter_strict_accepted_without_strict_premise() {
    // A zero right side with no strict premise must be refused.
    let bounds = [
        bound(1, 1, LraSide::Upper, "1", false),
        bound(2, 1, LraSide::Lower, "1", false),
    ];
    let conflict = [premise(1, "1"), premise(2, "1")];
    assert_eq!(
        check(&[], &bounds, &conflict),
        LraFarkasOutcome::Refused(LraFarkasRefusal::RightSideZeroNoStrict)
    );
}

#[test]
fn alter_right_side_sign_reversed() {
    // A negative right side is the accepted case; reversing the sign refuses it.
    let bounds = [
        bound(1, 1, LraSide::Upper, "1", false),
        bound(2, 1, LraSide::Lower, "2", false),
    ];
    let conflict = [premise(1, "1"), premise(2, "1")];
    assert_eq!(check(&[], &bounds, &conflict), LraFarkasOutcome::Accepted);
}

#[test]
fn alter_slack_not_expanded() {
    // The slack must be expanded to cancel against its variable; leaving it unexpanded fails.
    let rows = [row(2, &[(1, "1")])];
    let bounds = [
        bound(1, 2, LraSide::Upper, "1", false),
        bound(2, 1, LraSide::Lower, "2", false),
    ];
    let conflict = [premise(1, "1"), premise(2, "1")];
    assert_eq!(check(&rows, &bounds, &conflict), LraFarkasOutcome::Accepted);
}

#[test]
fn alter_duplicate_tag_accepted() {
    // Two premises sharing a tag are refused; the naive sum that accepts them still cancels.
    let bounds = [
        bound(1, 1, LraSide::Upper, "0", true),
        bound(2, 1, LraSide::Lower, "0", false),
        bound(3, 1, LraSide::Upper, "0", false),
    ];
    let conflict = [
        premise(1, "1"),
        premise(2, "1"),
        premise(3, "1"),
        premise(2, "1"),
    ];
    assert_eq!(
        check(&[], &bounds, &conflict),
        LraFarkasOutcome::Refused(LraFarkasRefusal::DuplicateTag { tag: 2 })
    );
}

#[test]
fn alter_work_budget_never_ends() {
    // A budget of one over two terms must end as Incomplete, never as a verdict.
    let bounds = [
        bound(1, 1, LraSide::Upper, "1", false),
        bound(2, 1, LraSide::Lower, "2", false),
    ];
    let conflict = [premise(1, "1"), premise(2, "1")];
    assert_eq!(
        super::check(&[], &bounds, &conflict, &control(), 1),
        LraFarkasOutcome::Incomplete
    );
}

#[test]
fn alter_duplicate_slack_accepted() {
    // A slack defined by two rows is refused; the first row alone still cancels.
    let rows = [row(1, &[(2, "1")]), row(1, &[(2, "-1")])];
    let bounds = [
        bound(1, 1, LraSide::Upper, "0", false),
        bound(2, 2, LraSide::Lower, "0", true),
    ];
    let conflict = [premise(1, "1"), premise(2, "1")];
    assert_eq!(
        check(&rows, &bounds, &conflict),
        LraFarkasOutcome::Refused(LraFarkasRefusal::DuplicateSlack { slack: 1 })
    );
}

#[test]
fn alter_ambiguous_tag_accepted() {
    // A tag naming two bounds is refused; the first bound alone leaves a residual.
    let bounds = [
        bound(1, 1, LraSide::Upper, "0", false),
        bound(1, 2, LraSide::Lower, "0", true),
    ];
    let conflict = [premise(1, "1")];
    assert_eq!(
        check(&[], &bounds, &conflict),
        LraFarkasOutcome::Refused(LraFarkasRefusal::AmbiguousTag { tag: 1 })
    );
}

// --- exhaustive small soundness --------------------------------------------

// One problem variable's candidate grid, in half-units: the constants {-1, 0, 1}, their
// midpoints {-1/2, 1/2}, and one beyond each end {-3/2, 3/2}.
const GRID: [i32; 7] = [-3, -2, -1, 0, 1, 2, 3];

struct CBound {
    variable: u32,
    side: LraSide,
    value: i32, // half-units
    strict: bool,
}

fn candidate_holds(candidate: &CBound, at: i32) -> bool {
    match (candidate.side, candidate.strict) {
        (LraSide::Lower, false) => at >= candidate.value,
        (LraSide::Lower, true) => at > candidate.value,
        (LraSide::Upper, false) => at <= candidate.value,
        (LraSide::Upper, true) => at < candidate.value,
    }
}

/// True when some grid point satisfies every premise together with the row.
fn sat_on_grid(premises: &[CBound], problem_vars: usize, slack_coeffs: [i32; 2]) -> bool {
    for &x in GRID.iter() {
        for &y in if problem_vars == 1 {
            [0].as_slice()
        } else {
            GRID.as_slice()
        } {
            let slack = slack_coeffs[0] * x + slack_coeffs[1] * y;
            let ok = premises.iter().all(|p| {
                let at = if p.variable <= problem_vars as u32 {
                    if p.variable == 1 {
                        x
                    } else {
                        y
                    }
                } else {
                    slack
                };
                candidate_holds(p, at)
            });
            if ok {
                return true;
            }
        }
    }
    false
}

type Variant = (u32, LraSide, i32, bool, i32);

fn evaluate_config(
    indices: &[usize],
    variants: &[Variant],
    has_row: bool,
    problem_vars: usize,
) -> bool {
    let slack_id = problem_vars as u32 + 1;
    let bounds: Vec<LraBound> = indices
        .iter()
        .enumerate()
        .map(|(t, &idx)| {
            let (variable, side, value, strict, _) = variants[idx];
            LraBound {
                tag: t as u32 + 1,
                variable,
                side,
                value: rat(&value.to_string()),
                strict,
            }
        })
        .collect();
    let conflict: Vec<LraPremise> = indices
        .iter()
        .enumerate()
        .map(|(t, &idx)| LraPremise {
            tag: t as u32 + 1,
            multiplier: rat(&variants[idx].4.to_string()),
        })
        .collect();
    let rows: Vec<LraRow> = if has_row {
        let terms: &[(u32, &str)] = if problem_vars == 1 {
            &[(1, "1")]
        } else {
            &[(1, "1"), (2, "1")]
        };
        vec![row(slack_id, terms)]
    } else {
        vec![]
    };
    let accepted = check(&rows, &bounds, &conflict) == LraFarkasOutcome::Accepted;
    if accepted {
        let c_premises: Vec<CBound> = indices
            .iter()
            .map(|&idx| {
                let (variable, side, value, strict, _) = variants[idx];
                CBound {
                    variable,
                    side,
                    value: value * 2,
                    strict,
                }
            })
            .collect();
        let slack_coeffs: [i32; 2] = if problem_vars == 1 { [1, 0] } else { [1, 1] };
        assert!(
            !sat_on_grid(&c_premises, problem_vars, slack_coeffs),
            "an accepted certificate has a satisfying grid point"
        );
    }
    accepted
}

#[test]
fn exhaustive_small_soundness() {
    let mut total = 0usize;
    let mut accepted = 0usize;
    for problem_vars in [1usize, 2] {
        for has_row in [false, true] {
            let var_options: Vec<u32> = (1..=problem_vars as u32)
                .chain(has_row.then_some(problem_vars as u32 + 1))
                .collect();
            let variants: Vec<Variant> = var_options
                .iter()
                .flat_map(|&v| {
                    [LraSide::Lower, LraSide::Upper]
                        .into_iter()
                        .map(move |side| (v, side))
                })
                .flat_map(|(v, side)| [-1i32, 0, 1].into_iter().map(move |value| (v, side, value)))
                .flat_map(|(v, side, value)| {
                    [false, true]
                        .into_iter()
                        .map(move |strict| (v, side, value, strict))
                })
                .flat_map(|(v, side, value, strict)| {
                    [1i32, 2]
                        .into_iter()
                        .map(move |mult| (v, side, value, strict, mult))
                })
                .collect();
            let n = variants.len();
            for i in 0..n {
                total += 1;
                if evaluate_config(&[i], &variants, has_row, problem_vars) {
                    accepted += 1;
                }
                for j in 0..n {
                    total += 1;
                    if evaluate_config(&[i, j], &variants, has_row, problem_vars) {
                        accepted += 1;
                    }
                }
            }
        }
    }
    assert_eq!(total, 10_560, "candidate count");
    assert_eq!(
        accepted, 840,
        "accepted candidates, each with a satisfying grid point: none"
    );
    eprintln!("exhaustive: total={total} accepted={accepted}");
}
