use std::collections::{BTreeMap, BTreeSet};

use rug::Rational;

use crate::check_control::{CheckControl, StopReason};
use crate::exact::ExactRational;
use crate::query::{CancellationToken, CheckLimits};

use super::tableau::{BoundResult, CheckResult, Conflict, Error, Side, Simplex};

pub(super) fn q(text: &str) -> ExactRational {
    ExactRational::parse(text).unwrap()
}

pub(super) fn independent(value: &ExactRational) -> Rational {
    Rational::from((value.numerator().to_rug(), value.denominator().to_rug()))
}

#[derive(Clone, Debug)]
pub(super) struct Premise {
    pub(super) variable: u32,
    pub(super) side: Side,
    pub(super) value: ExactRational,
    pub(super) strict: bool,
    pub(super) tag: u32,
}

#[derive(Clone, Debug)]
pub(super) struct System {
    pub(super) variables: usize,
    pub(super) rows: Vec<Vec<ExactRational>>,
    pub(super) bounds: Vec<Premise>,
}

pub(super) fn control() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

pub(super) fn coefficients(system: &System, variable: u32) -> Vec<Rational> {
    let variable = usize::try_from(variable).unwrap();
    if variable < system.variables {
        (0..system.variables)
            .map(|v| Rational::from(i32::from(v == variable)))
            .collect()
    } else {
        system.rows[variable - system.variables]
            .iter()
            .map(independent)
            .collect()
    }
}

pub(super) fn accepts_conflict(system: &System, conflict: &Conflict) -> bool {
    let mut present: BTreeMap<(u32, bool), &Premise> = BTreeMap::new();
    for bound in &system.bounds {
        let key = (bound.variable, bound.side == Side::Lower);
        let stronger = present.get(&key).is_none_or(|old| {
            let order = independent(&bound.value).cmp(&independent(&old.value));
            match bound.side {
                Side::Lower => order.is_gt() || (order.is_eq() && bound.strict && !old.strict),
                Side::Upper => order.is_lt() || (order.is_eq() && bound.strict && !old.strict),
            }
        });
        if stronger {
            present.insert(key, bound);
        }
    }
    let tags: BTreeMap<_, _> = present.values().map(|bound| (bound.tag, *bound)).collect();
    let mut sum = vec![Rational::from(0); system.variables];
    let mut rhs = Rational::from(0);
    let mut strict = false;
    let mut seen = BTreeSet::new();
    for (tag, multiplier) in &conflict.premises {
        let Some(bound) = tags.get(tag) else {
            return false;
        };
        let weight = independent(multiplier);
        if weight <= 0 || !seen.insert(tag) {
            return false;
        }
        let direction = if bound.side == Side::Upper { 1 } else { -1 };
        for (result, coefficient) in sum.iter_mut().zip(coefficients(system, bound.variable)) {
            *result += coefficient * weight.clone() * direction;
        }
        rhs += independent(&bound.value) * weight * direction;
        strict |= bound.strict;
    }
    !conflict.premises.is_empty()
        && sum.iter().all(|c| c == &0)
        && (rhs < 0 || (rhs == 0 && strict))
}

pub(super) fn assert_model(system: &System, model: &[ExactRational]) {
    assert_eq!(model.len(), system.variables + system.rows.len());
    let values: Vec<_> = model.iter().map(independent).collect();
    for (r, row) in system.rows.iter().enumerate() {
        let mut sum = Rational::from(0);
        for (c, x) in row.iter().zip(&values) {
            sum += independent(c) * x;
        }
        assert_eq!(sum, values[system.variables + r]);
    }
    for bound in &system.bounds {
        let x = &values[usize::try_from(bound.variable).unwrap()];
        let value = independent(&bound.value);
        match (bound.side, bound.strict) {
            (Side::Lower, false) => assert!(x >= &value),
            (Side::Lower, true) => assert!(x > &value),
            (Side::Upper, false) => assert!(x <= &value),
            (Side::Upper, true) => assert!(x < &value),
        }
    }
}

pub(super) fn apply(kernel: &mut Simplex, premise: &Premise) -> BoundResult {
    kernel
        .assert_bound(
            premise.variable,
            premise.side,
            premise.value.clone(),
            premise.strict,
            premise.tag,
        )
        .unwrap()
}

pub(super) fn build(system: &System) -> Simplex {
    let mut kernel = Simplex::new();
    for _ in 0..system.variables {
        kernel.new_variable().unwrap();
    }
    for row in &system.rows {
        kernel
            .new_row(
                row.iter()
                    .enumerate()
                    .map(|(v, c)| (u32::try_from(v).unwrap(), c.clone())),
            )
            .unwrap();
    }
    for (position, bound) in system.bounds.iter().enumerate() {
        if let BoundResult::Infeasible(conflict) = apply(&mut kernel, bound) {
            let mut prefix = system.clone();
            prefix.bounds.truncate(position + 1);
            assert!(accepts_conflict(&prefix, &conflict));
        }
    }
    kernel
}

pub(super) fn verify(system: &System, kernel: &mut Simplex) -> bool {
    let result = kernel.check(&control(), 100_000);
    kernel.assert_invariants();
    match result {
        CheckResult::Feasible => {
            assert_model(system, &kernel.model().unwrap());
            true
        }
        CheckResult::Infeasible(conflict) => {
            assert!(
                accepts_conflict(system, &conflict),
                "{system:?} {conflict:?}"
            );
            assert_eq!(kernel.model(), Err(Error::ModelUnavailable));
            false
        }
        other => panic!("unexpected result: {other:?}"),
    }
}

pub(super) fn premise(variable: u32, side: Side, value: &str, strict: bool, tag: u32) -> Premise {
    Premise {
        variable,
        side,
        value: q(value),
        strict,
        tag,
    }
}

#[test]
fn strict_zero_gap_requires_a_strict_farkas_premise() {
    let system = System {
        variables: 1,
        rows: vec![],
        bounds: vec![
            premise(0, Side::Lower, "0", true, 0),
            premise(0, Side::Upper, "0", false, 1),
        ],
    };
    assert!(!verify(&system, &mut build(&system)));
}

#[test]
fn negative_coefficient_uses_positive_multiplier_and_lower_blocker() {
    let system = System {
        variables: 1,
        rows: vec![vec![q("-2")]],
        bounds: vec![
            premise(0, Side::Lower, "0", false, 0),
            premise(1, Side::Lower, "1", false, 1),
        ],
    };
    let mut kernel = build(&system);
    let CheckResult::Infeasible(conflict) = kernel.check(&control(), 4) else {
        panic!("expected conflict");
    };
    assert_eq!(conflict.premises, vec![(1, q("1")), (0, q("2"))]);
    assert!(accepts_conflict(&system, &conflict));
}

#[test]
fn upper_violation_uses_opposite_blocking_sides() {
    let system = System {
        variables: 1,
        rows: vec![vec![q("1")]],
        bounds: vec![
            premise(0, Side::Lower, "0", false, 0),
            premise(1, Side::Upper, "-1", false, 1),
        ],
    };
    assert!(!verify(&system, &mut build(&system)));
}

#[test]
fn every_blocker_is_required_by_the_independent_checker() {
    let system = System {
        variables: 2,
        rows: vec![vec![q("1"), q("1")]],
        bounds: vec![
            premise(0, Side::Upper, "0", false, 0),
            premise(1, Side::Upper, "0", false, 1),
            premise(2, Side::Lower, "1", false, 2),
        ],
    };
    let mut kernel = build(&system);
    let CheckResult::Infeasible(conflict) = kernel.check(&control(), 4) else {
        panic!("expected conflict");
    };
    assert_eq!(conflict.premises.len(), 3);
    assert!(accepts_conflict(&system, &conflict));
    for index in 0..3 {
        let mut missing = conflict.clone();
        missing.premises.remove(index);
        assert!(!accepts_conflict(&system, &missing));
    }
}

#[test]
fn concrete_delta_is_small_enough_for_strict_intervals() {
    let system = System {
        variables: 1,
        rows: vec![],
        bounds: vec![
            premise(0, Side::Lower, "0", true, 0),
            premise(0, Side::Upper, "1/2", true, 1),
        ],
    };
    assert!(verify(&system, &mut build(&system)));
}

#[test]
fn pivot_updates_assignment_and_row_added_after_pivot() {
    let mut system = System {
        variables: 1,
        rows: vec![vec![q("2")]],
        bounds: vec![premise(1, Side::Lower, "1", false, 0)],
    };
    let mut kernel = build(&system);
    assert!(verify(&system, &mut kernel));
    assert_eq!(kernel.pivots(), 1);
    let slack = kernel.new_row([(0, q("3"))]).unwrap();
    assert_eq!(slack, 2);
    system.rows.push(vec![q("3")]);
    assert!(verify(&system, &mut kernel));
    assert_eq!(kernel.model().unwrap(), vec![q("1/2"), q("1"), q("3/2")]);
}

#[test]
fn sparse_pivot_substitution_preserves_models_conflicts_and_backtracking() {
    for leading in ["1", "-1", "2"] {
        for multiplier in ["1", "-1", "3/2", "18446744073709551617/3"] {
            let leading = q(leading);
            let multiplier = q(multiplier);
            let mut system = System {
                variables: 3,
                rows: vec![
                    vec![leading.clone(), q("1"), q("0")],
                    vec![leading.mul(&multiplier), multiplier.clone(), q("1")],
                ],
                bounds: vec![premise(3, Side::Lower, "1", false, 0)],
            };
            let mut kernel = build(&system);
            kernel.use_blands_rule();
            assert!(verify(&system, &mut kernel));
            assert_eq!(kernel.pivots(), 1);
            assert_eq!(
                kernel.model().unwrap(),
                vec![
                    q("1").div(&leading).unwrap(),
                    q("0"),
                    q("0"),
                    q("1"),
                    multiplier.clone()
                ]
            );
            let mark = kernel.mark();
            let extra = [
                premise(3, Side::Upper, "1", false, 1),
                Premise {
                    variable: 4,
                    side: Side::Lower,
                    value: multiplier.add(&q("1")),
                    strict: false,
                    tag: 2,
                },
                premise(2, Side::Upper, "0", false, 3),
            ];
            for bound in extra {
                apply(&mut kernel, &bound);
                system.bounds.push(bound);
            }
            assert!(!verify(&system, &mut kernel));
            kernel.backtrack_to(mark).unwrap();
            system.bounds.truncate(1);
            assert!(verify(&system, &mut kernel));
        }
    }
}

#[test]
fn shared_wide_columns_preserve_models_and_reject_forged_conflicts() {
    for coefficient in ["2/3", "-7/11", "184467440737095516170000000000000000001/3"] {
        for strict in [false, true] {
            let coefficient = q(coefficient);
            let mut system = System {
                variables: 2,
                rows: (1..=128)
                    .map(|n| vec![coefficient.mul(&q(&n.to_string())), q("1")])
                    .collect(),
                bounds: vec![
                    premise(1, Side::Lower, "0", false, 0),
                    premise(1, Side::Upper, "0", false, 1),
                    premise(129, Side::Lower, "1", strict, 2),
                ],
            };
            let mut kernel = build(&system);
            assert!(verify(&system, &mut kernel));
            let mark = kernel.mark();
            let side = if coefficient < q("0") {
                Side::Lower
            } else {
                Side::Upper
            };
            let impossible = premise(0, side, "0", false, 3);
            apply(&mut kernel, &impossible);
            system.bounds.push(impossible);
            let CheckResult::Infeasible(conflict) = kernel.check(&control(), 100) else {
                panic!("the shared column must conflict");
            };
            assert!(accepts_conflict(&system, &conflict));
            for position in 0..conflict.premises.len() {
                let mut forged = conflict.clone();
                forged.premises[position].1 = forged.premises[position].1.neg();
                assert!(!accepts_conflict(&system, &forged));
                let mut missing = conflict.clone();
                missing.premises.remove(position);
                assert!(!accepts_conflict(&system, &missing));
            }
            kernel.backtrack_to(mark).unwrap();
            system.bounds.pop();
            assert!(verify(&system, &mut kernel));
        }
    }
}

#[test]
fn sparse_row_accumulation_cancels_large_and_zero_coefficients_exactly() {
    let mut kernel = Simplex::new();
    let x = kernel.new_variable().unwrap();
    let y = kernel.new_variable().unwrap();
    let large = q("18446744073709551617/3");
    let row = kernel
        .new_row([
            (x, q("0")),
            (x, large.clone()),
            (x, q("2")),
            (x, large.neg()),
            (y, large.clone()),
            (y, large.neg()),
            (y, q("0")),
        ])
        .unwrap();
    kernel
        .assert_bound(x, Side::Lower, q("3"), false, 0)
        .unwrap();
    let system = System {
        variables: 2,
        rows: vec![vec![q("2"), q("0")]],
        bounds: vec![premise(x, Side::Lower, "3", false, 0)],
    };
    assert!(verify(&system, &mut kernel));
    assert_eq!(row, 2);
    assert_eq!(kernel.model().unwrap(), vec![q("3"), q("0"), q("6")]);
}

#[test]
fn backtrack_restores_every_bound_but_keeps_basis_and_assignment() {
    let mut system = System {
        variables: 1,
        rows: vec![vec![q("1")]],
        bounds: vec![premise(1, Side::Lower, "1", false, 0)],
    };
    let mut kernel = build(&system);
    assert!(verify(&system, &mut kernel));
    let mark = kernel.mark();
    let extra = premise(0, Side::Upper, "0", false, 1);
    apply(&mut kernel, &extra);
    system.bounds.push(extra);
    assert!(!verify(&system, &mut kernel));
    kernel.backtrack_to(mark).unwrap();
    system.bounds.pop();
    kernel.assert_invariants();
    assert!(verify(&system, &mut kernel));
    assert_eq!(kernel.pivots(), 0);
}

#[test]
fn bland_uses_smallest_eligible_identity_and_smallest_violated_basic() {
    let system = System {
        variables: 2,
        rows: vec![vec![q("1"), q("1")], vec![q("0"), q("1")]],
        bounds: vec![
            premise(2, Side::Lower, "1", false, 0),
            premise(3, Side::Lower, "2", false, 1),
        ],
    };
    let mut kernel = build(&system);
    assert_eq!(
        kernel.check(&control(), 1),
        CheckResult::Incomplete { pivot_budget: 1 }
    );
    assert_eq!(kernel.basic_variables(), vec![0, 3]);
    assert!(verify(&system, &mut kernel));
    assert_eq!(
        kernel.model().unwrap(),
        vec![q("-1"), q("2"), q("1"), q("2")]
    );
}

#[test]
fn budget_and_cancelled_or_expired_control_never_answer() {
    let system = System {
        variables: 1,
        rows: vec![vec![q("1")]],
        bounds: vec![premise(1, Side::Lower, "1", false, 0)],
    };
    let mut kernel = build(&system);
    assert_eq!(
        kernel.check(&control(), 0),
        CheckResult::Incomplete { pivot_budget: 0 }
    );
    assert_eq!(kernel.model(), Err(Error::ModelUnavailable));
    let token = CancellationToken::new();
    token.cancel();
    let cancelled = CheckControl::new(&CheckLimits {
        cancellation: Some(token),
        ..CheckLimits::default()
    });
    assert_eq!(
        kernel.check(&cancelled, 10),
        CheckResult::Stopped(StopReason::Cancelled)
    );
    let expired = CheckControl::new(&CheckLimits {
        timeout: Some(std::time::Duration::ZERO),
        ..CheckLimits::default()
    });
    assert_eq!(
        kernel.check(&expired, 10),
        CheckResult::Stopped(StopReason::TimedOut)
    );
    assert!(verify(&system, &mut kernel));
}

#[test]
fn row_normalization_and_typed_refusals_do_not_change_state() {
    let mut kernel = Simplex::new();
    assert_eq!(kernel.new_variable(), Ok(0));
    let row = kernel
        .new_row([(0, q("2")), (0, q("-2")), (0, q("0"))])
        .unwrap();
    assert_eq!(row, 1);
    assert_eq!(
        kernel.new_row([(row, q("0"))]),
        Err(Error::RowUsesSlack(row))
    );
    assert_eq!(
        kernel.new_row([(99, q("0"))]),
        Err(Error::UnknownVariable(99))
    );
    assert_eq!(
        kernel.assert_bound(99, Side::Lower, q("0"), false, 1),
        Err(Error::UnknownVariable(99))
    );
    assert_eq!(
        kernel.assert_bound(0, Side::Lower, q("0"), false, 1),
        Ok(BoundResult::Tightened)
    );
    assert_eq!(
        kernel.assert_bound(0, Side::Lower, q("-1"), false, 2),
        Ok(BoundResult::Unchanged)
    );
    assert_eq!(
        kernel.assert_bound(0, Side::Lower, q("-1"), false, 1),
        Err(Error::DuplicateTag(1))
    );
    assert_eq!(
        kernel.assert_bound(0, Side::Upper, q("2"), false, 1),
        Err(Error::DuplicateTag(1))
    );
    assert_eq!(kernel.check(&control(), 1), CheckResult::Feasible);
    assert_eq!(kernel.model().unwrap(), vec![q("0"), q("0")]);
    let mark = kernel.mark();
    kernel
        .assert_bound(0, Side::Lower, q("1"), false, 3)
        .unwrap();
    let discarded = kernel.mark();
    kernel.backtrack_to(mark).unwrap();
    kernel
        .assert_bound(0, Side::Lower, q("2"), false, 4)
        .unwrap();
    assert_eq!(kernel.backtrack_to(discarded), Err(Error::InvalidMark));
}

#[test]
fn immediate_crossing_keeps_both_arbitrary_tags_present() {
    let mut kernel = Simplex::new();
    kernel.new_variable().unwrap();
    let system = System {
        variables: 1,
        rows: vec![],
        bounds: vec![
            premise(0, Side::Upper, "0", false, 17),
            premise(0, Side::Lower, "1", false, 3),
        ],
    };
    assert_eq!(
        apply(&mut kernel, &system.bounds[0]),
        BoundResult::Tightened
    );
    let BoundResult::Infeasible(conflict) = apply(&mut kernel, &system.bounds[1]) else {
        panic!("immediate crossing");
    };
    assert!(accepts_conflict(&system, &conflict));
    assert!(!verify(&system, &mut kernel));
}

#[test]
fn weaker_bound_changes_neither_trail_nor_feasible_model() {
    let system = System {
        variables: 1,
        rows: vec![],
        bounds: vec![premise(0, Side::Lower, "2", false, 0)],
    };
    let mut kernel = build(&system);
    assert!(verify(&system, &mut kernel));
    let mark = kernel.mark();
    let model = kernel.model().unwrap();
    assert_eq!(
        kernel.assert_bound(0, Side::Lower, q("1"), true, 1),
        Ok(BoundResult::Unchanged)
    );
    assert_eq!(kernel.mark(), mark);
    assert_eq!(kernel.model().unwrap(), model);
}

#[test]
fn zero_row_strict_bound_has_a_single_premise_certificate() {
    let system = System {
        variables: 1,
        rows: vec![vec![q("0")]],
        bounds: vec![premise(1, Side::Lower, "0", true, 0)],
    };
    let mut kernel = build(&system);
    let CheckResult::Infeasible(conflict) = kernel.check(&control(), 1) else {
        panic!("zero row conflict");
    };
    assert_eq!(conflict.premises, vec![(0, q("1"))]);
    assert!(accepts_conflict(&system, &conflict));
}

#[test]
fn problem_variables_can_be_added_between_slacks() {
    let mut kernel = Simplex::new();
    let first = kernel.new_variable().unwrap();
    let row = kernel.new_row([(first, q("2"))]).unwrap();
    kernel
        .assert_bound(row, Side::Lower, q("1"), false, 0)
        .unwrap();
    assert_eq!(kernel.check(&control(), 10), CheckResult::Feasible);
    let second = kernel.new_variable().unwrap();
    let added = kernel
        .new_row([(first, q("3")), (second, q("-1"))])
        .unwrap();
    kernel
        .assert_bound(second, Side::Lower, q("2"), false, 1)
        .unwrap();
    assert_eq!(kernel.check(&control(), 10), CheckResult::Feasible);
    let model = kernel.model().unwrap();
    assert_eq!(
        model[usize::try_from(row).unwrap()],
        model[usize::try_from(first).unwrap()].mul(&q("2"))
    );
    assert_eq!(
        model[usize::try_from(added).unwrap()],
        model[usize::try_from(first).unwrap()]
            .mul(&q("3"))
            .sub(&model[usize::try_from(second).unwrap()])
    );
    kernel.assert_invariants();
}

#[test]
fn timeout_is_observed_on_the_poll_after_a_pivot() {
    use std::cell::Cell;
    use std::rc::Rc;
    use std::time::Duration;
    let calls = Rc::new(Cell::new(0));
    let control = CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(Duration::from_secs(2)),
            ..CheckLimits::default()
        },
        {
            let calls = calls.clone();
            move || {
                calls.set(calls.get() + 1);
                Duration::from_secs(calls.get())
            }
        },
    );
    let system = System {
        variables: 2,
        rows: vec![vec![q("1"), q("0")], vec![q("0"), q("1")]],
        bounds: vec![
            premise(2, Side::Lower, "1", false, 0),
            premise(3, Side::Lower, "1", false, 1),
        ],
    };
    let mut kernel = build(&system);
    assert_eq!(
        kernel.check(&control, 10),
        CheckResult::Stopped(StopReason::TimedOut)
    );
    assert_eq!(kernel.pivots(), 1);
    assert_eq!(calls.get(), 2);
    assert_eq!(kernel.model(), Err(Error::ModelUnavailable));
}

#[test]
fn sparse_premise_tags_preserve_history_across_clone_and_backtrack() {
    let mut kernel = Simplex::new();
    kernel.new_variable().unwrap();
    kernel
        .assert_bound(0, Side::Lower, q("0"), false, u32::MAX)
        .unwrap();
    let mark = kernel.mark();
    kernel
        .assert_bound(0, Side::Lower, q("1"), true, u32::MAX - 1)
        .unwrap();
    assert_eq!(
        kernel.assert_bound(0, Side::Lower, q("-1"), false, u32::MAX),
        Err(Error::DuplicateTag(u32::MAX))
    );
    let mut copy = kernel.clone();
    copy.backtrack_to(mark).unwrap();
    assert_eq!(
        copy.assert_bound(0, Side::Upper, q("0"), false, u32::MAX - 1),
        Ok(BoundResult::Tightened)
    );
    assert_eq!(copy.check(&control(), 100), CheckResult::Feasible);
    assert_eq!(copy.model().unwrap(), vec![q("0")]);
    let expected = Conflict {
        premises: vec![(u32::MAX - 1, q("1")), (u32::MAX - 2, q("1"))],
    };
    assert_eq!(
        kernel.assert_bound(0, Side::Upper, q("1"), false, u32::MAX - 2),
        Ok(BoundResult::Infeasible(expected.clone()))
    );
    assert_eq!(
        kernel.check(&control(), 100),
        CheckResult::Infeasible(expected)
    );
}

#[test]
fn popped_premise_tags_can_be_reasserted() {
    let mut kernel = Simplex::new();
    kernel.new_variable().unwrap();
    let root = kernel.mark();
    kernel
        .assert_bound(0, Side::Lower, q("1"), false, 7)
        .unwrap();
    kernel
        .assert_bound(0, Side::Lower, q("2"), false, 8)
        .unwrap();
    kernel.backtrack_to(root).unwrap();
    assert_eq!(
        kernel.assert_bound(0, Side::Lower, q("3"), false, 7),
        Ok(BoundResult::Tightened)
    );
    assert_eq!(
        kernel.assert_bound(0, Side::Upper, q("4"), false, 8),
        Ok(BoundResult::Tightened)
    );
    assert_eq!(kernel.check(&control(), 1), CheckResult::Feasible);
    assert_eq!(kernel.model().unwrap(), vec![q("3")]);
}

#[test]
fn budget_stop_does_not_publish_at_zero_or_the_final_pivot() {
    let mut empty = Simplex::new();
    assert_eq!(
        empty.check(&control(), 0),
        CheckResult::Incomplete { pivot_budget: 0 }
    );
    assert_eq!(empty.model(), Err(Error::ModelUnavailable));
    assert_eq!(empty.check(&control(), 1), CheckResult::Feasible);
    let system = System {
        variables: 1,
        rows: vec![vec![q("1")]],
        bounds: vec![premise(1, Side::Lower, "1", false, 0)],
    };
    let mut kernel = build(&system);
    assert_eq!(
        kernel.check(&control(), 1),
        CheckResult::Incomplete { pivot_budget: 1 }
    );
    assert_eq!(kernel.pivots(), 1);
    assert_eq!(kernel.model(), Err(Error::ModelUnavailable));
    kernel.assert_invariants();
    assert_eq!(kernel.check(&control(), 1), CheckResult::Feasible);
    assert_eq!(kernel.pivots(), 0);
    assert_model(&system, &kernel.model().unwrap());
}

/// The table's numerator-size scan runs at the start of a check and after
/// each pivot unless the test-recompute switch is set.
#[test]
fn the_numerator_scan_follows_the_recompute_switch() {
    let system = System {
        variables: 1,
        rows: vec![vec![q("2")]],
        bounds: vec![premise(1, Side::Lower, "1", false, 0)],
    };
    for off in [false, true] {
        let _switch = crate::engine::recompute_switch::set_off_for_test(off);
        let mut kernel = build(&system);
        let before = crate::engine::recompute_switch::numerator_scans();
        assert_eq!(kernel.check(&control(), 10), CheckResult::Feasible);
        assert_eq!(kernel.pivots(), 1);
        let scans = crate::engine::recompute_switch::numerator_scans() - before;
        assert_eq!(scans, if off { 0 } else { 2 }, "switch off {off}");
    }
}

/// A deterministic, seedable PRNG (splitmix64).
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
    fn small(&mut self, magnitude: u64) -> String {
        let value = i64::try_from(self.below(2 * magnitude + 1)).unwrap()
            - i64::try_from(magnitude).unwrap();
        value.to_string()
    }
}

/// Random tables under random bound sequences, marks, backtracks and budgeted checks: every check runs beside the
/// scanning reference, the invariants hold after every step, and each answer is checked against the bounds present.
#[test]
fn random_bound_sequences_with_backtracks_match_the_scanning_reference() {
    let mut checks = [0usize; 3];
    for seed in 0..400 {
        let mut rng = Rng(seed);
        let variables = 2 + usize::try_from(rng.below(3)).unwrap();
        let rows = (0..1 + rng.below(4))
            .map(|_| (0..variables).map(|_| q(&rng.small(3))).collect())
            .collect();
        let mut system = System {
            variables,
            rows,
            bounds: Vec::new(),
        };
        let mut kernel = build(&system);
        let columns = u64::try_from(variables + system.rows.len()).unwrap();
        let mut marks = Vec::new();
        let mut tag = 0;
        for _ in 0..40 {
            match rng.below(10) {
                0..=4 => {
                    let side = if rng.below(2) == 0 {
                        Side::Lower
                    } else {
                        Side::Upper
                    };
                    let bound = premise(
                        u32::try_from(rng.below(columns)).unwrap(),
                        side,
                        &rng.small(4),
                        rng.below(3) == 0,
                        tag,
                    );
                    tag += 1;
                    apply(&mut kernel, &bound);
                    system.bounds.push(bound);
                }
                5 => marks.push((kernel.mark(), system.bounds.len())),
                6 if !marks.is_empty() => {
                    let keep =
                        usize::try_from(rng.below(u64::try_from(marks.len()).unwrap())).unwrap();
                    let (mark, length) = marks[keep];
                    marks.truncate(keep);
                    kernel.backtrack_to(mark).unwrap();
                    system.bounds.truncate(length);
                }
                _ => {
                    let budget = 1 + usize::try_from(rng.below(6)).unwrap();
                    match kernel.check(&control(), budget) {
                        CheckResult::Feasible => {
                            assert_model(&system, &kernel.model().unwrap());
                            checks[0] += 1;
                        }
                        CheckResult::Infeasible(conflict) => {
                            assert!(accepts_conflict(&system, &conflict), "seed {seed}");
                            checks[1] += 1;
                        }
                        CheckResult::Incomplete { .. } => checks[2] += 1,
                        other => panic!("unexpected result: {other:?}"),
                    }
                }
            }
            kernel.assert_invariants();
        }
    }
    assert!(checks.iter().all(|&count| count > 50), "{checks:?}");
}
