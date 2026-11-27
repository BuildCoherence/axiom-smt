//! Each budget bound exhausted independently, nothing partial, and the
//! stop kept apart from the budget.

use super::{control, generous, rat, uv};
use crate::check_control::{CheckControl, StopReason};
use crate::engine::num::univariate::{
    gcd, isolate, real_root_count, real_roots_in, refine, square_free_decomposition,
    square_free_part, sturm_sequence, Bound, NumBudget, NumError, Operation, RPoly,
};
use crate::exact::algebraic::UnivariatePolynomial;
use crate::exact::{ExactInteger, ExactRational};
use crate::query::{CancellationToken, CheckLimits};

const BIG: u64 = 1 << 62;

#[test]
fn degree_bound_refuses_every_entry_with_nothing_partial() {
    let p = uv(&["-1", "0", "0", "0", "0", "1"]);
    let control = control();
    let budget = NumBudget::new(4, BIG, u32::MAX, u32::MAX);
    let refuse = |operation: Operation| NumError::Incomplete {
        bound: Bound::Degree,
        operation,
    };
    assert_eq!(
        real_root_count(&control, &budget, &p),
        Err(refuse(Operation::RootCount))
    );
    assert_eq!(
        isolate(&control, &budget, &p),
        Err(refuse(Operation::Isolation))
    );
    assert_eq!(
        square_free_part(&control, &budget, &p),
        Err(refuse(Operation::SquareFree))
    );
    assert_eq!(
        square_free_decomposition(&control, &budget, &p),
        Err(refuse(Operation::Decomposition))
    );
    assert_eq!(
        real_roots_in(&control, &budget, &p, &rat("-3"), &rat("3")),
        Err(refuse(Operation::IntervalCount))
    );
}

#[test]
fn coeff_bits_bound_refuses_every_entry() {
    // 2^100 x - 1: the input coefficient alone needs 101 bits.
    let leading = ExactInteger::from(2).pow(100);
    let p = UnivariatePolynomial::new(vec![leading, ExactInteger::from(-1)])
        .expect("nonzero leading coefficient");
    let control = control();
    let budget = NumBudget::new(64, 100, 64, 1024);
    let refuse = |operation: Operation| NumError::Incomplete {
        bound: Bound::CoeffBits,
        operation,
    };
    assert_eq!(
        real_root_count(&control, &budget, &p),
        Err(refuse(Operation::RootCount))
    );
    assert_eq!(
        isolate(&control, &budget, &p),
        Err(refuse(Operation::Isolation))
    );
    assert_eq!(
        square_free_part(&control, &budget, &p),
        Err(refuse(Operation::SquareFree))
    );
    assert_eq!(
        square_free_decomposition(&control, &budget, &p),
        Err(refuse(Operation::Decomposition))
    );
    assert_eq!(
        real_roots_in(&control, &budget, &p, &rat("-2"), &rat("2")),
        Err(refuse(Operation::IntervalCount))
    );
}

/// The smallest sequence budget that succeeds for `p`; the same call one
/// shorter refuses with the Sequence bound.
fn sequence_boundary(p: &UnivariatePolynomial) -> u32 {
    let control = control();
    let mut boundary = 0u32;
    for sequence in 1..=32u32 {
        let budget = NumBudget::new(64, BIG, sequence, BIG as u32);
        match real_root_count(&control, &budget, p) {
            Ok(_) => {
                boundary = sequence;
                break;
            }
            Err(NumError::Incomplete {
                bound: Bound::Sequence,
                ..
            }) => {}
            Err(other) => panic!("unexpected refusal {other:?}"),
        }
    }
    assert!(boundary >= 2, "a sequence bound that succeeds exists");
    let budget = NumBudget::new(64, BIG, boundary - 1, BIG as u32);
    assert_eq!(
        real_root_count(&control, &budget, p),
        Err(NumError::Incomplete {
            bound: Bound::Sequence,
            operation: Operation::RootCount,
        })
    );
    boundary
}

#[test]
fn sequence_bound_refuses_at_the_boundary() {
    // A generic quintic needs its full Sturm chain.
    let p = uv(&["1", "1", "0", "0", "0", "1"]);
    let boundary = sequence_boundary(&p);
    assert!(boundary >= 4, "the quintic's sequence is at least 4 long");
    let control = control();
    let budget = NumBudget::new(64, BIG, boundary - 1, BIG as u32);
    assert_eq!(
        sturm_sequence(&control, &budget, &RPoly::from_univariate(&p)),
        Err(NumError::Incomplete {
            bound: Bound::Sequence,
            operation: Operation::SturmSequence,
        })
    );
}

#[test]
fn bisection_bound_refuses_isolation_and_refinement_with_nothing_partial() {
    let p = uv(&["-2", "0", "1"]);
    let control = control();
    let tight = NumBudget::new(64, BIG, 64, 1);
    assert_eq!(
        isolate(&control, &tight, &p),
        Err(NumError::Incomplete {
            bound: Bound::Bisection,
            operation: Operation::Isolation,
        })
    );
    let claims = isolate(&control, &generous(), &p).expect("isolation with room");
    let width =
        ExactRational::new(ExactInteger::from(1), ExactInteger::from(2).pow(10)).expect("width");
    assert_eq!(
        refine(&control, &tight, &claims[0], &width),
        Err(NumError::Incomplete {
            bound: Bound::Bisection,
            operation: Operation::Refinement,
        })
    );
}

#[test]
fn adequate_budget_matches_the_generous_result() {
    for p in [
        uv(&["1", "1", "0", "0", "0", "1"]),
        uv(&["-2", "0", "1"]),
        uv(&["2", "7", "-4", "-4", "1", "1"]),
    ] {
        let control = control();
        let adequate = NumBudget::new(16, BIG, 32, 4096);
        assert_eq!(
            real_root_count(&control, &adequate, &p).expect("count"),
            real_root_count(&control, &generous(), &p).expect("count")
        );
        assert_eq!(
            isolate(&control, &adequate, &p).expect("isolation"),
            isolate(&control, &generous(), &p).expect("isolation")
        );
        assert_eq!(
            square_free_decomposition(&control, &adequate, &p).expect("decomposition"),
            square_free_decomposition(&control, &generous(), &p).expect("decomposition")
        );
    }
}

#[test]
fn already_cancelled_control_stops_not_budget() {
    let token = CancellationToken::new();
    token.cancel();
    let limits = CheckLimits {
        cancellation: Some(token),
        ..CheckLimits::default()
    };
    let control = CheckControl::with_runtime(&limits, None);
    assert_eq!(control.poll(), Err(StopReason::Cancelled));
    let p = uv(&["0", "1"]);
    let starved = NumBudget::new(0, 0, 0, 0);
    assert_eq!(
        real_root_count(&control, &starved, &p),
        Err(NumError::Stopped(StopReason::Cancelled))
    );
    assert_eq!(
        isolate(&control, &starved, &p),
        Err(NumError::Stopped(StopReason::Cancelled))
    );
    assert_eq!(
        square_free_part(&control, &starved, &p),
        Err(NumError::Stopped(StopReason::Cancelled))
    );
    assert_eq!(
        square_free_decomposition(&control, &starved, &p),
        Err(NumError::Stopped(StopReason::Cancelled))
    );
    assert_eq!(
        real_roots_in(&control, &starved, &p, &rat("-1"), &rat("1")),
        Err(NumError::Stopped(StopReason::Cancelled))
    );
    let fresh = super::control();
    let claims = isolate(&fresh, &generous(), &p).expect("isolates uncancelled");
    assert_eq!(
        refine(&control, &starved, &claims[0], &rat("1/4")),
        Err(NumError::Stopped(StopReason::Cancelled))
    );
    let a = RPoly::from_univariate(&p);
    let b = a.derivative();
    assert_eq!(
        gcd(&control, &starved, &a, &b),
        Err(NumError::Stopped(StopReason::Cancelled))
    );
    assert_eq!(
        sturm_sequence(&control, &starved, &a),
        Err(NumError::Stopped(StopReason::Cancelled))
    );
}

#[test]
fn non_positive_width_is_refused_before_any_step() {
    let p = uv(&["-2", "0", "1"]);
    let control = control();
    let claims = isolate(&control, &generous(), &p).expect("isolation");
    assert_eq!(
        refine(&control, &generous(), &claims[0], &rat("0")),
        Err(NumError::NonPositiveWidth)
    );
    assert_eq!(
        refine(&control, &generous(), &claims[0], &rat("-1/2")),
        Err(NumError::NonPositiveWidth)
    );
}

#[test]
fn a_large_coefficient_refuses_before_arithmetic_and_stops_when_cancelled() {
    let leading = ExactInteger::from(2).pow(1_000_000);
    let p = UnivariatePolynomial::new(vec![leading, ExactInteger::from(-1)]).unwrap();
    let budget = NumBudget::new(64, 65_536, 64, 1024);
    assert_eq!(
        isolate(&control(), &budget, &p),
        Err(NumError::Incomplete {
            bound: Bound::CoeffBits,
            operation: Operation::Isolation,
        })
    );
    let cancellation = CancellationToken::new();
    cancellation.cancel();
    let control = CheckControl::new(&CheckLimits {
        cancellation: Some(cancellation),
        ..CheckLimits::default()
    });
    assert_eq!(
        isolate(&control, &budget, &p),
        Err(NumError::Stopped(StopReason::Cancelled))
    );
}
