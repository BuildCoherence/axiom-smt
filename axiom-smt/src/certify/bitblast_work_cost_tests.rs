use super::*;
use crate::query::{CancellationToken, CheckLimits};

#[test]
fn measured_peak_covers_steps_and_nonconsuming_reservations() {
    let control = CheckControl::new(&CheckLimits::default());
    let mut work = Work::new(&control, 20).unwrap();
    work.step().unwrap();
    let (_, cost) = work
        .measure(|work| {
            work.step()?;
            work.reserve(9)?;
            work.step()?;
            Ok(())
        })
        .unwrap();
    assert_eq!(cost.steps, 2);
    assert_eq!(cost.peak, 10);
    assert_eq!(work.spent(), 3);
    assert_eq!(work.peak.get(), None);
    for limit in [9, 10, 11] {
        let mut replay = Work::new(&control, limit).unwrap();
        let result = replay.charge(cost);
        assert_eq!(result.is_ok(), limit >= 10);
        assert_eq!(replay.spent(), if limit >= 10 { 2 } else { 0 });
    }
}

#[test]
fn a_step_only_cost_cannot_pass_the_budget() {
    let control = CheckControl::new(&CheckLimits::default());
    let mut original = Work::new(&control, 3).unwrap();
    let (_, cost) = original
        .measure(|work| {
            for _ in 0..3 {
                work.step()?;
            }
            Ok(())
        })
        .unwrap();
    assert_eq!((cost.steps, cost.peak), (3, 3));
    let mut replay = Work::new(&control, 3).unwrap();
    replay.charge(cost).unwrap();
    assert_eq!(replay.step(), Err(WorkError::BudgetExceeded { limit: 3 }));
    assert_eq!(replay.spent(), 3);
}

#[test]
fn nested_measurement_restores_outer_peak_on_success_and_failure() {
    let control = CheckControl::new(&CheckLimits::default());
    let mut work = Work::new(&control, 20).unwrap();
    let (_, outer) = work
        .measure(|work| {
            work.step()?;
            let (_, inner) = work.measure(|work| {
                work.reserve(12)?;
                work.step()
            })?;
            assert_eq!((inner.steps, inner.peak), (1, 12));
            assert!(work.measure(|work| work.reserve(30)).is_err());
            work.step()
        })
        .unwrap();
    assert_eq!((outer.steps, outer.peak), (3, 13));
    assert_eq!(work.peak.get(), None);
    assert!(work.measure(|work| work.reserve(30)).is_err());
    assert_eq!(work.peak.get(), None);
}

#[test]
fn cached_charge_observes_cancellation_without_spending() {
    let token = CancellationToken::new();
    let control = CheckControl::new(&CheckLimits {
        cancellation: Some(token.clone()),
        ..CheckLimits::default()
    });
    let mut work = Work::new(&control, 10).unwrap();
    token.cancel();
    assert_eq!(
        work.charge(Cost { steps: 1, peak: 1 }),
        Err(WorkError::Stopped(StopReason::Cancelled))
    );
    assert_eq!(work.spent(), 0);
}

#[test]
fn maximum_budget_charge_preserves_subtraction_invariant() {
    let control = CheckControl::new(&CheckLimits::default());
    let mut work = Work::new(&control, usize::MAX).unwrap();
    work.charge(Cost {
        steps: usize::MAX,
        peak: usize::MAX,
    })
    .unwrap();
    assert_eq!(work.spent(), usize::MAX);
    assert_eq!(work.reserve(0), Ok(()));
    assert_eq!(
        work.charge(Cost { steps: 1, peak: 1 }),
        Err(WorkError::BudgetExceeded { limit: usize::MAX })
    );
    assert_eq!(work.spent(), usize::MAX);
}
