use super::*;
use crate::__runtime::{AccountingScope, MemoryGovernor, PRESSURE};
use crate::query::{CancellationToken, CheckLimits};
use std::cell::Cell;
use std::rc::Rc;
use std::sync::atomic::Ordering;
use std::time::Duration;

#[test]
fn finite_work_limits_remain_explicit_and_copy_does_not_double_charge() {
    let control = CheckControl::new(&CheckLimits::default());
    let mut work = Work::new(&control, 2).unwrap();
    assert_eq!(work.copy(&[7u8, 8]).unwrap(), [7, 8]);
    assert_eq!(work.spent(), 2);
    assert_eq!(work.step(), Err(WorkError::BudgetExceeded { limit: 2 }));
}

#[test]
fn allocation_growth_preserves_contents_without_charging_primitive_work() {
    let control = CheckControl::new(&CheckLimits::default());
    let work = Work::new(&control, 0).unwrap();
    let mut values = Vec::new();
    work.grow(&mut values, 2).unwrap();
    values.extend([7u8, 8]);
    work.grow(&mut values, 1).unwrap();
    assert_eq!(values, [7, 8]);
    let mut map = HashMap::new();
    work.map(&mut map, 1).unwrap();
    map.insert(7u8, 8u8);
    work.map(&mut map, 1).unwrap();
    assert_eq!(map.get(&7), Some(&8));
    assert_eq!(work.spent(), 0);
}

#[test]
fn vector_capacity_overflow_latches_memory_without_allocating() {
    let control = CheckControl::new(&CheckLimits::default());
    let work = Work::new(&control, usize::MAX).unwrap();
    assert_eq!(
        work.vector::<u8>(usize::MAX),
        Err(WorkError::Stopped(StopReason::ResourceExhausted(
            ResourceKind::Memory
        )))
    );
    assert_eq!(
        control.poll(),
        Err(StopReason::ResourceExhausted(ResourceKind::Memory))
    );
}

#[test]
fn vector_growth_capacity_overflow_latches_memory_without_allocating() {
    let control = CheckControl::new(&CheckLimits::default());
    let work = Work::new(&control, usize::MAX).unwrap();
    let mut values: Vec<u8> = Vec::new();
    assert_eq!(
        work.grow(&mut values, usize::MAX),
        Err(WorkError::Stopped(StopReason::ResourceExhausted(
            ResourceKind::Memory
        )))
    );
    assert!(values.is_empty());
    assert_eq!(
        control.poll(),
        Err(StopReason::ResourceExhausted(ResourceKind::Memory))
    );
}

#[test]
fn map_capacity_overflow_latches_memory_without_allocating() {
    let control = CheckControl::new(&CheckLimits::default());
    let work = Work::new(&control, usize::MAX).unwrap();
    let mut values: HashMap<u8, u8> = HashMap::new();
    assert_eq!(
        work.map(&mut values, usize::MAX),
        Err(WorkError::Stopped(StopReason::ResourceExhausted(
            ResourceKind::Memory
        )))
    );
    assert!(values.is_empty());
    assert_eq!(
        control.poll(),
        Err(StopReason::ResourceExhausted(ResourceKind::Memory))
    );
}

#[test]
fn shared_memory_signal_stops_comparison_storage_and_latches_its_control() {
    let governor =
        MemoryGovernor::with_main_thread_pressure_reader(AccountingScope::ProcessOnly, || {
            Ok(false)
        });
    let resources = governor.resources();
    let signal = resources.pressure_flag();
    let control = CheckControl::with_runtime(&CheckLimits::default(), Some(resources));
    let work = Work::new(&control, usize::MAX).unwrap();
    signal.store(PRESSURE, Ordering::Relaxed);
    assert_eq!(
        work.vector::<u8>(1),
        Err(WorkError::Stopped(StopReason::ResourceExhausted(
            ResourceKind::Memory
        )))
    );
    signal.store(0, Ordering::Relaxed);
    assert_eq!(
        control.poll(),
        Err(StopReason::ResourceExhausted(ResourceKind::Memory))
    );
}

#[test]
fn long_filled_storage_observes_a_stop_during_initialization() {
    let calls = Rc::new(Cell::new(0usize));
    let observed = Rc::clone(&calls);
    let control = CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(Duration::from_secs(1)),
            ..CheckLimits::default()
        },
        move || {
            let next = observed.get() + 1;
            observed.set(next);
            if next >= 4 {
                Duration::from_secs(2)
            } else {
                Duration::ZERO
            }
        },
    );
    let work = Work::new(&control, usize::MAX).unwrap();
    assert_eq!(
        work.filled(1024, 7u8),
        Err(WorkError::Stopped(StopReason::TimedOut))
    );
}

#[test]
fn allocation_failure_preserves_cancellation_and_timeout_priority() {
    let token = CancellationToken::new();
    let control = CheckControl::new(&CheckLimits {
        cancellation: Some(token.clone()),
        ..CheckLimits::default()
    });
    let work = Work::new(&control, usize::MAX).unwrap();
    token.cancel();
    assert_eq!(
        work.memory_error(),
        WorkError::Stopped(StopReason::Cancelled)
    );

    let elapsed = Rc::new(Cell::new(Duration::ZERO));
    let clock = Rc::clone(&elapsed);
    let control = CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(Duration::from_secs(1)),
            ..CheckLimits::default()
        },
        move || clock.get(),
    );
    let work = Work::new(&control, usize::MAX).unwrap();
    elapsed.set(Duration::from_secs(2));
    assert_eq!(
        work.memory_error(),
        WorkError::Stopped(StopReason::TimedOut)
    );
}

#[test]
fn representational_work_counter_limit_cannot_wrap() {
    let control = CheckControl::new(&CheckLimits::default());
    let mut work = Work {
        control: &control,
        limit: usize::MAX,
        spent: usize::MAX,
        peak: Cell::new(None),
    };
    assert_eq!(
        work.step(),
        Err(WorkError::BudgetExceeded { limit: usize::MAX })
    );
}
#[test]
fn work_limit_latches_the_existing_step_stop() {
    let control = crate::check_control::CheckControl::new(&crate::query::CheckLimits::default());
    let work = super::Work::new(&control, 0).unwrap();
    let error = work.vector::<u8>(1).unwrap_err();
    let reason = crate::check_control::StopReason::ResourceExhausted(
        crate::check_control::ResourceKind::Steps,
    );
    assert_eq!(error.stop(&control), reason);
    assert_eq!(control.poll(), Err(reason));
}
