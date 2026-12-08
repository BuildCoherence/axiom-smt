use super::*;
use crate::check_control::{ResourceKind, ResourceLimits};
use crate::query::{CancellationToken, CheckLimits};
use std::cell::{Cell, RefCell};
use std::time::Duration;

fn parent() -> Rc<CheckControl> {
    Rc::new(CheckControl::new(&CheckLimits::default()))
}

fn spend(control: &CheckControl, work: usize) -> bool {
    (0..work).all(|_| control.poll().is_ok())
}

fn exhaust(control: &CheckControl) -> usize {
    let mut spent = 0;
    while control.poll().is_ok() {
        spent += 1;
    }
    spent
}

#[test]
fn preparation_and_search_receive_independent_capped_sibling_slices() {
    let parent = parent();
    let result = race_with_stage_slices(
        &parent,
        |preparation, search| {
            assert!(!Rc::ptr_eq(&preparation, &search));
            assert_eq!(preparation.poll(), Ok(()));
            assert!(preparation.work_exhausted());
            assert!(!preparation.work_stopped());
            assert_eq!(search.poll(), Ok(()));
            assert!(search.work_exhausted());
            assert!(!search.work_stopped());
            Slice::Complete(31)
        },
        |_| -> Slice<()> { panic!("rewritten search completed") },
        1,
        1,
    );
    assert_eq!(result, Ok(Winner::Rewritten(31)));
    assert_eq!(parent.poll(), Ok(()));
}

#[test]
fn a_search_stage_stop_retries_with_the_prepared_view() {
    let prepared = Cell::new(false);
    let preparation_calls = Cell::new(0);
    let search_calls = Cell::new(0);
    let originals = RefCell::new(Vec::new());
    let result = race_with_stage_slices(
        &parent(),
        |preparation, search| {
            if !prepared.get() {
                assert_eq!(preparation.poll(), Ok(()));
                prepared.set(true);
                preparation_calls.set(preparation_calls.get() + 1);
            }
            search_calls.set(search_calls.get() + 1);
            if spend(&search, 2) {
                Slice::Complete(37)
            } else {
                Slice::Refused
            }
        },
        |control| {
            originals.borrow_mut().push(exhaust(&control));
            Slice::<()>::Refused
        },
        1,
        1,
    );
    assert_eq!(result, Ok(Winner::Rewritten(37)));
    assert_eq!(preparation_calls.get(), 1);
    assert_eq!(search_calls.get(), 2);
    assert_eq!(*originals.borrow(), [2]);
}

#[test]
fn a_derived_preparation_stop_yields_to_the_original() {
    let parent = parent();
    let result = race_with_stage_slices(
        &parent,
        |preparation, search| {
            let derived = preparation.within_deadline_of(&parent);
            assert_eq!(exhaust(&derived), 1);
            assert!(derived.work_stopped());
            assert!(!preparation.work_stopped());
            assert!(preparation.exhaust(ResourceKind::Steps).is_err());
            assert!(!search.work_exhausted());
            Slice::<()>::Refused
        },
        |control| {
            assert!(!Rc::ptr_eq(&parent, &control));
            assert_eq!(control.poll(), Ok(()));
            Slice::Complete(41)
        },
        1,
        1,
    );
    assert_eq!(result, Ok(Winner::Original(41)));
}

#[test]
fn both_stage_slices_preserve_the_enclosing_work_cap() {
    let parent = parent();
    let outer = Rc::new(parent.within_work(3));
    let result = race_with_stage_slices(
        &outer,
        |preparation, search| {
            assert_eq!(preparation.poll(), Ok(()));
            assert_eq!(search.poll(), Ok(()));
            Slice::Complete(43)
        },
        |_| -> Slice<()> { panic!("enclosing work was spent") },
        1,
        1,
    );
    assert_eq!(
        result,
        Err(StopReason::ResourceExhausted(ResourceKind::Steps))
    );
    assert_eq!(parent.poll(), Ok(()));
}

#[test]
fn a_latched_memory_stop_in_either_stage_withholds_a_completed_answer() {
    for preparation_stops in [false, true] {
        let parent = parent();
        let result = race_with_stage_slices(
            &parent,
            |preparation, search| {
                let control = if preparation_stops {
                    preparation
                } else {
                    search
                };
                assert!(control.exhaust(ResourceKind::Memory).is_err());
                Slice::Complete(47)
            },
            |_| -> Slice<()> { panic!("memory stopped the rewritten turn") },
            1,
            1,
        );
        assert_eq!(
            result,
            Err(StopReason::ResourceExhausted(ResourceKind::Memory))
        );
        assert_eq!(
            parent.poll(),
            Err(StopReason::ResourceExhausted(ResourceKind::Memory))
        );
    }
}

#[test]
fn a_surviving_rewritten_arm_receives_the_parent_for_both_stages() {
    let parent = parent();
    let calls = Cell::new(0);
    let result = race_with_stage_slices(
        &parent,
        |preparation, search| {
            calls.set(calls.get() + 1);
            if calls.get() == 1 {
                exhaust(&preparation);
                Slice::Refused
            } else {
                assert!(Rc::ptr_eq(&preparation, &parent));
                assert!(Rc::ptr_eq(&search, &parent));
                Slice::Complete(53)
            }
        },
        |_| Slice::<()>::Refused,
        1,
        1,
    );
    assert_eq!(result, Ok(Winner::Rewritten(53)));
    assert_eq!(calls.get(), 2);
}

#[test]
fn a_terminal_preparation_refusal_after_its_last_permit_retires_the_arm() {
    let parent = parent();
    let result = race_with_stage_slices(
        &parent,
        |preparation, search| {
            assert_eq!(preparation.poll(), Ok(()));
            assert!(preparation.work_exhausted());
            assert!(!preparation.work_stopped());
            assert!(!search.work_exhausted());
            Slice::<()>::Refused
        },
        |control| {
            assert!(Rc::ptr_eq(&control, &parent));
            Slice::Complete(59)
        },
        1,
        1,
    );
    assert_eq!(result, Ok(Winner::Original(59)));
}

#[test]
fn rewritten_answer_within_the_initial_slice_completes() {
    let result = race(
        &parent(),
        |_| Slice::Complete(7),
        |_| -> Slice<()> { panic!("original search was not needed") },
    );
    assert_eq!(result, Ok(Winner::Rewritten(7)));
}

#[test]
fn a_refusal_after_the_last_successful_poll_retires_the_arm() {
    let parent = parent();
    let result = race_with_slice(
        &parent,
        |control| {
            assert_eq!(control.poll(), Ok(()));
            assert!(control.work_exhausted());
            assert!(!control.work_stopped());
            Slice::<()>::Refused
        },
        |control| {
            assert!(Rc::ptr_eq(&control, &parent));
            Slice::Complete(17)
        },
        1,
    );
    assert_eq!(result, Ok(Winner::Original(17)));
}

#[test]
fn a_nested_search_race_yields_when_its_enclosing_slice_is_spent() {
    let parent = parent();
    let outer = Rc::new(parent.within_work(3));
    let calls = Cell::new(0);
    let result = race_with_slice(
        &outer,
        |control| {
            calls.set(calls.get() + 1);
            while control.poll().is_ok() {}
            Slice::<()>::Refused
        },
        |_| -> Slice<()> { panic!("the enclosing slice is spent") },
        1,
    );
    assert_eq!(
        result,
        Err(StopReason::ResourceExhausted(ResourceKind::Steps))
    );
    assert_eq!(calls.get(), 1);
    assert_eq!(parent.poll(), Ok(()));
}

#[test]
fn a_nested_answer_on_the_last_poll_remains_publishable() {
    let parent = parent();
    let outer = Rc::new(parent.within_work(3));
    let result = race_with_slice(
        &outer,
        |control| {
            assert_eq!(control.poll(), Ok(()));
            Slice::Complete(19)
        },
        |_| -> Slice<()> { panic!("the first search already completed") },
        1,
    );
    assert_eq!(result, Ok(Winner::Rewritten(19)));
    assert_eq!(parent.poll(), Ok(()));
}

#[test]
fn memory_stops_stay_latched_after_pressure_clears_in_either_arm() {
    use std::sync::atomic::Ordering;
    for original_stops in [false, true] {
        let governor = crate::__runtime::MemoryGovernor::with_main_thread_pressure_reader(
            crate::__runtime::AccountingScope::ProcessOnly,
            || Ok(false),
        );
        let runtime = governor.resources();
        let pressure = runtime.pressure_flag();
        let parent = Rc::new(CheckControl::with_runtime(
            &CheckLimits::default(),
            Some(runtime),
        ));
        let survivor_calls = Cell::new(0);
        let stop = |control: &CheckControl| {
            pressure.store(crate::__runtime::PRESSURE, Ordering::Relaxed);
            assert_eq!(
                control.poll(),
                Err(StopReason::ResourceExhausted(ResourceKind::Memory))
            );
            pressure.store(0, Ordering::Relaxed);
        };
        let result = race_with_slice(
            &parent,
            |control| {
                if original_stops {
                    if survivor_calls.replace(survivor_calls.get() + 1) != 0 {
                        return Slice::Complete(23);
                    }
                    while control.poll().is_ok() {}
                } else {
                    stop(&control);
                }
                Slice::Refused
            },
            |control| {
                if original_stops {
                    stop(&control);
                    Slice::Refused
                } else {
                    survivor_calls.set(survivor_calls.get() + 1);
                    Slice::Complete(29)
                }
            },
            1,
        );
        assert_eq!(
            result,
            Err(StopReason::ResourceExhausted(ResourceKind::Memory))
        );
        assert_eq!(
            parent.poll(),
            Err(StopReason::ResourceExhausted(ResourceKind::Memory))
        );
        assert_eq!(survivor_calls.get(), usize::from(original_stops));
    }
}

#[test]
fn nested_memory_stops_propagate_through_each_scheduler_parent() {
    let parent = parent();
    let outer = Rc::new(parent.within_work(10));
    let result = race_with_slice(
        &outer,
        |control| {
            assert_eq!(
                control.exhaust(ResourceKind::Memory),
                Err(StopReason::ResourceExhausted(ResourceKind::Memory))
            );
            Slice::<()>::Refused
        },
        |_| -> Slice<()> { panic!("memory stopped the rewritten search") },
        1,
    );
    assert_eq!(
        result,
        Err(StopReason::ResourceExhausted(ResourceKind::Memory))
    );
    assert_eq!(
        outer.poll(),
        Err(StopReason::ResourceExhausted(ResourceKind::Memory))
    );
    assert_eq!(
        parent.propagate_stop(&outer),
        Err(StopReason::ResourceExhausted(ResourceKind::Memory))
    );
    assert_eq!(
        parent.poll(),
        Err(StopReason::ResourceExhausted(ResourceKind::Memory))
    );
}

#[test]
fn engine_setup_and_search_share_the_slice_and_reuse_the_prepared_view() {
    let prepared = Rc::new([2, 3, 5]);
    let address = prepared.as_ptr();
    let attempts = Cell::new(0);
    let original_calls = Cell::new(0);
    let result = race_with_slice(
        &parent(),
        |control| {
            assert_eq!(prepared.as_ptr(), address);
            attempts.set(attempts.get() + 1);
            for _ in 0..2 {
                if control.poll().is_err() {
                    return Slice::Refused;
                }
            }
            if control.poll().is_ok() {
                Slice::Complete(prepared[2])
            } else {
                Slice::Refused
            }
        },
        |control| {
            original_calls.set(original_calls.get() + 1);
            while control.poll().is_ok() {}
            Slice::<()>::Refused
        },
        2,
    );
    assert_eq!(result, Ok(Winner::Rewritten(5)));
    assert_eq!(attempts.get(), 2);
    assert_eq!(original_calls.get(), 1);
}

#[test]
fn later_rewritten_slice_answers_after_original_slices_are_spent() {
    let visits = RefCell::new(Vec::new());
    let result = race_with_slice(
        &parent(),
        |control| {
            if spend(&control, 9) {
                Slice::Complete(9)
            } else {
                visits.borrow_mut().push(('r', 0));
                Slice::Refused
            }
        },
        |control| {
            visits.borrow_mut().push(('o', exhaust(&control)));
            Slice::<()>::Refused
        },
        1,
    );
    assert_eq!(result, Ok(Winner::Rewritten(9)));
    assert_eq!(*visits.borrow(), [('r', 0), ('o', 2), ('r', 0), ('o', 8)]);
}

#[test]
fn later_original_slice_answers_after_rewritten_slices_are_spent() {
    let visits = RefCell::new(Vec::new());
    let result = race_with_slice(
        &parent(),
        |control| {
            visits.borrow_mut().push(exhaust(&control));
            Slice::<()>::Refused
        },
        |control| {
            if spend(&control, 7) {
                Slice::Complete(7)
            } else {
                Slice::Refused
            }
        },
        1,
    );
    assert_eq!(result, Ok(Winner::Original(7)));
    assert_eq!(*visits.borrow(), [1, 4]);
}

#[test]
fn rewritten_refusal_runs_the_original_without_a_local_slice() {
    let parent = parent();
    let result = race_with_slice(
        &parent,
        |_| Slice::<()>::Refused,
        |control| {
            assert!(Rc::ptr_eq(&control, &parent));
            assert!(spend(&control, 100));
            Slice::Complete(3)
        },
        1,
    );
    assert_eq!(result, Ok(Winner::Original(3)));
}

#[test]
fn a_regular_search_step_limit_does_not_retry_the_rewritten_search() {
    let attempts = Cell::new(0);
    let parent = parent();
    let result = race_with_slice(
        &parent,
        |control| {
            attempts.set(attempts.get() + 1);
            control
                .configure_search(ResourceLimits {
                    steps: 0,
                    conflicts: usize::MAX,
                })
                .unwrap();
            assert_eq!(
                control.begin_step(),
                Err(StopReason::ResourceExhausted(ResourceKind::Steps))
            );
            assert!(!control.work_exhausted());
            Slice::<()>::Refused
        },
        |control| {
            assert!(Rc::ptr_eq(&control, &parent));
            Slice::Complete(5)
        },
        10,
    );
    assert_eq!(result, Ok(Winner::Original(5)));
    assert_eq!(attempts.get(), 1);
}

#[test]
fn original_refusal_runs_the_rewritten_search_without_a_local_slice() {
    let parent = parent();
    let rewritten_calls = Cell::new(0);
    let original_calls = Cell::new(0);
    let result = race_with_slice(
        &parent,
        |control| {
            rewritten_calls.set(rewritten_calls.get() + 1);
            if rewritten_calls.get() == 1 {
                exhaust(&control);
                Slice::Refused
            } else {
                assert!(Rc::ptr_eq(&control, &parent));
                assert!(spend(&control, 100));
                Slice::Complete(7)
            }
        },
        |_| {
            original_calls.set(original_calls.get() + 1);
            Slice::<()>::Refused
        },
        1,
    );
    assert_eq!(result, Ok(Winner::Rewritten(7)));
    assert_eq!(rewritten_calls.get(), 2);
    assert_eq!(original_calls.get(), 1);
}

#[test]
fn both_searches_can_refuse_without_a_resource_stop() {
    for rewritten_spends_slice in [false, true] {
        let parent = parent();
        let rewritten_calls = Cell::new(0);
        let original_calls = Cell::new(0);
        let result = race_with_slice(
            &parent,
            |control| {
                rewritten_calls.set(rewritten_calls.get() + 1);
                if rewritten_spends_slice && rewritten_calls.get() == 1 {
                    exhaust(&control);
                }
                Slice::<()>::Refused
            },
            |_| {
                original_calls.set(original_calls.get() + 1);
                Slice::<()>::Refused
            },
            1,
        );
        assert_eq!(result, Ok(Winner::Refused));
        assert_eq!(
            rewritten_calls.get(),
            1 + usize::from(rewritten_spends_slice)
        );
        assert_eq!(original_calls.get(), 1);
        assert_eq!(parent.poll(), Ok(()));
    }
}

#[test]
fn cancellation_during_surviving_rewritten_search_withholds_answer_and_refusal() {
    for rewritten_decides in [false, true] {
        let token = CancellationToken::new();
        let parent = Rc::new(CheckControl::new(&CheckLimits {
            cancellation: Some(token.clone()),
            ..CheckLimits::default()
        }));
        let rewritten_calls = Cell::new(0);
        let result = race_with_slice(
            &parent,
            |control| {
                rewritten_calls.set(rewritten_calls.get() + 1);
                if rewritten_calls.get() == 1 {
                    exhaust(&control);
                    Slice::Refused
                } else {
                    assert!(Rc::ptr_eq(&control, &parent));
                    token.cancel();
                    if rewritten_decides {
                        Slice::Complete(7)
                    } else {
                        Slice::Refused
                    }
                }
            },
            |_| Slice::<()>::Refused,
            1,
        );
        assert_eq!(result, Err(StopReason::Cancelled));
        assert_eq!(rewritten_calls.get(), 2);
    }
}

#[test]
fn cancellation_before_an_arm_starts_withholds_every_answer() {
    let token = CancellationToken::new();
    let parent = Rc::new(CheckControl::new(&CheckLimits {
        cancellation: Some(token.clone()),
        ..CheckLimits::default()
    }));
    token.cancel();
    let result = race_with_slice(
        &parent,
        |_| -> Slice<()> { panic!("cancelled check entered rewritten search") },
        |_| -> Slice<()> { panic!("cancelled check entered original search") },
        1,
    );
    assert_eq!(result, Err(StopReason::Cancelled));
}

#[test]
fn cancellation_after_either_arm_withholds_its_answer() {
    for original_wins in [false, true] {
        let token = CancellationToken::new();
        let parent = Rc::new(CheckControl::new(&CheckLimits {
            cancellation: Some(token.clone()),
            ..CheckLimits::default()
        }));
        let result = race_with_slice(
            &parent,
            |control| {
                if original_wins {
                    exhaust(&control);
                    Slice::Refused
                } else {
                    token.cancel();
                    Slice::Complete(1)
                }
            },
            |_| {
                token.cancel();
                Slice::Complete(2)
            },
            1,
        );
        assert_eq!(result, Err(StopReason::Cancelled));
    }
}

#[test]
fn cancellation_during_unsliced_original_is_preserved() {
    let token = CancellationToken::new();
    let parent = Rc::new(CheckControl::new(&CheckLimits {
        cancellation: Some(token.clone()),
        ..CheckLimits::default()
    }));
    let result = race_with_slice(
        &parent,
        |_| Slice::<()>::Refused,
        |_| {
            token.cancel();
            Slice::Complete(2)
        },
        1,
    );
    assert_eq!(result, Err(StopReason::Cancelled));
}

#[test]
fn parent_deadline_is_not_replaced_by_a_work_slice() {
    let parent = Rc::new(CheckControl::new(&CheckLimits {
        timeout: Some(Duration::ZERO),
        ..CheckLimits::default()
    }));
    let result = race_with_slice(&parent, |_| Slice::Complete(1), |_| Slice::Complete(2), 1);
    assert_eq!(result, Err(StopReason::TimedOut));
}

#[test]
fn slices_grow_from_zero_and_saturate() {
    assert_eq!(next_slice(0), 1);
    assert_eq!(next_slice(1), 2);
    assert_eq!(next_slice(INITIAL_WORK), 2 * INITIAL_WORK);
    assert_eq!(next_slice(usize::MAX), usize::MAX);
}

#[test]
fn deadline_during_surviving_rewritten_search_withholds_answer_and_refusal() {
    for rewritten_decides in [false, true] {
        let elapsed = Rc::new(Cell::new(Duration::ZERO));
        let clock = elapsed.clone();
        let parent = Rc::new(CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::from_secs(1)),
                ..CheckLimits::default()
            },
            move || clock.get(),
        ));
        let rewritten_calls = Cell::new(0);
        let result = race_with_slice(
            &parent,
            |control| {
                rewritten_calls.set(rewritten_calls.get() + 1);
                if rewritten_calls.get() == 1 {
                    exhaust(&control);
                    Slice::Refused
                } else {
                    assert!(Rc::ptr_eq(&control, &parent));
                    elapsed.set(Duration::from_secs(2));
                    if rewritten_decides {
                        Slice::Complete(7)
                    } else {
                        Slice::Refused
                    }
                }
            },
            |_| Slice::<()>::Refused,
            1,
        );
        assert_eq!(result, Err(StopReason::TimedOut));
        assert_eq!(rewritten_calls.get(), 2);
    }
}

#[test]
fn a_committed_turn_prepares_within_its_deadline_and_searches_with_the_parent() {
    let parent = parent();
    let result = race_with_stage_slices(
        &parent,
        |preparation, search| {
            assert!(preparation
                .remaining()
                .is_some_and(|remaining| remaining <= PREPARATION_TIME));
            assert!(!preparation.has_work_slice());
            assert!(Rc::ptr_eq(&search, &parent));
            Slice::Complete(1)
        },
        |_| -> Slice<()> { panic!("the original runs only after a refusal") },
        COMMITTED_WORK + 1,
        COMMITTED_WORK + 1,
    );
    assert_eq!(result, Ok(Winner::Rewritten(1)));
}

#[test]
fn a_committed_refusal_gives_the_parent_to_the_original() {
    let parent = parent();
    let rewritten_calls = Cell::new(0);
    let result = race_with_stage_slices(
        &parent,
        |_, _| {
            rewritten_calls.set(rewritten_calls.get() + 1);
            Slice::<()>::Refused
        },
        |control| {
            assert!(Rc::ptr_eq(&control, &parent));
            Slice::Complete(2)
        },
        COMMITTED_WORK + 1,
        COMMITTED_WORK + 1,
    );
    assert_eq!(result, Ok(Winner::Original(2)));
    assert_eq!(rewritten_calls.get(), 1);
}

#[test]
fn alternating_slices_end_in_the_committed_turn() {
    let original_slices = Cell::new(0);
    let result = race_with_slice(
        &parent(),
        |control| {
            if control.has_work_slice() {
                exhaust(&control);
                Slice::Refused
            } else {
                Slice::Complete(7)
            }
        },
        |control| {
            original_slices.set(original_slices.get() + 1);
            exhaust(&control);
            Slice::<()>::Refused
        },
        1,
    );
    assert_eq!(result, Ok(Winner::Rewritten(7)));
    assert!(original_slices.get() > 0);
}
