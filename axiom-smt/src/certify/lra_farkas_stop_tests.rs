use std::cell::Cell;
use std::rc::Rc;
use std::time::Duration;

use super::*;
use crate::check_control::{CheckControl, StopReason};
use crate::query::CheckLimits;

fn rat(s: &str) -> ExactRational {
    ExactRational::parse(s).unwrap()
}

/// A test-clock control whose Nth poll reports the timeout.
fn control_stopping_at(at: u64) -> Rc<CheckControl> {
    let count = Rc::new(Cell::new(0u64));
    let probe = count.clone();
    Rc::new(CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(Duration::from_secs(1)),
            ..CheckLimits::default()
        },
        move || {
            probe.set(probe.get() + 1);
            if probe.get() >= at {
                Duration::from_secs(100)
            } else {
                Duration::ZERO
            }
        },
    ))
}

// ---- lra_farkas pre-pass ---------------------------------------------------

fn farkas_input() -> (Vec<LraRow>, Vec<LraBound>, Vec<LraPremise>) {
    let rows = vec![
        LraRow {
            slack: 3,
            terms: vec![LraRowTerm {
                variable: 0,
                coefficient: rat("1"),
            }],
        },
        LraRow {
            slack: 4,
            terms: vec![LraRowTerm {
                variable: 1,
                coefficient: rat("1"),
            }],
        },
        LraRow {
            slack: 5,
            terms: vec![LraRowTerm {
                variable: 2,
                coefficient: rat("1"),
            }],
        },
    ];
    let bounds = vec![
        LraBound {
            tag: 1,
            variable: 3,
            side: LraSide::Upper,
            value: rat("0"),
            strict: false,
        },
        LraBound {
            tag: 2,
            variable: 4,
            side: LraSide::Upper,
            value: rat("0"),
            strict: false,
        },
        LraBound {
            tag: 3,
            variable: 5,
            side: LraSide::Lower,
            value: rat("1"),
            strict: false,
        },
    ];
    let premises = vec![
        LraPremise {
            tag: 1,
            multiplier: rat("1"),
        },
        LraPremise {
            tag: 2,
            multiplier: rat("1"),
        },
        LraPremise {
            tag: 3,
            multiplier: rat("1"),
        },
    ];
    (rows, bounds, premises)
}

/// A test clock that never times out and records every poll, so a full run
/// pins the stage windows: removing or adding any poll changes the total.
fn counting_clock() -> (Rc<CheckControl>, Rc<Cell<u64>>) {
    let count = Rc::new(Cell::new(0u64));
    let probe = count.clone();
    (
        Rc::new(CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::from_secs(1)),
                ..CheckLimits::default()
            },
            move || {
                probe.set(probe.get() + 1);
                Duration::ZERO
            },
        )),
        count,
    )
}

fn assert_farkas_stage_stops(at: &[u64]) {
    let (rows, bounds, premises) = farkas_input();
    for &threshold in at {
        assert_eq!(
            check(
                &rows,
                &bounds,
                &premises,
                &control_stopping_at(threshold),
                usize::MAX
            ),
            LraFarkasOutcome::Stopped(StopReason::TimedOut)
        );
    }
    let (control, count) = counting_clock();
    assert!(matches!(
        check(&rows, &bounds, &premises, &control, usize::MAX),
        LraFarkasOutcome::Refused(_)
    ));
    assert_eq!(count.get(), 28, "total polls for the Farkas check");
}

#[test]
fn farkas_multiplier_stage_stops_leave_no_partial_state() {
    assert_farkas_stage_stops(&[1, 2, 3]);
}

#[test]
fn farkas_tag_index_stage_stops_leave_no_partial_state() {
    assert_farkas_stage_stops(&[4, 5, 6]);
}

#[test]
fn farkas_ambiguous_tag_stage_stops_leave_no_partial_state() {
    assert_farkas_stage_stops(&[7, 8, 9]);
}

#[test]
fn farkas_premise_index_stage_stops_leave_no_partial_state() {
    assert_farkas_stage_stops(&[10, 11, 12]);
}

#[test]
fn farkas_slack_rows_stage_stops_leave_no_partial_state() {
    assert_farkas_stage_stops(&[13, 14, 15]);
}

#[test]
fn farkas_duplicate_slack_stage_stops_leave_no_partial_state() {
    assert_farkas_stage_stops(&[16, 17, 18]);
}

#[test]
fn farkas_slack_row_stage_stops_leave_no_partial_state() {
    assert_farkas_stage_stops(&[19, 20, 21]);
}

#[test]
fn farkas_row_names_stage_stops_leave_no_partial_state() {
    assert_farkas_stage_stops(&[22, 23, 24]);
}

#[test]
fn farkas_main_loop_stage_stops_leave_no_partial_state() {
    // The pre-pass polls 1..24 and the check entry poll is 25; the main
    // visit loop then charges one poll per variable, 26..28.
    assert_farkas_stage_stops(&[26, 27, 28]);
}

#[test]
fn farkas_main_loop_charges_the_stated_budget() {
    let (rows, bounds, premises) = farkas_input();
    // The walk visits three variables, so a budget of one cannot complete it.
    assert_eq!(
        check(&rows, &bounds, &premises, &control_stopping_at(u64::MAX), 1),
        LraFarkasOutcome::Incomplete
    );
    // A budget that covers all three visits completes and reaches the
    // residual refusal.
    assert!(matches!(
        check(&rows, &bounds, &premises, &control_stopping_at(u64::MAX), 3),
        LraFarkasOutcome::Refused(_)
    ));
}
