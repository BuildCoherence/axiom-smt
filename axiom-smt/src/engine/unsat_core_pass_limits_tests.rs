//! The shrink pass's own limits. A deadline on a step-count clock (the pass's control polls)
//! stops the pass within one poll of passing, wherever it passes (inside a solve or between
//! solves), and the pass answers Stopped with a core a fresh solve refutes. A memory bound below
//! the clause store's next growth refuses the solve before that allocation.
use super::super::selfcheck::{self_check, SelfCheckOutcome};
use super::super::shrink::{
    charge_memory, growth_peak, shrink, shrink_guarded, PassLimits, ShrinkStatus,
};
use super::*;
use crate::check_control::ResourceKind;
use std::cell::Cell;
use std::rc::Rc;
use std::time::Duration;

const FIXTURE: &str = include_str!("unsat_core_shrink_fixture.smt2");

/// A control whose test clock counts its reads (one per poll) and never times out.
fn counting_control() -> (CheckControl, Rc<Cell<usize>>) {
    let polls = Rc::new(Cell::new(0usize));
    let counter = Rc::clone(&polls);
    let control = CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(Duration::from_secs(3600)),
            cancellation: None,
        },
        move || {
            counter.set(counter.get() + 1);
            Duration::ZERO
        },
    );
    (control, polls)
}

/// The run of the pass under a deadline that passes `deadline` control polls after its first
/// reading (the anchor's charge; encoding before it is the control's alone): the clock is the
/// pass's own work, counted in polls, as every solve's stop check and every charge polls the
/// control once. Its answer, and the polls it made after that first reading.
struct DeadlineRun {
    status: ShrinkStatus,
    first: Vec<AssertionId>,
    core: Vec<AssertionId>,
    anchor_work: u64,
    polls: usize,
}

fn run_with_deadline(deadline: usize) -> DeadlineRun {
    let (_session, snapshot, _) = prepared(FIXTURE);
    let names = named(&snapshot);
    let (control, polls) = counting_control();
    let start = Cell::new(None::<usize>);
    let past_deadline = || {
        let first = start.get().unwrap_or_else(|| {
            start.set(Some(polls.get()));
            polls.get()
        });
        polls.get() >= first.saturating_add(deadline)
    };
    let limits = PassLimits {
        past_deadline: &past_deadline,
        memory_bytes: usize::MAX,
    };
    let answer = shrink_guarded(
        &snapshot,
        &names,
        &control,
        8,
        &limits,
        &mut EngineStats::default(),
    );
    if !answer.first.is_empty() {
        assert!(answer.core.iter().all(|id| answer.first.contains(id)));
        let fresh = CheckControl::new(&CheckLimits::default());
        assert_eq!(
            self_check(
                FIXTURE,
                &snapshot,
                &answer.core,
                &fresh,
                &mut EngineStats::default()
            ),
            SelfCheckOutcome::Verified,
            "deadline at poll {deadline}"
        );
    }
    DeadlineRun {
        status: answer.status,
        first: answer.first,
        core: answer.core,
        anchor_work: answer.anchor_work,
        polls: polls.get() - start.get().unwrap_or(0),
    }
}

#[test]
fn a_deadline_passing_at_any_poll_stops_the_pass_within_one_poll_with_a_refuted_core() {
    let whole = run_with_deadline(usize::MAX);
    assert!(matches!(whole.status, ShrinkStatus::Unsat));
    assert!(
        whole.anchor_work > 0,
        "the anchor's solve has polls inside it"
    );
    let mut stopped = 0;
    for deadline in 0..=whole.polls {
        let run = run_with_deadline(deadline);
        match run.status {
            // The deadline is read right after the poll that passes it, inside a solve or
            // before one; only a poll the pass makes between solves can come before that.
            ShrinkStatus::Stopped(StopReason::TimedOut) => {
                stopped += 1;
                assert!(
                    run.polls <= deadline + 1,
                    "deadline at poll {deadline}: {} polls",
                    run.polls
                );
            }
            // A deadline that passes only at the pass's last poll finds it done.
            ShrinkStatus::Unsat => {
                assert!(
                    deadline + 1 >= whole.polls,
                    "deadline at poll {deadline}: Unsat"
                );
                assert_eq!(run.polls, whole.polls);
                assert_eq!(run.core.len(), whole.core.len());
            }
            other => panic!("deadline at poll {deadline}: {other:?}"),
        }
        assert!(run.core.len() <= run.first.len());
    }
    assert!(
        stopped + 2 >= whole.polls,
        "{stopped} of {} deadlines stopped the pass",
        whole.polls
    );
}

/// Bytes the selector solver's clause store holds when the pass charges its anchor.
fn store_at_anchor(snapshot: &QuerySnapshot, names: &[AssertionId]) -> usize {
    let control = CheckControl::new(&CheckLimits::default());
    let dag = Dag::build(snapshot, &control).unwrap();
    let mut encoder = prepare(snapshot, &dag, names, &control).unwrap();
    encoder.assert_implied_equalities().unwrap();
    encoder.solver.clause_store_bytes()
}

#[test]
fn a_memory_bound_below_the_next_growth_refuses_the_solve_before_it() {
    let (_session, snapshot, _) = prepared(FIXTURE);
    let names = named(&snapshot);
    let peak = growth_peak(store_at_anchor(&snapshot, &names));
    assert!(peak > 0);
    let run = |memory_bytes| {
        let control = CheckControl::new(&CheckLimits::default());
        shrink_guarded(
            &snapshot,
            &names,
            &control,
            8,
            &PassLimits {
                past_deadline: &|| false,
                memory_bytes,
            },
            &mut EngineStats::default(),
        )
    };
    // One byte short of the store's next growth: the anchor is refused before it starts, so no
    // conflict is spent and no core is claimed.
    let refused = run(peak - 1);
    assert!(
        matches!(
            refused.status,
            ShrinkStatus::Stopped(StopReason::ResourceExhausted(ResourceKind::Memory))
        ),
        "{:?}",
        refused.status
    );
    assert!(refused.first.is_empty() && refused.core.is_empty());
    assert_eq!(refused.anchor_work, 0);
    // The anchor's growth fits but the store grows during it: a later solve is refused, and the
    // pass answers Stopped with the best core it has, which a fresh solve refutes.
    let later = run(peak);
    assert!(
        matches!(
            later.status,
            ShrinkStatus::Stopped(StopReason::ResourceExhausted(ResourceKind::Memory))
        ),
        "{:?}",
        later.status
    );
    assert!(!later.first.is_empty());
    assert!(later.core.iter().all(|id| later.first.contains(id)));
    assert_eq!(
        self_check(
            FIXTURE,
            &snapshot,
            &later.core,
            &CheckControl::new(&CheckLimits::default()),
            &mut EngineStats::default()
        ),
        SelfCheckOutcome::Verified
    );
    // With no bound the same pass completes.
    let unbounded = shrink(
        &snapshot,
        &names,
        &CheckControl::new(&CheckLimits::default()),
        8,
        &mut EngineStats::default(),
    );
    assert!(matches!(unbounded.status, ShrinkStatus::Unsat));
}

#[test]
fn the_growth_charge_counts_clause_store_capacity_beyond_its_length() {
    let (_session, snapshot, _) = prepared(FIXTURE);
    let names = named(&snapshot);
    let control = CheckControl::new(&CheckLimits::default());
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = prepare(&snapshot, &dag, &names, &control).unwrap();
    encoder.assert_implied_equalities().unwrap();
    let (length, capacity) = encoder.solver.reserve_clause_store_for_test(1 << 16);
    assert!(capacity > length, "{capacity} {length}");
    let literal = std::mem::size_of::<Lit>();
    assert_eq!(encoder.solver.clause_store_bytes(), capacity * literal);
    // A bound the length's growth fits but the capacity's does not: the charge refuses the solve.
    let charge = |memory_bytes| {
        charge_memory(
            &encoder,
            &CheckControl::new(&CheckLimits::default()),
            &PassLimits {
                past_deadline: &|| false,
                memory_bytes,
            },
        )
    };
    let peak = growth_peak(capacity * literal);
    assert!(growth_peak(length * literal) < peak);
    assert!(matches!(
        charge(peak - 1),
        Err(StopReason::ResourceExhausted(ResourceKind::Memory))
    ));
    assert_eq!(charge(peak), Ok(()));
}

#[test]
fn growth_peak_counts_the_store_and_its_doubled_buffer() {
    assert_eq!(growth_peak(0), 0);
    assert_eq!(growth_peak(4096), 3 * 4096);
    assert_eq!(growth_peak(usize::MAX), usize::MAX);
}

#[test]
fn a_stop_already_observed_outranks_a_memory_refusal() {
    let (_session, snapshot, _) = prepared(FIXTURE);
    let names = named(&snapshot);
    let control = CheckControl::new(&CheckLimits::default());
    let _ = control.exhaust(ResourceKind::Conflicts);
    let answer = shrink_guarded(
        &snapshot,
        &names,
        &control,
        8,
        &PassLimits {
            past_deadline: &|| false,
            memory_bytes: 0,
        },
        &mut EngineStats::default(),
    );
    assert!(
        matches!(
            answer.status,
            ShrinkStatus::Stopped(StopReason::ResourceExhausted(ResourceKind::Conflicts))
        ),
        "{:?}",
        answer.status
    );
}

#[test]
fn a_deadline_already_past_starts_no_solve() {
    let (_session, snapshot, _) = prepared(FIXTURE);
    let names = named(&snapshot);
    let control = CheckControl::new(&CheckLimits::default());
    let answer = shrink_guarded(
        &snapshot,
        &names,
        &control,
        8,
        &PassLimits {
            past_deadline: &|| true,
            memory_bytes: usize::MAX,
        },
        &mut EngineStats::default(),
    );
    assert!(matches!(
        answer.status,
        ShrinkStatus::Stopped(StopReason::TimedOut)
    ));
    assert!(answer.first.is_empty() && answer.core.is_empty());
    assert_eq!(answer.anchor_work, 0);
}

/// Pigeonhole, `holes + 1` pigeons into `holes` holes, every assertion named: its anchor solve
/// runs thousands of conflicts, so the solver polls many times inside that one solve.
fn pigeonhole(holes: usize) -> String {
    let mut text = String::from("(set-logic QF_UF)");
    for pigeon in 0..=holes {
        for hole in 0..holes {
            text += &format!("(declare-const x{pigeon}_{hole} Bool)");
        }
    }
    for pigeon in 0..=holes {
        let options: Vec<_> = (0..holes).map(|hole| format!("x{pigeon}_{hole}")).collect();
        text += &format!("(assert (! (or {}) :named p{pigeon}))", options.join(" "));
    }
    for hole in 0..holes {
        for first in 0..=holes {
            for second in first + 1..=holes {
                text += &format!(
                    "(assert (! (not (and x{first}_{hole} x{second}_{hole})) :named h{hole}_{first}_{second}))"
                );
            }
        }
    }
    text + "(check-sat)"
}

#[test]
fn a_deadline_passing_inside_a_long_solve_stops_that_solve_at_the_next_poll() {
    let source = pigeonhole(7);
    let (_session, snapshot, _) = prepared(&source);
    let names = named(&snapshot);
    let run = |deadline: usize| {
        let (control, polls) = counting_control();
        let start = Cell::new(None::<usize>);
        let past_deadline = || {
            let first = start.get().unwrap_or_else(|| {
                start.set(Some(polls.get()));
                polls.get()
            });
            polls.get() >= first.saturating_add(deadline)
        };
        let answer = shrink_guarded(
            &snapshot,
            &names,
            &control,
            0,
            &PassLimits {
                past_deadline: &past_deadline,
                memory_bytes: usize::MAX,
            },
            &mut EngineStats::default(),
        );
        (answer, polls.get() - start.get().unwrap_or(0))
    };
    let (whole, _) = run(usize::MAX);
    // The anchor alone polls several times: it is one long solve.
    assert!(
        whole.anchor_work > 3_000,
        "anchor conflicts {}",
        whole.anchor_work
    );
    // The deadline passes at the anchor's second poll inside its solve.
    let (stopped, polls) = run(2);
    assert!(
        matches!(stopped.status, ShrinkStatus::Stopped(StopReason::TimedOut)),
        "{:?}",
        stopped.status
    );
    assert!(polls <= 3, "{polls} polls");
    assert!(stopped.first.is_empty());
}
