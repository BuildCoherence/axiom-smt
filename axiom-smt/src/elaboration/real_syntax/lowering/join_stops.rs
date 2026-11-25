//! The caller's stop control through every phase of one decision: a stop at
//! any poll is the one `Stopped` outcome, with the phase it stopped in and
//! the control's reason, and nothing partial; a control that never stops
//! reaches the decision.

use std::cell::Cell;
use std::io::Cursor;
use std::rc::Rc;
use std::time::Duration;

use crate::check_control::{CheckControl, StopReason};
use crate::query::CheckLimits;

use super::{decide, decide_within, Route, NODE_BUDGET};
use crate::elaboration::real_syntax::lowering::pipe::{
    lower_prepared, prepare, read, run, PipeFailure,
};
use crate::elaboration::real_syntax::lowering::{Breakage, Failure};
use crate::elaboration::real_syntax::RealSyntaxSort;
use crate::engine::hash::FxHashMap;
use crate::engine::theory::lra::join::{join, Decision, Phase};

/// Satisfiable with a Boolean constant, a real equality and a search that
/// meets arithmetic conflicts: every phase polls.
const SAT_SCRIPT: &str = "(set-logic QF_LRA)(declare-const x Real)(declare-const y Real)\
    (declare-const p Bool)(declare-const q Bool)\
    (assert (or p (> x y)))(assert (=> p (< x 0)))(assert (=> q (> x 5)))\
    (assert (or q (= y 3)))(assert (>= y 1))(assert (or (not p) (not q) (< y x)))\
    (check-sat)";

/// Pigeonhole: `holes + 1` pigeons over Boolean constants only; one real
/// atom stands apart. The refutation is a pure Boolean search: no
/// arithmetic conflict.
fn pigeonhole_script(holes: usize) -> String {
    let pigeons = holes + 1;
    let mut script = String::from("(set-logic QF_LRA)(declare-const x Real)(assert (> x 0))");
    for pigeon in 0..pigeons {
        let mut clause = String::from("(assert (or");
        for hole in 0..holes {
            script.push_str(&format!("(declare-const p{pigeon}_{hole} Bool)"));
            clause.push_str(&format!(" p{pigeon}_{hole}"));
        }
        script.push_str(&clause);
        script.push_str("))");
    }
    for hole in 0..holes {
        for first in 0..pigeons {
            for second in first + 1..pigeons {
                script.push_str(&format!(
                    "(assert (not (and p{first}_{hole} p{second}_{hole})))"
                ));
            }
        }
    }
    script.push_str("(check-sat)");
    script
}

/// A control whose clock times out from its `stop_at`-th poll (1-based) on,
/// and the count of polls it has answered.
fn control_stopping_at(stop_at: u64) -> (Rc<CheckControl>, Rc<Cell<u64>>) {
    let polls = Rc::new(Cell::new(0u64));
    let counter = polls.clone();
    let control = CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(Duration::from_secs(1)),
            ..CheckLimits::default()
        },
        move || {
            counter.set(counter.get() + 1);
            if counter.get() >= stop_at {
                Duration::from_secs(2)
            } else {
                Duration::ZERO
            }
        },
    );
    (Rc::new(control), polls)
}

fn decide_with(script: &str, control: Rc<CheckControl>) -> Decision {
    decide(&mut Cursor::new(script.as_bytes()), control, usize::MAX)
}

/// The phase of the stop at every poll of an unstopped run, in poll order;
/// the run past its last poll is the unstopped decision.
fn sweep(script: &str) -> (Vec<Phase>, Decision) {
    let (control, polls) = control_stopping_at(u64::MAX);
    let unstopped = decide_with(script, control);
    let total = polls.get();
    let mut phases = Vec::new();
    for stop_at in 1..=total {
        let (control, _) = control_stopping_at(stop_at);
        match decide_with(script, control) {
            Decision::Stopped(phase, StopReason::TimedOut) => phases.push(phase),
            other => panic!("a stop at poll {stop_at} of {total} answered {other:?}"),
        }
    }
    let (control, _) = control_stopping_at(total + 1);
    let past = decide_with(script, control);
    assert_eq!(format!("{past:?}"), format!("{unstopped:?}"));
    (phases, unstopped)
}

/// The phase a stop at the given poll stopped in.
fn phase_at(script: &str, stop_at: u64) -> Phase {
    let (control, _) = control_stopping_at(stop_at);
    match decide_with(script, control) {
        Decision::Stopped(phase, StopReason::TimedOut) => phase,
        other => panic!("a stop at poll {stop_at} answered {other:?}"),
    }
}

/// The first and the last poll of a phase: the phases follow the poll
/// order (the full sweep checks it), so each bound is a binary search.
fn phase_polls(script: &str, phase: Phase) -> (u64, u64) {
    let (control, polls) = control_stopping_at(u64::MAX);
    decide_with(script, control);
    let total = polls.get();
    // The first poll whose phase is at least `bound`, or `total + 1`.
    let first_from = |bound: Phase| {
        let (mut low, mut high) = (1, total + 1);
        while low < high {
            let middle = low + (high - low) / 2;
            if phase_at(script, middle) >= bound {
                high = middle;
            } else {
                low = middle + 1;
            }
        }
        low
    };
    let first = first_from(phase);
    let last = match phase {
        Phase::Evaluation => total,
        _ => first_from(PHASES[PHASES.iter().position(|&at| at == phase).unwrap() + 1]) - 1,
    };
    assert!(first <= last, "{phase:?} never polls");
    (first, last)
}

const PHASES: [Phase; 6] = [
    Phase::Reader,
    Phase::Lowering,
    Phase::Setup,
    Phase::Solve,
    Phase::Model,
    Phase::Evaluation,
];

/// The given phase stops at its first, a middle and its last poll, each the
/// one `Stopped` outcome; returns how many polls the phase holds.
fn assert_phase_stops(script: &str, phase: Phase) -> u64 {
    let (first, last) = phase_polls(script, phase);
    for stop_at in [first, first + (last - first) / 2, last] {
        let (control, _) = control_stopping_at(stop_at);
        match decide_with(script, control) {
            Decision::Stopped(stopped, StopReason::TimedOut) => assert_eq!(stopped, phase),
            other => panic!("{phase:?} at poll {stop_at}: {other:?}"),
        }
    }
    last - first + 1
}

#[test]
fn every_poll_stops_and_the_unstopped_run_is_checked_sat() {
    let (phases, unstopped) = sweep(SAT_SCRIPT);
    assert!(matches!(unstopped, Decision::CheckedSat), "{unstopped:?}");
    assert!(
        phases.windows(2).all(|pair| pair[0] <= pair[1]),
        "{phases:?}"
    );
    for phase in PHASES {
        assert!(phases.contains(&phase), "{phase:?} never polls: {phases:?}");
    }
}

#[test]
fn a_stop_in_the_reader_is_stopped_in_the_reader() {
    assert_phase_stops(SAT_SCRIPT, Phase::Reader);
}

#[test]
fn a_stop_in_the_lowering_is_stopped_in_the_lowering() {
    assert_phase_stops(SAT_SCRIPT, Phase::Lowering);
}

#[test]
fn a_stop_in_the_setup_is_stopped_in_the_setup() {
    assert_phase_stops(SAT_SCRIPT, Phase::Setup);
}

#[test]
fn a_stop_in_the_search_is_stopped_in_the_search() {
    assert_phase_stops(SAT_SCRIPT, Phase::Solve);
}

#[test]
fn a_stop_in_the_model_is_stopped_in_the_model() {
    assert_phase_stops(SAT_SCRIPT, Phase::Model);
}

#[test]
fn a_stop_in_the_evaluation_is_stopped_in_the_evaluation() {
    assert_phase_stops(SAT_SCRIPT, Phase::Evaluation);
}

/// The caller's control reaches the SAT search's own stop closure: a pure
/// Boolean refutation, with no arithmetic conflict to poll, stops at the
/// first, a middle and the last poll of its search, and its search polls
/// the control through its thousands of conflicts, not only through the
/// arithmetic checks.
#[cfg(feature = "certify")]
#[test]
fn the_callers_control_stops_a_pure_boolean_search() {
    let script = pigeonhole_script(8);
    let (control, _) = control_stopping_at(u64::MAX);
    assert!(matches!(
        decide_with(&script, control),
        Decision::CheckedUnsat
    ));
    let polls = assert_phase_stops(&script, Phase::Solve);
    assert!(polls >= 5, "the search polled {polls} times");
}

/// A stop the arithmetic check reads is the caller's stop even when the
/// Boolean refutation needs no further arithmetic: three holes refute in
/// fewer conflicts than the search polls at, so the arithmetic check holds
/// the search's last polls.
#[test]
fn a_stop_the_boolean_refutation_outruns_is_still_stopped() {
    assert_phase_stops(&pigeonhole_script(3), Phase::Solve);
}

/// The polls the join alone answers on a script under a control that stops
/// from its `stop_at`-th poll on, and whether the join stopped.
fn join_polls(script: &str, stop_at: u64) -> (u64, bool) {
    let unstopped = CheckControl::new(&CheckLimits::default());
    let parsed = read(&mut Cursor::new(script.as_bytes()), &unstopped).unwrap();
    let (_, mut arena, lowered, frozen) =
        run(&parsed, &unstopped, NODE_BUDGET, Breakage::Faithful).unwrap();
    let indices: FxHashMap<_, _> = lowered
        .variables
        .iter()
        .filter(|variable| variable.sort == RealSyntaxSort::Real)
        .map(|variable| variable.node)
        .zip(0..)
        .collect();
    let (control, polls) = control_stopping_at(stop_at);
    let stopped = match join(&mut arena, &lowered.roots, &indices, &frozen, &control) {
        Ok(joined) => {
            assert!(joined.is_ok(), "{:?}", joined.err());
            false
        }
        Err(reason) => {
            assert_eq!(reason, StopReason::TimedOut);
            true
        }
    };
    (polls.get(), stopped)
}

/// The join's graph walk polls every 256 nodes: a disjunction of 600
/// Boolean constants is 1,202 steps of the walk, past four poll points the
/// same join without the disjunction never reaches. That join's polls are
/// the counted prefix; a stop at each poll past it stops the join at that
/// poll.
#[test]
fn the_join_graph_walk_polls_every_256_nodes() {
    let declarations: String = (0..600)
        .map(|index| format!("(declare-const p{index} Bool)"))
        .collect();
    let prefix = format!("(set-logic QF_LRA)(declare-const x Real)(assert (> x 0)){declarations}");
    let disjunction: String = (0..600).map(|index| format!(" p{index}")).collect();
    let wide = format!("{prefix}(assert (or{disjunction}))(check-sat)");
    let (before, _) = join_polls(&format!("{prefix}(check-sat)"), u64::MAX);
    let (total, stopped) = join_polls(&wide, u64::MAX);
    assert!(!stopped);
    assert!(
        total - before >= 1_202 / 256,
        "{} polls past the prefix",
        total - before
    );
    for stop_at in before + 1..=total {
        assert_eq!(join_polls(&wide, stop_at), (stop_at, true));
    }
}

/// A definition applied to four distinct arguments: the preparation holds
/// its body once, the lowering once per application.
const EXPANDING_SCRIPT: &str = "(set-logic QF_LRA)(declare-const a Real)(declare-const b Real)\
    (declare-const c Real)(declare-const d Real)\
    (define-fun f ((v Real)) Bool (and (> v 0) (< (+ v 1) 10) (> (* 2 v) (- v 3))))\
    (assert (f a))(assert (f b))(assert (f c))(assert (f d))(check-sat)";

/// A node budget is `Incomplete`, never a refusal, in both phases that
/// count nodes: below the preparation's need it ends in the reader's
/// preparation; at that need, which the lowering's expansion exceeds, it
/// ends in the lowering.
#[test]
fn a_node_budget_is_incomplete_in_the_preparation_and_the_lowering() {
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    let parsed = read(&mut Cursor::new(EXPANDING_SCRIPT.as_bytes()), &control).unwrap();
    let fits = (1..NODE_BUDGET)
        .find(|&budget| prepare(&parsed, &control, budget).is_ok())
        .unwrap();
    assert!(matches!(
        prepare(&parsed, &control, fits - 1),
        Err(PipeFailure::Incomplete { .. })
    ));
    let prepared = prepare(&parsed, &control, fits).unwrap();
    assert!(matches!(
        lower_prepared(&parsed, &prepared, &control, fits, Breakage::Faithful),
        Err(PipeFailure::Lowering(Failure::Incomplete { .. }))
    ));
    for budget in [fits - 1, fits] {
        let decision = decide_within(
            &mut Cursor::new(EXPANDING_SCRIPT.as_bytes()),
            control.clone(),
            usize::MAX,
            Route::BUILD,
            budget,
        );
        assert!(
            matches!(&decision, Decision::Incomplete(reason) if reason.starts_with("node budget")),
            "budget {budget}: {decision:?}"
        );
    }
}

fn wide_distinct_script() -> String {
    let declarations: String = (0..40)
        .map(|i| format!("(declare-const x{i} Real)"))
        .collect();
    let names: Vec<_> = (0..40).map(|i| format!("x{i}")).collect();
    format!(
        "(set-logic QF_LRA){declarations}(assert (distinct {}))(check-sat)",
        names.join(" ")
    )
}

#[test]
fn distinct_expansion_budget_is_incomplete_at_the_decision_on_both_routes() {
    let script = wide_distinct_script();
    for route in [Route::Certified, Route::Uncertified] {
        let decision = decide_within(
            &mut script.as_bytes(),
            Rc::new(CheckControl::new(&CheckLimits::default())),
            usize::MAX,
            route,
            100,
        );
        assert!(
            matches!(&decision, Decision::Incomplete(reason) if reason.starts_with("node budget")),
            "{route:?}: {decision:?}"
        );
    }
}

#[test]
fn distinct_expansion_stops_in_the_lowering_phase() {
    assert_phase_stops(&wide_distinct_script(), Phase::Lowering);
}
