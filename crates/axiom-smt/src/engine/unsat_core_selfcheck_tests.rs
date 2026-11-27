//! Checks for the isolated self-check. Each injected failure is named: a planted bad
//! reduction is caught and the full list returned, a self-check that runs out of budget or is
//! stopped by the caller returns nothing and the outcome says stopped, and a file whose full
//! list also fails the isolated re-solve is unavailable.
use super::super::selfcheck::{
    isolated_answer, reduce, self_check, IsolatedAnswer, SelfCheckOutcome, SelfCheckReason,
};
use super::*;
use crate::check_control::ResourceKind;
use std::cell::Cell;
use std::rc::Rc;
use std::time::Duration;

const ALL_NEEDED: &str = "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)
    (assert (! (and p q) :named first))
    (assert (! (not (or p q)) :named second))(check-sat)";

/// A satisfiable problem: no core can refute it, so the self-check's full list is sat.
const SAT_PROBLEM: &str = "(set-logic QF_UF)(declare-const p Bool)
    (assert (! p :named only))(check-sat)";

/// The shrink unit's non-minimal instance, reused as a larger problem for the stop tests.
const FIXTURE: &str = include_str!("unsat_core_shrink_fixture.smt2");

/// Names out of alphabetical order with unnamed background between them: the reduction keeps a
/// named assertion by its position among the assert forms, so a mapping shifted by one keeps
/// the wrong forms. `zeta` and `mid` refute with the background; so do `alpha` and `beta`.
const ORDERED: &str = "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)
    (declare-const r Bool)(assert (! p :named zeta))(assert (=> p q))
    (assert (! (not r) :named alpha))(assert (! (not q) :named mid))
    (assert (! r :named beta))(check-sat)";

fn ids(snapshot: &QuerySnapshot, names: &[&str]) -> Vec<AssertionId> {
    names
        .iter()
        .map(|name| {
            snapshot
                .assertions()
                .iter()
                .find(|a| a.original_name.as_deref() == Some(*name))
                .unwrap()
                .id
        })
        .collect()
}

#[test]
fn the_reduction_keeps_each_named_assertion_at_its_own_position() {
    let (_session, snapshot, control) = prepared(ORDERED);
    let declarations =
        "(set-logic QF_UF)\n(declare-const p Bool)\n(declare-const q Bool)\n(declare-const r Bool)\n";
    for (core, kept) in [
        (
            ["mid", "zeta"],
            "(assert (! p :named zeta))\n(assert (=> p q))\n(assert (! (not q) :named mid))\n",
        ),
        (
            ["beta", "alpha"],
            "(assert (=> p q))\n(assert (! (not r) :named alpha))\n(assert (! r :named beta))\n",
        ),
    ] {
        let core = ids(&snapshot, &core);
        assert_eq!(
            reduce(ORDERED, &snapshot, &core),
            format!("{declarations}{kept}(check-sat)\n")
        );
        let outcome = self_check(
            ORDERED,
            &snapshot,
            &core,
            &control,
            &mut EngineStats::default(),
        );
        assert_eq!(outcome, SelfCheckOutcome::Verified);
    }
}

/// A control whose fake clock exceeds its timeout once the K-th poll has been read: the first
/// K polls pass, the K+1-th stops the solve.
fn stop_control(k: u64) -> CheckControl {
    let counter = Rc::new(Cell::new(0u64));
    let clock = Rc::clone(&counter);
    CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(Duration::from_secs(1)),
            cancellation: None,
        },
        move || {
            let n = clock.get();
            clock.set(n + 1);
            if n >= k {
                Duration::from_secs(1)
            } else {
                Duration::ZERO
            }
        },
    )
}

#[test]
fn unchecked_unsat_is_unknown_and_checked_answers_preserve_status() {
    let (_session, snapshot, control) = prepared(ALL_NEEDED);
    let (answer, evidence) = solve_checked(&snapshot, &control, &mut EngineStats::default());
    assert!(matches!(answer, EngineAnswer::Unsat(_)));
    assert!(evidence.is_some());
    assert_eq!(isolated_answer(answer, None), IsolatedAnswer::Unknown);

    let (answer, evidence) = solve_checked(&snapshot, &control, &mut EngineStats::default());
    assert!(matches!(answer, EngineAnswer::Unsat(_)));
    assert!(evidence.is_some());
    assert_eq!(isolated_answer(answer, evidence), IsolatedAnswer::Unsat);

    let (_session, snapshot, control) = prepared(SAT_PROBLEM);
    let (answer, evidence) = solve_checked(&snapshot, &control, &mut EngineStats::default());
    assert!(matches!(answer, EngineAnswer::Sat(_)));
    assert_eq!(isolated_answer(answer, evidence), IsolatedAnswer::Sat);

    assert_eq!(
        isolated_answer(EngineAnswer::<()>::Stopped(StopReason::Cancelled), None),
        IsolatedAnswer::Stopped
    );
    assert_eq!(
        isolated_answer(EngineAnswer::<()>::Incomplete, None),
        IsolatedAnswer::Unknown
    );
}

#[test]
fn quantified_bv_isolated_subsets_require_the_ground_constraint() {
    let source = "(set-logic BV)(declare-const c (_ BitVec 4))\
        (assert (! (= c #x0) :named zero))\
        (assert (! (forall ((x (_ BitVec 4))) (=> (= x c) (= x #x1))) :named all))";
    let mut session = Session::new();
    for form in forms(source) {
        super::super::selfcheck::replay_form(&mut session, form).unwrap();
    }
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    assert!(snapshot.is_quantified());
    let control = CheckControl::new(&CheckLimits::default());
    for (names, expected) in [
        (&["zero", "all"][..], IsolatedAnswer::Unsat),
        (&["zero"][..], IsolatedAnswer::Sat),
        (&["all"][..], IsolatedAnswer::Sat),
    ] {
        assert_eq!(
            super::super::selfcheck::resolve_subset(
                source,
                &snapshot,
                &ids(&snapshot, names),
                &control,
                &mut EngineStats::default(),
            ),
            expected,
            "{names:?}"
        );
    }
}

#[test]
fn a_correct_core_is_verified() {
    let (_session, snapshot, control) = prepared(FIXTURE);
    let names = named(&snapshot);
    let mut stats = EngineStats::default();
    let answer = super::super::shrink::shrink(&snapshot, &names, &control, 4, &mut stats);
    let outcome = self_check(
        FIXTURE,
        &snapshot,
        &answer.core,
        &control,
        &mut EngineStats::default(),
    );
    assert!(matches!(outcome, SelfCheckOutcome::Verified));
}

#[test]
fn a_planted_bad_reduction_returns_the_full_list() {
    // A shrinker that drops a needed name: the reduced problem is sat, so the core is rejected
    // and the full live-name list (the original problem) is the name set that still stands.
    let (_session, snapshot, control) = prepared(ALL_NEEDED);
    let names = named(&snapshot);
    let mut bad = names.clone();
    bad.pop(); // drop `second`, a needed name: `first` alone is sat
    let outcome = self_check(
        ALL_NEEDED,
        &snapshot,
        &bad,
        &control,
        &mut EngineStats::default(),
    );
    assert!(matches!(outcome, SelfCheckOutcome::FullListVerified));
}

#[test]
fn a_full_list_that_also_fails_is_unavailable() {
    // A satisfiable original: neither the core nor the full list can be refuted, so the core is
    // unavailable and no names may be returned.
    let (_session, snapshot, control) = prepared(SAT_PROBLEM);
    let names = named(&snapshot);
    let outcome = self_check(
        SAT_PROBLEM,
        &snapshot,
        &names,
        &control,
        &mut EngineStats::default(),
    );
    assert!(
        matches!(outcome, SelfCheckOutcome::Unavailable(SelfCheckReason::Sat)),
        "expected the full list to be sat, got {outcome:?}"
    );
}

#[test]
fn a_self_check_that_runs_out_of_budget_is_unavailable() {
    // An exhausted conflict budget stops the isolated re-solve at once: nothing is refuted, so
    // the core is unavailable and the outcome says stopped.
    let (_session, snapshot, control) = prepared(ALL_NEEDED);
    let names = named(&snapshot);
    let _ = control.exhaust(ResourceKind::Conflicts);
    let outcome = self_check(
        ALL_NEEDED,
        &snapshot,
        &names,
        &control,
        &mut EngineStats::default(),
    );
    assert!(
        matches!(
            outcome,
            SelfCheckOutcome::Unavailable(SelfCheckReason::Stopped)
        ),
        "expected a stopped self-check, got {outcome:?}"
    );
}

/// Run the self-check on a core that drops a needed name (so the core re-solve is sat and the
/// full list is reached), stopped after K polls, and assert the outcome is stopped with no
/// names. The K values land in the core solve, between the two solves, and in the full solve.
fn stopped_outcome(k: u64) -> SelfCheckOutcome {
    let (_session, snapshot, _) = prepared(FIXTURE);
    let control = stop_control(k);
    let names = named(&snapshot);
    let mut bad = names.clone();
    bad.pop(); // drop the last needed name so the full-list solve is reached
    self_check(
        FIXTURE,
        &snapshot,
        &bad,
        &control,
        &mut EngineStats::default(),
    )
}

#[test]
fn a_caller_stop_at_the_first_poll_returns_nothing() {
    let outcome = stopped_outcome(0);
    assert!(
        matches!(
            outcome,
            SelfCheckOutcome::Unavailable(SelfCheckReason::Stopped)
        ),
        "expected a stopped self-check, got {outcome:?}"
    );
}

#[test]
fn a_caller_stop_at_a_middle_poll_returns_nothing() {
    let outcome = stopped_outcome(4);
    assert!(
        matches!(
            outcome,
            SelfCheckOutcome::Unavailable(SelfCheckReason::Stopped)
        ),
        "expected a stopped self-check, got {outcome:?}"
    );
}

#[test]
fn a_caller_stop_at_the_last_poll_returns_nothing() {
    // A stop that only lands once the full-list solve is running: still nothing is returned,
    // only the stopped outcome.
    let outcome = stopped_outcome(40);
    assert!(
        matches!(
            outcome,
            SelfCheckOutcome::Unavailable(SelfCheckReason::Stopped)
        ),
        "expected a stopped self-check, got {outcome:?}"
    );
}
