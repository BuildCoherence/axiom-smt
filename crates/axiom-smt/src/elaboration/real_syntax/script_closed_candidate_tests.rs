use std::cell::RefCell;

use super::*;
use crate::query::{CancellationToken, CheckLimits};
use crate::reader::{FormReader, ReadOutcome};

#[derive(Clone, Default)]
struct State {
    entries: usize,
    fallbacks: usize,
    refuse_fallback: bool,
    bypass: bool,
    closed: bool,
    exhausted: bool,
    accepted: bool,
    cancel: Option<CancellationToken>,
}

thread_local! {
    static STATE: RefCell<State> = RefCell::new(State::default());
}

pub(super) fn fallback() -> Option<ScriptCoreAnswer> {
    STATE.with(|state| {
        let mut state = state.borrow_mut();
        state.fallbacks += 1;
        state.refuse_fallback.then(|| ScriptCoreAnswer {
            answer: ScriptAnswer::Unknown("quantified arithmetic incomplete".into()),
            model: None,
            seed: None,
            checked_unsat: false,
        })
    })
}

pub(super) fn entered() {
    let cancel = STATE.with(|state| {
        let mut state = state.borrow_mut();
        state.entries += 1;
        state.cancel.clone()
    });
    if let Some(token) = cancel {
        token.cancel();
    }
}

pub(super) fn screen_bypassed() -> bool {
    STATE.with(|state| state.borrow().bypass)
}

pub(super) fn finished(closed: bool, exhausted: bool, accepted: bool) {
    STATE.with(|state| {
        let mut state = state.borrow_mut();
        state.closed = closed;
        state.exhausted = exhausted;
        state.accepted = accepted;
    });
}

fn with_state<T>(state: State, run: impl FnOnce() -> T) -> T {
    struct Restore(State);
    impl Drop for Restore {
        fn drop(&mut self) {
            STATE.with(|state| *state.borrow_mut() = self.0.clone());
        }
    }
    let _restore = Restore(STATE.with(|slot| slot.replace(state)));
    run()
}

fn control() -> Rc<CheckControl> {
    Rc::new(CheckControl::new(&CheckLimits::default()))
}

fn script(logic: &str, source: &str) -> ArithmeticScript {
    let mut script = ArithmeticScript::new(logic).unwrap();
    keep(&mut script, source);
    script
}

fn keep(script: &mut ArithmeticScript, source: &str) {
    let mut reader = FormReader::new("closed candidate");
    reader.feed(source.as_bytes()).unwrap();
    reader.finish();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        let NodeKind::List(items) = form.kind() else {
            continue;
        };
        let Some(head) = items.iter().next() else {
            continue;
        };
        if matches!(head.kind(), NodeKind::Atom(token) if matches!(token.text(), "assert" | "declare-const" | "declare-fun" | "declare-sort" | "define-fun"))
        {
            script.command(form);
        }
    }
}

const TRUE_BODY: &str = "(assert (forall ((x Real)) (exists ((y Real)) (> y x))))";
const FALSE_BODIES: &[&str] = &[
    "(assert (forall ((x Real)) (> x 0)))",
    "(assert (exists ((x Real)) (forall ((y Real)) (< y x))))",
    "(assert (forall ((x Real)) (exists ((y Real)) (and (> y x) (< y x)))))",
];

#[test]
fn closed_false_bodies_never_acquire_a_sat_receipt() {
    for body in FALSE_BODIES {
        let script = script("LRA", body);
        assert!(script
            .check_closed_quantified(&script.live(), &control(), CLOSED_QUANTIFIED_WORK)
            .is_none());
    }
    let script = script("LRA", FALSE_BODIES[0]);
    assert_eq!(script.check_for_core(control()).answer, ScriptAnswer::Unsat);
}

#[test]
fn a_refused_prepass_has_no_answer_when_the_ordinary_route_is_unavailable() {
    with_state(
        State {
            refuse_fallback: true,
            ..State::default()
        },
        || {
            let script = script("LRA", FALSE_BODIES[0]);
            let result = script.check_for_core(control());
            assert!(matches!(result.answer, ScriptAnswer::Unknown(_)));
            assert!(result.model.is_none());
            assert!(!result.is_checked_unsat());
            assert_eq!(STATE.with(|state| state.borrow().fallbacks), 1);
        },
    );
}

#[test]
fn closed_true_body_is_judged_at_both_callers() {
    with_state(State::default(), || {
        let script = script("LRA", TRUE_BODY);
        let result = script.check_for_core(control());
        assert_eq!(result.answer, ScriptAnswer::Sat);
        assert!(!result.is_checked_unsat());
        assert_eq!(result.model.unwrap().constants().count(), 0);
        STATE.with(|state| {
            let state = state.borrow();
            assert!(state.closed && state.accepted && !state.exhausted);
            assert_eq!(state.fallbacks, 0);
        });
        assert_eq!(STATE.with(|state| state.borrow().entries), 1);
        assert_eq!(script.check_model(control()).0, ScriptAnswer::Sat);
        assert_eq!(STATE.with(|state| state.borrow().entries), 2);
    });
}

#[test]
fn bypassing_the_screen_does_not_admit_a_missing_free_value() {
    with_state(
        State {
            bypass: true,
            ..State::default()
        },
        || {
            let script = script("LRA", "(declare-const a Real)(assert (forall ((y Real)) (=> (> y a) (> y 0))))(assert (< a 0))");
            assert!(script
                .check_closed_quantified(&script.live(), &control(), CLOSED_QUANTIFIED_WORK)
                .is_none());
            STATE.with(|state| {
                let state = state.borrow();
                assert!(state.closed && !state.accepted && !state.exhausted);
            });
            assert_ne!(script.check_for_core(control()).answer, ScriptAnswer::Sat);
        },
    );
}

#[test]
fn large_closed_alternations_keep_checked_answers_after_the_prepass_declines() {
    let name = "x".repeat(CLOSED_QUANTIFIED_SOURCE_BYTES);
    for (outer, inner, expected) in [
        ("forall", "exists", ScriptAnswer::Sat),
        ("exists", "forall", ScriptAnswer::Unsat),
    ] {
        let body = format!("(assert ({outer} (({name} Real)) ({inner} ((y Real)) (> y {name}))))");
        for declarations in ["", "(declare-const unused Real)"] {
            let script = script("LRA", &format!("{declarations}{body}"));
            assert!(script.live().len() > CLOSED_QUANTIFIED_SOURCE_BYTES);
            let result = script.check_for_core(control());
            assert_eq!(result.answer, expected);
            assert_eq!(result.is_checked_unsat(), expected == ScriptAnswer::Unsat);
            assert_eq!(result.model.is_some(), expected == ScriptAnswer::Sat);
            let (answer, model) = script.check_model(control());
            assert_eq!(answer, expected);
            if expected == ScriptAnswer::Sat && !declarations.is_empty() {
                assert!(model
                    .unwrap()
                    .constants()
                    .any(|(name, _, value)| name == "unused" && value == "0.0"));
            }
        }
    }
}

#[test]
fn oversized_closed_sources_fall_back_before_starting_the_prepass() {
    with_state(State::default(), || {
        let script = script("LRA", TRUE_BODY);
        let mut source = script.live();
        source.push_str(&" ".repeat(CLOSED_QUANTIFIED_SOURCE_BYTES - source.len()));
        assert_eq!(
            script
                .check_closed_quantified(&source, &control(), CLOSED_QUANTIFIED_WORK)
                .unwrap()
                .answer,
            ScriptAnswer::Sat
        );
        assert_eq!(STATE.with(|state| state.borrow().entries), 1);
        source.push(' ');
        assert!(script
            .check_closed_quantified(&source, &control(), CLOSED_QUANTIFIED_WORK)
            .is_none());
        assert_eq!(STATE.with(|state| state.borrow().entries), 1);
    });
    with_state(
        State {
            refuse_fallback: true,
            ..State::default()
        },
        || {
            let mut script = script("LRA", TRUE_BODY);
            keep(
                &mut script,
                &"(assert true)".repeat(CLOSED_QUANTIFIED_SOURCE_BYTES / 10),
            );
            assert!(script.live().len() > CLOSED_QUANTIFIED_SOURCE_BYTES);
            assert!(matches!(
                script.check_for_core(control()).answer,
                ScriptAnswer::Unknown(_)
            ));
            assert!(matches!(
                script.check_model(control()).0,
                ScriptAnswer::Unknown(_)
            ));
            STATE.with(|state| {
                let state = state.borrow();
                assert_eq!(state.entries, 0);
                assert_eq!(state.fallbacks, 2);
            });
        },
    );
}

#[test]
fn popping_closed_assertions_rechecks_the_live_source() {
    let mut script = script("LRA", "");
    script.push(1);
    keep(&mut script, TRUE_BODY);
    assert_eq!(script.check_for_core(control()).answer, ScriptAnswer::Sat);
    let first_source = script.live();
    let receipt = super::super::quantified::checker::sat::check(
        &first_source,
        false,
        ScriptModel::from_constants(Vec::new()),
        control(),
    )
    .unwrap();
    assert!(receipt.matches(&first_source));
    script.pop(1).unwrap();
    let popped = script.live();
    assert!(!receipt.matches(&popped));
    keep(&mut script, FALSE_BODIES[0]);
    assert_ne!(script.check_for_core(control()).answer, ScriptAnswer::Sat);
    assert!(!receipt.matches(&script.live()));
    assert!(!receipt.matches(&(first_source + "(assert false)")));
}

#[test]
fn completion_only_defaults_constants_absent_from_the_live_source() {
    with_state(State::default(), || {
        let mut script = script("LRA", "(declare-const a Real)");
        script.push(1);
        keep(&mut script, "(assert (forall ((x Real)) (> (+ x 1) x)))");
        let (answer, model) = script.check_model(control());
        assert_eq!(answer, ScriptAnswer::Sat);
        assert_eq!(
            model
                .unwrap()
                .constants()
                .find(|(name, _, _)| *name == "a")
                .unwrap()
                .2,
            "0.0"
        );
        keep(&mut script, "(assert (> a 5))");
        assert!(script
            .check_closed_quantified(&script.live(), &control(), CLOSED_QUANTIFIED_WORK)
            .is_none());
        let (answer, model) = script.check_model(control());
        if answer == ScriptAnswer::Sat {
            assert_ne!(
                model
                    .unwrap()
                    .constants()
                    .find(|(name, _, _)| *name == "a")
                    .unwrap()
                    .2,
                "0.0"
            );
        }
    });
}

#[test]
fn a_failed_real_parameter_guess_leaves_projection_and_model_completion_available() {
    let mut query = script(
        "LRA",
        "(declare-const a Real)(declare-const unused Bool)\
         (assert (forall ((x Real)) (exists ((y Real)) (and (= y x) (or (< x a) (>= y 2))))))",
    );
    query.push(1);
    keep(&mut query, "(assert (<= a 2))");
    let (answer, model) = query.check_model(control());
    assert_eq!(answer, ScriptAnswer::Sat);
    let model = model.unwrap();
    assert_eq!(model.value("a"), Some("2.0"));
    assert_eq!(model.value("unused"), Some("false"));
    keep(&mut query, "(assert (< a 2))");
    assert_eq!(query.check_for_core(control()).answer, ScriptAnswer::Unsat);
    query.pop(1).unwrap();
    assert_eq!(query.check_model(control()).0, ScriptAnswer::Sat);
}

#[test]
fn excluded_lanes_and_sliced_controls_never_enter_the_prepass() {
    for (logic, body) in [
        ("LIA", "(assert (forall ((x Int)) (= x x)))"),
        ("UFLRA", "(assert (forall ((x Real)) (= x x)))"),
        ("NRA", "(assert (forall ((x Real)) (= (* x x) (* x x))))"),
        ("QF_LRA", "(assert true)"),
    ] {
        with_state(State::default(), || {
            let script = script(logic, body);
            assert!(script
                .check_closed_quantified(&script.live(), &control(), CLOSED_QUANTIFIED_WORK)
                .is_none());
            assert_eq!(STATE.with(|state| state.borrow().entries), 0);
        });
    }
    with_state(State::default(), || {
        let script = script("LRA", TRUE_BODY);
        let parent = Rc::new(CheckControl::new(&CheckLimits::default()).within_work(1));
        assert!(script
            .check_closed_quantified(&script.live(), &parent, CLOSED_QUANTIFIED_WORK)
            .is_none());
        assert_eq!(STATE.with(|state| state.borrow().entries), 0);
        assert!(parent.poll().is_ok());
        assert!(parent.poll().is_err());
    });
}

#[test]
fn local_work_caps_preserve_the_original_fallback() {
    for body in FALSE_BODIES
        .iter()
        .copied()
        .chain(std::iter::once(TRUE_BODY))
    {
        let script = script("LRA", body);
        let (source, declared) =
            script.live_reaching_with(&[], |source, _, declared| (source, declared));
        let base = script.check_quantified(&source, declared, control());
        for cap in
            std::iter::once(0).chain((0..=CLOSED_QUANTIFIED_WORK.ilog2()).map(|shift| 1 << shift))
        {
            let parent = control();
            let result = script.check_closed_quantified(&source, &parent, cap);
            if body != TRUE_BODY {
                assert!(result.is_none(), "cap {cap}");
            }
            let result =
                result.unwrap_or_else(|| script.check_quantified(&source, declared, parent));
            if cap == 0 {
                assert_eq!(format!("{result:?}"), format!("{base:?}"));
            }
            if body != TRUE_BODY {
                assert_ne!(result.answer, ScriptAnswer::Sat);
            }
        }
    }
}

#[test]
fn an_existing_stop_skips_the_prepass_and_fallback() {
    let token = CancellationToken::new();
    token.cancel();
    with_state(State::default(), || {
        let parent = Rc::new(CheckControl::new(&CheckLimits {
            cancellation: Some(token),
            ..CheckLimits::default()
        }));
        let script = script("LRA", TRUE_BODY);
        let result = script.check_for_core(parent);
        assert!(matches!(result.answer, ScriptAnswer::Unknown(_)));
        assert!(result.model.is_none());
        assert!(!result.is_checked_unsat());
        assert_eq!(STATE.with(|state| state.borrow().entries), 0);
        assert_eq!(STATE.with(|state| state.borrow().fallbacks), 0);
    });
}

#[test]
fn cancellation_during_the_prepass_propagates_without_fallback() {
    let token = CancellationToken::new();
    with_state(
        State {
            cancel: Some(token.clone()),
            ..State::default()
        },
        || {
            let parent = Rc::new(CheckControl::new(&CheckLimits {
                cancellation: Some(token),
                ..CheckLimits::default()
            }));
            let script = script("LRA", FALSE_BODIES[0]);
            let result = script.check_for_core(parent.clone());
            assert!(matches!(result.answer, ScriptAnswer::Unknown(_)));
            assert!(parent.poll().is_err());
            assert_eq!(STATE.with(|state| state.borrow().entries), 1);
            assert_eq!(STATE.with(|state| state.borrow().fallbacks), 0);
        },
    );
}

#[test]
fn deadline_during_the_prepass_propagates_without_fallback() {
    with_state(State::default(), || {
        let parent = Rc::new(CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(std::time::Duration::from_secs(1)),
                ..CheckLimits::default()
            },
            || {
                std::time::Duration::from_secs(
                    STATE.with(|state| u64::from(state.borrow().entries > 0)) * 2,
                )
            },
        ));
        let script = script("LRA", FALSE_BODIES[0]);
        let result = script.check_for_core(parent.clone());
        assert!(matches!(result.answer, ScriptAnswer::Unknown(_)));
        assert!(parent.poll().is_err());
        assert_eq!(STATE.with(|state| state.borrow().entries), 1);
        assert_eq!(STATE.with(|state| state.borrow().fallbacks), 0);
    });
}

include!("script_candidate_policy_tests.rs");
