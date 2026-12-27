//! The arithmetic script driver as a script route drives it: `set-logic` opens it, declarations,
//! definitions and assertions are kept, each `check-sat` decides the script read so far.

use std::io::Write;
use std::rc::Rc;
use std::time::{Duration, Instant};

use super::{
    integer_answer, real_answer, with_model, ArithmeticScript, ScriptAnswer, ScriptCoreAnswer,
};
use crate::certify::real_eval::{RealEvalValue, RealModel, RealSort, RealSymbol};
use crate::check_control::CheckControl;
use crate::elaboration::real_syntax::int_lowering::Outcome;
use crate::engine::theory::lra::join::Decision;
use crate::query::CheckLimits;
use crate::reader::{FormReader, NodeKind, ReadOutcome};

/// The commands a script route hands to its driver.
const DRIVEN: &[&str] = &["declare-const", "declare-fun", "define-fun", "assert"];

/// The answer of every `check-sat` of `source`, each under `seconds`; `None` when `set-logic`
/// names a logic the family does not answer.
fn answers(source: &str, seconds: u64) -> Option<Vec<ScriptAnswer>> {
    let mut reader = FormReader::new("script");
    reader.feed(source.as_bytes()).unwrap();
    reader.finish();
    let mut script = None;
    let mut answers = Vec::new();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        let NodeKind::List(items) = form.kind() else {
            continue;
        };
        let atom = |index: usize| match items.iter().nth(index).map(|item| item.kind()) {
            Some(NodeKind::Atom(token)) => Some(token.text().to_owned()),
            _ => None,
        };
        let Some(head) = atom(0) else {
            continue;
        };
        if head == "set-logic" {
            script = Some(ArithmeticScript::new(&atom(1).unwrap_or_default())?);
        } else if DRIVEN.contains(&head.as_str()) {
            script.as_mut().unwrap().command(form);
        } else if head == "check-sat" {
            let control = Rc::new(CheckControl::new(&CheckLimits {
                timeout: Some(Duration::from_secs(seconds)),
                ..CheckLimits::default()
            }));
            answers.push(script.as_ref().unwrap().check(control));
        }
    }
    Some(answers)
}

fn one(source: &str) -> ScriptAnswer {
    let answers = answers(source, 10).unwrap();
    assert_eq!(answers.len(), 1, "{answers:?}");
    answers[0].clone()
}

#[test]
fn quantified_polynomial_subproblems_preserve_the_nonlinear_logic() {
    for (logic, sort) in [("NIA", "Int"), ("NRA", "Real")] {
        for (relation, expected) in [("=", ScriptAnswer::Sat), ("distinct", ScriptAnswer::Unsat)] {
            let source = format!("(set-logic {logic})(assert (forall ((x {sort})) ({relation} (* x (+ x 1)) (+ (* x x) x))))(check-sat)");
            assert_eq!(one(&source), expected, "{source}");
        }
    }
}

#[test]
fn quantified_polynomial_instances_reuse_symbolic_ground_terms() {
    for (logic, sort) in [("NIA", "Int"), ("NRA", "Real")] {
        let source = format!("(set-logic {logic})(declare-const a {sort})(declare-const b {sort})(assert (forall ((x {sort})) (> (* (- x a) (- x a)) 0)))(assert (<= (* (- b a) (- b a)) 0))(check-sat)");
        assert_eq!(one(&source), ScriptAnswer::Unsat, "{source}");
    }
}

#[test]
fn quantified_constant_division_uses_checked_integer_elimination() {
    for (body, expected) in [
        ("(assert (forall ((x Int)) (and (<= 0 (mod x (- 5))) (< (mod x (- 5)) 5))))", ScriptAnswer::Sat),
        ("(assert (exists ((x Int)) (and (= x (- 13)) (= (div x (- 5)) 2))))", ScriptAnswer::Unsat),
        ("(declare-const c Int)(assert (= c 7))(assert (forall ((x Int)) (exists ((y Int)) (= y (+ x c)))))", ScriptAnswer::Sat),
    ] {
        assert_eq!(one(&format!("(set-logic NIA){body}(check-sat)")), expected);
    }
}

#[test]
fn quantified_real_range_needs_nonzero_factors_and_one_occurrence() {
    let check = |body: &str| {
        one(&format!(
            "(set-logic NRA)(declare-const a Real)
        (declare-const b Real)(declare-const c Real)
        (assert (not (exists ((x Real)) {body})))(check-sat)"
        ))
    };
    assert_eq!(
        check("(=> (and (> a 0) (< b 0)) (<= c (- a (* b (* x a)))))"),
        ScriptAnswer::Unsat
    );
    for body in [
        "(=> (>= a 0) (> (* a x) c))",
        "(and (> (* x a) b) (< (* x a) b))",
        "(> (* a (- x x)) c)",
        "(= (* x x) c)",
        "(=> (= (* 0 x) 0) (> a 0))",
        "(< a (* x b) a)",
    ] {
        assert_ne!(check(body), ScriptAnswer::Unsat, "{body}");
    }
}

#[test]
fn quantified_real_elimination_preserves_alternating_interval_endpoints() {
    assert_eq!(one("(set-logic LRA)(assert (forall ((x Real)) (exists ((y Real)) (and (> y x) (< y (+ x 1))))))(check-sat)"), ScriptAnswer::Sat);
    assert_eq!(
        one("(set-logic LRA)(assert (exists ((y Real)) (forall ((x Real)) (> y x))))(check-sat)"),
        ScriptAnswer::Unsat
    );
}

#[test]
fn boolean_parameters_survive_integer_counterexamples_and_rechecking() {
    let mut script = ArithmeticScript::new("LIA").unwrap();
    keep_commands(
        &mut script,
        "(declare-const p Bool)
        (assert (forall ((x Int) (y Int) (b Bool))
            (=> (and b (< x y)) (ite p (<= (+ x 1) y) (= x y)))))",
    );
    let control = || Rc::new(CheckControl::new(&CheckLimits::default()));
    let (answer, model) = script.check_model(control());
    assert_eq!(answer, ScriptAnswer::Sat);
    assert_eq!(model.unwrap().value("p"), Some("true"));
    keep_commands(&mut script, "(assert (not p))");
    assert_eq!(script.check_model(control()).0, ScriptAnswer::Unsat);
}

#[test]
fn eliminated_quantified_models_complete_unused_live_declarations() {
    let mut script = ArithmeticScript::new("NIA").unwrap();
    keep_commands(&mut script, "(declare-const unused Int)(declare-const flag Bool)(assert (forall ((x Int)) (= (mod x 1) 0)))");
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    let (answer, model) = script.check_model(control);
    assert_eq!(answer, ScriptAnswer::Sat);
    let model = model.unwrap();
    assert_eq!(model.value("unused"), Some("0"));
    assert_eq!(model.value("flag"), Some("false"));
}

#[test]
fn only_owned_quantifier_free_integer_status_scripts_enable_rewriting() {
    for logic in [
        "QF_LIA", "QF_IDL", "LIA", "QF_LRA", "QF_NIA", "UFLIA", "UFIDL",
    ] {
        let nested = ArithmeticScript::new(logic).unwrap();
        assert!(!nested.integer_rewrite_disabled(), "{logic}");

        let session = Rc::new(super::int_lowering::RewriteSession::new());
        let owned = ArithmeticScript::new_status(logic, Some(session.clone())).unwrap();
        assert!(!owned.integer_rewrite_disabled(), "{logic}");
        session.disable();
        assert_eq!(
            owned.integer_rewrite_disabled(),
            matches!(logic, "QF_LIA" | "QF_IDL"),
            "{logic}"
        );
    }
}

fn keep_commands(script: &mut ArithmeticScript, source: &str) {
    let mut reader = FormReader::new("kept-commands");
    reader.feed(source.as_bytes()).unwrap();
    reader.finish();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        script.command(form);
    }
}

fn keep_validated_commands(
    script: &mut ArithmeticScript,
    source: &str,
    control: &CheckControl,
) -> Result<(), String> {
    let mut reader = FormReader::new("validated-commands");
    reader.feed(source.as_bytes()).unwrap();
    reader.finish();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        script.validate_command(form, control)?;
        script.command(form);
    }
    Ok(())
}

#[test]
fn popped_unlabeled_assertion_cannot_refute_the_live_assertions() {
    let mut script = ArithmeticScript::new("QF_LIA").unwrap();
    let control = CheckControl::new(&CheckLimits::default());
    keep_validated_commands(
        &mut script,
        "(declare-const x Int)(assert (= x 0))",
        &control,
    )
    .unwrap();
    script.push(1);
    keep_validated_commands(&mut script, "(assert (= x 1))", &control).unwrap();
    script.pop(1).unwrap();
    keep_validated_commands(&mut script, "(assert (>= x 0))", &control).unwrap();
    assert_eq!(
        script.check(Rc::new(CheckControl::new(&CheckLimits::default()))),
        ScriptAnswer::Sat
    );
}

#[test]
fn retained_pop_followed_by_binding_pop_drops_the_binding() {
    let mut script = ArithmeticScript::new("QF_LIA").unwrap();
    let control = CheckControl::new(&CheckLimits::default());
    keep_validated_commands(&mut script, "(declare-const x Int)", &control).unwrap();
    script.push(1);
    keep_validated_commands(&mut script, "(declare-const y Int)", &control).unwrap();
    script.push(1);
    keep_validated_commands(&mut script, "(assert (> y 0))", &control).unwrap();
    script.pop(1).unwrap();
    script.pop(1).unwrap();
    assert!(keep_validated_commands(&mut script, "(assert (> y 1))", &control).is_err());
    keep_validated_commands(&mut script, "(declare-const y Bool)(assert y)", &control).unwrap();
    assert_eq!(
        script.check(Rc::new(CheckControl::new(&CheckLimits::default()))),
        ScriptAnswer::Sat
    );
}

#[test]
fn popped_boolean_binding_can_be_redeclared_as_an_integer() {
    let mut script = ArithmeticScript::new("QF_LIA").unwrap();
    let control = CheckControl::new(&CheckLimits::default());
    script.push(1);
    keep_validated_commands(&mut script, "(declare-const y Bool)(assert y)", &control).unwrap();
    script.pop(1).unwrap();
    keep_validated_commands(
        &mut script,
        "(declare-const y Int)(assert (> y 0))",
        &control,
    )
    .unwrap();
    assert_eq!(
        script.check(Rc::new(CheckControl::new(&CheckLimits::default()))),
        ScriptAnswer::Sat
    );
}

#[test]
fn assertion_pops_validate_the_next_command_without_replaying_the_prefix() {
    for popped in [0, 1, 2] {
        let mut script = ArithmeticScript::new("QF_LIA").unwrap();
        let control = CheckControl::new(&CheckLimits::default());
        keep_validated_commands(&mut script, "(declare-const x Int)", &control).unwrap();
        for _ in 0..128 {
            keep_validated_commands(&mut script, "(assert (>= x 0))", &control).unwrap();
        }
        for _ in 0..2 {
            script.push(1);
            keep_validated_commands(&mut script, "(assert (<= x 1))", &control).unwrap();
        }
        script.pop(popped).unwrap();
        let polls = std::cell::Cell::new(0);
        let bounded = CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::from_millis(64)),
                ..CheckLimits::default()
            },
            move || {
                polls.set(polls.get() + 1);
                Duration::from_millis(polls.get())
            },
        );
        keep_validated_commands(&mut script, "(assert (= x 0))", &bounded).unwrap();
        assert_eq!(
            script.check(Rc::new(CheckControl::new(&CheckLimits::default()))),
            ScriptAnswer::Sat,
            "pop {popped}"
        );
    }
}

#[test]
fn popping_symbol_bindings_allows_a_new_binding_with_another_sort() {
    for local in [
        "(declare-const local Int)",
        "(define-fun local () Int (+ x 1))",
        "(assert (! (> x 0) :named local))",
        "(assert (! (> x 0) :named |local|))",
    ] {
        let mut script = ArithmeticScript::new("QF_LIA").unwrap();
        let control = CheckControl::new(&CheckLimits::default());
        keep_validated_commands(&mut script, "(declare-const x Int)", &control).unwrap();
        script.push(1);
        keep_validated_commands(&mut script, local, &control).unwrap();
        script.pop(1).unwrap();
        keep_validated_commands(
            &mut script,
            "(declare-const local Bool)(assert local)",
            &control,
        )
        .unwrap();
        assert_eq!(
            script.check(Rc::new(CheckControl::new(&CheckLimits::default()))),
            ScriptAnswer::Sat,
            "{local}"
        );
    }
}

#[test]
fn popped_bindings_with_reserved_names_do_not_survive_validation() {
    let mut script = ArithmeticScript::new("QF_LIA").unwrap();
    let control = CheckControl::new(&CheckLimits::default());
    keep_validated_commands(
        &mut script,
        "(declare-const x Int)(assert (= x 0))",
        &control,
    )
    .unwrap();
    for sort in ["Int", "Bool"] {
        script.push(1);
        keep_validated_commands(
            &mut script,
            &format!("(declare-const check-sat {sort})"),
            &control,
        )
        .unwrap();
        script.pop(1).unwrap();
    }
    assert_eq!(
        script.check(Rc::new(CheckControl::new(&CheckLimits::default()))),
        ScriptAnswer::Sat
    );
}

#[test]
fn assertion_pop_replays_surviving_commands_the_validator_has_not_read() {
    let mut script = ArithmeticScript::new("QF_LIA").unwrap();
    let control = CheckControl::new(&CheckLimits::default());
    keep_validated_commands(&mut script, "(declare-const x Int)", &control).unwrap();
    keep_commands(&mut script, "(declare-const y Bool)");
    script.push(1);
    keep_commands(&mut script, "(assert (= x 0))");
    script.pop(1).unwrap();
    keep_validated_commands(&mut script, "(assert y)", &control).unwrap();
    assert_eq!(
        script.check(Rc::new(CheckControl::new(&CheckLimits::default()))),
        ScriptAnswer::Sat
    );
}

#[test]
fn assertion_pop_without_a_validator_rebuilds_the_live_bindings() {
    let mut script = ArithmeticScript::new("QF_LIA").unwrap();
    keep_commands(&mut script, "(declare-const x Int)(assert (= x 0))");
    script.push(1);
    keep_commands(&mut script, "(assert false)");
    script.pop(1).unwrap();
    let control = CheckControl::new(&CheckLimits::default());
    keep_validated_commands(&mut script, "(assert (= x 1))", &control).unwrap();
    assert_eq!(
        script.check(Rc::new(CheckControl::new(&CheckLimits::default()))),
        ScriptAnswer::Unsat
    );
}

#[test]
fn pop_does_not_commit_a_provisionally_validated_symbol() {
    for provisional in [
        "(declare-const local Int)",
        "(assert (! true :named local))",
    ] {
        let mut script = ArithmeticScript::new("QF_LIA").unwrap();
        let control = CheckControl::new(&CheckLimits::default());
        let mut reader = FormReader::new("provisional-command");
        reader.feed(provisional.as_bytes()).unwrap();
        reader.finish();
        let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
            panic!("one command");
        };
        script.validate_command(form, &control).unwrap();
        script.push(1);
        script.pop(1).unwrap();
        keep_validated_commands(
            &mut script,
            "(declare-const local Bool)(assert local)",
            &control,
        )
        .unwrap();
        assert_eq!(
            script.check(Rc::new(CheckControl::new(&CheckLimits::default()))),
            ScriptAnswer::Sat,
            "{provisional}"
        );
    }
}

#[test]
fn quantified_real_zero_and_variable_divisors_decline_without_a_model() {
    for source in [
        "(assert (forall ((x Real)) (= (/ x 0.0) (/ x 0.0))))",
        "(declare-const c Real)(assert (= c 0.0))(assert (forall ((x Real)) (= (/ x c) (/ x 0.0))))",
        "(declare-const c Real)(assert (= c 1.0))(assert (forall ((x Real)) (= (/ x c) x)))",
    ] {
        let mut script = ArithmeticScript::new("LRA").unwrap();
        keep_commands(&mut script, source);
        let (answer, model) = script.check_model(Rc::new(CheckControl::new(&CheckLimits::default())));
        assert!(matches!(answer, ScriptAnswer::Unknown(_)), "{source}: {answer:?}");
        assert!(model.is_none(), "{source}: {model:?}");
    }
}

fn current_ite_hint(script: &ArithmeticScript) -> bool {
    let ordinary = script.live();
    let (hinted, present) =
        script.live_reaching_with(&[], |source, names, _| (source, names.contains("ite")));
    assert_eq!(hinted, ordinary);
    present
}

#[test]
fn existing_live_name_index_covers_ite_spellings_and_definition_closure() {
    for (body, expected) in [
        ("(assert (= x 1))", false),
        ("(define-fun unused () Int (ite b 1 2))(assert true)", false),
        ("(assert (= (ite b 1 2) 1))", true),
        ("(assert (= (|ite| b 1 2) 1))", true),
        ("(assert (= ((as ite Int) b 1 2) 1))", true),
        ("(assert (let ((v (ite b 1 2))) (= v 1)))", true),
        (
            "(define-fun first ((n Int)) Int (ite b n 2))\
             (define-fun second () Int (first 1))(assert (= second 1))",
            true,
        ),
        ("(declare-fun |ite| () Int)(assert (= |ite| 1))", true),
    ] {
        let script = scoped(&format!(
            "(declare-fun b () Bool)(declare-fun x () Int){body}"
        ));
        assert_eq!(current_ite_hint(&script), expected, "{body}");
        assert_eq!(current_ite_hint(&script), expected, "{body}");
    }
}

#[test]
fn ite_hint_tracks_live_levels_redeclaration_and_promoted_definitions() {
    let mut script = scoped("(declare-fun b () Bool)(assert true)");
    assert!(!current_ite_hint(&script));
    script.push(1);
    keep_commands(
        &mut script,
        "(define-fun value () Int (ite b 1 2))(assert (= value 1))",
    );
    assert!(current_ite_hint(&script));
    script.pop(1).unwrap();
    assert!(!current_ite_hint(&script));
    script.push(1);
    keep_commands(
        &mut script,
        "(define-fun value () Int 1)(assert (= value 1))",
    );
    assert!(!current_ite_hint(&script));
    script.pop(1).unwrap();
    script.push(1);
    keep_commands(&mut script, "(define-fun value () Int (ite b 1 2))");
    script.promote_last_declaration();
    script.pop(1).unwrap();
    assert!(!current_ite_hint(&script));
    keep_commands(&mut script, "(assert (= value 1))");
    assert!(current_ite_hint(&script));
}

#[test]
fn absent_ite_hint_retains_session_latch_for_later_checks() {
    let session = Rc::new(super::int_lowering::RewriteSession::new());
    let mut script = ArithmeticScript::new_status("QF_LIA", Some(session.clone())).unwrap();
    keep_commands(&mut script, "(declare-fun b () Bool)(assert true)");
    assert!(!current_ite_hint(&script));
    assert_eq!(
        script.check(Rc::new(CheckControl::new(&CheckLimits::default()))),
        ScriptAnswer::Sat
    );
    assert!(!session.disabled());
    assert!(Rc::ptr_eq(
        script.rewrite_session.as_ref().unwrap(),
        &session
    ));
    script.push(1);
    keep_commands(&mut script, "(assert (= (ite b 1 2) 1))");
    assert!(current_ite_hint(&script));
    assert_eq!(
        script.check(Rc::new(CheckControl::new(&CheckLimits::default()))),
        ScriptAnswer::Sat
    );
    assert!(!session.disabled());
    session.disable();
    script.pop(1).unwrap();
    assert!(!current_ite_hint(&script));
    assert_eq!(
        script.check(Rc::new(CheckControl::new(&CheckLimits::default()))),
        ScriptAnswer::Sat
    );
    assert!(script.integer_rewrite_disabled());
    let mut reset = ArithmeticScript::new_status("QF_LIA", Some(session.clone())).unwrap();
    keep_commands(&mut reset, "(assert true)");
    assert!(!current_ite_hint(&reset));
    assert!(reset.integer_rewrite_disabled());
    assert!(Rc::ptr_eq(
        reset.rewrite_session.as_ref().unwrap(),
        &session
    ));
}

fn core_answer(logic: &str, sort: &str, body: &str, limits: CheckLimits) -> ScriptCoreAnswer {
    core_answer_mode(logic, sort, body, limits, true)
}

fn core_answer_mode(
    logic: &str,
    sort: &str,
    body: &str,
    limits: CheckLimits,
    collect_seed: bool,
) -> ScriptCoreAnswer {
    let mut script = ArithmeticScript::new(logic).unwrap();
    let source = format!("(declare-const x {sort}){body}");
    let mut reader = FormReader::new("core-script");
    reader.feed(source.as_bytes()).unwrap();
    reader.finish();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        script.command(form);
    }
    let control = Rc::new(CheckControl::new(&limits));
    if collect_seed {
        script.check_for_core(control)
    } else {
        script.check_replay(control)
    }
}

#[test]
fn core_checks_retain_checked_unsat_before_status_erasure() {
    for (logic, sort) in [
        ("QF_LRA", "Real"),
        ("QF_RDL", "Real"),
        ("QF_LIA", "Int"),
        ("QF_IDL", "Int"),
    ] {
        let unsat = core_answer(
            logic,
            sort,
            "(assert (! (< x 0) :named negative))(assert (! (>= x 0) :named nonnegative))",
            CheckLimits::default(),
        );
        assert_eq!(unsat.answer, ScriptAnswer::Unsat, "{logic}");
        assert_eq!(
            unsat.is_checked_unsat(),
            cfg!(feature = "certify"),
            "{logic}"
        );
        if cfg!(feature = "certify") {
            assert!(unsat
                .seed
                .as_ref()
                .is_none_or(|positions| positions.iter().all(|&position| position < 2)));
        } else {
            assert!(unsat.seed.is_none());
        }
        let sat = core_answer(logic, sort, "(assert (= x 0))", CheckLimits::default());
        assert_eq!(sat.answer, ScriptAnswer::Sat, "{logic}");
        assert!(!sat.is_checked_unsat(), "{logic}");
    }
}

#[test]
#[cfg(feature = "certify")]
fn arithmetic_seed_uses_original_assertion_positions() {
    for (logic, sort) in [
        ("QF_LRA", "Real"),
        ("QF_RDL", "Real"),
        ("QF_LIA", "Int"),
        ("QF_IDL", "Int"),
    ] {
        let answer = core_answer(
            logic,
            sort,
            "(assert (! true :named irrelevant))\
             (assert (! (<= x 0) :named lower))\
             (assert (! (>= x 2) :named upper))",
            CheckLimits::default(),
        );
        assert!(answer.is_checked_unsat(), "{logic}: {answer:?}");
        assert_eq!(answer.seed, Some(vec![1, 2]), "{logic}");
        let replay = core_answer_mode(
            logic,
            sort,
            "(assert (<= x 0))(assert (>= x 2))",
            CheckLimits::default(),
            false,
        );
        assert!(replay.is_checked_unsat(), "{logic}: {replay:?}");
        assert!(replay.seed.is_none(), "{logic}");
    }
}

#[test]
#[cfg(feature = "certify")]
fn arithmetic_seed_retains_an_essential_boolean_assertion() {
    let body = "(declare-const b Bool)\
        (assert (! (or (<= x 0) b) :named disjunction))\
        (assert (! (>= x 2) :named bound))";
    let full = core_answer(
        "QF_LRA",
        "Real",
        &format!("{body}(assert (! (not b) :named forcing))"),
        CheckLimits::default(),
    );
    assert!(full.is_checked_unsat());
    assert_eq!(full.seed, Some(vec![0, 1, 2]));
    let reduced = core_answer("QF_LRA", "Real", body, CheckLimits::default());
    assert_eq!(reduced.answer, ScriptAnswer::Sat);
    assert!(!reduced.is_checked_unsat());
}

#[test]
fn stopped_and_refused_core_checks_never_authorize_unsat() {
    for (logic, sort) in [
        ("QF_LRA", "Real"),
        ("QF_RDL", "Real"),
        ("QF_LIA", "Int"),
        ("QF_IDL", "Int"),
    ] {
        let stopped = core_answer(
            logic,
            sort,
            "(assert false)",
            CheckLimits {
                timeout: Some(Duration::ZERO),
                ..CheckLimits::default()
            },
        );
        assert!(
            matches!(stopped.answer, ScriptAnswer::Unknown(_)),
            "{logic}"
        );
        assert!(!stopped.is_checked_unsat(), "{logic}");
        let refused = core_answer(
            logic,
            sort,
            "(assert (> (* x x) 1))",
            CheckLimits::default(),
        );
        assert!(
            matches!(refused.answer, ScriptAnswer::Unknown(_)),
            "{logic}"
        );
        assert!(!refused.is_checked_unsat(), "{logic}");
    }
}

#[test]
fn each_logic_answers_sat_and_unsat() {
    for (logic, sort, sat, unsat) in [
        (
            "QF_LRA",
            "Real",
            "(assert (< (+ x y) 1.5))",
            "(assert (> x 2))(assert (< x 1))",
        ),
        (
            "QF_RDL",
            "Real",
            "(assert (<= (- x y) 3))",
            "(assert (< (- x y) 1))(assert (> (- x y) 2))",
        ),
        (
            "QF_LIA",
            "Int",
            "(assert (= (* 2 x) (+ y 1)))",
            "(assert (= (* 2 x) (* 2 y)))(assert (= x (+ y 1)))",
        ),
        (
            "QF_IDL",
            "Int",
            "(assert (<= (- x y) 3))",
            "(assert (< (- x y) 1))(assert (> (- x y) 0))",
        ),
    ] {
        let prelude =
            format!("(set-logic {logic})(declare-const x {sort})(declare-const y {sort})");
        assert_eq!(
            one(&format!("{prelude}{sat}(check-sat)")),
            ScriptAnswer::Sat,
            "{logic}"
        );
        assert_eq!(
            one(&format!("{prelude}{unsat}(check-sat)")),
            ScriptAnswer::Unsat,
            "{logic}"
        );
    }
}

/// A later check decides every assertion read so far.
#[test]
fn a_later_check_reads_the_later_assertions() {
    let source = "(set-logic QF_LRA)(declare-const x Real)(assert (> x 1))(check-sat)\
        (assert (< x 0))(check-sat)";
    assert_eq!(
        answers(source, 10).unwrap(),
        [ScriptAnswer::Sat, ScriptAnswer::Unsat]
    );
}

/// Quoted symbols and string attributes survive the printing of the kept commands.
#[test]
fn quoted_symbols_are_kept_in_their_bars() {
    let source = "(set-logic QF_LIA)(declare-const |x y| Int)(declare-const x Int)\
        (assert (> |x y| x))(assert (< |x y| (+ x 1)))(check-sat)";
    assert_eq!(one(source), ScriptAnswer::Unsat);
}

/// The kept commands are printed back as SMT-LIB source: quoted symbols in bars, strings with
/// their quotes doubled, every other token as read.
#[test]
fn kept_commands_are_printed_as_source() {
    let mut reader = FormReader::new("script");
    reader
        .feed(b"(assert (! (> |x y| (- 1.5)) :k \"a\"\"b\" :named n))")
        .unwrap();
    reader.finish();
    let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
        panic!("one form");
    };
    let mut text = String::new();
    super::print(form, &mut text);
    assert_eq!(
        text,
        "(assert (! (> |x y| (- 1.5 ) ) :k \"a\"\"b\" :named n ) ) "
    );
}

/// The difference logics keep their own fragment: a sum of two variables is refused there.
#[test]
fn the_difference_logics_refuse_a_sum() {
    for (logic, sort) in [("QF_RDL", "Real"), ("QF_IDL", "Int")] {
        let answer = one(&format!(
            "(set-logic {logic})(declare-const x {sort})(declare-const y {sort})\
             (assert (= (+ x y) 3))(check-sat)"
        ));
        assert!(
            matches!(&answer, ScriptAnswer::Unknown(reason) if reason.starts_with("refused")),
            "{logic}: {answer:?}"
        );
    }
}

/// A form outside the lane, a nonlinear product, is an unknown answer with its reason.
#[test]
fn a_form_outside_the_lane_is_unknown() {
    let answer = one("(set-logic QF_LRA)(declare-const x Real)(assert (> (* x x) 1))(check-sat)");
    assert!(
        matches!(&answer, ScriptAnswer::Unknown(reason) if reason.starts_with("refused")),
        "{answer:?}"
    );
}

/// Logics outside the arithmetic family are refused.
#[test]
fn other_logics_are_not_the_familys() {
    for logic in ["QF_UF", "QF_UFLRA", "QF_LIRA"] {
        assert!(ArithmeticScript::new(logic).is_none(), "{logic}");
    }
}

/// A model the evaluation of the originals refused, and a lane defect, are failures of the check,
/// never an answer.
#[test]
fn a_refused_model_is_a_defect_on_both_lanes() {
    assert_eq!(
        real_answer(Decision::Rejected("first false 0".into())),
        ScriptAnswer::Defect("model refused by the evaluation: first false 0".into())
    );
    assert_eq!(
        integer_answer(Outcome::Defect(
            "original assertion false on SAT model".into()
        )),
        ScriptAnswer::Defect("original assertion false on SAT model".into())
    );
}

/// Every decision of either lane maps to its answer: SAT and UNSAT as decided, a bound, a stop or a
/// refusal to an unknown answer, a refused model or a defect to a failure of the check.
#[test]
fn every_lane_outcome_maps_to_its_answer() {
    use crate::certify::real_eval::{RealBound, RealIncomplete, RealNodeKind};
    use crate::check_control::StopReason;
    use crate::elaboration::real_syntax::int_lowering::Refusal;
    use crate::engine::theory::lra::join::Phase;

    let unknown = |answer: ScriptAnswer| matches!(answer, ScriptAnswer::Unknown(_));
    let defect = |answer: ScriptAnswer| matches!(answer, ScriptAnswer::Defect(_));
    assert_eq!(real_answer(Decision::CheckedSat), ScriptAnswer::Sat);
    #[cfg(feature = "certify")]
    assert_eq!(real_answer(Decision::CheckedUnsat), ScriptAnswer::Unsat);
    assert_eq!(real_answer(Decision::UncertifiedUnsat), ScriptAnswer::Unsat);
    assert!(unknown(real_answer(Decision::Incomplete("pivots".into()))));
    assert!(unknown(real_answer(Decision::Refused("form".into()))));
    assert!(unknown(real_answer(Decision::Stopped(
        Phase::Solve,
        StopReason::TimedOut
    ))));
    assert!(defect(real_answer(Decision::Rejected("verdict".into()))));

    assert_eq!(integer_answer(Outcome::CheckedSat), ScriptAnswer::Sat);
    assert_eq!(integer_answer(Outcome::Unsat), ScriptAnswer::Unsat);
    assert!(unknown(integer_answer(Outcome::Refused(
        Refusal::DeclaredSort { sort: 0 }
    ))));
    assert!(unknown(integer_answer(Outcome::ReaderRefused {
        kind: "kind".into(),
        detail: "detail".into(),
    })));
    assert!(unknown(integer_answer(Outcome::Incomplete {
        stage: "integer-branches",
        bound: 1,
    })));
    assert!(unknown(integer_answer(Outcome::EvaluationIncomplete(
        RealIncomplete::BoundExhausted {
            bound: RealBound::UniqueNodes(1),
            operation: RealNodeKind::RealNumeral,
            node: 0,
        }
    ))));
    assert!(unknown(integer_answer(Outcome::Stopped(
        StopReason::Cancelled
    ))));
    assert!(defect(integer_answer(Outcome::Defect("defect".into()))));
}

/// One library file through the driver as the route drives it, to one row: path, the last
/// check's answer, wall seconds (ARITH_SCRIPT_FILE, ARITH_SCRIPT_OUTPUT, ARITH_SCRIPT_SECONDS).
#[test]
#[ignore]
fn script_file() {
    let path = std::env::var("ARITH_SCRIPT_FILE").expect("file");
    let output = std::env::var("ARITH_SCRIPT_OUTPUT").expect("output path");
    let seconds = std::env::var("ARITH_SCRIPT_SECONDS")
        .ok()
        .and_then(|value| value.parse().ok())
        .unwrap_or(20);
    let source = std::fs::read_to_string(&path).unwrap();
    let start = Instant::now();
    let text = match answers(&source, seconds) {
        None => "not-the-family".to_string(),
        Some(answers) => match answers.last() {
            None => "no-check".to_string(),
            Some(ScriptAnswer::Sat) => "sat".to_string(),
            Some(ScriptAnswer::Unsat) => "unsat".to_string(),
            Some(ScriptAnswer::Unknown(reason)) => format!("unknown({reason})"),
            Some(ScriptAnswer::Defect(reason)) => format!("defect({reason})"),
        },
    };
    let elapsed = start.elapsed().as_secs_f64();
    let text = text.replace(['\n', '\t'], " ");
    let mut file = std::fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(&output)
        .unwrap();
    writeln!(file, "{path}\t{text}\t{elapsed:.6}").unwrap();
}

/// The script `source` read into one arithmetic script, with its `push` and `pop` commands.
fn scoped(source: &str) -> ArithmeticScript {
    let mut reader = FormReader::new("script");
    reader.feed(source.as_bytes()).unwrap();
    reader.finish();
    let mut script = ArithmeticScript::new("QF_LIA").unwrap();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        let NodeKind::List(items) = form.kind() else {
            continue;
        };
        let mut items = items.iter();
        let atom = |item: Option<crate::reader::Node<'_>>| match item.map(|item| item.kind()) {
            Some(NodeKind::Atom(token)) => token.text().to_owned(),
            _ => String::new(),
        };
        match atom(items.next()).as_str() {
            "push" => script.push(atom(items.next()).parse().unwrap()),
            "pop" => script.pop(atom(items.next()).parse().unwrap()).unwrap(),
            _ => script.command(form),
        }
    }
    script
}

/// A check reads the live declarations its live assertions reach, through definitions, and no
/// other.
#[test]
fn the_live_script_holds_the_declarations_its_assertions_reach() {
    let script = scoped(
        "(declare-const x Int)(declare-const |y| Int)(declare-const z Int)(define-fun f () Int (+ y 1))(push 1)(declare-const w Int)(assert (> f 0))(push 1)(assert (< |x| 3))(pop 1)",
    );
    assert_eq!(
        script.live(),
        "(set-logic QF_LIA)\n(declare-const |y| Int ) \n(define-fun f () Int (+ y 1 ) ) \n(assert (> f 0 ) ) \n(check-sat)\n"
    );
}

/// Scripts whose live assertions name a symbol that only a `:named` label inside a definition
/// introduces: a label on the body of a definition with parameters, a label nested below the body's
/// root, and a label reached through another definition, each with its decision on the integer
/// lane. SMT-LIB declarations carry no term, so no label stands in one.
const LABELS_IN_DEFINITIONS: [(&str, ScriptAnswer); 4] = [
    (
        "(define-fun f ((p Int)) Int (! 7 :named N))(assert (< N 0))",
        ScriptAnswer::Unsat,
    ),
    (
        "(define-fun f () Int (+ 1 (! 7 :named N)))(assert (< N 0))",
        ScriptAnswer::Unsat,
    ),
    (
        "(define-fun f () Int (! 7 :named N))(define-fun g () Int (+ N 1))(assert (< g 0))",
        ScriptAnswer::Unsat,
    ),
    (
        "(define-fun f () Int (! 7 :named N))(assert (> N 0))",
        ScriptAnswer::Sat,
    ),
];

/// The live script keeps a definition whose `:named` label a live command names, whatever the
/// lane reads afterwards.
#[test]
fn the_live_script_keeps_a_definition_whose_label_a_check_names() {
    for (body, _) in LABELS_IN_DEFINITIONS {
        let live = scoped(body).live();
        assert!(live.contains("(define-fun f "), "{body}\n{live}");
    }
}

/// A check that names a symbol only a `:named` label inside a definition introduces decides with
/// that definition.
#[test]
fn a_check_naming_a_label_inside_a_definition_reads_that_definition() {
    for (body, expected) in LABELS_IN_DEFINITIONS {
        let answer = one(&format!("(set-logic QF_LIA){body}(check-sat)"));
        assert_eq!(answer, expected, "{body}");
    }
}

/// A model of `symbols`, each `(name, sort, arguments, value)`; a `None` value has no slot.
fn model(symbols: &[(&str, RealSort, usize, Option<RealEvalValue>)]) -> RealModel {
    let mut values = Vec::new();
    let mut symbol_values = Vec::new();
    for (_, _, _, value) in symbols {
        symbol_values.push(value.clone().map(|value| {
            values.push(value);
            u32::try_from(values.len() - 1).unwrap()
        }));
    }
    RealModel {
        symbols: symbols
            .iter()
            .map(|(name, sort, arguments, _)| RealSymbol {
                name: (*name).to_owned(),
                result_sort: *sort,
                argument_sorts: vec![RealSort::Int; *arguments].into(),
            })
            .collect(),
        values: values.into(),
        symbol_values: symbol_values.into(),
        interpretations: Box::new([]),
        exceptional: Box::new([]),
    }
}

fn int(value: i64) -> Option<RealEvalValue> {
    Some(RealEvalValue::Int(rug::Integer::from(value)))
}

/// A printable SAT model prints the values the evaluation judged, then every other declared
/// constant once, at its sort's default; an answer other than SAT keeps no model.
#[test]
fn a_sat_model_prints_its_values_and_completes_the_declared_constants() {
    let evaluated = model(&[("x", RealSort::Int, 0, int(-3))]);
    let declared = [
        ("x", "Int"),
        ("y", "Int"),
        ("r", "Real"),
        ("p", "Bool"),
        ("y", "Int"),
    ];
    let (answer, printed) = with_model(ScriptAnswer::Sat, Some(&evaluated), &declared);
    assert_eq!(answer, ScriptAnswer::Sat);
    let printed = printed.unwrap();
    assert_eq!(
        printed.text(),
        "(\n  (define-fun |x| () Int (- 3))\n  (define-fun |y| () Int 0)\n  \
         (define-fun |r| () Real 0.0)\n  (define-fun |p| () Bool false)\n)"
    );
    assert_eq!(printed.value("y"), Some("0"));
    for other in [ScriptAnswer::Unsat, ScriptAnswer::Unknown("bound".into())] {
        assert_eq!(
            with_model(other.clone(), Some(&evaluated), &declared),
            (other, None)
        );
    }
}

/// Each model the printer cannot print turns the SAT into a defect, named.
#[test]
fn an_unprintable_sat_model_is_a_named_defect() {
    let defect = |model: Option<&RealModel>, declared: &[(&str, &'static str)]| match with_model(
        ScriptAnswer::Sat,
        model,
        declared,
    ) {
        (ScriptAnswer::Defect(reason), None) => reason,
        other => panic!("{other:?}"),
    };
    assert_eq!(defect(None, &[]), "SAT without its evaluated model");
    assert_eq!(
        defect(Some(&model(&[("f", RealSort::Int, 1, int(0))])), &[]),
        "model function f is not printed"
    );
    assert_eq!(
        defect(Some(&model(&[("x", RealSort::Int, 0, None)])), &[]),
        "model symbol x has no value"
    );
    assert_eq!(
        defect(Some(&model(&[("x", RealSort::Real, 0, int(1))])), &[]),
        "model symbol x has a value of another sort"
    );
    assert_eq!(
        defect(Some(&model(&[("a|b", RealSort::Int, 0, int(1))])), &[]),
        "model symbol a|b cannot be quoted"
    );
    assert_eq!(
        defect(Some(&model(&[])), &[("a\\b", "Int")]),
        "model symbol a\\b cannot be quoted"
    );
}

/// The declared constants of the live levels, in declaration order: argument-free `declare-fun`
/// and `declare-const` of Int, Real or Bool; a function, a definition, another sort and a popped
/// level are left out.
#[test]
fn the_declared_constants_are_the_live_argument_free_declarations() {
    let mut reader = FormReader::new("script");
    reader
        .feed(
            b"(declare-fun x () Int)(declare-const |q r| Real)(declare-fun f (Int) Int)\
              (define-fun d () Int 1)(declare-fun s () U)(declare-const p Bool)\
              (assert (> x 0))(declare-fun gone () Int)",
        )
        .unwrap();
    reader.finish();
    let mut script = ArithmeticScript::new("QF_LIA").unwrap();
    let mut forms = 0;
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        forms += 1;
        if forms == 8 {
            script.push(1);
        }
        script.command(form);
    }
    assert_eq!(
        script.declared_constants(),
        [
            ("x", "Int"),
            ("q r", "Real"),
            ("p", "Bool"),
            ("gone", "Int")
        ]
    );
    script.pop(1).unwrap();
    assert_eq!(
        script.declared_constants(),
        [("x", "Int"), ("q r", "Real"), ("p", "Bool")]
    );
}
#[test]
fn declared_constant_sort_names_accept_both_symbol_spellings() {
    for sort in ["Int", "Real", "Bool"] {
        for command in [
            format!("(declare-const x |{sort}|)"),
            format!("(declare-fun x () |{sort}|)"),
        ] {
            let mut reader = crate::reader::FormReader::new("quoted-sort");
            reader.feed(command.as_bytes()).unwrap();
            reader.finish();
            let crate::reader::ReadOutcome::Item(form) = reader.next_form().unwrap() else {
                panic!("declaration")
            };
            assert_eq!(
                super::declared_constant(form),
                Some(("x".into(), sort)),
                "{command}"
            );
        }
    }
}

#[test]
fn quantified_division_models_survive_unconfirmed_projection() {
    for source in [
        r#"(set-option :print-success false)
(set-logic NIA)
(declare-fun x8 () Int)
(declare-fun x9 () Int)
(declare-fun x2 () Int)
(assert (not (and (exists ((x6 Int)) (and (>= x6 0) (<= x8 x6) (<= (+ (div x6 5) 449582) x9) (< 218 x6))) (<= x2 2))))
(assert (not (and (exists ((x1 Int)) (and (>= x9 (+ (div x1 5) 449582)) (>= x1 x8) (<= (+ x1 13) 0) (= 0 (mod x1 5)))) (>= 3 x2))))
(assert (not (and (>= 2 x2) (exists ((x7 Int)) (and (>= x9 (+ 449582 (div x7 5))) (<= x8 x7) (= 0 (mod x7 5)) (< 218 x7))))))
(assert (not (and (exists ((x3 Int)) (and (> x3 38) (<= x8 x3) (>= x3 0) (>= 218 x3) (>= x9 (+ (div x3 5) 449582)))) (<= x2 2))))
(assert (not (and (>= 3 x2) (exists ((x4 Int)) (and (<= (+ 13 x4) 0) (<= (+ 449582 (div x4 5)) x9) (<= x8 x4) (<= 0 x4))))))
(assert (not (and (exists ((x5 Int)) (and (< 218 x5) (> 0 x5) (not (= (mod x5 5) 0)) (>= x9 (+ 449583 (div x5 5))) (>= x5 x8))) (>= 2 x2))))
(assert (not (and (exists ((x11 Int)) (and (< x11 0) (> x11 38) (<= x11 218) (<= (+ 449583 (div x11 5)) x9) (not (= (mod x11 5) 0)) (>= x11 x8))) (<= x2 2))))
(assert (<= x2 3))
(assert (exists ((x10 Int)) (and (> 0 x10) (not (= (mod x10 5) 0)) (>= 0 (+ 13 x10)) (>= x10 x8) (>= x9 (+ 449583 (div x10 5))))))
(check-sat)
(exit)"#,
        r#"(set-option :print-success false)
(set-logic NIA)
(declare-fun x5 () Int)
(declare-fun x2 () Int)
(declare-fun x4 () Int)
(assert (not (and (>= 3 x5) (exists ((x1 Int)) (and (<= (+ 449582 (div x1 5)) x4) (<= (+ 13 x1) 0) (<= x2 x1) (= (mod x1 5) 0))))))
(assert (not (and (exists ((x6 Int)) (and (>= x6 0) (<= x2 x6) (<= (+ (div x6 5) 449582) x4) (< 218 x6))) (<= x5 2))))
(assert (>= 3 x5))
(assert (exists ((x3 Int)) (and (<= (+ 13 x3) 0) (< x3 0) (not (= (mod x3 5) 0)) (<= x2 x3) (<= (+ 449583 (div x3 5)) x4))))
(assert (not (and (<= x5 2) (exists ((x7 Int)) (and (>= x7 x2) (>= 218 x7) (>= x4 (+ (div x7 5) 449582)) (>= x7 0) (< 38 x7))))))
(check-sat)
(exit)"#,
    ] {
        assert_eq!(one(source), ScriptAnswer::Sat);
    }
}
