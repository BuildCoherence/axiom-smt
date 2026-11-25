use super::*;
use crate::check_control::CheckControl;
use crate::elaboration::real_syntax::script::{ArithmeticScript, ScriptAnswer};
use crate::elaboration::real_syntax::RealSyntaxLogic;
use crate::query::CheckLimits;
use crate::reader::{FormReader, ReadOutcome};
use std::rc::Rc;

fn control() -> Rc<CheckControl> {
    Rc::new(CheckControl::new(&CheckLimits::default()))
}

fn keep(script: &mut ArithmeticScript, text: &str) {
    let mut reader = FormReader::new("model-seed");
    reader.feed(text.as_bytes()).unwrap();
    reader.finish();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        script.command(form);
    }
}

fn seeded(text: &str) -> ArithmeticScript {
    let mut script = ArithmeticScript::new_status("QF_LIA", None).unwrap();
    script.push(1);
    keep(&mut script, text);
    assert_eq!(script.check(control()), ScriptAnswer::Sat);
    script
}

fn no_search() -> Limits {
    Limits {
        branches: 0,
        ..Limits::corpus()
    }
}

#[test]
fn prior_values_follow_names_when_current_symbol_indices_change() {
    let mut script =
        seeded("(declare-const x Int)(declare-const y Int)(assert (= x 3))(assert (= y 7))");
    script.pop(1).unwrap();
    script.push(1);
    keep(
        &mut script,
        "(declare-const y Int)(declare-const x Int)(declare-const p Bool)\
         (assert (= y (+ (* 2 x) 1)))(assert (not p))",
    );
    let (answer, model) = script.check_model_with_integer_limits(control(), no_search());
    assert_eq!(answer, ScriptAnswer::Sat);
    let model = model.unwrap();
    assert_eq!(model.value("x"), Some("3"));
    assert_eq!(model.value("y"), Some("7"));
    assert_eq!(model.value("p"), Some("false"));
}

#[test]
fn false_prior_assignment_falls_back_to_search() {
    let mut script = seeded("(declare-const x Int)(assert (= x 0))");
    script.pop(1).unwrap();
    script.push(1);
    keep(&mut script, "(declare-const x Int)(assert (= x 1))");
    let (answer, model) = script.check_model(control());
    assert_eq!(answer, ScriptAnswer::Sat);
    assert_eq!(model.unwrap().value("x"), Some("1"));
}

#[test]
fn new_contradiction_is_not_satisfied_by_the_previous_model() {
    let mut script = seeded("(declare-const x Int)(assert (= x 0))");
    keep(&mut script, "(assert (= x 1))");
    assert_eq!(script.check(control()), ScriptAnswer::Unsat);
}

#[test]
fn rebound_symbol_uses_a_value_of_its_current_sort() {
    for (before, after, value) in [
        (
            "(declare-const x Bool)(assert x)",
            "(declare-const x Int)(assert (= x 0))",
            "0",
        ),
        (
            "(declare-const x Int)(assert (= x 7))",
            "(declare-const x Bool)(assert (not x))",
            "false",
        ),
    ] {
        let mut script = seeded(before);
        script.pop(1).unwrap();
        script.push(1);
        keep(&mut script, after);
        let (answer, model) = script.check_model_with_integer_limits(control(), no_search());
        assert_eq!(answer, ScriptAnswer::Sat, "{before}");
        assert_eq!(model.unwrap().value("x"), Some(value));
    }
}

#[test]
fn retained_values_observe_the_current_bit_limit() {
    let mut script = seeded("(declare-const x Int)(assert (= x 18446744073709551616))");
    script.pop(1).unwrap();
    script.push(1);
    keep(&mut script, "(declare-const x Int)(assert (= x 0))");
    let (answer, model) = script.check_model_with_integer_limits(
        control(),
        Limits {
            bits: 2,
            ..no_search()
        },
    );
    assert_eq!(answer, ScriptAnswer::Sat);
    assert_eq!(model.unwrap().value("x"), Some("0"));
}

#[test]
fn ordinary_scripts_do_not_use_status_model_hints() {
    let mut script = ArithmeticScript::new("QF_LIA").unwrap();
    script.push(1);
    keep(
        &mut script,
        "(declare-const x Int)(declare-const y Int)(assert (= (* 2 x) (+ y 1)))",
    );
    assert_eq!(script.check(control()), ScriptAnswer::Sat);
    assert!(matches!(
        script
            .check_model_with_integer_limits(control(), no_search())
            .0,
        ScriptAnswer::Unknown(_)
    ));
}

#[test]
fn first_status_query_does_not_capture_a_model_hint() {
    let mut script = ArithmeticScript::new_status("QF_LIA", None).unwrap();
    keep(
        &mut script,
        "(declare-const x Int)(declare-const y Int)(assert (= (* 2 x) (+ y 1)))",
    );
    assert_eq!(script.check(control()), ScriptAnswer::Sat);
    assert!(matches!(
        script
            .check_model_with_integer_limits(control(), no_search())
            .0,
        ScriptAnswer::Unknown(_)
    ));
    assert_eq!(script.check(control()), ScriptAnswer::Sat);
    assert_eq!(
        script
            .check_model_with_integer_limits(control(), no_search())
            .0,
        ScriptAnswer::Sat
    );
}

#[test]
fn stopped_check_does_not_publish_a_retained_model() {
    let script = seeded("(declare-const x Int)(assert (= x 3))");
    let token = crate::query::CancellationToken::new();
    let stopped = Rc::new(CheckControl::new(&CheckLimits {
        cancellation: Some(token.clone()),
        ..CheckLimits::default()
    }));
    token.cancel();
    assert!(matches!(script.check(stopped), ScriptAnswer::Unknown(_)));
}

fn prepared(text: &str) -> (super::super::pipe::Prepared, RealModel) {
    let row = super::super::run(
        &mut text.as_bytes(),
        "model-seed",
        RealSyntaxLogic::QfLia,
        control(),
        Limits::corpus(),
    );
    assert_eq!(row.outcome, Outcome::CheckedSat);
    let parent = control();
    let mut meter = Meter {
        control: &parent,
        used: 0,
        bound: Limits::corpus().work,
        bits: Limits::corpus().bits,
    };
    let prepared = super::super::pipe::prepare(
        &mut text.as_bytes(),
        "model-seed",
        RealSyntaxLogic::QfLia,
        &mut meter,
    )
    .unwrap();
    (prepared, row.model.unwrap())
}

#[test]
fn original_assertion_failure_is_a_hint_miss() {
    let zero = "(set-logic QF_LIA)(declare-const x Int)(assert (= x 0))(check-sat)";
    let one = "(set-logic QF_LIA)(declare-const x Int)(assert (= x 1))(check-sat)";
    let (_, previous) = prepared(zero);
    let (current, _) = prepared(one);
    let parent = control();
    let mut meter = Meter {
        control: &parent,
        used: 0,
        bound: Limits::corpus().work,
        bits: Limits::corpus().bits,
    };
    let problem = super::super::backend::problem(&current.lowered, &mut meter).unwrap();
    let (parsed, binding) = super::super::pipe::bound(
        one.as_bytes(),
        RealSyntaxLogic::QfLia,
        &current.originals,
        &current.lowered,
        &problem,
        &parent,
    )
    .unwrap();
    assert!(try_model(
        &current.originals,
        &parsed,
        &binding,
        &previous,
        Limits::corpus(),
        &mut meter,
    )
    .unwrap()
    .is_none());
}

#[test]
fn passing_originals_still_requires_the_independent_source_check() {
    let zero = "(set-logic QF_LIA)(declare-const x Int)(assert (= x 0))(check-sat)";
    let one = "(set-logic QF_LIA)(declare-const x Int)(assert (= x 1))(check-sat)";
    let (current, previous) = prepared(zero);
    let (other, _) = prepared(one);
    let parent = control();
    let mut meter = Meter {
        control: &parent,
        used: 0,
        bound: Limits::corpus().work,
        bits: Limits::corpus().bits,
    };
    let problem = super::super::backend::problem(&other.lowered, &mut meter).unwrap();
    let (parsed, binding) = super::super::pipe::bound(
        one.as_bytes(),
        RealSyntaxLogic::QfLia,
        &other.originals,
        &other.lowered,
        &problem,
        &parent,
    )
    .unwrap();
    assert!(try_model(
        &current.originals,
        &parsed,
        &binding,
        &previous,
        Limits::corpus(),
        &mut meter,
    )
    .unwrap()
    .is_none());
}

#[test]
fn proposal_copy_observes_cancellation_and_work_limits() {
    let text = "(set-logic QF_LIA)(declare-const x Int)(assert (= x 0))(check-sat)";
    let (current, previous) = prepared(text);
    let token = crate::query::CancellationToken::new();
    let stopped = CheckControl::new(&CheckLimits {
        cancellation: Some(token.clone()),
        ..CheckLimits::default()
    });
    token.cancel();
    let mut meter = Meter {
        control: &stopped,
        used: 0,
        bound: Limits::corpus().work,
        bits: Limits::corpus().bits,
    };
    assert!(matches!(
        proposal(&current.originals, &previous, &mut meter),
        Err(Failure::Stopped(_))
    ));
    let parent = control();
    let mut meter = Meter {
        control: &parent,
        used: 0,
        bound: 0,
        bits: Limits::corpus().bits,
    };
    assert!(matches!(
        proposal(&current.originals, &previous, &mut meter),
        Err(Failure::Incomplete { .. })
    ));
}

#[test]
fn nonscalar_symbols_do_not_produce_a_hint() {
    let previous = RealModel {
        symbols: Box::new([]),
        values: Box::new([]),
        symbol_values: Box::new([]),
        interpretations: Box::new([]),
        exceptional: Box::new([]),
    };
    for (sort, arguments) in [
        (RealSort::Real, vec![]),
        (RealSort::Int, vec![RealSort::Int]),
    ] {
        let mut originals = Originals::new();
        originals
            .symbols
            .push(crate::certify::real_eval::RealSymbol {
                name: "f".into(),
                result_sort: sort,
                argument_sorts: arguments.into(),
            });
        let parent = control();
        let mut meter = Meter {
            control: &parent,
            used: 0,
            bound: Limits::corpus().work,
            bits: Limits::corpus().bits,
        };
        assert!(proposal(&originals, &previous, &mut meter)
            .unwrap()
            .is_none());
    }
}

#[test]
fn a_changed_definition_body_rejects_the_retained_assignment() {
    let mut script = seeded(
        "(define-fun c () Int 1)(declare-const x Int)(declare-const y Int)\
         (assert (= (* 2 x) (+ y c)))(assert (= y 1))",
    );
    script.pop(1).unwrap();
    script.push(1);
    keep(
        &mut script,
        "(define-fun c () Int 3)(declare-const x Int)(declare-const y Int)\
         (assert (= (* 2 x) (+ y c)))",
    );
    assert!(matches!(
        script
            .check_model_with_integer_limits(control(), no_search())
            .0,
        ScriptAnswer::Unknown(_)
    ));
}

#[test]
fn a_popped_assertion_does_not_constrain_the_next_model_proposal() {
    let mut script = ArithmeticScript::new_status("QF_LIA", None).unwrap();
    keep(&mut script, "(declare-const x Int)");
    script.push(1);
    keep(&mut script, "(assert (= x 5))");
    assert_eq!(script.check(control()), ScriptAnswer::Sat);
    script.pop(1).unwrap();
    script.push(1);
    keep(&mut script, "(assert (> x 100))");
    let (answer, model) = script.check_model(control());
    assert_eq!(answer, ScriptAnswer::Sat);
    assert_eq!(model.unwrap().value("x"), Some("101"));
    script.pop(1).unwrap();
    keep(&mut script, "(assert (>= x 0))");
    let (answer, model) = script.check_model_with_integer_limits(control(), no_search());
    assert_eq!(answer, ScriptAnswer::Sat);
    assert_eq!(model.unwrap().value("x"), Some("101"));
}

#[test]
fn proposal_work_is_separate_from_the_query_meter() {
    let text = "(set-logic QF_LIA)(declare-const x Int)(assert (= x 0))(check-sat)";
    let (current, previous) = prepared(text);
    let parent = control();
    let mut meter = Meter {
        control: &parent,
        used: 0,
        bound: Limits::corpus().work,
        bits: Limits::corpus().bits,
    };
    let problem = super::super::backend::problem(&current.lowered, &mut meter).unwrap();
    let (parsed, binding) = super::super::pipe::bound(
        text.as_bytes(),
        RealSyntaxLogic::QfLia,
        &current.originals,
        &current.lowered,
        &problem,
        &parent,
    )
    .unwrap();
    meter.used = meter.bound;
    let used = meter.used;
    assert!(try_model(
        &current.originals,
        &parsed,
        &binding,
        &previous,
        Limits::corpus(),
        &mut meter,
    )
    .unwrap()
    .is_some());
    assert_eq!(meter.used, used);
    assert!(try_model(
        &current.originals,
        &parsed,
        &binding,
        &previous,
        Limits {
            work: 0,
            ..Limits::corpus()
        },
        &mut meter,
    )
    .unwrap()
    .is_none());
    assert_eq!(meter.used, used);
    let token = crate::query::CancellationToken::new();
    let stopped = CheckControl::new(&CheckLimits {
        cancellation: Some(token.clone()),
        ..CheckLimits::default()
    });
    token.cancel();
    meter.control = &stopped;
    assert!(matches!(
        try_model(
            &current.originals,
            &parsed,
            &binding,
            &previous,
            Limits::corpus(),
            &mut meter,
        ),
        Err(Outcome::Stopped(_))
    ));
}
