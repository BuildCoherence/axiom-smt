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
fn shared_min_plus_inputs_obey_the_original_comparisons() {
    let mut script = ArithmeticScript::new("QF_LIA").unwrap();
    keep(
        &mut script,
        "(declare-const a Int)(declare-const b Int)(declare-const c Int)(declare-const d Int)
         (declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(declare-const s Bool)
         (assert (and (>= a 0) (>= b 0)))
         (assert (= r (or p q)))(assert (= (and p r) s))
         (assert (or (= c (+ a b)) r))
         (assert (or (and (= d a) (not p)) s (and (not r) (= c d))))
         (assert (or r s (<= d c)))(assert (or s (>= a d) p))
         (assert (or (and (not p) (>= a 0)) (and (not q) (>= b 0))))
         (assert (or r (and (not p) (>= c a))))
         (assert (or (or r (and (not p) (> c a)))
                     (or s (and (not q) (< b d)))))",
    );
    let (answer, model) = script.check_model_with_integer_limits(control(), no_search());
    assert_eq!(answer, ScriptAnswer::Sat);
    assert!(model.is_some());
    script.push(1);
    keep(&mut script, "(assert (<= a (- 1)))");
    assert_eq!(script.check(control()), ScriptAnswer::Unsat);
    script.pop(1).unwrap();
    assert_eq!(script.check(control()), ScriptAnswer::Sat);
}

#[test]
fn bounded_sums_recover_shared_digits_and_check_remaining_constraints() {
    let mut script = ArithmeticScript::new("QF_LIA").unwrap();
    keep(
        &mut script,
        "(declare-const x Int)(declare-const y Int)(declare-const shared Int)
         (declare-const z Int)(declare-const carry Int)
         (assert (and (>= x 0) (<= x 6) (<= 0 y) (< y 5) (>= carry 0) (<= carry 1)))
         (assert (= shared y))
         (assert (= 26 (+ x (* 7 y) (* 36893488147419103232 carry))))
         (assert (= (+ (* shared 11) x) z))",
    );
    let (answer, model) = script.check_model_with_integer_limits(control(), no_search());
    assert_eq!(answer, ScriptAnswer::Sat);
    let model = model.unwrap();
    assert_eq!(model.value("x"), Some("5"));
    assert_eq!(model.value("shared"), Some("3"));
    assert_eq!(model.value("z"), Some("38"));
    script.push(1);
    keep(&mut script, "(assert (or (= z 37) (= z 39)))");
    assert_ne!(script.check(control()), ScriptAnswer::Sat);
    script.pop(1).unwrap();
    assert_eq!(script.check(control()), ScriptAnswer::Sat);
}

#[test]
fn unit_totals_share_forced_leaves_and_fill_uncovered_sums() {
    let mut script = ArithmeticScript::new("QF_LIA").unwrap();
    keep(
        &mut script,
        "(declare-const a Int)(declare-const b Int)(declare-const c Int)
         (declare-const x Int)(declare-const y Int)(declare-const z Int)
         (declare-const w Int)
         (assert (= a (+ x y)))(assert (= (+ z x) b))(assert (= c (+ z w)))
         (assert (= 1 a))(assert (= b 1))(assert (= c 1))
         (assert (not (or (not (>= x 1)) (> y 0))))
         (assert (and (>= y 0) (>= z 0) (>= w 0)))",
    );
    let (answer, model) = script.check_model_with_integer_limits(control(), no_search());
    assert_eq!(answer, ScriptAnswer::Sat);
    let model = model.unwrap();
    assert_eq!(model.value("x"), Some("1"));
    assert_eq!(model.value("y"), Some("0"));
    assert_eq!(model.value("z"), Some("0"));
    assert_eq!(model.value("w"), Some("1"));
    keep(&mut script, "(assert (distinct w 1))");
    assert_eq!(script.check(control()), ScriptAnswer::Unsat);
}

#[test]
fn dense_inequalities_propose_a_checked_point_on_a_line() {
    let mut script = ArithmeticScript::new("QF_LIA").unwrap();
    // Adding the first two inequalities forces equality in the third.
    // Every solution is (1, -2, 0) plus a common integer offset.
    keep(
        &mut script,
        "(declare-const x Int)(declare-const y Int)(declare-const z Int)
         (assert (>= (+ x y) (- (* 2 z) 1)))
         (assert (> (* 2 x) (+ y z 3)))
         (assert (<= (* 3 x) (+ (* 3 z) 3)))",
    );
    let (answer, model) = script.check_model_with_integer_limits(control(), no_search());
    assert_eq!(answer, ScriptAnswer::Sat);
    assert!(model.is_some());
    keep(&mut script, "(assert (< x (+ z 1)))");
    assert_eq!(script.check(control()), ScriptAnswer::Unsat);
}

#[test]
fn dense_seed_finds_an_integer_line_inside_a_slanted_strip() {
    let mut script = ArithmeticScript::new("QF_LIA").unwrap();
    // The middle two rows fix y-z = 3(x-z)+10. The outside rows
    // then give -11/3 <= x-z <= -3, with just one integer choice.
    keep(
        &mut script,
        "(declare-const x Int)(declare-const y Int)(declare-const z Int)
         (assert (>= (+ (* 8 x) 29) (+ (* 5 y) (* 3 z))))
         (assert (>= (+ (* 2 y) (* 4 z)) (+ (* 6 x) 20)))
         (assert (>= (+ (* 3 x) 10) (+ y (* 2 z))))
         (assert (>= (+ (* 3 x) y 12) (* 4 z)))",
    );
    let (answer, model) = script.check_model_with_integer_limits(control(), no_search());
    assert_eq!(answer, ScriptAnswer::Sat);
    assert!(model.is_some());
    keep(&mut script, "(assert (distinct y (+ z 1)))");
    assert_eq!(script.check(control()), ScriptAnswer::Unsat);
}

#[test]
fn two_stages_can_overload_an_early_tick_despite_enough_total_time() {
    for (last_start, expected) in [(1, ScriptAnswer::Unsat), (2, ScriptAnswer::Sat)] {
        let mut script = ArithmeticScript::new("QF_IDL").unwrap();
        keep(&mut script, "(declare-const s Int)");
        for i in 0..4 {
            for stage in ["a", "b"] {
                keep(
                    &mut script,
                    &format!(
                        "(declare-const {stage}{i} Int)(declare-const m{stage}{i} Int)
                     (assert (>= (- m{stage}{i} s) 0))(assert (<= (- m{stage}{i} s) 1))"
                    ),
                );
                for j in 0..i {
                    keep(
                        &mut script,
                        &format!(
                            "(assert (or (not (= (- m{stage}{i} m{stage}{j}) 0))
                                     (>= (- {stage}{i} {stage}{j}) 1)
                                     (>= (- {stage}{j} {stage}{i}) 1)))"
                        ),
                    );
                }
            }
            keep(
                &mut script,
                &format!(
                    "(assert (>= (- a{i} s) 0))(assert (>= (- b{i} a{i}) 1))
                 (assert (<= (- b{i} s) {last_start}))"
                ),
            );
        }
        let (answer, model) = script.check_model_with_integer_limits(control(), no_search());
        assert_eq!(answer, expected);
        assert_eq!(model.is_some(), last_start == 2);
    }
}

#[test]
fn capacity_requires_disjointness_and_a_common_window() {
    // Four unit intervals on three machines at a single tick. Removing
    // any one of these four premises permits a schedule.
    for omit in ["none", "pair", "release", "deadline", "selector"] {
        let mut script = ArithmeticScript::new("QF_IDL").unwrap();
        keep(&mut script, "(declare-const s Int)");
        for i in 0..4 {
            keep(
                &mut script,
                &format!(
                    "(declare-const t{i} Int)(declare-const m{i} Int)
                 (assert (>= (- m{i} s) 0))"
                ),
            );
            for (kind, clause) in [
                ("release", format!("(>= (- t{i} s) 0)")),
                ("deadline", format!("(<= (- t{i} s) 0)")),
                ("selector", format!("(<= (- m{i} s) 2)")),
            ] {
                if i != 0 || kind != omit {
                    keep(&mut script, &format!("(assert {clause})"));
                }
            }
            for j in 0..i {
                if omit == "pair" && (i, j) == (1, 0) {
                    continue;
                }
                keep(
                    &mut script,
                    &format!(
                        "(assert (or (not (= (- m{i} m{j}) 0))
                                 (>= (- t{i} t{j}) 1) (>= (- t{j} t{i}) 1)))"
                    ),
                );
            }
        }
        if omit == "none" {
            let (answer, model) = script.check_model_with_integer_limits(control(), no_search());
            assert_eq!(answer, ScriptAnswer::Unsat);
            assert!(model.is_none());
        } else {
            assert_eq!(script.check(control()), ScriptAnswer::Sat, "{omit}");
        }
    }
}

#[test]
fn simultaneous_jobs_choose_machines_and_respect_the_deadline() {
    let mut script = ArithmeticScript::new("QF_IDL").unwrap();
    keep(&mut script, "(declare-const s Int)");
    for i in 0..4 {
        keep(
            &mut script,
            &format!(
                "(declare-const t{i} Int)(declare-const m{i} Int)
             (assert (>= (- t{i} s) 0))(assert (<= (- t{i} s) 1))
             (assert (>= (- m{i} s) 0))(assert (<= (- m{i} s) 1))"
            ),
        );
        for j in 0..i {
            keep(
                &mut script,
                &format!(
                    "(assert (or (>= (- t{i} t{j}) 1) (not (= (- m{j} m{i}) 0))
                             (>= (- t{j} t{i}) 1)))"
                ),
            );
        }
    }
    let (answer, model) = script.check_model_with_integer_limits(control(), no_search());
    assert_eq!(answer, ScriptAnswer::Sat);
    assert!(model.is_some());
    for i in 0..4 {
        keep(&mut script, &format!("(assert (<= (- t{i} s) 0))"));
    }
    assert_eq!(script.check(control()), ScriptAnswer::Unsat);
}

#[test]
fn unit_exclusions_allow_a_checked_cyclic_labelling() {
    let mut script = ArithmeticScript::new("QF_IDL").unwrap();
    keep(&mut script, "(declare-const unused Int)");
    for i in 0..5 {
        keep(&mut script, &format!("(declare-const x{i} Int)"));
    }
    for i in 0..5 {
        let j = (i + 1) % 5;
        keep(
            &mut script,
            &format!(
                "(assert (>= x{i} 0))(assert (<= x{i} 4))
             (assert (not (= (- x{i} x{j}) 1)))
             (assert (not (= (- x{j} x{i}) 1)))"
            ),
        );
        for k in 0..i {
            keep(&mut script, &format!("(assert (distinct x{i} x{k}))"));
        }
    }
    let (answer, model) = script.check_model_with_integer_limits(control(), no_search());
    assert_eq!(answer, ScriptAnswer::Sat);
    assert!(model.is_some());
    keep(&mut script, "(assert (= x0 x1))");
    assert_eq!(script.check(control()), ScriptAnswer::Unsat);
}

#[test]
fn difference_logic_lists_propose_a_checked_assignment() {
    let mut script = ArithmeticScript::new("QF_IDL").unwrap();
    keep(
        &mut script,
        "(declare-const x Int)(declare-const y Int)(declare-const z Int)
        (assert (= 0 x))
        (assert (or (= y 0) (= y 1)))(assert (or (= 1 z) (= 2 z)))
        (assert (distinct x y))(assert (distinct y z))",
    );
    let (answer, model) = script.check_model_with_integer_limits(control(), no_search());
    assert_eq!(answer, ScriptAnswer::Sat);
    let model = model.unwrap();
    assert_eq!(model.value("x"), Some("0"));
    assert_eq!(model.value("y"), Some("1"));
    assert_eq!(model.value("z"), Some("2"));
    keep(&mut script, "(assert (distinct z 2))");
    assert_eq!(script.check(control()), ScriptAnswer::Unsat);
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
