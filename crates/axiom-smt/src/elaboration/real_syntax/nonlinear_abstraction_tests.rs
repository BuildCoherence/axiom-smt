use super::*;
use crate::query::CheckLimits;

#[test]
fn retained_integer_abstractions_validate_each_current_nonlinear_query() {
    let mut preparation = int_lowering::IncrementalPreparation::new();
    for (body, expected) in [
        ("(declare-const x Int)(declare-const y Int)(assert (= x 2))(assert (= y 3))(assert (= (* x y) 6))", ScriptAnswer::Sat),
        ("(declare-const x Int)(declare-const y Int)(assert (= x 2))(assert (= y 3))(assert (= (* x y) 7))", ScriptAnswer::Unsat),
        ("(declare-const x Int)(declare-const y Int)(assert (= x 2))(assert (= y 3))(assert (= (* x y) 6))(assert (= (* x y) 7))", ScriptAnswer::Unsat),
        ("(declare-const x Int)(declare-const y Int)(assert (= x 101))(assert (= y 1))(assert (= (* x y) 101))", ScriptAnswer::Sat),
        ("(declare-const x Int)(assert (= (* x x) 2))", ScriptAnswer::Unsat),
        ("(declare-const x Bool)(assert x)", ScriptAnswer::Sat),
        ("(declare-const x Int)(assert (= x (- 3)))", ScriptAnswer::Sat),
    ] {
        let script = format!("(set-logic QF_NIA){body}(check-sat)");
        let control = || Rc::new(CheckControl::new(&CheckLimits::default()));
        let (cold, _) = check(&script, RealSyntaxLogic::QfNia, control());
        let (warm, model, _) = check_printed_with_preparation(
            &script, RealSyntaxLogic::QfNia, control(), Some(&mut preparation),
        );
        assert_eq!(warm, cold, "{body}");
        if matches!(expected, ScriptAnswer::Unknown(_)) {
            assert!(matches!(warm, ScriptAnswer::Unknown(_)), "{warm:?}");
        } else {
            assert_eq!(warm, expected, "{body}");
        }
        assert_eq!(model.is_some(), warm == ScriptAnswer::Sat);
    }
}

#[test]
fn retained_integer_abstractions_recover_after_a_caller_stop() {
    let script = "(set-logic QF_NIA)(declare-const x Int)(assert (= x 7))(check-sat)";
    let mut preparation = int_lowering::IncrementalPreparation::new();
    let stopped = Rc::new(CheckControl::new(&CheckLimits {
        timeout: Some(std::time::Duration::ZERO),
        ..CheckLimits::default()
    }));
    let (answer, model, _) = check_printed_with_preparation(
        script,
        RealSyntaxLogic::QfNia,
        stopped,
        Some(&mut preparation),
    );
    assert!(matches!(answer, ScriptAnswer::Unknown(_)));
    assert!(model.is_none());
    let (answer, model, _) = check_printed_with_preparation(
        script,
        RealSyntaxLogic::QfNia,
        Rc::new(CheckControl::new(&CheckLimits::default())),
        Some(&mut preparation),
    );
    assert_eq!(answer, ScriptAnswer::Sat);
    assert!(model.is_some());
}

fn partial_assignment_candidate(
    logic: RealSyntaxLogic,
    body: &str,
    preferred: Option<i64>,
) -> Option<RealModel> {
    let name = if logic.is_integer() {
        "QF_NIA"
    } else {
        "QF_NRA"
    };
    let script = format!("(set-logic {name}){body}(check-sat)");
    let control = CheckControl::new(&CheckLimits::default());
    let originals =
        super::super::nonlinear_bounded::read_originals(&script, logic, &control).unwrap();
    let point = preferred.map(|value| {
        model_of(
            &originals,
            originals
                .symbols
                .iter()
                .map(|symbol| match symbol.result_sort {
                    RealSort::Int => RealEvalValue::Int(value.into()),
                    RealSort::Real => {
                        RealEvalValue::Real(RealRational::from_parts(value.into(), 1.into()))
                    }
                    RealSort::Boolean => RealEvalValue::Boolean(false),
                    RealSort::Declared(_) => unreachable!(),
                })
                .collect(),
        )
    });
    let result = partial_model(&originals, logic.is_integer(), point.as_ref(), &control);
    if let Some(model) = &result {
        let roots = RealRoots {
            assertions: originals.roots.clone().into(),
            assumptions: Box::new([]),
        };
        assert!(satisfies(
            &originals,
            &roots,
            model,
            &Limits::corpus(),
            &control
        ));
    }
    result
}

#[test]
fn partial_assignment_folds_fixed_integers_before_bounded_width_search() {
    let script = "(set-logic QF_NIA)(declare-const x Int)(declare-const y Int)\
        (assert (= x 1000000))(assert (= y 3))(assert (= (* x x y) 3000000000000))(check-sat)";
    let control = CheckControl::new(&CheckLimits::default());
    assert!(
        super::super::nonlinear_bounded::search(script, RealSyntaxLogic::QfNia, &control).is_some()
    );
}

#[test]
fn partial_assignment_completes_booleans_at_a_fixed_rational_point() {
    let model = partial_assignment_candidate(
        RealSyntaxLogic::QfNra,
        "(declare-const x Real)(declare-const b Bool)(assert (= x (/ 3 2)))\
         (assert (or b (= (* x x) 3)))",
        None,
    )
    .unwrap();
    let id = model
        .symbols
        .iter()
        .position(|symbol| symbol.name == "b")
        .unwrap();
    assert_eq!(
        model.values[model.symbol_values[id].unwrap() as usize],
        RealEvalValue::Boolean(true)
    );
}

#[test]
fn partial_assignment_propagates_numeric_equalities_across_conjuncts() {
    for logic in [RealSyntaxLogic::QfNia, RealSyntaxLogic::QfNra] {
        let sort = if logic.is_integer() { "Int" } else { "Real" };
        assert!(partial_assignment_candidate(
            logic,
            &format!(
                "(declare-const x {sort})(declare-const y {sort})(declare-const z {sort})\
             (assert (and (= x 2) (= y (+ x 3)) (= z (- y 1)) (= (* x z) 8)))"
            ),
            None
        )
        .is_some());
    }
}

#[test]
fn partial_assignment_preserves_negative_and_composite_literals() {
    assert!(partial_assignment_candidate(
        RealSyntaxLogic::QfNra,
        "(declare-const x Real)(declare-const y Real)(assert (= x (- (/ 3 2))))\
         (assert (= y (+ 1 2)))(assert (= (* x y) (- (/ 9 2))))",
        None
    )
    .is_some());
}

#[test]
fn partial_assignment_does_not_extract_equalities_from_disjunctions() {
    assert!(partial_assignment_candidate(
        RealSyntaxLogic::QfNra,
        "(declare-const x Real)(assert (or (= x 2) (= x 3)))",
        None
    )
    .is_none());
}

#[test]
fn partial_assignment_does_not_publish_a_refuted_candidate_view() {
    for body in [
        "(declare-const x Real)(assert (= x 2))(assert (= (* x x) 5))",
        "(declare-const x Real)(assert (= x 2))(assert (= x 3))",
        "(declare-const z Real)(declare-const x Real)(assert (= z 1))\
         (assert (= (* x x) (- 1)))",
    ] {
        assert!(partial_assignment_candidate(RealSyntaxLogic::QfNra, body, None).is_none());
    }
}

#[test]
fn partial_assignment_completes_free_product_factors() {
    for logic in [RealSyntaxLogic::QfNia, RealSyntaxLogic::QfNra] {
        let sort = if logic.is_integer() { "Int" } else { "Real" };
        assert!(partial_assignment_candidate(
            logic,
            &format!(
                "(declare-const x {sort})(declare-const y {sort})\
             (assert (= (* x y) 6))(assert (>= x 1))(assert (>= y 1))"
            ),
            Some(0)
        )
        .is_some());
    }
}

#[test]
fn partial_assignment_keeps_linear_bounds_at_the_supplied_point() {
    assert!(partial_assignment_candidate(
        RealSyntaxLogic::QfNra,
        "(declare-const x Real)(declare-const y Real)\
         (assert (= (* x y) 6))(assert (>= x 10))(assert (> y 0))",
        Some(10)
    )
    .is_some());
}

#[test]
fn partial_assignment_covers_nary_repeated_and_composite_factors() {
    for body in [
        "(declare-const x Real)(declare-const y Real)(declare-const z Real)\
         (assert (= (* x y z) 12))(assert (> z 0))",
        "(declare-const x Real)(declare-const y Real)(assert (= (* x x y) 12))",
        "(declare-const x Real)(declare-const y Real)(declare-const z Real)\
         (assert (= (* (* x y) z) 12))(assert (>= y 10))(assert (> z 0))",
        "(declare-const x Real)(declare-const y Real)(assert (= (* (+ x 1) (+ y 1)) 6))",
    ] {
        assert!(partial_assignment_candidate(RealSyntaxLogic::QfNra, body, Some(0)).is_some());
    }
}

#[test]
fn partial_assignment_completes_division_and_integer_remainders() {
    assert!(partial_assignment_candidate(
        RealSyntaxLogic::QfNra,
        "(declare-const x Real)(declare-const y Real)(assert (= (/ x y) 2))(assert (> y 0))",
        Some(0)
    )
    .is_some());
    assert!(partial_assignment_candidate(
        RealSyntaxLogic::QfNia,
        "(declare-const x Int)(declare-const y Int)(assert (= (div x y) 2))\
         (assert (= (mod x y) 1))(assert (> y 1))",
        Some(0)
    )
    .is_some());
}

#[test]
fn partial_assignment_leaves_exceptional_values_to_the_existing_route() {
    assert!(partial_assignment_candidate(
        RealSyntaxLogic::QfNra,
        "(declare-const x Real)(assert (= x 1))(assert (= (/ x 0) 2))",
        None
    )
    .is_none());
}

#[test]
fn partial_assignment_bounds_the_number_of_guessed_factors() {
    let mut body = String::new();
    for id in 0..40 {
        write!(
            body,
            "(declare-const x{id} Real)(declare-const y{id} Real)\
            (assert (= (* x{id} y{id}) 1))"
        )
        .unwrap();
    }
    assert!(partial_assignment_candidate(RealSyntaxLogic::QfNra, &body, Some(0)).is_none());
}

#[test]
fn partial_assignment_work_exhaustion_preserves_the_callers_control() {
    let script = "(set-logic QF_NIA)(declare-const x Int)(assert (= x 2))(check-sat)";
    let control = CheckControl::new(&CheckLimits::default());
    let originals =
        super::super::nonlinear_bounded::read_originals(script, RealSyntaxLogic::QfNia, &control)
            .unwrap();
    assert!(partial_model(&originals, true, None, &control.within_work(0)).is_none());
    assert!(control.poll().is_ok());
    assert!(partial_model(&originals, true, None, &control).is_some());
}

fn run(logic: RealSyntaxLogic, body: &str) -> (ScriptAnswer, Option<RealModel>) {
    let name = if logic.is_integer() {
        "QF_NIA"
    } else {
        "QF_NRA"
    };
    check(
        &format!("(set-logic {name}){body}(check-sat)"),
        logic,
        Rc::new(CheckControl::new(&CheckLimits::default())),
    )
}

#[cfg(not(feature = "certify"))]
const CONSTANT_DIVISIONS_MODEL: &str = r#"
        (declare-fun x () Int)
        (declare-fun y () Int)
        (assert
          (let ((a x) (b y))
            (= a
              (ite (< (* 34 (ite (> 0 (* 1 (- b 600066)))
                                  (+ (div (* 1 (- b 600066)) 5) 1)
                                  (div (* (- b 600066) 1) 5))) 0)
                   (+ (div (* 34 (ite (< (* (- b 600066) 1) 0)
                                        (+ (div (* (- b 600066) 1) 5) 1)
                                        (div (* (- b 600066) 1) 5))) 10) 1)
                   (div (* 34 (ite (> 0 (* 1 (- b 600066)))
                                      (+ (div (* 1 (- b 600066)) 5) 1)
                                      (div (* (- b 600066) 1) 5))) 10)))))
        "#;

#[test]
#[cfg(not(feature = "certify"))]
fn constant_divisions_recover_an_integral_model_after_relaxation_exhaustion() {
    let (answer, model) = run(RealSyntaxLogic::QfNia, CONSTANT_DIVISIONS_MODEL);
    assert_eq!(answer, ScriptAnswer::Sat, "{answer:?}");
    assert!(model.is_some());
}

#[test]
#[cfg(not(feature = "certify"))]
fn constant_divisions_recover_a_model_requiring_integer_splits() {
    let body = format!(
        "{CONSTANT_DIVISIONS_MODEL}\n\
         (declare-fun z () Int)(declare-fun w () Int)\
         (assert (= (* 2 z) (+ w 1)))"
    );
    let (answer, model) = run(RealSyntaxLogic::QfNia, &body);
    assert_eq!(answer, ScriptAnswer::Sat, "{answer:?}");
    assert!(model.is_some());
}

#[test]
fn exact_products_accept_only_true_originals() {
    for logic in [RealSyntaxLogic::QfNia, RealSyntaxLogic::QfNra] {
        let numeric = if logic.is_integer() { "Int" } else { "Real" };
        for (product, sat) in [(6, true), (7, false)] {
            let (answer, model) = run(
                logic,
                &format!(
                    "(declare-const x {numeric})(declare-const y {numeric})\
                 (assert (= x 2))(assert (= y 3))(assert (= (* x y) {product}))"
                ),
            );
            assert_eq!(answer == ScriptAnswer::Sat, sat, "{answer:?}");
            assert_eq!(model.is_some(), sat);
            if let Some(model) = model {
                assert_eq!(model.symbols.len(), 2);
                assert_eq!(model.symbols[0].name, "x");
                assert_eq!(model.symbols[1].name, "y");
            } else {
                assert_eq!(answer, ScriptAnswer::Unsat);
            }
        }
    }
}

#[test]
fn literal_false_refutes_both_nonlinear_logics() {
    for logic in [RealSyntaxLogic::QfNia, RealSyntaxLogic::QfNra] {
        let (answer, model) = run(logic, "(assert false)");
        assert_eq!(answer, ScriptAnswer::Unsat);
        assert!(model.is_none());
    }
}

#[test]
fn shared_product_refutations_are_unsat_and_distinct_products_stay_apart() {
    let unsat = [
        "(declare-const x Int)(declare-const y Int)(assert (= (* x y) 6))(assert (= (* x y) 7))",
        "(declare-const x Int)(declare-const y Int)\
         (define-fun product ((a Int) (b Int)) Int (* a b))\
         (assert (> (* x y) 0))(assert (< (product x y) 0))",
        "(declare-const x Int)(declare-const y Int)\
         (assert (= (div x y) 1))(assert (= (div x y) 2))",
        "(declare-const x Int)(declare-const y Int)(assert (= x (- 2)))\
         (assert (= (- x) (ite (< y 0) (mod (* 9 y) 10) (div y 5))))(assert (> (* (- x) 5) 10))",
    ];
    for body in unsat {
        let (answer, model) = run(RealSyntaxLogic::QfNia, body);
        assert_eq!(answer, ScriptAnswer::Unsat, "{body}");
        assert!(model.is_none());
    }
    let (answer, model) = run(
        RealSyntaxLogic::QfNia,
        "(declare-const x Int)(declare-const y Int)(declare-const z Int)\
         (assert (= x 1))(assert (= y 1))(assert (= z 2))\
         (assert (= (* x y) 1))(assert (= (* x z) 2))",
    );
    assert_eq!(answer, ScriptAnswer::Sat);
    assert!(model.is_some());
    let (answer, model) = run(
        RealSyntaxLogic::QfNra,
        "(declare-const x Real)(declare-const y Real)(assert (= (* x y) 6))(assert (= (* x y) 7))",
    );
    assert_eq!(answer, ScriptAnswer::Unsat);
    assert!(model.is_none());
}

#[test]
fn integer_models_beyond_one_split_are_found_within_the_budget() {
    let (answer, model) = run(
        RealSyntaxLogic::QfNia,
        "(declare-const x10 Int)(declare-const x13 Int)(declare-const x18 Int)\
         (assert (and (= x13 2) (= (* (+ (ite (< (* x10 9) 0) (+ (div (* x10 9) 10) 1)\
          (div (* x10 9) 10)) (- 545656)) 1) x18)))(assert (not (distinct x13 2)))",
    );
    assert_eq!(answer, ScriptAnswer::Sat);
    assert!(model.is_some());
}

pub(super) fn originals_of(
    script: &str,
    logic: RealSyntaxLogic,
    control: &CheckControl,
) -> Originals {
    let limits = Limits::corpus();
    let mut meter = Meter {
        control,
        used: 0,
        bound: limits.work,
        bits: limits.bits,
    };
    let mut originals = Originals::new();
    let result = read_events(
        &mut script.as_bytes(),
        "test",
        logic,
        control,
        limits.work,
        |event, env, defs| {
            if let PreparedEvent::Assertion { ordinal, graph } = event {
                originals.append(&graph, &defs.graph, env, ordinal, &mut meter)?;
            }
            Ok::<(), int_lowering::Failure>(())
        },
    );
    assert!(result.result.is_ok());
    originals
}

#[test]
fn the_binding_accepts_the_abstraction_and_answers_unknown_at_its_limit() {
    let control = CheckControl::new(&CheckLimits::default());
    let originals = originals_of(
        "(set-logic QF_NIA)(declare-const x Int)(declare-const y Int)\
         (assert (= (* (+ x 1) y) 6))(assert (= (* (+ x 1) y) 8))(check-sat)",
        RealSyntaxLogic::QfNia,
        &control,
    );
    let limits = Limits::corpus();
    let mut meter = Meter {
        control: &control,
        used: 0,
        bound: limits.work,
        bits: limits.bits,
    };
    let script = abstraction(&originals, true, &mut meter, None)
        .unwrap()
        .script;
    for (bound, unsat) in [(limits.work, true), (1, false)] {
        let bind = |relaxed: &Originals, control: &CheckControl| {
            let limits = Limits {
                work: bound,
                ..limits
            };
            bind_relaxation(&originals, relaxed, &limits, control)
        };
        let row = int_lowering::run_relaxation(
            &mut script.as_bytes(),
            "test",
            RealSyntaxLogic::QfLia,
            Rc::new(CheckControl::new(&CheckLimits::default())),
            limits,
            Some(&bind),
        );
        assert_eq!(row.outcome == Outcome::Unsat, unsat, "{:?}", row.outcome);
        if !unsat {
            assert!(matches!(
                &row.outcome,
                Outcome::Refused(int_lowering::Refusal::RelaxationBinding { reason })
                    if reason.contains("Bound")
            ));
        }
    }
}

#[test]
fn one_fresh_variable_over_products_of_different_compound_factors_is_refused() {
    let control = CheckControl::new(&CheckLimits::default());
    let originals = originals_of(
        "(set-logic QF_NIA)(declare-const x Int)(declare-const y Int)\
         (assert (= (* (+ x 1) y) 6))(assert (= (* (+ x 2) y) 8))(check-sat)",
        RealSyntaxLogic::QfNia,
        &control,
    );
    let relaxed = |shared: bool| {
        let second = if shared { "t0" } else { "t1" };
        originals_of(
            &format!(
                "(set-logic QF_LIA)(declare-const t0 Int)(declare-const t1 Int)\
                 (assert (= t0 6))(assert (= {second} 8))(check-sat)"
            ),
            RealSyntaxLogic::QfLia,
            &control,
        )
    };
    assert_eq!(
        bind_relaxation(&originals, &relaxed(false), &Limits::corpus(), &control),
        Ok(())
    );
    assert!(matches!(
        bind_relaxation(&originals, &relaxed(true), &Limits::corpus(), &control),
        Err(int_lowering::Failure::Refused(
            int_lowering::Refusal::RelaxationBinding { reason }
        )) if reason.contains("SharedFresh")
    ));
}

#[test]
fn every_build_walks_the_binding_before_a_refutation_publishes() {
    use std::cell::Cell;
    use std::time::Duration;

    fn counted() -> (Rc<CheckControl>, Rc<Cell<usize>>) {
        let calls = Rc::new(Cell::new(0));
        let clock = calls.clone();
        let control = CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::from_secs(3600)),
                ..CheckLimits::default()
            },
            move || {
                clock.set(clock.get() + 1);
                Duration::ZERO
            },
        );
        (Rc::new(control), calls)
    }

    let script = "(set-logic QF_NIA)(declare-const x Int)(declare-const y Int)\
        (assert (= (* x y) 6))(assert (= (* x y) 7))(check-sat)";
    let (control, route) = counted();
    assert_eq!(
        check(script, RealSyntaxLogic::QfNia, control).0,
        ScriptAnswer::Unsat
    );

    let (control, unbound) = counted();
    let originals = originals_of(script, RealSyntaxLogic::QfNia, &control);
    let limits = Limits::corpus();
    let mut meter = Meter {
        control: &control,
        used: 0,
        bound: limits.work,
        bits: limits.bits,
    };
    let abstract_script = abstraction(&originals, true, &mut meter, None)
        .unwrap()
        .script;
    let row = int_lowering::run_relaxation(
        &mut abstract_script.as_bytes(),
        "abstraction",
        RealSyntaxLogic::QfLia,
        control.clone(),
        Limits {
            branches: ABSTRACTION_BRANCHES,
            ..limits
        },
        None,
    );
    assert_eq!(row.outcome, Outcome::Unsat);
    control.poll().unwrap();
    assert!(
        route.get() > unbound.get(),
        "route {} unbound {}",
        route.get(),
        unbound.get()
    );
}

#[test]
fn only_an_abstraction_refutation_publishes() {
    use crate::certify::real_eval::RealIncomplete;
    use crate::check_control::StopReason;
    assert!(publishes_refutation(&Outcome::Unsat));
    for outcome in [
        Outcome::CheckedSat,
        Outcome::Refused(int_lowering::Refusal::RelaxationBinding {
            reason: "test".into(),
        }),
        Outcome::ReaderRefused {
            kind: "test".into(),
            detail: "test".into(),
        },
        Outcome::Incomplete {
            stage: "integer-branches",
            bound: ABSTRACTION_BRANCHES,
        },
        Outcome::EvaluationIncomplete(RealIncomplete::NotSupported {
            node: 0,
            kind: K::Power,
        }),
        Outcome::Stopped(StopReason::TimedOut),
        Outcome::Defect("test".into()),
    ] {
        assert!(!publishes_refutation(&outcome), "{outcome:?}");
    }
}

#[test]
fn a_stop_at_publication_withholds_a_refutation() {
    use crate::check_control::StopReason;
    use std::cell::Cell;
    use std::time::Duration;

    fn clock(calls: Rc<Cell<usize>>, stop_at: usize) -> Rc<CheckControl> {
        Rc::new(CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::from_nanos(1)),
                ..CheckLimits::default()
            },
            move || {
                calls.set(calls.get() + 1);
                if calls.get() >= stop_at {
                    Duration::from_secs(1)
                } else {
                    Duration::ZERO
                }
            },
        ))
    }

    let script = "(set-logic QF_NIA)(declare-const x Int)(declare-const y Int)\
        (assert (= (* x y) 6))(assert (= (* x y) 7))(check-sat)";
    let calls = Rc::new(Cell::new(0));
    let (answer, _) = check(
        script,
        RealSyntaxLogic::QfNia,
        clock(calls.clone(), usize::MAX),
    );
    assert_eq!(answer, ScriptAnswer::Unsat);
    let final_poll = calls.get();
    let calls = Rc::new(Cell::new(0));
    let (answer, model) = check(
        script,
        RealSyntaxLogic::QfNia,
        clock(calls.clone(), final_poll),
    );
    assert_eq!(calls.get(), final_poll);
    assert_eq!(
        answer,
        ScriptAnswer::Unknown(format!("{:?}", StopReason::TimedOut))
    );
    assert!(model.is_none());
}

#[test]
fn a_refused_binding_leaves_a_refutation_unknown() {
    let refuse = |_: &Originals, _: &CheckControl| {
        Err(int_lowering::Failure::Refused(
            int_lowering::Refusal::RelaxationBinding {
                reason: "test".into(),
            },
        ))
    };
    let accept = |_: &Originals, _: &CheckControl| Ok(());
    let bindings: [(int_lowering::RelaxationBinding<'_>, bool); 2] =
        [(&refuse, false), (&accept, true)];
    for (binding, unsat) in bindings {
        let row = int_lowering::run_relaxation(
            &mut "(set-logic QF_LIA)(assert false)(check-sat)".as_bytes(),
            "test",
            RealSyntaxLogic::QfLia,
            Rc::new(CheckControl::new(&CheckLimits::default())),
            Limits::corpus(),
            Some(binding),
        );
        assert_eq!(row.outcome == Outcome::Unsat, unsat, "{:?}", row.outcome);
        if !unsat {
            assert!(matches!(
                row.outcome,
                Outcome::Refused(int_lowering::Refusal::RelaxationBinding { .. })
            ));
        }
    }
}

#[test]
fn near_parallel_integer_bands_publish_a_checked_refutation_without_a_model() {
    let (answer, model) = run(
        RealSyntaxLogic::QfNia,
        "(declare-const x Int)(declare-const y Int)\
         (assert (and (<= 0 (- (* 273000 x) (* 245001 y)))\
          (<= (- (* 273000 x) (* 245001 y)) 999)\
          (<= 1 (- (* 273001 x) (* 245000 y)))\
          (<= (- (* 273001 x) (* 245000 y)) 1000)))",
    );
    assert_eq!(answer, ScriptAnswer::Unsat);
    assert!(model.is_none());
}

#[test]
fn near_parallel_integer_bands_publish_a_model_checked_against_every_original() {
    let body = "(declare-const x Int)(declare-const y Int)\
         (assert (and (<= 0 (- (* 273000 x) (* 245001 y)))\
          (<= (- (* 273000 x) (* 245001 y)) 999)\
          (<= 1 (- (* 273001 x) (* 245000 y)))\
          (<= (- (* 273001 x) (* 245000 y)) 100000)))";
    let (answer, model) = run(RealSyntaxLogic::QfNia, body);
    assert_eq!(answer, ScriptAnswer::Sat);
    let control = CheckControl::new(&CheckLimits::default());
    let script = format!("(set-logic QF_NIA){body}(check-sat)");
    let originals =
        super::super::nonlinear_bounded::read_originals(&script, RealSyntaxLogic::QfNia, &control)
            .unwrap();
    let roots = RealRoots {
        assertions: originals.roots.clone().into(),
        assumptions: Box::new([]),
    };
    assert!(satisfies(
        &originals,
        &roots,
        &model.unwrap(),
        &Limits::corpus(),
        &control,
    ));
}

#[test]
fn variable_divisors_are_evaluated_exactly() {
    for (expression, expected) in [("(div x y)", 2), ("(mod x y)", 1)] {
        for (result, sat) in [(expected, true), (expected + 1, false)] {
            let (answer, model) = run(
                RealSyntaxLogic::QfNia,
                &format!(
                    "(declare-const x Int)(declare-const y Int)(assert (= x 7))\
                 (assert (= y 3))(assert (= {expression} {result}))"
                ),
            );
            assert_eq!(answer == ScriptAnswer::Sat, sat, "{answer:?}");
            assert_eq!(model.is_some(), sat);
        }
    }
    let (answer, _) = run(
        RealSyntaxLogic::QfNra,
        "(declare-const x Real)(declare-const y Real)(assert (= x 7))\
         (assert (= y 2))(assert (= (/ x y) 3.5))",
    );
    assert_eq!(answer, ScriptAnswer::Sat);
}

#[test]
fn zero_variable_divisors_choose_total_models() {
    for expression in ["(div x y)", "(mod x y)"] {
        let (answer, model) = run(
            RealSyntaxLogic::QfNia,
            &format!(
                "(declare-const x Int)(declare-const y Int)(assert (= y 0))\
             (assert (= {expression} 0))"
            ),
        );
        assert_eq!(answer, ScriptAnswer::Sat, "{answer:?}");
        assert!(model.is_some());
    }
}

#[test]
fn definitions_and_unused_operands_keep_their_original_values() {
    let (answer, model) = run(
        RealSyntaxLogic::QfNia,
        "(declare-const x Int)(declare-const y Int)\
         (define-fun square ((a Int)) Int (* a a))\
         (assert (= x 2))(assert (= (square x) 4))\
         (assert (= (let ((x y)) (* x x)) 0))",
    );
    assert_eq!(answer, ScriptAnswer::Sat);
    let model = model.unwrap();
    assert_eq!(model.symbols.len(), 2);
    assert!(matches!(&model.values[1], RealEvalValue::Int(value) if *value == 0));
}

#[test]
fn omitted_real_and_boolean_values_use_concrete_defaults() {
    let (answer, model) = run(
        RealSyntaxLogic::QfNra,
        "(declare-const t0 Real)(declare-const v0 Real)(declare-const b Bool)\
         (assert (= t0 2))\
         (assert (= (* (ite b v0 v0) (ite b v0 v0)) 0))",
    );
    assert_eq!(answer, ScriptAnswer::Sat);
    let model = model.unwrap();
    for (id, symbol) in model.symbols.iter().enumerate() {
        let value = &model.values[model.symbol_values[id].unwrap() as usize];
        match symbol.name.as_str() {
            "t0" => assert!(matches!(value, RealEvalValue::Real(value) if value.numerator() == &2)),
            "v0" => assert!(matches!(value, RealEvalValue::Real(value) if value.numerator() == &0)),
            "b" => assert!(matches!(value, RealEvalValue::Boolean(false))),
            name => panic!("unexpected symbol {name}"),
        }
    }
    assert_eq!(model.symbols.len(), 3);
}

#[test]
fn shared_nonlinear_terms_use_one_abstract_value() {
    let control = CheckControl::new(&CheckLimits::default());
    let limits = Limits::corpus();
    let mut meter = Meter {
        control: &control,
        used: 0,
        bound: limits.work,
        bits: limits.bits,
    };
    let mut originals = Originals::new();
    let script = "(set-logic QF_NIA)(declare-const x Int)(declare-const y Int)\
        (define-fun product ((a Int) (b Int)) Int (* a b))\
        (assert (> (* x y) 0))(assert (< (product x y) 0))(check-sat)";
    let result = read_events(
        &mut script.as_bytes(),
        "test",
        RealSyntaxLogic::QfNia,
        &control,
        limits.work,
        |event, env, defs| {
            if let PreparedEvent::Assertion { ordinal, graph } = event {
                originals.append(&graph, &defs.graph, env, ordinal, &mut meter)?;
            }
            Ok::<(), int_lowering::Failure>(())
        },
    );
    assert!(result.result.is_ok());
    let script = abstraction(&originals, true, &mut meter, None)
        .unwrap()
        .script;
    let row = int_lowering::run(
        &mut script.as_bytes(),
        "test",
        RealSyntaxLogic::QfLia,
        Rc::new(control),
        limits,
    );
    assert_eq!(row.outcome, Outcome::Unsat);
}

fn abstraction_text(script: &str, logic: RealSyntaxLogic) -> String {
    let control = CheckControl::new(&CheckLimits::default());
    let originals = originals_of(script, logic, &control);
    let limits = Limits::corpus();
    let mut meter = Meter {
        control: &control,
        used: 0,
        bound: limits.work,
        bits: limits.bits,
    };
    abstraction(&originals, logic.is_integer(), &mut meter, None)
        .unwrap()
        .script
}

#[test]
fn real_constant_composites_are_printed_as_their_value() {
    let text = abstraction_text(
        "(set-logic QF_NRA)(declare-const x Real)(declare-const y Real)\
         (assert (= y (* x (- (/ 3 2)))))(assert (= (* x (+ y 1)) 0.0))(check-sat)",
        RealSyntaxLogic::QfNra,
    );
    assert!(text.contains("() Real (- (/ 3.0 2.0)))"), "{text}");
    assert!(text.contains("() Real (+ v0 t"), "{text}");
    for definition in text.lines().filter(|line| line.starts_with("(define-fun")) {
        assert!(
            !definition.contains("(/ t") && !definition.contains("(- t"),
            "{text}"
        );
    }
}

#[test]
fn integer_constant_composites_keep_their_operators() {
    let text = abstraction_text(
        "(set-logic QF_NIA)(declare-const x Int)(declare-const y Int)\
         (assert (= y (* x (+ 1 2))))(check-sat)",
        RealSyntaxLogic::QfNia,
    );
    assert!(text.contains("() Int (+ t"), "{text}");
    assert!(!text.contains("() Int 3)"), "{text}");
}

#[test]
fn real_products_with_constant_composite_factors_reach_exact_evaluation() {
    let (answer, model) = run(
        RealSyntaxLogic::QfNra,
        "(declare-const skoX Real)(declare-const skoY Real)\
         (assert (let ((?v_0 (* skoX (- 1)))) (and (= skoX 2.0) (= skoY ?v_0)\
          (= (* skoX skoY) (- 4.0)) (<= (* skoY (+ 1 (* skoX ?v_0))) 10.0))))",
    );
    assert_eq!(answer, ScriptAnswer::Sat);
    assert!(model.is_some());
}

#[test]
fn refinement_lemmas_repair_spurious_products() {
    for body in [
        "(declare-const x Int)(declare-const y Int)(declare-const z Int)\
         (assert (= (* x y) 6))(assert (= (* x z) 8))(assert (> x 1))(assert (> y 1))",
        "(declare-const x Int)(declare-const y Int)\
         (assert (= (* (+ x 1) y) 6))(assert (= (* (+ x 2) y) 8))",
    ] {
        let (answer, model) = run(RealSyntaxLogic::QfNia, body);
        assert_eq!(answer, ScriptAnswer::Sat, "{body}");
        assert!(model.is_some());
    }
}

#[test]
fn refinement_lemmas_fix_a_variable_divisor_at_its_model_value() {
    let (answer, model) = run(
        RealSyntaxLogic::QfNia,
        "(declare-const x Int)(declare-const y Int)(assert (= y 3))\
         (assert (= (div x y) 4))(assert (> x 10))(assert (< x 20))",
    );
    assert_eq!(answer, ScriptAnswer::Sat);
    assert!(model.is_some());
}

#[test]
fn square_refutations_are_certified_on_both_numeric_lanes() {
    for logic in [RealSyntaxLogic::QfNia, RealSyntaxLogic::QfNra] {
        let numeric = if logic.is_integer() { "Int" } else { "Real" };
        let (answer, model) = run(
            logic,
            &format!("(declare-const x {numeric})(assert (= (* x x) (- 1)))"),
        );
        assert_eq!(answer, ScriptAnswer::Unsat);
        assert!(model.is_none());
    }
}

#[test]
fn linear_constant_products_and_nested_terms_remain_supported() {
    let (answer, _) = run(
        RealSyntaxLogic::QfNia,
        "(declare-const x Int)(declare-const y Int)\
         (assert (= x 2))(assert (= y 3))\
         (assert (= (* (+ 1 2) x) 6))(assert (= (* (* x y) x) 12))",
    );
    assert_eq!(answer, ScriptAnswer::Sat);
    let (answer, _) = run(
        RealSyntaxLogic::QfNia,
        "(declare-const x Int)(assert (= (* (+ 1 2) x) 6))",
    );
    assert_eq!(answer, ScriptAnswer::Sat);
}

#[test]
fn nonlinear_checks_never_authorize_an_unsat_core() {
    use crate::reader::{FormReader, ReadOutcome};
    for logic in ["QF_NIA", "QF_NRA"] {
        let mut script = super::super::script::ArithmeticScript::new(logic).unwrap();
        let mut reader = FormReader::new("test");
        reader.feed(b"(assert false)").unwrap();
        reader.finish();
        while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
            script.command(form);
        }
        let result = script.check_for_core(Rc::new(CheckControl::new(&CheckLimits::default())));
        assert_eq!(result.answer, ScriptAnswer::Unsat);
        assert!(!result.is_checked_unsat());
        assert!(result.seed.is_none());
        assert!(result.model.is_none());
    }
}

#[test]
fn unsupported_and_malformed_originals_leave_no_model() {
    for body in [
        "(declare-fun f (Int) Int)(assert (= (f 1) 2))",
        "(declare-const x Real)(assert (= x 1))",
        "(assert (",
    ] {
        let (answer, model) = run(RealSyntaxLogic::QfNia, body);
        assert!(matches!(answer, ScriptAnswer::Unknown(_)), "{answer:?}");
        assert!(model.is_none());
    }
}

#[test]
fn zero_divisors_use_coherent_total_interpretations() {
    for logic in [RealSyntaxLogic::QfNia, RealSyntaxLogic::QfNra] {
        let (operator, numeric) = if logic.is_integer() {
            ("div", "Int")
        } else {
            ("/", "Real")
        };
        for divisor in ["d", "0"] {
            let (answer, model) = run(
                logic,
                &format!(
                    "(declare-const d {numeric})(assert (= d 0))\
                 (assert (= ({operator} 5 {divisor}) 7))\
                 (assert (= ({operator} 6 {divisor}) 9))\
                 (assert (= ({operator} (+ 2 3) {divisor}) 7))\
                 (assert (= (ite true ({operator} 5 {divisor}) ({operator} 6 {divisor})) 7))"
                ),
            );
            assert_eq!(answer, ScriptAnswer::Sat, "{divisor}: {answer:?}");
            let model = model.unwrap();
            assert_eq!(model.exceptional.len(), 1);
            assert_eq!(model.exceptional[0].rows.len(), 2);
        }
    }
}

#[test]
fn a_stop_at_publication_withholds_a_true_model() {
    use crate::check_control::StopReason;
    use std::cell::Cell;
    use std::time::Duration;

    fn clock(calls: Rc<Cell<usize>>, stop_at: usize) -> Rc<CheckControl> {
        Rc::new(CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::from_nanos(1)),
                ..CheckLimits::default()
            },
            move || {
                calls.set(calls.get() + 1);
                if calls.get() >= stop_at {
                    Duration::from_secs(1)
                } else {
                    Duration::ZERO
                }
            },
        ))
    }

    let script = "(set-logic QF_NIA)(declare-const x Int)(declare-const y Int)\
        (assert (= x 2))(assert (= y 3))(assert (= (* x y) 6))(check-sat)";
    let calls = Rc::new(Cell::new(0));
    let (answer, _) = check(
        script,
        RealSyntaxLogic::QfNia,
        clock(calls.clone(), usize::MAX),
    );
    assert_eq!(answer, ScriptAnswer::Sat);
    let final_poll = calls.get();
    assert!(final_poll > 0);
    let calls = Rc::new(Cell::new(0));
    let (answer, model) = check(
        script,
        RealSyntaxLogic::QfNia,
        clock(calls.clone(), final_poll),
    );
    assert_eq!(calls.get(), final_poll);
    assert_eq!(
        answer,
        ScriptAnswer::Unknown(format!("{:?}", StopReason::TimedOut))
    );
    assert!(model.is_none());
}

#[test]
fn bound_real_relaxation_refutations_publish_unsat() {
    for body in [
        // One fresh product under two constant spellings of 3: (- 6.0 2.0 1.0) folds left.
        "(declare-const x Real)(declare-const y Real)\
         (assert (= (* x y (- 6.0 2.0 1.0)) 3.0))(assert (= (* x y 3.0) 4.0))",
        // Decimals, a folded negation and a numeral fraction, as the hybrid-system files write them.
        "(declare-const x Real)(declare-const y Real)\
         (assert (= (* (- 49.0) (* x y)) (/ 1 2)))(assert (>= (* x y) 0.1))",
    ] {
        let (answer, model) = run(RealSyntaxLogic::QfNra, body);
        assert_eq!(answer, ScriptAnswer::Unsat, "{body}");
        assert!(model.is_none());
    }
}

#[test]
fn satisfiable_real_scripts_never_answer_unsat() {
    for body in [
        "(declare-fun t0 () Real)(declare-fun v1 () Real)(assert (= (* t0 v1) 1.0))(assert (= t0 2.0))",
        "(declare-fun x () Real)(declare-fun y () Real)(assert (= (* x y) 6.0))(assert (= x 2.0))",
        "(declare-fun x () Real)(declare-fun y () Real)(declare-fun w () Real)(declare-fun z () Real)\
         (assert (= (/ x y) 1.0))(assert (= (/ w z) 2.0))(assert (= y 0.0))(assert (= z 0.0))",
        "(declare-fun x () Real)(declare-fun y () Real)\
         (assert (= (/ x 0.0) 1.0))(assert (= (/ y 0.0) 2.0))(assert (= (* x y) 0.0))",
        "(declare-fun x () Real)(assert (= (ite (> x 0.0) (* x x) (- (* x x))) (- 4.0)))",
        "(declare-fun x () Real)(assert (= (* x (/ 1.0 0.0)) 1.0))(assert (> x 0.0))",
        "(declare-fun x () Real)(declare-fun y () Real)\
         (assert (= (* x y 2.0) 6.0))(assert (= (* x y (+ 1.0 1.0)) 6.0))(assert (= x 1.0))",
        "(declare-fun x () Real)(declare-fun y () Real)\
         (assert (= (* x y) 0.1))(assert (= x (/ 1 3)))(assert (< y 0.4))",
        "(declare-fun x () Real)(declare-fun y () Real)(declare-fun z () Real)\
         (assert (distinct (* x y) (* x z)))(assert (> x 0.0))",
        "(declare-fun x () Real)(declare-fun y () Real)\
         (assert (>= (* x x) (* y y)))(assert (< x (- 1.0)))(assert (> y 0.5))",
        "(declare-fun x () Real)(declare-fun y () Real)\
         (assert (= (* (- 49.0) x y) (- 98.0)))(assert (= (* (- (/ 3 2)) x) (- 3.0)))",
        "(declare-fun x () Real)(declare-fun y () Real)(assert (= (/ x 0.0) (/ y 0.0)))(assert (distinct x y))",
        "(declare-fun x () Real)(declare-fun y () Real)(assert (= (* x y) (* y x)))(assert (= (* x y) 2.0))",
        "(declare-fun x () Real)(declare-fun y () Real)(declare-fun b () Bool)\
         (assert (ite b (> (* x (* y y)) 1.0) (< (* x y) 0.0)))(assert (not b))",
        "(declare-fun x () Real)(declare-fun y () Real)\
         (assert (= (/ x (- 1.0 1.0)) 1.0))(assert (= (/ y (- 1.0 1.0)) 2.0))",
        "(declare-fun x () Real)(declare-fun y () Real)\
         (assert (= (* x y) (/ 1 2)))(assert (= x (/ 1 4)))(assert (> y (/ 3 2)))",
    ] {
        let (answer, _) = run(RealSyntaxLogic::QfNra, body);
        assert_ne!(answer, ScriptAnswer::Unsat, "{body}");
    }
}

#[test]
fn a_real_refutation_stands_only_through_its_binding() {
    use std::cell::Cell;
    let unsat =
        "(set-logic QF_LRA)(declare-const x Real)(assert (< x 0.0))(assert (> x 0.0))(check-sat)";
    let sat = "(set-logic QF_LRA)(declare-const x Real)(assert (< x 0.0))(check-sat)";
    let calls = Cell::new(0);
    let refuse = |_: &Parsed, _: &Prepared, _: &CheckControl| {
        calls.set(calls.get() + 1);
        Err(Decision::Refused("test".into()))
    };
    let accept = |parsed: &Parsed, prepared: &Prepared, _: &CheckControl| {
        calls.set(calls.get() + 1);
        assert_eq!(prepared.graphs().len(), 2);
        assert!(!parsed.environment().symbols.is_empty());
        Ok(())
    };
    let decide = |script: &str, binding: RelaxationBinding<'_>| {
        decide_relaxation(
            &mut script.as_bytes(),
            Rc::new(CheckControl::new(&CheckLimits::default())),
            usize::MAX,
            binding,
        )
    };
    assert!(matches!(
        decide(unsat, &refuse),
        Err((Decision::Refused(reason), None)) if reason == "test"
    ));
    assert!(decide(unsat, &accept).is_ok());
    assert_eq!(calls.get(), 2);
    assert!(matches!(
        decide(sat, &refuse),
        Err((Decision::CheckedSat, Some(_)))
    ));
    assert_eq!(calls.get(), 2);
}

#[test]
fn every_build_walks_the_real_binding_before_a_refutation_publishes() {
    use std::cell::Cell;
    use std::time::Duration;

    fn counted() -> (Rc<CheckControl>, Rc<Cell<usize>>) {
        let calls = Rc::new(Cell::new(0));
        let clock = calls.clone();
        let control = CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::from_secs(3600)),
                ..CheckLimits::default()
            },
            move || {
                clock.set(clock.get() + 1);
                Duration::ZERO
            },
        );
        (Rc::new(control), calls)
    }

    let script = "(set-logic QF_NRA)(declare-const x Real)(declare-const y Real)\
        (assert (= (* x y) 6.0))(assert (= (* x y) 7.0))(check-sat)";
    let (control, route) = counted();
    assert_eq!(
        check(script, RealSyntaxLogic::QfNra, control).0,
        ScriptAnswer::Unsat
    );

    let (control, unbound) = counted();
    let originals = originals_of(script, RealSyntaxLogic::QfNra, &control);
    let limits = Limits::corpus();
    let mut meter = Meter {
        control: &control,
        used: 0,
        bound: limits.work,
        bits: limits.bits,
    };
    let abstract_script = abstraction(&originals, false, &mut meter, None)
        .unwrap()
        .script;
    let (decision, _) = decide_model(&mut abstract_script.as_bytes(), control.clone(), usize::MAX);
    #[cfg(feature = "certify")]
    assert!(matches!(decision, Decision::CheckedUnsat), "{decision:?}");
    #[cfg(not(feature = "certify"))]
    assert!(
        matches!(decision, Decision::UncertifiedUnsat),
        "{decision:?}"
    );
    control.poll().unwrap();
    assert!(
        route.get() > unbound.get(),
        "route {} unbound {}",
        route.get(),
        unbound.get()
    );
}

#[test]
fn a_stop_at_publication_withholds_a_real_refutation() {
    use crate::check_control::StopReason;
    use std::cell::Cell;
    use std::time::Duration;

    fn clock(calls: Rc<Cell<usize>>, stop_at: usize) -> Rc<CheckControl> {
        Rc::new(CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::from_nanos(1)),
                ..CheckLimits::default()
            },
            move || {
                calls.set(calls.get() + 1);
                if calls.get() >= stop_at {
                    Duration::from_secs(1)
                } else {
                    Duration::ZERO
                }
            },
        ))
    }

    let script = "(set-logic QF_NRA)(declare-const x Real)(declare-const y Real)\
        (assert (= (* x y) 6.0))(assert (= (* x y) 7.0))(check-sat)";
    let calls = Rc::new(Cell::new(0));
    let (answer, _) = check(
        script,
        RealSyntaxLogic::QfNra,
        clock(calls.clone(), usize::MAX),
    );
    assert_eq!(answer, ScriptAnswer::Unsat);
    let final_poll = calls.get();
    let calls = Rc::new(Cell::new(0));
    let (answer, model) = check(
        script,
        RealSyntaxLogic::QfNra,
        clock(calls.clone(), final_poll),
    );
    assert_eq!(calls.get(), final_poll);
    assert_eq!(
        answer,
        ScriptAnswer::Unknown(format!("{:?}", StopReason::TimedOut))
    );
    assert!(model.is_none());
}

#[test]
fn refinement_exhaustion_falls_back_to_the_model_search() {
    for body in [
        // Two meti-tarski files the refinement rounds leave spurious.
        "(declare-fun x6 () Real)(declare-fun x1 () Real)(declare-fun x5 () Real)\
         (assert (let ((x4 (* (- 1) x5)) (x2 (* (/ (- 157) 100) x6)) (x3 (* x6 (/ (- 3) 10))))\
         (and (>= x5 0) (and (and (not (>= x1 x6)) (and (and (and (not (<= x6 x5)) (not (<= x1 1)))\
         (not (>= x4 x6))) (not (<= x1 0)))) (not (>= (* x6 (* x6 (* x6 x4))) (* x1 (+ (* (+ (* (+\
         (* (+ x3 1) x1) x2) x1) (* (* x6 (+ x3 2)) x6)) x1) (* x6 (* x2 x6))))))))))",
        "(declare-fun x2 () Real)(declare-fun x3 () Real)(declare-fun x1 () Real)\
         (assert (and (and (and (>= x1 0) (<= x1 289)) (= (* x3 x3) (+ (* x2 (* (- 1) x2)) 1)))\
         (or (<= x1 0) (<= (* x2 (/ 3 13)) x3))))",
    ] {
        let (answer, model) = run(RealSyntaxLogic::QfNra, body);
        assert_eq!(answer, ScriptAnswer::Sat, "{body}");
        assert!(model.is_some());
    }
}

#[test]
fn a_searched_assignment_publishes_only_after_exact_evaluation() {
    let control = CheckControl::new(&CheckLimits::default());
    let originals = originals_of(
        "(set-logic QF_NRA)(declare-fun x () Real)(assert (> (/ 1.0 x) 0.0))(check-sat)",
        RealSyntaxLogic::QfNra,
        &control,
    );
    let zero = RealEvalValue::Real(RealRational::from_parts(0.into(), 1.into()));
    let sorts: Vec<RealSort> = originals.symbols.iter().map(|s| s.result_sort).collect();
    // The search proposes x = 0, where the quotient has no value and nothing is false yet.
    assert!(search::search(
        &originals.nodes,
        &originals.roots,
        &sorts,
        std::slice::from_ref(&zero),
        Limits::corpus().bits,
        &|_| true,
        &control
    )
    .is_some());
    let roots = RealRoots {
        assertions: originals.roots.clone().into(),
        assumptions: Box::new([]),
    };
    let last = model_of(&originals, vec![zero]);
    // With the factor cover already spent, the search alone answers.
    let (answer, model, _) = exhausted(
        &originals,
        &roots,
        &last,
        &Limits::corpus(),
        &control,
        false,
        &mut false,
        "spent".into(),
    );
    assert_eq!(answer, ScriptAnswer::Sat);
    let model = model.unwrap();
    assert!(matches!(&model.values[0], RealEvalValue::Real(value) if *value.numerator() > 0));
}

#[test]
fn a_later_incomplete_abstraction_still_searches_the_original_assertions() {
    for source in [
        r#"(set-logic QF_NRA)
(declare-fun x1 () Real)
(declare-fun x2 () Real)
(declare-fun x4 () Real)
(declare-fun x3 () Real)
(assert (and (and (= (+ (* x3 (* x1 x3)) (* x1 (- 1))) x2) (and (= x4 (+ (* (- 1) x2) (* x1 x1))) (and (<= x4 (/ 33 32)) (and (and (>= x2 (/ 3 2)) (and (>= x4 1) (and (>= x3 0) (>= x1 0)))) (<= x2 2))))) (not (>= (+ (* (/ 125 18) x3) (/ (- 295) 36)) x2))))
(check-sat)"#,
        r#"(set-logic QF_NRA)
(declare-fun x3 () Real)
(declare-fun x1 () Real)
(declare-fun x2 () Real)
(assert (and (and (not (<= x1 0)) (and (and (and (not (<= (+ (* (/ 1 2) x3) (/ (- 1) 10000000)) x2)) (not (<= x3 (/ 15707963 5000000)))) (not (<= (/ 31415927 10000000) x3))) (not (<= x2 0)))) (not (>= 0 (* x2 (* (+ (* (* (+ (/ (- 3) 2) (* (* (/ 1 2) x1) x1)) x1) x1) (* x2 (* x2 (+ (* x1 (* (/ 1 12) x1)) (* x2 (* x2 (+ (+ (* (* (/ (- 1) 240) x1) x1) (/ 1 720)) (* x2 (* (* (* (/ 1 13440) x1) x1) x2))))))))) x2))))))
(check-sat)"#,
        r#"(set-logic QF_NRA)
(declare-fun x1 () Real)
(declare-fun x3 () Real)
(declare-fun x2 () Real)
(assert (and (and (<= x3 0) (and (<= x3 (/ 5000 29)) (and (and (<= x3 75) (<= 0 x3)) (= (+ 1 (* (* x2 (- 1)) x2)) (* x1 x1))))) (<= (* (+ (* (+ (* x3 (+ (* x3 (+ (* (+ (* x3 (+ (* x1 (/ (- 352947) 97656250000000)) (* x2 (/ 2235331 122070312500000)))) (+ (* x1 (/ 151263 97656250000)) (* x2 (/ (- 957999) 122070312500)))) x3) (+ (* (/ 957999 488281250) x2) (* x1 (/ (- 151263) 390625000))))) (+ (* (/ 24696 390625) x1) (* (/ (- 625632) 1953125) x2)))) (+ (* x1 (/ (- 21168) 3125)) (* (/ 536256 15625) x2))) x3) (+ (* (/ (- 306432) 125) x2) (* (/ 12096 25) x1))) x3) (+ (* 17280 x1) (* (- 87552) x2)))))
(check-sat)"#,
        r#"(set-logic QF_NRA)
(declare-fun x2 () Real)
(declare-fun x3 () Real)
(declare-fun x1 () Real)
(assert (and (and (= (* x2 x2) (+ (* (* x3 (- 1)) x3) 1)) (and (>= x1 0) (<= x1 75))) (<= x2 (* x3 (/ 86400000 2025130727)))))
(check-sat)"#,
    ] {
        let (answer, model, _) = check_printed(
            source,
            RealSyntaxLogic::QfNra,
            Rc::new(CheckControl::new(&CheckLimits::default())),
        );
        assert_eq!(answer, ScriptAnswer::Sat, "{source}");
        assert!(model.is_some());
    }
}
pub(super) fn cancel_after_polls(after: usize) -> (CheckControl, crate::query::CancellationToken) {
    use std::cell::Cell;
    use std::time::Duration;

    let cancellation = crate::query::CancellationToken::new();
    let signal = cancellation.clone();
    let polls = Cell::new(0);
    let control = CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(Duration::MAX),
            cancellation: Some(cancellation.clone()),
        },
        move || {
            polls.set(polls.get() + 1);
            if polls.get() == after {
                signal.cancel();
            }
            Duration::ZERO
        },
    );
    (control, cancellation)
}

#[test]
fn sparse_positive_root_is_checked_against_side_conditions() {
    let mut terms = String::new();
    for i in 0..8 {
        for j in 0..8 {
            terms.push_str(&format!(" (* 1 1{}{})", " x".repeat(i), " y".repeat(j)));
        }
    }
    for (extra, accepted) in [("", true), ("(assert (< x 1))", false)] {
        let script = format!(
            "(set-logic QF_NRA)(declare-const x Real)(declare-const y Real)
            (assert (= (+ {terms}) (* x x x x x x x x)))
            (assert (> x 0))(assert (> y 0)){extra}(check-sat)"
        );
        let control = CheckControl::new(&CheckLimits::default());
        let originals = originals_of(&script, RealSyntaxLogic::QfNra, &control);
        assert_eq!(subtropical::point(&originals, &control).is_some(), accepted);
    }
}

#[test]
fn alternates_never_repeat_a_selected_symbol_across_clauses() {
    let body = "(declare-const x Real)(declare-const y Real)\
                (assert (= (* x x) 2.0))(assert (= (+ (* x x) (* y y)) 3.0))";
    let control = CheckControl::new(&CheckLimits::default());
    let originals = originals_of(
        &format!("(set-logic QF_NRA){body}(check-sat)"),
        RealSyntaxLogic::QfNra,
        &control,
    );
    let equalities = algebraic::equalities(&originals.nodes, &originals.roots, &control);
    let symbol = |name: &str| {
        originals
            .symbols
            .iter()
            .position(|s| s.name == name)
            .unwrap()
    };
    let uni_x = equalities
        .iter()
        .find(|e| e.univariate() && e.symbol as usize == symbol("x"))
        .unwrap();
    let y_binary = equalities
        .iter()
        .find(|e| !e.univariate() && e.symbol as usize == symbol("y"))
        .unwrap();
    let selected: Vec<&algebraic::Equality> = vec![uni_x, y_binary];
    let ordered = equalities.iter().collect::<Vec<_>>();
    let alternates = alternate_orientation(&selected, &ordered);
    for alternate in &alternates {
        let mut symbols: Vec<u32> = alternate.iter().map(|e| e.symbol).collect();
        symbols.sort_unstable();
        let count = symbols.len();
        symbols.dedup();
        assert_eq!(
            symbols.len(),
            count,
            "duplicate coordinate found: symbols {symbols:?}"
        );
    }
}

#[test]
fn a_duplicate_coordinate_never_publishes_a_model() {
    let body = "(declare-const x Real)(declare-const y Real)\
                (assert (= (* x x) 2.0))(assert (= (+ (* x x) (* y y)) 0.0))";
    let control = CheckControl::new(&CheckLimits::default());
    let originals = originals_of(
        &format!("(set-logic QF_NRA){body}(check-sat)"),
        RealSyntaxLogic::QfNra,
        &control,
    );
    let model = model_of(
        &originals,
        vec![
            RealEvalValue::Real(RealRational::from_parts(0.into(), 1.into()));
            originals.symbols.len()
        ],
    );
    let found = multiple_algebraic_point(
        &originals,
        &vec![RealSort::Real; originals.symbols.len()],
        &model,
        &Limits::corpus(),
        &control,
    );
    assert!(found.is_none(), "UNSAT case never publishes");
}

#[test]
fn a_valid_sat_case_publishes_an_exact_model() {
    let body = "(declare-const x Real)(declare-const y Real)\
                (assert (= (* x x) 2.0))(assert (= (+ (* x x) (* y y)) 3.0))";
    let control = CheckControl::new(&CheckLimits::default());
    let originals = originals_of(
        &format!("(set-logic QF_NRA){body}(check-sat)"),
        RealSyntaxLogic::QfNra,
        &control,
    );
    let model = model_of(
        &originals,
        vec![
            RealEvalValue::Real(RealRational::from_parts(0.into(), 1.into()));
            originals.symbols.len()
        ],
    );
    let (values, printed) = multiple_algebraic_point(
        &originals,
        &vec![RealSort::Real; originals.symbols.len()],
        &model,
        &Limits::corpus(),
        &control,
    )
    .expect("SAT case must publish");
    let names: Vec<&str> = [printed.name.as_str()]
        .into_iter()
        .chain(printed.additional.iter().map(|(name, _)| name.as_str()))
        .collect();
    assert_eq!(
        names.len(),
        originals.symbols.len(),
        "every symbol is printed"
    );
    let mut seen = std::collections::HashSet::new();
    for name in &names {
        assert!(seen.insert(name), "duplicate printed root symbol {name}");
    }
    assert!(
        !printed.text.is_empty() && printed.text.contains("(coeffs"),
        "printed root text is present"
    );
    for (_, text) in printed.additional.iter() {
        assert!(
            !text.is_empty() && text.contains("(coeffs"),
            "second printed root text is present"
        );
    }
    assert_eq!(
        values.len(),
        originals.symbols.len(),
        "one value per symbol"
    );
    let _model = model_of(&originals, values);
}
