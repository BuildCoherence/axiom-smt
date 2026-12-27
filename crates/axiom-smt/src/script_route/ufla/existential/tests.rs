use super::*;
use crate::query::{CancellationToken, CheckLimits};
use crate::reader::Syntax;

fn forms(source: &str) -> Vec<SExpr> {
    let mut reader = FormReader::new("test");
    reader.feed(source.as_bytes()).unwrap();
    reader.finish();
    let mut forms = Vec::new();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        forms.push(form.to_sexpr());
    }
    forms
}

fn driver(logic: &str, source: &str) -> Driver {
    let mut driver = Driver::new(logic).unwrap();
    let control = CheckControl::new(&CheckLimits::default());
    for form in forms(source) {
        driver
            .command(Syntax::from_tree(&form).root(), &control)
            .unwrap();
    }
    driver
}

fn control() -> Rc<CheckControl> {
    Rc::new(CheckControl::new(&CheckLimits::default()))
}

#[test]
fn overwritten_rows_supply_checked_array_instances() {
    let prefix = "(declare-fun a () (Array Int (Array Int Int)))(declare-const i Int)";
    for assertion in [
        "(not (exists ((r (Array Int Int))) (let ((j (select (select a i) 0)))\
         (= (select (store a j r) j) (select a j)))))",
        "(forall ((r (Array Int Int))) (not (= (select (store a i r) i) (select a i))))",
        "(forall ((r (Array Int Int))) (distinct (select (select (store a i r) i) 0)\
          (select (select a i) 0)))",
    ] {
        let mut driver = driver("ALIA", &format!("{prefix}(assert {assertion})"));
        assert_eq!(
            driver.check(control()).unwrap(),
            Decision::Unsat,
            "{assertion} {:?}",
            driver.reason()
        );
        assert_eq!(
            driver.unsat_level(),
            Some(super::super::UnsatEvidenceLevel::Lemma)
        );
        assert!(!driver.has_model());
    }
}

#[test]
fn quantified_reads_check_the_original_model_at_every_index() {
    let prefix = "(declare-const a (Array Int (Array Int Int)))\
                  (declare-const i Int)(declare-const j Int)";
    let assertion = "(assert (forall ((r (Array Int Int)))\
       (let ((b (store a i r))) (= (select (select b j) 3) 7))))";
    let mut d = driver(
        "ALIA",
        &format!("{prefix}(assert (not (= i j))){assertion}"),
    );
    assert_eq!(d.check(control()).unwrap(), Decision::Sat);
    let printed = d.model(&control()).unwrap();
    let check = |body: &str| {
        let input = forms(&format!("{prefix}{body}"));
        judge::array_quantifiers::check(&input, &printed, &control()).is_some()
    };
    assert!(check(assertion));
    // Updating the observed row can falsify the assertion even if the
    // one instance with the original row happens to satisfy it.
    assert!(!check(&assertion.replace("store a i", "store a j")));
    assert!(!check(&assertion.replace("((r ", "((i Int) (r ")));
    assert!(!check(&assertion.replace("7", "8")));
    assert!(!check("(assert (forall ((i Int)) (let ((j i)) (= j 0))))"));
    assert!(check(
        "(assert (forall ((i Int)) (or (not (= 3 4)) (= i 0))))"
    ));
    assert!(check(
        "(assert (forall ((r (Array Int Int)))\
       (= 7 (select (store r j 7) j))))"
    ));
}

#[test]
fn index_separation_only_supplies_checked_models() {
    let prefix = "(declare-const a (Array Int (Array Int Int)))\
                  (declare-const i Int)(declare-const j Int)(declare-const k Int)";
    let read = "(select (select (store (store a i r) k s) j) 3)";
    let quantifier = "forall ((r (Array Int Int)) (s (Array Int Int)))";
    let mut d = driver(
        "ALIA",
        &format!("{prefix}(assert ({quantifier} (= {read} 7)))"),
    );
    assert_eq!(d.check(control()).unwrap(), Decision::Sat);
    let model = d.model(&control()).unwrap();
    let guards = forms(&format!(
        "{prefix}(assert (and (distinct i j) (distinct k j)))"
    ));
    judge::judge(&guards.iter().collect::<Vec<_>>(), &model).unwrap();

    // With k = j the read always returns s[3], so the disjunction is
    // valid. Separating k and j would contradict the original equality.
    let mut same = driver(
        "ALIA",
        &format!(
            "{prefix}(assert (= k j))\
        (assert ({quantifier} (or (= {read} 7) (not (= (select s 3) 7)))))"
        ),
    );
    assert_ne!(same.check(control()).unwrap(), Decision::Unsat);
    assert!(same.unsat_level().is_none());
}

#[test]
fn array_instances_respect_polarity_sort_and_scope() {
    let prefix = "(declare-fun a () (Array Int (Array Int Int)))(declare-fun i () Int)";
    for assertion in [
        "(and (forall ((y Int)) true) (exists ((r (Array Int Int)))\
          (distinct (select (store a i r) i) (select a i))))",
        "(and (forall ((y Int)) true) (not (forall ((r (Array Int Int)))\
          (= (select (store a i r) i) (select a i)))))",
        "(not (exists ((r (Array Int Int))) (distinct (select (store a i r) i) r)))",
        "(forall ((a (Array Int Int))) (distinct (select a i) (select a i)))",
        "(forall ((r (Array Bool Int))) false)",
        "(forall ((i Int) (i Int)) false)",
    ] {
        let original = driver("ALIA", &format!("{prefix}(assert {assertion})"));
        assert!(
            array_instances::candidate(&original, &control()).is_none(),
            "{assertion}"
        );
    }
}

#[test]
fn nonlinear_function_counterexamples_use_private_witnesses() {
    for (logic, sort) in [("UFNIA", "Int"), ("UFNRA", "Real"), ("AUFNIRA", "Int")] {
        let mut driver = driver(
            logic,
            &format!(
                "(declare-const a {sort})(declare-fun f ({sort}) {sort})\
                 (assert (= a 2))(assert (= (f a) 4))\
                 (assert (not (forall ((x {sort})) (= (f x) (* x x)))))"
            ),
        );
        assert_eq!(
            driver.check(control()).unwrap(),
            Decision::Sat,
            "{logic}: {:?}",
            driver.reason()
        );
        assert_eq!(driver.unsat_level(), None);
        let printed = driver.model(&control()).unwrap();
        assert!(printed.contains("|f|"), "{printed}");
        assert!(!printed.contains("ufla!w"), "{printed}");
        assert_eq!(
            driver.model.as_ref().unwrap().1,
            [(
                "a".into(),
                if sort == "Int" {
                    "2".into()
                } else {
                    "2.0".into()
                }
            )]
        );
    }
}

#[test]
fn witness_names_do_not_capture_input_names_or_macro_parameters() {
    let mut driver = driver(
        "UFNIA",
        "(declare-const |ufla!w0| Int)(assert (= |ufla!w0| 7))\
         (define-fun square ((x Int)) Int (* x x))\
         (assert (not (forall ((|ufla!w1| Int) (x Int))\
           (= (square |ufla!w1|) (+ (* x x) 1)))))",
    );
    assert_eq!(driver.check(control()).unwrap(), Decision::Sat);
    let model = driver.model(&control()).unwrap();
    assert!(model.contains("|ufla!w0|"), "{model}");
    assert!(!model.contains("|ufla!w1|"), "{model}");
    assert_eq!(
        driver.model.as_ref().unwrap().1,
        [("ufla!w0".into(), "7".into())]
    );
}

#[test]
fn boolean_witnesses_and_multiple_assertions_are_checked() {
    let mut driver = driver(
        "UFNIA",
        "(declare-const a Int)(assert (= a 3))\
         (assert (not (forall ((x Int)) (= (* x x) a))))\
         (assert (not (forall ((p Bool)) p)))",
    );
    assert_eq!(
        driver.check(control()).unwrap(),
        Decision::Sat,
        "{:?}",
        driver.reason()
    );
    assert_eq!(driver.model.as_ref().unwrap().1, [("a".into(), "3".into())]);
}

#[test]
fn ground_refutations_and_universal_obligations_supply_no_model() {
    for source in [
        "(assert (not (forall ((x Int)) (= x x))))",
        "(assert (not (forall ((x Int)) (= (* x x) 2))))(assert false)",
        "(define-fun p ((x Int)) Bool (forall ((y Int)) (= x y)))\
         (assert (not (forall ((x Int)) (= (p x) (p (+ 0 x))))))",
    ] {
        let mut driver = driver("UFNIA", source);
        assert_eq!(
            driver.check(control()).unwrap(),
            Decision::Unsat,
            "{source}"
        );
        assert!(!driver.has_model());
        assert_eq!(
            driver.unsat_level(),
            Some(super::super::UnsatEvidenceLevel::Lemma)
        );
    }
    for (source, refutable) in [
        ("(assert (forall ((x Int)) (= x 0)))", true),
        ("(assert (not (exists ((x Int)) (= x 0))))", true),
        (
            "(assert (not (forall ((x Int)) (forall ((y Int)) (= x y)))))",
            false,
        ),
    ] {
        let mut driver = driver("UFNIA", source);
        assert_eq!(
            driver.check(control()).unwrap(),
            if cfg!(feature = "certify") && refutable {
                Decision::Unsat
            } else {
                Decision::Unknown
            },
            "{source}"
        );
        assert!(!driver.has_model());
        assert_eq!(driver.unsat_level(), None);
    }
}

#[test]
fn predicate_relaxation_cannot_publish_a_model_or_capture_witnesses() {
    let source = "(define-fun p () Bool (and true (forall ((y Int)) (= y y))))\
                  (assert p)(assert (not (forall ((x Int)) (or p (= x 0)))))";
    let original = driver("UFNIA", source);
    let (_, witnesses) = lower(&original, &control()).unwrap();
    assert!(refutation::prove(&original, &witnesses, &control()).is_some());
    for source in [
        "(define-fun p () Bool (forall ((y Int)) (= y y)))\
         (assert (not (forall ((x Int)) p)))",
        "(declare-const |ufla!w0| Int)(assert (= |ufla!w0| 0))\
         (assert (not (forall ((x Int)) (= x 0))))\
         (assert (not (forall ((x Int)) (distinct x 0))))",
        "(define-fun p () Bool (forall ((y Int)) y))\
         (assert p)(assert (not (forall ((x Int)) true)))",
    ] {
        let driver = driver("UFNIA", source);
        let (_, witnesses) = lower(&driver, &control()).unwrap();
        assert!(
            refutation::prove(&driver, &witnesses, &control()).is_none(),
            "{source}"
        );
    }
}

#[test]
fn malformed_or_unsupported_binders_supply_no_candidate() {
    for source in [
        "(assert (not (forall () true)))",
        "(assert (not (forall ((x Int) (x Int)) (= x 0))))",
        "(assert (not (forall ((x (Array Int Int))) (= x x))))",
        "(assert (not (forall ((x Unknown)) (= x x))))",
        "(assert (not (forall ((x Int Int)) (= x 0))))",
        "(assert (not (forall ((x Int)) (= x 0))) false)",
    ] {
        assert!(
            candidate(&driver("UFNIA", source), &control()).is_none(),
            "{source}"
        );
    }
}

#[test]
fn witness_models_follow_assertion_scopes_and_cancellation() {
    let mut driver = driver("UFNIA", "(declare-fun f (Int) Int)");
    driver.push(Some(1)).unwrap().unwrap();
    let form = forms("(assert (not (forall ((x Int)) (= (f x) (* x x)))))").remove(0);
    driver
        .command(Syntax::from_tree(&form).root(), &control())
        .unwrap();
    assert_eq!(driver.check(control()).unwrap(), Decision::Sat);
    let cancel = CancellationToken::new();
    cancel.cancel();
    let stopped = Rc::new(CheckControl::new(&CheckLimits {
        cancellation: Some(cancel),
        ..CheckLimits::default()
    }));
    assert_eq!(driver.check(stopped).unwrap(), Decision::Unknown);
    assert!(!driver.has_model());
    driver.pop(Some(1)).unwrap().unwrap();
    assert_eq!(driver.check(control()).unwrap(), Decision::Sat);
    assert!(!driver.model(&control()).unwrap().contains("ufla!w"));
}

#[test]
fn linear_routes_do_not_enter_the_nonlinear_witness_search() {
    for logic in ["ALIA", "QF_UFNIA"] {
        let mut driver = driver(logic, "(assert (not (forall ((x Int)) (= x 0))))");
        assert_eq!(driver.check(control()).unwrap(), Decision::Unknown);
        assert!(!driver.has_model());
    }
}

#[test]
fn existential_store_values_are_eliminated_under_both_polarities() {
    let declarations = "(declare-const a (Array Int Int))(declare-const b (Array Int Int))";
    for (body, answer) in [
        ("(exists ((v Int)) (= b (store a 0 v)))", Decision::Sat),
        (
            "(not (exists ((v Int)) (= (store a 0 v) b)))",
            Decision::Sat,
        ),
        (
            "(and (= b a) (not (exists ((v Int)) (= b (store a 0 v)))))",
            Decision::Unsat,
        ),
        (
            "(and (= (select a 1) 0) (= (select b 1) 1) (exists ((v Int)) (= b (store a 0 v))))",
            Decision::Unsat,
        ),
        (
            "(xor (exists ((v Int)) (= b (store a 0 v))) (exists ((w Int)) (= b (store a 0 w))))",
            Decision::Unsat,
        ),
        (
            "(let ((v 1)) (exists ((v Int)) (= b (store a 0 v))))",
            Decision::Sat,
        ),
    ] {
        let mut driver = driver("ALIA", &format!("{declarations}(assert {body})"));
        assert_eq!(
            driver.check(control()).unwrap(),
            answer,
            "{body}: {:?}",
            driver.reason()
        );
        if answer == Decision::Sat {
            let commands: Vec<_> = driver.levels.iter().flatten().collect();
            judge::judge(&commands, &driver.model(&control()).unwrap()).unwrap();
        } else {
            assert!(driver
                .unsat_level()
                .unwrap()
                .satisfies(super::super::REQUIRED_UNSAT_LEVEL));
        }
    }
}

#[test]
fn array_valued_existential_stores_preserve_nested_array_models() {
    let source = "(declare-const a (Array Int (Array Int Int)))\
        (declare-const b (Array Int (Array Int Int)))\
        (assert (exists ((v (Array Int Int))) (= b (store a 0 v))))\
        (assert (= (select (select b 0) 1) 3))";
    let mut driver = driver("ALIA", source);
    assert_eq!(
        driver.check(control()).unwrap(),
        Decision::Sat,
        "{:?}",
        driver.reason()
    );
    let commands: Vec<_> = driver.levels.iter().flatten().collect();
    judge::judge(&commands, &driver.model(&control()).unwrap()).unwrap();
}

#[test]
fn existential_store_dependencies_and_malformed_sorts_are_refused() {
    let declarations = "(declare-const a (Array Int Int))(declare-const b (Array Int Int))";
    for body in [
        "(exists ((v Int)) (= b (store a v v)))",
        "(exists ((v Int)) (= b (store (store a 1 v) 0 v)))",
        "(exists ((v (Array Int Int))) (= b (store a 0 v)))",
        "(exists ((v Int) (v Int)) (= b (store a 0 v)))",
        "(exists ((v Int)) (distinct b (store a 0 v)))",
        "(exists ((v Int)) (= b (|store| a 0 v)))",
    ] {
        let mut driver = driver("ALIA", &format!("{declarations}(assert {body})"));
        assert_eq!(
            driver.check(control()).unwrap(),
            Decision::Unknown,
            "{body}"
        );
        assert!(!driver.has_model());
    }
}

#[test]
fn original_existential_judge_rejects_a_false_claim_and_bad_binder_type() {
    let printed = "((define-fun a () (Array Int Int) ((as const (Array Int Int)) 0))\
        (define-fun b () (Array Int Int) (store ((as const (Array Int Int)) 0) 1 1)))";
    let source = forms(
        "(declare-const a (Array Int Int))\
        (declare-const b (Array Int Int))\
        (assert (exists ((v Int)) (= b (store a 0 v))))",
    );
    assert!(judge::judge(&source.iter().collect::<Vec<_>>(), printed).is_err());
    let printed = "((define-fun a () (Array Int Int) ((as const (Array Int Int)) 0))\
        (define-fun b () (Array Int Int) ((as const (Array Int Int)) 0)))";
    assert!(judge::judge(&source.iter().collect::<Vec<_>>(), printed).is_ok());
    let bad_sort = forms(
        "(declare-const a (Array Int Int))\
        (declare-const b (Array Int Int))\
        (assert (exists ((v (Array Int Int))) (= b (store a 0 v))))",
    );
    assert!(judge::judge(&bad_sort.iter().collect::<Vec<_>>(), printed).is_err());
}

#[cfg(feature = "certify")]
#[test]
fn witness_search_never_enters_the_equality_refutation_fallback() {
    for (logic, sort) in [
        ("ANIA", "Int"),
        ("AUFNIRA", "Int"),
        ("UFNIA", "Int"),
        ("UFNRA", "Real"),
    ] {
        let declaration = if logic == "ANIA" {
            "(declare-const a (Array Int Int))".to_owned()
        } else {
            format!("(declare-fun f ({sort}) {sort})")
        };
        let access = if logic == "ANIA" { "select a" } else { "f" };
        let original = driver(
            logic,
            &format!(
                "{declaration}\
                 (assert (forall ((y {sort})) (= ({access} y) 0)))\
                 (assert (not (forall ((x {sort})) (= ({access} x) 0))))"
            ),
        );
        let (result, calls) =
            super::super::equality_fallback::count_calls(|| candidate(&original, &control()));
        assert!(result.is_none(), "{logic}");
        assert_eq!(calls, 0, "{logic}");
        if matches!(logic, "ANIA" | "AUFNIRA") {
            let mut outer = original;
            let (result, calls) =
                super::super::equality_fallback::count_calls(|| outer.check(control()));
            let expected = if logic == "ANIA" {
                (Decision::Unknown, 0)
            } else {
                (Decision::Unsat, 1)
            };
            assert_eq!((result.unwrap(), calls), expected, "{logic}");
        }
    }
}

#[cfg(not(feature = "certify"))]
#[test]
fn default_quantified_arithmetic_has_no_equality_refutation_fallback() {
    for (logic, sort) in [("UFNIA", "Int"), ("UFNRA", "Real")] {
        let mut driver = driver(
            logic,
            &format!("(assert (forall ((x {sort})) (distinct x 5)))"),
        );
        assert_eq!(driver.check(control()).unwrap(), Decision::Unknown);
        assert!(!driver.has_model());
    }
}

#[test]
fn fresh_declarations_preserve_global_label_projection_positions() {
    let mut driver = driver(
        "UFNIA",
        "(assert (or true (! false :named p)))\
         (assert (not (forall ((x Int)) (= x 0))))",
    );
    driver.global_names.insert(0);
    assert_eq!(
        driver.check(control()).unwrap(),
        Decision::Sat,
        "{:?}",
        driver.reason()
    );
    assert!(!driver.model(&control()).unwrap().contains("ufla!w"));
}

#[test]
fn independent_witness_judgement_rejects_false_bodies_and_bad_values() {
    let source = vec![forms(
        "(declare-const a Int)(assert (= a 2))\
         (assert (not (forall ((x Int)) (= (* x x) a))))",
    )];
    let witnesses = vec![Witnesses {
        position: 2,
        symbols: vec!["w".into()],
    }];
    let printed = "((define-fun a () Int 2))";
    let values = HashMap::from([("w".into(), forms("0").remove(0))]);
    assert!(checked(&source, &witnesses, &values, printed, &control()).is_some());
    for value in ["true", "(/ 1.0 2.0)", "missing"] {
        let values = HashMap::from([("w".into(), forms(value).remove(0))]);
        assert!(checked(&source, &witnesses, &values, printed, &control()).is_none());
    }
    let source = vec![forms("(assert (not (forall ((x Int)) (= (* x x) 0))))")];
    let witnesses = vec![Witnesses {
        position: 0,
        symbols: vec!["w".into()],
    }];
    assert!(checked(&source, &witnesses, &values, "()", &control()).is_none());
    assert!(checked(&source, &witnesses, &HashMap::new(), "()", &control()).is_none());
}

#[test]
fn independent_witness_judgement_preserves_let_and_definition_scope() {
    let source = vec![forms(
        "(declare-const x Int)(assert (= x 5))\
         (define-fun f () Int x)\
         (assert (not (forall ((x Int)) (= f x))))\
         (assert (not (forall ((y Int)) (let ((y 2)) (= y 3)))))",
    )];
    let witnesses = vec![
        Witnesses {
            position: 3,
            symbols: vec!["w0".into()],
        },
        Witnesses {
            position: 4,
            symbols: vec!["w1".into()],
        },
    ];
    let values = HashMap::from([
        ("w0".into(), forms("0").remove(0)),
        ("w1".into(), forms("3").remove(0)),
    ]);
    assert!(checked(
        &source,
        &witnesses,
        &values,
        "((define-fun x () Int 5))",
        &control()
    )
    .is_some());
}

#[test]
fn independent_witness_judgement_rejects_wrong_positions_polarity_and_arity() {
    let values = HashMap::from([("w".into(), forms("0").remove(0))]);
    for source in [
        "(declare-const x Int)",
        "(assert true)",
        "(assert (not (exists ((x Int)) (= x 0))))",
        "(assert (not (forall ((x Int) (y Int)) (= x y))))",
    ] {
        let witnesses = vec![Witnesses {
            position: 0,
            symbols: vec!["w".into()],
        }];
        let levels = vec![forms(source)];
        assert!(
            checked(&levels, &witnesses, &values, "()", &control()).is_none(),
            "{source}"
        );
    }
    let source = vec![forms("(assert (not (forall ((x Int)) (= x 1))))")];
    let witnesses = vec![Witnesses {
        position: 1,
        symbols: vec!["w".into()],
    }];
    assert!(checked(&source, &witnesses, &values, "()", &control()).is_none());
    let witnesses = vec![
        Witnesses {
            position: 0,
            symbols: vec!["w".into()],
        },
        Witnesses {
            position: 0,
            symbols: vec!["w".into()],
        },
    ];
    assert!(checked(&source, &witnesses, &values, "()", &control()).is_none());
}

#[test]
fn independent_witness_judgement_rejects_a_universal_background() {
    let source = vec![forms(
        "(declare-fun f (Int) Int)\
         (assert (forall ((y Int)) (= (f y) 0)))\
         (assert (not (forall ((x Int)) (= (f x) 0))))",
    )];
    let witnesses = vec![Witnesses {
        position: 2,
        symbols: vec!["w".into()],
    }];
    let values = HashMap::from([("w".into(), forms("1").remove(0))]);
    assert!(checked(
        &source,
        &witnesses,
        &values,
        "((define-fun f ((arg Int)) Int 1))",
        &control(),
    )
    .is_none());
}

#[test]
fn independent_witness_judgement_rejects_duplicate_binders_at_matching_arity() {
    let source = vec![forms("(assert (not (forall ((x Int) (x Int)) (= x 1))))")];
    let witnesses = vec![Witnesses {
        position: 0,
        symbols: vec!["w0".into(), "w1".into()],
    }];
    let values = HashMap::from([
        ("w0".into(), forms("0").remove(0)),
        ("w1".into(), forms("0").remove(0)),
    ]);
    assert!(checked(&source, &witnesses, &values, "()", &control()).is_none());
}

#[test]
fn independent_witness_judgement_checks_sorts_when_the_body_is_false() {
    for (sort, valid, invalid) in [("Real", "0", "false"), ("Bool", "false", "0")] {
        let source = vec![forms(&format!(
            "(assert (not (forall ((x {sort})) false)))"
        ))];
        let witnesses = vec![Witnesses {
            position: 0,
            symbols: vec!["w".into()],
        }];
        let values = HashMap::from([("w".into(), forms(valid).remove(0))]);
        assert!(checked(&source, &witnesses, &values, "()", &control()).is_some());
        let values = HashMap::from([("w".into(), forms(invalid).remove(0))]);
        assert!(checked(&source, &witnesses, &values, "()", &control()).is_none());
    }
}

#[test]
fn independent_integer_witness_requires_an_integral_value() {
    let source = vec![forms("(assert (not (forall ((x Int)) false)))")];
    let witnesses = vec![Witnesses {
        position: 0,
        symbols: vec!["w".into()],
    }];
    let values = HashMap::from([("w".into(), forms("0").remove(0))]);
    assert!(checked(&source, &witnesses, &values, "()", &control()).is_some());
    let values = HashMap::from([("w".into(), forms("(/ 1.0 2.0)").remove(0))]);
    assert!(checked(&source, &witnesses, &values, "()", &control()).is_none());
}

#[test]
fn witness_admission_requires_a_direct_negated_universal_without_live_inner_quantifiers() {
    for (source, refutable) in [
        ("(assert (exists ((x Int)) (= x 0)))", false),
        (
            "(assert (and true (not (forall ((x Int)) (= x 0)))))",
            false,
        ),
        (
            "(assert (! (not (forall ((x Int)) (= x 0))) :named n))",
            false,
        ),
        (
            "(assert (not (forall ((x Int)) (exists ((y Int)) (= y x)))))",
            true,
        ),
        (
            "(define-fun p ((x Int)) Bool (forall ((y Int)) (= y x)))\
         (assert (not (forall ((x Int)) (p x))))",
            false,
        ),
    ] {
        let mut driver = driver("UFNIA", source);
        assert_eq!(
            driver.check(control()).unwrap(),
            if cfg!(feature = "certify") && refutable {
                Decision::Unsat
            } else {
                Decision::Unknown
            },
            "{source}",
        );
        assert!(!driver.has_model(), "{source}");
        let levels = vec![forms(source)];
        let witnesses = vec![Witnesses {
            position: levels[0].len() - 1,
            symbols: vec!["w".into()],
        }];
        let values = HashMap::from([("w".into(), forms("0").remove(0))]);
        assert!(
            checked(&levels, &witnesses, &values, "()", &control()).is_none(),
            "{source}",
        );
    }
}

#[test]
fn witness_model_projection_requires_every_unique_constant_definition() {
    let witnesses = vec![Witnesses {
        position: 0,
        symbols: vec!["w".into()],
    }];
    for printed in [
        "()",
        "true",
        "()()",
        "((declare-const w Int))",
        "((define-fun w ((x Int)) Int x))",
        "((define-fun w () Int 0)(define-fun w () Int 1))",
    ] {
        assert!(
            model(printed, &witnesses, &control()).is_none(),
            "{printed}"
        );
    }
    let (printed, values) = model(
        "((define-fun w () Int 0)(define-fun |original name| () Int 2))",
        &witnesses,
        &control(),
    )
    .unwrap();
    assert!(!printed.contains("define-fun w"));
    assert!(printed.contains("|original name|"));
    assert_eq!(values.len(), 1);
}
