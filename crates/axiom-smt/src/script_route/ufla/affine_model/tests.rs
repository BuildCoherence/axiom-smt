use super::*;
use crate::query::{CancellationToken, CheckLimits};
use crate::reader::{FormReader, ReadOutcome};

fn forms(source: &str) -> Vec<SExpr> {
    let mut reader = FormReader::new("affine model test");
    reader.feed(source.as_bytes()).unwrap();
    reader.finish();
    let mut forms = Vec::new();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        forms.push(form.to_sexpr());
    }
    forms
}

fn control() -> Rc<CheckControl> {
    Rc::new(CheckControl::new(&CheckLimits::default()))
}

fn script(commands: &[SExpr], real: bool) -> Script {
    super::super::term::ReadCache::with_boolean_arguments(real)
        .read(&[commands.to_vec()])
        .unwrap()
}

fn accepted(source: &str, real: bool) -> Model {
    accepted_in_mode(source, real, true)
}

fn accepted_in_mode(source: &str, real: bool, nonlinear: bool) -> Model {
    let commands = forms(source);
    let original = script(&commands, real);
    let roots = original.roots.clone();
    let size = original.arena.len();
    let model = candidate(
        &commands.iter().collect::<Vec<_>>(),
        &original,
        real,
        nonlinear,
        UnsatEvidenceLevel::Full,
        &control(),
    )
    .unwrap_or_else(|| panic!("no affine candidate: {source}"));
    let printed = super::super::model::print(&original, &model).unwrap();
    super::super::judge::judge(&commands.iter().collect::<Vec<_>>(), &printed).unwrap();
    assert_eq!(original.roots, roots);
    assert_eq!(original.arena.len(), size);
    model
}

#[test]
fn linear_array_models_restore_propagated_integer_constants() {
    let source = "(declare-const a (Array Int Int))(declare-const x Int)\
        (assert (= x 2))(assert (= (select a x) 9))\
        (assert (= (select (store a x 7) x) 7))";
    let model = accepted_in_mode(source, false, false);
    assert_eq!(
        values(
            source,
            false,
            &model,
            "x (select a 2) (select (store a x 7) 2)"
        ),
        [2, 9, 7].map(|n| Value::Number(Rational::from(n)))
    );
}

#[test]
fn linear_array_candidates_never_publish_refutations() {
    for source in [
        "(declare-const a (Array Int Int))(declare-const x Int)\
         (assert (= x 2))(assert (= (select (store a x 7) x) 8))",
        "(declare-const a (Array Int Int))(declare-const x Int)\
         (declare-fun f (Int) Int)(assert (= x 2))\
         (assert (= (f x) 3))(assert (= (f 2) 4))",
    ] {
        let commands = forms(source);
        let original = script(&commands, false);
        assert!(candidate(
            &commands.iter().collect::<Vec<_>>(),
            &original,
            false,
            false,
            UnsatEvidenceLevel::Full,
            &control(),
        )
        .is_none());
    }
}

fn values(source: &str, real: bool, model: &Model, terms: &str) -> Vec<Value> {
    let commands = forms(source);
    let printed = super::super::model::print(&script(&commands, real), model).unwrap();
    super::super::judge::evaluate(
        &commands.iter().collect::<Vec<_>>(),
        &printed,
        &forms(terms),
    )
    .unwrap()
}

#[test]
fn application_values_expose_affine_arithmetic_and_remain_in_the_model() {
    for (sort, real) in [("Int", false), ("Real", true)] {
        let source = format!(
            "(declare-const x {sort})(declare-const y {sort})\
             (declare-fun f ({sort}) {sort})(assert (= x 2))\
             (assert (= (f x) 3))(assert (= (* (f x) y) 12))"
        );
        let model = accepted(&source, real);
        assert_eq!(model.constants["x"], Value::Number(Rational::from(2)));
        assert_eq!(model.constants["y"], Value::Number(Rational::from(4)));
        assert_eq!(
            values(&source, real, &model, "(f 2) (f x)"),
            vec![Value::Number(Rational::from(3)); 2]
        );
    }
}

#[test]
fn applications_without_constant_declarations_keep_their_function_points() {
    let source = "(declare-fun f (Int) Int)(assert (= (f 0) 7))\
                  (assert (= (* (f 0) (f 0)) 49))";
    let model = accepted(source, false);
    assert_eq!(
        values(source, false, &model, "(f 0)"),
        [Value::Number(Rational::from(7))]
    );
}

#[test]
fn nested_application_points_propagate_independently_of_assertion_order() {
    for assertions in [
        "(assert (= (g 0) 2))(assert (= (f (g 0)) 3))",
        "(assert (= (f (g 0)) 3))(assert (= (g 0) 2))",
    ] {
        let source = format!(
            "(declare-fun f (Int) Int)(declare-fun g (Int) Int)\
             {assertions}(assert (= (* (f (g 0)) (f (g 0))) 9))"
        );
        let model = accepted(&source, false);
        assert_eq!(
            values(&source, false, &model, "(g 0) (f 2) (f (g 0))"),
            [2, 3, 3].map(|n| Value::Number(Rational::from(n)))
        );
    }
}

#[test]
fn application_only_chains_count_each_new_point_as_progress() {
    let mut source = String::from("(declare-fun f (Int) Int)");
    let mut term = String::from("0");
    for value in 1..=8 {
        term = format!("(f {term})");
        source.push_str(&format!("(assert (= {term} {value}))"));
    }
    source.push_str(&format!("(assert (= (* {term} {term}) 64))"));
    let model = accepted(&source, false);
    assert_eq!(
        values(&source, false, &model, &term),
        [Value::Number(Rational::from(8))]
    );
}

#[test]
fn rational_argument_aliases_share_one_application_value() {
    let source = "(declare-fun f (Real) Real)\
                  (assert (= (f (/ 1 3)) 6))(assert (= (f (/ 2 6)) 6))\
                  (assert (= (* (f (/ 4 12)) (f (/ 1 3))) 36))";
    let model = accepted(source, true);
    assert_eq!(
        values(source, true, &model, "(f (/ 1 3)) (f (/ 2 6))"),
        vec![Value::Number(Rational::from(6)); 2]
    );
    let source = "(declare-fun f (Real) Real)(assert (= (* 2 (f 0)) 1))";
    let model = accepted(source, true);
    assert_eq!(
        values(source, true, &model, "(f 0)"),
        [Value::Number(Rational::from((1, 2)))]
    );
}

#[test]
fn remaining_symbolic_calls_obey_congruence_with_retained_points() {
    let source = "(declare-const x Int)(declare-fun f (Int) Int)\
                  (assert (= (f 0) 3))(assert (= (f x) 7))";
    let model = accepted(source, false);
    assert_ne!(model.constants["x"], Value::Number(Rational::new()));
    assert_eq!(
        values(source, false, &model, "(f 0) (f x)"),
        [3, 7].map(|n| Value::Number(Rational::from(n)))
    );
}

#[test]
fn boolean_application_facts_select_numeric_function_values() {
    let source = "(declare-fun p (Bool) Bool)(declare-fun f (Int) Int)\
                  (assert (p true))(assert (not (p false)))\
                  (assert (= (f 0) (ite (p true) 7 9)))\
                  (assert (= (* (f 0) (f 0)) 49))";
    let model = accepted(source, false);
    assert_eq!(
        values(source, false, &model, "(p true) (p false) (f 0)"),
        [
            Value::Bool(true),
            Value::Bool(false),
            Value::Number(Rational::from(7))
        ]
    );
}

#[test]
fn application_points_keep_function_names_and_argument_order() {
    let source = "(declare-fun f (Int Int) Int)(declare-fun g (Int Int) Int)\
                  (assert (= (f 0 1) 7))(assert (= (f 1 0) 9))\
                  (assert (= (g 0 1) 2))(assert (= (* (f 0 1) (f 1 0)) 63))";
    let model = accepted(source, false);
    assert_eq!(
        values(source, false, &model, "(f 0 1) (f 1 0) (g 0 1)"),
        [7, 9, 2].map(|n| Value::Number(Rational::from(n)))
    );
}

#[test]
fn conditional_and_symbolic_applications_supply_no_unconditional_point() {
    for assertion in [
        "(assert (or (= (f 0) 3) (= (f 0) 5)))",
        "(assert (ite p (= (f 0) 3) (= (f 0) 5)))",
        "(assert (=> p (= (f 0) 3)))",
        "(assert (or true (= (f 0) 3)))",
        "(assert (= (f x) 3))",
    ] {
        let commands = forms(&format!(
            "(declare-const p Bool)(declare-const x Int)(declare-fun f (Int) Int){assertion}"
        ));
        assert!(normalized(&script(&commands, false), &control()).is_none());
    }
}

#[test]
fn conflicting_and_nonintegral_application_points_supply_no_model() {
    accepted("(declare-fun f (Int) Int)(assert (= (f 0) 7))", false);
    for source in [
        "(declare-fun f (Int) Int)(assert (= (f 0) 7))(assert (= (f (+ 0 0)) 8))",
        "(declare-fun f (Int) Int)(assert (= (* 2 (f 0)) 1))",
        "(declare-fun p (Int) Bool)(declare-fun f (Int) Int)\
         (assert (= (f 0) 7))(assert (p 0))(assert (not (p 0)))",
    ] {
        let commands = forms(source);
        let parent = control();
        assert!(candidate(
            &commands.iter().collect::<Vec<_>>(),
            &script(&commands, false),
            false,
            true,
            UnsatEvidenceLevel::Full,
            &parent,
        )
        .is_none());
        assert!(parent.poll().is_ok());
    }
}

#[test]
fn retaining_application_points_observes_its_work_control() {
    let commands = forms("(declare-fun f (Int) Int)");
    let mut original = script(&commands, false);
    let points = HashMap::from([(
        ("f".to_owned(), vec![Value::Number(Rational::new())]),
        Value::Number(Rational::from(7)),
    )]);
    let parent = control();
    let bounded = parent.within_work(1);
    assert!(retain_applications(&mut original, &points, &bounded).is_none());
    assert!(parent.poll().is_ok());
    retain_applications(&mut original, &points, &parent).unwrap();
    assert_eq!(original.roots.len(), 1);
}

#[test]
fn original_function_constraints_are_judged_after_point_restoration() {
    let source = "(declare-fun f (Int) Int)(assert (= (f 0) 7))";
    accepted(source, false);
    let commands = forms(source);
    let different = forms("(declare-fun f (Int) Int)(assert (= (f 0) 8))");
    assert!(candidate(
        &different.iter().collect::<Vec<_>>(),
        &script(&commands, false),
        false,
        true,
        UnsatEvidenceLevel::Full,
        &control(),
    )
    .is_none());
}

#[test]
fn affine_pins_merge_function_arguments_and_restore_model_constants() {
    for (sort, real) in [("Int", false), ("Real", true)] {
        let model = accepted(
            &format!(
                "(declare-const t {sort})(declare-const y {sort})\
                      (declare-fun f ({sort}) {sort})\
                      (assert (= (+ 10 (* (- 2) t)) 0))\
                      (assert (= (f t) 7))(assert (= (f 5) 7))\
                      (assert (= y (ite (< t 6) (* t 2) 999)))"
            ),
            real,
        );
        assert_eq!(model.constants["t"], Value::Number(Rational::from(5)));
        assert_eq!(model.constants["y"], Value::Number(Rational::from(10)));
    }
}

#[test]
fn exact_rational_and_chained_equalities_propagate_to_fixed_values() {
    let model = accepted(
        "(declare-const x Real)(assert (= (+ (/ 1 3) (* (- 2) x)) 0))",
        true,
    );
    assert_eq!(model.constants["x"], Value::Number(Rational::from((1, 6))));
    let model = accepted(
        "(declare-const x Int)(declare-const y Int)(declare-const z Int)\
         (assert (= x y))(assert (= y (+ z 2)))(assert (= z 3))",
        false,
    );
    assert_eq!(model.constants["x"], Value::Number(Rational::from(5)));
    assert_eq!(model.constants["y"], Value::Number(Rational::from(5)));
    assert_eq!(model.constants["z"], Value::Number(Rational::from(3)));
    let model = accepted("(declare-const x Real)(assert (= (/ x 2 3) 5))", true);
    assert_eq!(model.constants["x"], Value::Number(Rational::from(30)));
}

#[test]
fn cancellation_of_affine_coefficients_finds_the_remaining_variable() {
    let model = accepted(
        "(declare-const x Int)(declare-const y Int)\
         (assert (= (+ (* 3 x) (* (- 3) x) (* 2 y)) 14))",
        false,
    );
    assert_eq!(model.constants["y"], Value::Number(Rational::from(7)));
    let model = accepted(
        "(declare-const x Int)(declare-const y Int)(declare-const z Int)\
         (assert (= (+ (* (- x x) y) z) 7))",
        false,
    );
    assert_eq!(model.constants["z"], Value::Number(Rational::from(7)));
}

#[test]
fn shared_affine_subterms_accumulate_coefficients_once() {
    let commands = forms("(declare-const x Int)");
    let mut original = script(&commands, false);
    let variable = original.arena.intern(Node::Var("x".into()), Sort::Int);
    let mut doubled = variable;
    for _ in 0..128 {
        doubled = original
            .arena
            .intern(Node::App("+".into(), vec![doubled, doubled]), Sort::Int);
    }
    let mut expressions = Vec::new();
    for index in 0..original.arena.len() {
        expressions.push(affine(
            &original,
            Id::try_from(index).unwrap(),
            &expressions,
            &control(),
        ));
    }
    let expected = Rational::from(rug::Integer::from(1) << 128u32);
    assert_eq!(
        expressions[doubled as usize].as_ref().unwrap(),
        &Expression {
            terms: vec![(variable, Q::from_rug(expected))],
            constant: Q::from_rug(Rational::new()),
        }
    );
}

#[test]
fn expanding_constants_end_the_proposal_without_stopping_the_parent() {
    let commands = forms("(declare-const x Int)(assert (= x 5))");
    let mut original = script(&commands, false);
    let mut squared = original
        .arena
        .intern(Node::Number(Rational::from(2)), Sort::Int);
    let bits = IntegerSearchLimits::corpus().bits;
    for _ in 0..=bits.ilog2() {
        squared = original
            .arena
            .intern(Node::App("*".into(), vec![squared, squared]), Sort::Int);
    }
    let parent = control();
    assert!(normalized(&original, &parent).is_none());
    assert!(parent.poll().is_ok());
}

#[test]
fn boolean_facts_select_symbolic_branches_before_numeric_search() {
    for (value, expected) in [("true", 5), ("false", 9)] {
        let model = accepted(
            &format!(
                "(declare-const p Bool)(declare-const x Int)\
                      (assert (= p {value}))(assert (= x (ite p 5 9)))\
                      (assert (or false (and true (= (* x x) (* {expected} {expected})))))"
            ),
            false,
        );
        assert_eq!(model.constants["p"], Value::Bool(value == "true"));
        assert_eq!(
            model.constants["x"],
            Value::Number(Rational::from(expected))
        );
    }
}

#[test]
fn constant_guards_expose_only_the_asserted_branch() {
    for (guard, expected) in [("true", 5), ("false", 9)] {
        let model = accepted(
            &format!("(declare-const x Int)(assert (ite {guard} (= x 5) (= x 9)))"),
            false,
        );
        assert_eq!(
            model.constants["x"],
            Value::Number(Rational::from(expected))
        );
    }
    for source in [
        "(declare-const p Bool)(declare-const x Int)(assert (= x (ite p 5 5)))",
        "(declare-const x Int)(assert (= true (= x 5)))",
    ] {
        assert_eq!(
            accepted(source, false).constants["x"],
            Value::Number(Rational::from(5))
        );
    }
}

#[test]
fn disjunctions_and_unknown_guards_supply_no_unconditional_pin() {
    for source in [
        "(declare-const x Int)(assert (or (= x 5) (= x 9)))",
        "(declare-const x Int)(declare-const p Bool)(assert (=> p (= x 5)))",
        "(declare-const x Int)(declare-const p Bool)(assert (ite p (= x 5) (= x 9)))",
        "(declare-const p Bool)(assert p)",
        "(declare-const x Int)(assert (or true (= x 5)))",
        "(declare-const x Int)(declare-const y Int)(assert (= (* x y) 14))",
    ] {
        let commands = forms(source);
        assert!(
            normalized(&script(&commands, false), &control()).is_none(),
            "{source}"
        );
    }
    let commands =
        forms("(declare-const x Real)(declare-const y Real)(assert (= (/ x (+ y 1)) 2))");
    assert!(normalized(&script(&commands, true), &control()).is_none());
}

#[test]
fn fractional_integer_values_and_conflicting_pins_are_not_candidates() {
    for source in [
        "(declare-const x Int)(assert (= (* 2 x) 1))",
        "(declare-const x Int)(assert (= x 1))(assert (= x 2))",
        "(declare-const x Int)(assert (= x 1))(assert false)",
        "(declare-const x Int)(assert (and false (= x 5)))",
        "(declare-const x Int)(declare-const p Bool)(assert (= x 1))(assert p)(assert (not p))",
    ] {
        let commands = forms(source);
        let original = script(&commands, false);
        assert!(
            candidate(
                &commands.iter().collect::<Vec<_>>(),
                &original,
                false,
                true,
                UnsatEvidenceLevel::Full,
                &control(),
            )
            .is_none(),
            "{source}"
        );
    }
}

#[test]
fn zero_divisor_values_are_kept_in_the_candidate_model() {
    let model = accepted(
        "(declare-const x Real)(assert (= x 5.0))(assert (= (/ x 0.0) 7.0))",
        true,
    );
    assert_eq!(model.constants["x"], Value::Number(Rational::from(5)));
    assert!(!model.exceptional.is_empty());
}

#[test]
fn inconsistent_function_observations_supply_no_model() {
    accepted(
        "(declare-const x Int)(declare-fun f (Int) Int)(assert (= x 5))\
         (assert (= (f x) 7))(assert (= (f 5) 7))",
        false,
    );
    let commands = forms(
        "(declare-const x Int)(declare-fun f (Int) Int)(assert (= x 5))\
         (assert (= (f x) 7))(assert (= (f 5) 8))",
    );
    let original = script(&commands, false);
    let parent = control();
    assert!(candidate(
        &commands.iter().collect::<Vec<_>>(),
        &original,
        false,
        true,
        UnsatEvidenceLevel::Full,
        &parent,
    )
    .is_none());
    assert!(parent.poll().is_ok());
}

#[test]
fn declared_arithmetic_names_are_not_folded_as_builtins() {
    for operator in ["+", "*", "-"] {
        let model = accepted(
            &format!(
                "(declare-const x Int)(declare-fun |{operator}| (Int Int) Int)\
                      (assert (= x 5))(assert (= (|{operator}| 2 x) 77))"
            ),
            false,
        );
        assert_eq!(model.constants["x"], Value::Number(Rational::from(5)));
        assert!(model.functions.contains_key(operator));
    }
}

#[test]
fn the_original_judge_rejects_a_model_of_different_commands() {
    let commands = forms("(declare-const x Int)(assert (= x 5))");
    let different = forms("(declare-const x Int)(assert (= x 6))");
    accepted("(declare-const x Int)(assert (= x 5))", false);
    assert!(candidate(
        &different.iter().collect::<Vec<_>>(),
        &script(&commands, false),
        false,
        true,
        UnsatEvidenceLevel::Full,
        &control(),
    )
    .is_none());
}

#[test]
fn stopped_analysis_has_no_candidate_and_does_not_poison_its_parent() {
    let commands = forms("(declare-const x Int)(assert (= x 5))");
    let original = script(&commands, false);
    let cancellation = CancellationToken::new();
    cancellation.cancel();
    let stopped = Rc::new(CheckControl::new(&CheckLimits {
        cancellation: Some(cancellation),
        ..CheckLimits::default()
    }));
    assert!(candidate(
        &commands.iter().collect::<Vec<_>>(),
        &original,
        false,
        true,
        UnsatEvidenceLevel::Full,
        &stopped
    )
    .is_none());
    let parent = control();
    let bounded = Rc::new(parent.within_work(1));
    assert!(candidate(
        &commands.iter().collect::<Vec<_>>(),
        &original,
        false,
        true,
        UnsatEvidenceLevel::Full,
        &bounded
    )
    .is_none());
    assert!(parent.poll().is_ok());
}

#[test]
fn linear_routes_do_not_try_affine_model_proposals() {
    let commands = forms("(declare-const x Int)(assert (= x 5))");
    assert!(candidate(
        &commands.iter().collect::<Vec<_>>(),
        &script(&commands, false),
        false,
        false,
        UnsatEvidenceLevel::Full,
        &control(),
    )
    .is_none());
}
