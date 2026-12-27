use super::*;
use crate::query::{CancellationToken, CheckLimits};
use crate::reader::{FormReader, ReadOutcome, SExpr};
use crate::script_route::ufla::Driver;
use crate::script_route::{Decision, ScriptDriver};
use std::time::Duration;

fn control() -> Rc<CheckControl> {
    Rc::new(CheckControl::new(&CheckLimits::default()))
}

#[test]
fn first_refinement_keeps_time_for_an_existing_refutation() {
    for timeout in [None, Some(Duration::from_secs(60))] {
        let elapsed = Rc::new(std::cell::Cell::new(Duration::ZERO));
        let clock = elapsed.clone();
        let control = CheckControl::with_test_clock(
            &CheckLimits {
                timeout,
                ..CheckLimits::default()
            },
            move || clock.get(),
        );
        let first = super::super::super::head_control(&control, usize::MAX);
        elapsed.set(Duration::from_millis(29_999));
        assert_eq!(first.poll(), Ok(()));
        assert_eq!(control.poll(), Ok(()));
    }
}

#[test]
fn first_refinement_expiry_keeps_the_long_check_usable() {
    let elapsed = Rc::new(std::cell::Cell::new(Duration::ZERO));
    let clock = elapsed.clone();
    let control = CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(Duration::from_secs(1_200)),
            ..CheckLimits::default()
        },
        move || clock.get(),
    );
    let first = super::super::super::head_control(&control, usize::MAX);
    elapsed.set(Duration::from_millis(599_999));
    assert_eq!(first.poll(), Ok(()));
    elapsed.set(Duration::from_secs(600));
    assert_eq!(
        first.poll(),
        Err(crate::check_control::StopReason::TimedOut)
    );
    assert_eq!(control.poll(), Ok(()));
}

#[test]
fn first_refinement_respects_the_remaining_parent_time() {
    let elapsed = Rc::new(std::cell::Cell::new(Duration::from_secs(90)));
    let clock = elapsed.clone();
    let control = CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(Duration::from_secs(100)),
            ..CheckLimits::default()
        },
        move || clock.get(),
    );
    let first = super::super::super::head_control(&control, usize::MAX);
    elapsed.set(Duration::from_millis(94_999));
    assert_eq!(first.poll(), Ok(()));
    elapsed.set(Duration::from_secs(95));
    assert_eq!(
        first.poll(),
        Err(crate::check_control::StopReason::TimedOut)
    );
    assert_eq!(control.poll(), Ok(()));
    elapsed.set(Duration::from_secs(100));
    assert_eq!(
        control.poll(),
        Err(crate::check_control::StopReason::TimedOut)
    );
}

#[test]
fn combined_search_keeps_three_quarters_of_the_remaining_time() {
    let elapsed = Rc::new(std::cell::Cell::new(Duration::from_secs(60)));
    let clock = elapsed.clone();
    let control = CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(Duration::from_secs(100)),
            ..CheckLimits::default()
        },
        move || clock.get(),
    );
    let combined = super::super::super::combination_control(&control, usize::MAX);
    elapsed.set(Duration::from_millis(69_999));
    assert_eq!(combined.poll(), Ok(()));
    elapsed.set(Duration::from_secs(70));
    assert_eq!(
        combined.poll(),
        Err(crate::check_control::StopReason::TimedOut)
    );
    assert_eq!(control.poll(), Ok(()));
}

#[test]
fn combined_search_expiry_keeps_the_head_fallback_usable() {
    let elapsed = Rc::new(std::cell::Cell::new(Duration::ZERO));
    let clock = elapsed.clone();
    let control = Rc::new(CheckControl::with_test_clock(
        &CheckLimits::default(),
        move || clock.get(),
    ));
    let combined = super::super::super::combination_control(&control, 0);
    assert_eq!(
        combined.poll(),
        Err(crate::check_control::StopReason::ResourceExhausted(
            crate::check_control::ResourceKind::Steps
        ))
    );
    assert_eq!(control.poll(), Ok(()));
    let (mut script, _) = script(&format!("{DECLARATIONS}{CONTRADICTION}"), false);
    assert!(solve(&mut script, &Rc::new(combined)).is_err());
    assert!(matches!(
        super::super::solve(&mut script, false, false, UnsatEvidenceLevel::Lemma, &control),
        super::super::Outcome::Unsat(level) if level.satisfies(UnsatEvidenceLevel::Lemma)
    ));
}

fn forms(source: &str) -> Vec<SExpr> {
    let mut reader = FormReader::new("combination test");
    reader.feed(source.as_bytes()).unwrap();
    reader.finish();
    let mut forms = Vec::new();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        forms.push(form.to_sexpr());
    }
    forms
}

fn script(source: &str, real: bool) -> (Script, Vec<SExpr>) {
    let forms = forms(source);
    let script = super::super::super::term::ReadCache::with_boolean_arguments(real)
        .read(std::slice::from_ref(&forms))
        .unwrap();
    (script, forms)
}

fn sat(source: &str, real: bool) {
    let (mut script, forms) = script(source, real);
    assert!(eligible(&script));
    let Candidate::Sat(model) = solve(&mut script, &control()).unwrap() else {
        panic!("a satisfiable source was refuted");
    };
    let printed = super::super::super::model::print(&script, &model).unwrap();
    let commands = forms.iter().collect::<Vec<_>>();
    super::super::super::judge::judge(&commands, &printed).unwrap();
}

fn predicate_values(source: &str, real: bool, terms: &str) -> Vec<Value> {
    let (original, commands) = script(source, real);
    assert!(!eligible(&original));
    let roots = original.roots.clone();
    let count = original.arena.len();
    let commands = commands.iter().collect::<Vec<_>>();
    let model = predicate_candidate(&commands, &original, &control())
        .unwrap_or_else(|| panic!("no predicate model: {source}"));
    let printed = super::super::super::model::print(&original, &model).unwrap();
    super::super::super::judge::judge(&commands, &printed).unwrap();
    assert_eq!(original.roots, roots);
    assert_eq!(original.arena.len(), count);
    super::super::super::judge::evaluate(&commands, &printed, &forms(terms)).unwrap()
}

#[test]
fn predicate_truths_follow_shared_numeric_arguments_in_models() {
    for (sort, real) in [("Int", false), ("Real", true)] {
        let source = format!(
            "(declare-const a {sort})(declare-const b {sort})(declare-fun p ({sort}) Bool)\
             (assert (= a 0))(assert (= b 1))(assert (p a))(assert (not (p b)))"
        );
        assert_eq!(
            predicate_values(&source, real, "(p 0) (p 1)"),
            vec![Value::Bool(true), Value::Bool(false)]
        );
    }
}

#[test]
fn predicate_arguments_used_only_in_calls_still_share_arithmetic_values() {
    let source = "(declare-const a Int)(declare-const b Int)(declare-fun p (Int) Bool)\
                  (assert (p a))(assert (not (p b)))";
    assert_eq!(
        predicate_values(source, false, "(p a) (p b)"),
        vec![Value::Bool(true), Value::Bool(false)]
    );
}

#[test]
fn predicates_and_numeric_functions_keep_distinct_function_identities() {
    let source = "(declare-const a Int)(declare-fun p (Int) Bool)\
                  (declare-fun q (Int) Bool)(declare-fun f (Int) Int)\
                  (assert (p a))(assert (not (q a)))(assert (= (f a) 7))";
    assert_eq!(
        predicate_values(source, false, "(p a) (q a) (f a)"),
        vec![
            Value::Bool(true),
            Value::Bool(false),
            Value::Number(Rational::from(7))
        ]
    );
}

#[test]
fn predicate_arguments_include_nested_numeric_applications() {
    let source = "(declare-const a Int)(declare-const b Int)(declare-fun p (Int) Bool)\
                  (declare-fun g (Int) Int)(assert (= (g a) 0))(assert (= (g b) 1))\
                  (assert (p (g a)))(assert (not (p (g b))))";
    assert_eq!(
        predicate_values(source, false, "(p (g a)) (p (g b))"),
        vec![Value::Bool(true), Value::Bool(false)]
    );
}

#[test]
fn predicate_truth_selects_numeric_ite_values() {
    for (sort, real) in [("Int", false), ("Real", true)] {
        let source = format!(
            "(declare-const a {sort})(declare-const y {sort})(declare-fun p ({sort}) Bool)\
             (assert (p a))(assert (= y (ite (p a) 3 7)))"
        );
        assert_eq!(
            predicate_values(&source, real, "y (p a)"),
            vec![Value::Number(Rational::from(3)), Value::Bool(true)]
        );
    }
}

#[test]
fn predicate_refutations_and_integrality_failures_supply_no_candidate() {
    for source in [
        "(declare-const a Int)(declare-const b Int)(declare-fun p (Int) Bool)\
         (assert (= a b))(assert (p a))(assert (not (p b)))",
        "(declare-const a Int)(declare-const b Int)(declare-fun p (Int) Bool)\
         (assert (= a (+ b 1)))(assert (p a))(assert (not (p (+ b 1))))",
        "(declare-const a Int)(declare-fun p (Int) Bool)(assert (= (* 2 a) 1))(assert (p a))",
    ] {
        let (mut original, commands) = script(source, false);
        let parent = control();
        assert!(solve_with_predicates(&mut original.clone(), &parent, true).is_err());
        assert!(
            predicate_candidate(&commands.iter().collect::<Vec<_>>(), &original, &parent).is_none()
        );
        assert!(solve(&mut original, &parent).is_err());
        assert!(parent.poll().is_ok());
    }
}

#[test]
fn predicate_models_require_the_original_commands_and_a_live_control() {
    let source = "(declare-const a Int)(declare-fun p (Int) Bool)(assert (p a))";
    let (original, commands) = script(source, false);
    assert!(matches!(
        solve_with_predicates(&mut original.clone(), &control(), true),
        Ok(Candidate::Sat(_))
    ));
    assert!(
        predicate_candidate(&commands.iter().collect::<Vec<_>>(), &original, &control()).is_some()
    );
    for assertions in [
        "(assert (not (p a)))",
        "(assert (p a))(assert false)",
        "(assert (p a))(assert (forall ((x Int)) (p x)))",
    ] {
        let commands = forms(&format!(
            "(declare-const a Int)(declare-fun p (Int) Bool){assertions}"
        ));
        assert!(
            predicate_candidate(&commands.iter().collect::<Vec<_>>(), &original, &control())
                .is_none()
        );
    }
    let parent = control();
    let stopped = Rc::new(parent.within_work(0));
    assert!(
        predicate_candidate(&commands.iter().collect::<Vec<_>>(), &original, &stopped).is_none()
    );
    assert!(parent.poll().is_ok());
}

#[test]
fn predicate_candidates_preserve_unsupported_lowering_fallbacks() {
    for source in [
        "(declare-const a Int)(declare-fun p (Int) Bool)(assert (p (* a a)))",
        "(declare-const a Int)(declare-fun p (Int) Bool)(assert (p (mod a 0)))",
        "(declare-const a Bool)(declare-fun p (Bool) Bool)(assert (p a))",
    ] {
        let (original, commands) = script(source, false);
        let parent = control();
        assert!(
            predicate_candidate(&commands.iter().collect::<Vec<_>>(), &original, &parent).is_none()
        );
        assert!(parent.poll().is_ok());
    }
}

#[test]
fn predicate_arguments_preserve_exact_signed_fractional_values() {
    let source = "(declare-const a Real)(declare-fun p (Real) Bool)\
                  (assert (= a 1))(assert (p (- a)))(assert (not (p (/ a 2))))";
    assert_eq!(
        predicate_values(source, true, "(p (- 1)) (p (/ 1 2))"),
        vec![Value::Bool(true), Value::Bool(false)]
    );
}

#[test]
fn constant_modulus_arguments_supply_checked_predicate_models() {
    let source = "(declare-const a Int)(declare-fun p (Int) Bool)(assert (p (mod a 3)))";
    assert_eq!(
        predicate_values(source, false, "(p (mod a 3))"),
        vec![Value::Bool(true)]
    );
}

#[test]
fn integer_division_models_follow_euclidean_signs_and_unit_divisors() {
    for (numerator, divisor, quotient, remainder) in [
        ("(- 7)", "3", -3, 2),
        ("7", "(- 3)", -2, 1),
        ("(- 7)", "(- 3)", 3, 2),
        ("7", "3", 2, 1),
        ("0", "(- 3)", 0, 0),
        ("7", "1", 7, 0),
        ("(- 7)", "(- 1)", 7, 0),
    ] {
        let source = format!(
            "(declare-const x Int)(declare-const q Int)(declare-const r Int)\
             (declare-fun p (Int) Bool)(assert (= x {numerator}))\
             (assert (= q (div x {divisor})))(assert (= r (mod x {divisor})))(assert (p q))"
        );
        assert_eq!(
            predicate_values(&source, false, "q r"),
            vec![
                Value::Number(Rational::from(quotient)),
                Value::Number(Rational::from(remainder)),
            ],
            "{source}"
        );
    }
}

#[test]
fn integer_division_extracts_affine_coefficients_before_the_residual() {
    let source = "(declare-const x Int)(declare-const y Int)\
        (declare-const q Int)(declare-const r Int)(declare-fun p (Int) Bool)\
        (assert (= x (- 4)))(assert (= y 7))\
        (assert (= q (div (+ (* 6 x) (* (- 3) y) 2) 3)))\
        (assert (= r (mod (+ (* 6 x) (* (- 3) y) 2) 3)))(assert (p q))";
    assert_eq!(
        predicate_values(source, false, "q r"),
        vec![
            Value::Number(Rational::from(-15)),
            Value::Number(Rational::from(2))
        ]
    );
}

#[test]
fn constant_integer_divisions_reconstruct_their_exact_values() {
    let source = "(declare-const q Int)(declare-const r Int)(declare-fun p (Int) Bool)\
        (assert (= q (div (- 7) 3)))(assert (= r (mod (- 7) 3)))(assert (p q))";
    assert_eq!(
        predicate_values(source, false, "q r"),
        vec![
            Value::Number(Rational::from(-3)),
            Value::Number(Rational::from(2))
        ]
    );
}

#[test]
fn nested_integer_divisions_share_numeric_function_arguments() {
    let source = "(declare-const a Int)(declare-const q Int)(declare-const r Int)\
        (declare-fun f (Int) Int)(declare-fun p (Int) Bool)\
        (assert (= a 0))(assert (= (f a) (- 17)))\
        (assert (= q (div (mod (f a) (- 5)) 2)))\
        (assert (= r (mod (div (f a) 3) 2)))\
        (assert (p q))(assert (not (p (+ r 9))))";
    assert_eq!(
        predicate_values(source, false, "q r"),
        vec![
            Value::Number(Rational::from(1)),
            Value::Number(Rational::from(0))
        ]
    );
}

#[test]
fn integer_divisions_reuse_opposite_divisor_signs() {
    let source = "(declare-const x Int)(declare-const q Int)(declare-const n Int)\
        (declare-const r Int)(declare-fun p (Int) Bool)(assert (= x (- 8)))\
        (assert (= q (div x 3)))(assert (= n (div x (- 3))))\
        (assert (= r (mod x (- 3))))(assert (p q))";
    assert_eq!(
        predicate_values(source, false, "q n r"),
        vec![
            Value::Number(Rational::from(-3)),
            Value::Number(Rational::from(3)),
            Value::Number(Rational::from(1)),
        ]
    );
}

#[test]
fn integer_division_refutations_and_unsupported_divisors_supply_no_candidate() {
    for source in [
        "(declare-const a Int)(declare-fun p (Int) Bool)\
         (assert (= a 7))(assert (= (mod a 3) 3))(assert (p a))",
        "(declare-const a Int)(declare-fun p (Int) Bool)(assert (p (div a 0)))",
        "(declare-const a Int)(declare-const b Int)(declare-fun p (Int) Bool)\
         (assert (p (mod a b)))",
    ] {
        let (original, commands) = script(source, false);
        let parent = control();
        assert!(
            predicate_candidate(&commands.iter().collect::<Vec<_>>(), &original, &parent).is_none()
        );
        assert!(parent.poll().is_ok());
    }
}

#[test]
fn integer_division_respects_the_existing_arithmetic_bit_limit() {
    let (mut original, _) = script("(declare-fun p (Int) Bool)", false);
    let number = original.arena.intern(
        Node::Number(Rational::from(
            rug::Integer::from(1) << (IntegerSearchLimits::corpus().bits / 2),
        )),
        Sort::Int,
    );
    let division = original.arena.app("div", vec![number, number], Sort::Int);
    let root = original.arena.app("p", vec![division], Sort::Bool);
    original.roots.push(root);
    let parent = control();
    let Err(reason) = solve_with_predicates(&mut original, &parent, true) else {
        panic!("division crossed the arithmetic bit limit");
    };
    assert!(
        reason.contains("predicate arithmetic bit limit"),
        "{reason}"
    );
    assert!(parent.poll().is_ok());
}

#[test]
fn integer_division_support_does_not_enter_the_refutation_producer() {
    let source = "(declare-const a Int)(declare-const q Int)(declare-fun p (Int) Bool)\
        (assert (= a 7))(assert (= q (div a 3)))(assert (p q))";
    let (original, commands) = script(source, false);
    assert!(
        predicate_candidate(&commands.iter().collect::<Vec<_>>(), &original, &control()).is_some()
    );
    let (mut legacy, _) = script(
        "(declare-const a Int)(declare-const q Int)\
         (assert (= a 7))(assert (= q (div a 3)))",
        false,
    );
    assert!(eligible(&legacy));
    let Err(reason) = solve(&mut legacy, &control()) else {
        panic!("integer division entered the refutation producer");
    };
    assert_eq!(reason, "numeric operator div");
}

#[test]
fn predicate_arithmetic_obeys_the_existing_bit_limit_before_growth() {
    let bits = IntegerSearchLimits::corpus().bits;
    for shared in [false, true] {
        let (mut original, _) = script("(declare-fun p (Int) Bool)", false);
        let mut value = if shared {
            original
                .arena
                .intern(Node::Number(Rational::from(2)), Sort::Int)
        } else {
            original.arena.intern(
                Node::Number(Rational::from(rug::Integer::from(1) << bits)),
                Sort::Int,
            )
        };
        if shared {
            for _ in 0..=bits.ilog2() {
                value = original.arena.app("*", vec![value, value], Sort::Int);
            }
        }
        let root = original.arena.app("p", vec![value], Sort::Bool);
        original.roots.push(root);
        let parent = control();
        let Err(reason) = solve_with_predicates(&mut original, &parent, true) else {
            panic!("oversized arithmetic supplied a predicate candidate");
        };
        assert!(
            reason.contains("predicate arithmetic bit limit"),
            "{reason}"
        );
        assert!(parent.poll().is_ok());
    }
}

const DECLARATIONS: &str = "(declare-const a Int)(declare-const b Int)(declare-fun f (Int) Int)";
const CONTRADICTION: &str = "(assert (= a b))(assert (distinct (f a) (f b)))";

#[test]
fn congruence_oracle_refutation_requires_an_admitted_replay() {
    let (mut script, forms) = script(&format!("{DECLARATIONS}{CONTRADICTION}"), false);
    let Candidate::Refutation(records) = solve(&mut script, &control()).unwrap() else {
        panic!("the oracle missed congruence");
    };
    assert!(!records.is_empty());
    assert_eq!(
        super::super::super::replay_candidate(
            &mut script,
            &forms.iter().collect::<Vec<_>>(),
            &records,
            false,
            &control(),
        ),
        Some(UnsatEvidenceLevel::Lemma)
    );
}

#[test]
fn a_replayed_refutation_must_bind_to_the_parsed_assertions() {
    let source = format!("{DECLARATIONS}(assert (distinct (f a) (f b)))");
    let (mut script, forms) = script(&source, false);
    script.roots[0] = script.arena.intern(Node::Bool(false), Sort::Bool);
    assert!(super::super::replay(&mut script, &[], false, &control())
        .is_some_and(|level| level.satisfies(UnsatEvidenceLevel::Lemma)));
    assert_eq!(
        super::super::super::replay_candidate(
            &mut script,
            &forms.iter().collect::<Vec<_>>(),
            &[],
            false,
            &control(),
        ),
        None
    );
    sat(&source, false);
}

#[test]
fn a_missing_congruence_instance_cannot_authorize_unsat() {
    let (mut script, _) = script(&format!("{DECLARATIONS}{CONTRADICTION}"), false);
    assert_eq!(
        super::super::replay(&mut script, &[], false, &control()),
        None
    );
    sat(
        &format!("{DECLARATIONS}(assert (= a (+ b 1)))(assert (distinct (f a) (f b)))"),
        false,
    );
}

#[test]
fn a_raw_false_clause_is_not_a_refinement_record() {
    let (mut script, _) = script(
        &format!("{DECLARATIONS}(assert (distinct (f a) (f b)))"),
        false,
    );
    assert_eq!(
        super::super::replay(&mut script, &[], false, &control()),
        None
    );
    sat(
        &format!("{DECLARATIONS}(assert (distinct (f a) (f b)))"),
        false,
    );
}

#[test]
fn distinct_function_declarations_do_not_form_a_congruence() {
    let source="(declare-const a Int)(declare-fun f (Int) Int)(declare-fun g (Int) Int)(assert (distinct (f a) (g a)))";
    let (mut script, _) = script(source, false);
    let first = script.arena.lookup(&Node::Var("a".into())).unwrap();
    let f = script.arena.app("f", vec![first], Sort::Int);
    let g = script.arena.app("g", vec![first], Sort::Int);
    let record = kernel::LemmaRecord::Congruence {
        first: f,
        second: g,
    };
    assert_eq!(
        super::super::replay(&mut script, &[record], false, &control()),
        None
    );
    sat(source, false);
}

#[test]
fn swapped_arguments_keep_their_function_meanings() {
    sat("(declare-const a Int)(declare-const b Int)(declare-fun f (Int Int) Int)(assert (= a 0))(assert (= b 1))(assert (distinct (f a b) (f b a)))",false);
}

#[test]
fn deep_boolean_definitions_lower_without_recursive_descent() {
    use std::fmt::Write;
    let mut source = String::from(
        "(declare-const a Real)(declare-fun f (Real) Real)\
         (define-fun p0 () Bool (= (f a) 2))",
    );
    for i in 1..=4096 {
        write!(source, "(define-fun p{i} () Bool (and p{} (> a 0)))", i - 1).unwrap();
    }
    source.push_str("(assert p4096)");
    sat(&source, true);
}

#[test]
fn combined_models_respect_exclusions_after_arithmetic_moves() {
    for sort in ["Int", "Real"] {
        sat(
            &format!(
                "(declare-const a {sort})(declare-fun f ({sort}) {sort})\
                 (assert (>= a 0))(assert (<= a 3))\
                 (assert (distinct a 0))(assert (distinct a 1))\
                 (assert (distinct (f a) (f 2)))\
                 (assert (or (= a 1) (= a 2) (= a 3)))"
            ),
            sort == "Real",
        );
    }
}

#[test]
fn model_coincidence_proposes_an_equality_without_asserting_it() {
    sat(
        &format!("{DECLARATIONS}(assert (distinct (f a) (f b)))"),
        false,
    );
}

#[test]
fn compound_arguments_replay_the_original_arithmetic_expression() {
    let source="(declare-const a Int)(declare-const b Int)(declare-fun f (Int) Int)(assert (= b (+ a 1)))(assert (distinct (f (+ a 1)) (f b)))";
    let (mut script, _) = script(source, false);
    let Candidate::Refutation(records) = solve(&mut script, &control()).unwrap() else {
        panic!("missing compound congruence")
    };
    assert_eq!(
        super::super::replay(&mut script, &records, false, &control()),
        Some(UnsatEvidenceLevel::Lemma)
    );
}

#[test]
fn conditional_merges_keep_their_complete_premises() {
    sat(
        &format!(
            "{DECLARATIONS}(assert (or (= a b) (= a (+ b 1))))(assert (distinct (f a) (f b)))"
        ),
        false,
    );
}

#[test]
fn real_results_retain_fractional_models() {
    sat("(declare-const a Real)(declare-const b Real)(declare-fun f (Real) Real)(assert (= (+ a b) 1.0))(assert (= (- a b) 0.0))(assert (= (f a) a))",true);
}

#[test]
fn integer_results_never_publish_a_fractional_candidate() {
    let source="(declare-const a Int)(declare-const b Int)(declare-fun f (Int) Int)(assert (= (+ a b) 1))(assert (= (- a b) 0))(assert (= (f a) a))";
    let (mut script, _) = script(source, false);
    let Candidate::Refutation(records) = solve(&mut script, &control()).unwrap() else {
        panic!("fractional integer model")
    };
    assert_eq!(
        super::super::replay(&mut script, &records, false, &control()),
        Some(UnsatEvidenceLevel::Lemma)
    );
}

#[test]
fn nonnumeric_function_signatures_stay_outside_the_oracle() {
    for (source, countermodel) in [
        (
            "(declare-fun f (Bool) Int)(assert (= (f true) 0))",
            "((define-fun f ((x Bool)) Int 0))",
        ),
        (
            "(declare-fun f (Int) Bool)(assert (f 0))",
            "((define-fun f ((x Int)) Bool true))",
        ),
        (
            "(declare-fun f ((Array Int Int)) Int)(assert true)",
            "((define-fun f ((x (Array Int Int))) Int 0))",
        ),
        (
            "(declare-const a (Array Int Int))(declare-fun f ((Array Int Int)) Int)(assert (= (f a) 0))",
            "((define-fun a () (Array Int Int) ((as const (Array Int Int)) 0))(define-fun f ((x (Array Int Int))) Int 0))",
        ),
        (
            "(declare-fun f (Int) (Array Int Int))(assert (= (select (f 0) 0) 0))",
            "((define-fun f ((x Int)) (Array Int Int) ((as const (Array Int Int)) 0)))",
        ),
    ] {
        let source = forms(source);
        super::super::super::judge::judge(&source.iter().collect::<Vec<_>>(), countermodel)
            .unwrap();
        match super::super::super::term::ReadCache::with_boolean_arguments(false).read(&[source]) {
            Ok(mut script) => {
                assert!(!eligible(&script));
                assert!(solve(&mut script, &control()).is_err());
            }
            Err(reason) => assert!(reason.contains("array-valued function")),
        }
    }
}

#[test]
fn boolean_functions_keep_the_main_head_route() {
    let source = "(declare-fun f (Bool) Int)(assert (= (f true) 0))(assert (= (f false) 1))";
    let mut driver = Driver::with_combination("QF_UFLIA").unwrap();
    driver.levels = vec![forms(source)];
    let answer = driver
        .decide_with_budget(&control(), UnsatEvidenceLevel::Lemma, 0)
        .unwrap();
    assert!(answer.is_ok());
}

#[test]
fn nested_drivers_and_core_checks_keep_the_checked_head_path() {
    let mut nested = Driver::new("QF_UFLIA").unwrap();
    nested.levels = vec![forms(&format!("{DECLARATIONS}{CONTRADICTION}"))];
    assert_eq!(nested.check(control()).unwrap(), Decision::Unsat);
    assert_eq!(nested.unsat_level(), Some(UnsatEvidenceLevel::Lemma));
    let mut core = Driver::with_combination("QF_UFIDL").unwrap();
    core.cores = true;
    core.levels = vec![forms(
        "(declare-const x Int)(assert (< x 0))(assert (>= x 0))",
    )];
    assert_eq!(core.check(control()).unwrap(), Decision::Unsat);
    assert_eq!(core.unsat_level(), Some(UnsatEvidenceLevel::Full));
}

#[test]
fn a_trusted_refutation_does_not_satisfy_a_lemma_caller() {
    assert!(matches!(
        super::super::admitted_answer(
            ScriptAnswer::Unsat,
            None,
            Some(UnsatEvidenceLevel::Trusted),
            UnsatEvidenceLevel::Lemma
        ),
        Err(Outcome::Unknown(_))
    ));
    sat(
        &format!("{DECLARATIONS}(assert (distinct (f a) (f b)))"),
        false,
    );
}

#[test]
fn a_popped_refutation_does_not_survive_into_the_next_model() {
    let mut driver = Driver::with_combination("QF_UFLIA").unwrap();
    driver.levels = vec![forms(DECLARATIONS), forms(CONTRADICTION)];
    assert!(driver
        .decide_with_budget(&control(), UnsatEvidenceLevel::Lemma, 0)
        .unwrap()
        .is_err());
    driver.pop(Some(1)).unwrap().unwrap();
    let mut reader = FormReader::new("new assertion");
    reader.feed(b"(assert (distinct (f a) (f b)))").unwrap();
    reader.finish();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        driver.command(form, &control()).unwrap();
    }
    assert!(driver
        .decide_with_budget(&control(), UnsatEvidenceLevel::Lemma, 0)
        .unwrap()
        .is_ok());
}

#[test]
fn cancelled_oracle_and_replay_cannot_publish_an_answer() {
    let (mut script, _) = script(&format!("{DECLARATIONS}{CONTRADICTION}"), false);
    let token = CancellationToken::new();
    token.cancel();
    let stopped = Rc::new(CheckControl::new(&CheckLimits {
        cancellation: Some(token),
        ..CheckLimits::default()
    }));
    assert!(solve(&mut script, &stopped).is_err());
    assert_eq!(
        super::super::replay(&mut script, &[], false, &stopped),
        None
    );
}

#[test]
fn a_combined_model_must_pass_the_original_judge() {
    let source =
        "(declare-const a Int)(declare-fun f (Int) Int)(assert (= a 0))(assert (= (f a) 0))";
    let (mut script, forms) = script(source, false);
    let Candidate::Sat(mut model) = solve(&mut script, &control()).unwrap() else {
        panic!("model")
    };
    model
        .constants
        .insert("a".into(), Value::Number(Rational::from(1)));
    let driver = Driver::with_combination("QF_UFLIA").unwrap();
    assert!(driver
        .accept_model(&script, &forms.iter().collect::<Vec<_>>(), model)
        .is_err());
    sat(source, false);
}

#[test]
fn an_uninterpreted_argument_sort_never_reaches_numeric_combination() {
    let source = forms("(declare-sort U 0)(declare-fun f (U) Int)(assert true)");
    super::super::super::judge::judge(
        &source.iter().collect::<Vec<_>>(),
        "((define-fun f ((x U)) Int 0))",
    )
    .unwrap();
    assert!(
        super::super::super::term::ReadCache::with_boolean_arguments(false)
            .read(&[source])
            .is_err()
    );
}

#[test]
fn an_interface_beyond_the_previous_census_limit_has_a_checked_model() {
    let terms = (0..=512)
        .map(|i| format!("(= (f {i}) 0)"))
        .collect::<Vec<_>>()
        .join(" ");
    sat(
        &format!("(declare-fun f (Int) Int)(assert (and {terms}))"),
        false,
    );
}

#[test]
fn shared_macro_and_let_arguments_keep_their_original_values() {
    sat("(declare-const a Int)(declare-fun f (Int) Int)(define-fun h ((x Int)) Int (f (+ x 1)))(assert (= a 0))(assert (let ((v (h a))) (= v 3)))",false);
}

#[test]
fn bounded_first_refinement_reaches_a_checked_model() {
    for (logic, sort) in [("QF_UFLIA", "Int"), ("QF_UFLRA", "Real")] {
        let source = format!(
            "(declare-const a {sort})(declare-const b {sort})\
             (declare-fun f ({sort}) {sort})(assert (distinct (f a) (f b)))"
        );
        let commands = forms(&source);
        let mut driver = Driver::with_combination(logic).unwrap();
        driver.levels = vec![commands.clone()];
        let limited = Rc::new(CheckControl::new(&CheckLimits::default()).within_work(200));
        assert_eq!(driver.check(limited).unwrap(), Decision::Sat, "{logic}");
        let printed = driver.model(&control()).unwrap();
        super::super::super::judge::judge(&commands.iter().collect::<Vec<_>>(), &printed).unwrap();
    }
}

#[test]
fn a_short_first_refinement_keeps_the_checked_model_reachable() {
    for (logic, sort) in [("QF_UFLIA", "Int"), ("QF_UFLRA", "Real")] {
        let source = format!(
            "(declare-const a {sort})(declare-const b {sort})\
             (declare-fun f ({sort}) {sort})(assert (distinct (f a) (f b)))"
        );
        let commands = forms(&source);
        let mut driver = Driver::with_combination(logic).unwrap();
        driver.levels = vec![commands.clone()];
        let limited = Rc::new(CheckControl::new(&CheckLimits::default()).within_work(125));
        assert_eq!(driver.check(limited).unwrap(), Decision::Sat, "{logic}");
        let printed = driver.model(&control()).unwrap();
        super::super::super::judge::judge(&commands.iter().collect::<Vec<_>>(), &printed).unwrap();
    }
}
