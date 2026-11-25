use super::*;
use std::cell::Cell;
use std::rc::Rc;

fn typed_difference_refusal(env: &RealSyntaxEnvironment, text: &str, operator: &str) {
    match prep(env, text) {
        RealSyntaxOutcome::Error(error) => match error.kind {
            RealSyntaxErrorKind::NotDifferenceLogic { form } => assert_eq!(&*form, operator),
            kind => panic!("{text}: expected typed {operator} refusal, got {kind:?}"),
        },
        _ => panic!("{text}: expected typed {operator} refusal"),
    }
}

#[test]
fn difference_profiles_reject_multiplication_in_integer_conditionals() {
    for logic in [RealSyntaxLogic::QfIdl, RealSyntaxLogic::QfUfidl] {
        let environment = env(logic);
        typed_difference_refusal(&environment, "(<= (ite b (* 2 x) y) 5)", "Mul");
        typed_difference_refusal(&environment, "(<= (ite b (* 2 3) y) 5)", "Mul");
    }
}

#[test]
fn difference_profiles_reject_indexed_divisibility() {
    for logic in [RealSyntaxLogic::QfIdl, RealSyntaxLogic::QfUfidl] {
        typed_difference_refusal(&env(logic), "((_ divisible 3) (- x y))", "Divisible");
    }
}

#[test]
fn difference_profiles_reject_integer_division_in_conditionals() {
    for logic in [RealSyntaxLogic::QfIdl, RealSyntaxLogic::QfUfidl] {
        typed_difference_refusal(&env(logic), "(<= (ite b (div x 2) y) 5)", "IntegerDiv");
    }
}

#[test]
fn difference_profiles_reject_modulus_in_conditionals() {
    for logic in [RealSyntaxLogic::QfIdl, RealSyntaxLogic::QfUfidl] {
        typed_difference_refusal(&env(logic), "(<= (ite b (mod x 2) y) 5)", "Mod");
    }
}

#[test]
fn difference_profiles_reject_absolute_value_in_conditionals() {
    for logic in [RealSyntaxLogic::QfIdl, RealSyntaxLogic::QfUfidl] {
        typed_difference_refusal(&env(logic), "(<= (ite b (abs x) y) 5)", "Abs");
    }
}

#[test]
fn difference_profiles_reject_forbidden_operators_in_uf_arguments() {
    let mut environment = env(RealSyntaxLogic::QfUfidl);
    environment.add_symbol(
        Arc::from("f"),
        vec![RealSyntaxSort::Integer],
        RealSyntaxSort::Integer,
    );
    environment.add_symbol(
        Arc::from("p"),
        vec![RealSyntaxSort::Boolean],
        RealSyntaxSort::Integer,
    );
    for (term, operator) in [
        ("(= (f (* 2 x)) y)", "Mul"),
        ("(= (f (div x 2)) y)", "IntegerDiv"),
        ("(= (f (mod x 2)) y)", "Mod"),
        ("(= (f (abs x)) y)", "Abs"),
        ("(= (p ((_ divisible 3) x)) y)", "Divisible"),
    ] {
        typed_difference_refusal(&environment, term, operator);
    }
}

#[test]
fn difference_profiles_reject_forbidden_operators_in_macro_bodies() {
    for logic in [RealSyntaxLogic::QfIdl, RealSyntaxLogic::QfUfidl] {
        for (body, operator) in [
            ("(ite b (* 2 p) y)", "Mul"),
            ("(ite b (div p 2) y)", "IntegerDiv"),
            ("(ite b (mod p 2) y)", "Mod"),
            ("(ite b (abs p) y)", "Abs"),
            ("(ite ((_ divisible 3) p) p y)", "Divisible"),
        ] {
            let mut environment = env(logic);
            environment.add_definition(
                Arc::from("f"),
                vec![(Arc::from("p"), RealSyntaxSort::Integer)],
                RealSyntaxSort::Integer,
                source(body),
            );
            typed_difference_refusal(&environment, "(<= (f x) 5)", operator);
        }
    }
}

fn counting_control(limit: usize) -> (CheckControl, Rc<Cell<usize>>) {
    let ticks = Rc::new(Cell::new(0));
    let clock_ticks = Rc::clone(&ticks);
    let control = CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(Duration::from_secs(1)),
            ..CheckLimits::default()
        },
        move || {
            let count = clock_ticks.get() + 1;
            clock_ticks.set(count);
            if count >= limit {
                Duration::from_secs(2)
            } else {
                Duration::ZERO
            }
        },
    );
    (control, ticks)
}

#[test]
fn nested_difference_macros_reuse_repeated_argument_summaries() {
    let mut environment = env(RealSyntaxLogic::QfIdl);
    environment.add_definition(
        Arc::from("f0"),
        vec![(Arc::from("p"), RealSyntaxSort::Integer)],
        RealSyntaxSort::Integer,
        source("p"),
    );
    for index in 1..40 {
        environment.add_definition(
            Arc::from(format!("f{index}")),
            vec![(Arc::from("p"), RealSyntaxSort::Integer)],
            RealSyntaxSort::Integer,
            source(&format!("(+ (f{} p) (f{} p))", index - 1, index - 1)),
        );
    }
    let form = source("(<= (f39 x) 0)");
    let syntax = Syntax::from_tree(&form);
    let (control, ticks) = counting_control(10_000);
    let outcome = prepare(syntax.root(), &environment, &control, 10_000);
    let rejected = match outcome {
        RealSyntaxOutcome::Error(error) => {
            matches!(error.kind, RealSyntaxErrorKind::NotDifferenceLogic { .. })
        }
        _ => false,
    };
    assert!(
        rejected,
        "expected affine rejection within shared macro work; polls={}",
        ticks.get(),
    );
    assert!(ticks.get() < 10_000);
}

#[test]
fn difference_distinct_stops_inside_lazy_pair_validation() {
    let count = 128;
    let mut nodes = (0..count)
        .map(|symbol| PreparedRealSyntaxNode::Application {
            operator: RealSyntaxOperator::Symbol(symbol),
            children: vec![],
            sort: RealSyntaxSort::Integer,
            constant: None,
        })
        .collect::<Vec<_>>();
    nodes.push(PreparedRealSyntaxNode::Application {
        operator: RealSyntaxOperator::Distinct,
        children: (0..count).collect(),
        sort: RealSyntaxSort::Boolean,
        constant: None,
    });
    let form = source("(distinct x y)");
    let syntax = Syntax::from_tree(&form);
    let (control, ticks) = counting_control(count * 2 + 4);
    assert!(matches!(
        super::super::difference::validate(
            &nodes,
            count,
            &DefinitionSet::default(),
            &mut Default::default(),
            RealSyntaxLogic::QfIdl,
            &control,
            syntax.root(),
        ),
        Err(RealSyntaxOutcome::Stopped(StopReason::TimedOut))
    ));
    assert_eq!(ticks.get(), count * 2 + 4);
}

#[test]
fn let_bound_and_nested_difference_relations_are_validated_once() {
    let environment = env(RealSyntaxLogic::QfIdl);
    let shared = format!(
        "(let ((r (<= (- x y) (+ {})))) (and {}))",
        vec!["1"; 1000].join(" "),
        vec!["r"; 1000].join(" ")
    );
    let mut nested = String::from("(<= (- x y) 0)");
    for _ in 0..300 {
        nested = format!("(<= (- x (ite {nested} y z)) 0)");
    }
    for text in [shared, nested] {
        let form = source(&text);
        let syntax = Syntax::from_tree(&form);
        let (control, ticks) = counting_control(1_000_000);
        let outcome = prepare(syntax.root(), &environment, &control, 1_000_000);
        assert!(matches!(outcome, RealSyntaxOutcome::Prepared(_)));
        assert!(ticks.get() < 20_000, "polls={}", ticks.get());
    }
}
