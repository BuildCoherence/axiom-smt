use super::super::*;
use crate::check_control::CheckControl;
use crate::query::CheckLimits;
use crate::reader::{ReadOutcome, SExpr, SExprReader, Syntax};
use std::sync::Arc;

fn form(text: &str) -> SExpr {
    let mut reader = SExprReader::new("term.smt2");
    reader.feed(text.as_bytes()).unwrap();
    reader.finish();
    match reader.next_form().unwrap() {
        ReadOutcome::Item(form) => form,
        other => panic!("{other:?}"),
    }
}

fn outcome(env: &RealSyntaxEnvironment, text: &str, budget: usize) -> RealSyntaxOutcome {
    let syntax = Syntax::from_tree(&form(text));
    prepare_quantified(
        syntax.root(),
        env,
        &CheckControl::new(&CheckLimits::default()),
        budget,
    )
}

fn graph(env: &RealSyntaxEnvironment, text: &str) -> PreparedRealSyntaxGraph {
    match outcome(env, text, 10_000) {
        RealSyntaxOutcome::Prepared(graph) => graph,
        RealSyntaxOutcome::Error(error) => panic!("{text}: {error:?}"),
        _ => panic!("{text}: preparation did not complete"),
    }
}

fn body(graph: &PreparedRealSyntaxGraph, id: usize) -> usize {
    let PreparedRealSyntaxNode::Quantifier { children, .. } = &graph.nodes[id] else {
        panic!("expected quantifier");
    };
    children[0]
}

fn bound(graph: &PreparedRealSyntaxGraph, id: usize) -> (usize, RealSyntaxSort) {
    let PreparedRealSyntaxNode::Bound { index, sort } = graph.nodes[id] else {
        panic!("expected bound variable");
    };
    (index, sort)
}

#[test]
fn quantified_capture_preserves_integer_boolean_binders_and_shadowing() {
    let env = RealSyntaxEnvironment::new(RealSyntaxLogic::QfLia);
    let graph = graph(
        &env,
        "(forall ((x Int) (b Bool)) (exists ((x Int)) (=> b (< x 4))))",
    );
    let outer = &graph.nodes[graph.root];
    assert!(
        matches!(outer, PreparedRealSyntaxNode::Quantifier { universal: true, binders, .. }
        if binders == &vec![(Arc::from("x"), RealSyntaxSort::Integer), (Arc::from("b"), RealSyntaxSort::Boolean)])
    );
    let inner = body(&graph, graph.root);
    assert!(matches!(
        graph.nodes[inner],
        PreparedRealSyntaxNode::Quantifier {
            universal: false,
            ..
        }
    ));
    let implication = &graph.nodes[body(&graph, inner)];
    assert_eq!(
        bound(&graph, implication.children()[0]),
        (1, RealSyntaxSort::Boolean)
    );
    let comparison = &graph.nodes[implication.children()[1]];
    assert_eq!(
        bound(&graph, comparison.children()[0]),
        (0, RealSyntaxSort::Integer)
    );
    assert!(matches!(
        graph.nodes[comparison.children()[1]],
        PreparedRealSyntaxNode::IntegerLiteral { .. }
    ));
}

#[test]
fn quantified_capture_preserves_real_literals_and_linear_operators() {
    let env = RealSyntaxEnvironment::new(RealSyntaxLogic::QfLra);
    let graph = graph(&env, "(exists ((x Real)) (> (* (/ 3 2) x) 1.5))");
    let comparison = &graph.nodes[body(&graph, graph.root)];
    let product = &graph.nodes[comparison.children()[0]];
    assert!(matches!(
        product,
        PreparedRealSyntaxNode::Application {
            operator: RealSyntaxOperator::Mul,
            sort: RealSyntaxSort::Real,
            ..
        }
    ));
    assert_eq!(
        bound(&graph, product.children()[1]),
        (0, RealSyntaxSort::Real)
    );
    assert!(matches!(
        graph.nodes[comparison.children()[1]],
        PreparedRealSyntaxNode::Literal { .. }
    ));
}

#[test]
fn quantified_capture_keeps_numeric_tokens_distinct_from_quoted_binders() {
    for (logic, source) in [
        (
            RealSyntaxLogic::QfLia,
            "(exists ((|1| Int)) (distinct 1 |1|))",
        ),
        (
            RealSyntaxLogic::QfLra,
            "(exists ((|1.25| Real)) (distinct 1.25 |1.25|))",
        ),
    ] {
        let env = RealSyntaxEnvironment::new(logic);
        let captured = graph(&env, source);
        let comparison = &captured.nodes[body(&captured, captured.root)];
        let children = comparison.children();
        assert!(matches!(
            captured.nodes[children[0]],
            PreparedRealSyntaxNode::IntegerLiteral { .. } | PreparedRealSyntaxNode::Literal { .. }
        ));
        assert_eq!(bound(&captured, children[1]), (0, logic.numeric_sort()));
    }
}

#[test]
fn quantified_capture_keeps_literals_distinct_from_let_and_parameter_names() {
    for (logic, sort, numeral) in [
        (RealSyntaxLogic::QfLia, RealSyntaxSort::Integer, "1"),
        (RealSyntaxLogic::QfLra, RealSyntaxSort::Real, "1.25"),
    ] {
        let mut env = RealSyntaxEnvironment::new(logic);
        env.add_definition(
            Arc::from("p"),
            vec![(Arc::from(numeral), sort)],
            RealSyntaxSort::Boolean,
            form(&format!("(= |{numeral}| {numeral})")),
        );
        let captured = graph(&env, "(p 5)");
        let comparison = &captured.nodes[captured.definitions[0].body];
        assert!(matches!(
            captured.nodes[comparison.children()[0]],
            PreparedRealSyntaxNode::Argument { index: 0, .. }
        ));
        assert!(matches!(
            captured.nodes[comparison.children()[1]],
            PreparedRealSyntaxNode::IntegerLiteral { .. } | PreparedRealSyntaxNode::Literal { .. }
        ));
        for source in [
            format!("(exists ((q Bool)) (let ((|{numeral}| 5)) (= {numeral} |{numeral}|)))"),
            format!(
                "(and (let ((|{numeral}| 5)) (= {numeral} |{numeral}|)) (exists ((q Bool)) q))"
            ),
        ] {
            let captured = graph(&env, &source);
            let comparison = &captured.nodes[if source.starts_with("(exists") {
                body(&captured, captured.root)
            } else {
                captured.nodes[captured.root].children()[0]
            }];
            assert_ne!(comparison.children()[0], comparison.children()[1]);
        }
    }
}

#[test]
fn quantified_capture_lifts_let_aliases_below_nested_binders() {
    let env = RealSyntaxEnvironment::new(RealSyntaxLogic::QfLia);
    let graph = graph(
        &env,
        "(forall ((x Int)) (let ((t (+ x 1))) (forall ((y Int)) (= t (+ x 1)))))",
    );
    let equality = &graph.nodes[body(&graph, body(&graph, graph.root))];
    for &sum in equality.children() {
        assert_eq!(
            bound(&graph, graph.nodes[sum].children()[0]),
            (1, RealSyntaxSort::Integer)
        );
    }
}

#[test]
fn quantified_capture_lifts_free_indices_without_lifting_local_ones() {
    let env = RealSyntaxEnvironment::new(RealSyntaxLogic::QfLia);
    let graph = graph(
        &env,
        "(forall ((x Int)) (let ((p (exists ((y Int)) (= x y)))) (forall ((z Int)) p)))",
    );
    let equality = &graph.nodes[body(&graph, body(&graph, body(&graph, graph.root)))];
    assert_eq!(
        bound(&graph, equality.children()[0]),
        (2, RealSyntaxSort::Integer)
    );
    assert_eq!(
        bound(&graph, equality.children()[1]),
        (0, RealSyntaxSort::Integer)
    );
}

#[test]
fn quantified_capture_keeps_let_values_simultaneous() {
    let env = RealSyntaxEnvironment::new(RealSyntaxLogic::QfLia);
    let graph = graph(&env, "(forall ((x Int)) (let ((x 1) (y x)) (= x y)))");
    let equality = &graph.nodes[body(&graph, graph.root)];
    assert!(matches!(
        graph.nodes[equality.children()[0]],
        PreparedRealSyntaxNode::IntegerLiteral { .. }
    ));
    assert_eq!(
        bound(&graph, equality.children()[1]),
        (0, RealSyntaxSort::Integer)
    );
}

#[test]
fn quantified_capture_restores_shadowed_symbols_after_quantifiers() {
    let mut env = RealSyntaxEnvironment::new(RealSyntaxLogic::QfLia);
    env.add_symbol(Arc::from("x"), vec![], RealSyntaxSort::Integer);
    let graph = graph(&env, "(and (forall ((x Int)) (> x 0)) (= x 3))");
    let equality = &graph.nodes[graph.nodes[graph.root].children()[1]];
    assert!(matches!(
        graph.nodes[equality.children()[0]],
        PreparedRealSyntaxNode::Application {
            operator: RealSyntaxOperator::Symbol(0),
            ..
        }
    ));
}

#[test]
fn quantified_capture_preserves_definition_parameters_and_isolates_caches() {
    let mut env = RealSyntaxEnvironment::new(RealSyntaxLogic::QfLia);
    env.add_definition(
        Arc::from("p"),
        vec![(Arc::from("a"), RealSyntaxSort::Integer)],
        RealSyntaxSort::Boolean,
        form("(forall ((x Int)) (> a x))"),
    );
    let graph = graph(&env, "(p 1)");
    let comparison = &graph.nodes[body(&graph, graph.definitions[0].body)];
    assert!(matches!(
        graph.nodes[comparison.children()[0]],
        PreparedRealSyntaxNode::Argument {
            index: 0,
            sort: RealSyntaxSort::Integer
        }
    ));
    assert_eq!(
        bound(&graph, comparison.children()[1]),
        (0, RealSyntaxSort::Integer)
    );
    let syntax = Syntax::from_tree(&form("(p 1)"));
    assert!(matches!(
        prepare(
            syntax.root(),
            &env,
            &CheckControl::new(&CheckLimits::default()),
            10_000
        ),
        RealSyntaxOutcome::Error(_)
    ));
}

#[test]
fn ordinary_preparation_still_refuses_quantifiers() {
    for (logic, text) in [
        (RealSyntaxLogic::QfLia, "(forall ((x Int)) (= x x))"),
        (RealSyntaxLogic::QfLra, "(exists ((x Real)) (= x x))"),
    ] {
        let env = RealSyntaxEnvironment::new(logic);
        let syntax = Syntax::from_tree(&form(text));
        let control = CheckControl::new(&CheckLimits::default());
        assert!(matches!(
            prepare(syntax.root(), &env, &control, 10_000),
            RealSyntaxOutcome::Error(_)
        ));
        assert!(matches!(
            prepare_term(syntax.root(), &env, &control, 10_000),
            RealSyntaxOutcome::Error(_)
        ));
    }
}

#[test]
fn quantified_capture_refuses_bad_binders_non_boolean_bodies_and_nonlinearity() {
    let env = RealSyntaxEnvironment::new(RealSyntaxLogic::QfLia);
    for text in [
        "(forall () true)",
        "(forall ((x Int) (x Int)) true)",
        "(forall ((1 Int)) true)",
        "(forall ((x Real)) true)",
        "(forall ((x Other)) true)",
        "(forall ((x Int)) x)",
        "(forall ((x Int)) (= (* x x) 1))",
        "(forall ((x Int)) (= (div 1 x) 1))",
        "(forall ((x Int)) (= x 1.5))",
        "(forall ((x Int)) true false)",
    ] {
        assert!(
            matches!(outcome(&env, text, 10_000), RealSyntaxOutcome::Error(_)),
            "{text}"
        );
    }
}

#[test]
fn quantified_capture_admits_nonlinear_and_refuses_plain_difference_dialects() {
    for logic in [RealSyntaxLogic::QfNia, RealSyntaxLogic::QfNra] {
        let env = RealSyntaxEnvironment::new(logic);
        assert!(matches!(
            outcome(&env, "true", 10_000),
            RealSyntaxOutcome::Prepared(_)
        ));
        let sort = if logic == RealSyntaxLogic::QfNia {
            "Int"
        } else {
            "Real"
        };
        assert!(matches!(
            outcome(
                &env,
                &format!("(exists ((x {sort})) (= (* x x) 4))"),
                10_000
            ),
            RealSyntaxOutcome::Prepared(_)
        ));
    }
    assert!(matches!(
        outcome(
            &RealSyntaxEnvironment::new(RealSyntaxLogic::QfIdl),
            "true",
            10_000
        ),
        RealSyntaxOutcome::Error(_)
    ));
    let mut env = RealSyntaxEnvironment::new(RealSyntaxLogic::QfLia);
    env.add_symbol(
        Arc::from("f"),
        vec![RealSyntaxSort::Integer],
        RealSyntaxSort::Integer,
    );
    assert!(matches!(
        outcome(&env, "true", 10_000),
        RealSyntaxOutcome::Error(_)
    ));
}

#[test]
fn quantified_capture_charges_binders_and_lifted_nodes_to_budget() {
    let env = RealSyntaxEnvironment::new(RealSyntaxLogic::QfLia);
    assert!(matches!(
        outcome(&env, "(forall ((x Int)) (= x x))", 1),
        RealSyntaxOutcome::Incomplete { bound: 1 }
    ));
    assert!(matches!(
        outcome(
            &env,
            "(forall ((x Int)) (let ((t (+ x 1))) (forall ((y Int)) (= t y))))",
            5
        ),
        RealSyntaxOutcome::Incomplete { bound: 5 }
    ));
}

#[test]
fn quantified_capture_observes_an_expired_control_before_building() {
    let env = RealSyntaxEnvironment::new(RealSyntaxLogic::QfLia);
    let syntax = Syntax::from_tree(&form("(forall ((x Int)) (= x x))"));
    let control = CheckControl::new(&CheckLimits {
        timeout: Some(std::time::Duration::ZERO),
        ..CheckLimits::default()
    });
    assert!(matches!(
        prepare_quantified(syntax.root(), &env, &control, 10_000),
        RealSyntaxOutcome::Stopped(crate::check_control::StopReason::TimedOut)
    ));
}

#[test]
fn ordinary_real_lowering_refuses_quantifiers_even_with_constant_bodies() {
    let env = RealSyntaxEnvironment::new(RealSyntaxLogic::QfLra);
    for text in [
        "(forall ((x Real)) true)",
        "(exists ((x Real)) false)",
        "(forall ((x Real)) (= x x))",
    ] {
        let mut graph = graph(&env, text);
        if text.ends_with("(= x x))") {
            graph.root = graph
                .nodes
                .iter()
                .position(|node| matches!(node, PreparedRealSyntaxNode::Bound { .. }))
                .unwrap();
        }
        let mut context = crate::term::Context::new();
        let mut arena = crate::engine::ir::IrArena::try_new(context.bool_sort()).unwrap();
        let control = CheckControl::new(&CheckLimits::default());
        assert!(matches!(
            lowering::lower(
                &graph,
                std::slice::from_ref(&graph),
                &env,
                &mut context,
                &mut arena,
                &control,
                10_000,
            ),
            Err(lowering::Failure::Refused(
                lowering::Refusal::QuantifiedArithmetic
            ))
        ));
    }
}

#[test]
fn ordinary_integer_lowering_refuses_quantifiers_even_with_constant_bodies() {
    let env = RealSyntaxEnvironment::new(RealSyntaxLogic::QfLia);
    for text in [
        "(forall ((x Int)) true)",
        "(exists ((x Int)) false)",
        "(forall ((x Int)) (= x x))",
    ] {
        let mut graph = graph(&env, text);
        if text.ends_with("(= x x))") {
            graph.root = graph
                .nodes
                .iter()
                .position(|node| matches!(node, PreparedRealSyntaxNode::Bound { .. }))
                .unwrap();
        }
        let control = CheckControl::new(&CheckLimits::default());
        let mut meter = int_lowering::Meter {
            control: &control,
            used: 0,
            bound: 10_000,
            bits: 1024,
        };
        let mut originals = int_lowering::original::Originals::new();
        assert!(matches!(
            originals.append_term(&graph, &graph, &env, &mut meter),
            Err(int_lowering::Failure::Refused(
                int_lowering::Refusal::QuantifiedArithmetic
            ))
        ));
    }
}

#[test]
fn quantified_capture_keeps_user_sorts_and_function_signatures() {
    for logic in [
        RealSyntaxLogic::QfUflia,
        RealSyntaxLogic::QfUflra,
        RealSyntaxLogic::QfUfidl,
    ] {
        let mut env = RealSyntaxEnvironment::new(logic);
        let user = RealSyntaxSort::Uninterpreted(env.add_sort(Arc::from("User")));
        env.add_symbol(Arc::from("f"), vec![user, env.logic.numeric_sort()], user);
        let captured = graph(
            &env,
            &format!(
                "(forall ((x User) (n {})) (= (f x n) x))",
                if logic.is_integer() { "Int" } else { "Real" }
            ),
        );
        let equality = &captured.nodes[body(&captured, captured.root)];
        let call = &captured.nodes[equality.children()[0]];
        assert_eq!(call.sort(), user);
        assert_eq!(bound(&captured, call.children()[0]), (1, user));
        assert_eq!(
            bound(&captured, call.children()[1]),
            (0, env.logic.numeric_sort())
        );
        for source in [
            "(forall ((x User)) (= (f x) x))",
            "(forall ((x User)) (= (f x x) x))",
        ] {
            assert!(matches!(
                outcome(&env, source, 10_000),
                RealSyntaxOutcome::Error(_)
            ));
        }
    }
}

#[test]
fn quantified_difference_comparisons_keep_bound_variables_as_distinct_leaves() {
    let mut env = RealSyntaxEnvironment::new(RealSyntaxLogic::QfUfidl);
    env.add_symbol(
        Arc::from("f"),
        vec![RealSyntaxSort::Integer],
        RealSyntaxSort::Integer,
    );
    for source in [
        "(forall ((x Int)) (> x 10))",
        "(forall ((x Int)) (> (f x) x))",
        "(forall ((x Int)) (= (- x x) 0))",
        "(forall ((x Int)) (forall ((y Int)) (> x y)))",
        "(forall ((x Int)) (and (> x 0) (exists ((x Int)) (< x 0))))",
    ] {
        assert!(
            matches!(
                outcome(&env, source, 10_000),
                RealSyntaxOutcome::Prepared(_)
            ),
            "{source}"
        );
    }
    for source in [
        "(forall ((x Int) (y Int)) (> (+ x y) 0))",
        "(forall ((x Int)) (> (* 2 x) 0))",
    ] {
        assert!(
            matches!(outcome(&env, source, 10_000), RealSyntaxOutcome::Error(_)),
            "{source}"
        );
    }
}
#[test]
fn arithmetic_sort_positions_require_symbols() {
    let mut env = RealSyntaxEnvironment::new(RealSyntaxLogic::QfUflia);
    env.add_symbol(Arc::from("x"), vec![], RealSyntaxSort::Integer);
    for source in [
        "(forall ((x \"Int\")) (= x x))",
        "(forall ((x :Int)) (= x x))",
        "(= (as x \"Int\") 1)",
    ] {
        assert!(
            matches!(outcome(&env, source, 10_000), RealSyntaxOutcome::Error(_)),
            "{source}"
        );
    }
}

#[test]
fn quoted_qualified_identifier_words_remain_function_symbols() {
    let mut env = RealSyntaxEnvironment::new(RealSyntaxLogic::QfUflia);
    for name in ["as", "_"] {
        env.add_symbol(
            Arc::from(name),
            vec![RealSyntaxSort::Integer; 2],
            RealSyntaxSort::Integer,
        );
        assert!(matches!(
            outcome(&env, &format!("(= (|{name}| 1 2) 0)"), 10_000),
            RealSyntaxOutcome::Prepared(_)
        ));
    }
}
