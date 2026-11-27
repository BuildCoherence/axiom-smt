use super::*;
use std::sync::Arc;
use std::time::Duration;

use crate::check_control::{CheckControl, StopReason};
use crate::exact::{ExactInteger, ExactRational};
use crate::query::CheckLimits;
use crate::reader::{ReadOutcome, SExpr, SExprReader, Syntax};

fn form(text: &str) -> SExpr {
    let mut reader = SExprReader::new("real.smt2");
    reader.feed(text.as_bytes()).unwrap();
    reader.finish();
    match reader.next_form().unwrap() {
        ReadOutcome::Item(item) => item,
        other => panic!("expected form, got {other:?}"),
    }
}

fn prep(env: &RealSyntaxEnvironment, text: &str) -> RealSyntaxOutcome {
    let form = form(text);
    let syntax = Syntax::from_tree(&form);
    prepare(
        syntax.root(),
        env,
        &CheckControl::new(&CheckLimits::default()),
        1_000_000,
    )
}

fn ok(env: &RealSyntaxEnvironment, text: &str) -> PreparedRealSyntaxGraph {
    match prep(env, text) {
        RealSyntaxOutcome::Prepared(graph) => graph,
        RealSyntaxOutcome::Error(error) => panic!("{text}: {error:?}"),
        RealSyntaxOutcome::Stopped(reason) => panic!("{text}: stopped {reason:?}"),
        RealSyntaxOutcome::Incomplete { .. } => panic!("{text}: incomplete"),
    }
}

fn err(env: &RealSyntaxEnvironment, text: &str) -> PreparedRealSyntaxError {
    match prep(env, text) {
        RealSyntaxOutcome::Error(error) => error,
        _ => panic!("{text}: expected an error"),
    }
}

fn env_lra() -> RealSyntaxEnvironment {
    let mut env = RealSyntaxEnvironment::new(RealSyntaxLogic::QfLra);
    env.add_symbol(Arc::from("x"), Vec::new(), RealSyntaxSort::Real);
    env.add_symbol(Arc::from("y"), Vec::new(), RealSyntaxSort::Real);
    env.add_symbol(Arc::from("z"), Vec::new(), RealSyntaxSort::Real);
    env.add_symbol(Arc::from("b"), Vec::new(), RealSyntaxSort::Boolean);
    env
}

fn exact_rational(numer: i64, denom: i64) -> ExactRational {
    ExactRational::new(ExactInteger::from(numer), ExactInteger::from(denom)).unwrap()
}

#[test]
fn bare_literals_prepare_to_single_real_nodes() {
    let env = env_lra();
    for text in ["1.5", "0", "100", "3.0", "0.25"] {
        let graph = ok(&env, text);
        assert_eq!(graph.nodes.len(), 1, "{text}");
        assert_eq!(graph.nodes[0].sort(), RealSyntaxSort::Real);
    }
}

#[test]
fn operators_prepare_with_their_result_sorts() {
    let env = env_lra();
    let cases: &[(&str, RealSyntaxSort)] = &[
        ("(+ x y)", RealSyntaxSort::Real),
        ("(+ 1.5 2.5)", RealSyntaxSort::Real),
        ("(+ x y 1.5)", RealSyntaxSort::Real),
        ("(- x y)", RealSyntaxSort::Real),
        ("(- x)", RealSyntaxSort::Real),
        ("(- 1.5)", RealSyntaxSort::Real),
        ("(- x y z)", RealSyntaxSort::Real),
        ("(* 1 2 x)", RealSyntaxSort::Real),
        ("(* 2 x)", RealSyntaxSort::Real),
        ("(* 2 3 x)", RealSyntaxSort::Real),
        ("(/ x 2)", RealSyntaxSort::Real),
        ("(/ 1 3)", RealSyntaxSort::Real),
        ("(< x y)", RealSyntaxSort::Boolean),
        ("(<= x y)", RealSyntaxSort::Boolean),
        ("(> x y)", RealSyntaxSort::Boolean),
        ("(>= x y)", RealSyntaxSort::Boolean),
        ("(< x y z)", RealSyntaxSort::Boolean),
        ("(= x y)", RealSyntaxSort::Boolean),
        ("(= b b)", RealSyntaxSort::Boolean),
        ("(distinct x y)", RealSyntaxSort::Boolean),
        ("(distinct x y z)", RealSyntaxSort::Boolean),
        ("(distinct b b)", RealSyntaxSort::Boolean),
        ("(not b)", RealSyntaxSort::Boolean),
        ("(and b b)", RealSyntaxSort::Boolean),
        ("(or b b)", RealSyntaxSort::Boolean),
        ("(xor b b)", RealSyntaxSort::Boolean),
        ("(=> b b)", RealSyntaxSort::Boolean),
        ("(ite b x y)", RealSyntaxSort::Real),
        ("(ite b b b)", RealSyntaxSort::Boolean),
        ("true", RealSyntaxSort::Boolean),
        ("false", RealSyntaxSort::Boolean),
    ];
    for (text, sort) in cases {
        let graph = ok(&env, text);
        assert_eq!(graph.nodes[graph.root].sort(), *sort, "{text}");
    }
}

#[test]
fn literals_read_exactly_to_numerator_and_denominator() {
    let env = env_lra();
    let cases: &[(&str, i64, i64)] = &[
        ("1.5", 3, 2),
        ("0.1", 1, 10),
        ("1.0", 1, 1),
        ("0.000", 0, 1),
        ("3.0", 3, 1),
        ("100", 100, 1),
        ("0", 0, 1),
        ("12345", 12345, 1),
        ("0.25", 1, 4),
        ("0.5", 1, 2),
        ("2.5", 5, 2),
        ("1.00", 1, 1),
        ("7", 7, 1),
        ("0.125", 1, 8),
        ("1.1", 11, 10),
        ("0.01", 1, 100),
        ("999", 999, 1),
        ("0.333", 333, 1000),
        ("10.01", 1001, 100),
        ("0.99", 99, 100),
        ("1.25", 5, 4),
        ("2.75", 11, 4),
        ("0.0625", 1, 16),
        ("100.5", 201, 2),
        ("0.001", 1, 1000),
        ("3.14159", 314159, 100000),
        ("0.000001", 1, 1000000),
        ("123.456", 123456, 1000),
        ("0.375", 3, 8),
        ("5.5", 11, 2),
    ];
    for (text, numer, denom) in cases {
        let graph = ok(&env, text);
        let constant = graph.nodes[graph.root]
            .constant()
            .expect("a literal is a constant");
        assert_eq!(constant, exact_rational(*numer, *denom), "{text}");
    }
}

#[test]
fn long_literals_read_exactly_and_linearly() {
    let env = env_lra();
    let big_numeral = "1".repeat(10_000);
    let graph = ok(&env, &big_numeral);
    let constant = graph.nodes[graph.root]
        .constant()
        .expect("a numeral is a constant");
    assert_eq!(
        constant,
        ExactRational::new(
            ExactInteger::parse(&big_numeral).unwrap(),
            ExactInteger::from(1)
        )
        .unwrap()
    );

    let places = 5_000;
    let decimal = format!("0.{}", "0".repeat(places - 1) + "1");
    let graph = ok(&env, &decimal);
    let constant = graph.nodes[graph.root]
        .constant()
        .expect("a decimal is a constant");
    let denominator = ExactInteger::parse(&format!("1{}", "0".repeat(places))).unwrap();
    assert_eq!(
        constant,
        ExactRational::new(ExactInteger::from(1), denominator).unwrap()
    );
}

#[test]
fn lets_bind_with_parallel_binding_and_shadowing() {
    let env = env_lra();
    // parallel binding: both names visible in the body
    let graph = ok(&env, "(let ((a x) (b y)) (+ a b))");
    assert_eq!(graph.nodes[graph.root].sort(), RealSyntaxSort::Real);
    // shadowing: the inner binding shadows the outer
    let graph = ok(&env, "(let ((a x)) (let ((a y)) a))");
    assert_eq!(graph.nodes[graph.root].sort(), RealSyntaxSort::Real);
}

#[test]
fn a_let_bound_term_used_twice_is_one_node() {
    let env = env_lra();
    let graph = ok(&env, "(let ((a (+ x y))) (+ a a))");
    let add_nodes = graph
        .nodes
        .iter()
        .filter(|node| {
            matches!(
                node,
                PreparedRealSyntaxNode::Application {
                    operator: RealSyntaxOperator::Add,
                    ..
                }
            )
        })
        .count();
    assert_eq!(
        add_nodes, 2,
        "the let body is one shared node; a duplicated body per use would make three"
    );
}

#[test]
fn a_defined_function_with_parameters_shares_its_body() {
    let body_form = form("(* 2 p)");
    let mut env = RealSyntaxEnvironment::new(RealSyntaxLogic::QfLra);
    env.add_symbol(Arc::from("a"), Vec::new(), RealSyntaxSort::Real);
    env.add_definition(
        Arc::from("double"),
        vec![(Arc::from("p"), RealSyntaxSort::Real)],
        RealSyntaxSort::Real,
        body_form,
    );
    let graph = ok(&env, "(+ (double a) (double a))");
    assert_eq!(graph.nodes[graph.root].sort(), RealSyntaxSort::Real);
    let mul_nodes = graph
        .nodes
        .iter()
        .filter(|node| {
            matches!(
                node,
                PreparedRealSyntaxNode::Application {
                    operator: RealSyntaxOperator::Mul,
                    ..
                }
            )
        })
        .count();
    assert_eq!(mul_nodes, 1, "the definition body must be one shared node");
    let definition = &graph.definitions[0];
    let PreparedRealSyntaxNode::Application { children, .. } = &graph.nodes[definition.body] else {
        panic!("the definition body is an application");
    };
    assert!(
        children
            .iter()
            .any(|id| matches!(graph.nodes[*id], PreparedRealSyntaxNode::Argument { .. })),
        "the body references its parameter as an Argument node"
    );
}

#[test]
fn non_linear_products_and_divisions_are_refused() {
    let env = env_lra();
    for text in ["(* x y)", "(* x y z)", "(* x y 2)"] {
        assert!(
            matches!(
                err(&env, text).kind,
                RealSyntaxErrorKind::NotLinearProduct { .. }
            ),
            "{text}"
        );
    }
    for text in ["(/ x y)", "(/ 1 x)"] {
        assert!(
            matches!(err(&env, text).kind, RealSyntaxErrorKind::NotLinearDivisor),
            "{text}"
        );
    }
    for text in ["(/ x 0)", "(/ x (- 2 2))"] {
        assert!(
            matches!(err(&env, text).kind, RealSyntaxErrorKind::ZeroDivisor),
            "{text}"
        );
    }
    for text in [
        "(* 2 x)",
        "(* (+ 1 2) x)",
        "(/ x 3)",
        "(/ 1 3)",
        "(/ x (- 2))",
    ] {
        ok(&env, text);
    }
}

fn env_uflra() -> RealSyntaxEnvironment {
    let mut env = RealSyntaxEnvironment::new(RealSyntaxLogic::QfUflra);
    env.add_symbol(Arc::from("x"), Vec::new(), RealSyntaxSort::Real);
    env.add_symbol(Arc::from("y"), Vec::new(), RealSyntaxSort::Real);
    env.add_symbol(Arc::from("b"), Vec::new(), RealSyntaxSort::Boolean);
    env.add_symbol(
        Arc::from("f"),
        vec![RealSyntaxSort::Real],
        RealSyntaxSort::Real,
    );
    env.add_sort(Arc::from("S"));
    env.add_symbol(Arc::from("s"), Vec::new(), RealSyntaxSort::Uninterpreted(0));
    env
}

fn kind_tag(kind: &RealSyntaxErrorKind) -> &'static str {
    match kind {
        RealSyntaxErrorKind::UnknownSort { .. } => "unknown-sort",
        RealSyntaxErrorKind::MalformedDeclaration { .. } => "malformed-declaration",
        RealSyntaxErrorKind::DuplicateDeclaration { .. } => "duplicate-declaration",
        RealSyntaxErrorKind::MalformedDefinition { .. } => "malformed-definition",
        RealSyntaxErrorKind::InvalidIndex { .. } => "invalid-index",
        RealSyntaxErrorKind::NotDifferenceLogic { .. } => "difference",
        RealSyntaxErrorKind::UnsupportedCommand { .. } => "unsupported-command",
        RealSyntaxErrorKind::UnknownSymbol => "unknown",
        RealSyntaxErrorKind::Arity { .. } => "arity",
        RealSyntaxErrorKind::SortMismatch { .. } => "sort",
        RealSyntaxErrorKind::NotLinearProduct { .. } => "linear-product",
        RealSyntaxErrorKind::NotLinearDivisor => "linear-divisor",
        RealSyntaxErrorKind::ZeroDivisor => "zero-divisor",
        RealSyntaxErrorKind::OutsideLogic { .. } => "outside",
        RealSyntaxErrorKind::MalformedLiteral => "malformed-literal",
        RealSyntaxErrorKind::MalformedLet => "malformed-let",
        RealSyntaxErrorKind::MalformedQuantifier => "malformed-quantifier",
        RealSyntaxErrorKind::NonSymbolHead => "non-symbol-head",
        RealSyntaxErrorKind::MalformedAnnotation => "malformed-annotation",
        RealSyntaxErrorKind::DuplicateBinder { .. } => "duplicate-binder",
    }
}

fn expect(env: &RealSyntaxEnvironment, text: &str, tag: &'static str) {
    let error = err(env, text);
    assert_eq!(kind_tag(&error.kind), tag, "{text}");
    assert!(
        error.span.start != error.span.end,
        "{text} must carry a span"
    );
}

#[test]
fn forms_outside_the_logic_are_refused_and_named() {
    let env = env_lra();
    for name in [
        "to_int",
        "to_real",
        "is_int",
        "abs",
        "div",
        "mod",
        "floor",
        "ceil",
        "round",
        "truncate",
        "forall",
        "exists",
        "select",
        "store",
        "Array",
        "Float",
        "BitVector",
    ] {
        let error = err(&env, &format!("({name} x)"));
        assert!(
            matches!(
                error.kind,
                RealSyntaxErrorKind::OutsideLogic { name: found } if found.as_ref() == name
            ),
            "{name}"
        );
    }
    let error = err(&env, "Int");
    assert!(
        matches!(
            error.kind,
            RealSyntaxErrorKind::OutsideLogic { name } if name.as_ref() == "Int"
        ),
        "Int"
    );
}

#[test]
fn malformed_inputs_produce_their_typed_errors() {
    let env = env_uflra();
    for text in ["(q x)", "(z)", "(w y)", "(q b)"] {
        expect(&env, text, "unknown");
    }
    for text in [
        "(not)",
        "(not b b)",
        "(not b b b)",
        "(=>)",
        "(=> b)",
        "(/)",
        "(/ x)",
        "(ite)",
        "(ite b)",
        "(ite b x)",
        "(ite b x x x)",
        "(+ )",
        "(+ x)",
        "(* )",
        "(* x)",
        "(-)",
        "(<)",
        "(< x)",
        "(<= x)",
        "(>)",
        "(>= x)",
        "(=)",
        "(= x)",
        "(distinct)",
        "(and)",
        "(and b)",
        "(or)",
        "(or b)",
        "(xor b)",
    ] {
        expect(&env, text, "arity");
    }
    for text in [
        "(and x b)",
        "(or x x)",
        "(not x)",
        "(= b x)",
        "(distinct b x)",
        "(< b x)",
        "(ite b x b)",
        "(and s b)",
        "(= s x)",
        "(< s x)",
        "(or x b)",
        "(= b s)",
    ] {
        expect(&env, text, "sort");
    }
    expect(&env, "(* x y)", "linear-product");
    expect(&env, "(* x y 2)", "linear-product");
    expect(&env, "(/ x y)", "linear-divisor");
    expect(&env, "(/ x x x)", "linear-divisor");
    expect(&env, "(/ x 0)", "zero-divisor");
    expect(&env, "(/ x (- 2 2))", "zero-divisor");
    for text in [
        "(to_int x)",
        "(abs x)",
        "(div x y)",
        "(mod x y)",
        "(Int)",
        "(forall (x Real) x)",
    ] {
        expect(&env, text, "outside");
    }
    expect(&env, "(let ((a x) (a y)) a)", "duplicate-binder");
    expect(&env, "(let a)", "malformed-let");
    expect(&env, "(f x y)", "arity");
}

#[test]
fn deep_terms_prepare_on_a_small_stack() {
    let env = env_lra();
    let depth = 200_000;
    let mut source = String::new();
    for _ in 0..depth {
        source.push('(');
        source.push_str("not ");
    }
    source.push('b');
    for _ in 0..depth {
        source.push(')');
    }
    let graph = ok(&env, &source);
    assert_eq!(graph.nodes.len(), depth + 1);
    assert_eq!(graph.nodes[graph.root].sort(), RealSyntaxSort::Boolean);
}

#[test]
fn a_huge_sum_of_operands_prepares() {
    let env = env_lra();
    let count = 200_000;
    let mut source = String::from("(+ ");
    for _ in 0..count {
        source.push_str("1 ");
    }
    source.push(')');
    let graph = ok(&env, &source);
    assert_eq!(graph.nodes.len(), count + 1);
    assert_eq!(graph.nodes[graph.root].sort(), RealSyntaxSort::Real);
}

fn prep_with(
    env: &RealSyntaxEnvironment,
    text: &str,
    control: &CheckControl,
    budget: usize,
) -> RealSyntaxOutcome {
    let form = form(text);
    let syntax = Syntax::from_tree(&form);
    prepare(syntax.root(), env, control, budget)
}

#[path = "tests_real_printing.rs"]
mod printing_tests;
