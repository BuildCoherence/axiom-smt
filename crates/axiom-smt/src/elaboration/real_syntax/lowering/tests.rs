//! The lowering's tests: the work discipline, exactness, the typed refusals,
//! the named alteration tests, and the seeded meaning-kept generator.

use std::sync::Arc;

use super::super::{
    prepare_definitions_only, prepare_term, PreparedRealSyntaxGraph, RealSyntaxEnvironment,
    RealSyntaxLogic, RealSyntaxOutcome, RealSyntaxSort,
};
use super::pipe;
use super::{lower, Lowered};
use crate::check_control::CheckControl;
use crate::engine::ir::{IrArena, IrId, IrKind, RealComparison, RealKind};
use crate::exact::{ExactInteger, ExactRational};
use crate::query::CheckLimits;
use crate::reader::{ReadOutcome, SExpr, SExprReader, Syntax};
use crate::term::{Context, Operator as Ground, SortDescriptor};

pub(super) fn control() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

pub(super) fn exact(text: &str) -> ExactRational {
    match text.split_once('.') {
        Some((int_part, frac_part)) => {
            let digits = format!("{int_part}{frac_part}");
            let numerator = ExactInteger::parse(&digits).unwrap();
            let denominator =
                ExactInteger::parse(&format!("1{}", "0".repeat(frac_part.len()))).unwrap();
            ExactRational::new(numerator, denominator).unwrap()
        }
        None => ExactRational::parse(text).unwrap(),
    }
}

/// One environment from declaration strings of the form `"name Real"` /
/// `"name Bool"`.
pub(super) fn env_of(declares: &[&str]) -> RealSyntaxEnvironment {
    let mut environment = RealSyntaxEnvironment::new(RealSyntaxLogic::QfLra);
    for declare in declares {
        let (name, sort) = declare.split_once(' ').expect("a declaration");
        let sort = match sort {
            "Real" => RealSyntaxSort::Real,
            "Bool" => RealSyntaxSort::Boolean,
            other => panic!("sort {other}"),
        };
        environment.add_symbol(Arc::from(name), Vec::new(), sort);
    }
    environment
}

pub(super) fn forms_of(text: &str) -> Vec<SExpr> {
    let mut reader = SExprReader::new("lower.smt2");
    reader.feed(text.as_bytes()).unwrap();
    reader.finish();
    let mut forms = Vec::new();
    loop {
        match reader.next_form().unwrap() {
            ReadOutcome::Item(form) => forms.push(form),
            ReadOutcome::Eof => break,
            ReadOutcome::NeedMore => panic!("need more after feed"),
        }
    }
    forms
}

/// Prepare a prefix (declares/defines) and one assert term the driver way:
/// the definition bodies once, the term without re-preparing them.
pub(super) fn prepared(
    prefix: &str,
    text: &str,
) -> (
    RealSyntaxEnvironment,
    PreparedRealSyntaxGraph,
    PreparedRealSyntaxGraph,
) {
    // QF_UFLRA admits the declared sorts and functions whose refusals the
    // lowering names; for every other form it is QF_LRA.
    let mut environment = RealSyntaxEnvironment::new(RealSyntaxLogic::QfUflra);
    let mut assert_forms: Vec<SExpr> = Vec::new();
    for form in forms_of(prefix) {
        pipe::command(form, &mut environment, &mut assert_forms).unwrap();
    }
    for form in forms_of(text) {
        assert_forms.push(form);
    }
    let definitions = prepared_graph(
        prepare_definitions_only(&environment, &control(), usize::MAX),
        "definitions",
    );
    let graphs: Vec<PreparedRealSyntaxGraph> = assert_forms
        .iter()
        .map(|form| {
            let syntax = Syntax::from_tree(form);
            prepared_graph(
                prepare_term(syntax.root(), &environment, &control(), usize::MAX),
                "term",
            )
        })
        .collect();
    (
        environment,
        definitions,
        graphs.into_iter().next().expect("one assert"),
    )
}

pub(super) fn translated(prefix: &str, text: &str) -> (Context, IrArena, Lowered) {
    let (environment, definitions, graph) = prepared(prefix, text);
    let mut context = Context::new();
    let mut arena = IrArena::try_new(context.bool_sort()).unwrap();
    let result = lower(
        &definitions,
        std::slice::from_ref(&graph),
        &environment,
        &mut context,
        &mut arena,
        &control(),
        usize::MAX,
    )
    .unwrap();
    (context, arena, result)
}

/// A prepared graph, or a named panic on the outcome's typed failure.
pub(super) fn prepared_graph(outcome: RealSyntaxOutcome, what: &str) -> PreparedRealSyntaxGraph {
    match outcome {
        RealSyntaxOutcome::Prepared(graph) => graph,
        RealSyntaxOutcome::Stopped(reason) => panic!("{what}: stopped ({reason:?})"),
        RealSyntaxOutcome::Incomplete { bound } => {
            panic!("{what}: incomplete at budget {bound}")
        }
        RealSyntaxOutcome::Error(error) => panic!("{what}: refused ({:?})", error.kind),
    }
}

/// One frozen node's kind, by its exact node identity.
pub(super) fn kind(arena: &IrArena, node: IrId) -> IrKind {
    arena.view(node).unwrap().kind
}

pub(super) fn real_sort(context: &Context, node: IrId, arena: &IrArena) -> crate::term::Sort {
    let sort = arena.view(node).unwrap().sort;
    assert_eq!(
        context.sort_descriptor(sort).unwrap(),
        &SortDescriptor::Real
    );
    sort
}

#[test]
fn literals_lower_to_exact_constants() {
    for text in ["0", "17", "3.25", "0.125", "100"] {
        let (_, arena, result) = translated("", text);
        let value = arena.real_constant(result.roots[0]).unwrap();
        assert_eq!(value, exact(text), "{text}");
    }
    // a long literal stays exact: 44 threes over 10 to the 44th
    let long = "0.33333333333333333333333333333333333333333333";
    let (_, arena, result) = translated("", long);
    let value = arena.real_constant(result.roots[0]).unwrap();
    let expected = ExactRational::new(
        ExactInteger::parse("33333333333333333333333333333333333333333333").unwrap(),
        ExactInteger::parse("100000000000000000000000000000000000000000000").unwrap(),
    )
    .unwrap();
    assert_eq!(value, expected, "{long}");
    // a 200-digit numeral stays exact
    let digits: String = "1234567890".repeat(20);
    let (_, arena, result) = translated("", &digits);
    assert_eq!(
        arena.real_constant(result.roots[0]).unwrap(),
        ExactRational::from_integer(ExactInteger::parse(&digits).unwrap())
    );
}

#[test]
fn unary_minus_of_a_literal_keeps_the_sign() {
    // `(- 3.25)` is a constant subterm: it materializes as the exact
    // constant -13/4 (the reader's own fold misses the unary-minus sign;
    // the lowering negates the child's value)
    let (_, arena, result) = translated("", "(- 3.25)");
    assert!(matches!(
        kind(&arena, result.roots[0]),
        IrKind::Real(RealKind::Constant(_))
    ));
    assert_eq!(
        arena.real_constant(result.roots[0]).unwrap(),
        exact("-13/4")
    );
}

#[test]
fn compound_constant_subterm_folds_to_a_constant() {
    // `(+ 1.25 2.75)` is a constant subterm (the reader's own fold): one
    // Constant node with the exact value 4
    let (_, arena, result) = translated("", "(+ 1.25 2.75)");
    assert!(matches!(
        kind(&arena, result.roots[0]),
        IrKind::Real(RealKind::Constant(_))
    ));
    assert_eq!(arena.real_constant(result.roots[0]).unwrap(), exact("4"));
}

#[test]
fn product_with_a_compound_constant_factor_is_a_scale() {
    // the reader admits `(* (+ 1 2) x)` as linear (`(+ 1 2)` is the
    // constant 3): the constant subterm materializes, and the kinds' own
    // intern_real_mul rule folds it to a scale
    let (_, mut arena, result) = translated("(declare-const x Real)", "(* (+ 1 2) x)");
    assert!(matches!(
        kind(&arena, result.roots[0]),
        IrKind::Real(RealKind::Scale(_))
    ));
    let problem = arena.freeze_real_problem(&result.roots).unwrap();
    assert!(
        problem
            .nodes()
            .iter()
            .any(|node| node.factor.as_ref() == Some(&exact("3"))),
        "the scale factor must be the exact 3"
    );
}

#[test]
fn unary_minus_literal_factor_is_a_scale_with_the_sign() {
    // `(* (- 3.25) x)` is linear (-13/4 times x): the unary-minus
    // constant subterm materializes with its exact sign
    let (_, mut arena, result) = translated("(declare-const x Real)", "(* (- 3.25) x)");
    assert!(matches!(
        kind(&arena, result.roots[0]),
        IrKind::Real(RealKind::Scale(_))
    ));
    let problem = arena.freeze_real_problem(&result.roots).unwrap();
    assert!(
        problem
            .nodes()
            .iter()
            .any(|node| node.factor.as_ref() == Some(&exact("-13/4"))),
        "the scale factor must be the exact -13/4"
    );
}

#[test]
fn gt_is_gt_not_ge() {
    let (_, arena, result) = translated("(declare-const x Real)(declare-const y Real)", "(> x y)");
    assert_eq!(
        kind(&arena, result.roots[0]),
        IrKind::Real(RealKind::Compare(RealComparison::Gt))
    );
}

#[test]
fn lt_is_lt_not_le() {
    let (_, arena, result) = translated("(declare-const x Real)(declare-const y Real)", "(< x y)");
    assert_eq!(
        kind(&arena, result.roots[0]),
        IrKind::Real(RealKind::Compare(RealComparison::Lt))
    );
}

#[test]
fn le_and_ge_map_to_their_comparisons() {
    for (text, comparison) in [
        ("(<= x y)", RealComparison::Le),
        ("(>= x y)", RealComparison::Ge),
    ] {
        let (_, arena, result) = translated("(declare-const x Real)(declare-const y Real)", text);
        assert_eq!(
            kind(&arena, result.roots[0]),
            IrKind::Real(RealKind::Compare(comparison)),
            "{text}"
        );
    }
}

#[test]
fn n_ary_plus_is_one_node() {
    let (context, arena, result) = translated(
        "(declare-const x Real)(declare-const y Real)(declare-const z Real)",
        "(+ x y z)",
    );
    let view = arena.view(result.roots[0]).unwrap();
    assert_eq!(view.kind, IrKind::Real(RealKind::Add));
    assert_eq!(view.arguments().count(), 3);
    real_sort(&context, result.roots[0], &arena);
}

#[test]
fn n_ary_minus_is_a_left_fold() {
    let (_, arena, result) = translated(
        "(declare-const x Real)(declare-const y Real)(declare-const z Real)(declare-const w Real)",
        "(- x y z w)",
    );
    let root = arena.view(result.roots[0]).unwrap();
    assert_eq!(root.kind, IrKind::Real(RealKind::Subtract));
    let arguments: Vec<IrId> = root.arguments().collect();
    let inner = arena.view(arguments[0]).unwrap();
    assert_eq!(inner.kind, IrKind::Real(RealKind::Subtract));
    // (x - y) - z - w: the inner's right operand is the variable y, not a subtract
    let inner_arguments: Vec<IrId> = inner.arguments().collect();
    assert!(!matches!(
        kind(&arena, inner_arguments[1]),
        IrKind::Real(RealKind::Subtract)
    ));
}

#[test]
fn unary_minus_is_negate() {
    let (_, arena, result) = translated("(declare-const x Real)", "(- x)");
    assert_eq!(
        kind(&arena, result.roots[0]),
        IrKind::Real(RealKind::Negate)
    );
}

#[test]
fn product_with_one_constant_is_a_scale() {
    let (_, mut arena, result) = translated("(declare-const x Real)", "(* 2.5 x)");
    assert!(matches!(
        kind(&arena, result.roots[0]),
        IrKind::Real(RealKind::Scale(_))
    ));
    let problem = arena.freeze_real_problem(&result.roots).unwrap();
    assert!(
        problem
            .nodes()
            .iter()
            .any(|node| node.factor.as_ref() == Some(&exact("5/2"))),
        "the scale factor must be the exact 5/2"
    );
}

#[test]
fn constant_product_folds_by_the_kind() {
    let (_, arena, result) = translated("", "(* 2.5 4)");
    assert_eq!(arena.real_constant(result.roots[0]).unwrap(), exact("10"));
}

#[test]
fn division_by_a_nonzero_constant_is_a_scale() {
    let (_, mut arena, result) = translated("(declare-const x Real)", "(/ x 2.5)");
    let problem = arena.freeze_real_problem(&result.roots).unwrap();
    assert!(
        problem
            .nodes()
            .iter()
            .any(|node| node.factor.as_ref() == Some(&exact("2/5"))),
        "the scale factor must be the exact reciprocal 2/5"
    );
}

#[test]
fn a_product_of_two_non_constants_is_a_reader_refusal() {
    let script = "(declare-const x Real)(declare-const y Real)(* x y)";
    let forms = forms_of(script);
    let environment = env_of(&["x Real", "y Real"]);
    let syntax = Syntax::from_tree(&forms[2]);
    match prepare_term(syntax.root(), &environment, &control(), usize::MAX) {
        RealSyntaxOutcome::Error(error) => {
            assert!(matches!(
                error.kind,
                super::super::RealSyntaxErrorKind::NotLinearProduct { .. }
            ))
        }
        RealSyntaxOutcome::Stopped(reason) => panic!("stopped ({reason:?})"),
        RealSyntaxOutcome::Incomplete { bound } => panic!("incomplete at budget {bound}"),
        RealSyntaxOutcome::Prepared(_) => panic!("a nonlinear product prepared"),
    }
}

#[test]
fn chain_is_all_adjacent_pairs() {
    let (_, mut arena, result) = translated(
        "(declare-const x Real)(declare-const y Real)(declare-const z Real)",
        "(> x y z)",
    );
    let problem = arena.freeze_real_problem(&result.roots).unwrap();
    let pairs = problem
        .nodes()
        .iter()
        .filter(|node| {
            matches!(
                node.kind,
                IrKind::Real(RealKind::Compare(RealComparison::Gt))
            )
        })
        .count();
    assert_eq!(
        pairs, 2,
        "the three-operand chain keeps both adjacent pairs"
    );
    assert_eq!(kind(&arena, result.roots[0]), IrKind::Ground(Ground::And));
}

#[test]
fn chain_join_is_and() {
    let (_, mut arena, result) = translated(
        "(declare-const x Real)(declare-const y Real)(declare-const z Real)(declare-const w Real)(declare-const v Real)",
        "(<= x y z w v)",
    );
    let problem = arena.freeze_real_problem(&result.roots).unwrap();
    let joins = problem
        .nodes()
        .iter()
        .filter(|node| node.kind == IrKind::Ground(Ground::And))
        .count();
    let ors = problem
        .nodes()
        .iter()
        .filter(|node| node.kind == IrKind::Ground(Ground::Or))
        .count();
    assert_eq!(joins, 3, "four pairs join with three ands");
    assert_eq!(ors, 0, "no or in the join");
    let pairs = problem
        .nodes()
        .iter()
        .filter(|node| {
            matches!(
                node.kind,
                IrKind::Real(RealKind::Compare(RealComparison::Le))
            )
        })
        .count();
    assert_eq!(pairs, 4);
}

#[test]
fn equality_of_reals_is_a_real_equality() {
    let (_, arena, result) = translated("(declare-const x Real)(declare-const y Real)", "(= x y)");
    assert_eq!(kind(&arena, result.roots[0]), IrKind::Ground(Ground::Equal));
}

#[test]
fn equality_chain_is_and_of_adjacent_equalities() {
    let (_, mut arena, result) = translated(
        "(declare-const x Real)(declare-const y Real)(declare-const z Real)",
        "(= x y z)",
    );
    let problem = arena.freeze_real_problem(&result.roots).unwrap();
    assert_eq!(
        problem
            .nodes()
            .iter()
            .filter(|node| node.kind == IrKind::Ground(Ground::Equal))
            .count(),
        2
    );
    assert_eq!(
        problem
            .nodes()
            .iter()
            .filter(|node| node.kind == IrKind::Ground(Ground::And))
            .count(),
        1
    );
}

#[test]
fn equality_of_booleans_is_a_ground_equality() {
    let (_, arena, result) = translated(
        "(declare-const b1 Bool)(declare-const b2 Bool)",
        "(= b1 b2)",
    );
    assert_eq!(kind(&arena, result.roots[0]), IrKind::Ground(Ground::Equal));
}

#[test]
fn distinct_at_real_and_boolean() {
    for (term, expected) in [
        ("(distinct x y z)", &[(0, 1), (0, 2), (1, 2)][..]),
        (
            "(distinct x y z w)",
            &[(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)][..],
        ),
    ] {
        let (_, arena, result) = translated(
            "(declare-const x Real)(declare-const y Real)(declare-const z Real)(declare-const w Real)", term,
        );
        let vars: Vec<_> = result.variables.iter().map(|v| v.node).collect();
        let assert_pair = |node, (left, right): (usize, usize)| {
            let view = arena.view(node).unwrap();
            assert_eq!(view.kind, IrKind::Ground(Ground::Distinct));
            assert_eq!(
                view.arguments().collect::<Vec<_>>(),
                vec![vars[left], vars[right]]
            );
        };
        let mut root = result.roots[0];
        for &pair in expected[1..].iter().rev() {
            let view = arena.view(root).unwrap();
            assert_eq!(view.kind, IrKind::Ground(Ground::And));
            let args: Vec<_> = view.arguments().collect();
            assert_eq!(args.len(), 2);
            assert_pair(args[1], pair);
            root = args[0];
        }
        assert_pair(root, expected[0]);
    }
    let (_, arena, result) = translated(
        "(declare-const x Real)(declare-const y Real)",
        "(distinct x y)",
    );
    assert_eq!(
        kind(&arena, result.roots[0]),
        IrKind::Ground(Ground::Distinct)
    );
    assert_eq!(arena.view(result.roots[0]).unwrap().arguments().count(), 2);
    let (_, arena, result) = translated(
        "(declare-const b1 Bool)(declare-const b2 Bool)",
        "(distinct b1 b2)",
    );
    assert_eq!(
        kind(&arena, result.roots[0]),
        IrKind::Ground(Ground::Distinct)
    );
}

#[test]
fn ite_keeps_its_branches_at_both_sorts() {
    let (context, arena, result) = translated(
        "(declare-const x Real)(declare-const y Real)(declare-const b Bool)",
        "(ite b x y)",
    );
    let view = arena.view(result.roots[0]).unwrap();
    assert_eq!(view.kind, IrKind::Ground(Ground::Ite));
    assert_eq!(view.arguments().count(), 3);
    real_sort(&context, result.roots[0], &arena);
    let (_, arena, result) = translated(
        "(declare-const b1 Bool)(declare-const b2 Bool)(declare-const c Bool)",
        "(ite c b1 b2)",
    );
    assert_eq!(kind(&arena, result.roots[0]), IrKind::Ground(Ground::Ite));
}

#[test]
fn xor_folds_left() {
    let (_, arena, result) = translated(
        "(declare-const b1 Bool)(declare-const b2 Bool)(declare-const b3 Bool)",
        "(xor b1 b2 b3)",
    );
    let root = arena.view(result.roots[0]).unwrap();
    assert_eq!(root.kind, IrKind::Ground(Ground::Xor));
    let arguments: Vec<IrId> = root.arguments().collect();
    assert_eq!(kind(&arena, arguments[0]), IrKind::Ground(Ground::Xor));
    assert!(!matches!(
        kind(&arena, arguments[1]),
        IrKind::Ground(Ground::Xor)
    ));
}

#[test]
fn boolean_connectives_lower_to_grounds() {
    let prefix = "(declare-const b1 Bool)(declare-const b2 Bool)";
    for (text, operator) in [
        ("(not b1)", Ground::Not),
        ("(and b1 b2)", Ground::And),
        ("(or b1 b2)", Ground::Or),
        ("(=> b1 b2)", Ground::Implies),
        ("true", Ground::BoolConst(true)),
        ("false", Ground::BoolConst(false)),
    ] {
        let (_, arena, result) = translated(prefix, text);
        assert_eq!(
            kind(&arena, result.roots[0]),
            IrKind::Ground(operator),
            "{text}"
        );
    }
}

#[test]
fn sharing_keeps_one_node_per_prepared_node() {
    let (environment, definitions, graph) = prepared(
        "(declare-const x Real)(declare-const y Real)",
        "(let ((shared (+ x y))) (= shared shared))",
    );
    let mut context = Context::new();
    let mut arena = IrArena::try_new(context.bool_sort()).unwrap();
    let result = lower(
        &definitions,
        std::slice::from_ref(&graph),
        &environment,
        &mut context,
        &mut arena,
        &control(),
        usize::MAX,
    )
    .unwrap();
    assert_eq!(result.prepared_nodes, graph.nodes.len());
    let problem = arena.freeze_real_problem(&result.roots).unwrap();
    assert_eq!(
        problem.nodes().len(),
        graph.nodes.len(),
        "every prepared node lowers to exactly one engine node"
    );
}

#[test]
fn thousand_uses_lowered_once() {
    let text = format!(
        "(let ((shared (+ x y))) (= {}))",
        vec!["shared"; 1000].join(" ")
    );
    let (environment, definitions, graph) =
        prepared("(declare-const x Real)(declare-const y Real)", &text);
    let mut context = Context::new();
    let mut arena = IrArena::try_new(context.bool_sort()).unwrap();
    let result = lower(
        &definitions,
        std::slice::from_ref(&graph),
        &environment,
        &mut context,
        &mut arena,
        &control(),
        usize::MAX,
    )
    .unwrap();
    assert_eq!(result.prepared_nodes, graph.nodes.len());
    assert_eq!(graph.nodes.len(), 4);
}

#[test]
fn definitions_inline_and_share() {
    let (environment, definitions, graph) = prepared(
        "(declare-const x Real)(define-fun d ((p Real)) Real (+ p p))",
        "(= (d x) (d x))",
    );
    let mut context = Context::new();
    let mut arena = IrArena::try_new(context.bool_sort()).unwrap();
    let result = lower(
        &definitions,
        std::slice::from_ref(&graph),
        &environment,
        &mut context,
        &mut arena,
        &control(),
        usize::MAX,
    )
    .unwrap();
    // assert graph: two x symbols, two calls, the equality (five prepared
    // nodes); the first call inlines the body (parameter plus add, two more);
    // the second call is the cache hit and touches no new prepared node
    assert_eq!(result.prepared_nodes, 7);
    let problem = arena.freeze_real_problem(&result.roots).unwrap();
    // engine: the variable x, one shared add, the equality
    assert_eq!(problem.nodes().len(), 3);
}

#[test]
fn a_definition_with_two_parameters_inlines_both() {
    let (environment, definitions, graph) = prepared(
        "(declare-const x Real)(declare-const y Real)(define-fun d ((p Real) (q Real)) Real (+ p q))",
        "(= (d x y) (d y x))",
    );
    let mut context = Context::new();
    let mut arena = IrArena::try_new(context.bool_sort()).unwrap();
    let result = lower(
        &definitions,
        std::slice::from_ref(&graph),
        &environment,
        &mut context,
        &mut arena,
        &control(),
        usize::MAX,
    )
    .unwrap();
    // the assert graph has seven prepared nodes (four symbols, two calls,
    // the equality); each call inlines the body (two parameters plus the add)
    assert_eq!(result.prepared_nodes, 13);
    let problem = arena.freeze_real_problem(&result.roots).unwrap();
    // x, y, two adds, the equality
    assert_eq!(problem.nodes().len(), 5);
}

#[test]
fn declarations_share_and_definitions_are_not_variables() {
    let (context, arena, result) = translated(
        "(declare-const x Real)(declare-const |unused name| Bool)(define-fun f ((p Real)) Real (+ p p))",
        "(= (f x) (+ x x))",
    );
    let mut names: Vec<_> = result.variables.iter().map(|v| v.name.as_str()).collect();
    names.sort_unstable();
    assert_eq!(names, ["unused name", "x"]);
    assert_eq!(context.storage_stats().live_declarations, 2);
    let variable = result
        .variables
        .iter()
        .find(|v| v.name == "x")
        .unwrap()
        .node;
    let mut pending = vec![result.roots[0]];
    while let Some(id) = pending.pop() {
        let view = arena.view(id).unwrap();
        if matches!(view.kind, IrKind::Ground(Ground::Apply(_))) {
            assert_eq!(id, variable);
        }
        pending.extend(view.arguments());
    }
}

#[test]
fn unary_minus_of_a_constant_defined_call_uses_the_folded_value() {
    // The call's constant comes from the definition summary, but its
    // inlined body is an `Add` over a parameter, so the child lowers to a
    // non-constant node. The unary minus must use the already-folded
    // constant instead of reading one back from the arena.
    let (_context, arena, result) =
        translated("(define-fun d ((p Real)) Real (+ p p))", "(- (d 2.0))");
    assert_eq!(arena.real_constant(result.roots[0]).unwrap(), exact("-4.0"));
    let (_context, arena, result) =
        translated("(define-fun d ((p Real)) Real (+ p p))", "(- (d 3.0))");
    assert_eq!(arena.real_constant(result.roots[0]).unwrap(), exact("-6.0"));
}
