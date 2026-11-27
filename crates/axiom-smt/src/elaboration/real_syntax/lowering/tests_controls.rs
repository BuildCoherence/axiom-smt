//! The lowering's tests: depth, stops and budgets, the typed refusals, and
//! the named alteration tests.

use std::time::Duration;

use super::{lower, Failure, Refusal};
use crate::check_control::{CheckControl, StopReason};
use crate::engine::ir::{IrArena, IrId, IrKind, RealComparison, RealKind};

use crate::query::{CancellationToken, CheckLimits};

use super::tests::{control, exact, kind, prepared, translated};
use crate::term::{Context, Operator as Ground};

#[test]
fn depth_two_hundred_thousand() {
    std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(|| {
            let text = format!("{}x{}", "(- ".repeat(200_000), ")".repeat(200_000));
            let (_, _arena, result) = translated("(declare-const x Real)", &text);
            assert_eq!(result.prepared_nodes, 200_001);
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn stop_and_budget_return_no_roots() {
    let (environment, definitions, graph) =
        prepared("(declare-const x Real)(declare-const y Real)", "(= x y)");
    for budget in 0..4 {
        let mut context = Context::new();
        let mut arena = IrArena::try_new(context.bool_sort()).unwrap();
        assert!(
            matches!(
                lower(
                    &definitions,
                    std::slice::from_ref(&graph),
                    &environment,
                    &mut context,
                    &mut arena,
                    &control(),
                    budget
                ),
                Err(Failure::Incomplete { bound }) if bound == budget
            ),
            "budget {budget}"
        );
    }
    let token = CancellationToken::new();
    token.cancel();
    let control = CheckControl::new(&CheckLimits {
        cancellation: Some(token),
        ..CheckLimits::default()
    });
    let mut context = Context::new();
    let mut arena = IrArena::try_new(context.bool_sort()).unwrap();
    assert_eq!(
        lower(
            &definitions,
            std::slice::from_ref(&graph),
            &environment,
            &mut context,
            &mut arena,
            &control,
            usize::MAX
        )
        .unwrap_err(),
        Failure::Stopped(StopReason::Cancelled)
    );
    assert_eq!(arena.len(), 0);
}

#[test]
fn stop_inside_lowering_is_polled() {
    use std::cell::Cell;
    let (environment, definitions, graph) = prepared(
        "(declare-const x Real)",
        &format!("{}x{}", "(- ".repeat(2000), ")".repeat(2000)),
    );
    let polls = std::rc::Rc::new(Cell::new(0));
    let observed = std::rc::Rc::clone(&polls);
    let control = CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(Duration::from_secs(2)),
            ..CheckLimits::default()
        },
        move || {
            let n = observed.get();
            observed.set(n + 1);
            Duration::from_secs(n as u64)
        },
    );
    let mut context = Context::new();
    let mut arena = IrArena::try_new(context.bool_sort()).unwrap();
    assert_eq!(
        lower(
            &definitions,
            std::slice::from_ref(&graph),
            &environment,
            &mut context,
            &mut arena,
            &control,
            usize::MAX
        )
        .unwrap_err(),
        Failure::Stopped(StopReason::TimedOut)
    );
    assert!(polls.get() >= 2, "polled {:#?}", polls.get());
}

#[test]
fn budget_is_counted() {
    // no declarations: a single literal charges exactly one node
    let (environment, definitions, graph) = prepared("", "3.25");
    let mut context = Context::new();
    let mut arena = IrArena::try_new(context.bool_sort()).unwrap();
    assert!(matches!(
        lower(
            &definitions,
            std::slice::from_ref(&graph),
            &environment,
            &mut context,
            &mut arena,
            &control(),
            0
        ),
        Err(Failure::Incomplete { bound: 0 })
    ));
    let mut context = Context::new();
    let mut arena = IrArena::try_new(context.bool_sort()).unwrap();
    assert!(lower(
        &definitions,
        std::slice::from_ref(&graph),
        &environment,
        &mut context,
        &mut arena,
        &control(),
        1
    )
    .is_ok());
}

#[test]
fn uf_over_real_is_refused_and_named() {
    let (environment, definitions, graph) = prepared(
        "(declare-fun f (Real Real) Real)(declare-const x Real)(declare-const y Real)",
        "(f x y)",
    );
    let mut context = Context::new();
    let mut arena = IrArena::try_new(context.bool_sort()).unwrap();
    let f_id = environment
        .symbol_by_name
        .get("f")
        .copied()
        .expect("f declared");
    assert_eq!(
        lower(
            &definitions,
            std::slice::from_ref(&graph),
            &environment,
            &mut context,
            &mut arena,
            &control(),
            usize::MAX
        )
        .unwrap_err(),
        Failure::Refused(Refusal::UninterpretedFunction(f_id))
    );
}

#[test]
fn a_constant_at_a_declared_sort_is_refused_and_named() {
    let (environment, definitions, graph) =
        prepared("(declare-sort S1 0)(declare-fun c () S1)", "c");
    let mut context = Context::new();
    let mut arena = IrArena::try_new(context.bool_sort()).unwrap();
    assert_eq!(
        lower(
            &definitions,
            std::slice::from_ref(&graph),
            &environment,
            &mut context,
            &mut arena,
            &control(),
            usize::MAX
        )
        .unwrap_err(),
        Failure::Refused(Refusal::ConstantAtDeclaredSort(0))
    );
}

#[test]
fn an_equality_at_a_declared_sort_is_refused_and_named() {
    let (environment, definitions, graph) = prepared(
        "(declare-sort S1 0)(declare-fun a () S1)(declare-fun b () S1)",
        "(= a b)",
    );
    let mut context = Context::new();
    let mut arena = IrArena::try_new(context.bool_sort()).unwrap();
    assert_eq!(
        lower(
            &definitions,
            std::slice::from_ref(&graph),
            &environment,
            &mut context,
            &mut arena,
            &control(),
            usize::MAX
        )
        .unwrap_err(),
        Failure::Refused(Refusal::EqualityAtDeclaredSort(0))
    );
}

#[test]
fn a_distinct_at_a_declared_sort_is_refused_and_named() {
    let (environment, definitions, graph) = prepared(
        "(declare-sort S1 0)(declare-fun a () S1)(declare-fun b () S1)",
        "(distinct a b)",
    );
    let mut context = Context::new();
    let mut arena = IrArena::try_new(context.bool_sort()).unwrap();
    assert_eq!(
        lower(
            &definitions,
            std::slice::from_ref(&graph),
            &environment,
            &mut context,
            &mut arena,
            &control(),
            usize::MAX
        )
        .unwrap_err(),
        Failure::Refused(Refusal::DistinctAtDeclaredSort(0))
    );
}

#[test]
fn an_ite_at_a_declared_sort_is_refused_and_named() {
    let (environment, definitions, graph) = prepared(
        "(declare-sort S1 0)(declare-fun a () S1)(declare-fun b () S1)(declare-const c Bool)",
        "(ite c a b)",
    );
    let mut context = Context::new();
    let mut arena = IrArena::try_new(context.bool_sort()).unwrap();
    assert_eq!(
        lower(
            &definitions,
            std::slice::from_ref(&graph),
            &environment,
            &mut context,
            &mut arena,
            &control(),
            usize::MAX
        )
        .unwrap_err(),
        Failure::Refused(Refusal::IteAtDeclaredSort(0))
    );
}
#[test]
fn a_definition_at_a_declared_sort_is_refused_and_named() {
    let (environment, definitions, graph) = prepared(
        "(declare-sort S1 0)(declare-fun a () S1)(define-fun d () S1 a)",
        "d",
    );
    let mut context = Context::new();
    let mut arena = IrArena::try_new(context.bool_sort()).unwrap();
    let d_id = environment
        .definition_by_name
        .get("d")
        .copied()
        .expect("d defined");
    assert_eq!(
        lower(
            &definitions,
            std::slice::from_ref(&graph),
            &environment,
            &mut context,
            &mut arena,
            &control(),
            usize::MAX
        )
        .unwrap_err(),
        Failure::Refused(Refusal::DefinedFunctionAtDeclaredSort(d_id))
    );
}

/// The named alteration tests: each pins the node structure one planned
/// mutation would change.

#[test]
fn gt_as_ge_is_red() {
    // gt_is_gt_not_ge is the witness; this names the mutation target.
    let (_, arena, result) = translated("(declare-const x Real)(declare-const y Real)", "(> x y)");
    assert_eq!(
        kind(&arena, result.roots[0]),
        IrKind::Real(RealKind::Compare(RealComparison::Gt))
    );
}

#[test]
fn lt_as_le_is_red() {
    let (_, arena, result) = translated("(declare-const x Real)(declare-const y Real)", "(< x y)");
    assert_eq!(
        kind(&arena, result.roots[0]),
        IrKind::Real(RealKind::Compare(RealComparison::Lt))
    );
}

#[test]
fn division_multiplying_is_red() {
    // division_by_a_nonzero_constant_is_a_scale is the witness: the factor is
    // the exact reciprocal, not the divisor
    let (_, mut arena, result) = translated("(declare-const x Real)", "(/ x 3)");
    let problem = arena.freeze_real_problem(&result.roots).unwrap();
    assert!(problem
        .nodes()
        .iter()
        .any(|node| node.factor.as_ref() == Some(&exact("1/3"))));
}

#[test]
fn scale_inverted_is_red() {
    // product_with_one_constant_is_a_scale is the witness: the factor is the
    // constant, not its reciprocal
    let (_, mut arena, result) = translated("(declare-const x Real)", "(* 3 x)");
    let problem = arena.freeze_real_problem(&result.roots).unwrap();
    assert!(problem
        .nodes()
        .iter()
        .any(|node| node.factor.as_ref() == Some(&exact("3"))));
}

#[test]
fn chain_join_or_is_red() {
    // chain_is_all_adjacent_pairs is the witness: the chain's join is the
    // existing ground and, never an or
    let (_, arena, result) = translated(
        "(declare-const x Real)(declare-const y Real)(declare-const z Real)",
        "(> x y z)",
    );
    assert_eq!(kind(&arena, result.roots[0]), IrKind::Ground(Ground::And));
}

#[test]
fn chain_first_pair_only_is_red() {
    // chain_is_all_adjacent_pairs is the witness: both pairs survive
    let (_, mut arena, result) = translated(
        "(declare-const x Real)(declare-const y Real)(declare-const z Real)",
        "(> x y z)",
    );
    let problem = arena.freeze_real_problem(&result.roots).unwrap();
    assert_eq!(
        problem
            .nodes()
            .iter()
            .filter(|node| {
                matches!(
                    node.kind,
                    IrKind::Real(RealKind::Compare(RealComparison::Gt))
                )
            })
            .count(),
        2
    );
}

#[test]
fn minus_right_nested_is_red() {
    // n_ary_minus_is_a_left_fold is the witness
    let (_, arena, result) = translated(
        "(declare-const x Real)(declare-const y Real)(declare-const z Real)",
        "(- x y z)",
    );
    let root = arena.view(result.roots[0]).unwrap();
    let arguments: Vec<IrId> = root.arguments().collect();
    assert_eq!(kind(&arena, arguments[0]), IrKind::Real(RealKind::Subtract));
    assert!(!matches!(
        kind(&arena, arguments[1]),
        IrKind::Real(RealKind::Subtract)
    ));
}

#[test]
fn xor_right_folded_is_red() {
    // xor_folds_left is the witness
    let (_, arena, result) = translated(
        "(declare-const b1 Bool)(declare-const b2 Bool)(declare-const b3 Bool)",
        "(xor b1 b2 b3)",
    );
    let root = arena.view(result.roots[0]).unwrap();
    let arguments: Vec<IrId> = root.arguments().collect();
    assert_eq!(kind(&arena, arguments[0]), IrKind::Ground(Ground::Xor));
    assert!(!matches!(
        kind(&arena, arguments[1]),
        IrKind::Ground(Ground::Xor)
    ));
}

#[test]
fn sharing_dropped_is_red() {
    // sharing_keeps_one_node_per_prepared_node is the witness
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
    assert_eq!(problem.nodes().len(), graph.nodes.len());
}

#[test]
fn distinct_expansion_polls_before_the_complete_tree_is_built() {
    use std::cell::Cell;
    use std::rc::Rc;
    const OPERANDS: usize = 40;
    let declarations: String = (0..OPERANDS)
        .map(|index| format!("(declare-const x{index} Real)"))
        .collect();
    let names: Vec<_> = (0..OPERANDS).map(|index| format!("x{index}")).collect();
    let (environment, definitions, graph) =
        prepared(&declarations, &format!("(distinct {})", names.join(" ")));
    let polls = Rc::new(Cell::new(0));
    let observed = Rc::clone(&polls);
    let control = CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(Duration::from_secs(3)),
            ..CheckLimits::default()
        },
        move || {
            let n = observed.get();
            observed.set(n + 1);
            Duration::from_secs(n as u64)
        },
    );
    let mut context = Context::new();
    let mut arena = IrArena::try_new(context.bool_sort()).unwrap();
    assert_eq!(
        lower(
            &definitions,
            std::slice::from_ref(&graph),
            &environment,
            &mut context,
            &mut arena,
            &control,
            usize::MAX
        )
        .unwrap_err(),
        Failure::Stopped(StopReason::TimedOut)
    );
    assert!(
        arena.len() > OPERANDS + 1,
        "stopped before pair generation: {}",
        arena.len()
    );
    let complete = OPERANDS + OPERANDS * (OPERANDS - 1) - 1;
    assert!(
        arena.len() < complete,
        "stopped only after expansion: {}",
        arena.len()
    );
}
