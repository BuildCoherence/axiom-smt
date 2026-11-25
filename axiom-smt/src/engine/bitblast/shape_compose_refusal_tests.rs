use crate::check_control::CheckControl;
use crate::engine::aig::AigBudget;
use crate::engine::bv_compose::{compile_bv, decide_bv_with_limits, BvOutcome, ComposeLimits};
use crate::engine::ir::{BvProblem, IrArena, IrId};
use crate::query::CheckLimits;
use crate::term::{Context, Operator, Sort};

fn budget() -> AigBudget {
    AigBudget {
        max_vars: 100_000,
        max_clauses: 400_000,
        max_work: 1_000_000,
    }
}

fn control() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

fn constant(arena: &mut IrArena, sort: Sort, width: u32, phase: u32) -> IrId {
    arena
        .intern_bv_constant(
            sort,
            &(0..width)
                .map(|index| index % 3 == phase)
                .collect::<Vec<_>>(),
        )
        .unwrap()
}

fn assert_checked(problem: &BvProblem, node: IrId, satisfiable: bool) {
    let compiled = compile_bv(problem, &budget(), &control()).unwrap();
    assert!(compiled
        .operations
        .iter()
        .any(|record| record.source == node));
    let (answer, metrics) = decide_bv_with_limits(
        problem,
        &budget(),
        &ComposeLimits::for_budget(&budget()),
        &control(),
    )
    .unwrap();
    assert_eq!(matches!(answer, BvOutcome::Satisfiable(_)), satisfiable);
    if !satisfiable {
        assert_eq!(answer, BvOutcome::Unsatisfiable);
    }
    #[cfg(feature = "certify")]
    assert_eq!(metrics.operations_above_four, metrics.compare_accepted);
    #[cfg(not(feature = "certify"))]
    {
        assert_eq!(metrics.compare_accepted, 0);
        assert_eq!(metrics.compare_ns, 0);
    }
}

fn assert_word(context: &Context, arena: &mut IrArena, node: IrId) {
    let equality = arena.intern_bv_equal(node, node).unwrap();
    let problem = arena.freeze_bv_problem(&[equality]).unwrap();
    assert_checked(&problem, node, true);
    let contradiction = arena
        .intern_ground(Operator::Not, context.bool_sort(), &[equality])
        .unwrap();
    let problem = arena.freeze_bv_problem(&[contradiction]).unwrap();
    assert_checked(&problem, node, false);
}

#[test]
fn composed_path_checks_every_shape_kind_and_its_model() {
    for width in [1, 4, 8, 64, 65] {
        let mut context = Context::new();
        let mut arena = IrArena::try_new(context.bool_sort()).unwrap();
        let sort = arena.intern_bv_sort(&mut context, width).unwrap();
        let a = constant(&mut arena, sort, width, 0);
        let b = constant(&mut arena, sort, width, 1);
        let node = arena.intern_bv_not(a).unwrap();
        assert_word(&context, &mut arena, node);
        let node = arena.intern_bv_and(a, b).unwrap();
        assert_word(&context, &mut arena, node);
        let node = arena.intern_bv_or(a, b).unwrap();
        assert_word(&context, &mut arena, node);
        let node = arena.intern_bv_xor(a, b).unwrap();
        assert_word(&context, &mut arena, node);
        let node = arena.intern_bv_nand(a, b).unwrap();
        assert_word(&context, &mut arena, node);
        let node = arena.intern_bv_nor(a, b).unwrap();
        assert_word(&context, &mut arena, node);
        let node = arena.intern_bv_xnor(a, b).unwrap();
        assert_word(&context, &mut arena, node);
        let node = arena.intern_bv_comp(&mut context, a, b).unwrap();
        assert_word(&context, &mut arena, node);
        let node = arena.intern_bv_concat(&mut context, a, b).unwrap();
        assert_word(&context, &mut arena, node);
        let node = arena
            .intern_bv_extract(&mut context, a, width - 1, 0)
            .unwrap();
        assert_word(&context, &mut arena, node);
        let node = arena.intern_bv_repeat(&mut context, a, 2).unwrap();
        assert_word(&context, &mut arena, node);
        let node = arena.intern_bv_zero_extend(&mut context, a, 1).unwrap();
        assert_word(&context, &mut arena, node);
        let node = arena.intern_bv_sign_extend(&mut context, a, 1).unwrap();
        assert_word(&context, &mut arena, node);
        let node = arena.intern_bv_rotate_left(a, 1).unwrap();
        assert_word(&context, &mut arena, node);
        let node = arena.intern_bv_rotate_right(a, 1).unwrap();
        assert_word(&context, &mut arena, node);
    }
}
