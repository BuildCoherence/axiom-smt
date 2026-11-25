use crate::check_control::CheckControl;
use crate::engine::aig::AigBudget;
use crate::engine::bv_compose::{
    check_compiled, compile_bv, decide_bv_with_limits, BvOutcome, ComposeLimits,
};
use crate::engine::ir::{BvKind, BvProblem, IrArena, IrId};
use crate::query::CheckLimits;
use crate::term::{Context, Operator};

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

fn assert_checked_with_model(problem: &BvProblem, node: IrId) {
    let compiled = compile_bv(problem, &budget(), &control()).unwrap();
    assert!(compiled
        .operations
        .iter()
        .any(|record| record.source == node));
    assert!(matches!(
        check_compiled(&compiled, &control()).unwrap(),
        BvOutcome::Satisfiable(_)
    ));
}

#[test]
fn composed_path_checks_small_and_wide_shifts_and_their_models() {
    for width in [1, 4, 8, 64, 65] {
        for operation in [BvKind::Shl, BvKind::LShr, BvKind::AShr] {
            let mut context = Context::new();
            let boolean = context.bool_sort();
            let mut arena = IrArena::try_new(boolean).unwrap();
            let sort = arena.intern_bv_sort(&mut context, width).unwrap();
            let a = context.declare("a", &[], sort).unwrap();
            let b = context.declare("b", &[], sort).unwrap();
            let a = arena.intern_bv_variable(&context, a).unwrap();
            let b = arena.intern_bv_variable(&context, b).unwrap();
            let shifted = match operation {
                BvKind::Shl => arena.intern_bv_shl(a, b).unwrap(),
                BvKind::LShr => arena.intern_bv_lshr(a, b).unwrap(),
                BvKind::AShr => arena.intern_bv_ashr(a, b).unwrap(),
                _ => unreachable!(),
            };
            let equality = arena.intern_bv_equal(shifted, shifted).unwrap();
            let problem = arena.freeze_bv_problem(&[equality]).unwrap();
            assert_checked_with_model(&problem, shifted);

            let contradiction = arena
                .intern_ground(Operator::Not, boolean, &[equality])
                .unwrap();
            let problem = arena.freeze_bv_problem(&[contradiction]).unwrap();
            let (answer, metrics) = decide_bv_with_limits(
                &problem,
                &budget(),
                &ComposeLimits::for_budget(&budget()),
                &control(),
            )
            .unwrap();
            assert_eq!(answer, BvOutcome::Unsatisfiable);
            let expected = if width > 4 { 2 } else { 0 };
            assert_eq!(metrics.operations_above_four, expected);
            #[cfg(feature = "certify")]
            assert_eq!(metrics.compare_accepted, expected);
            #[cfg(not(feature = "certify"))]
            {
                assert_eq!(metrics.compare_accepted, 0);
                assert_eq!(metrics.compare_ns, 0);
            }
        }
    }
}
