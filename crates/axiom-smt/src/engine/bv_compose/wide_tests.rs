use super::tests::checked_with_limits;
use super::*;
use crate::engine::ir::IrArena;
use crate::query::CheckLimits;
use crate::term::Context;

fn control() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

fn budget() -> AigBudget {
    AigBudget {
        max_vars: 1_000_000,
        max_clauses: 4_000_000,
        max_work: 10_000_000,
    }
}

struct Fixture {
    arena: IrArena,
    boolean: Sort,
    sort: Sort,
    x: IrId,
    y: IrId,
}

impl Fixture {
    fn new(width: u32) -> Self {
        let mut context = Context::new();
        let boolean = context.bool_sort();
        let mut arena = IrArena::try_new(boolean).unwrap();
        let sort = arena.intern_bv_sort(&mut context, width).unwrap();
        let x = context.declare("x", &[], sort).unwrap();
        let y = context.declare("y", &[], sort).unwrap();
        let x = arena.intern_bv_variable(&context, x).unwrap();
        let y = arena.intern_bv_variable(&context, y).unwrap();
        Self {
            arena,
            boolean,
            sort,
            x,
            y,
        }
    }

    fn constant(&mut self, width: u32, set: &[u32]) -> IrId {
        self.arena
            .intern_bv_constant(
                self.sort,
                &(0..width)
                    .map(|index| set.contains(&index))
                    .collect::<Vec<_>>(),
            )
            .unwrap()
    }

    fn boolean(&mut self, operator: Operator, arguments: &[IrId]) -> IrId {
        self.arena
            .intern_ground(operator, self.boolean, arguments)
            .unwrap()
    }

    fn equal_problem(&mut self, left: IrId, right: IrId) -> BvProblem {
        let root = self.arena.intern_bv_equal(left, right).unwrap();
        self.arena.freeze_bv_problem(&[root]).unwrap()
    }
}

#[test]
fn width_five_uses_compare() {
    let mut f = Fixture::new(5);
    let problem = f.equal_problem(f.x, f.y);
    let (answer, metrics) = checked_with_limits(
        &problem,
        &budget(),
        &ComposeLimits::for_budget(&budget()),
        &control(),
    )
    .unwrap();
    assert!(matches!(answer, BvOutcome::Satisfiable(_)));
    assert_eq!(
        (metrics.operations_above_four, metrics.compare_accepted),
        (1, 1)
    );
}

#[test]
fn wide_compare_rejects_changed_result() {
    let mut f = Fixture::new(65);
    let sum = f.arena.intern_bv_add(f.x, f.y).unwrap();
    let problem = f.equal_problem(sum, f.x);
    let mut compiled = compile_bv(&problem, &budget(), &control()).unwrap();
    let operation = compiled
        .operations
        .iter_mut()
        .find(|operation| operation.operator == "bvadd")
        .unwrap();
    operation.result[64] = BitRoot::False;
    compiled.sealed_operations = compiled.operations.clone();
    let accepted = check_bit_blast(&compiled.payload).unwrap();
    assert!(matches!(
        check_operation_records(&compiled, &accepted, &control()),
        Err(ComposeError::Compare(_, _))
    ));
}

#[test]
fn compare_budget_is_typed() {
    let mut f = Fixture::new(5);
    let problem = f.equal_problem(f.x, f.y);
    let mut limits = ComposeLimits::for_budget(&budget());
    limits.compare_work = 0;
    let compiled = compile_bv_with_limits(&problem, &budget(), &limits, &control()).unwrap();
    assert!(matches!(
        check_compiled(&compiled, &control()),
        Err(ComposeError::Compare(_, CompareError::Work(_)))
    ));
    assert_eq!(compiled.metrics.borrow().compare_accepted, 0);
}

#[test]
fn compile_loop_polls_before_the_next_kind() {
    use std::cell::Cell;
    use std::rc::Rc;
    use std::time::Duration;
    let mut f = Fixture::new(5);
    let unsupported = f.arena.intern_bv_not(f.x).unwrap();
    let problem = f.equal_problem(unsupported, f.x);
    let polls = Rc::new(Cell::new(0));
    let observed = Rc::clone(&polls);
    let control = CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(Duration::from_secs(1)),
            ..CheckLimits::default()
        },
        move || {
            let next = observed.get() + 1;
            observed.set(next);
            if next >= 3 {
                Duration::from_secs(1)
            } else {
                Duration::ZERO
            }
        },
    );
    assert!(matches!(
        compile_bv(&problem, &budget(), &control),
        Err(ComposeError::Stopped(StopReason::TimedOut))
    ));
}

#[test]
fn wide_model_roundtrips_every_bit() {
    for width in [5, 63, 64, 65, 100, 257] {
        let mut f = Fixture::new(width);
        let pattern = [0, 2, width - 1];
        let constant = f.constant(width, &pattern);
        let problem = f.equal_problem(f.x, constant);
        let (answer, _) = decide_bv_with_limits(
            &problem,
            &budget(),
            &ComposeLimits::for_budget(&budget()),
            &control(),
        )
        .unwrap();
        let BvOutcome::Satisfiable(candidate) = answer else {
            panic!("sat")
        };
        let value = candidate
            .nodes
            .iter()
            .find(|node| node.source == f.x)
            .unwrap();
        assert_eq!(
            value.bits,
            (0..width)
                .map(|index| pattern.contains(&index))
                .collect::<Vec<_>>()
        );
        let mut bad = candidate;
        bad.nodes
            .iter_mut()
            .find(|node| node.source == constant)
            .unwrap()
            .bits[usize::try_from(width - 1).unwrap()] ^= true;
        assert!(matches!(
            wide::validate_candidate_controlled(&problem, &bad, &control(), usize::MAX),
            Err(ComposeError::ValueMismatch(_))
        ));
    }
}

#[test]
fn decode_requires_independent_evaluation() {
    let mut f = Fixture::new(65);
    let constant = f.constant(65, &[64]);
    let problem = f.equal_problem(f.x, constant);
    let compiled = compile_bv(&problem, &budget(), &control()).unwrap();
    let model = vec![LBool::False; usize::try_from(compiled.payload.num_vars).unwrap()];
    assert!(matches!(
        decode_controlled(&compiled, &compiled.manifest, &model, &control()),
        Err(ComposeError::RootFalse(_))
    ));
}

#[test]
fn shifts_and_models_are_checked_by_the_evaluator() {
    for width in [1, 2, 3, 4, 5, 65, 100, 257] {
        for operation in [BvKind::Shl, BvKind::LShr, BvKind::AShr] {
            let mut f = Fixture::new(width);
            let shifted = match operation {
                BvKind::Shl => f.arena.intern_bv_shl(f.x, f.y).unwrap(),
                BvKind::LShr => f.arena.intern_bv_lshr(f.x, f.y).unwrap(),
                BvKind::AShr => f.arena.intern_bv_ashr(f.x, f.y).unwrap(),
                _ => unreachable!(),
            };
            let equal = f.arena.intern_bv_equal(shifted, f.x).unwrap();
            let false_node = f.boolean(Operator::BoolConst(false), &[]);
            let root = f.boolean(Operator::And, &[equal, false_node]);
            let problem = f.arena.freeze_bv_problem(&[root]).unwrap();
            let (answer, metrics) = checked_with_limits(
                &problem,
                &budget(),
                &ComposeLimits::for_budget(&budget()),
                &control(),
            )
            .unwrap();
            assert_eq!(answer, BvOutcome::Unsatisfiable);
            let expected = if width > 4 { 2 } else { 0 };
            assert_eq!(metrics.operations_above_four, expected);
            if width > 4 {
                assert_eq!(metrics.compare_accepted, expected);
            } else {
                assert!(metrics.compare_accepted <= 2);
            }
            let problem = f.arena.freeze_bv_problem(&[equal]).unwrap();
            let answer = decide_bv(&problem, &budget(), &control()).unwrap();
            let BvOutcome::Satisfiable(candidate) = answer else {
                panic!("sat")
            };
            wide::validate_candidate_controlled(&problem, &candidate, &control(), usize::MAX)
                .unwrap();
        }
    }
}

#[test]
fn short_operation_results_are_refused() {
    let mut f = Fixture::new(65);
    let sum = f.arena.intern_bv_add(f.x, f.y).unwrap();
    let problem = f.equal_problem(sum, f.x);
    let mut compiled = compile_bv(&problem, &budget(), &control()).unwrap();
    let operation = compiled
        .operations
        .iter_mut()
        .find(|operation| operation.operator == "bvadd")
        .unwrap();
    operation.result.pop();
    compiled.sealed_operations = compiled.operations.clone();
    let accepted = check_bit_blast(&compiled.payload).unwrap();
    assert!(matches!(
        check_operation_records(&compiled, &accepted, &control()),
        Err(ComposeError::Compare(_, CompareError::Shape(_)))
    ));
}

#[test]
fn model_and_node_budgets_leave_no_partial_outcome() {
    let mut f = Fixture::new(65);
    let problem = f.equal_problem(f.x, f.y);
    let mut limits = ComposeLimits::for_budget(&budget());
    limits.max_nodes = 0;
    assert!(matches!(
        compile_bv_with_limits(&problem, &budget(), &limits, &control()),
        Err(ComposeError::NodeBudget { limit: 0 })
    ));
    limits.max_nodes = problem.nodes().len();
    limits.model_nodes = 0;
    assert!(matches!(
        decide_bv_with_limits(&problem, &budget(), &limits, &control()),
        Err(ComposeError::ModelNodeBudget { limit: 0 })
    ));
}

#[test]
fn wide_selected_bits_and_boolean_distinct_use_independent_nodes() {
    let mut f = Fixture::new(65);
    let selected = f.arena.intern_bv_bit_select(f.x, 64).unwrap();
    let truth = f.boolean(Operator::BoolConst(true), &[]);
    let root = f.boolean(Operator::Distinct, &[selected, truth]);
    let problem = f.arena.freeze_bv_problem(&[root]).unwrap();
    let answer = decide_bv(&problem, &budget(), &control()).unwrap();
    let BvOutcome::Satisfiable(candidate) = answer else {
        panic!("sat")
    };
    assert!(
        !candidate
            .nodes
            .iter()
            .find(|node| node.source == f.x)
            .unwrap()
            .bits[64]
    );
    let mut bad = candidate;
    bad.nodes
        .iter_mut()
        .find(|node| node.source == selected)
        .unwrap()
        .bits[0] ^= true;
    assert!(wide::validate_candidate_controlled(&problem, &bad, &control(), usize::MAX).is_err());
}

#[test]
fn signed_division_overflow_is_exact_above_sixty_four() {
    for width in [64, 65, 100] {
        for expected in [true, false] {
            let mut f = Fixture::new(width);
            let numerator = f.constant(width, &[width - 1]);
            let denominator = f.constant(width, &(0..width).collect::<Vec<_>>());
            let left = f.arena.intern_bv_equal(f.x, numerator).unwrap();
            let right = f.arena.intern_bv_equal(f.y, denominator).unwrap();
            let overflow = f
                .arena
                .intern_bv_overflow(BvOverflow::Sdivo, &[f.x, f.y])
                .unwrap();
            let assertion = if expected {
                overflow
            } else {
                f.boolean(Operator::Not, &[overflow])
            };
            let problem = f
                .arena
                .freeze_bv_problem(&[left, right, assertion])
                .unwrap();
            let (answer, metrics) = checked_with_limits(
                &problem,
                &budget(),
                &ComposeLimits::for_budget(&budget()),
                &control(),
            )
            .unwrap();
            if expected {
                let BvOutcome::Satisfiable(candidate) = answer else {
                    panic!("sat")
                };
                wide::validate_candidate_controlled(&problem, &candidate, &control(), usize::MAX)
                    .unwrap();
            } else {
                assert_eq!(answer, BvOutcome::Unsatisfiable);
            }
            assert_eq!(
                (metrics.operations_above_four, metrics.compare_accepted),
                (3, 3)
            );
        }
    }
}
