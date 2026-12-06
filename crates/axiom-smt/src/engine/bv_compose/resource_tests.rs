use super::tests::{budget, checked_with_limits, control};
use super::*;
use crate::engine::aig::AigBudgetKind;
use crate::engine::ir::IrArena;
use crate::query::{CancellationToken, CheckLimits};
use crate::term::Context;
use std::cell::Cell;
use std::rc::Rc;
use std::time::Duration;

struct Fixture {
    context: Context,
    arena: IrArena,
    boolean: Sort,
    sort: Sort,
    words: Vec<IrId>,
}

impl Fixture {
    fn new(width: u32, count: usize) -> Self {
        let mut context = Context::new();
        let boolean = context.bool_sort();
        let mut arena = IrArena::try_new(boolean).unwrap();
        let sort = arena.intern_bv_sort(&mut context, width).unwrap();
        let words = (0..count)
            .map(|i| {
                let declaration = context.declare(format!("x{i}"), &[], sort).unwrap();
                arena.intern_bv_variable(&context, declaration).unwrap()
            })
            .collect();
        Self {
            context,
            arena,
            boolean,
            sort,
            words,
        }
    }

    fn distinct(&mut self) -> BvProblem {
        let root = self.arena.intern_bv_distinct(&self.words).unwrap();
        self.arena.freeze_bv_problem(&[root]).unwrap()
    }

    fn equality(&mut self) -> BvProblem {
        let root = self
            .arena
            .intern_bv_equal(self.words[0], self.words[1])
            .unwrap();
        self.arena.freeze_bv_problem(&[root]).unwrap()
    }

    fn chain(&mut self, count: usize) -> BvProblem {
        let mut word = self.words[0];
        for _ in 0..count {
            word = self.arena.intern_bv_not(word).unwrap();
        }
        let root = self.arena.intern_bv_equal(word, self.words[0]).unwrap();
        self.arena.freeze_bv_problem(&[root]).unwrap()
    }
}

fn timed_poll(stop_at: usize) -> CheckControl {
    let count = Rc::new(Cell::new(0));
    CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(Duration::from_secs(1)),
            ..CheckLimits::default()
        },
        move || {
            count.set(count.get() + 1);
            if count.get() >= stop_at {
                Duration::from_secs(1)
            } else {
                Duration::ZERO
            }
        },
    )
}

fn refused_work(result: Result<CompiledBv, ComposeError>, needed: usize, allowed: usize) {
    assert!(
        matches!(result, Err(ComposeError::Lower(AigError::Exhausted {
        kind: AigBudgetKind::Work, needed: actual, allowed: cap,
    })) if actual == needed && cap == allowed)
    );
}

#[test]
fn quadratic_distinct_precheck_refuses_before_any_gate() {
    let mut f = Fixture::new(1, 80);
    let problem = f.distinct();
    let mut b = budget();
    b.max_work = 3_000;
    let mut limits = ComposeLimits::for_budget(&b);
    limits.max_gates = 0;
    // 3160 pairs * 5 gates is a per-operation construction peak.
    refused_work(
        compile_bv_with_limits(&problem, &b, &limits, &control()),
        15_800,
        3_000,
    );
    assert_eq!(
        wide::construction_work(IrKind::Ground(Operator::Distinct), &vec![1; 2_000], 1),
        9_999_006
    );
}

#[test]
fn gate_free_chain_charges_only_retained_slots_cumulatively() {
    let mut f = Fixture::new(1, 1);
    let problem = f.chain(10);
    let mut b = budget();
    b.max_work = 100;
    assert_eq!(resources::preflight(&problem, &b, &control()), Ok(106));
    assert!(compile_bv(&problem, &b, &control()).is_ok());
}

#[test]
fn construction_charges_saturate_instead_of_wrapping() {
    assert_eq!(
        wide::construction_work(IrKind::Ground(Operator::Distinct), &[usize::MAX; 3], 1),
        usize::MAX
    );
    assert_eq!(
        wide::construction_work(IrKind::BitVector(BvKind::Multiply), &[usize::MAX; 2], 1),
        usize::MAX
    );
    assert_eq!(
        wide::construction_work(
            IrKind::Ground(Operator::Distinct),
            &vec![usize::try_from(u32::MAX).unwrap(); 100_000],
            1,
        ),
        usize::MAX,
    );
}

#[test]
fn preflight_polls_while_counting_nodes_and_operands() {
    let mut f = Fixture::new(1, 400);
    let problem = f.distinct();
    assert_eq!(
        resources::preflight(&problem, &budget(), &timed_poll(2)),
        Err(ComposeError::Stopped(StopReason::TimedOut))
    );
}

#[test]
fn projection_index_polls_during_index_construction() {
    let mut f = Fixture::new(1, 400);
    let problem = f.distinct();
    let projections: Vec<_> = problem
        .nodes()
        .iter()
        .map(|node| NodeProjection {
            source: node.id,
            width: Some(1),
            edges: vec![AigLit::FALSE],
        })
        .collect();
    assert!(matches!(
        resources::projection_index(&projections, &timed_poll(2)),
        Err(ComposeError::Stopped(StopReason::TimedOut))
    ));
}

#[test]
fn decode_width_loop_polls_before_next_projection() {
    let mut f = Fixture::new(1, 1);
    let problem = f.chain(400);
    let nodes: Vec<_> = problem
        .nodes()
        .iter()
        .take(256)
        .map(|node| NodeProjection {
            source: node.id,
            width: node.width.map(|w| w.get()),
            edges: vec![AigLit::FALSE],
        })
        .collect();
    let index = resources::projection_index(&nodes, &control()).unwrap();
    assert_eq!(
        resources::check_projection_widths(
            &problem,
            ProjectionView::new(&nodes, &index),
            &timed_poll(2)
        ),
        Err(ComposeError::Stopped(StopReason::TimedOut))
    );
}

#[test]
fn operation_build_loop_polls_before_next_record() {
    let mut f = Fixture::new(1, 400);
    let problem = f.distinct();
    let mut small = Fixture::new(1, 2);
    let compiled = compile_bv(&small.equality(), &budget(), &control()).unwrap();
    let index = FxHashMap::default();
    assert_eq!(
        build_operation_records(
            &problem,
            ProjectionView::new(&[], &index),
            &compiled.payload,
            &FxHashMap::default(),
            &timed_poll(2)
        ),
        Err(ComposeError::Stopped(StopReason::TimedOut))
    );
}

#[test]
fn indexed_projection_preserves_source_identity_and_missing_errors() {
    let mut f = Fixture::new(1, 2);
    let problem = f.equality();
    let compiled = compile_bv(&problem, &budget(), &control()).unwrap();
    let mut nodes = compiled.manifest.nodes.clone();
    nodes.reverse();
    let index = resources::projection_index(&nodes, &control()).unwrap();
    for expected in &compiled.manifest.nodes {
        assert_eq!(
            ProjectionView::new(&nodes, &index).get(expected.source),
            Ok(expected)
        );
    }
    let missing = FxHashMap::default();
    assert_eq!(
        ProjectionView::new(&nodes, &missing).get(f.words[0]),
        Err(ComposeError::MissingNode(f.words[0]))
    );
}

#[test]
fn decision_entries_normalize_compile_check_and_decode_stops() {
    let mut f = Fixture::new(5, 2);
    let problem = f.equality();
    let token = CancellationToken::new();
    token.cancel();
    let stopped = CheckControl::new(&CheckLimits {
        cancellation: Some(token),
        ..CheckLimits::default()
    });
    assert_eq!(
        decide_bv(&problem, &budget(), &stopped),
        Ok(BvOutcome::Unknown(StopReason::Cancelled))
    );
    assert_eq!(
        decide_bv_with_limits(
            &problem,
            &budget(),
            &ComposeLimits::for_budget(&budget()),
            &stopped
        ),
        Ok((
            BvOutcome::Unknown(StopReason::Cancelled),
            Metrics::default()
        ))
    );
    let compiled = compile_bv(&problem, &budget(), &control()).unwrap();
    assert_eq!(
        check_compiled(&compiled, &stopped),
        Ok(BvOutcome::Unknown(StopReason::Cancelled))
    );
    // Measure a complete run so newly checked stages cannot outgrow an arbitrary sweep cap.
    let polls = Rc::new(Cell::new(0));
    let measured = Rc::clone(&polls);
    let complete = CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(Duration::from_secs(1)),
            ..CheckLimits::default()
        },
        move || {
            measured.set(measured.get() + 1);
            Duration::ZERO
        },
    );
    assert!(matches!(
        check_compiled(&compiled, &complete),
        Ok(BvOutcome::Satisfiable(_))
    ));
    // Walk every deterministic poll boundary, including checking and decoding/evaluation.
    let mut saw_sat = false;
    for stop_at in 1..=polls.get() + 1 {
        match check_compiled(&compiled, &timed_poll(stop_at)) {
            Ok(BvOutcome::Unknown(StopReason::TimedOut)) => {}
            Ok(BvOutcome::Satisfiable(_)) => {
                saw_sat = true;
                break;
            }
            result => panic!("inconsistent stop at {stop_at}: {result:?}"),
        }
    }
    assert!(saw_sat);
}

#[test]
fn correlated_operand_cuts_require_a_matching_structural_receipt() {
    let mut f = Fixture::new(1, 2);
    let gate = f.arena.intern_bv_and(f.words[0], f.words[1]).unwrap();
    let absorbed = f.arena.intern_bv_and(gate, f.words[0]).unwrap();
    let root = f.arena.intern_bv_equal(absorbed, gate).unwrap();
    let problem = f.arena.freeze_bv_problem(&[root]).unwrap();
    let mut compiled = compile_bv(&problem, &budget(), &control()).unwrap();
    let accepted = check_bit_blast(&compiled.payload).unwrap();
    let index = compiled
        .operations
        .iter()
        .position(|op| op.source == absorbed)
        .unwrap();
    let record = bv_record(&compiled.operations[index], &control()).unwrap();
    assert!(matches!(
        check_bv_op(&accepted, &record),
        Err(BvOpError::WordMismatch { .. })
    ));
    check_operation_records_inner(&compiled, &accepted, &control()).unwrap();
    assert!(compiled.metrics.borrow().compare_accepted > 0);
    assert!(matches!(
        check_compiled(&compiled, &control()),
        Ok(BvOutcome::Satisfiable(_))
    ));

    let wrong_receipt = check_operations(
        &compiled,
        &accepted,
        &control(),
        |payload, record, work, control| {
            let mut changed = record.clone();
            changed.ident += 1;
            check_bv_op_circuit_controlled(payload, &changed, work, control)
        },
    );
    assert_eq!(wrong_receipt, Err(ComposeError::OperationBindingChanged));

    compiled.operations[index].result[0] = BitRoot::False;
    compiled.sealed_operations = compiled.operations.clone();
    assert!(matches!(
        check_operation_records_inner(&compiled, &accepted, &control()),
        Err(ComposeError::Compare(source, _)) if source == absorbed
    ));
}

#[test]
fn receipt_for_another_record_is_operation_binding_changed() {
    let mut f = Fixture::new(5, 2);
    let compiled = compile_bv(&f.equality(), &budget(), &control()).unwrap();
    let accepted = check_bit_blast(&compiled.payload).unwrap();
    let result = check_operations(
        &compiled,
        &accepted,
        &control(),
        |payload, record, work, control| {
            let mut other = record.clone();
            other.ident = 1;
            assert!(*record != other);
            check_bv_op_circuit_controlled(payload, &other, work, control)
        },
    );
    assert_eq!(result, Err(ComposeError::OperationBindingChanged));
    assert_eq!(compiled.metrics.borrow().compare_accepted, 0);
}

#[test]
fn receipt_for_another_artifact_is_operation_binding_changed() {
    let mut f = Fixture::new(5, 2);
    let compiled = compile_bv(&f.equality(), &budget(), &control()).unwrap();
    let accepted = check_bit_blast(&compiled.payload).unwrap();
    let mut payload = compiled.payload.clone();
    payload.identities[0] += 100;
    let other = check_bit_blast(&payload).unwrap();
    assert!(!other.matches(&compiled.payload));
    let result = check_operations(
        &compiled,
        &accepted,
        &control(),
        |_, record, work, control| check_bv_op_circuit_controlled(&other, record, work, control),
    );
    assert_eq!(result, Err(ComposeError::OperationBindingChanged));
    assert_eq!(compiled.metrics.borrow().compare_accepted, 0);
}

#[test]
fn all_circuit_kinds_charge_actual_gates_and_retained_wire_slots() {
    use BvKind as K;
    for width in [1, 2, 4, 5, 8, 17, 65] {
        let mut f = Fixture::new(width, 3);
        let declaration = f.context.declare("c", &[], f.boolean).unwrap();
        let c = f
            .arena
            .intern_application(declaration, &[], f.boolean, &[])
            .unwrap();
        let w = usize::try_from(width).unwrap();
        let mut aig = Aig::new();
        let mut nodes = Vec::new();
        for &id in &f.words {
            let word = circuits::input_word(&mut aig, width).unwrap();
            nodes.push(NodeProjection {
                source: id,
                width: Some(width),
                edges: (0..w).map(|i| word.bit(i)).collect(),
            });
        }
        nodes.push(NodeProjection {
            source: c,
            width: None,
            edges: vec![aig.new_input()],
        });
        let index = resources::projection_index(&nodes, &control()).unwrap();
        let view = ProjectionView::new(&nodes, &index);
        let mut kinds = vec![
            K::Negate,
            K::Udiv,
            K::Urem,
            K::Sdiv,
            K::Srem,
            K::Smod,
            K::Not,
            K::And,
            K::Or,
            K::Xor,
            K::Nand,
            K::Nor,
            K::Xnor,
            K::Comp,
            K::Concat,
            K::Extract(width - 1, 0),
            K::Repeat(2),
            K::ZeroExtend(1),
            K::SignExtend(1),
            K::RotateLeft(1),
            K::RotateRight(1),
            K::Add,
            K::Subtract,
            K::Multiply,
            K::Shl,
            K::LShr,
            K::AShr,
            K::BitSelect(0),
        ];
        kinds.extend(
            [
                BvComparison::Ult,
                BvComparison::Ule,
                BvComparison::Ugt,
                BvComparison::Uge,
                BvComparison::Slt,
                BvComparison::Sle,
                BvComparison::Sgt,
                BvComparison::Sge,
            ]
            .map(K::Compare),
        );
        kinds.extend(
            [
                BvOverflow::Nego,
                BvOverflow::Uaddo,
                BvOverflow::Saddo,
                BvOverflow::Usubo,
                BvOverflow::Ssubo,
                BvOverflow::Umulo,
                BvOverflow::Smulo,
                BvOverflow::Sdivo,
            ]
            .map(K::Overflow),
        );
        let mut cases = Vec::new();
        for kind in kinds {
            let unary = matches!(
                kind,
                K::Negate
                    | K::Not
                    | K::Extract(..)
                    | K::Repeat(..)
                    | K::ZeroExtend(..)
                    | K::SignExtend(..)
                    | K::RotateLeft(..)
                    | K::RotateRight(..)
                    | K::BitSelect(..)
                    | K::Overflow(BvOverflow::Nego)
            );
            let result_width = match kind {
                K::Compare(_) | K::Overflow(_) | K::BitSelect(_) => None,
                K::Comp => Some(1),
                K::Concat | K::Repeat(_) => Some(2 * width),
                K::ZeroExtend(_) | K::SignExtend(_) => Some(width + 1),
                _ => Some(width),
            };
            cases.push((
                IrKind::BitVector(kind),
                if unary {
                    vec![f.words[0]]
                } else {
                    f.words[..2].to_vec()
                },
                result_width,
            ));
        }
        for op in [Operator::Equal, Operator::Distinct] {
            cases.push((IrKind::Ground(op), f.words.clone(), None));
        }
        cases.push((
            IrKind::Ground(Operator::Ite),
            vec![c, f.words[0], f.words[1]],
            Some(width),
        ));
        for op in [
            Operator::Not,
            Operator::And,
            Operator::Or,
            Operator::Xor,
            Operator::Implies,
            Operator::Ite,
            Operator::Equal,
            Operator::Distinct,
        ] {
            let arity = if op == Operator::Not {
                1
            } else if op == Operator::Ite {
                3
            } else {
                2
            };
            cases.push((IrKind::Ground(op), vec![c; arity], None));
        }
        for (kind, args, result_width) in cases {
            let mut circuit = Aig::new();
            for _ in &f.words {
                circuits::input_word(&mut circuit, width).unwrap();
            }
            circuit.new_input();
            let before = circuit.node_count();
            let edges = compile_node(
                &mut circuit,
                view,
                kind,
                f.words[0],
                &args,
                result_width,
                None,
            )
            .unwrap();
            let operands: Vec<_> = args
                .iter()
                .map(|id| view.get(*id).unwrap().edges.len())
                .collect();
            let slots = 6 * edges.len() + 2 * operands.iter().sum::<usize>();
            let actual = usize::try_from(circuit.node_count() - before).unwrap() + slots;
            let charged = wide::construction_work(kind, &operands, edges.len());
            assert!(
                charged >= actual,
                "{kind:?} width{width}: charge{charged}, actual{actual}"
            );
        }
        let constant = f.arena.intern_bv_constant(f.sort, &vec![false; w]).unwrap();
        let root = f.arena.intern_bv_equal(constant, f.words[0]).unwrap();
        let compiled = compile_bv(
            &f.arena.freeze_bv_problem(&[root]).unwrap(),
            &budget(),
            &control(),
        )
        .unwrap();
        assert_eq!(compiled.manifest.nodes.len(), 3);
    }
}

#[test]
fn preflight_polls_inside_a_large_operand_list() {
    let mut f = Fixture::new(1, 1);
    let root = f
        .arena
        .intern_bv_distinct(&vec![f.words[0]; 1_000])
        .unwrap();
    let problem = f.arena.freeze_bv_problem(&[root]).unwrap();
    assert_eq!(
        resources::preflight(&problem, &budget(), &timed_poll(2)),
        Err(ComposeError::Stopped(StopReason::TimedOut))
    );
}

#[test]
fn check_selection_uses_the_named_narrow_width_bound() {
    for width in [BV_WIDTH_BOUND, BV_WIDTH_BOUND + 1] {
        let mut f = Fixture::new(width, 2);
        let (outcome, metrics) = checked_with_limits(
            &f.equality(),
            &budget(),
            &ComposeLimits::for_budget(&budget()),
            &control(),
        )
        .unwrap();
        assert!(matches!(outcome, BvOutcome::Satisfiable(_)));
        let expected = usize::from(width > BV_WIDTH_BOUND);
        assert_eq!(
            (metrics.operations_above_four, metrics.compare_accepted),
            (expected, expected)
        );
    }
}

#[test]
fn repeated_true_roots_are_not_limited_by_the_legacy_slot_ratio() {
    let mut f = Fixture::new(1, 0);
    let root = f
        .arena
        .intern_ground(Operator::BoolConst(true), f.boolean, &[])
        .unwrap();
    let problem = f.arena.freeze_bv_problem(&[root; 50]).unwrap();
    let mut b = budget();
    b.max_work = 40;
    b.max_vars = 0;
    let limits = ComposeLimits::for_budget(&b);
    assert_eq!(resources::preflight(&problem, &b, &control()), Ok(356));
    assert!(compile_bv_with_limits(&problem, &b, &limits, &control()).is_ok());
}

#[test]
fn default_root_work_is_governed_by_check_control_instead_of_aig_work() {
    let mut fixture = Fixture::new(1, 1);
    let problem = fixture.chain(1_024);
    let mut b = budget();
    b.max_work = 3_000;
    let limits = ComposeLimits::for_budget(&b);
    let result = crate::engine::bv_preprocess::decide_preprocessed_checked_with_limits(
        &problem,
        &b,
        &limits,
        &control(),
    )
    .unwrap();
    assert!(matches!(result.0, BvOutcome::Satisfiable(_)));
    assert!(matches!(
        crate::engine::bv_preprocess::decide_preprocessed_checked_with_limits(
            &problem,
            &b,
            &limits,
            &timed_poll(50)
        ),
        Err(ComposeError::Stopped(StopReason::TimedOut))
    ));
}

#[test]
fn indexed_atom_binding_preserves_swapped_operand_checks() {
    let mut f = Fixture::new(5, 2);
    let a = f.arena.intern_bv_equal(f.words[0], f.words[1]).unwrap();
    let b = f.arena.intern_bv_equal(f.words[1], f.words[0]).unwrap();
    let root = f
        .arena
        .intern_ground(Operator::And, f.boolean, &[a, b])
        .unwrap();
    let problem = f.arena.freeze_bv_problem(&[root]).unwrap();
    let compiled = compile_bv(&problem, &budget(), &control()).unwrap();
    let counts = binding::check_binding(
        &problem,
        &compiled.manifest,
        &compiled.operations,
        &compiled.payload,
    )
    .unwrap();
    assert_eq!(counts.roots, 1);
    let mut altered = compiled.manifest.clone();
    altered.atoms[0].1 = altered.atoms[0].1.negate();
    let error = binding::check_binding(&problem, &altered, &compiled.operations, &compiled.payload)
        .unwrap_err();
    assert_eq!(error.defect, binding::BindingDefect::Atom);
}

#[test]
fn preflight_node_poll_precedes_later_budget_exhaustion() {
    let mut f = Fixture::new(1, 400);
    let problem = f.distinct();
    let mut b = budget();
    b.max_work = 1_820;
    assert_eq!(
        resources::preflight(&problem, &b, &timed_poll(2)),
        Err(ComposeError::Stopped(StopReason::TimedOut))
    );
}

#[test]
fn preflight_bounds_argument_scanning_before_width_storage() {
    let mut f = Fixture::new(1, 1);
    let root = f
        .arena
        .intern_bv_distinct(&vec![f.words[0]; 1_000])
        .unwrap();
    let problem = f.arena.freeze_bv_problem(&[root]).unwrap();
    let mut b = budget();
    b.max_work = 100;
    let mut limits = ComposeLimits::for_budget(&b);
    limits.max_gates = 0;
    refused_work(
        compile_bv_with_limits(&problem, &b, &limits, &timed_poll(4)),
        101,
        100,
    );
}

#[path = "resource_tests/calibration.rs"]
mod calibration;

#[path = "resource_tests/guards.rs"]
mod guards;

#[test]
fn comparison_receipt_after_its_deadline_is_not_accepted() {
    let mut fixture = Fixture::new(5, 2);
    let compiled = compile_bv(&fixture.equality(), &budget(), &control()).unwrap();
    let accepted = check_bit_blast(&compiled.payload).unwrap();
    let finished = Rc::new(Cell::new(false));
    let elapsed = Rc::clone(&finished);
    let controlled = CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(Duration::from_secs(1)),
            ..CheckLimits::default()
        },
        move || {
            if elapsed.get() {
                Duration::from_secs(1)
            } else {
                Duration::ZERO
            }
        },
    );
    let result = check_operations(
        &compiled,
        &accepted,
        &controlled,
        |payload, record, work, check| {
            let receipt = crate::certify::bitblast_compare::check_bv_op_circuit_controlled(
                payload, record, work, check,
            )?;
            finished.set(true);
            Ok(receipt)
        },
    );
    assert_eq!(result, Err(ComposeError::Stopped(StopReason::TimedOut)));
    assert_eq!(compiled.metrics.borrow().compare_accepted, 0);
}

#[test]
fn comparison_memory_stop_is_unknown_and_never_an_accepted_pass() {
    use crate::__runtime::{AccountingScope, MemoryGovernor, PRESSURE};
    use crate::check_control::ResourceKind;
    use std::sync::atomic::Ordering;

    let governor =
        MemoryGovernor::with_main_thread_pressure_reader(AccountingScope::ProcessOnly, || {
            Ok(false)
        });
    let runtime = governor.resources();
    let pressure = runtime.pressure_flag();
    let controlled = CheckControl::with_runtime(&CheckLimits::default(), Some(runtime));
    let mut fixture = Fixture::new(5, 2);
    let compiled = compile_bv(&fixture.equality(), &budget(), &control()).unwrap();
    let accepted = check_bit_blast(&compiled.payload).unwrap();
    let result = check_operations(
        &compiled,
        &accepted,
        &controlled,
        |payload, record, work, check| {
            let receipt = crate::certify::bitblast_compare::check_bv_op_circuit_controlled(
                payload, record, work, check,
            )?;
            pressure.store(PRESSURE, Ordering::Relaxed);
            Ok(receipt)
        },
    );
    let reason = StopReason::ResourceExhausted(ResourceKind::Memory);
    assert_eq!(result, Err(ComposeError::Stopped(reason)));
    assert_eq!(compiled.metrics.borrow().compare_accepted, 0);
    assert_eq!(
        check_compiled(&compiled, &controlled),
        Ok(BvOutcome::Unknown(reason))
    );
}
