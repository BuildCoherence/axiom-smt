use std::cell::Cell;
use std::time::Duration;

use crate::engine::theory::hub::{Combined, TheoryHub};
use crate::query::CheckLimits;

use super::*;

struct Harness {
    solver: Solver<TheoryHub<Combined>, Sink>,
    input: Rc<Input>,
    pending: Rc<RefCell<AdmissionQueue>>,
    stats: Rc<RefCell<Stats>>,
    originals: OriginalProblem,
}

fn harness(control: Rc<CheckControl>, branches: usize) -> Harness {
    let problem = crate::engine::lra::atoms::loop_tests::parse_problem("fractional\tconjunctions\t4\tE:2,0,0,0:0:0,1,0,0:1;E:0,0,2,0:0:0,0,0,1:1\ta,0;a,1\t0,1\tsat");
    let input = super::super::integer_join::input(&problem, &control, true, branches)
        .unwrap_or_else(|_| panic!("native test input"));
    let pivot_budget = 100_000;
    let mut source_nodes = input.boolean_nodes.clone();
    source_nodes.extend(checked::source_nodes(&input, &control).unwrap());
    let assertions: Vec<_> = problem
        .assertions
        .iter()
        .map(|&index| input.boolean_nodes[index])
        .collect();
    let constants: Vec<_> = input
        .variables
        .iter()
        .enumerate()
        .map(|(index, &node)| DeclaredConstant {
            name: format!("x{index}"),
            node,
            sort: input.real,
        })
        .collect();
    let boolean = input.boolean;
    let originals = OriginalProblem::capture_with_sources(
        &input.arena.borrow(),
        &constants,
        OriginalRoots {
            assertions: &assertions,
            assumptions: &[],
            sources: &source_nodes,
            lemmas: &[],
        },
        input.real,
        boolean,
        &control,
    )
    .unwrap();
    let mut hub =
        super::super::runtime::controlled_hub(input.clone(), control.clone(), pivot_budget)
            .unwrap();
    let certificates = Certificates::new(
        hub.arithmetic(super::super::tests::ID),
        &originals,
        &Default::default(),
        control.clone(),
    )
    .unwrap();
    let pending = certificates.pending.clone();
    hub.arithmetic_mut(super::super::tests::ID).checked = Some(Box::new(certificates));
    let count = hub
        .arithmetic(super::super::tests::ID)
        .solver
        .table()
        .atom_count();
    let atoms: Vec<_> = input
        .atoms
        .iter()
        .map(|(atom, _)| {
            let plugin = hub.arithmetic(super::super::tests::ID);
            plugin.physical(plugin.prepared[atom])
        })
        .collect();
    let mut context = RealArithmeticContext::new_with_sources(
        originals.nodes().to_vec(),
        originals.roots().clone(),
        input
            .variables
            .iter()
            .map(|&node| originals.symbol_index(node).unwrap())
            .collect(),
        source_nodes
            .iter()
            .map(|&node| originals.node_index(node).unwrap())
            .collect(),
        control.clone(),
        CHECK_BUDGET,
    )
    .unwrap();
    if !input.integer_vars.is_empty() {
        context
            .enable_integer_mode(input.integer_vars.clone())
            .unwrap();
    }
    let stats = Rc::new(RefCell::new(Stats::default()));
    let sink = Sink::new(context, pending.clone(), stats.clone());
    let mut solver = Solver::new_with_certificate(hub, sink);
    for index in 0..count {
        let variable = solver.new_var();
        assert_eq!(variable.0, u32::try_from(index).unwrap());
        solver.set_theory_var(variable);
    }
    let encoded = encode_boolean_problem_checked(&problem, &atoms, &mut solver, |solver, event| {
        let step = match event {
            BooleanEncodingEvent::Node {
                index,
                output,
                arguments,
                clauses,
            } => {
                if matches!(problem.nodes[index], Node::Atom(_)) {
                    return solver.with_artifacts_and_certificate(|_, sink| {
                        sink.atom(
                            originals.node_index(input.boolean_nodes[index]).unwrap(),
                            output.into(),
                        )
                    });
                }
                RealBooleanStep::Gate {
                    node: originals.node_index(input.boolean_nodes[index]).unwrap(),
                    output: output.into(),
                    arguments: arguments.into_iter().map(Into::into).collect(),
                    clauses: clauses
                        .iter()
                        .map(|clause| clause.iter().copied().map(Into::into).collect())
                        .collect(),
                }
            }
            BooleanEncodingEvent::Assertion { position, literal } => RealBooleanStep::Assertion {
                position,
                literal: literal.into(),
                clause: vec![literal.into()].into_boxed_slice(),
            },
        };
        solver.with_artifacts_and_certificate(|_, sink| sink.boolean(step))
    });
    encoded.unwrap();
    Harness {
        solver,
        input,
        pending,
        stats,
        originals,
    }
}

fn check_recovered_sat(harness: &mut Harness, control: &Rc<CheckControl>) {
    harness
        .solver
        .theory_mut()
        .bind_arithmetic(harness.input.clone(), control.clone());
    assert_eq!(harness.solver.solve(&[], &mut || false), SolveResult::Sat);
    assert!(harness.stats.borrow().refusal.is_none());
    assert!(harness.stats.borrow().splits > 0);
    harness
        .solver
        .with_artifacts_and_certificate(|_, sink| sink.drain())
        .unwrap();
    let plugin = harness.solver.theory().arithmetic(super::super::tests::ID);
    assert!(plugin.lia_evidence().confirmed);
    let point = plugin.solver.model().unwrap();
    for value in &point.values {
        assert_eq!(value.denominator(), ExactInteger::from(1));
    }
    let model = harness
        .originals
        .model(&harness.input.variables, &point.values, &[], control)
        .unwrap();
    let verdict = harness
        .originals
        .evaluate(&model, &RealLimits::unbounded(), control);
    assert!(
        matches!(&verdict, RealEvaluation::Decided(verdict) if verdict.first_false.is_none() && verdict.assertions.iter().all(|value| *value)),
        "{verdict:?}"
    );
}

#[test]
fn a_checked_hub_rebinds_after_a_cancelled_solve() {
    let _patching = crate::engine::theory::lia::patch_test::without_patching();
    let token = crate::query::CancellationToken::new();
    let first = Rc::new(CheckControl::new(&CheckLimits {
        cancellation: Some(token.clone()),
        timeout: None,
    }));
    let mut harness = harness(first, 16);
    token.cancel();
    assert_eq!(
        harness.solver.solve(&[], &mut || false),
        SolveResult::Unknown
    );
    check_recovered_sat(
        &mut harness,
        &Rc::new(CheckControl::new(&CheckLimits::default())),
    );
}

#[test]
fn a_checked_hub_rebinds_after_the_branch_budget_stops() {
    let _patching = crate::engine::theory::lia::patch_test::without_patching();
    let first = Rc::new(CheckControl::new(&CheckLimits::default()));
    let mut harness = harness(first, 1);
    assert_eq!(
        harness.solver.solve(&[], &mut || false),
        SolveResult::Unknown
    );
    assert!(matches!(
        harness.solver.unknown_reason(),
        Some(SolveUnknown::Incomplete(HubIncompleteReason {
            kind: IncompleteKind::LiaBranchBudget { branch_budget: 1 },
            ..
        }))
    ));
    check_recovered_sat(
        &mut harness,
        &Rc::new(CheckControl::new(&CheckLimits::default())),
    );
}

fn stopped_harness(in_sink: bool) -> Harness {
    let enabled = Rc::new(Cell::new(false));
    let holder = Rc::new(RefCell::new(None::<Rc<RefCell<AdmissionQueue>>>));
    let seen_synthetic = Rc::new(Cell::new(false));
    let captured = (enabled.clone(), holder.clone(), seen_synthetic);
    let control = Rc::new(CheckControl::with_test_clock(
        &CheckLimits {
            cancellation: None,
            timeout: Some(Duration::from_secs(1)),
        },
        move || {
            if !captured.0.get() {
                return Duration::ZERO;
            }
            let holder = captured.1.borrow();
            let pending = holder.as_ref().unwrap().borrow();
            let has_synthetic = pending
                .integers
                .iter()
                .any(|record| matches!(record.source, RealSource::IntegerSynthetic(_)));
            if has_synthetic {
                captured.2.set(true);
            }
            let stop = if in_sink {
                captured.2.get() && pending.integers.is_empty()
            } else {
                has_synthetic
            };
            if stop {
                Duration::from_secs(1)
            } else {
                Duration::ZERO
            }
        },
    ));
    let mut harness = harness(control, 16);
    *holder.borrow_mut() = Some(harness.pending.clone());
    enabled.set(true);
    assert_eq!(
        harness.solver.solve(&[], &mut || false),
        SolveResult::Unknown
    );
    assert!(
        harness
            .solver
            .theory()
            .arithmetic(super::super::tests::ID)
            .lia_evidence()
            .branches
            > 0
    );
    harness
}

#[test]
fn a_checked_hub_replays_a_branch_stopped_during_record_synchronization() {
    let _patching = crate::engine::theory::lia::patch_test::without_patching();
    let mut harness = stopped_harness(false);
    check_recovered_sat(
        &mut harness,
        &Rc::new(CheckControl::new(&CheckLimits::default())),
    );
}

#[test]
fn a_checked_hub_replays_a_branch_stopped_during_certificate_consumption() {
    let _patching = crate::engine::theory::lia::patch_test::without_patching();
    let mut harness = stopped_harness(true);
    assert!(matches!(
        harness.stats.borrow().refusal,
        Some(RealArithmeticRefusal::Stopped(StopReason::TimedOut))
    ));
    check_recovered_sat(
        &mut harness,
        &Rc::new(CheckControl::new(&CheckLimits::default())),
    );
}
