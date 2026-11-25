use std::cell::Cell;
use std::rc::Rc;
use std::time::Duration;

use super::*;
use crate::certify::bv_eval::BvPayload;
use crate::query::CheckLimits;

fn fixture(arity: usize) -> (UfQuery, UfModel) {
    (
        UfQuery {
            nodes: vec![UfNode::Boolean(true)],
            assertions: vec![],
            assumptions: vec![],
            signatures: vec![UfSignature {
                name: "unused".into(),
                arguments: vec![BvSort::Boolean; arity],
                result: BvSort::Boolean,
            }],
        },
        UfModel {
            values: vec![None],
            functions: vec![UfInterpretation {
                rows: vec![],
                default: Value::Bool(false),
            }],
        },
    )
}

fn timed_control(stop_after: u64) -> (CheckControl, Rc<Cell<u64>>) {
    let calls = Rc::new(Cell::new(0u64));
    let control = CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(Duration::from_secs(stop_after)),
            ..CheckLimits::default()
        },
        {
            let calls = Rc::clone(&calls);
            move || {
                let call = calls.get();
                calls.set(call + 1);
                Duration::from_secs(call)
            }
        },
    );
    (control, calls)
}

fn stops_before_evaluation(query: &UfQuery, model: &UfModel, stop_after: u64) {
    let (control, calls) = timed_control(stop_after);
    assert_eq!(
        evaluate_original(query, model, &control, 0),
        Err(UfError::Stopped(StopReason::TimedOut))
    );
    assert_eq!(calls.get(), stop_after + 1);
}

fn late_fault(query: &UfQuery, model: &UfModel, node: u32, reason: UfArtifactReason) {
    let control = CheckControl::new(&CheckLimits::default());
    assert_eq!(
        evaluate_original(query, model, &control, 0),
        Err(UfError::Artifact { node, reason })
    );
}

#[test]
fn evaluator_shape_polls_counted_nodes_before_evaluation_budget() {
    let (mut query, mut model) = fixture(0);
    query.nodes = vec![UfNode::Boolean(true); POLL_EVERY_UNITS * 4];
    model.values = vec![None; query.nodes.len()];
    let last = model.values.len() - 1;
    model.values[last] = Some(Value::Bool(true));
    late_fault(
        &query,
        &model,
        checked_id(last).unwrap(),
        UfArtifactReason::UnexpectedValue,
    );
    stops_before_evaluation(&query, &model, 2);
}

#[test]
fn evaluator_shape_polls_inside_signature_arguments() {
    let (mut query, model) = fixture(POLL_EVERY_UNITS * 4);
    let last = query.signatures[0].arguments.len() - 1;
    query.signatures[0].arguments[last] = BvSort::BitVec { width: 0 };
    late_fault(&query, &model, 0, UfArtifactReason::SignatureZeroWidth(0));
    stops_before_evaluation(&query, &model, 2);
}

#[test]
fn evaluator_shape_polls_inside_node_arguments() {
    let (mut query, mut model) = fixture(0);
    let mut arguments = vec![0; POLL_EVERY_UNITS * 4];
    arguments[POLL_EVERY_UNITS * 4 - 1] = u32::MAX;
    query.nodes.push(UfNode::Bv(BvNode::op(
        BvKind::And,
        BvSort::Boolean,
        &arguments,
        BvPayload::None,
    )));
    model.values.push(None);
    late_fault(
        &query,
        &model,
        1,
        UfArtifactReason::Bv(BvArtifactReason::OutOfRangeArgument),
    );
    stops_before_evaluation(&query, &model, 2);
}

#[test]
fn evaluator_shape_polls_while_copying_root_occurrences() {
    let roots = vec![BvRoot::new(0, 0); POLL_EVERY_UNITS * 4];
    let (control, calls) = timed_control(1);
    let mut poll = ValidationPoll::new(&control).unwrap();
    assert_eq!(
        checked_roots(&roots, &mut poll),
        Err(UfError::Stopped(StopReason::TimedOut))
    );
    assert_eq!(calls.get(), 2);
}

#[test]
fn evaluator_tables_poll_counted_functions() {
    let (mut query, mut model) = fixture(0);
    query.signatures = vec![query.signatures[0].clone(); POLL_EVERY_UNITS * 2];
    model.functions = vec![model.functions[0].clone(); query.signatures.len()];
    stops_before_evaluation(&query, &model, 7);
}

#[test]
fn evaluator_tables_poll_counted_rows() {
    let (query, mut model) = fixture(0);
    model.functions[0].rows = vec![
        UfRow {
            arguments: vec![],
            result: Value::Bool(false),
        };
        POLL_EVERY_UNITS * 2
    ];
    stops_before_evaluation(&query, &model, 3);
}

#[test]
fn evaluator_tables_poll_inside_row_arguments() {
    let (query, mut model) = fixture(POLL_EVERY_UNITS * 2);
    model.functions[0].rows = vec![UfRow {
        arguments: vec![Value::Bool(false); POLL_EVERY_UNITS * 2],
        result: Value::Bool(false),
    }];
    stops_before_evaluation(&query, &model, 5);
}

#[test]
fn shared_zero_value_checks_width_and_representation() {
    assert_eq!(zero_value(BvSort::Boolean), Ok(Value::Bool(false)));
    for width in [1, 63, 64, 65, 256] {
        let sort = BvSort::BitVec { width };
        let value = zero_value(sort).unwrap();
        assert!(value_fits(&value, sort));
        assert_eq!(value, Value::Word(Word::try_from_u64(width, 0).unwrap()));
    }
    assert!(matches!(
        zero_value(BvSort::BitVec { width: 0 }),
        Err(UfError::Artifact {
            reason: UfArtifactReason::Bv(BvArtifactReason::ZeroWidthSort),
            ..
        })
    ));
}

#[test]
fn shared_checked_id_refuses_identity_overflow() {
    assert_eq!(checked_id(0), Ok(0));
    assert_eq!(checked_id(usize::try_from(u32::MAX).unwrap()), Ok(u32::MAX));
    if let Ok(index) = usize::try_from(u64::from(u32::MAX) + 1) {
        assert!(matches!(
            checked_id(index),
            Err(UfError::Artifact {
                reason: UfArtifactReason::Bv(BvArtifactReason::TableTooLong),
                ..
            })
        ));
    }
}

fn validator_stops_before_fault(problem: &BvProblem, fault: (u32, BvArtifactReason)) {
    assert_eq!(super::super::validate(problem), Some(fault));
    let (control, calls) = timed_control(1);
    assert_eq!(
        super::super::validate_controlled(problem, || control.poll()),
        Err(StopReason::TimedOut)
    );
    assert_eq!(calls.get(), 2);
}

#[test]
fn shared_validator_polls_nodes_before_late_payload_fault() {
    let count = POLL_EVERY_UNITS * 2;
    let mut nodes = vec![BvNode::variable(BvSort::Boolean); count];
    nodes[count - 1] = BvNode::op(
        BvKind::Constant,
        BvSort::BitVec { width: 1 },
        &[],
        BvPayload::None,
    );
    let problem = BvProblem::new(nodes, vec![Some(Value::Bool(true)); count], vec![], vec![]);
    validator_stops_before_fault(
        &problem,
        (
            checked_id(count - 1).unwrap(),
            BvArtifactReason::PayloadMismatch,
        ),
    );
}

#[test]
fn shared_validator_polls_arguments_before_late_bad_edge() {
    let mut arguments = vec![0; POLL_EVERY_UNITS * 2];
    arguments[POLL_EVERY_UNITS * 2 - 1] = u32::MAX;
    let problem = BvProblem::new(
        vec![
            BvNode::variable(BvSort::Boolean),
            BvNode::op(BvKind::And, BvSort::Boolean, &arguments, BvPayload::None),
        ],
        vec![Some(Value::Bool(true)), None],
        vec![],
        vec![],
    );
    validator_stops_before_fault(&problem, (1, BvArtifactReason::OutOfRangeArgument));
}

#[test]
fn shared_validator_polls_roots_before_late_bad_occurrence() {
    let mut roots = vec![BvRoot::new(0, 0); POLL_EVERY_UNITS * 2];
    roots[POLL_EVERY_UNITS * 2 - 1] = BvRoot::new(u32::MAX, 1);
    let problem = BvProblem::new(
        vec![BvNode::variable(BvSort::Boolean)],
        vec![Some(Value::Bool(true))],
        roots,
        vec![],
    );
    validator_stops_before_fault(&problem, (u32::MAX, BvArtifactReason::RootOutOfRange));
}
