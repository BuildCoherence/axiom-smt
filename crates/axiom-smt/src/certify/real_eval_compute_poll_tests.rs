use super::*;
use crate::query::CheckLimits;
use std::time::Duration;

fn expired_control() -> CheckControl {
    CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(Duration::from_secs(1)),
            ..CheckLimits::default()
        },
        || Duration::from_secs(1),
    )
}

fn model() -> RealModel {
    RealModel {
        symbols: Box::new([]),
        values: vec![
            RealEvalValue::Int(Integer::from(0)),
            RealEvalValue::Int(Integer::from(1)),
            RealEvalValue::Int(Integer::from(2)),
        ]
        .into_boxed_slice(),
        symbol_values: Box::new([]),
        interpretations: vec![Some(RealFunctionInterpretation {
            rows: Box::new([]),
            default: 0,
        })]
        .into_boxed_slice(),
        exceptional: Box::new([]),
    }
}

fn stopped_node(kind: RealNodeKind, value: RealEvalValue, remaining: usize) {
    let control = expired_control();
    let mut poller = Poller {
        control: &control,
        remaining,
    };
    let node = RealNode {
        kind,
        sort: value.sort(),
        args: Box::new([0, 0, 0]),
        constant: None,
    };
    assert_eq!(
        compute_value(
            &node,
            1,
            &[Some(value)],
            &model(),
            &RealLimits::unbounded(),
            &mut poller,
        ),
        Err(RealEvaluation::Stopped(StopReason::TimedOut)),
    );
}

#[test]
fn real_fold_stops_inside_operands() {
    stopped_node(
        RealNodeKind::Add,
        RealEvalValue::Real(RealRational::parse("1").unwrap()),
        1,
    );
}

#[test]
fn integer_fold_stops_inside_operands() {
    stopped_node(RealNodeKind::Add, RealEvalValue::Int(Integer::from(1)), 1);
}

#[test]
fn comparison_stops_inside_adjacent_pairs() {
    stopped_node(
        RealNodeKind::LessEqual,
        RealEvalValue::Int(Integer::from(1)),
        1,
    );
}

#[test]
fn equality_stops_inside_operands() {
    stopped_node(RealNodeKind::Equal, RealEvalValue::Int(Integer::from(1)), 1);
}

#[test]
fn distinct_stops_inside_pairs() {
    stopped_node(
        RealNodeKind::Distinct,
        RealEvalValue::Int(Integer::from(1)),
        1,
    );
}

#[test]
fn boolean_collection_stops_inside_operands() {
    stopped_node(RealNodeKind::And, RealEvalValue::Boolean(false), 1);
}

#[test]
fn conjunction_stops_inside_reduction() {
    stopped_node(RealNodeKind::And, RealEvalValue::Boolean(true), 4);
}

#[test]
fn disjunction_stops_inside_reduction() {
    stopped_node(RealNodeKind::Or, RealEvalValue::Boolean(false), 4);
}

#[test]
fn xor_stops_inside_reduction() {
    stopped_node(RealNodeKind::Xor, RealEvalValue::Boolean(true), 4);
}

#[test]
fn implication_stops_inside_reverse_reduction() {
    stopped_node(RealNodeKind::Implies, RealEvalValue::Boolean(true), 4);
}

#[test]
fn function_stops_inside_operand_collection() {
    stopped_node(
        RealNodeKind::Function(0),
        RealEvalValue::Int(Integer::from(1)),
        1,
    );
}

#[test]
fn exceptional_operator_lookup_stops_inside_table() {
    let mut model = model();
    model.exceptional = [
        RealExceptionalOperator::Division,
        RealExceptionalOperator::IntegerDivision,
        RealExceptionalOperator::IntegerModulus,
    ]
    .into_iter()
    .map(|operator| RealExceptionalInterpretation {
        operator,
        rows: Box::new([]),
        default: 0,
    })
    .collect();
    let control = expired_control();
    let mut poller = Poller {
        control: &control,
        remaining: 1,
    };
    assert_eq!(
        exceptional_zero(
            RealExceptionalOperator::IntegerModulus,
            1,
            &model,
            &RealEvalValue::Int(Integer::from(0)),
            &mut poller,
        ),
        Err(RealEvaluation::Stopped(StopReason::TimedOut)),
    );
}

#[test]
fn interpretation_lookup_stops_inside_rows() {
    let rows = [
        RealFunctionRow {
            arguments: Box::new([0]),
            result: 0,
        },
        RealFunctionRow {
            arguments: Box::new([]),
            result: 0,
        },
        RealFunctionRow {
            arguments: Box::new([]),
            result: 0,
        },
    ];
    let want = RealEvalValue::Int(Integer::from(3));
    let control = expired_control();
    let mut poller = Poller {
        control: &control,
        remaining: 2,
    };
    assert_eq!(
        exceptional_result(&rows, 0, &[&want], &model(), &mut poller),
        Err(RealEvaluation::Stopped(StopReason::TimedOut)),
    );
}

#[test]
fn interpretation_lookup_stops_inside_row_arguments() {
    let rows = [RealFunctionRow {
        arguments: Box::new([0, 0, 0]),
        result: 0,
    }];
    let want = RealEvalValue::Int(Integer::from(0));
    let control = expired_control();
    let mut poller = Poller {
        control: &control,
        remaining: 2,
    };
    assert_eq!(
        exceptional_result(&rows, 0, &[&want, &want, &want], &model(), &mut poller),
        Err(RealEvaluation::Stopped(StopReason::TimedOut)),
    );
}

fn stopped_roots(assertions: usize, assumptions: usize, remaining: usize, truth: bool) {
    let root = RealRoot {
        node: 0,
        position: 0,
    };
    let roots = RealRoots {
        assertions: vec![root; assertions].into_boxed_slice(),
        assumptions: vec![root; assumptions].into_boxed_slice(),
    };
    let control = expired_control();
    let mut poller = Poller {
        control: &control,
        remaining,
    };
    assert_eq!(
        evaluate_roots(&roots, &[Some(RealEvalValue::Boolean(truth))], &mut poller,),
        RealEvaluation::Stopped(StopReason::TimedOut),
    );
}

#[test]
fn assertion_collection_stops_inside_roots() {
    stopped_roots(3, 0, 1, false);
}

#[test]
fn assumption_collection_stops_inside_roots() {
    stopped_roots(0, 3, 1, false);
}

#[test]
fn false_assertion_scan_stops_inside_roots() {
    stopped_roots(3, 0, 4, true);
}

#[test]
fn false_assumption_scan_stops_inside_roots() {
    stopped_roots(0, 3, 4, true);
}
