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

fn empty_model() -> RealModel {
    RealModel {
        symbols: Box::new([]),
        values: Box::new([]),
        symbol_values: Box::new([]),
        interpretations: Box::new([]),
        exceptional: Box::new([]),
    }
}

fn constants(count: usize) -> RealModel {
    let mut model = empty_model();
    model.symbols = (0..count)
        .map(|index| RealSymbol {
            name: format!("v{index}"),
            result_sort: RealSort::Int,
            argument_sorts: Box::new([]),
        })
        .collect();
    model.symbol_values = vec![None; count].into_boxed_slice();
    model.interpretations = vec![None; count].into_boxed_slice();
    model
}

fn rows_model() -> RealModel {
    let mut model = empty_model();
    model.values = [0, 1, 2]
        .into_iter()
        .map(|value| RealEvalValue::Int(Integer::from(value)))
        .collect();
    model
}

fn rows() -> Box<[RealFunctionRow]> {
    [0, 1, 2]
        .into_iter()
        .map(|value| RealFunctionRow {
            arguments: Box::new([value]),
            result: 0,
        })
        .collect()
}

fn stopped<T: std::fmt::Debug>(result: ValidationResult<T>) {
    let error = result.expect_err("a stopped loop cannot return partial validation");
    assert_eq!(
        validation_outcome(error),
        RealEvaluation::Stopped(StopReason::TimedOut),
    );
}

#[test]
fn function_row_count_collection_stops_inside_model_table() {
    let mut model = empty_model();
    model.interpretations = vec![None; 3].into_boxed_slice();
    let control = expired_control();
    let mut poller = Poller {
        control: &control,
        remaining: 1,
    };
    assert_eq!(
        validate_table(
            &[],
            &RealRoots {
                assertions: Box::new([]),
                assumptions: Box::new([]),
            },
            &model,
            &mut poller,
        ),
        Err(RealEvaluation::Stopped(StopReason::TimedOut)),
    );
}

#[test]
fn exceptional_row_count_collection_stops_inside_model_table() {
    let mut model = empty_model();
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
        validate_table(
            &[],
            &RealRoots {
                assertions: Box::new([]),
                assumptions: Box::new([]),
            },
            &model,
            &mut poller,
        ),
        Err(RealEvaluation::Stopped(StopReason::TimedOut)),
    );
}

#[test]
fn symbol_binding_validation_stops_inside_model_table() {
    let mut model = constants(3);
    model.symbols[0].argument_sorts = Box::new([RealSort::Int]);
    let control = expired_control();
    let mut poller = Poller {
        control: &control,
        remaining: 1,
    };
    assert_eq!(
        validate_model(&model, &mut poller),
        Err(RealEvaluation::Stopped(StopReason::TimedOut)),
    );
}

#[test]
fn symbol_definition_validation_stops_inside_model_table() {
    let control = expired_control();
    let mut poller = Poller {
        control: &control,
        remaining: 4,
    };
    assert_eq!(
        validate_model(&constants(3), &mut poller),
        Err(RealEvaluation::Stopped(StopReason::TimedOut)),
    );
}

#[test]
fn exceptional_operator_validation_stops_inside_duplicate_pairs() {
    let mut model = empty_model();
    model.values = vec![
        RealEvalValue::Real(RealRational::parse("0").unwrap()),
        RealEvalValue::Int(Integer::from(0)),
    ]
    .into_boxed_slice();
    model.exceptional = [
        RealExceptionalOperator::Division,
        RealExceptionalOperator::IntegerDivision,
        RealExceptionalOperator::IntegerModulus,
    ]
    .into_iter()
    .map(|operator| RealExceptionalInterpretation {
        operator,
        rows: Box::new([]),
        default: u32::from(operator != RealExceptionalOperator::Division),
    })
    .collect();
    let control = expired_control();
    let mut poller = Poller {
        control: &control,
        remaining: 7,
    };
    assert_eq!(
        validate_model(&model, &mut poller),
        Err(RealEvaluation::Stopped(StopReason::TimedOut)),
    );
}

fn boolean_node() -> RealNode {
    RealNode {
        kind: RealNodeKind::BoolLiteral(true),
        sort: RealSort::Boolean,
        args: Box::new([]),
        constant: None,
    }
}

fn application(kind: RealNodeKind) -> RealNode {
    RealNode {
        kind,
        sort: RealSort::Boolean,
        args: Box::new([0, 0, 0]),
        constant: None,
    }
}

#[test]
fn node_validation_stops_inside_argument_address_scan() {
    let control = expired_control();
    let mut poller = Poller {
        control: &control,
        remaining: 1,
    };
    stopped(validate_node(
        &application(RealNodeKind::Not),
        1,
        &[boolean_node()],
        &empty_model(),
        &mut poller,
    ));
}

#[test]
fn equality_validation_stops_inside_argument_sort_scan() {
    let control = expired_control();
    let mut poller = Poller {
        control: &control,
        remaining: 4,
    };
    stopped(validate_node(
        &application(RealNodeKind::Equal),
        1,
        &[boolean_node()],
        &empty_model(),
        &mut poller,
    ));
}

#[test]
fn function_validation_stops_inside_argument_sort_scan() {
    let mut model = empty_model();
    model.symbols = vec![RealSymbol {
        name: "f".into(),
        result_sort: RealSort::Boolean,
        argument_sorts: Box::new([RealSort::Boolean; 3]),
    }]
    .into_boxed_slice();
    let control = expired_control();
    let mut poller = Poller {
        control: &control,
        remaining: 4,
    };
    stopped(validate_node(
        &application(RealNodeKind::Function(0)),
        1,
        &[boolean_node()],
        &model,
        &mut poller,
    ));
}

#[test]
fn fixed_sort_validation_stops_inside_argument_scan() {
    let control = expired_control();
    let mut poller = Poller {
        control: &control,
        remaining: 1,
    };
    stopped(expect_sort_of(
        &application(RealNodeKind::And),
        1,
        &[boolean_node()],
        RealSort::Boolean,
        &mut poller,
    ));
}

#[test]
fn interpretation_validation_stops_inside_rows() {
    let mut definitions = rows();
    definitions[1].arguments = Box::new([]);
    let interpretation = RealFunctionInterpretation {
        rows: definitions,
        default: 0,
    };
    let control = expired_control();
    let mut poller = Poller {
        control: &control,
        remaining: 2,
    };
    stopped(check_interpretation_rows(
        0,
        &interpretation,
        &[RealSort::Int],
        RealSort::Int,
        &rows_model(),
        &mut poller,
    ));
}

#[test]
fn interpretation_validation_stops_inside_row_arguments() {
    let interpretation = RealFunctionInterpretation {
        rows: vec![RealFunctionRow {
            arguments: Box::new([0, 0, 0]),
            result: 0,
        }]
        .into_boxed_slice(),
        default: 0,
    };
    let control = expired_control();
    let mut poller = Poller {
        control: &control,
        remaining: 2,
    };
    stopped(check_interpretation_rows(
        0,
        &interpretation,
        &[RealSort::Int; 3],
        RealSort::Int,
        &rows_model(),
        &mut poller,
    ));
}

#[test]
fn interpretation_validation_stops_inside_duplicate_row_pairs() {
    let interpretation = RealFunctionInterpretation {
        rows: rows(),
        default: 0,
    };
    let control = expired_control();
    let mut poller = Poller {
        control: &control,
        remaining: 10,
    };
    stopped(check_interpretation_rows(
        0,
        &interpretation,
        &[RealSort::Int],
        RealSort::Int,
        &rows_model(),
        &mut poller,
    ));
}

#[test]
fn exceptional_validation_stops_inside_rows() {
    let mut definitions = rows();
    definitions[1].arguments = Box::new([]);
    let exceptional = RealExceptionalInterpretation {
        operator: RealExceptionalOperator::IntegerDivision,
        rows: definitions,
        default: 0,
    };
    let control = expired_control();
    let mut poller = Poller {
        control: &control,
        remaining: 1,
    };
    stopped(check_exceptional_rows(
        0,
        &exceptional,
        &rows_model(),
        &mut poller,
    ));
}

#[test]
fn exceptional_validation_stops_inside_duplicate_row_pairs() {
    let exceptional = RealExceptionalInterpretation {
        operator: RealExceptionalOperator::IntegerDivision,
        rows: rows(),
        default: 0,
    };
    let control = expired_control();
    let mut poller = Poller {
        control: &control,
        remaining: 7,
    };
    stopped(check_exceptional_rows(
        0,
        &exceptional,
        &rows_model(),
        &mut poller,
    ));
}

#[test]
fn row_tuple_validation_stops_inside_argument_pairs() {
    let row = RealFunctionRow {
        arguments: Box::new([0, 0, 0]),
        result: 0,
    };
    let control = expired_control();
    let mut poller = Poller {
        control: &control,
        remaining: 1,
    };
    stopped(same_arguments(&row, &row, &rows_model(), &mut poller));
}
