use super::*;
use crate::certify::bv_eval::BvPayload;
use crate::query::CheckLimits;

fn control() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

fn bits(width: u32) -> BvSort {
    BvSort::BitVec { width }
}

fn word(width: u32, value: u64) -> Value {
    Value::Word(Word::try_from_u64(width, value).unwrap())
}

fn literal(width: u32, value: u64) -> UfNode {
    let Value::Word(value) = word(width, value) else {
        unreachable!()
    };
    UfNode::Bv(BvNode::constant(width, &value))
}

fn op(kind: BvKind, sort: BvSort, args: &[u32]) -> UfNode {
    UfNode::Bv(BvNode::op(kind, sort, args, BvPayload::None))
}

fn fixture() -> (UfQuery, UfModel) {
    let query = UfQuery {
        nodes: vec![
            UfNode::Bv(BvNode::variable(bits(65))),
            literal(65, 0),
            op(BvKind::BvAdd, bits(65), &[0, 1]),
            UfNode::Apply {
                function: 0,
                sort: bits(65),
                args: vec![2],
            },
            UfNode::Apply {
                function: 1,
                sort: BvSort::Boolean,
                args: vec![3],
            },
            UfNode::Boolean(true),
            op(BvKind::Equal, BvSort::Boolean, &[4, 5]),
            UfNode::Apply {
                function: 0,
                sort: bits(65),
                args: vec![0],
            },
            op(BvKind::Equal, BvSort::Boolean, &[3, 7]),
        ],
        assertions: vec![BvRoot::new(6, 0), BvRoot::new(8, 1)],
        assumptions: vec![],
        signatures: vec![
            UfSignature {
                name: "f".into(),
                arguments: vec![bits(65)],
                result: bits(65),
            },
            UfSignature {
                name: "g".into(),
                arguments: vec![bits(65)],
                result: BvSort::Boolean,
            },
        ],
    };
    let mut values = vec![None; query.nodes.len()];
    values[0] = Some(word(65, 7));
    let model = UfModel {
        values,
        functions: vec![
            UfInterpretation {
                rows: vec![UfRow {
                    arguments: vec![word(65, 7)],
                    result: word(65, 9),
                }],
                default: word(65, 0),
            },
            UfInterpretation {
                rows: vec![UfRow {
                    arguments: vec![word(65, 9)],
                    result: Value::Bool(true),
                }],
                default: Value::Bool(false),
            },
        ],
    };
    (query, model)
}

#[test]
fn original_nested_applications_use_recomputed_wide_arguments() {
    let (query, model) = fixture();
    let values = evaluate_original(&query, &model, &control(), usize::MAX).unwrap();
    assert_eq!(values[2], word(65, 7));
    assert_eq!(values[3], word(65, 9));
    assert_eq!(values[4], Value::Bool(true));
    assert_eq!(values[7], word(65, 9));
}

#[test]
fn abstract_application_overrides_do_not_override_bv_arithmetic() {
    let (query, model) = fixture();
    let mut overrides = model.values;
    overrides[3] = Some(word(65, 11));
    overrides[4] = Some(Value::Bool(false));
    overrides[7] = Some(word(65, 9));
    let values = abstract_values(&query, &overrides, &control(), usize::MAX).unwrap();
    assert_eq!(values[2], word(65, 7));
    assert_eq!(values[6], Value::Bool(false));
    assert_eq!(values[8], Value::Bool(false));
    overrides[2] = Some(word(65, 100));
    assert!(matches!(
        abstract_values(&query, &overrides, &control(), usize::MAX),
        Err(UfError::Artifact {
            node: 2,
            reason: UfArtifactReason::UnexpectedValue
        })
    ));
}

#[test]
fn wrong_default_on_exercised_tuple_is_red() {
    let (query, mut model) = fixture();
    model.functions[0].rows.clear();
    model.functions[0].default = word(65, 9);
    assert!(evaluate_original(&query, &model, &control(), usize::MAX).is_ok());
    model.functions[0].default = word(65, 8);
    assert_eq!(
        evaluate_original(&query, &model, &control(), usize::MAX),
        Err(UfError::False {
            occurrence: BvOccurrence::Assertion(0)
        })
    );
}

#[test]
fn flipped_function_result_bit_is_red() {
    let (query, mut model) = fixture();
    model.functions[0].rows[0].result = word(65, 8);
    assert_eq!(
        evaluate_original(&query, &model, &control(), usize::MAX),
        Err(UfError::False {
            occurrence: BvOccurrence::Assertion(0)
        })
    );
}

#[test]
fn bool_arguments_and_differently_sized_signature_positions_work() {
    let query = UfQuery {
        nodes: vec![
            UfNode::Boolean(true),
            literal(3, 5),
            UfNode::Apply {
                function: 0,
                sort: bits(1),
                args: vec![0, 1],
            },
            literal(1, 1),
            op(BvKind::Equal, BvSort::Boolean, &[2, 3]),
        ],
        assertions: vec![BvRoot::new(4, 0)],
        assumptions: vec![],
        signatures: vec![UfSignature {
            name: "mixed".into(),
            arguments: vec![BvSort::Boolean, bits(3)],
            result: bits(1),
        }],
    };
    let model = UfModel {
        values: vec![None; 5],
        functions: vec![UfInterpretation {
            rows: vec![UfRow {
                arguments: vec![Value::Bool(true), word(3, 5)],
                result: word(1, 1),
            }],
            default: word(1, 0),
        }],
    };
    assert!(evaluate_original(&query, &model, &control(), usize::MAX).is_ok());
}

#[test]
fn wrong_default_width_and_missing_interpretation_are_artifacts() {
    let (query, mut model) = fixture();
    model.functions[0].default = word(64, 0);
    assert!(matches!(
        evaluate_original(&query, &model, &control(), 0),
        Err(UfError::Artifact {
            reason: UfArtifactReason::DefaultSort(0),
            ..
        })
    ));
    model.functions.pop();
    assert!(matches!(
        evaluate_original(&query, &model, &control(), usize::MAX),
        Err(UfError::Artifact {
            reason: UfArtifactReason::FunctionCount {
                expected: 2,
                actual: 1
            },
            ..
        })
    ));
}

#[test]
fn conflicting_duplicate_table_row_is_red_but_identical_duplicate_is_valid() {
    let (query, mut model) = fixture();
    let row = model.functions[0].rows[0].clone();
    model.functions[0].rows.push(row);
    assert!(evaluate_original(&query, &model, &control(), usize::MAX).is_ok());
    model.functions[0].rows[1].result = word(65, 10);
    assert!(matches!(
        evaluate_original(&query, &model, &control(), usize::MAX),
        Err(UfError::Artifact {
            reason: UfArtifactReason::ConflictingRows {
                function: 0,
                row: 1
            },
            ..
        })
    ));
}

#[test]
fn row_arity_argument_sort_and_result_sort_are_checked() {
    let (query, model) = fixture();
    let mut bad = model.clone();
    bad.functions[0].rows[0].arguments.clear();
    assert!(matches!(
        evaluate_original(&query, &bad, &control(), usize::MAX),
        Err(UfError::Artifact {
            reason: UfArtifactReason::RowArity { .. },
            ..
        })
    ));
    bad = model.clone();
    bad.functions[0].rows[0].arguments[0] = Value::Bool(false);
    assert!(matches!(
        evaluate_original(&query, &bad, &control(), usize::MAX),
        Err(UfError::Artifact {
            reason: UfArtifactReason::RowArgumentSort { .. },
            ..
        })
    ));
    bad = model;
    bad.functions[0].rows[0].result = Value::Bool(true);
    assert!(matches!(
        evaluate_original(&query, &bad, &control(), usize::MAX),
        Err(UfError::Artifact {
            reason: UfArtifactReason::RowResultSort { .. },
            ..
        })
    ));
}

#[test]
fn invalid_application_edges_and_signature_are_typed() {
    let (mut query, model) = fixture();
    query.nodes[3] = UfNode::Apply {
        function: 0,
        sort: bits(65),
        args: vec![u32::MAX],
    };
    assert!(matches!(
        evaluate_original(&query, &model, &control(), usize::MAX),
        Err(UfError::Artifact {
            node: 3,
            reason: UfArtifactReason::Bv(BvArtifactReason::OutOfRangeArgument)
        })
    ));
    query.nodes[3] = UfNode::Apply {
        function: 0,
        sort: bits(65),
        args: vec![3],
    };
    assert!(matches!(
        evaluate_original(&query, &model, &control(), usize::MAX),
        Err(UfError::Artifact {
            node: 3,
            reason: UfArtifactReason::Bv(BvArtifactReason::ForwardArgument)
        })
    ));
    query.nodes[3] = UfNode::Apply {
        function: 0,
        sort: bits(64),
        args: vec![2],
    };
    assert!(matches!(
        evaluate_original(&query, &model, &control(), usize::MAX),
        Err(UfError::Artifact {
            node: 3,
            reason: UfArtifactReason::ApplicationResultSort(0)
        })
    ));
}

#[test]
fn malformed_wide_word_is_rejected() {
    let (query, mut model) = fixture();
    model.values[0] = Some(Value::Word(Word::Narrow { width: 65, bits: 7 }));
    assert!(matches!(
        evaluate_original(&query, &model, &control(), usize::MAX),
        Err(UfError::Artifact {
            node: 0,
            reason: UfArtifactReason::Bv(BvArtifactReason::MalformedWord)
        })
    ));
}

#[test]
fn assumption_failure_preserves_its_original_position() {
    let (mut query, model) = fixture();
    query.nodes.push(UfNode::Boolean(false));
    query.assumptions.push(BvRoot::new(9, 42));
    let mut model = model;
    model.values.push(None);
    assert_eq!(
        evaluate_original(&query, &model, &control(), usize::MAX),
        Err(UfError::False {
            occurrence: BvOccurrence::Assumption(42)
        })
    );
}

#[test]
fn budget_and_stop_are_distinct_from_artifact_and_false() {
    let (query, model) = fixture();
    assert!(matches!(
        evaluate_original(&query, &model, &control(), 0),
        Err(UfError::Incomplete { bound: 0, .. })
    ));
    let stopped = CheckControl::new(&CheckLimits {
        timeout: Some(std::time::Duration::ZERO),
        ..CheckLimits::default()
    });
    assert!(matches!(
        evaluate_original(&query, &model, &stopped, usize::MAX),
        Err(UfError::Stopped(_))
    ));
}

#[test]
fn arrays_with_differing_defaults_are_equal_only_when_rows_cover_the_domain() {
    let array = |default, rows: &[(u64, u64)]| ArrayValue {
        default: word(1, default),
        rows: rows
            .iter()
            .map(|&(i, e)| (word(1, i), word(1, e)))
            .collect(),
    };
    let ones = array(1, &[]);
    assert!(arrays_equal(&array(0, &[(0, 1), (1, 1)]), &ones, bits(1)));
    assert!(!arrays_equal(&array(0, &[(0, 1)]), &ones, bits(1)));
    assert!(!arrays_equal(&array(0, &[(0, 1), (1, 0)]), &ones, bits(1)));
    assert!(!arrays_equal(&array(0, &[]), &array(1, &[]), bits(64)));
}
