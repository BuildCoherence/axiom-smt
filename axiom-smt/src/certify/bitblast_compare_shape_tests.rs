use super::*;
use crate::certify::bitblast_ops::{
    BvOpError, BvParameter, BvParameterizedOperation, SHAPE_WORD_KINDS,
};

type ShapeRecord = BvOpRecord<u32, BitRoot, BvParameterizedOperation>;

pub(super) fn fixture(
    kind: BvOp,
    width: u32,
    second: u32,
    parameter: BvParameter,
) -> (Gates, ShapeRecord) {
    let mut gates = Gates::default();
    let unary = matches!(
        kind,
        BvOp::Not
            | BvOp::Extract
            | BvOp::Repeat
            | BvOp::ZeroExtend
            | BvOp::SignExtend
            | BvOp::RotateLeft
            | BvOp::RotateRight
    );
    let mut lengths = vec![idx(width)];
    if !unary {
        lengths.push(idx(second));
    }
    let operands: Vec<Vec<_>> = lengths
        .iter()
        .map(|&length| (0..length).map(|_| gates.input()).collect())
        .collect();
    let op = BvParameterizedOperation {
        kind: BvOpKind::Bv(kind),
        parameter,
    };
    let reference = Reference::build_parameterized(op, idx(width), &lengths).unwrap();
    let results = gates.lower(&reference, &operands);
    (
        gates,
        BvOpRecord {
            op,
            width,
            operands,
            result: BvResult::Word(results),
            ident: 0,
        },
    )
}

fn both_refuse(payload: &AcceptedBitBlast<u32>, record: &ShapeRecord, expected: BvOpError) {
    assert_eq!(check_bv_op(payload, record).err(), Some(expected.clone()));
    assert_eq!(
        check_bv_op_circuit(payload, record).err(),
        Some(CompareError::Shape(expected))
    );
}

#[test]
fn shape_parameters_and_derived_widths_are_guarded_in_both_entries() {
    let mut refused = 0;
    for (kind, _) in SHAPE_WORD_KINDS {
        let parameter = match kind {
            BvOp::Extract => BvParameter::Extract { high: 2, low: 1 },
            BvOp::Repeat
            | BvOp::ZeroExtend
            | BvOp::SignExtend
            | BvOp::RotateLeft
            | BvOp::RotateRight => BvParameter::Count(1),
            _ => BvParameter::None,
        };
        let (gates, good) = fixture(kind, 3, if kind == BvOp::Concat { 1 } else { 3 }, parameter);
        let payload = gates.accepted();
        assert!(check_bv_op(&payload, &good)
            .unwrap()
            .matches(&payload, &good));
        assert!(check_bv_op_circuit(&payload, &good)
            .unwrap()
            .matches(&payload, &good));
        let mut wrong = good.clone();
        wrong.operands[0].pop();
        both_refuse(
            &payload,
            &wrong,
            BvOpError::OperandLength {
                operand: 0,
                expected: 3,
                got: 2,
            },
        );
        refused += 1;
        wrong = good.clone();
        wrong.operands.clear();
        let expected = if matches!(
            kind,
            BvOp::Not
                | BvOp::Extract
                | BvOp::Repeat
                | BvOp::ZeroExtend
                | BvOp::SignExtend
                | BvOp::RotateLeft
                | BvOp::RotateRight
        ) {
            1
        } else {
            2
        };
        both_refuse(
            &payload,
            &wrong,
            BvOpError::ArityMismatch { expected, got: 0 },
        );
        refused += 1;
        for bad in [
            BvParameter::None,
            BvParameter::Bit(0),
            BvParameter::Extract { high: 1, low: 0 },
            BvParameter::Count(1),
        ] {
            if std::mem::discriminant(&bad) == std::mem::discriminant(&parameter) {
                continue;
            }
            wrong = good.clone();
            wrong.op.parameter = bad;
            let expected = wrong
                .op
                .result_width(3, if kind == BvOp::Concat { 1 } else { 3 })
                .unwrap_err();
            both_refuse(&payload, &wrong, expected);
            refused += 1;
        }
        wrong = good.clone();
        let BvResult::Word(bits) = &mut wrong.result else {
            unreachable!()
        };
        let length = wire(bits.len());
        bits.push(BitRoot::False);
        both_refuse(
            &payload,
            &wrong,
            BvOpError::ResultLength {
                expected: length,
                got: length + 1,
            },
        );
        refused += 1;
    }
    let (gates, base) = fixture(
        BvOp::Extract,
        3,
        3,
        BvParameter::Extract { high: 2, low: 1 },
    );
    let payload = gates.accepted();
    for (high, low) in [(1, 2), (3, 0), (u32::MAX, u32::MAX)] {
        let mut wrong = base.clone();
        wrong.op.parameter = BvParameter::Extract { high, low };
        both_refuse(
            &payload,
            &wrong,
            BvOpError::ExtractRange {
                high,
                low,
                width: 3,
            },
        );
        refused += 1;
    }
    for kind in [BvOp::Repeat, BvOp::ZeroExtend, BvOp::SignExtend] {
        let (gates, mut wrong) = fixture(kind, 2, 2, BvParameter::Count(1));
        let payload = gates.accepted();
        wrong.op.parameter = BvParameter::Count(u32::MAX);
        both_refuse(&payload, &wrong, BvOpError::DerivedWidthTooLarge);
        refused += 1;
        if kind == BvOp::Repeat {
            wrong.op.parameter = BvParameter::Count(0);
            both_refuse(&payload, &wrong, BvOpError::RepeatZero);
            refused += 1;
        }
    }
    let concat: BvParameterizedOperation = BvOp::Concat.into();
    assert_eq!(
        concat.result_width(u32::MAX, 1),
        Err(BvOpError::DerivedWidthTooLarge)
    );
    refused += 1;
    let oversized = u64::from(u32::MAX) + 1;
    for result in [
        BvParameter::bit(oversized),
        BvParameter::count(oversized),
        BvParameter::extract(oversized, 0),
        BvParameter::extract(0, oversized),
    ] {
        assert_eq!(
            result,
            Err(BvOpError::ParameterTooLarge { value: oversized })
        );
        refused += 1;
    }
    assert_eq!(refused, 102);
    println!("shape parameter_and_shape refusals={refused} expected=102 both_entries=true");
}

#[test]
fn bounded_shape_entry_checks_every_operand_and_derived_result_without_lifting_bounds() {
    let cases = [
        (BvOp::Comp, 5, 5, BvParameter::None, 5),
        (BvOp::Concat, 1, 5, BvParameter::None, 5),
        (BvOp::Concat, 2, 3, BvParameter::None, 5),
        (BvOp::Repeat, 3, 3, BvParameter::Count(2), 6),
        (BvOp::ZeroExtend, 3, 3, BvParameter::Count(2), 5),
        (BvOp::SignExtend, 3, 3, BvParameter::Count(2), 5),
        (
            BvOp::Extract,
            5,
            5,
            BvParameter::Extract { high: 0, low: 0 },
            5,
        ),
    ];
    let mut refused = 0;
    for (kind, width, second, parameter, denied_width) in cases {
        let (gates, record) = fixture(kind, width, second, parameter);
        let payload = gates.accepted();
        assert!(check_bv_op_circuit(&payload, &record)
            .unwrap()
            .matches(&payload, &record));
        assert_eq!(
            check_bv_op(&payload, &record).err(),
            Some(BvOpError::WidthTooLarge {
                width: denied_width
            })
        );
        refused += 1;
    }
    let mut gates = Gates::default();
    let operands: Vec<_> = (0..17).map(|_| vec![gates.input()]).collect();
    let result = operands
        .iter()
        .fold(BitRoot::True, |a, b| gates.and(a, b[0]));
    let record = BvOpRecord {
        op: BvParameterizedOperation {
            kind: BvOpKind::And,
            parameter: BvParameter::None,
        },
        width: 1,
        operands,
        result: BvResult::Predicate(result),
        ident: 0,
    };
    assert_eq!(
        check_bv_op(&gates.accepted(), &record).err(),
        Some(BvOpError::TooManyOperandWires { count: 17 })
    );
    refused += 1;
    assert_eq!(refused, 8);
    println!("shape bounded_bounds refusals={refused} expected=8 operand_bound=4 result_bound=4 cut_bound=16");
}

#[test]
fn projected_edges_compare_existing_canonical_classes_without_creating_pairs() {
    let mut accepted = 0;
    for kind in [
        BvOp::Not,
        BvOp::Concat,
        BvOp::Extract,
        BvOp::Repeat,
        BvOp::ZeroExtend,
        BvOp::SignExtend,
        BvOp::RotateLeft,
        BvOp::RotateRight,
    ] {
        let parameter = match kind {
            BvOp::Extract => BvParameter::Extract { high: 2, low: 1 },
            BvOp::Repeat
            | BvOp::ZeroExtend
            | BvOp::SignExtend
            | BvOp::RotateLeft
            | BvOp::RotateRight => BvParameter::Count(2),
            _ => BvParameter::None,
        };
        let (gates, mut record) = fixture(kind, 3, 2, parameter);
        let mut substituted = Gates::default();
        let a = substituted.input();
        let b = substituted.input();
        let gate = substituted.and(a, b);
        record.operands[0] = vec![invert(gate), BitRoot::False, gate];
        if kind == BvOp::Concat {
            record.operands[1] = vec![BitRoot::True, invert(gate)];
        }
        let lengths: Vec<_> = record.operands.iter().map(Vec::len).collect();
        let reference = Reference::build_parameterized(record.op, 3, &lengths).unwrap();
        assert!(reference
            .nodes
            .iter()
            .all(|node| !matches!(node, Node::And(..))));
        record.result = BvResult::Word(substituted.lower(&reference, &record.operands));
        let before = substituted.wires.len();
        let payload = substituted.accepted();
        assert!(check_bv_op_circuit(&payload, &record)
            .unwrap()
            .matches(&payload, &record));
        assert_eq!(before, substituted.wires.len());
        assert!(!gates.wires.is_empty());
        accepted += 1;
    }
    assert_eq!(accepted, 8);
    println!("shape projected_classes accepted={accepted} expected=8 reference_pairs=0");
}

#[test]
fn variadic_shape_metadata_is_guarded_by_the_work_budget() {
    use crate::certify::bitblast_compare::check_bv_op_circuit_controlled;
    use crate::certify::bitblast_work::WorkError;
    let payload = Gates::default().accepted();
    let control = crate::check_control::CheckControl::new(&crate::query::CheckLimits::default());
    let mut record = BvOpRecord {
        op: BvParameterizedOperation {
            kind: BvOpKind::And,
            parameter: BvParameter::None,
        },
        width: 1,
        operands: vec![vec![BitRoot::True]; 17],
        result: BvResult::Predicate(BitRoot::True),
        ident: 0,
    };
    assert!(check_bv_op_circuit(&payload, &record)
        .unwrap()
        .matches(&payload, &record));
    record.operands[16].clear();
    let mut checked = 0;
    for limit in [0, 1, 16] {
        assert_eq!(
            check_bv_op_circuit_controlled(&payload, &record, limit, &control).err(),
            Some(CompareError::Work(WorkError::BudgetExceeded { limit }))
        );
        checked += 1;
    }
    both_refuse(
        &payload,
        &record,
        BvOpError::OperandLength {
            operand: 16,
            expected: 1,
            got: 0,
        },
    );
    checked += 1;
    assert_eq!(checked, 4);
    println!("shape metadata_budget checked={checked} expected=4 variadic_scan_controlled=true");
}

#[test]
fn predicate_shapes_derive_one_result_bit_at_every_operand_width() {
    let predicates = [
        BvOp::NegOv,
        BvOp::AddUOv,
        BvOp::AddSOv,
        BvOp::SubUOv,
        BvOp::SubSOv,
        BvOp::MulUOv,
        BvOp::MulSOv,
        BvOp::DivSOv,
        BvOp::Ult,
        BvOp::Ule,
        BvOp::Ugt,
        BvOp::Uge,
        BvOp::Slt,
        BvOp::Sle,
        BvOp::Sgt,
        BvOp::Sge,
        BvOp::Equal,
        BvOp::Distinct,
    ];
    let mut checked = 0;
    for width in [1, 4, 33, 100, 1024] {
        for kind in predicates {
            let operation: BvParameterizedOperation = kind.into();
            assert!(!operation.kind.word_result());
            let arity = if kind == BvOp::NegOv { 1 } else { 2 };
            let record = BvOpRecord {
                op: operation,
                width,
                operands: vec![vec![BitRoot::False; idx(width)]; arity],
                result: BvResult::Predicate(BitRoot::False),
                ident: 0,
            };
            assert_eq!(
                crate::certify::bitblast_ops::validate_shape(&record, || Ok::<(), BvOpError>(())),
                Ok(1)
            );
            checked += 1;
        }
    }
    assert_eq!(checked, 90);
    println!("shape predicate_width checked={checked} expected=90 result_width=1");
}
