use super::*;
use crate::certify::bitblast_compare::{
    check_bv_op_circuit_controlled, measured_compare, DEFAULT_COMPARE_WORK,
};
use crate::certify::bitblast_ops::{
    BvOpError, BvParameter, BvParameterizedOperation, SHAPE_WORD_KINDS,
};
use crate::query::CheckLimits;

type ShapeRecord = BvOpRecord<u32, BitRoot, BvParameterizedOperation>;
const WIDTHS: [u32; 10] = [1, 2, 3, 5, 8, 16, 33, 64, 65, 100];

fn parameters(kind: BvOp, width: u32) -> Vec<(BvParameter, u32)> {
    let mut boundary = vec![0, 1, width - 1, width, width + 1];
    boundary.sort_unstable();
    boundary.dedup();
    match kind {
        BvOp::Concat => boundary
            .into_iter()
            .filter(|&n| n > 0)
            .map(|n| (BvParameter::None, n))
            .collect(),
        BvOp::Extract => {
            let indices: Vec<_> = boundary.into_iter().filter(|&n| n < width).collect();
            indices
                .iter()
                .flat_map(|&high| {
                    indices
                        .iter()
                        .filter(move |&&low| low <= high)
                        .map(move |&low| (BvParameter::Extract { high, low }, width))
                })
                .collect()
        }
        BvOp::Repeat => boundary
            .into_iter()
            .filter(|&n| n > 0)
            .map(|n| (BvParameter::Count(n), width))
            .collect(),
        BvOp::ZeroExtend | BvOp::SignExtend | BvOp::RotateLeft | BvOp::RotateRight => boundary
            .into_iter()
            .map(|n| (BvParameter::Count(n), width))
            .collect(),
        _ => vec![(BvParameter::None, width)],
    }
}

fn arity(kind: BvOp) -> usize {
    if matches!(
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
    }
}

fn operands(aig: &mut Aig, kind: BvOp, width: u32, second: u32, mode: usize) -> Vec<Word> {
    (0..arity(kind))
        .map(|i| {
            let length = if i == 0 { width } else { second };
            match mode {
                0 => circuits::input_word(aig, length).unwrap(),
                1 => seeded_pair(length, 0x19ad_92bd + u64::try_from(i).unwrap()).remove(0),
                2 => Word::new(vec![AigLit::FALSE; usize::try_from(length).unwrap()]).unwrap(),
                _ => unreachable!(),
            }
        })
        .collect()
}

fn engine_result(aig: &mut Aig, kind: BvOp, parameter: BvParameter, words: &[Word]) -> Vec<AigLit> {
    let a = &words[0];
    let count = if let BvParameter::Count(n) = parameter {
        n
    } else {
        0
    };
    let result = match kind {
        BvOp::Not => circuits::not(a).unwrap(),
        BvOp::And => circuits::bitwise_and(aig, a, &words[1]).unwrap(),
        BvOp::Or => circuits::bitwise_or(aig, a, &words[1]).unwrap(),
        BvOp::Xor => circuits::bitwise_xor(aig, a, &words[1]).unwrap(),
        BvOp::Nand => circuits::bitwise_nand(aig, a, &words[1]).unwrap(),
        BvOp::Nor => circuits::bitwise_nor(aig, a, &words[1]).unwrap(),
        BvOp::Xnor => circuits::bitwise_xnor(aig, a, &words[1]).unwrap(),
        BvOp::Comp => circuits::comp(aig, a, &words[1]).unwrap(),
        BvOp::Concat => circuits::concat(a, &words[1]).unwrap(),
        BvOp::Extract => {
            let BvParameter::Extract { high, low } = parameter else {
                panic!("extract parameter")
            };
            circuits::extract(a, high, low).unwrap()
        }
        BvOp::Repeat => circuits::repeat(a, count).unwrap(),
        BvOp::ZeroExtend => circuits::zero_extend(a, count).unwrap(),
        BvOp::SignExtend => circuits::sign_extend(a, count).unwrap(),
        BvOp::RotateLeft => circuits::rotate_left(a, count).unwrap(),
        BvOp::RotateRight => circuits::rotate_right(a, count).unwrap(),
        _ => panic!("shape kind"),
    };
    word_bits(&result)
}

fn recorded(
    aig: &Aig,
    kind: BvOp,
    width: u32,
    parameter: BvParameter,
    words: &[Word],
    outputs: &[AigLit],
) -> (AcceptedBitBlast<u32>, ShapeRecord) {
    let (payload, record) = record_from_edges(aig, kind, width, words, outputs);
    (
        payload,
        BvOpRecord {
            op: BvParameterizedOperation {
                kind: BvOpKind::Bv(kind),
                parameter,
            },
            width: record.width,
            ident: record.ident,
            operands: record.operands,
            result: record.result,
        },
    )
}

#[test]
fn shape_engine_circuits_compare_at_ten_widths_and_boundary_parameters() {
    let expected = [
        30, 30, 30, 30, 30, 30, 30, 30, 111, 156, 111, 141, 141, 141, 141,
    ];
    let mut total = 0;
    for ((kind, name), expected) in SHAPE_WORD_KINDS.into_iter().zip(expected) {
        let mut accepted = 0;
        for width in WIDTHS {
            for (parameter, second) in parameters(kind, width) {
                for mode in 0..3 {
                    let mut aig = Aig::new();
                    let words = operands(&mut aig, kind, width, second, mode);
                    let outputs = engine_result(&mut aig, kind, parameter, &words);
                    let (payload, record) =
                        recorded(&aig, kind, width, parameter, &words, &outputs);
                    let token = compare_circuit(&payload, &record).unwrap_or_else(|error|
                        panic!("{name} width={width} second={second} parameter={parameter:?} mode={mode}: {error:?}"));
                    assert!(token.matches(&payload, &record));
                    accepted += 1;
                }
            }
        }
        assert_eq!(accepted, expected, "{name}");
        total += accepted;
        println!(
            "shape C operator={name} accepted={accepted} expected={expected} widths=10 modes=3"
        );
    }
    assert_eq!(total, 1182);
    assert_eq!(SHAPE_WORD_KINDS.len(), 15);
    println!("shape C total={total} expected=1182 widths={WIDTHS:?}");
}

#[derive(Clone, Copy, Debug)]
enum Plant {
    RotationOffset,
    RotationDirection,
    ConcatSwapped,
    ExtractHigh,
    ExtractLow,
    SignFalse,
    ZeroSign,
    RepeatShort,
    NandPositive,
    XnorXor,
    CompPredicate,
    WrongParameter,
    ExtractInverted,
    ResultLong,
}

#[test]
fn planted_shape_and_bitwise_versions_have_typed_refusals() {
    let plants = [
        Plant::RotationOffset,
        Plant::RotationDirection,
        Plant::ConcatSwapped,
        Plant::ExtractHigh,
        Plant::ExtractLow,
        Plant::SignFalse,
        Plant::ZeroSign,
        Plant::RepeatShort,
        Plant::NandPositive,
        Plant::XnorXor,
        Plant::CompPredicate,
        Plant::WrongParameter,
        Plant::ExtractInverted,
        Plant::ResultLong,
    ];
    let mut refused = 0;
    for plant in plants {
        let (kind, parameter, second) = match plant {
            Plant::RotationOffset | Plant::RotationDirection => {
                (BvOp::RotateLeft, BvParameter::Count(1), 5)
            }
            Plant::ConcatSwapped => (BvOp::Concat, BvParameter::None, 2),
            Plant::ExtractHigh | Plant::ExtractLow | Plant::ExtractInverted => {
                (BvOp::Extract, BvParameter::Extract { high: 3, low: 1 }, 5)
            }
            Plant::SignFalse => (BvOp::SignExtend, BvParameter::Count(2), 5),
            Plant::ZeroSign => (BvOp::ZeroExtend, BvParameter::Count(2), 5),
            Plant::RepeatShort | Plant::WrongParameter => (BvOp::Repeat, BvParameter::Count(2), 5),
            Plant::NandPositive => (BvOp::Nand, BvParameter::None, 5),
            Plant::XnorXor => (BvOp::Xnor, BvParameter::None, 5),
            Plant::CompPredicate => (BvOp::Comp, BvParameter::None, 5),
            Plant::ResultLong => (BvOp::Not, BvParameter::None, 5),
        };
        let width = 5;
        let mut aig = Aig::new();
        let words = operands(&mut aig, kind, width, second, 0);
        let a = &words[0];
        let mut outputs = match plant {
            Plant::RotationOffset => word_bits(&circuits::rotate_left(a, 2).unwrap()),
            Plant::RotationDirection => word_bits(&circuits::rotate_right(a, 1).unwrap()),
            Plant::ConcatSwapped => word_bits(&circuits::concat(&words[1], a).unwrap()),
            Plant::ExtractHigh => word_bits(&circuits::extract(a, 4, 1).unwrap()),
            Plant::ExtractLow => word_bits(&circuits::extract(a, 3, 2).unwrap()),
            Plant::SignFalse => word_bits(&circuits::zero_extend(a, 2).unwrap()),
            Plant::ZeroSign => word_bits(&circuits::sign_extend(a, 2).unwrap()),
            Plant::RepeatShort => word_bits(&circuits::repeat(a, 1).unwrap()),
            Plant::NandPositive => {
                word_bits(&circuits::bitwise_and(&mut aig, a, &words[1]).unwrap())
            }
            Plant::XnorXor => word_bits(&circuits::bitwise_xor(&mut aig, a, &words[1]).unwrap()),
            _ => engine_result(&mut aig, kind, parameter, &words),
        };
        if matches!(plant, Plant::ResultLong) {
            outputs.push(AigLit::FALSE);
        }
        let (payload, mut record) = recorded(&aig, kind, width, parameter, &words, &outputs);
        match plant {
            Plant::CompPredicate => {
                let BvResult::Word(bits) = &record.result else {
                    unreachable!()
                };
                record.result = BvResult::Predicate(bits[0]);
            }
            Plant::WrongParameter => record.op.parameter = BvParameter::Extract { high: 3, low: 1 },
            Plant::ExtractInverted => {
                record.op.parameter = BvParameter::Extract { high: 1, low: 3 }
            }
            _ => {}
        }
        let error = match compare_circuit(&payload, &record) {
            Ok(_) => panic!("{plant:?} unexpectedly accepted"),
            Err(error) => error,
        };
        let expected = match plant {
            Plant::ExtractHigh => CompareError::Shape(BvOpError::ResultLength {
                expected: 3,
                got: 4,
            }),
            Plant::ExtractLow => CompareError::Shape(BvOpError::ResultLength {
                expected: 3,
                got: 2,
            }),
            Plant::RepeatShort => CompareError::Shape(BvOpError::ResultLength {
                expected: 10,
                got: 5,
            }),
            Plant::CompPredicate => CompareError::Shape(BvOpError::ResultShape {
                expected_word: true,
                got_word: false,
            }),
            Plant::WrongParameter => CompareError::Shape(BvOpError::ParameterVariant {
                kind: BvOpKind::Bv(BvOp::Repeat),
                parameter: BvParameter::Extract { high: 3, low: 1 },
            }),
            Plant::ExtractInverted => CompareError::Shape(BvOpError::ExtractRange {
                high: 1,
                low: 3,
                width,
            }),
            Plant::ResultLong => CompareError::Shape(BvOpError::ResultLength {
                expected: 5,
                got: 6,
            }),
            Plant::SignFalse | Plant::ZeroSign => CompareError::ResultMismatch { bit: 5 },
            _ => CompareError::ResultMismatch { bit: 0 },
        };
        assert_eq!(error, expected, "{plant:?}");
        println!("shape D plant={plant:?} refused=true reason={error:?}");
        refused += 1;
    }
    assert_eq!(refused, 14);
    println!("shape D planted=14 refused={refused}");
}

#[test]
fn shape_compare_work_and_single_compare_seconds() {
    let mut measured = 0;
    for width in [100, 1024] {
        for (kind, name) in SHAPE_WORD_KINDS {
            let parameter = match kind {
                BvOp::Extract => BvParameter::Extract {
                    high: width - 1,
                    low: 1,
                },
                BvOp::Repeat => BvParameter::Count(2),
                BvOp::ZeroExtend | BvOp::SignExtend => BvParameter::Count(width + 1),
                BvOp::RotateLeft | BvOp::RotateRight => BvParameter::Count(width - 1),
                _ => BvParameter::None,
            };
            let second = if kind == BvOp::Concat {
                width + 1
            } else {
                width
            };
            let mut aig = Aig::new();
            let words = operands(&mut aig, kind, width, second, 0);
            let outputs = engine_result(&mut aig, kind, parameter, &words);
            let (payload, record) = recorded(&aig, kind, width, parameter, &words, &outputs);
            // The step count, not the elapsed seconds, bounds the compare: steps do not grow with
            // the machine's load.
            let control = CheckControl::new(&CheckLimits::default());
            let start = Instant::now();
            let (token, steps) =
                measured_compare(&payload, &record, DEFAULT_COMPARE_WORK, &control).unwrap();
            let seconds = start.elapsed().as_secs_f64();
            assert!(token.matches(&payload, &record));
            assert!(steps <= DEFAULT_COMPARE_WORK);
            assert!(
                check_bv_op_circuit_controlled(&payload, &record, steps, &control)
                    .unwrap()
                    .matches(&payload, &record)
            );
            assert!(matches!(
                check_bv_op_circuit_controlled(&payload, &record, steps - 1, &control),
                Err(CompareError::Work(_))
            ));
            println!("shape cost operator={name} width={width} result_width={} parameter={parameter:?} steps={steps} seconds={seconds:.6} build={} default_holds=true",
                outputs.len(), if cfg!(debug_assertions) { "debug" } else { "release" });
            measured += 1;
        }
    }
    assert_eq!(measured, 30);
    println!("shape cost measured={measured} expected=30 default_holds=true");
}
