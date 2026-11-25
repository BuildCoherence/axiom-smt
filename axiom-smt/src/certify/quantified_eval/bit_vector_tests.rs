use super::*;
use crate::certify::bitblast_ops::{BvOp, BvOpKind, BvParameter, BvParameterizedOperation};
use crate::certify::bitblast_reference::{Node, Reference};
use crate::query::{CheckLimits, Logic, SessionConfig};
use crate::session::Session;
use crate::term::BitVectorOperator as O;

fn reference(reference: &Reference, operands: &[u64]) -> u64 {
    let mut values = Vec::new();
    for node in &reference.nodes {
        let value = match *node {
            Node::Operand { operand, bit } => operands[operand] >> bit & 1 != 0,
            Node::Constant(value) => value,
            Node::And(left, right) => {
                (values[left.node] ^ left.negated) && (values[right.node] ^ right.negated)
            }
        };
        values.push(value);
    }
    reference
        .results
        .iter()
        .enumerate()
        .fold(0, |bits, (bit, literal)| {
            bits | (u64::from(values[literal.node] ^ literal.negated) << bit)
        })
}

#[test]
fn bit_vector_adapter_exhaustively_matches_reference_circuits() {
    use BvOp as B;
    for width in 1..=4 {
        let mut cases = vec![
            (O::Negate, B::Neg),
            (O::NotBits, B::Not),
            (O::Add, B::Add),
            (O::Subtract, B::Sub),
            (O::Multiply, B::Mul),
            (O::AndBits, B::And),
            (O::OrBits, B::Or),
            (O::XorBits, B::Xor),
            (O::Nand, B::Nand),
            (O::Nor, B::Nor),
            (O::Xnor, B::Xnor),
            (O::Comp, B::Comp),
            (O::Udiv, B::Udiv),
            (O::Urem, B::Urem),
            (O::Sdiv, B::Sdiv),
            (O::Srem, B::Srem),
            (O::Smod, B::Smod),
            (O::Shl, B::Shl),
            (O::Lshr, B::Lshr),
            (O::Ashr, B::Ashr),
            (O::Ult, B::Ult),
            (O::Ule, B::Ule),
            (O::Ugt, B::Ugt),
            (O::Uge, B::Uge),
            (O::Slt, B::Slt),
            (O::Sle, B::Sle),
            (O::Sgt, B::Sgt),
            (O::Sge, B::Sge),
            (O::Nego, B::NegOv),
            (O::Uaddo, B::AddUOv),
            (O::Saddo, B::AddSOv),
            (O::Usubo, B::SubUOv),
            (O::Ssubo, B::SubSOv),
            (O::Umulo, B::MulUOv),
            (O::Smulo, B::MulSOv),
            (O::Sdivo, B::DivSOv),
            (O::Concat, B::Concat),
            (O::Repeat(2), B::Repeat),
        ]
        .into_iter()
        .map(|(operator, kind)| (operator, kind, BvParameter::None))
        .collect::<Vec<_>>();
        cases.last_mut().unwrap().2 = BvParameter::Count(2);
        for amount in [0, width, width + 1] {
            cases.extend([
                (
                    O::ZeroExtend(amount),
                    B::ZeroExtend,
                    BvParameter::Count(amount),
                ),
                (
                    O::SignExtend(amount),
                    B::SignExtend,
                    BvParameter::Count(amount),
                ),
                (
                    O::RotateLeft(amount),
                    B::RotateLeft,
                    BvParameter::Count(amount),
                ),
                (
                    O::RotateRight(amount),
                    B::RotateRight,
                    BvParameter::Count(amount),
                ),
            ]);
        }
        for high in 0..width {
            for low in 0..=high {
                cases.push((
                    O::Extract(high, low),
                    B::Extract,
                    BvParameter::Extract { high, low },
                ));
            }
        }
        for (operator, kind, parameter) in cases {
            let mut session = Session::try_with_config(SessionConfig {
                logic: Logic::QfBv,
                ..Default::default()
            })
            .unwrap();
            let sort = session.bit_vector_sort(width).unwrap();
            let x = session.bit_vector_literal("0", width).unwrap();
            let y = session.bit_vector_literal("1", width).unwrap();
            let arity = operator.arity().0;
            let operands = if arity == 1 { vec![x] } else { vec![x, y] };
            let term = session.bit_vector_apply(operator, &operands).unwrap();
            let result = session.term_sort(term).unwrap();
            let actual_operator = session.term(term).unwrap().operator;
            let equal = session.construct(Operator::Equal, &[term, term]).unwrap();
            session.assert(equal, None).unwrap();
            let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
            let circuit = Reference::build_parameterized(
                BvParameterizedOperation {
                    kind: BvOpKind::Bv(kind),
                    parameter,
                },
                width as usize,
                &vec![width as usize; arity],
            )
            .unwrap();
            let control = CheckControl::new(&CheckLimits::default());
            for a in 0..1u64 << width {
                for b in 0..if arity == 1 { 1 } else { 1u64 << width } {
                    let inputs = if arity == 1 { vec![a] } else { vec![a, b] };
                    let values: Vec<_> = inputs
                        .iter()
                        .map(|&value| Value::Word(Word::from_u64(width, value)))
                        .collect();
                    let expected = reference(&circuit, &inputs);
                    let expected = if result == snapshot.bool_sort() {
                        Value::Bool(expected != 0)
                    } else {
                        Value::Word(Word::from_u64(
                            snapshot.bit_vector_width(result).unwrap(),
                            expected,
                        ))
                    };
                    assert_eq!(
                        operation(
                            &snapshot,
                            actual_operator,
                            result,
                            &values,
                            &control,
                            usize::MAX
                        )
                        .unwrap(),
                        expected,
                        "{operator:?} width={width} a={a} b={b}"
                    );
                }
            }
            assert_eq!(session.bit_vector_width(sort).unwrap(), Some(width));
        }
    }
}

#[test]
fn duplicate_words_compare_by_width_and_bits() {
    let mut session = Session::try_with_config(SessionConfig {
        logic: Logic::QfBv,
        ..Default::default()
    })
    .unwrap();
    let sort = session.bit_vector_sort(2).unwrap();
    session.declare("c", &[], sort).unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let control = CheckControl::new(&CheckLimits::default());
    let value = Value::Word(Word::from_u64(2, 1));
    assert_eq!(
        operation(
            &snapshot,
            Operator::Equal,
            snapshot.bool_sort(),
            &[value.clone(), value],
            &control,
            usize::MAX
        )
        .unwrap(),
        Value::Bool(true)
    );
    let wrong = Value::Word(Word::from_u64(4, 1));
    assert!(operation(
        &snapshot,
        Operator::Equal,
        snapshot.bool_sort(),
        &[Value::Word(Word::from_u64(2, 1)), wrong],
        &control,
        usize::MAX
    )
    .is_err());
    assert_eq!(snapshot.bit_vector_width(sort), Some(2));
    for (values, expected) in [
        (vec![Value::Bool(false), Value::Bool(true)], true),
        (vec![Value::Bool(false), Value::Bool(false)], false),
        (
            vec![Value::Bool(false), Value::Bool(true), Value::Bool(false)],
            false,
        ),
    ] {
        assert_eq!(
            operation(
                &snapshot,
                Operator::Distinct,
                snapshot.bool_sort(),
                &values,
                &control,
                usize::MAX
            )
            .unwrap(),
            Value::Bool(expected)
        );
    }
}

#[test]
fn finite_assignment_budget_is_shared_by_all_original_roots() {
    let mut session = Session::try_with_config(SessionConfig {
        logic: Logic::Bv,
        ..Default::default()
    })
    .unwrap();
    let sort = session.bit_vector_sort(11).unwrap();
    let variable = session.bound_variable(0, sort).unwrap();
    let body = session
        .construct(Operator::Equal, &[variable, variable])
        .unwrap();
    let quantified = session.forall(sort, body).unwrap();
    session.assert(quantified, None).unwrap();
    session.assert(quantified, None).unwrap();
    let control = CheckControl::new(&CheckLimits::default());
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let result = evaluate(&snapshot, &HashMap::new(), &control, 100_000, &[]).unwrap();
    assert_eq!(result.assignments, MAX_ASSIGNMENTS);
    assert_eq!(result.roots, vec![true, true]);
    session.assert(quantified, None).unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    assert!(matches!(
        evaluate(&snapshot, &HashMap::new(), &control, 100_000, &[]),
        Err(Failure::Budget)
    ));
}

#[test]
fn a_wide_witness_cannot_skip_an_inexact_nested_quantifier() {
    for (width, complete) in [(2, true), (13, false)] {
        let mut session = Session::try_with_config(SessionConfig {
            logic: Logic::Bv,
            ..Default::default()
        })
        .unwrap();
        let outer = session.bit_vector_sort(64).unwrap();
        let inner = session.bit_vector_sort(width).unwrap();
        let variable = session.bound_variable(0, inner).unwrap();
        let body = session
            .construct(Operator::Equal, &[variable, variable])
            .unwrap();
        let all = session.forall(inner, body).unwrap();
        let some = session.exists(outer, all).unwrap();
        session.assert(some, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let control = CheckControl::new(&CheckLimits::default());
        let result = evaluate(
            &snapshot,
            &HashMap::new(),
            &control,
            100_000,
            &[vec![Value::Word(Word::from_u64(64, 0))]],
        );
        if complete {
            assert_eq!(result.unwrap().roots, vec![true]);
        } else {
            assert!(matches!(result, Err(Failure::Budget)));
        }
    }
}
