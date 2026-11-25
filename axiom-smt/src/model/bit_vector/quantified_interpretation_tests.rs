use super::*;
use crate::certify::bv_eval::uf::{ArrayValue, UfInterpretation, UfRow};
use crate::certify::quantified_eval::bit_vector::Interpretation as TotalInterpretation;
use crate::query::{CheckLimits, Logic, SessionConfig};

fn session() -> Session {
    Session::try_with_config(SessionConfig {
        logic: Logic::Aufbv,
        ..Default::default()
    })
    .unwrap()
}

fn word(width: u32, value: u64) -> Value {
    Value::Word(Word::from_u64(width, value))
}

#[test]
fn quantified_model_publishes_the_judged_function_and_array_defaults() {
    let mut session = session();
    let scalar = session.bit_vector_sort(2).unwrap();
    let array_sort = session.intern_array_sort(scalar, scalar).unwrap();
    let roles = session.array_roles().next().unwrap();
    let a_decl = session.declare("a", &[], array_sort).unwrap();
    let a = session.apply(a_decl, &[]).unwrap();
    let f = session.declare("f", &[scalar], scalar).unwrap();
    let x = session.bound_variable(0, scalar).unwrap();
    let zero = session.bit_vector_literal("0", 2).unwrap();
    let one = session.bit_vector_literal("1", 2).unwrap();
    let two = session.bit_vector_literal("2", 2).unwrap();
    let three = session.bit_vector_literal("3", 2).unwrap();
    let at_zero = session.construct(Operator::Equal, &[x, zero]).unwrap();
    let fx = session.apply(f, &[x]).unwrap();
    let expected = session
        .construct(Operator::Ite, &[at_zero, one, two])
        .unwrap();
    let equal = session.construct(Operator::Equal, &[fx, expected]).unwrap();
    let all = session.forall(scalar, equal).unwrap();
    session.assert(all, None).unwrap();
    let read = session.apply(roles.select, &[a, x]).unwrap();
    let expected = session
        .construct(Operator::Ite, &[at_zero, three, one])
        .unwrap();
    let equal = session
        .construct(Operator::Equal, &[read, expected])
        .unwrap();
    let all = session.forall(scalar, equal).unwrap();
    session.assert(all, None).unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let control = CheckControl::new(&CheckLimits::default());
    let mut interpretation = TotalInterpretation::default();
    interpretation.arrays.insert(
        a_decl,
        ArrayValue {
            default: word(2, 1),
            rows: [(word(2, 0), word(2, 3))].into_iter().collect(),
        },
    );
    interpretation.functions.insert(
        f,
        UfInterpretation {
            default: word(2, 2),
            rows: vec![UfRow {
                arguments: vec![word(2, 0)],
                result: word(2, 1),
            }],
        },
    );
    let model =
        certify_quantified_interpretation(snapshot, &interpretation, &[], &control).unwrap();
    let table = model
        .presentation()
        .interpretations
        .iter()
        .find(|table| table.declaration == f)
        .unwrap();
    assert_eq!(model.bit_vector_value(table.default).unwrap(), word(2, 2));
    assert_eq!(model.bit_vector_value(table.rows[0].1).unwrap(), word(2, 1));
    let (_, printed) = model
        .array_constant_text(a_decl, array_sort)
        .unwrap()
        .unwrap();
    assert_eq!(
        printed,
        "(store ((as const (Array (_ BitVec 2) (_ BitVec 2))) #b01) #b00 #b11)"
    );
    let off_row = session.apply(f, &[two]).unwrap();
    let value = model
        .evaluate_bit_vector_current(&session, off_row)
        .unwrap();
    assert_eq!(model.bit_vector_value(value).unwrap(), word(2, 2));
    let on_row = session.apply(f, &[zero]).unwrap();
    let value = model.evaluate_bit_vector_current(&session, on_row).unwrap();
    assert_eq!(model.bit_vector_value(value).unwrap(), word(2, 1));
    let off_row = session.apply(roles.select, &[a, two]).unwrap();
    let value = model
        .evaluate_bit_vector_current(&session, off_row)
        .unwrap();
    assert_eq!(model.bit_vector_value(value).unwrap(), word(2, 1));
    let on_row = session.apply(roles.select, &[a, zero]).unwrap();
    let value = model.evaluate_bit_vector_current(&session, on_row).unwrap();
    assert_eq!(model.bit_vector_value(value).unwrap(), word(2, 3));
}

#[test]
fn quantified_model_rejects_false_original_array_and_function_roots() {
    for use_array in [true, false] {
        let mut session = session();
        let scalar = session.bit_vector_sort(3).unwrap();
        let x = session.bound_variable(0, scalar).unwrap();
        let mut interpretation = TotalInterpretation::default();
        let applied = if use_array {
            let array_sort = session.intern_array_sort(scalar, scalar).unwrap();
            let roles = session.array_roles().next().unwrap();
            let declaration = session.declare("a", &[], array_sort).unwrap();
            let a = session.apply(declaration, &[]).unwrap();
            interpretation.arrays.insert(
                declaration,
                ArrayValue {
                    default: word(3, 0),
                    rows: Default::default(),
                },
            );
            session.apply(roles.select, &[a, x]).unwrap()
        } else {
            let declaration = session.declare("f", &[scalar], scalar).unwrap();
            interpretation.functions.insert(
                declaration,
                UfInterpretation {
                    default: word(3, 0),
                    rows: Vec::new(),
                },
            );
            session.apply(declaration, &[x]).unwrap()
        };
        let equal = session.construct(Operator::Equal, &[applied, x]).unwrap();
        let all = session.forall(scalar, equal).unwrap();
        session.assert(all, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let control = CheckControl::new(&CheckLimits::default());
        assert!(matches!(
            certify_quantified_interpretation(snapshot, &interpretation, &[], &control),
            Err(ProducerFailure::Invalid(BitVectorModelError::Veto(_)))
        ));
    }
}

#[test]
fn quantified_model_missing_values_remain_incomplete() {
    let mut session = session();
    let scalar = session.bit_vector_sort(2).unwrap();
    let f = session.declare("f", &[scalar], scalar).unwrap();
    let x = session.bound_variable(0, scalar).unwrap();
    let fx = session.apply(f, &[x]).unwrap();
    let equality = session.construct(Operator::Equal, &[fx, fx]).unwrap();
    let all = session.forall(scalar, equality).unwrap();
    session.assert(all, None).unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let control = CheckControl::new(&CheckLimits::default());
    assert!(matches!(
        certify_quantified_interpretation(snapshot, &TotalInterpretation::default(), &[], &control),
        Err(ProducerFailure::Invalid(BitVectorModelError::Incomplete))
    ));
}
