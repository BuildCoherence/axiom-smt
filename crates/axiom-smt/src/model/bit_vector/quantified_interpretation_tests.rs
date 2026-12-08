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
fn wide_universal_function_model_checks_unsampled_default() {
    let mut session = Session::try_with_config(SessionConfig {
        logic: Logic::UfBv,
        ..Default::default()
    })
    .unwrap();
    let scalar = session.bit_vector_sort(65).unwrap();
    let function = session.declare("f", &[scalar], scalar).unwrap();
    let variable = session.bound_variable(0, scalar).unwrap();
    let application = session.apply(function, &[variable]).unwrap();
    let seven = session.bit_vector_literal("7", 65).unwrap();
    let body = session
        .construct(Operator::Equal, &[application, seven])
        .unwrap();
    let all = session.forall(scalar, body).unwrap();
    session.assert(all, None).unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    for default in [7, 9] {
        let mut interpretation = TotalInterpretation::default();
        interpretation.functions.insert(
            function,
            UfInterpretation {
                rows: vec![UfRow {
                    arguments: vec![word(65, 0)],
                    result: word(65, 7),
                }],
                default: word(65, default),
            },
        );
        let result = certify_quantified_interpretation(
            snapshot.clone(),
            &interpretation,
            &[],
            &CheckControl::new(&CheckLimits::default()),
        );
        if default == 7 {
            let model = result.unwrap();
            let table = model
                .presentation()
                .interpretations
                .iter()
                .find(|table| table.declaration == function)
                .unwrap();
            assert_eq!(model.bit_vector_value(table.default).unwrap(), word(65, 7));
        } else {
            assert!(matches!(result, Err(ProducerFailure::Invalid(_))));
        }
    }
}

#[test]
fn wide_mixed_function_model_checks_rows_and_default_symbolically() {
    let mut session = Session::try_with_config(SessionConfig {
        logic: Logic::UfBv,
        ..Default::default()
    })
    .unwrap();
    let scalar = session.bit_vector_sort(65).unwrap();
    let boolean = session.bool_sort();
    let function = session.declare("f", &[boolean, scalar], scalar).unwrap();
    let b = session.bound_variable(1, boolean).unwrap();
    let x = session.bound_variable(0, scalar).unwrap();
    let application = session.apply(function, &[b, x]).unwrap();
    let zero = session.bit_vector_literal("0", 65).unwrap();
    let seven = session.bit_vector_literal("7", 65).unwrap();
    let nine = session.bit_vector_literal("9", 65).unwrap();
    let at_zero = session.construct(Operator::Equal, &[x, zero]).unwrap();
    let condition = session.construct(Operator::And, &[b, at_zero]).unwrap();
    let expected = session
        .construct(Operator::Ite, &[condition, seven, nine])
        .unwrap();
    let body = session
        .construct(Operator::Equal, &[application, expected])
        .unwrap();
    let all_x = session.forall(scalar, body).unwrap();
    let all = session.forall(boolean, all_x).unwrap();
    session.assert(all, None).unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let mut interpretation = TotalInterpretation::default();
    interpretation.functions.insert(
        function,
        UfInterpretation {
            rows: vec![UfRow {
                arguments: vec![Value::Bool(true), word(65, 0)],
                result: word(65, 7),
            }],
            default: word(65, 9),
        },
    );
    let model = certify_quantified_interpretation(
        snapshot,
        &interpretation,
        &[],
        &CheckControl::new(&CheckLimits::default()),
    )
    .unwrap();
    let table = model
        .presentation()
        .interpretations
        .iter()
        .find(|table| table.declaration == function)
        .unwrap();
    assert_eq!(model.bit_vector_value(table.default).unwrap(), word(65, 9));
    assert_eq!(
        model.bit_vector_value(table.rows[0].1).unwrap(),
        word(65, 7)
    );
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
