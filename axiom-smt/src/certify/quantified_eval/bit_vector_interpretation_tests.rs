use super::*;
use crate::certify::bv_eval::uf::UfRow;
use crate::query::{CheckLimits, Logic, SessionConfig};
use crate::session::Session;
use crate::term::Term;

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

fn judge(session: &mut Session, interpretation: &Interpretation) -> Result<Evaluation, Failure> {
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    evaluate_interpretation(
        &snapshot,
        interpretation,
        &CheckControl::new(&CheckLimits::default()),
        100_000,
        &[],
    )
}

fn array(session: &mut Session, width: u32, name: &str) -> (Sort, Declaration, Term) {
    let scalar = session.bit_vector_sort(width).unwrap();
    let sort = session.intern_array_sort(scalar, scalar).unwrap();
    let declaration = session.declare(name, &[], sort).unwrap();
    (
        scalar,
        declaration,
        session.apply(declaration, &[]).unwrap(),
    )
}

fn total_array(width: u32, default: u64, rows: &[(u64, u64)]) -> ArrayValue {
    ArrayValue {
        default: word(width, default),
        rows: rows
            .iter()
            .map(|&(at, value)| (word(width, at), word(width, value)))
            .collect(),
    }
}

#[test]
fn store_of_the_selected_value_is_extensionally_unchanged() {
    let mut session = session();
    let (scalar, declaration, a) = array(&mut session, 2, "a");
    let roles = session.array_roles().next().unwrap();
    let x = session.bound_variable(0, scalar).unwrap();
    let selected = session.apply(roles.select, &[a, x]).unwrap();
    let stored = session.apply(roles.store, &[a, x, selected]).unwrap();
    let equal = session.construct(Operator::Equal, &[a, stored]).unwrap();
    let different = session.construct(Operator::Not, &[equal]).unwrap();
    let some = session.exists(scalar, different).unwrap();
    session.assert(some, None).unwrap();
    let mut interpretation = Interpretation::default();
    interpretation
        .arrays
        .insert(declaration, total_array(2, 1, &[(2, 3)]));
    assert_eq!(
        judge(&mut session, &interpretation).unwrap().roots,
        vec![false]
    );
}

#[test]
fn array_equality_compares_total_values_even_when_defaults_differ() {
    let mut session = session();
    let (scalar, a_decl, a) = array(&mut session, 1, "a");
    let (_, b_decl, b) = array(&mut session, 1, "b");
    let roles = session.array_roles().next().unwrap();
    let one = session.bit_vector_literal("1", 1).unwrap();
    for digit in ["0", "1"] {
        let index = session.bit_vector_literal(digit, 1).unwrap();
        let read = session.apply(roles.select, &[b, index]).unwrap();
        let equal = session.construct(Operator::Equal, &[read, one]).unwrap();
        session.assert(equal, None).unwrap();
    }
    let x = session.bound_variable(0, scalar).unwrap();
    let read = session.apply(roles.select, &[a, x]).unwrap();
    let equal = session.construct(Operator::Equal, &[read, one]).unwrap();
    let all = session.forall(scalar, equal).unwrap();
    session.assert(all, None).unwrap();
    let equal = session.construct(Operator::Equal, &[a, b]).unwrap();
    let different = session.construct(Operator::Not, &[equal]).unwrap();
    session.assert(different, None).unwrap();
    let mut interpretation = Interpretation::default();
    interpretation
        .arrays
        .insert(a_decl, total_array(1, 0, &[(0, 1), (1, 1)]));
    interpretation.arrays.insert(b_decl, total_array(1, 1, &[]));
    assert_eq!(
        judge(&mut session, &interpretation).unwrap().roots,
        vec![true, true, true, false]
    );
}

#[test]
fn array_ite_and_distinct_preserve_array_values() {
    let mut session = session();
    let (_, a_decl, a) = array(&mut session, 1, "a");
    let (_, b_decl, b) = array(&mut session, 1, "b");
    let condition = session.bool_const(false).unwrap();
    let choice = session
        .construct(Operator::Ite, &[condition, a, b])
        .unwrap();
    let different = session.construct(Operator::Distinct, &[choice, b]).unwrap();
    session.assert(different, None).unwrap();
    let different = session.construct(Operator::Distinct, &[a, b]).unwrap();
    session.assert(different, None).unwrap();
    let mut interpretation = Interpretation::default();
    interpretation.arrays.insert(a_decl, total_array(1, 0, &[]));
    interpretation.arrays.insert(b_decl, total_array(1, 1, &[]));
    assert_eq!(
        judge(&mut session, &interpretation).unwrap().roots,
        vec![false, true]
    );
}

#[test]
fn original_judge_rejects_a_model_that_only_matches_observed_array_reads() {
    let mut session = session();
    let (scalar, declaration, a) = array(&mut session, 4, "a");
    let roles = session.array_roles().next().unwrap();
    let x = session.bound_variable(0, scalar).unwrap();
    let read = session.apply(roles.select, &[a, x]).unwrap();
    let equal = session.construct(Operator::Equal, &[read, x]).unwrap();
    let all = session.forall(scalar, equal).unwrap();
    session.assert(all, None).unwrap();
    let five = session.bit_vector_literal("5", 4).unwrap();
    let six = session.bit_vector_literal("6", 4).unwrap();
    let read = session.apply(roles.select, &[a, five]).unwrap();
    let equal = session.construct(Operator::Equal, &[read, six]).unwrap();
    session.assert(equal, None).unwrap();
    let mut interpretation = Interpretation::default();
    interpretation
        .arrays
        .insert(declaration, total_array(4, 0, &[(5, 6)]));
    assert_eq!(
        judge(&mut session, &interpretation).unwrap().roots,
        vec![false, true]
    );
    interpretation.arrays.clear();
    assert!(judge(&mut session, &interpretation).is_err());
    interpretation
        .arrays
        .insert(declaration, total_array(3, 0, &[]));
    assert!(judge(&mut session, &interpretation).is_err());
}

#[test]
fn original_judge_rejects_a_model_that_only_matches_observed_function_rows() {
    let mut session = session();
    let scalar = session.bit_vector_sort(3).unwrap();
    let f = session.declare("f", &[scalar], scalar).unwrap();
    let x = session.bound_variable(0, scalar).unwrap();
    let one = session.bit_vector_literal("1", 3).unwrap();
    let sum = session
        .bit_vector_apply(crate::term::BitVectorOperator::Add, &[x, one])
        .unwrap();
    let fx = session.apply(f, &[x]).unwrap();
    let equal = session.construct(Operator::Equal, &[fx, sum]).unwrap();
    let all = session.forall(scalar, equal).unwrap();
    session.assert(all, None).unwrap();
    let three = session.bit_vector_literal("3", 3).unwrap();
    let zero = session.bit_vector_literal("0", 3).unwrap();
    let applied = session.apply(f, &[three]).unwrap();
    let equal = session
        .construct(Operator::Equal, &[applied, zero])
        .unwrap();
    session.assert(equal, None).unwrap();
    let mut interpretation = Interpretation::default();
    interpretation.functions.insert(
        f,
        UfInterpretation {
            rows: vec![UfRow {
                arguments: vec![word(3, 3)],
                result: word(3, 0),
            }],
            default: word(3, 1),
        },
    );
    assert_eq!(
        judge(&mut session, &interpretation).unwrap().roots,
        vec![false, true]
    );
    interpretation.functions.clear();
    assert!(judge(&mut session, &interpretation).is_err());
}

#[test]
fn a_quantifier_atom_under_equality_uses_the_original_function() {
    let mut session = session();
    let scalar = session.bit_vector_sort(2).unwrap();
    let f = session.declare("f", &[scalar], scalar).unwrap();
    let p = session.declare("p", &[], session.bool_sort()).unwrap();
    let p_term = session.apply(p, &[]).unwrap();
    let x = session.bound_variable(0, scalar).unwrap();
    let fx = session.apply(f, &[x]).unwrap();
    let zero = session.bit_vector_literal("0", 2).unwrap();
    let one = session.bit_vector_literal("1", 2).unwrap();
    let equal = session.construct(Operator::Equal, &[fx, zero]).unwrap();
    let all = session.forall(scalar, equal).unwrap();
    let equal = session.construct(Operator::Equal, &[p_term, all]).unwrap();
    session.assert(equal, None).unwrap();
    let f_one = session.apply(f, &[one]).unwrap();
    let equal = session.construct(Operator::Equal, &[f_one, one]).unwrap();
    session.assert(equal, None).unwrap();
    let mut interpretation = Interpretation::default();
    interpretation.constants.insert(p, Value::Bool(false));
    interpretation.functions.insert(
        f,
        UfInterpretation {
            rows: vec![UfRow {
                arguments: vec![word(2, 1)],
                result: word(2, 1),
            }],
            default: word(2, 0),
        },
    );
    assert_eq!(
        judge(&mut session, &interpretation).unwrap().roots,
        vec![true, true]
    );
}

#[test]
fn original_judge_refuses_array_arguments_to_uninterpreted_functions() {
    let mut session = session();
    let (scalar, declaration, a) = array(&mut session, 2, "a");
    let array_sort = session.term_sort(a).unwrap();
    let f = session.declare("f", &[array_sort], scalar).unwrap();
    let applied = session.apply(f, &[a]).unwrap();
    let equal = session
        .construct(Operator::Equal, &[applied, applied])
        .unwrap();
    session.assert(equal, None).unwrap();
    let mut interpretation = Interpretation::default();
    interpretation
        .arrays
        .insert(declaration, total_array(2, 0, &[]));
    interpretation.functions.insert(
        f,
        UfInterpretation {
            rows: vec![],
            default: word(2, 0),
        },
    );
    assert!(matches!(
        judge(&mut session, &interpretation),
        Err(Failure::Unsupported)
    ));
}

#[test]
fn array_values_without_frozen_roles_cannot_reach_scalar_operations() {
    let mut session = session();
    let scalar = session.bit_vector_sort(2).unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let interpretation = Interpretation::default();
    let control = CheckControl::new(&CheckLimits::default());
    let evaluator = Evaluator {
        snapshot: &snapshot,
        interpretation: &interpretation,
        control: &control,
        environment: Vec::new(),
        assignments: 0,
        nodes: 0,
        budget: 100_000,
        witnesses: &[],
    };
    let array = EvaluatedValue::Array(scalar, total_array(2, 0, &[]));
    assert!(matches!(
        evaluator.operation(
            Operator::Equal,
            snapshot.bool_sort(),
            vec![array.clone(), array.clone()]
        ),
        Err(Failure::Unsupported)
    ));
    assert!(matches!(
        evaluator.operation(Operator::Not, snapshot.bool_sort(), vec![array]),
        Err(Failure::Unsupported)
    ));
}
