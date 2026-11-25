use super::*;
use crate::term::SortDescriptor;

fn mixed_session(logic: Logic) -> Session {
    Session::try_with_config(SessionConfig {
        logic,
        ..Default::default()
    })
    .unwrap()
}

#[test]
fn mixed_quantified_checks_publish_checked_answers_across_scopes() {
    for logic in [Logic::UfBv, Logic::Aufbv] {
        let mut session = mixed_session(logic);
        let sort = session.bit_vector_sort(3).unwrap();
        let function = session.declare("f", &[sort], sort).unwrap();
        let bound = session.bound_variable(0, sort).unwrap();
        let applied = session.apply(function, &[bound]).unwrap();
        let equality = session
            .construct(Operator::Equal, &[applied, applied])
            .unwrap();
        let quantified = session.forall(sort, equality).unwrap();
        session.push(1).unwrap();
        session.assert(quantified, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        assert!(snapshot.is_quantified());
        assert_eq!(snapshot.original_view().unwrap().assertions().len(), 1);
        for _ in 0..2 {
            assert_eq!(
                session.check(&[], CheckLimits::default()).unwrap(),
                CheckStatus::Sat
            );
            assert!(session.current_model_handle().is_some());
        }
        session.pop(1).unwrap();
        assert!(!session
            .prepare_query(&[], CheckLimits::default())
            .unwrap()
            .is_quantified());
        assert_eq!(
            session.check(&[], CheckLimits::default()).unwrap(),
            CheckStatus::Sat
        );
        let falsity = session.bool_const(false).unwrap();
        session.assert(falsity, None).unwrap();
        assert_eq!(
            session.check(&[], CheckLimits::default()).unwrap(),
            CheckStatus::Unsat
        );
        session.reset_assertions().unwrap();
        assert_eq!(
            session.check(&[], CheckLimits::default()).unwrap(),
            CheckStatus::Sat
        );
    }
}

#[test]
fn mixed_quantified_array_roles_survive_capture_and_scope_changes() {
    let mut session = mixed_session(Logic::Aufbv);
    let index = session.bit_vector_sort(3).unwrap();
    let element = session.bit_vector_sort(5).unwrap();
    session.push(1).unwrap();
    let array = session.intern_array_sort(index, element).unwrap();
    let roles = session.array_roles().next().unwrap();
    let a = session.declare("a", &[], array).unwrap();
    let a = session.apply(a, &[]).unwrap();
    let bound = session.bound_variable(0, index).unwrap();
    let selected = session.apply(roles.select, &[a, bound]).unwrap();
    let equality = session
        .construct(Operator::Equal, &[selected, selected])
        .unwrap();
    let quantified = session.forall(index, equality).unwrap();
    session.assert(quantified, None).unwrap();
    let mut snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    assert!(snapshot.is_quantified());
    let frozen = snapshot.captured_arrays().to_vec();
    assert_eq!(frozen.len(), 1);
    assert_eq!(frozen[0].roles, roles);
    assert_eq!(
        frozen[0].index,
        session.context.sort_descriptor(index).unwrap().clone()
    );
    assert_eq!(
        frozen[0].element,
        session.context.sort_descriptor(element).unwrap().clone()
    );
    assert_eq!(snapshot.sort_descriptor(index), Some(&frozen[0].index));
    let identity = snapshot.capture_identity();
    snapshot.extend_bit_vector_literal(index, "1").unwrap();
    assert!(identity.same_capture(&snapshot));
    assert_eq!(snapshot.clone().captured_arrays(), frozen.as_slice());
    session.pop(1).unwrap();
    let new_array = session.intern_array_sort(index, element).unwrap();
    assert_ne!(new_array, array);
    assert_eq!(session.captured_arrays(&snapshot), frozen);
    let current = session.prepare_query(&[], CheckLimits::default()).unwrap();
    assert_eq!(current.captured_arrays().len(), 1);
    assert_eq!(current.captured_arrays()[0].roles.array, new_array);
    session.reset().unwrap();
    assert_eq!(snapshot.captured_arrays()[0].roles, roles);
}

#[test]
fn mixed_quantified_capture_keeps_unused_array_sort_descriptors() {
    let mut session = mixed_session(Logic::Aufbv);
    let element = session.bit_vector_sort(7).unwrap();
    let array = session
        .intern_array_sort(session.bool_sort(), element)
        .unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    assert_eq!(snapshot.captured_arrays().len(), 1);
    let captured = &snapshot.captured_arrays()[0];
    assert_eq!(captured.roles.array, array);
    assert_eq!(captured.index, SortDescriptor::Boolean);
    assert_eq!(snapshot.sort_descriptor(element), Some(&captured.element));
}

#[test]
fn mixed_quantified_array_binders_remain_refused() {
    let mut session = mixed_session(Logic::Aufbv);
    let index = session.bit_vector_sort(3).unwrap();
    let array = session.intern_array_sort(index, index).unwrap();
    let truth = session.bool_const(true).unwrap();
    assert_eq!(
        session.forall(array, truth),
        Err(SessionError::Term(TermError::InvalidBitVector))
    );
    assert_eq!(
        session.exists(array, truth),
        Err(SessionError::Term(TermError::InvalidBitVector))
    );
    assert_eq!(
        session.bound_variable(0, array),
        Err(SessionError::Term(TermError::InvalidBitVector))
    );
}
