use super::*;
use crate::query::{Logic, SessionConfig};

fn session(logic: Logic) -> Session {
    Session::try_with_config(SessionConfig {
        logic,
        ..Default::default()
    })
    .unwrap()
}

fn captured_claim(snapshot: &QuerySnapshot, term: Term) -> ClaimNode {
    let view = snapshot.term(term).unwrap();
    ClaimNode::Ground {
        operator: view.operator,
        sort: view.sort,
        arguments: view
            .arguments
            .iter()
            .map(|&argument| captured_claim(snapshot, argument))
            .collect(),
    }
}

#[test]
fn ground_capture_preserves_every_native_bv_logic_family() {
    for (source_logic, ground_logic) in [
        (Logic::Bv, Logic::QfBv),
        (Logic::QfBv, Logic::QfBv),
        (Logic::UfBv, Logic::QfUfBv),
        (Logic::QfUfBv, Logic::QfUfBv),
        (Logic::Abv, Logic::QfAbv),
        (Logic::QfAbv, Logic::QfAbv),
        (Logic::Aufbv, Logic::QfAufbv),
        (Logic::QfAufbv, Logic::QfAufbv),
    ] {
        let mut source = session(source_logic);
        let snapshot = source.prepare_query(&[], CheckLimits::default()).unwrap();
        let fresh = FreshRegistry::default();
        let ground = Ground::new(&snapshot, &fresh);
        assert_eq!(ground.session.config().logic, ground_logic);
    }
}

#[test]
fn ground_capture_keeps_uf_signatures_and_distinct_declarations() {
    let mut source = session(Logic::UfBv);
    let small = source.bit_vector_sort(3).unwrap();
    let wide = source.bit_vector_sort(5).unwrap();
    let boolean = source.bool_sort();
    let first = source.declare("f", &[small, boolean], wide).unwrap();
    let second = source.declare("g", &[small, boolean], wide).unwrap();
    let snapshot = source.prepare_query(&[], CheckLimits::default()).unwrap();
    let fresh = FreshRegistry::default();
    let mut ground = Ground::new(&snapshot, &fresh);
    assert_eq!(ground.session.config().logic, Logic::QfUfBv);
    let mapped_first = ground.declaration(first).unwrap();
    let mapped_second = ground.declaration(second).unwrap();
    assert_ne!(mapped_first, mapped_second);
    assert_eq!(ground.declaration(first).unwrap(), mapped_first);
    let signature = ground.session.declaration(mapped_first).unwrap();
    assert_eq!(signature.arguments.len(), 2);
    assert_eq!(
        ground
            .session
            .bit_vector_width(signature.arguments[0])
            .unwrap(),
        Some(3)
    );
    assert_eq!(signature.arguments[1], ground.session.bool_sort());
    assert_eq!(
        ground.session.bit_vector_width(signature.result).unwrap(),
        Some(5)
    );
}

#[test]
fn ground_capture_rebuilds_select_store_roles_and_terms() {
    let mut source = session(Logic::Aufbv);
    let index = source.bit_vector_sort(3).unwrap();
    let element = source.bit_vector_sort(5).unwrap();
    let array = source.intern_array_sort(index, element).unwrap();
    let roles = source.array_roles().next().unwrap();
    let a = source.declare("a", &[], array).unwrap();
    let i = source.declare("i", &[], index).unwrap();
    let e = source.declare("e", &[], element).unwrap();
    let a_term = source.apply(a, &[]).unwrap();
    let i_term = source.apply(i, &[]).unwrap();
    let e_term = source.apply(e, &[]).unwrap();
    let stored = source
        .apply(roles.store, &[a_term, i_term, e_term])
        .unwrap();
    let selected = source.apply(roles.select, &[stored, i_term]).unwrap();
    let equal = source
        .construct(Operator::Equal, &[selected, e_term])
        .unwrap();
    source.assert(equal, None).unwrap();
    let snapshot = source.prepare_query(&[], CheckLimits::default()).unwrap();
    let fresh = FreshRegistry::default();
    let mut ground = Ground::new(&snapshot, &fresh);
    assert_eq!(ground.session.config().logic, Logic::QfAufbv);
    let mapped_select = ground.declaration(roles.select).unwrap();
    let mapped_store = ground.declaration(roles.store).unwrap();
    let mapped_array = ground.sort(array).unwrap();
    let mapped_roles = ground.session.array_roles().next().unwrap();
    assert_eq!(mapped_roles.array, mapped_array);
    assert_eq!(mapped_roles.select, mapped_select);
    assert_eq!(mapped_roles.store, mapped_store);
    assert_eq!(ground.session.array_roles().count(), 1);
    let budget = InstanceBudget::default();
    let control = CheckControl::new(&CheckLimits::default());
    let mapped = ground
        .term(
            &captured_claim(&snapshot, equal),
            &mut Meter::new(&budget, &control),
        )
        .unwrap();
    let equality = ground.session.term(mapped).unwrap();
    assert_eq!(equality.operator, Operator::Equal);
    let select = ground
        .session
        .term(equality.arguments().next().unwrap())
        .unwrap();
    assert_eq!(select.operator, Operator::Apply(mapped_select));
    let store = ground
        .session
        .term(select.arguments().next().unwrap())
        .unwrap();
    assert_eq!(store.operator, Operator::Apply(mapped_store));
    assert_eq!(store.sort, mapped_array);
    let captured = ground
        .session
        .prepare_query(&[], CheckLimits::default())
        .unwrap();
    let frozen = &captured.captured_arrays()[0];
    assert_eq!(frozen.roles, mapped_roles);
    assert_eq!(frozen.index, snapshot.captured_arrays()[0].index);
    assert_eq!(frozen.element, snapshot.captured_arrays()[0].element);
}

#[test]
fn ground_capture_rebuilds_unused_boolean_array_roles_from_frozen_descriptors() {
    let mut source = session(Logic::Aufbv);
    let boolean = source.bool_sort();
    let element = source.bit_vector_sort(7).unwrap();
    let array = source.intern_array_sort(boolean, element).unwrap();
    let snapshot = source.prepare_query(&[], CheckLimits::default()).unwrap();
    let fresh = FreshRegistry::default();
    let mut ground = Ground::new(&snapshot, &fresh);
    let mapped = ground.sort(array).unwrap();
    let roles = ground.session.array_roles().next().unwrap();
    assert_eq!(roles.array, mapped);
    assert_eq!(roles.index, ground.session.bool_sort());
    assert_eq!(
        ground.session.bit_vector_width(roles.element).unwrap(),
        Some(7)
    );
    assert_eq!(ground.sort(array).unwrap(), mapped);
    assert_eq!(ground.session.array_roles().count(), 1);
}

#[test]
fn ground_capture_rejects_foreign_and_retired_array_identities() {
    let mut source = session(Logic::Aufbv);
    let index = source.bit_vector_sort(3).unwrap();
    source.push(1).unwrap();
    let old_array = source.intern_array_sort(index, index).unwrap();
    let old_roles = source.array_roles().next().unwrap();
    let old_snapshot = source.prepare_query(&[], CheckLimits::default()).unwrap();
    source.pop(1).unwrap();
    let new_array = source.intern_array_sort(index, index).unwrap();
    assert_ne!(new_array, old_array);
    let snapshot = source.prepare_query(&[], CheckLimits::default()).unwrap();
    let fresh = FreshRegistry::default();
    let mut frozen = Ground::new(&old_snapshot, &fresh);
    assert!(frozen.sort(old_array).is_ok());
    assert!(frozen.declaration(old_roles.select).is_ok());
    let mut ground = Ground::new(&snapshot, &fresh);
    assert!(ground.sort(new_array).is_ok());
    assert!(ground.sort(old_array).is_err());
    assert!(ground.declaration(old_roles.select).is_err());
    assert!(ground.declaration(old_roles.store).is_err());
    let mut foreign = session(Logic::Aufbv);
    let foreign_index = foreign.bit_vector_sort(3).unwrap();
    let foreign_array = foreign
        .intern_array_sort(foreign_index, foreign_index)
        .unwrap();
    let foreign_roles = foreign.array_roles().next().unwrap();
    assert!(ground.sort(foreign_array).is_err());
    assert!(ground.declaration(foreign_roles.select).is_err());
    assert!(ground.declaration(foreign_roles.store).is_err());
}

#[test]
fn ground_capture_rejects_non_scalar_or_mismatched_array_descriptors() {
    let mut source = session(Logic::Aufbv);
    let index = source.bit_vector_sort(3).unwrap();
    let array = source.intern_array_sort(index, index).unwrap();
    let snapshot = source.prepare_query(&[], CheckLimits::default()).unwrap();
    let fresh = FreshRegistry::default();
    let mut ground = Ground::new(&snapshot, &fresh);
    assert!(ground.scalar_sort(index, &SortDescriptor::Boolean).is_err());
    assert!(ground
        .scalar_sort(
            array,
            &SortDescriptor::BitVector(std::num::NonZeroU32::new(3).unwrap())
        )
        .is_err());
    assert!(ground
        .scalar_sort(index, &SortDescriptor::Uninterpreted("S".into()))
        .is_err());
}

#[test]
fn ground_capture_refuses_nested_or_uninterpreted_array_components() {
    let mut source = session(Logic::Aufbv);
    let index = source.bit_vector_sort(3).unwrap();
    let uninterpreted = source.declare_sort("S").unwrap();
    let scalar_array = source.intern_array_sort(index, index).unwrap();
    let nested = source.intern_array_sort(index, scalar_array).unwrap();
    let non_scalar = source.intern_array_sort(uninterpreted, index).unwrap();
    let snapshot = source.prepare_query(&[], CheckLimits::default()).unwrap();
    let fresh = FreshRegistry::default();
    let mut ground = Ground::new(&snapshot, &fresh);
    assert!(ground.sort(nested).is_err());
    assert!(ground.sort(non_scalar).is_err());
    assert!(ground.sort(scalar_array).is_ok());
}
