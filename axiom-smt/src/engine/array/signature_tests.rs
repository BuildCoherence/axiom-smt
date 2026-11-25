use super::test_support::*;
use super::*;
use crate::term::Context;

fn minimal(
    change: impl FnOnce(&mut Context, Sort, Sort, Sort) -> (Sort, Sort),
) -> (Context, ArrayRoles) {
    let mut context = Context::new();
    let array = context.fresh_sort("A").unwrap();
    let index = context.fresh_sort("I").unwrap();
    let element = context.fresh_sort("E").unwrap();
    let (index, element) = change(&mut context, array, index, element);
    let roles = roles(&mut context, array, index, element);
    (context, roles)
}

fn admitted_twin() {
    let (context, roles) = minimal(|_, _, index, element| (index, element));
    assert!(check(&context, &[], &[roles]).is_ok());
}

#[test]
fn refuses_nested_array_index_with_admitted_twin() {
    let (context, roles) = minimal(|_, array, _, element| (array, element));
    assert_eq!(
        check(&context, &[], &[roles]),
        Err(ArrayRefusal::NestedArray {
            array: roles.array,
            nested: roles.array
        })
    );
    admitted_twin();
}

#[test]
fn refuses_nested_array_element_with_admitted_twin() {
    let (context, roles) = minimal(|_, array, index, _| (index, array));
    assert_eq!(
        check(&context, &[], &[roles]),
        Err(ArrayRefusal::NestedArray {
            array: roles.array,
            nested: roles.array
        })
    );
    admitted_twin();
}

fn interpreted_sorts(context: &mut Context) -> Vec<Sort> {
    let (string, reglan) = context.string_reglan_sorts().unwrap();
    let plan = context
        .plan_bit_vector_sort(std::num::NonZeroU32::new(1).unwrap())
        .unwrap();
    context.reserve_bit_vector_sort(plan).unwrap();
    let bitvector = context.commit_bit_vector_sort(plan);
    vec![context.bool_sort(), string, reglan, bitvector]
}

#[test]
fn refuses_interpreted_index_with_admitted_twin() {
    for position in 0..4 {
        let (context, roles) =
            minimal(|context, _, _, element| (interpreted_sorts(context)[position], element));
        assert_eq!(
            check(&context, &[], &[roles]),
            Err(ArrayRefusal::InterpretedSort {
                array: roles.array,
                sort: roles.index
            })
        );
        admitted_twin();
    }
}

#[test]
fn refuses_interpreted_element_with_admitted_twin() {
    for position in 0..4 {
        let (context, roles) =
            minimal(|context, _, index, _| (index, interpreted_sorts(context)[position]));
        assert_eq!(
            check(&context, &[], &[roles]),
            Err(ArrayRefusal::InterpretedSort {
                array: roles.array,
                sort: roles.element
            })
        );
        admitted_twin();
    }
}

#[test]
fn refuses_constant_array_role_with_admitted_twin() {
    let (mut context, mut roles) = minimal(|_, _, index, element| (index, element));
    let symbol = context
        .declare("const", &[roles.element], roles.array)
        .unwrap();
    roles.constant_array = Some(symbol);
    assert_eq!(
        check(&context, &[], &[roles]),
        Err(ArrayRefusal::ConstantArray { symbol })
    );
    admitted_twin();
}

#[test]
fn refuses_foreign_function_with_admitted_twin() {
    let mut context = Context::new();
    let sort = context.fresh_sort("I").unwrap();
    let symbol = context.declare("select", &[sort], sort).unwrap();
    assert_eq!(
        check(&context, &[], &[]),
        Err(ArrayRefusal::Function { symbol })
    );
    let mut twin = Context::new();
    let sort = twin.fresh_sort("I").unwrap();
    let value = constant(&mut twin, "select", sort);
    assert!(check(&twin, &[value], &[]).is_ok());
}

#[test]
fn refuses_select_signature_with_admitted_twin() {
    for variant in 0..3 {
        let mut context = Context::new();
        let array = context.fresh_sort("A").unwrap();
        let index = context.fresh_sort("I").unwrap();
        let element = context.fresh_sort("E").unwrap();
        let (arguments, result) = match variant {
            0 => (vec![array], element),
            1 => (vec![array, element], element),
            _ => (vec![array, index], index),
        };
        let roles = ArrayRoles {
            array,
            index,
            element,
            select: context.declare("read", &arguments, result).unwrap(),
            store: context
                .declare("store", &[array, index, element], array)
                .unwrap(),
            constant_array: None,
        };
        assert_eq!(
            check(&context, &[], &[roles]),
            Err(ArrayRefusal::Signature {
                array: roles.array,
                mismatch: SignatureMismatch::Select
            })
        );
        admitted_twin();
    }
}

#[test]
fn refuses_store_signature_with_admitted_twin() {
    for variant in 0..3 {
        let mut context = Context::new();
        let array = context.fresh_sort("A").unwrap();
        let index = context.fresh_sort("I").unwrap();
        let element = context.fresh_sort("E").unwrap();
        let (arguments, result) = match variant {
            0 => (vec![array, index], array),
            1 => (vec![array, element, index], array),
            _ => (vec![array, index, element], element),
        };
        let roles = ArrayRoles {
            array,
            index,
            element,
            select: context.declare("select", &[array, index], element).unwrap(),
            store: context.declare("write", &arguments, result).unwrap(),
            constant_array: None,
        };
        assert_eq!(
            check(&context, &[], &[roles]),
            Err(ArrayRefusal::Signature {
                array: roles.array,
                mismatch: SignatureMismatch::Store
            })
        );
        admitted_twin();
    }
}

#[test]
fn refuses_shared_role_symbol_with_admitted_twin() {
    let (context, mut roles) = minimal(|_, _, index, element| (index, element));
    roles.store = roles.select;
    assert_eq!(
        check(&context, &[], &[roles]),
        Err(ArrayRefusal::Signature {
            array: roles.array,
            mismatch: SignatureMismatch::SharedSymbol
        })
    );
    admitted_twin();
}

#[test]
fn refuses_duplicate_array_role_with_admitted_twin() {
    let (context, roles) = minimal(|_, _, index, element| (index, element));
    assert_eq!(
        check(&context, &[], &[roles, roles]),
        Err(ArrayRefusal::Signature {
            array: roles.array,
            mismatch: SignatureMismatch::DuplicateArraySort
        })
    );
    admitted_twin();
}

#[test]
fn refuses_interpreted_array_role_with_admitted_twin() {
    let (context, mut roles) = minimal(|_, _, index, element| (index, element));
    roles.array = context.bool_sort();
    assert_eq!(
        check(&context, &[], &[roles]),
        Err(ArrayRefusal::Signature {
            array: roles.array,
            mismatch: SignatureMismatch::ArraySort
        })
    );
    admitted_twin();
}

#[test]
fn invalid_handles_are_typed_and_context_is_unchanged() {
    let f = Fixture::new();
    let other = Fixture::new();
    let stats = f.context.storage_stats();
    assert_eq!(
        check(&f.context, &[other.a], &[f.roles]),
        Err(ArrayRefusal::InvalidHandle(TermError::ForeignContext))
    );
    assert_eq!(
        check(&f.context, &[], &[other.roles]),
        Err(ArrayRefusal::InvalidHandle(TermError::ForeignContext))
    );
    assert_eq!(f.context.storage_stats(), stats);
}

fn nested_roles(nested_index: bool, nested_element: bool) -> (Context, [ArrayRoles; 2]) {
    let mut context = Context::new();
    let base = context.fresh_sort("U").unwrap();
    let inner = context.fresh_sort("Inner").unwrap();
    let outer = context.fresh_sort("Outer").unwrap();
    let inner_roles = roles(&mut context, inner, base, base);
    let outer_roles = roles(
        &mut context,
        outer,
        if nested_index { inner } else { base },
        if nested_element { inner } else { base },
    );
    (context, [inner_roles, outer_roles])
}

#[test]
fn refuses_different_array_as_index_with_admitted_twin() {
    let (context, table) = nested_roles(true, false);
    assert_eq!(
        check(&context, &[], &table),
        Err(ArrayRefusal::NestedArray {
            array: table[1].array,
            nested: table[0].array
        }),
    );
    let (context, table) = nested_roles(false, false);
    assert!(check(&context, &[], &table).is_ok());
}

#[test]
fn refuses_different_array_as_element_with_admitted_twin() {
    let (context, table) = nested_roles(false, true);
    assert_eq!(
        check(&context, &[], &table),
        Err(ArrayRefusal::NestedArray {
            array: table[1].array,
            nested: table[0].array
        }),
    );
    let (context, table) = nested_roles(false, false);
    assert!(check(&context, &[], &table).is_ok());
}

#[test]
fn live_admission_ignores_retired_array_operators_and_foreign_functions() {
    let (mut context, retired) = minimal(|_, _, index, element| (index, element));
    let old_function = context
        .declare("retired", &[retired.index], retired.element)
        .unwrap();
    let array = context.fresh_sort("Current").unwrap();
    let current = roles(&mut context, array, retired.index, retired.element);
    let live = [current.select, current.store];
    let control = crate::check_control::CheckControl::new(&crate::query::CheckLimits::default());
    let stats = context.storage_stats();
    assert!(super::admit::admit_live(
        &context,
        &[],
        &[],
        &[current],
        &live,
        &ArrayBudget::default(),
        &control,
    )
    .is_ok());
    assert_eq!(context.storage_stats(), stats);
    assert_eq!(
        check(&context, &[], &[current]),
        Err(ArrayRefusal::Function {
            symbol: retired.select,
        })
    );
    assert_eq!(
        super::admit::admit_live(
            &context,
            &[],
            &[],
            &[current],
            &[current.select, current.store, old_function],
            &ArrayBudget::default(),
            &control,
        ),
        Err(ArrayRefusal::Function {
            symbol: old_function,
        })
    );
}

#[test]
fn live_admission_requires_both_live_array_operators() {
    let (context, roles) = minimal(|_, _, index, element| (index, element));
    let control = crate::check_control::CheckControl::new(&crate::query::CheckLimits::default());
    for (live, mismatch) in [
        (vec![roles.store], SignatureMismatch::Select),
        (vec![roles.select], SignatureMismatch::Store),
    ] {
        assert_eq!(
            super::admit::admit_live(
                &context,
                &[],
                &[],
                &[roles],
                &live,
                &ArrayBudget::default(),
                &control,
            ),
            Err(ArrayRefusal::Signature {
                array: roles.array,
                mismatch,
            })
        );
    }
}
