use super::test_support::*;
use super::*;

#[test]
fn admits_array_constants() {
    let f = Fixture::new();
    assert_eq!(
        contents(f.check(&[f.a])),
        f.expected(&[f.a], &[], &[], &[], &[], 0)
    );
}

#[test]
fn admits_select() {
    let mut f = Fixture::new();
    let term = f.select(f.a, f.i);
    assert_eq!(
        contents(f.check(&[term])),
        f.expected(
            &[f.a],
            &[SelectApplication {
                term,
                array: f.a,
                index: f.i
            }],
            &[],
            &[],
            &[f.i],
            0
        )
    );
}

#[test]
fn admits_store() {
    let mut f = Fixture::new();
    let term = f.store(f.a, f.i);
    assert_eq!(
        contents(f.check(&[term])),
        f.expected(
            &[f.a, term],
            &[],
            &[StoreApplication {
                term,
                array: f.a,
                index: f.i,
                element: f.e
            }],
            &[],
            &[f.i],
            1
        )
    );
}

#[test]
fn admits_array_equality_and_ignores_element_equality() {
    let mut f = Fixture::new();
    let equal = f.context.equal(f.a, f.b).unwrap();
    let element = f.context.equal(f.e, f.e).unwrap();
    assert_eq!(
        contents(f.check(&[equal, element])),
        f.expected(
            &[f.a, f.b],
            &[],
            &[],
            &[ArrayPair {
                left: f.a,
                right: f.b
            }],
            &[],
            1
        )
    );
}

#[test]
fn admits_array_distinct() {
    let mut f = Fixture::new();
    let term = f.context.distinct(&[f.a, f.b]).unwrap();
    assert_eq!(
        contents(f.check(&[term])),
        f.expected(
            &[f.a, f.b],
            &[],
            &[],
            &[ArrayPair {
                left: f.a,
                right: f.b
            }],
            &[],
            1
        )
    );
}

#[test]
fn admits_array_ite_without_inventing_branch_pairs() {
    let mut f = Fixture::new();
    let term = f.context.ite(f.condition, f.a, f.b).unwrap();
    assert_eq!(
        contents(f.check(&[term])),
        f.expected(&[f.a, f.b, term], &[], &[], &[], &[], 0)
    );
}

#[test]
fn assertion_chain_collects_only_adjacent_equalities() {
    let mut f = Fixture::new();
    let ab = f.context.equal(f.a, f.b).unwrap();
    let bc = f.context.equal(f.b, f.c).unwrap();
    let chain = f.context.and(&[ab, bc]).unwrap();
    assert_eq!(
        contents(f.check(&[chain])),
        f.expected(
            &[f.a, f.b, f.c],
            &[],
            &[],
            &[
                ArrayPair {
                    left: f.a,
                    right: f.b
                },
                ArrayPair {
                    left: f.b,
                    right: f.c
                }
            ],
            &[],
            2
        )
    );
}

#[test]
fn distinct_four_arrays_collects_all_six_pairs() {
    let mut f = Fixture::new();
    let distinct = f.context.distinct(&[f.a, f.b, f.c, f.d]).unwrap();
    assert_eq!(
        contents(f.check(&[distinct])),
        f.expected(
            &[f.a, f.b, f.c, f.d],
            &[],
            &[],
            &[
                ArrayPair {
                    left: f.a,
                    right: f.b
                },
                ArrayPair {
                    left: f.a,
                    right: f.c
                },
                ArrayPair {
                    left: f.a,
                    right: f.d
                },
                ArrayPair {
                    left: f.b,
                    right: f.c
                },
                ArrayPair {
                    left: f.b,
                    right: f.d
                },
                ArrayPair {
                    left: f.c,
                    right: f.d
                },
            ],
            &[],
            6
        )
    );
}

#[test]
fn shared_store_is_collected_once() {
    let mut f = Fixture::new();
    let store = f.store(f.a, f.i);
    let read = f.select(store, f.j);
    let equal = f.context.equal(read, read).unwrap();
    let shape = f.check(&[equal, equal]);
    assert_eq!(shape.nodes, 7);
    assert_eq!(
        contents(shape),
        f.expected(
            &[f.a, store],
            &[SelectApplication {
                term: read,
                array: store,
                index: f.j
            }],
            &[StoreApplication {
                term: store,
                array: f.a,
                index: f.i,
                element: f.e
            }],
            &[],
            &[f.i, f.j],
            2
        )
    );
}

#[test]
fn ten_nested_stores_collect_ten_stores_and_indices() {
    let mut f = Fixture::new();
    let mut term = f.a;
    let mut terms = vec![f.a];
    let mut stores = Vec::new();
    let mut indices = Vec::new();
    for number in 0..10 {
        let index = constant(&mut f.context, &format!("i{number}"), f.roles.index);
        let array = term;
        term = f.store(array, index);
        terms.push(term);
        stores.push(StoreApplication {
            term,
            array,
            index,
            element: f.e,
        });
        indices.push(index);
    }
    assert_eq!(
        contents(f.check(&[term])),
        f.expected(&terms, &[], &stores, &[], &indices, 100)
    );
}

#[test]
fn array_ite_under_store_collects_both_branches() {
    let mut f = Fixture::new();
    let ite = f.context.ite(f.condition, f.a, f.b).unwrap();
    let store = f.store(ite, f.i);
    assert_eq!(
        contents(f.check(&[store])),
        f.expected(
            &[f.a, f.b, ite, store],
            &[],
            &[StoreApplication {
                term: store,
                array: ite,
                index: f.i,
                element: f.e
            }],
            &[],
            &[f.i],
            1
        )
    );
}

#[test]
fn select_as_index_is_itself_collected() {
    let mut context = crate::term::Context::new();
    let array = context.fresh_sort("A").unwrap();
    let index = context.fresh_sort("I").unwrap();
    let roles = roles(&mut context, array, index, index);
    let a = constant(&mut context, "a", array);
    let i = constant(&mut context, "i", index);
    let inner = context.apply(roles.select, &[a, i]).unwrap();
    let outer = context.apply(roles.select, &[a, inner]).unwrap();
    let shape = check(&context, &[outer], &[roles]).unwrap();
    assert_eq!(
        shape.arrays,
        vec![ArrayShape {
            roles,
            terms: vec![a],
            selects: vec![
                SelectApplication {
                    term: inner,
                    array: a,
                    index: i
                },
                SelectApplication {
                    term: outer,
                    array: a,
                    index: inner
                }
            ],
            stores: vec![],
            pairs: vec![]
        }]
    );
    assert_eq!(
        shape.indices,
        vec![IndexSet {
            sort: index,
            terms: vec![i, inner],
            witnesses: 0
        }]
    );
    assert_eq!(shape.instances, 0);
}

#[test]
fn different_index_sorts_keep_separate_sets() {
    let mut f = Fixture::new();
    let array = f.context.fresh_sort("B").unwrap();
    let index = f.context.fresh_sort("J").unwrap();
    let element = f.context.fresh_sort("F").unwrap();
    let second = roles(&mut f.context, array, index, element);
    let b = constant(&mut f.context, "b2", array);
    let j = constant(&mut f.context, "j2", index);
    let e = constant(&mut f.context, "e2", element);
    let store = f.store(f.a, f.i);
    let second_store = f.context.apply(second.store, &[b, j, e]).unwrap();
    let shape = check(&f.context, &[second_store, store], &[second, f.roles]).unwrap();
    let mut expected = f.expected(
        &[f.a, store],
        &[],
        &[StoreApplication {
            term: store,
            array: f.a,
            index: f.i,
            element: f.e,
        }],
        &[],
        &[f.i],
        2,
    );
    expected.0.push(ArrayShape {
        roles: second,
        terms: vec![b, second_store],
        selects: vec![],
        stores: vec![StoreApplication {
            term: second_store,
            array: b,
            index: j,
            element: e,
        }],
        pairs: vec![],
    });
    expected.1.push(IndexSet {
        sort: index,
        terms: vec![j],
        witnesses: 0,
    });
    assert_eq!(contents(shape), expected);
}

#[test]
fn no_array_terms_has_empty_shape() {
    let mut context = crate::term::Context::new();
    let truth = context.bool_const(true).unwrap();
    assert_eq!(
        check(&context, &[truth], &[]).unwrap(),
        AdmittedShape {
            roots: vec![truth],
            arrays: vec![],
            indices: vec![],
            instances: 0,
            nodes: 1
        }
    );
}

#[test]
fn assumption_only_array_pair_is_collected() {
    let mut f = Fixture::new();
    let equality = f.context.equal(f.a, f.b).unwrap();
    let shape = admit(
        &f.context,
        &[],
        &[equality],
        &[f.roles],
        &ArrayBudget::default(),
        &crate::check_control::CheckControl::new(&crate::query::CheckLimits::default()),
    )
    .unwrap();
    assert_eq!(
        contents(shape),
        f.expected(
            &[f.a, f.b],
            &[],
            &[],
            &[ArrayPair {
                left: f.a,
                right: f.b
            }],
            &[],
            1
        )
    );
}

#[test]
fn order_and_duplicate_pairs_do_not_depend_on_root_order() {
    let mut f = Fixture::new();
    let ab = f.context.equal(f.a, f.b).unwrap();
    let ba = f.context.equal(f.b, f.a).unwrap();
    let distinct = f.context.distinct(&[f.b, f.a]).unwrap();
    let left = f.check(&[ab, ba, distinct]);
    assert_eq!(left, f.check(&[distinct, ba, ab]));
    assert_eq!(
        contents(left),
        f.expected(
            &[f.a, f.b],
            &[],
            &[],
            &[ArrayPair {
                left: f.a,
                right: f.b
            }],
            &[],
            1
        )
    );
}

#[test]
fn reflexive_array_equality_retains_its_pair() {
    let mut f = Fixture::new();
    let equality = f.context.equal(f.a, f.a).unwrap();
    assert_eq!(
        contents(f.check(&[equality])),
        f.expected(
            &[f.a],
            &[],
            &[],
            &[ArrayPair {
                left: f.a,
                right: f.a
            }],
            &[],
            1
        )
    );
}

#[test]
fn unused_roles_do_not_make_an_array_shape() {
    let f = Fixture::new();
    assert_eq!(contents(f.check(&[f.condition])), (vec![], vec![], 0));
    assert_eq!(contents(f.check(&[])), (vec![], vec![], 0));
}
