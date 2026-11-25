use super::reduce::{reduce, ArrayInstance};
use super::test_support::Fixture;
use super::{ArrayBudget, ArrayRefusal};
use crate::check_control::CheckControl;
use crate::query::CheckLimits;

#[test]
fn own_index_has_exactly_one_lemma_at_the_emitted_bound() {
    let mut f = Fixture::new();
    let stored = f.store(f.a, f.i);
    let shape = f.check(&[stored]);
    assert_eq!(shape.instances, 1);
    let bounded = super::admit::admit(
        &f.context,
        &[stored],
        &[],
        &[f.roles],
        &ArrayBudget {
            lemmas: 1,
            ..ArrayBudget::default()
        },
        &CheckControl::new(&CheckLimits::default()),
    )
    .unwrap();
    assert_eq!(bounded.instances, 1);
    let result = reduce(
        &mut f.context,
        &shape,
        &ArrayBudget {
            lemmas: 1,
            ..ArrayBudget::default()
        },
        &CheckControl::new(&CheckLimits::default()),
    )
    .unwrap();
    assert_eq!(result.lemmas.len(), 1);
    assert!(matches!(
        result.lemmas[0].instance,
        ArrayInstance::SameIndex { .. }
    ));
}

#[test]
fn each_store_skips_only_its_own_term_even_when_indices_are_equal() {
    let mut f = Fixture::new();
    let first = f.store(f.a, f.j);
    let second = f.store(first, f.i);
    let equality = f.context.equal(f.i, f.j).unwrap();
    let shape = f.check(&[second, equality]);
    assert_eq!(shape.instances, 4);
    let result = reduce(
        &mut f.context,
        &shape,
        &ArrayBudget::default(),
        &CheckControl::new(&CheckLimits::default()),
    )
    .unwrap();
    let others = result
        .lemmas
        .iter()
        .filter_map(|lemma| match lemma.instance {
            ArrayInstance::OtherIndex { store, index, .. } => Some((store.term, index)),
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(others, vec![(first, f.i), (second, f.j)]);
}

#[test]
fn constant_role_precedes_interpreted_sorts() {
    let mut f = Fixture::new();
    let symbol = f
        .context
        .declare("constant_array", &[f.context.bool_sort()], f.roles.array)
        .unwrap();
    f.roles.element = f.context.bool_sort();
    f.roles.constant_array = Some(symbol);
    assert_eq!(
        super::test_support::check(&f.context, &[f.a], &[f.roles]),
        Err(ArrayRefusal::ConstantArray { symbol })
    );
    let mut g = Fixture::new();
    let second_array = g.context.fresh_sort("B").unwrap();
    let mut second =
        super::test_support::roles(&mut g.context, second_array, g.roles.index, g.roles.element);
    let constructor = g
        .context
        .declare("constructor", &[g.roles.element], second_array)
        .unwrap();
    second.constant_array = Some(constructor);
    g.roles.element = g.context.bool_sort();
    assert_eq!(
        super::test_support::check(&g.context, &[g.a], &[g.roles, second]),
        Err(ArrayRefusal::ConstantArray {
            symbol: constructor
        })
    );
}

#[test]
fn removing_a_needed_other_index_changes_the_answer() {
    let mut f = Fixture::new();
    let stored = f.store(f.a, f.i);
    let left = f.select(stored, f.j);
    let right = f.select(f.a, f.j);
    let different = f.context.distinct(&[f.i, f.j]).unwrap();
    let reads_different = f.context.distinct(&[left, right]).unwrap();
    let roots = vec![different, reads_different];
    let shape = f.check(&roots);
    let result = reduce(
        &mut f.context,
        &shape,
        &ArrayBudget::default(),
        &CheckControl::new(&CheckLimits::default()),
    )
    .unwrap();
    let mut complete = roots.clone();
    complete.extend(result.lemmas.iter().map(|lemma| lemma.term));
    assert!(!super::reduce_tests::decide(&f.context, &complete));
    let mut omitted = roots;
    omitted.extend(
        result
            .lemmas
            .iter()
            .filter(|lemma| !matches!(lemma.instance, ArrayInstance::OtherIndex { .. }))
            .map(|lemma| lemma.term),
    );
    assert!(super::reduce_tests::decide(&f.context, &omitted));
}
