use super::*;
use crate::certify::array_instances::{
    match_array_instances, ArrayRole, InstanceBudget, RoleTable, Verdict,
};
use crate::engine::array::reduce_tests::decide;
use crate::engine::array::test_support::{constant, Fixture};
use crate::query::CheckLimits;

fn control() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

fn pruned(f: &mut Fixture, roots: &[Term], cache: &mut WitnessCache) -> ArrayReduction {
    let shape = f.check(roots);
    reduce_with(
        &mut f.context,
        &shape,
        cache,
        &ArrayBudget::default(),
        &control(),
    )
    .unwrap()
}

fn matched(f: &Fixture, roots: &[Term], reduction: &ArrayReduction) {
    let mut finals = roots.to_vec();
    finals.extend(reduction.lemmas.iter().map(|lemma| lemma.term));
    let roles = RoleTable::new(vec![ArrayRole {
        array_sort: f.roles.array,
        index_sort: f.roles.index,
        element_sort: f.roles.element,
        select: f.roles.select,
        store: f.roles.store,
    }]);
    assert!(matches!(
        match_array_instances(
            &f.context,
            roots,
            &[],
            &finals,
            &roles,
            InstanceBudget::unbounded(),
            &control()
        ),
        Verdict::Accepted(_)
    ));
}

#[test]
fn shadowed_and_unobserved_store_reads_are_not_instantiated() {
    let mut f = Fixture::new();
    let first = f.store(f.a, f.j);
    let mut last = first;
    for _ in 0..64 {
        last = f.store(last, f.i);
    }
    let read = f.select(last, f.i);
    let different = f.context.distinct(&[read, f.e]).unwrap();
    let shape = f.check(&[different]);
    let result = pruned(&mut f, &[different], &mut WitnessCache::default());
    assert_eq!(result.lemmas.len(), 65);
    assert_eq!(shape.instances, 130);
    assert!(result
        .lemmas
        .iter()
        .all(|lemma| matches!(lemma.instance, ArrayInstance::SameIndex { .. })));
    let mut roots = vec![different];
    roots.extend(result.lemmas.iter().map(|lemma| lemma.term));
    assert!(!decide(&f.context, &roots));
    matched(&f, &[different], &result);
}

#[test]
fn compared_arrays_keep_all_observed_cells_and_other_pairs_witnesses() {
    let mut f = Fixture::new();
    let stored = f.store(f.a, f.i);
    let equal = f.context.equal(stored, f.b).unwrap();
    let apart = f.context.distinct(&[f.a, f.c]).unwrap();
    let read = f.select(f.a, f.j);
    let value = f.context.equal(read, f.e).unwrap();
    let roots = [equal, apart, value];
    let result = pruned(&mut f, &roots, &mut WitnessCache::default());
    for index in [f.j, result.witnesses[0].term, result.witnesses[1].term] {
        assert!(result.lemmas.iter().any(|lemma| matches!(lemma.instance,
            ArrayInstance::OtherIndex { store, index: actual, .. }
                if store.term == stored && actual == index)));
    }
    matched(&f, &roots, &result);
}

#[test]
fn conditional_array_reads_reach_both_store_branches() {
    let mut f = Fixture::new();
    let bool_sort = f.context.bool_sort();
    let p = constant(&mut f.context, "p", bool_sort);
    let left = f.store(f.a, f.i);
    let right = f.store(f.b, f.i);
    let choice = f.context.ite(p, left, right).unwrap();
    let selected = f.select(choice, f.j);
    let base = f.context.ite(p, f.a, f.b).unwrap();
    let original = f.select(base, f.j);
    let indices = f.context.distinct(&[f.i, f.j]).unwrap();
    let reads = f.context.distinct(&[selected, original]).unwrap();
    let roots = [indices, reads];
    let result = pruned(&mut f, &roots, &mut WitnessCache::default());
    assert_eq!(
        result
            .lemmas
            .iter()
            .filter(|lemma| matches!(lemma.instance,
        ArrayInstance::OtherIndex { index, .. } if index == f.j))
            .count(),
        2
    );
    let mut finals = roots.to_vec();
    finals.extend(result.lemmas.iter().map(|lemma| lemma.term));
    assert!(!decide(&f.context, &finals));
    matched(&f, &roots, &result);
}

#[test]
fn cached_pruned_reduction_is_stable_and_a_corrupted_lemma_is_rejected() {
    let mut f = Fixture::new();
    let stored = f.store(f.a, f.i);
    let equal = f.context.equal(stored, f.b).unwrap();
    let mut cache = WitnessCache::default();
    let result = pruned(&mut f, &[equal], &mut cache);
    let size = f.context.storage_stats();
    assert_eq!(pruned(&mut f, &[equal], &mut cache), result);
    assert_eq!(f.context.storage_stats(), size);
    matched(&f, &[equal], &result);
    let roles = RoleTable::new(vec![ArrayRole {
        array_sort: f.roles.array,
        index_sort: f.roles.index,
        element_sort: f.roles.element,
        select: f.roles.select,
        store: f.roles.store,
    }]);
    let mut finals = vec![equal];
    finals.extend(result.lemmas.iter().map(|lemma| lemma.term));
    finals[1] = f.context.not(finals[1]).unwrap();
    assert!(matches!(
        match_array_instances(
            &f.context,
            &[equal],
            &[],
            &finals,
            &roles,
            InstanceBudget::unbounded(),
            &control()
        ),
        Verdict::Refused(_)
    ));
}

fn lazy_problem(f: &mut Fixture) -> (Vec<Term>, Term, Term) {
    let k = constant(&mut f.context, "k", f.roles.index);
    let same = f.context.equal(f.i, k).unwrap();
    let different = f.context.distinct(&[f.i, f.j]).unwrap();
    let first = f.store(f.a, f.i);
    let left = f.store(first, f.j);
    let first = f.store(f.a, f.j);
    let right = f.store(first, f.i);
    let conflict = f.context.distinct(&[left, right]).unwrap();
    let other = f.store(f.b, f.i);
    let compared = f.context.equal(other, f.c).unwrap();
    let unused = f.store(f.d, k);
    let redundant = f.context.equal(unused, f.d).unwrap();
    (
        vec![same, different, compared, redundant, conflict],
        other,
        k,
    )
}

#[test]
fn lazy_unsat_omits_unviolated_other_index_instances_and_is_independently_checked() {
    let mut f = Fixture::new();
    let (roots, other, k) = lazy_problem(&mut f);
    let shape = f.check(&roots);
    let mut cache = WitnessCache::default();
    let full = reduce_impl(
        &mut f.context,
        &shape,
        &mut cache,
        &ArrayBudget::default(),
        &control(),
        true,
    )
    .unwrap();
    assert!(full.lemmas.iter().any(|lemma| matches!(lemma.instance,
        ArrayInstance::OtherIndex { store, index, .. } if store.term == other && index == k)));
    let result = pruned(&mut f, &roots, &mut cache);
    assert!(result.instances < full.instances);
    assert!(!result.lemmas.iter().any(|lemma| matches!(lemma.instance,
        ArrayInstance::OtherIndex { store, index, .. } if store.term == other && index == k)));
    matched(&f, &roots, &result);
    let size = f.context.storage_stats();
    assert_eq!(pruned(&mut f, &roots, &mut cache), result);
    assert_eq!(f.context.storage_stats(), size);
    let mut finals = roots;
    finals.extend(result.lemmas.iter().map(|lemma| lemma.term));
    assert!(!decide(&f.context, &finals));
}

#[test]
fn a_consistent_private_candidate_keeps_the_complete_pruned_set_for_final_sat() {
    let mut f = Fixture::new();
    let (mut roots, _, _) = lazy_problem(&mut f);
    roots.pop();
    let shape = f.check(&roots);
    let mut cache = WitnessCache::default();
    let full = reduce_impl(
        &mut f.context,
        &shape,
        &mut cache,
        &ArrayBudget::default(),
        &control(),
        true,
    )
    .unwrap();
    assert_eq!(pruned(&mut f, &roots, &mut cache), full);
}

#[test]
fn a_positive_array_comparison_inside_boolean_structure_keeps_the_full_sat_set() {
    let mut f = Fixture::new();
    let bool_sort = f.context.bool_sort();
    let p = constant(&mut f.context, "p", bool_sort);
    let stored = f.store(f.a, f.i);
    let compared = f.context.equal(stored, f.b).unwrap();
    let choice = f.context.or(&[compared, p]).unwrap();
    let not_p = f.context.not(p).unwrap();
    let other = f.store(f.c, f.j);
    let value = f.context.equal(other, f.d).unwrap();
    let roots = [choice, not_p, value];
    let shape = f.check(&roots);
    let mut cache = WitnessCache::default();
    let full = reduce_impl(
        &mut f.context,
        &shape,
        &mut cache,
        &ArrayBudget::default(),
        &control(),
        true,
    )
    .unwrap();
    assert_eq!(pruned(&mut f, &roots, &mut cache), full);
}
