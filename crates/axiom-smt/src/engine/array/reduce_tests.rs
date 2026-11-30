use std::collections::BTreeSet;
use std::sync::{Arc, RwLock};

use crate::check_control::CheckControl;
use crate::engine::encode::{solve_checked, EngineAnswer, EngineStats};
use crate::engine::ir::IrArena;
use crate::query::{
    Assumption, CaptureInputs, CheckLimits, LiveSignature, QuerySnapshot, SessionConfig,
};
use crate::term::{Context, Operator, Term};

use super::admit::admit;
use super::reduce::{reduce, ArrayInstance, ArrayReduction, LemmaClass};
use super::test_support::{constant, roles, Fixture};
use super::{AdmittedShape, ArrayBudget, ArrayRoles};

pub(super) fn decide(context: &Context, roots: &[Term]) -> bool {
    let assumptions = roots
        .iter()
        .map(|&term| {
            let view = context.term(term).unwrap();
            let negated = view.operator == Operator::Not;
            Assumption {
                term,
                atom: if negated { view.argument(0) } else { term },
                negated,
            }
        })
        .collect::<Vec<_>>();
    let snapshot = QuerySnapshot::capture_with_ir(
        context,
        CaptureInputs {
            scope: None,
            assertion_depths: Vec::new(),
            generation: 0,
            assertions: Vec::new(),
            assumption_sources: vec![None; assumptions.len()],
            assumptions,
            config: SessionConfig::default(),
            limits: CheckLimits::default(),
            signature: LiveSignature::default(),
        },
        Arc::new(RwLock::new(IrArena::try_new(context.bool_sort()).unwrap())),
    )
    .unwrap();
    let (answer, evidence) = solve_checked(
        &snapshot,
        &CheckControl::new(&CheckLimits::default()),
        &mut EngineStats::default(),
    );
    match answer {
        EngineAnswer::Sat(_) => {
            assert!(evidence.is_none());
            true
        }
        EngineAnswer::Unsat(_) => {
            assert!(evidence.is_some());
            false
        }
        _ => panic!("checked QF_UF did not decide"),
    }
}

pub(super) fn reachable(context: &Context, roots: &[Term]) -> BTreeSet<(u64, u64, u64, u32)> {
    let mut pending = roots.to_vec();
    let mut seen = BTreeSet::new();
    while let Some(term) = pending.pop() {
        if seen.insert(term.identity_key()) {
            pending.extend(context.term(term).unwrap().arguments());
        }
    }
    seen
}

fn args(context: &Context, term: Term, operator: Operator) -> Vec<Term> {
    let view = context.term(term).unwrap();
    assert_eq!(view.operator, operator);
    view.arguments().collect()
}

fn read(context: &Context, term: Term, role: ArrayRoles, array: Term, index: Term) {
    assert_eq!(
        args(context, term, Operator::Apply(role.select)),
        [array, index]
    );
}

pub(super) fn verify(
    context: &Context,
    roots: &[Term],
    shape: &AdmittedShape,
    result: &ArrayReduction,
) -> (u64, u64, u64) {
    let originals = reachable(context, roots);
    let mut witness_ids = BTreeSet::new();
    let mut expected_instances = Vec::new();
    let mut witness_position = 0;
    for array in &shape.arrays {
        for &pair in &array.pairs {
            let witness = result.witnesses[witness_position];
            assert_eq!((witness.array, witness.pair), (array.roles.array, pair));
            assert!(witness_ids.insert(witness.term.identity_key()));
            assert!(!originals.contains(&witness.term.identity_key()));
            assert_eq!(context.term_sort(witness.term).unwrap(), array.roles.index);
            assert!(args(context, witness.term, Operator::Apply(witness.declaration)).is_empty());
            let declaration = context.declaration(witness.declaration).unwrap();
            assert!(declaration.arguments.is_empty());
            assert_eq!(declaration.result, array.roles.index);
            assert_eq!(declaration.name, format!("__array_w{witness_position}"));
            for &key in &originals {
                let view = context.term(Term::from_identity_key(key)).unwrap();
                assert_ne!(view.operator, Operator::Apply(witness.declaration));
            }
            expected_instances.push(ArrayInstance::Extensionality {
                array: array.roles.array,
                pair,
                witness: witness.term,
            });
            witness_position += 1;
        }
        let set = shape
            .indices
            .iter()
            .find(|set| set.sort == array.roles.index)
            .unwrap();
        let mut indices = set.terms.clone();
        indices.extend(
            result
                .witnesses
                .iter()
                .filter(|w| context.term_sort(w.term).unwrap() == set.sort)
                .map(|w| w.term),
        );
        assert_eq!(indices.len() as u64, set.terms.len() as u64 + set.witnesses);
        for &index in &indices {
            for &store in &array.stores {
                expected_instances.push(if index == store.index {
                    ArrayInstance::SameIndex {
                        array: array.roles.array,
                        store,
                    }
                } else {
                    ArrayInstance::OtherIndex {
                        array: array.roles.array,
                        store,
                        index,
                    }
                });
            }
        }
    }
    assert_eq!(witness_position, result.witnesses.len());
    assert_eq!(result.instances, shape.instances);
    assert_eq!(result.lemmas.len() as u64, shape.instances);
    assert_eq!(
        result.lemmas.iter().map(|l| l.instance).collect::<Vec<_>>(),
        expected_instances
    );
    let mut classes = (0, 0, 0);
    let mut bare_uses = vec![0; result.witnesses.len()];
    for lemma in &result.lemmas {
        match lemma.instance {
            ArrayInstance::Extensionality {
                array,
                pair,
                witness,
            } => {
                assert_eq!(lemma.instance.class(), LemmaClass::Extensionality);
                classes.0 += 1;
                let role = shape
                    .arrays
                    .iter()
                    .find(|a| a.roles.array == array)
                    .unwrap()
                    .roles;
                let disjunction = args(context, lemma.term, Operator::Or);
                assert_eq!(disjunction.len(), 2);
                assert_eq!(
                    args(context, disjunction[0], Operator::Equal),
                    [pair.left, pair.right]
                );
                let negated = args(context, disjunction[1], Operator::Not);
                let reads = args(context, negated[0], Operator::Equal);
                read(context, reads[0], role, pair.left, witness);
                read(context, reads[1], role, pair.right, witness);
                let position = result
                    .witnesses
                    .iter()
                    .position(|w| w.term == witness)
                    .unwrap();
                bare_uses[position] += 1;
                let array_terms = reachable(context, &[pair.left, pair.right]);
                assert!(array_terms.is_disjoint(&witness_ids));
            }
            ArrayInstance::SameIndex { array, store } => {
                assert_eq!(lemma.instance.class(), LemmaClass::SameIndex);
                classes.1 += 1;
                let role = shape
                    .arrays
                    .iter()
                    .find(|a| a.roles.array == array)
                    .unwrap()
                    .roles;
                let equation = args(context, lemma.term, Operator::Equal);
                assert_eq!(equation[1], store.element);
                read(context, equation[0], role, store.term, store.index);
            }
            ArrayInstance::OtherIndex {
                array,
                store,
                index,
            } => {
                assert_eq!(lemma.instance.class(), LemmaClass::OtherIndex);
                classes.2 += 1;
                let role = shape
                    .arrays
                    .iter()
                    .find(|a| a.roles.array == array)
                    .unwrap()
                    .roles;
                let disjunction = args(context, lemma.term, Operator::Or);
                assert_eq!(
                    args(context, disjunction[0], Operator::Equal),
                    [store.index, index]
                );
                let reads = args(context, disjunction[1], Operator::Equal);
                read(context, reads[0], role, store.term, index);
                read(context, reads[1], role, store.array, index);
            }
        }
    }
    assert_eq!(bare_uses, vec![1; result.witnesses.len()]);
    let pairs = shape
        .arrays
        .iter()
        .map(|a| a.pairs.len() as u64)
        .sum::<u64>();
    let stores = shape
        .arrays
        .iter()
        .map(|a| a.stores.len() as u64)
        .sum::<u64>();
    let others = shape
        .arrays
        .iter()
        .map(|a| {
            let set = shape
                .indices
                .iter()
                .find(|s| s.sort == a.roles.index)
                .unwrap();
            a.stores.len() as u64 * (set.terms.len() as u64 + set.witnesses - 1)
        })
        .sum::<u64>();
    assert_eq!(classes, (pairs, stores, others));
    classes
}

pub(super) fn run(
    context: &mut Context,
    assertions: &[Term],
    assumptions: &[Term],
    table: &[ArrayRoles],
) -> (AdmittedShape, ArrayReduction) {
    let budget = ArrayBudget::default();
    let shape = admit(
        context,
        assertions,
        assumptions,
        table,
        &budget,
        &CheckControl::new(&CheckLimits::default()),
    )
    .unwrap();
    let result = reduce(
        context,
        &shape,
        &budget,
        &CheckControl::new(&CheckLimits::default()),
    )
    .unwrap();
    let roots = assertions
        .iter()
        .chain(assumptions)
        .copied()
        .collect::<Vec<_>>();
    verify(context, &roots, &shape, &result);
    (shape, result)
}

fn case(f: &mut Fixture, roots: &[Term], expected: (u64, u64, u64), sat: bool, name: &str) {
    let (shape, result) = run(&mut f.context, roots, &[], &[f.roles]);
    assert_eq!(
        verify(&f.context, roots, &shape, &result),
        expected,
        "{name}"
    );
    let all = roots
        .iter()
        .copied()
        .chain(result.lemmas.iter().map(|l| l.term))
        .collect::<Vec<_>>();
    assert_eq!(decide(&f.context, &all), sat, "{name}");
    let unique = result
        .lemmas
        .iter()
        .map(|l| l.term.identity_key())
        .collect::<BTreeSet<_>>()
        .len();
    println!(
        "{name}: classes={expected:?} answer={} instances={} retained={} unique_terms={unique}",
        if sat { "sat" } else { "unsat" },
        shape.instances,
        result.lemmas.len()
    );
}

#[test]
fn same_index_read_against_different_element_is_unsat() {
    let mut f = Fixture::new();
    let other = constant(&mut f.context, "f", f.roles.element);
    let store = f.store(f.a, f.i);
    let read = f.select(store, f.i);
    let value = f.context.equal(read, other).unwrap();
    let different = f.context.distinct(&[f.e, other]).unwrap();
    case(
        &mut f,
        &[value, different],
        (0, 1, 0),
        false,
        "same_index_different",
    );
}

#[test]
fn same_index_read_back_is_sat() {
    let mut f = Fixture::new();
    let store = f.store(f.a, f.i);
    let read = f.select(store, f.i);
    let equality = f.context.equal(read, f.e).unwrap();
    case(&mut f, &[equality], (0, 1, 0), true, "same_index_read_back");
}

#[test]
fn other_index_preserves_the_original_read_sat() {
    let mut f = Fixture::new();
    let store = f.store(f.a, f.i);
    let left = f.select(store, f.j);
    let right = f.select(f.a, f.j);
    let equation = f.context.equal(left, right).unwrap();
    let different = f.context.distinct(&[f.i, f.j]).unwrap();
    case(
        &mut f,
        &[equation, different],
        (0, 1, 1),
        true,
        "other_index_sat",
    );
}

#[test]
fn other_index_changed_read_is_unsat() {
    let mut f = Fixture::new();
    let store = f.store(f.a, f.i);
    let left = f.select(store, f.j);
    let right = f.select(f.a, f.j);
    let changed = f.context.distinct(&[left, right]).unwrap();
    let different = f.context.distinct(&[f.i, f.j]).unwrap();
    case(
        &mut f,
        &[changed, different],
        (0, 1, 1),
        false,
        "other_index_unsat",
    );
}

#[test]
fn equal_indices_can_replace_a_different_original_value() {
    let mut f = Fixture::new();
    let store = f.store(f.a, f.i);
    let left = f.select(store, f.j);
    let right = f.select(f.a, f.j);
    let changed = f.context.distinct(&[left, right]).unwrap();
    let equal_indices = f.context.equal(f.i, f.j).unwrap();
    case(
        &mut f,
        &[changed, equal_indices],
        (0, 1, 1),
        true,
        "equal_indices_replace",
    );
}

#[test]
fn commuted_stores_need_the_extensionality_witness_in_the_index_set() {
    let mut f = Fixture::new();
    let other = constant(&mut f.context, "f", f.roles.element);
    let ai = f.store(f.a, f.i);
    let aij = f.context.apply(f.roles.store, &[ai, f.j, other]).unwrap();
    let aj = f.context.apply(f.roles.store, &[f.a, f.j, other]).unwrap();
    let aji = f.store(aj, f.i);
    let different = f.context.distinct(&[aij, aji]).unwrap();
    let indices = f.context.distinct(&[f.i, f.j]).unwrap();
    case(
        &mut f,
        &[different, indices],
        (1, 4, 8),
        false,
        "commuted_stores",
    );
}

#[test]
fn stores_at_equal_indices_need_not_commute() {
    let mut f = Fixture::new();
    let other = constant(&mut f.context, "f", f.roles.element);
    let ai = f.store(f.a, f.i);
    let aij = f.context.apply(f.roles.store, &[ai, f.j, other]).unwrap();
    let aj = f.context.apply(f.roles.store, &[f.a, f.j, other]).unwrap();
    let aji = f.store(aj, f.i);
    let different = f.context.distinct(&[aij, aji]).unwrap();
    let indices = f.context.equal(f.i, f.j).unwrap();
    let elements = f.context.distinct(&[f.e, other]).unwrap();
    case(
        &mut f,
        &[different, indices, elements],
        (1, 4, 8),
        true,
        "noncommuting_equal_indices",
    );
}

#[test]
fn storing_an_existing_read_cannot_change_the_array() {
    let mut f = Fixture::new();
    let value = f.select(f.a, f.i);
    let store = f.context.apply(f.roles.store, &[f.a, f.i, value]).unwrap();
    let different = f.context.distinct(&[f.a, store]).unwrap();
    case(
        &mut f,
        &[different],
        (1, 1, 1),
        false,
        "store_existing_read",
    );
}

#[test]
fn storing_a_different_value_can_change_the_array() {
    let mut f = Fixture::new();
    let value = f.select(f.a, f.i);
    let store = f.store(f.a, f.i);
    let different = f.context.distinct(&[f.a, store]).unwrap();
    let changed = f.context.distinct(&[value, f.e]).unwrap();
    case(
        &mut f,
        &[different, changed],
        (1, 1, 1),
        true,
        "store_changed_value",
    );
}

#[test]
fn two_arrays_can_differ() {
    let mut f = Fixture::new();
    let different = f.context.distinct(&[f.a, f.b]).unwrap();
    case(&mut f, &[different], (1, 0, 0), true, "two_arrays_differ");
}

#[test]
fn equal_arrays_cannot_have_different_reads() {
    let mut f = Fixture::new();
    let left = f.select(f.a, f.i);
    let right = f.select(f.b, f.i);
    let same = f.context.equal(f.a, f.b).unwrap();
    let different = f.context.distinct(&[left, right]).unwrap();
    case(
        &mut f,
        &[same, different],
        (1, 0, 0),
        false,
        "equal_arrays_different_reads",
    );
}

#[test]
fn binary_equality_chain_has_two_pairs() {
    let mut f = Fixture::new();
    let ab = f.context.equal(f.a, f.b).unwrap();
    let bc = f.context.equal(f.b, f.c).unwrap();
    case(&mut f, &[ab, bc], (2, 0, 0), true, "binary_chain");
}

#[test]
fn binary_equality_chain_conflicts_with_endpoint_disequality() {
    let mut f = Fixture::new();
    let ab = f.context.equal(f.a, f.b).unwrap();
    let bc = f.context.equal(f.b, f.c).unwrap();
    let ac = f.context.distinct(&[f.a, f.c]).unwrap();
    case(
        &mut f,
        &[ab, bc, ac],
        (3, 0, 0),
        false,
        "binary_chain_conflict",
    );
}

#[test]
fn three_distinct_arrays_have_three_witnesses() {
    let mut f = Fixture::new();
    let different = f.context.distinct(&[f.a, f.b, f.c]).unwrap();
    case(&mut f, &[different], (3, 0, 0), true, "distinct_three");
}

#[test]
fn distinct_three_conflicts_with_a_nonadjacent_equality() {
    let mut f = Fixture::new();
    let different = f.context.distinct(&[f.a, f.b, f.c]).unwrap();
    let equal = f.context.equal(f.a, f.c).unwrap();
    case(
        &mut f,
        &[different, equal],
        (3, 0, 0),
        false,
        "distinct_three_nonadjacent",
    );
}

#[test]
fn store_below_array_ite_is_not_skipped() {
    let mut f = Fixture::new();
    let store = f.store(f.a, f.i);
    let choice = f.context.ite(f.condition, store, f.a).unwrap();
    let read = f.select(choice, f.i);
    let changed = f.context.distinct(&[read, f.e]).unwrap();
    let roots = [f.condition, changed];
    case(&mut f, &roots, (0, 1, 0), false, "store_under_ite");
}

#[test]
fn unchosen_store_below_array_ite_can_leave_a_different_read() {
    let mut f = Fixture::new();
    let store = f.store(f.a, f.i);
    let choice = f.context.ite(f.condition, store, f.a).unwrap();
    let read = f.select(choice, f.i);
    let changed = f.context.distinct(&[read, f.e]).unwrap();
    let no = f.context.not(f.condition).unwrap();
    case(
        &mut f,
        &[no, changed],
        (0, 1, 0),
        true,
        "unchosen_store_under_ite",
    );
}

#[test]
fn nested_store_read_preserves_the_inner_write() {
    let mut f = Fixture::new();
    let other = constant(&mut f.context, "f", f.roles.element);
    let inner = f.store(f.a, f.i);
    let outer = f
        .context
        .apply(f.roles.store, &[inner, f.j, other])
        .unwrap();
    let read = f.select(outer, f.i);
    let changed = f.context.distinct(&[read, f.e]).unwrap();
    let different = f.context.distinct(&[f.i, f.j]).unwrap();
    case(
        &mut f,
        &[different, changed],
        (0, 2, 2),
        false,
        "nested_store_read",
    );
}

#[test]
fn repeated_store_at_one_index_keeps_the_last_value() {
    let mut f = Fixture::new();
    let other = constant(&mut f.context, "f", f.roles.element);
    let inner = f.store(f.a, f.i);
    let outer = f
        .context
        .apply(f.roles.store, &[inner, f.i, other])
        .unwrap();
    let read = f.select(outer, f.i);
    let changed = f.context.distinct(&[read, other]).unwrap();
    case(&mut f, &[changed], (0, 2, 0), false, "last_write");
}

#[test]
fn select_can_supply_an_index_to_another_select() {
    let mut context = Context::new();
    let array = context.fresh_sort("A").unwrap();
    let values = context.fresh_sort("V").unwrap();
    let role = roles(&mut context, array, values, values);
    let a = constant(&mut context, "a", array);
    let i = constant(&mut context, "i", values);
    let e = constant(&mut context, "e", values);
    let index = context.apply(role.select, &[a, i]).unwrap();
    let store = context.apply(role.store, &[a, index, e]).unwrap();
    let read = context.apply(role.select, &[store, index]).unwrap();
    let changed = context.distinct(&[read, e]).unwrap();
    let (shape, result) = run(&mut context, &[changed], &[], &[role]);
    assert_eq!(verify(&context, &[changed], &shape, &result), (0, 1, 1));
    let all = std::iter::once(changed)
        .chain(result.lemmas.iter().map(|l| l.term))
        .collect::<Vec<_>>();
    assert!(!decide(&context, &all));
    println!("select_supplies_index: classes=(0,1,2) answer=unsat instances=3 retained=3");
}

#[test]
fn different_array_and_index_sorts_never_mix_instances() {
    let mut f = Fixture::new();
    let array = f.context.fresh_sort("B").unwrap();
    let index = f.context.fresh_sort("J").unwrap();
    let second = roles(&mut f.context, array, index, f.roles.element);
    let b = constant(&mut f.context, "b2", array);
    let c = constant(&mut f.context, "c2", array);
    let j = constant(&mut f.context, "j2", index);
    let store1 = f.store(f.a, f.i);
    let store2 = f.context.apply(second.store, &[b, j, f.e]).unwrap();
    let equal1 = f.context.equal(store1, f.b).unwrap();
    let equal2 = f.context.equal(store2, c).unwrap();
    let roots = [equal1, equal2];
    let (shape, result) = run(&mut f.context, &roots, &[], &[second, f.roles]);
    assert_eq!(verify(&f.context, &roots, &shape, &result), (2, 2, 2));
    let all = roots
        .into_iter()
        .chain(result.lemmas.iter().map(|l| l.term))
        .collect::<Vec<_>>();
    assert!(decide(&f.context, &all));
    println!("different_sorts: classes=(2,2,4) answer=sat instances=8 retained=8");
}

#[test]
fn different_array_sorts_share_the_complete_index_set() {
    let mut f = Fixture::new();
    let array = f.context.fresh_sort("B").unwrap();
    let second = roles(&mut f.context, array, f.roles.index, f.roles.element);
    let b = constant(&mut f.context, "b2", array);
    let c = constant(&mut f.context, "c2", array);
    let store = f.store(f.a, f.i);
    let read = f.context.apply(second.select, &[b, f.j]).unwrap();
    let value = f.context.equal(read, f.e).unwrap();
    let pair = f.context.distinct(&[b, c]).unwrap();
    let store_pair = f.context.equal(store, f.b).unwrap();
    let roots = [value, pair, store_pair];
    let (shape, result) = run(&mut f.context, &roots, &[], &[f.roles, second]);
    assert_eq!(verify(&f.context, &roots, &shape, &result), (2, 1, 3));
    let all = roots
        .into_iter()
        .chain(result.lemmas.iter().map(|l| l.term))
        .collect::<Vec<_>>();
    assert!(decide(&f.context, &all));
    println!("shared_index_sort: classes=(2,1,4) answer=sat instances=7 retained=7");
}

#[test]
fn an_assumption_can_carry_the_only_store() {
    let mut f = Fixture::new();
    let store = f.store(f.a, f.i);
    let read = f.select(store, f.i);
    let different = f.context.distinct(&[read, f.e]).unwrap();
    let roots = [f.condition, different];
    let (shape, result) = run(&mut f.context, &[f.condition], &[different], &[f.roles]);
    assert_eq!(verify(&f.context, &roots, &shape, &result), (0, 1, 0));
    let all = roots
        .into_iter()
        .chain(result.lemmas.iter().map(|l| l.term))
        .collect::<Vec<_>>();
    assert!(!decide(&f.context, &all));
    println!("assumption_store: classes=(0,1,1) answer=unsat instances=2 retained=2");
}

#[test]
fn duplicate_compared_pairs_get_one_witness() {
    let mut f = Fixture::new();
    let ab = f.context.equal(f.a, f.b).unwrap();
    let ba = f.context.equal(f.b, f.a).unwrap();
    let distinct = f.context.distinct(&[f.a, f.b]).unwrap();
    case(
        &mut f,
        &[ab, ba, distinct],
        (1, 0, 0),
        false,
        "duplicate_pairs",
    );
}
