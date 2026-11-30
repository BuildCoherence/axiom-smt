//! Term-context growth across reductions: with one witness cache, repeating a reduction adds no
//! term and no declaration; a new pair adds only its own witness and instances; a stopped
//! reduction's witnesses serve the next one; a scope's reduction stays in the append-only context
//! after the scope ends and is reused, never rebuilt.

use std::cell::Cell;
use std::time::Duration;

use crate::certify::array_instances::{
    match_array_instances, ArrayRole, InstanceBudget, RoleTable, Verdict,
};
use crate::check_control::{CheckControl, StopReason};
use crate::query::CheckLimits;
use crate::session::Session;
use crate::term::{Context, Operator, Term};

use super::admit::admit;
use super::reduce::{reduce_eager_with as reduce_with, ArrayReduction, WitnessCache};
use super::reduce_tests::{decide, verify};
use super::test_support::{constant, Fixture};
use super::{AdmittedShape, ArrayBudget, ArrayRefusal, ArrayRoles};

fn shape(context: &Context, roots: &[Term], roles: ArrayRoles) -> AdmittedShape {
    admit(
        context,
        roots,
        &[],
        &[roles],
        &ArrayBudget::default(),
        &CheckControl::new(&CheckLimits::default()),
    )
    .unwrap()
}

fn reduced(
    context: &mut Context,
    shape: &AdmittedShape,
    cache: &mut WitnessCache,
) -> ArrayReduction {
    reduce_with(
        context,
        shape,
        cache,
        &ArrayBudget::default(),
        &CheckControl::new(&CheckLimits::default()),
    )
    .unwrap()
}

/// Live terms and declarations of the context.
fn size(context: &Context) -> (usize, usize) {
    let stats = context.storage_stats();
    (stats.live_terms, stats.live_declarations)
}

/// The independent matcher accepts the originals plus the lemmas, one extensionality instance
/// per witness: every cached witness is fresh to these originals and the bare witness of one
/// instance.
fn matched(context: &Context, roots: &[Term], roles: ArrayRoles, reduction: &ArrayReduction) {
    let mut finals = roots.to_vec();
    finals.extend(reduction.lemmas.iter().map(|lemma| lemma.term));
    let table = RoleTable::new(vec![ArrayRole {
        array_sort: roles.array,
        index_sort: roles.index,
        element_sort: roles.element,
        select: roles.select,
        store: roles.store,
    }]);
    let verdict = match_array_instances(
        context,
        roots,
        &[],
        &finals,
        &table,
        InstanceBudget::unbounded(),
        &CheckControl::new(&CheckLimits::default()),
    );
    let Verdict::Accepted(counts) = verdict else {
        panic!("the matcher refused the cached reduction: {verdict:?}");
    };
    assert_eq!(counts.extensionality, reduction.witnesses.len());
}

/// A store compared with an array, two arrays kept apart, and a read of the compared array.
fn problem(f: &mut Fixture) -> Vec<Term> {
    let stored = f.store(f.a, f.i);
    let compared = f.context.equal(stored, f.b).unwrap();
    let apart = f.context.distinct(&[f.a, f.c]).unwrap();
    let read = f.select(f.b, f.j);
    let value = f.context.equal(read, f.e).unwrap();
    vec![compared, apart, value]
}

#[test]
fn repeated_reductions_sharing_a_cache_add_no_terms_after_the_first() {
    let mut f = Fixture::new();
    let roots = problem(&mut f);
    let shape = shape(&f.context, &roots, f.roles);
    let mut cache = WitnessCache::default();
    let before = size(&f.context);
    let first = reduced(&mut f.context, &shape, &mut cache);
    let after_first = size(&f.context);
    assert!(
        after_first.0 > before.0,
        "the first reduction builds its instances"
    );
    assert_eq!(after_first.1 - before.1, 2, "one witness per compared pair");
    verify(&f.context, &roots, &shape, &first);
    let mut final_roots = roots.clone();
    final_roots.extend(first.lemmas.iter().map(|lemma| lemma.term));
    let answer = decide(&f.context, &final_roots);
    for _ in 0..100 {
        let again = reduced(&mut f.context, &shape, &mut cache);
        assert_eq!(again, first, "the same lemmas over the same witnesses");
    }
    assert_eq!(size(&f.context), after_first, "100 repeats add nothing");
    assert_eq!(decide(&f.context, &final_roots), answer);
}

#[test]
fn a_new_pair_beside_a_reduced_one_adds_only_its_own_witness() {
    let mut f = Fixture::new();
    let roots = problem(&mut f);
    let mut cache = WitnessCache::default();
    let compared_only = shape(&f.context, &roots[..1], f.roles);
    let first = reduced(&mut f.context, &compared_only, &mut cache);
    let full = shape(&f.context, &roots, f.roles);
    let declarations = f.context.storage_stats().live_declarations;
    let second = reduced(&mut f.context, &full, &mut cache);
    assert_eq!(
        f.context.storage_stats().live_declarations - declarations,
        1
    );
    matched(&f.context, &roots, f.roles, &second);
    let reused = second
        .witnesses
        .iter()
        .find(|witness| witness.pair == first.witnesses[0].pair)
        .unwrap();
    assert_eq!(reused.declaration, first.witnesses[0].declaration);
    let fresh = second
        .witnesses
        .iter()
        .find(|witness| witness.pair != first.witnesses[0].pair)
        .unwrap();
    assert_eq!(
        f.context.declaration(fresh.declaration).unwrap().name,
        "__array_w1",
        "a cached witness's display name is not given again"
    );
}

#[test]
fn pairs_sharing_an_array_keep_their_own_cached_witnesses() {
    let mut f = Fixture::new();
    let distinct = f.context.distinct(&[f.a, f.b, f.c]).unwrap();
    let roots = [distinct];
    let shape = shape(&f.context, &roots, f.roles);
    let mut cache = WitnessCache::default();
    for _ in 0..2 {
        let reduction = reduced(&mut f.context, &shape, &mut cache);
        assert_eq!(reduction.witnesses.len(), 3);
        matched(&f.context, &roots, f.roles, &reduction);
    }
    assert_eq!(f.context.storage_stats().live_declarations, 13);
}

/// A reduction stopped at any poll keeps the witnesses it made in the cache: the completed
/// reduction after it declares only the rest, so the pair of runs adds one witness per pair.
#[test]
fn a_stopped_reduction_leaves_its_witnesses_to_the_next() {
    let probe = {
        let mut f = Fixture::new();
        let roots = problem(&mut f);
        let shape = shape(&f.context, &roots, f.roles);
        let polls = std::rc::Rc::new(Cell::new(0u64));
        let clock = std::rc::Rc::clone(&polls);
        let counted = CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::MAX),
                cancellation: None,
            },
            move || {
                clock.set(clock.get() + 1);
                Duration::ZERO
            },
        );
        reduce_with(
            &mut f.context,
            &shape,
            &mut WitnessCache::default(),
            &ArrayBudget::default(),
            &counted,
        )
        .unwrap();
        polls.get()
    };
    for stop in 1..=probe {
        let mut f = Fixture::new();
        let roots = problem(&mut f);
        let shape = shape(&f.context, &roots, f.roles);
        let mut cache = WitnessCache::default();
        let declarations = f.context.storage_stats().live_declarations;
        let polls = Cell::new(0u64);
        let timed = CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::from_nanos(stop)),
                cancellation: None,
            },
            move || {
                polls.set(polls.get() + 1);
                Duration::from_nanos(polls.get())
            },
        );
        let stopped = reduce_with(
            &mut f.context,
            &shape,
            &mut cache,
            &ArrayBudget::default(),
            &timed,
        );
        assert_eq!(
            stopped,
            Err(ArrayRefusal::Stopped(StopReason::TimedOut)),
            "stop at poll {stop} of {probe}"
        );
        let completed = reduced(&mut f.context, &shape, &mut cache);
        assert_eq!(
            f.context.storage_stats().live_declarations - declarations,
            2,
            "stop at poll {stop} of {probe}"
        );
        matched(&f.context, &roots, f.roles, &completed);
    }
}

/// The term context is append-only: a session's pop retires the scope's names and keeps its
/// terms and declarations (the scope test below is the reduction's side of it).
#[test]
fn a_session_pop_retires_names_and_keeps_every_term_and_declaration() {
    let mut session = Session::new();
    let sort = session.declare_sort("S").unwrap();
    session.push(1).unwrap();
    let x = session.declare("x", &[], sort).unwrap();
    let y = session.declare("y", &[], sort).unwrap();
    let x = session.apply(x, &[]).unwrap();
    let y = session.apply(y, &[]).unwrap();
    let equal = session.construct(Operator::Equal, &[x, y]).unwrap();
    session.assert(equal, None).unwrap();
    let before = session.stats();
    session.pop(1).unwrap();
    let after = session.stats();
    assert_eq!(after.storage.live_terms, before.storage.live_terms);
    assert_eq!(
        after.storage.live_declarations,
        before.storage.live_declarations
    );
    assert!(after.retired_terms >= 3, "{after:?}");
}

/// Push, reduce, pop, reduce: the scope's witness and instances stay in the context after its
/// pop (nothing is reclaimed), and reducing the outer problem and then the scope's problem again
/// adds nothing.
#[test]
fn a_popped_scopes_reduction_stays_in_the_context_and_is_reused() {
    let mut f = Fixture::new();
    let roots = problem(&mut f);
    let mut cache = WitnessCache::default();
    let outer = shape(&f.context, &roots[..1], f.roles);
    let first_outer = reduced(&mut f.context, &outer, &mut cache);
    // push: the scope adds the other two assertions.
    let scoped = shape(&f.context, &roots, f.roles);
    let in_scope = reduced(&mut f.context, &scoped, &mut cache);
    matched(&f.context, &roots, f.roles, &in_scope);
    let after_scope = size(&f.context);
    let scope_witness = in_scope
        .witnesses
        .iter()
        .find(|witness| witness.pair != first_outer.witnesses[0].pair)
        .unwrap()
        .declaration;
    // pop: the context keeps the scope's witness and instances.
    assert!(f.context.declaration(scope_witness).is_ok());
    let again_outer = reduced(&mut f.context, &outer, &mut cache);
    assert_eq!(again_outer, first_outer);
    assert_eq!(size(&f.context), after_scope);
    // push the same scope again: its reduction is the one made before the pop.
    let again_scoped = reduced(&mut f.context, &scoped, &mut cache);
    assert_eq!(again_scoped, in_scope);
    assert_eq!(size(&f.context), after_scope);
}

#[test]
fn a_user_constant_named_like_a_witness_is_not_taken_from_the_cache() {
    let mut f = Fixture::new();
    let user = constant(&mut f.context, "__array_w0", f.roles.index);
    let read = f.select(f.a, user);
    let value = f.context.equal(read, f.e).unwrap();
    let compared = f.context.equal(f.a, f.b).unwrap();
    let roots = [value, compared];
    let shape = shape(&f.context, &roots, f.roles);
    let mut cache = WitnessCache::default();
    for _ in 0..2 {
        let reduction = reduced(&mut f.context, &shape, &mut cache);
        assert_ne!(reduction.witnesses[0].term, user);
        verify(&f.context, &roots, &shape, &reduction);
    }
}
