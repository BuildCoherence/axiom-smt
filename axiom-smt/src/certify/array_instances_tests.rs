//! Accepted-form and refused-form tests for the array-axiom instance matcher.
//!
//! Every term is built into a local before it is passed to another builder,
//! because the environment's builders take it by mutable reference.

use crate::term::Term;

use super::harness::{run, Env};
use super::{ArrayRole, InstanceBudget, RefusalKind, RoleTable, Verdict};

fn unbounded() -> InstanceBudget {
    InstanceBudget::unbounded()
}

fn accepted(verdict: Verdict, same_index: usize, other_index: usize, extensionality: usize) {
    match verdict {
        Verdict::Accepted(counts) => {
            assert_eq!(
                (counts.same_index, counts.other_index, counts.extensionality),
                (same_index, other_index, extensionality),
            );
        }
        other => panic!("expected accepted, got {other:?}"),
    }
}

fn refused_kind(verdict: Verdict, kind: RefusalKind) {
    match verdict {
        Verdict::Refused(refused) => {
            assert!(
                refused
                    .refusals()
                    .iter()
                    .any(|refusal| refusal.kind == kind),
                "expected refusal {kind:?}; got {refused:?}",
            );
        }
        other => panic!("expected refused, got {other:?}"),
    }
}

fn same_index_instance(env: &mut Env, a: Term, i: Term, e: Term) -> Term {
    let written = env.store_term(a, i, e);
    let left = env.select_term(written, i);
    env.equal(left, e)
}

fn other_index_instance(env: &mut Env, a: Term, i: Term, j: Term, e: Term) -> Term {
    let written = env.store_term(a, i, e);
    let left = env.select_term(written, j);
    let right = env.select_term(a, j);
    let select_eq = env.equal(left, right);
    let index_eq = env.equal(i, j);
    env.or(index_eq, select_eq)
}

fn extensionality_instance(env: &mut Env, a: Term, b: Term, w: Term) -> Term {
    let left = env.select_term(a, w);
    let right = env.select_term(b, w);
    let eq = env.equal(left, right);
    let negated = env.not(eq);
    let arrays = env.equal(a, b);
    env.or(arrays, negated)
}

fn ext_negation(env: &mut Env, a: Term, b: Term, w: Term) -> Term {
    let left = env.select_term(a, w);
    let right = env.select_term(b, w);
    let eq = env.equal(left, right);
    env.not(eq)
}

fn ext_negation_swapped(env: &mut Env, a: Term, b: Term, w: Term) -> Term {
    let left = env.select_term(b, w);
    let right = env.select_term(a, w);
    let eq = env.equal(left, right);
    env.not(eq)
}

fn two_role_table(env: &mut Env) -> RoleTable {
    // A second role over the same sorts but different symbols: the buildable
    // form of a role/sort mismatch, since a genuinely different array sort is
    // unbuildable through the `a = b` disjunct.
    let select2 = env
        .ctx
        .declare("select2", &[env.array, env.index], env.element)
        .unwrap();
    let store2 = env
        .ctx
        .declare("store2", &[env.array, env.index, env.element], env.array)
        .unwrap();
    RoleTable::new(vec![
        ArrayRole {
            array_sort: env.array,
            index_sort: env.index,
            element_sort: env.element,
            select: env.select,
            store: env.store,
        },
        ArrayRole {
            array_sort: env.array,
            index_sort: env.index,
            element_sort: env.element,
            select: select2,
            store: store2,
        },
    ])
}

// ---------------------------------------------------------------------------
// Accepted: one instance of each shape.

#[test]
fn same_index_instance_is_accepted() {
    let mut env = Env::new();
    let a = env.constant("a", env.array);
    let i = env.constant("i", env.index);
    let e = env.constant("e", env.element);
    let instance = same_index_instance(&mut env, a, i, e);
    accepted(
        run(&env, &[], &[], &[instance], &env.table(), unbounded()),
        1,
        0,
        0,
    );
}

#[test]
fn other_index_instance_is_accepted() {
    let mut env = Env::new();
    let a = env.constant("a", env.array);
    let i = env.constant("i", env.index);
    let j = env.constant("j", env.index);
    let e = env.constant("e", env.element);
    let instance = other_index_instance(&mut env, a, i, j, e);
    accepted(
        run(&env, &[], &[], &[instance], &env.table(), unbounded()),
        0,
        1,
        0,
    );
}

#[test]
fn extensionality_instance_is_accepted() {
    let mut env = Env::new();
    let a = env.constant("a", env.array);
    let b = env.constant("b", env.array);
    let w = env.constant("w", env.index);
    let instance = extensionality_instance(&mut env, a, b, w);
    accepted(
        run(&env, &[], &[], &[instance], &env.table(), unbounded()),
        0,
        0,
        1,
    );
}

// ---------------------------------------------------------------------------
// Accepted: every orientation that is logically the same instance.

#[test]
fn same_index_swapped_orientation_is_accepted() {
    let mut env = Env::new();
    let a = env.constant("a", env.array);
    let i = env.constant("i", env.index);
    let e = env.constant("e", env.element);
    let written = env.store_term(a, i, e);
    let right = env.select_term(written, i);
    let instance = env.equal(e, right);
    accepted(
        run(&env, &[], &[], &[instance], &env.table(), unbounded()),
        1,
        0,
        0,
    );
}

#[test]
fn other_index_swapped_disjuncts_are_accepted() {
    let mut env = Env::new();
    let a = env.constant("a", env.array);
    let i = env.constant("i", env.index);
    let j = env.constant("j", env.index);
    let e = env.constant("e", env.element);
    let written = env.store_term(a, i, e);
    let left = env.select_term(written, j);
    let right = env.select_term(a, j);
    let select_eq = env.equal(left, right);
    let index_eq = env.equal(i, j);
    let instance = env.or(select_eq, index_eq);
    accepted(
        run(&env, &[], &[], &[instance], &env.table(), unbounded()),
        0,
        1,
        0,
    );
}

#[test]
fn other_index_swapped_selects_are_accepted() {
    let mut env = Env::new();
    let a = env.constant("a", env.array);
    let i = env.constant("i", env.index);
    let j = env.constant("j", env.index);
    let e = env.constant("e", env.element);
    let written = env.store_term(a, i, e);
    let left = env.select_term(a, j);
    let right = env.select_term(written, j);
    let select_eq = env.equal(left, right);
    let index_eq = env.equal(i, j);
    let instance = env.or(index_eq, select_eq);
    accepted(
        run(&env, &[], &[], &[instance], &env.table(), unbounded()),
        0,
        1,
        0,
    );
}

#[test]
fn extensionality_swapped_arrays_are_accepted() {
    let mut env = Env::new();
    let a = env.constant("a", env.array);
    let b = env.constant("b", env.array);
    let w = env.constant("w", env.index);
    let negated = ext_negation(&mut env, a, b, w);
    let arrays = env.equal(b, a);
    let instance = env.or(arrays, negated);
    accepted(
        run(&env, &[], &[], &[instance], &env.table(), unbounded()),
        0,
        0,
        1,
    );
}

#[test]
fn extensionality_swapped_selects_are_accepted() {
    let mut env = Env::new();
    let a = env.constant("a", env.array);
    let b = env.constant("b", env.array);
    let w = env.constant("w", env.index);
    let negated = ext_negation_swapped(&mut env, a, b, w);
    let arrays = env.equal(a, b);
    let instance = env.or(arrays, negated);
    accepted(
        run(&env, &[], &[], &[instance], &env.table(), unbounded()),
        0,
        0,
        1,
    );
}

#[test]
fn extensionality_swapped_disjuncts_are_accepted() {
    let mut env = Env::new();
    let a = env.constant("a", env.array);
    let b = env.constant("b", env.array);
    let w = env.constant("w", env.index);
    let negated = ext_negation(&mut env, a, b, w);
    let arrays = env.equal(a, b);
    let instance = env.or(negated, arrays);
    accepted(
        run(&env, &[], &[], &[instance], &env.table(), unbounded()),
        0,
        0,
        1,
    );
}

#[test]
fn extensionality_distinct_negation_is_accepted() {
    let mut env = Env::new();
    let a = env.constant("a", env.array);
    let b = env.constant("b", env.array);
    let w = env.constant("w", env.index);
    let left = env.select_term(a, w);
    let right = env.select_term(b, w);
    let negated = env.distinct(left, right);
    let arrays = env.equal(a, b);
    let instance = env.or(arrays, negated);
    accepted(
        run(&env, &[], &[], &[instance], &env.table(), unbounded()),
        0,
        0,
        1,
    );
}

// ---------------------------------------------------------------------------
// Accepted: witness placement and multi-role problems.

#[test]
fn witness_used_as_an_other_index_read_is_accepted() {
    // Read-over-write instances hold for every term, so a witness may appear as
    // the read index of an other-index instance; it still guards only its own
    // extensionality instance.
    let mut env = Env::new();
    let a = env.constant("a", env.array);
    let b = env.constant("b", env.array);
    let i = env.constant("i", env.index);
    let e = env.constant("e", env.element);
    let w = env.constant("w", env.index);
    let ext = extensionality_instance(&mut env, a, b, w);
    let written = env.store_term(a, i, e);
    let left = env.select_term(written, w);
    let right = env.select_term(a, w);
    let select_eq = env.equal(left, right);
    let index_eq = env.equal(i, w);
    let other = env.or(index_eq, select_eq);
    accepted(
        run(&env, &[], &[], &[ext, other], &env.table(), unbounded()),
        0,
        1,
        1,
    );
}

#[test]
fn three_extensionality_instances_use_three_witnesses() {
    let mut env = Env::new();
    let a = env.constant("a", env.array);
    let b = env.constant("b", env.array);
    let w1 = env.constant("w1", env.index);
    let w2 = env.constant("w2", env.index);
    let w3 = env.constant("w3", env.index);
    let ext1 = extensionality_instance(&mut env, a, b, w1);
    let ext2 = extensionality_instance(&mut env, a, b, w2);
    let ext3 = extensionality_instance(&mut env, a, b, w3);
    accepted(
        run(
            &env,
            &[],
            &[],
            &[ext1, ext2, ext3],
            &env.table(),
            unbounded(),
        ),
        0,
        0,
        3,
    );
}

#[test]
fn instances_over_two_array_sorts_are_accepted() {
    let mut env = Env::new();
    let index2 = env.ctx.fresh_sort("index2").unwrap();
    let element2 = env.ctx.fresh_sort("element2").unwrap();
    let array2 = env.ctx.fresh_sort("array2").unwrap();
    let select2 = env
        .ctx
        .declare("select2", &[array2, index2], element2)
        .unwrap();
    let store2 = env
        .ctx
        .declare("store2", &[array2, index2, element2], array2)
        .unwrap();
    let table = RoleTable::new(vec![
        ArrayRole {
            array_sort: env.array,
            index_sort: env.index,
            element_sort: env.element,
            select: env.select,
            store: env.store,
        },
        ArrayRole {
            array_sort: array2,
            index_sort: index2,
            element_sort: element2,
            select: select2,
            store: store2,
        },
    ]);
    let a = env.constant("a", env.array);
    let i = env.constant("i", env.index);
    let e = env.constant("e", env.element);
    let written0 = env.store_term(a, i, e);
    let left0 = env.select_term(written0, i);
    let instance0 = env.equal(left0, e);
    let a2 = env.constant("a2", array2);
    let i2 = env.constant("i2", index2);
    let e2 = env.constant("e2", element2);
    let args2 = [a2, i2, e2];
    let written2 = env.ctx.apply(store2, &args2).unwrap();
    let sel2_args = [written2, i2];
    let left2 = env.ctx.apply(select2, &sel2_args).unwrap();
    let instance2 = env.ctx.equal(left2, e2).unwrap();
    accepted(
        run(&env, &[], &[], &[instance0, instance2], &table, unbounded()),
        2,
        0,
        0,
    );
}

#[test]
fn originals_only_are_accepted_with_no_counts() {
    let mut env = Env::new();
    let a = env.constant("a", env.array);
    let i = env.constant("i", env.index);
    let sel = env.select_term(a, i);
    let original = env.equal(sel, sel);
    accepted(
        run(
            &env,
            &[original],
            &[],
            &[original],
            &env.table(),
            unbounded(),
        ),
        0,
        0,
        0,
    );
}

#[test]
fn instance_over_terms_absent_from_the_originals_is_accepted() {
    // Read-over-write instances hold in every model, so their terms need not
    // occur in the originals; the matcher accepts them on shape alone.
    let mut env = Env::new();
    let c = env.constant("c", env.array);
    let d = env.constant("d", env.index);
    let sel = env.select_term(c, d);
    let original = env.equal(sel, sel);
    let a = env.constant("a", env.array);
    let i = env.constant("i", env.index);
    let e = env.constant("e", env.element);
    let instance = same_index_instance(&mut env, a, i, e);
    accepted(
        run(
            &env,
            &[original],
            &[],
            &[original, instance],
            &env.table(),
            unbounded(),
        ),
        1,
        0,
        0,
    );
}

// ---------------------------------------------------------------------------
// Refused: near misses, each naming the offending final assertion.

#[test]
fn other_index_reading_at_the_write_index_is_refused() {
    let mut env = Env::new();
    let a = env.constant("a", env.array);
    let i = env.constant("i", env.index);
    let j = env.constant("j", env.index);
    let e = env.constant("e", env.element);
    let written = env.store_term(a, i, e);
    let left = env.select_term(written, i);
    let right = env.select_term(a, j);
    let select_eq = env.equal(left, right);
    let index_eq = env.equal(i, j);
    let instance = env.or(index_eq, select_eq);
    refused_kind(
        run(&env, &[], &[], &[instance], &env.table(), unbounded()),
        RefusalKind::NotAnInstance,
    );
}

#[test]
fn other_index_without_the_index_equality_is_refused() {
    let mut env = Env::new();
    let a = env.constant("a", env.array);
    let i = env.constant("i", env.index);
    let j = env.constant("j", env.index);
    let e = env.constant("e", env.element);
    let written = env.store_term(a, i, e);
    let left = env.select_term(written, j);
    let right = env.select_term(a, j);
    let select_eq = env.equal(left, right);
    refused_kind(
        run(&env, &[], &[], &[select_eq], &env.table(), unbounded()),
        RefusalKind::NotAnInstance,
    );
}

#[test]
fn same_index_with_a_different_element_is_refused() {
    let mut env = Env::new();
    let a = env.constant("a", env.array);
    let i = env.constant("i", env.index);
    let e = env.constant("e", env.element);
    let other = env.constant("other", env.element);
    let written = env.store_term(a, i, e);
    let left = env.select_term(written, i);
    let instance = env.equal(left, other);
    refused_kind(
        run(&env, &[], &[], &[instance], &env.table(), unbounded()),
        RefusalKind::NotAnInstance,
    );
}

#[test]
fn other_index_with_a_different_base_array_is_refused() {
    let mut env = Env::new();
    let a = env.constant("a", env.array);
    let b = env.constant("b", env.array);
    let i = env.constant("i", env.index);
    let j = env.constant("j", env.index);
    let e = env.constant("e", env.element);
    let written = env.store_term(a, i, e);
    let left = env.select_term(written, j);
    let right = env.select_term(b, j);
    let select_eq = env.equal(left, right);
    let index_eq = env.equal(i, j);
    let instance = env.or(index_eq, select_eq);
    refused_kind(
        run(&env, &[], &[], &[instance], &env.table(), unbounded()),
        RefusalKind::NotAnInstance,
    );
}

#[test]
fn other_index_reading_the_base_at_a_third_index_is_refused() {
    let mut env = Env::new();
    let a = env.constant("a", env.array);
    let i = env.constant("i", env.index);
    let j = env.constant("j", env.index);
    let k = env.constant("k", env.index);
    let e = env.constant("e", env.element);
    let written = env.store_term(a, i, e);
    let through = env.select_term(written, j);
    let base = env.select_term(a, k);
    let index_eq = env.equal(i, j);
    let select_eq = env.equal(through, base);
    let instance = env.or(index_eq, select_eq);
    refused_kind(
        run(&env, &[], &[], &[instance], &env.table(), unbounded()),
        RefusalKind::NotAnInstance,
    );
    let swapped_eq = env.equal(base, through);
    let swapped = env.or(index_eq, swapped_eq);
    refused_kind(
        run(&env, &[], &[], &[swapped], &env.table(), unbounded()),
        RefusalKind::NotAnInstance,
    );
}

#[test]
fn extensionality_witness_present_in_an_original_is_refused() {
    let mut env = Env::new();
    let a = env.constant("a", env.array);
    let b = env.constant("b", env.array);
    let c = env.constant("c", env.array);
    let w = env.constant("w", env.index);
    let original = env.select_term(c, w);
    let instance = extensionality_instance(&mut env, a, b, w);
    refused_kind(
        run(
            &env,
            &[original],
            &[],
            &[original, instance],
            &env.table(),
            unbounded(),
        ),
        RefusalKind::WitnessInOriginal,
    );
}

#[test]
fn witness_shared_by_two_instances_is_refused() {
    let mut env = Env::new();
    let a = env.constant("a", env.array);
    let b = env.constant("b", env.array);
    let w = env.constant("w", env.index);
    let instance = extensionality_instance(&mut env, a, b, w);
    refused_kind(
        run(
            &env,
            &[],
            &[],
            &[instance, instance],
            &env.table(),
            unbounded(),
        ),
        RefusalKind::WitnessShared,
    );
}

#[test]
fn witness_inside_another_instances_array_is_refused() {
    // One instance's array is a store whose index is another instance's
    // witness. The lifting argument assigns each witness independently, so a
    // witness may not sit inside another instance's arrays: moving it to
    // distinguish its own instance would move this array with it.
    let mut env = Env::new();
    let base = env.constant("base", env.array);
    let a1 = env.constant("a1", env.array);
    let b1 = env.constant("b1", env.array);
    let b2 = env.constant("b2", env.array);
    let e = env.constant("e", env.element);
    let w1 = env.constant("w1", env.index);
    let w2 = env.constant("w2", env.index);
    let ext1 = extensionality_instance(&mut env, a1, b1, w1);
    let a2 = env.store_term(base, w1, e);
    let ext2 = extensionality_instance(&mut env, a2, b2, w2);
    refused_kind(
        run(&env, &[], &[], &[ext1, ext2], &env.table(), unbounded()),
        RefusalKind::WitnessInArrayTerm,
    );
}

#[test]
fn witness_that_is_not_a_constant_is_refused() {
    // A select returns the element sort, so it cannot sit in the index slot of
    // an extensionality select; the buildable non-constant witness is a
    // function application over the index sort.
    let mut env = Env::new();
    let a = env.constant("a", env.array);
    let b = env.constant("b", env.array);
    let d = env.constant("d", env.index);
    let g = env.ctx.declare("g", &[env.index], env.index).unwrap();
    let g_args = [d];
    let witness = env.ctx.apply(g, &g_args).unwrap();
    let left = env.select_term(a, witness);
    let right = env.select_term(b, witness);
    let eq = env.equal(left, right);
    let negated = env.not(eq);
    let arrays = env.equal(a, b);
    let instance = env.or(arrays, negated);
    refused_kind(
        run(&env, &[], &[], &[instance], &env.table(), unbounded()),
        RefusalKind::WitnessNotConstant,
    );
}

#[test]
fn extensionality_without_the_negation_is_refused() {
    let mut env = Env::new();
    let a = env.constant("a", env.array);
    let b = env.constant("b", env.array);
    let w = env.constant("w", env.index);
    let left = env.select_term(a, w);
    let right = env.select_term(b, w);
    let select_eq = env.equal(left, right);
    let arrays = env.equal(a, b);
    let instance = env.or(arrays, select_eq);
    refused_kind(
        run(&env, &[], &[], &[instance], &env.table(), unbounded()),
        RefusalKind::NotAnInstance,
    );
}

#[test]
fn same_index_mixing_two_roles_is_refused() {
    let mut env = Env::new();
    let table = two_role_table(&mut env);
    let store2 = table.roles()[1].store;
    let a = env.constant("a", env.array);
    let i = env.constant("i", env.index);
    let e = env.constant("e", env.element);
    let args = [a, i, e];
    let written = env.ctx.apply(store2, &args).unwrap();
    let left = env.select_term(written, i);
    let instance = env.equal(left, e);
    refused_kind(
        run(&env, &[], &[], &[instance], &table, unbounded()),
        RefusalKind::IllSortedAgainstRole,
    );
}

#[test]
fn extensionality_mixing_two_roles_is_refused() {
    let mut env = Env::new();
    let table = two_role_table(&mut env);
    let select2 = table.roles()[1].select;
    let a = env.constant("a", env.array);
    let b = env.constant("b", env.array);
    let w = env.constant("w", env.index);
    let left = env.select_term(a, w);
    let sel2_args = [b, w];
    let right = env.ctx.apply(select2, &sel2_args).unwrap();
    let eq = env.equal(left, right);
    let negated = env.not(eq);
    let arrays = env.equal(a, b);
    let instance = env.or(arrays, negated);
    refused_kind(
        run(&env, &[], &[], &[instance], &table, unbounded()),
        RefusalKind::IllSortedAgainstRole,
    );
}

#[test]
fn arbitrary_added_disjunct_is_refused() {
    let mut env = Env::new();
    let a = env.constant("a", env.array);
    let b = env.constant("b", env.array);
    let c = env.constant("c", env.array);
    let d = env.constant("d", env.array);
    let first = env.equal(a, b);
    let second = env.equal(c, d);
    let instance = env.or(first, second);
    refused_kind(
        run(&env, &[], &[], &[instance], &env.table(), unbounded()),
        RefusalKind::NotAnInstance,
    );
}
