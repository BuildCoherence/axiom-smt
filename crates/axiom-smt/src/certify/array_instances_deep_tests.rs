//! The remaining refused-form tests and the deep cases: shared-size linearity,
//! deep chains on a small stack, exact incompleteness, and the stop signal.
//!
//! Every term is built into a local before it is passed to another builder,
//! because the environment's builders take it by mutable reference.

use std::cell::Cell;
use std::rc::Rc;
use std::time::{Duration, Instant};

use super::harness::{run, run_with_control, Env};
use super::{
    match_array_instances, ArrayRole, InstanceBound, InstanceBudget, InstanceOperation,
    RefusalKind, RoleTable, StopReason, Verdict,
};
use crate::check_control::CheckControl;
use crate::query::CheckLimits;
use crate::term::Term;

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

fn assert_incomplete(verdict: Verdict) {
    match verdict {
        Verdict::Incomplete { bound, .. } => assert_eq!(bound, InstanceBound::Nodes),
        other => panic!("expected incomplete, got {other:?}"),
    }
}

// ---------------------------------------------------------------------------
// Refused: original handling, role-table mismatch, and shape near misses.

#[test]
fn added_false_constant_is_refused() {
    let mut env = Env::new();
    let original = env.false_term();
    let instance = env.false_term();
    refused_kind(
        run(
            &env,
            &[original],
            &[],
            &[original, instance],
            &env.table(),
            unbounded(),
        ),
        RefusalKind::NotAnInstance,
    );
}

#[test]
fn removed_original_is_refused() {
    let mut env = Env::new();
    let a = env.constant("a", env.array);
    let i = env.constant("i", env.index);
    let original = env.select_term(a, i);
    refused_kind(
        run(&env, &[original], &[], &[], &env.table(), unbounded()),
        RefusalKind::OriginalMissing,
    );
}

#[test]
fn original_multiplicity_exceeding_final_multiplicity_is_refused() {
    let mut env = Env::new();
    let original = env.false_term();
    refused_kind(
        run(
            &env,
            &[original, original],
            &[],
            &[original],
            &env.table(),
            unbounded(),
        ),
        RefusalKind::OriginalMissing,
    );
}

#[test]
fn original_replaced_by_a_logically_equal_term_is_refused() {
    // The final assertion is the same equality with the sides swapped:
    // logically equal, a different term. "Unchanged" means term identity.
    let mut env = Env::new();
    let a = env.constant("a", env.array);
    let i = env.constant("i", env.index);
    let e = env.constant("e", env.element);
    let sel = env.select_term(a, i);
    let original = env.equal(sel, e);
    let replacement = env.equal(e, sel);
    refused_kind(
        run(
            &env,
            &[original],
            &[],
            &[replacement],
            &env.table(),
            unbounded(),
        ),
        RefusalKind::OriginalMissing,
    );
}

#[test]
fn extra_copy_of_an_original_is_refused() {
    // A leftover copy of an original is an added assertion, refused when it is
    // not itself a valid instance: a raw original copy is NotAnInstance.
    let mut env = Env::new();
    let a = env.constant("a", env.array);
    let i = env.constant("i", env.index);
    let sel = env.select_term(a, i);
    let original = env.equal(sel, sel);
    refused_kind(
        run(
            &env,
            &[original],
            &[],
            &[original, original],
            &env.table(),
            unbounded(),
        ),
        RefusalKind::NotAnInstance,
    );
}

#[test]
fn role_naming_a_wrong_arity_symbol_is_refused() {
    let mut env = Env::new();
    let table = RoleTable::new(vec![ArrayRole {
        array_sort: env.array,
        index_sort: env.index,
        element_sort: env.element,
        select: env.store, // wrong: the store, arity 3, used as a select
        store: env.store,
    }]);
    let a = env.constant("a", env.array);
    let i = env.constant("i", env.index);
    let e = env.constant("e", env.element);
    let written = env.store_term(a, i, e);
    let left = env.select_term(written, i);
    let instance = env.equal(left, e);
    refused_kind(
        run(&env, &[], &[], &[instance], &table, unbounded()),
        RefusalKind::RoleTableMismatch,
    );
}

#[test]
fn other_index_with_a_mismatched_index_pair_is_refused() {
    let mut env = Env::new();
    let a = env.constant("a", env.array);
    let i = env.constant("i", env.index);
    let j = env.constant("j", env.index);
    let k = env.constant("k", env.index);
    let e = env.constant("e", env.element);
    let written = env.store_term(a, i, e);
    let left = env.select_term(written, j);
    let right = env.select_term(a, j);
    let select_eq = env.equal(left, right);
    let bad_index = env.equal(i, k);
    let instance = env.or(bad_index, select_eq);
    refused_kind(
        run(&env, &[], &[], &[instance], &env.table(), unbounded()),
        RefusalKind::NotAnInstance,
    );
}

#[test]
fn same_index_with_a_different_read_index_is_refused() {
    let mut env = Env::new();
    let a = env.constant("a", env.array);
    let i = env.constant("i", env.index);
    let j = env.constant("j", env.index);
    let e = env.constant("e", env.element);
    let written = env.store_term(a, i, e);
    let left = env.select_term(written, j);
    let instance = env.equal(left, e);
    refused_kind(
        run(&env, &[], &[], &[instance], &env.table(), unbounded()),
        RefusalKind::NotAnInstance,
    );
}

#[test]
fn extensionality_with_different_select_indices_is_refused() {
    let mut env = Env::new();
    let a = env.constant("a", env.array);
    let b = env.constant("b", env.array);
    let w1 = env.constant("w1", env.index);
    let w2 = env.constant("w2", env.index);
    let left = env.select_term(a, w1);
    let right = env.select_term(b, w2);
    let eq = env.equal(left, right);
    let negated = env.not(eq);
    let arrays = env.equal(a, b);
    let instance = env.or(arrays, negated);
    refused_kind(
        run(&env, &[], &[], &[instance], &env.table(), unbounded()),
        RefusalKind::NotAnInstance,
    );
}

// ---------------------------------------------------------------------------
// Deep cases.

#[test]
fn one_hundred_thousand_other_index_instances_over_a_shared_chain() {
    let start = Instant::now();
    let mut env = Env::new();
    let base = env.constant("base", env.array);
    let e = env.constant("e", env.element);
    let mut chain = base;
    for k in 0..300usize {
        let index = env.constant(&format!("ci{k}"), env.index);
        chain = env.store_term(chain, index, e);
    }
    let write_index = env.constant("wif", env.index);
    let written = env.store_term(chain, write_index, e);
    let mut finals = Vec::with_capacity(100_001);
    finals.push(env.false_term());
    for k in 0..100_000usize {
        let j = env.constant(&format!("cj{k}"), env.index);
        let left = env.select_term(written, j);
        let right = env.select_term(chain, j);
        let select_eq = env.equal(left, right);
        let index_eq = env.equal(write_index, j);
        finals.push(env.or(index_eq, select_eq));
    }
    let originals = vec![finals[0]];
    let verdict = run(
        &env,
        &originals,
        &[],
        &finals,
        &env.table(),
        InstanceBudget { nodes: 2_000_000 },
    );
    let elapsed = start.elapsed();
    println!("deep shared chain: {elapsed:?} for 100000 instances over a 300-store chain");
    accepted(verdict, 0, 100_000, 0);
}

#[test]
fn ten_thousand_deep_chain_matches_on_a_small_stack() {
    let handle = std::thread::Builder::new()
        .name("array-match-small-stack".into())
        .stack_size(256 * 1024)
        .spawn(move || {
            let mut env = Env::new();
            let base = env.constant("base", env.array);
            let e = env.constant("e", env.element);
            let mut chain = base;
            for k in 0..10_000usize {
                let index = env.constant(&format!("ci{k}"), env.index);
                chain = env.store_term(chain, index, e);
            }
            let b = env.constant("b", env.array);
            let w = env.constant("w", env.index);
            let left = env.select_term(chain, w);
            let right = env.select_term(b, w);
            let eq = env.equal(left, right);
            let negated = env.not(eq);
            let arrays = env.equal(chain, b);
            let instance = env.or(arrays, negated);
            let control = CheckControl::new(&CheckLimits::default());
            match_array_instances(
                &env.ctx,
                &[],
                &[],
                &[instance],
                &env.table(),
                InstanceBudget::unbounded(),
                &control,
            )
        })
        .expect("spawn small-stack thread");
    let verdict = handle.join().expect("small-stack thread completed");
    accepted(verdict, 0, 0, 1);
}

#[test]
fn an_exhausted_node_budget_is_incomplete() {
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
    let instance = env.or(index_eq, select_eq);
    // The budget is too small to finish reading the instance's shape.
    let verdict = run(
        &env,
        &[],
        &[],
        &[instance],
        &env.table(),
        InstanceBudget { nodes: 1 },
    );
    assert_incomplete(verdict);
}

#[test]
fn an_already_stopped_control_is_stopped_not_incomplete() {
    let mut env = Env::new();
    let a = env.constant("a", env.array);
    let i = env.constant("i", env.index);
    let e = env.constant("e", env.element);
    let written = env.store_term(a, i, e);
    let left = env.select_term(written, i);
    let instance = env.equal(left, e);
    // A control that is already timed out, with an unbounded budget.
    let limits = CheckLimits {
        timeout: Some(std::time::Duration::ZERO),
        ..CheckLimits::default()
    };
    let control = CheckControl::new(&limits);
    let verdict = run_with_control(
        &env,
        &[],
        &[],
        &[instance],
        &env.table(),
        unbounded(),
        &control,
    );
    match verdict {
        Verdict::Stopped(reason) => assert_eq!(reason, StopReason::TimedOut),
        other => panic!("expected stopped, got {other:?}"),
    }
}

// ---------------------------------------------------------------------------
// Handles of another context, and the original match's budget and stop polls.

fn boolean_constants(env: &mut Env, count: usize) -> Vec<Term> {
    let boolean = env.ctx.bool_sort();
    (0..count)
        .map(|position| env.constant(&format!("c{position}"), boolean))
        .collect()
}

#[test]
fn an_added_term_of_another_context_is_a_typed_refusal() {
    let env = Env::new();
    let mut other = Env::new();
    let foreign = other.false_term();
    refused_kind(
        run(&env, &[], &[], &[foreign], &env.table(), unbounded()),
        RefusalKind::InvalidHandle,
    );
}

#[test]
fn an_original_of_another_context_beside_a_witness_is_a_typed_refusal() {
    let mut env = Env::new();
    let a = env.constant("a", env.array);
    let b = env.constant("b", env.array);
    let w = env.constant("w", env.index);
    let equal = env.equal(a, b);
    let left = env.select_term(a, w);
    let right = env.select_term(b, w);
    let reads = env.equal(left, right);
    let differ = env.not(reads);
    let instance = env.or(equal, differ);
    let mut other = Env::new();
    let foreign = other.false_term();
    refused_kind(
        run(
            &env,
            &[foreign],
            &[],
            &[foreign, instance],
            &env.table(),
            unbounded(),
        ),
        RefusalKind::InvalidHandle,
    );
}

#[test]
fn the_original_match_charges_each_original_and_final_once() {
    let mut env = Env::new();
    let originals = boolean_constants(&mut env, 3);
    match run(
        &env,
        &originals,
        &[],
        &originals,
        &env.table(),
        InstanceBudget { nodes: 5 },
    ) {
        Verdict::Incomplete { bound, operation } => {
            assert_eq!(bound, InstanceBound::Nodes);
            assert_eq!(operation, InstanceOperation::OriginalMatch);
        }
        other => panic!("expected incomplete, got {other:?}"),
    }
    accepted(
        run(
            &env,
            &originals,
            &[],
            &originals,
            &env.table(),
            InstanceBudget { nodes: 6 },
        ),
        0,
        0,
        0,
    );
}

#[test]
fn the_original_match_polls_the_stop_control_as_it_reads() {
    let mut env = Env::new();
    let originals = boolean_constants(&mut env, 4096);
    let reads = Rc::new(Cell::new(0u64));
    let clock = Rc::clone(&reads);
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
    accepted(
        run_with_control(
            &env,
            &originals,
            &[],
            &originals,
            &env.table(),
            unbounded(),
            &counted,
        ),
        0,
        0,
        0,
    );
    // One poll on entry, then one per 1,024 reads in each of the three passes over the lists.
    assert!(reads.get() >= 13, "{} polls", reads.get());
    let polls = Cell::new(0u64);
    let timed = CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(Duration::from_nanos(2)),
            cancellation: None,
        },
        move || {
            polls.set(polls.get() + 1);
            Duration::from_nanos(polls.get())
        },
    );
    match run_with_control(
        &env,
        &originals,
        &[],
        &originals,
        &env.table(),
        unbounded(),
        &timed,
    ) {
        Verdict::Stopped(reason) => assert_eq!(reason, StopReason::TimedOut),
        other => panic!("expected stopped, got {other:?}"),
    }
}
