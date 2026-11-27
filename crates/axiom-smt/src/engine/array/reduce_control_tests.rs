use std::collections::{BTreeMap, BTreeSet};

use crate::check_control::{CheckControl, StopReason};
use crate::query::{CancellationToken, CheckLimits};
use crate::term::{Context, Operator, Term};

use super::admit::admit;
use super::reduce::{reduce, ArrayReduction};
use super::reduce_tests::{reachable, run, verify};
use super::test_support::{constant, roles, small_stack, Fixture};
use super::{ArrayBound, ArrayBudget, ArrayOperation, ArrayRefusal};

fn shape(f: &Fixture, roots: &[Term]) -> super::AdmittedShape {
    admit(
        &f.context,
        roots,
        &[],
        &[f.roles],
        &ArrayBudget::default(),
        &CheckControl::new(&CheckLimits::default()),
    )
    .unwrap()
}

#[test]
fn reduction_at_the_exact_bound_succeeds_and_one_over_returns_no_partial_list() {
    let mut f = Fixture::new();
    let store = f.store(f.a, f.i);
    let equality = f.context.equal(store, f.b).unwrap();
    let shape = shape(&f, &[equality]);
    assert_eq!(shape.instances, 3);
    let before = f.context.storage_stats();
    let result = reduce(
        &mut f.context,
        &shape,
        &ArrayBudget {
            lemmas: 3,
            ..ArrayBudget::default()
        },
        &CheckControl::new(&CheckLimits::default()),
    )
    .unwrap();
    assert_eq!(result.lemmas.len(), 3);
    verify(&f.context, &[equality], &shape, &result);
    assert_eq!(
        f.context.storage_stats().live_declarations,
        before.live_declarations + 1
    );
    let before = f.context.storage_stats();
    assert_eq!(
        reduce(
            &mut f.context,
            &shape,
            &ArrayBudget {
                lemmas: 2,
                ..ArrayBudget::default()
            },
            &CheckControl::new(&CheckLimits::default())
        ),
        Err(ArrayRefusal::Incomplete {
            bound: ArrayBound::Lemmas,
            operation: ArrayOperation::InstanceCount
        })
    );
    assert_eq!(f.context.storage_stats(), before);
}

#[test]
fn reduction_rechecks_the_node_bound_before_adding_declarations() {
    let mut f = Fixture::new();
    let equality = f.context.equal(f.a, f.b).unwrap();
    let shape = shape(&f, &[equality]);
    let before = f.context.storage_stats();
    assert_eq!(
        reduce(
            &mut f.context,
            &shape,
            &ArrayBudget {
                nodes: shape.nodes - 1,
                ..ArrayBudget::default()
            },
            &CheckControl::new(&CheckLimits::default())
        ),
        Err(ArrayRefusal::Incomplete {
            bound: ArrayBound::Nodes,
            operation: ArrayOperation::Admission
        })
    );
    assert_eq!(f.context.storage_stats(), before);
}

#[test]
fn stopped_reduction_precedes_all_bounds_and_adds_no_declarations() {
    let mut f = Fixture::new();
    let equality = f.context.equal(f.a, f.b).unwrap();
    let shape = shape(&f, &[equality]);
    let token = CancellationToken::new();
    token.cancel();
    let control = CheckControl::new(&CheckLimits {
        timeout: None,
        cancellation: Some(token),
    });
    let before = f.context.storage_stats();
    assert_eq!(
        reduce(
            &mut f.context,
            &shape,
            &ArrayBudget {
                nodes: 0,
                lemmas: 0
            },
            &control
        ),
        Err(ArrayRefusal::Stopped(StopReason::Cancelled))
    );
    assert_eq!(f.context.storage_stats(), before);
}

#[test]
fn stop_during_construction_returns_no_list_and_leaves_the_fresh_declaration() {
    let mut f = Fixture::new();
    let store = f.store(f.a, f.i);
    let equality = f.context.equal(store, f.b).unwrap();
    let shape = shape(&f, &[equality]);
    let calls = std::cell::Cell::new(0);
    let control = CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(std::time::Duration::from_secs(1)),
            cancellation: None,
        },
        move || {
            calls.set(calls.get() + 1);
            if calls.get() < 7 {
                std::time::Duration::ZERO
            } else {
                std::time::Duration::from_secs(1)
            }
        },
    );
    let before = f.context.storage_stats();
    assert_eq!(
        reduce(&mut f.context, &shape, &ArrayBudget::default(), &control),
        Err(ArrayRefusal::Stopped(StopReason::TimedOut))
    );
    assert_eq!(
        f.context.storage_stats().live_declarations,
        before.live_declarations + 1
    );
    assert_eq!(f.context.storage_stats().live_terms, before.live_terms + 1);
}

#[test]
fn stop_at_the_final_poll_cannot_publish_a_complete_list() {
    let mut f = Fixture::new();
    let store = f.store(f.a, f.i);
    let equality = f.context.equal(store, f.b).unwrap();
    let shape = shape(&f, &[equality]);
    let calls = std::cell::Cell::new(0);
    let control = CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(std::time::Duration::from_secs(1)),
            cancellation: None,
        },
        move || {
            calls.set(calls.get() + 1);
            if calls.get() < 11 {
                std::time::Duration::ZERO
            } else {
                std::time::Duration::from_secs(1)
            }
        },
    );
    assert_eq!(
        reduce(&mut f.context, &shape, &ArrayBudget::default(), &control),
        Err(ArrayRefusal::Stopped(StopReason::TimedOut))
    );
}

#[test]
fn ten_thousand_deep_store_chain_reduces_on_a_small_stack() {
    small_stack(|| {
        let mut f = Fixture::new();
        let mut term = f.a;
        for _ in 0..10_000 {
            term = f.store(term, f.i);
        }
        let (shape, result) = run(&mut f.context, &[term], &[], &[f.roles]);
        assert_eq!(shape.arrays[0].stores.len(), 10_000);
        assert_eq!(shape.instances, 10_000);
        assert_eq!(verify(&f.context, &[term], &shape, &result), (0, 10_000, 0));
        assert!(result.witnesses.is_empty());
    });
}

#[test]
fn repeated_reductions_add_three_disjoint_declarations_even_with_name_collisions() {
    let mut f = Fixture::new();
    let original = constant(&mut f.context, "__array_w0", f.roles.index);
    let read = f.select(f.a, original);
    let value = f.context.equal(read, f.e).unwrap();
    let distinct = f.context.distinct(&[f.a, f.b, f.c]).unwrap();
    let roots = [value, distinct];
    let shape = shape(&f, &roots);
    let before = f.context.storage_stats().live_declarations;
    let first = reduce(
        &mut f.context,
        &shape,
        &ArrayBudget::default(),
        &CheckControl::new(&CheckLimits::default()),
    )
    .unwrap();
    assert_eq!(f.context.storage_stats().live_declarations - before, 3);
    let before = f.context.storage_stats().live_declarations;
    let second = reduce(
        &mut f.context,
        &shape,
        &ArrayBudget::default(),
        &CheckControl::new(&CheckLimits::default()),
    )
    .unwrap();
    assert_eq!(f.context.storage_stats().live_declarations - before, 3);
    let first_ids = first
        .witnesses
        .iter()
        .map(|w| w.declaration.identity_key())
        .collect::<BTreeSet<_>>();
    let second_ids = second
        .witnesses
        .iter()
        .map(|w| w.declaration.identity_key())
        .collect::<BTreeSet<_>>();
    assert!(first_ids.is_disjoint(&second_ids));
    verify(&f.context, &roots, &shape, &first);
    verify(&f.context, &roots, &shape, &second);
    println!("two reductions: declarations added=3 each; witnesses disjoint");
}

fn display(context: &Context, roots: &[Term]) -> Vec<String> {
    let mut rendered: BTreeMap<_, String> = BTreeMap::new();
    for key in reachable(context, roots) {
        let view = context.term(Term::from_identity_key(key)).unwrap();
        let label = match view.operator {
            Operator::Apply(symbol) => {
                let declaration = context.declaration(symbol).unwrap();
                format!(
                    "{}:{}",
                    declaration.name,
                    context
                        .sort_name(declaration.result)
                        .unwrap()
                        .unwrap_or("Bool")
                )
            }
            operator => format!("{operator:?}"),
        };
        let children = view
            .arguments()
            .map(|t| rendered.get(&t.identity_key()).unwrap().clone())
            .collect::<Vec<String>>()
            .join(" ");
        rendered.insert(key, format!("({label} {children})"));
    }
    roots
        .iter()
        .map(|t| rendered[&t.identity_key()].clone())
        .collect()
}

fn reordered(reverse: bool) -> (Context, Vec<Term>, ArrayReduction) {
    let mut f = Fixture::new();
    let mut table = vec![f.roles];
    let first = f.store(f.a, f.i);
    let mut comparisons = vec![(first, f.b)];
    for number in 1..3 {
        let array = f.context.fresh_sort(format!("A{number}")).unwrap();
        let index = f.context.fresh_sort(format!("I{number}")).unwrap();
        let role = roles(&mut f.context, array, index, f.roles.element);
        let a = constant(&mut f.context, &format!("a{number}"), array);
        let b = constant(&mut f.context, &format!("b{number}"), array);
        let i = constant(&mut f.context, &format!("i{number}"), index);
        let store = f.context.apply(role.store, &[a, i, f.e]).unwrap();
        comparisons.push((store, b));
        table.push(role);
    }
    if reverse {
        comparisons.reverse();
    }
    let roots = comparisons
        .iter()
        .map(|&(a, b)| f.context.equal(a, b).unwrap())
        .collect::<Vec<_>>();
    if reverse {
        table.reverse();
    }
    let (_, result) = run(&mut f.context, &roots, &[], &table);
    (f.context, roots, result)
}

#[test]
fn canonical_order_ignores_context_assertion_insertion_order() {
    let (context, _, first) = reordered(false);
    let terms = first.lemmas.iter().map(|l| l.term).collect::<Vec<_>>();
    let expected = display(&context, &terms);
    let expected_names = first
        .witnesses
        .iter()
        .map(|w| context.declaration(w.declaration).unwrap().name.to_owned())
        .collect::<Vec<_>>();
    for reverse in [true, false].into_iter().cycle().take(12) {
        let (context, _, result) = reordered(reverse);
        let terms = result.lemmas.iter().map(|l| l.term).collect::<Vec<_>>();
        assert_eq!(display(&context, &terms), expected);
        assert_eq!(
            result
                .witnesses
                .iter()
                .map(|w| context.declaration(w.declaration).unwrap().name.to_owned())
                .collect::<Vec<_>>(),
            expected_names
        );
    }
    println!("order: ordered structural terms with sort names, and witness display names identical across 13 contexts");
}

#[test]
fn an_empty_shape_adds_no_terms_or_declarations() {
    let mut f = Fixture::new();
    let shape = shape(&f, &[]);
    let before = f.context.storage_stats();
    let result = reduce(
        &mut f.context,
        &shape,
        &ArrayBudget::default(),
        &CheckControl::new(&CheckLimits::default()),
    )
    .unwrap();
    assert_eq!(result.instances, 0);
    assert!(result.lemmas.is_empty() && result.witnesses.is_empty());
    assert_eq!(f.context.storage_stats(), before);
}

#[test]
#[should_panic(expected = "assertion `left == right` failed")]
fn inconsistent_admitted_instance_count_is_an_internal_error() {
    let mut f = Fixture::new();
    let equality = f.context.equal(f.a, f.b).unwrap();
    let mut shape = shape(&f, &[equality]);
    shape.instances += 1;
    let _ = reduce(
        &mut f.context,
        &shape,
        &ArrayBudget::default(),
        &CheckControl::new(&CheckLimits::default()),
    );
}
