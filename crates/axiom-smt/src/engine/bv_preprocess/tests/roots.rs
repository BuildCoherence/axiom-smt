use super::*;
use crate::certify::bv_roots::{self, Action, Error, Root, Rule, Table};
use crate::check_control::{ResourceKind, StopReason};
use crate::engine::bv_compose::{ComposeError, ComposeLimits};
use crate::engine::bv_preprocess::{
    checked_roots::View, compile_input, decide_preprocessed_with_limits, preprocess_with_limit,
};
use crate::engine::ir::BvRootOccurrence;
use std::cell::Cell;
use std::rc::Rc;
use std::time::Duration;

const ROOT_WORK: usize = 100_000;

#[test]
fn frozen_views_preserve_the_context_owned_boolean_sort() {
    use crate::certify::bv_roots::ProblemView;

    let mut fx = Fx::new(&[("x", W)]);
    let x = fx.var("x");
    let one = fx.const_(1);
    let equality = fx.equal(x, one);
    let original = fx.finish(&[equality]);
    assert_eq!(original.bool_sort(), fx.context.bool_sort());
    assert_eq!(View(&original).bool_sort(), fx.context.bool_sort());
    let (target, record) = prepared(&original);
    assert_eq!(target.bool_sort(), original.bool_sort());
    compile_input(&original, &target, &record, &control(), ROOT_WORK).unwrap();
}

fn prepared(original: &BvProblem) -> (BvProblem, SubstitutionRecord) {
    match crate::engine::bv_preprocess::preprocess_roots(original, &control(), ROOT_WORK).unwrap() {
        PreprocessOutcome::Transformed(target, record) => (target, record),
        PreprocessOutcome::Unsat => panic!("normalization must not decide UNSAT"),
    }
}

fn nested() -> (BvProblem, IrId, IrId, IrId, IrId, IrId, IrId) {
    let mut fx = Fx::new(&[("x", W)]);
    let x = fx.var("x");
    let one = fx.const_(1);
    let two = fx.const_(2);
    let p = fx.equal(x, one);
    let q = fx.equal(x, two);
    let yes = fx.bconst(true);
    let no = fx.bconst(false);
    let shared = fx.and(p, q);
    let inner = fx.and(yes, shared);
    let outer = fx.and(inner, no);
    let frozen = fx.finish(&[outer, shared, shared, p]);
    let original = frozen
        .with_roots(
            [11, 31, 71, 101]
                .into_iter()
                .zip([outer, shared, shared, p])
                .map(|(ordinal, node)| BvRootOccurrence { ordinal, node })
                .collect(),
            &control(),
        )
        .unwrap();
    (original, p, q, yes, no, shared, outer)
}

#[test]
fn producer_records_original_occurrences_and_paths_separately_from_dense_targets() {
    let (original, p, q, yes, no, shared, outer) = nested();
    let (target, record) = prepared(&original);
    let expected = [
        (11, outer, vec![0, 0], yes, Action::DropTrue),
        (11, outer, vec![0, 1, 0], p, Action::Keep),
        (11, outer, vec![0, 1, 1], q, Action::Keep),
        (11, outer, vec![1], no, Action::Keep),
        (31, shared, vec![0], p, Action::Keep),
        (31, shared, vec![1], q, Action::Keep),
        (71, shared, vec![0], p, Action::Keep),
        (71, shared, vec![1], q, Action::Keep),
        (101, p, vec![], p, Action::Keep),
    ];
    assert_eq!(record.roots.len(), expected.len());
    for (step, (ordinal, node, path, leaf, action)) in record.roots.iter().zip(expected) {
        assert_eq!(step.original, Root { ordinal, node });
        assert_eq!(
            step.rule,
            if path.is_empty() {
                Rule::OriginalRoot
            } else {
                Rule::ConjunctElimination
            }
        );
        assert_eq!(step.path, path);
        assert_eq!(step.leaf, leaf);
        assert_eq!(step.action, action);
    }
    let expected: Vec<_> = [p, q, no, p, q, p, q, p]
        .into_iter()
        .enumerate()
        .map(|(ordinal, node)| BvRootOccurrence {
            ordinal: u32::try_from(ordinal).unwrap(),
            node,
        })
        .collect();
    assert_eq!(target.roots(), expected);
    assert!(std::ptr::eq(
        compile_input(&original, &target, &record, &control(), ROOT_WORK).unwrap(),
        &target
    ));
}

#[test]
fn compile_input_rejects_a_missing_root_record() {
    let (original, ..) = nested();
    let (target, mut record) = prepared(&original);
    record.roots.pop();
    assert!(matches!(
        compile_input(&original, &target, &record, &control(), ROOT_WORK),
        Err(ComposeError::RootNormalization(Error::InvalidRecord))
    ));
}

#[test]
fn compile_input_rejects_a_foreign_original_occurrence() {
    let (original, ..) = nested();
    let (target, mut record) = prepared(&original);
    record.roots[0].original.ordinal = 999;
    assert!(matches!(
        compile_input(&original, &target, &record, &control(), ROOT_WORK),
        Err(ComposeError::RootNormalization(Error::InvalidRecord))
    ));
}

#[test]
fn compile_input_rejects_a_wrong_conjunction_path() {
    let (original, ..) = nested();
    let (target, mut record) = prepared(&original);
    record.roots[0].path = vec![0, 2].into();
    assert!(matches!(
        compile_input(&original, &target, &record, &control(), ROOT_WORK),
        Err(ComposeError::RootNormalization(Error::InvalidRecord))
    ));
}

#[test]
fn accepted_engine_view_rejects_another_original_in_the_same_epoch() {
    let (original, p, ..) = nested();
    let (target, record) = prepared(&original);
    let ctl = control();
    let accepted = bv_roots::check(
        View(&original),
        View(&target),
        &record.roots,
        &ctl,
        ROOT_WORK,
    )
    .unwrap();
    let another = original
        .with_roots(
            vec![BvRootOccurrence {
                ordinal: 11,
                node: p,
            }],
            &ctl,
        )
        .unwrap();
    assert_eq!(another.epoch(), original.epoch());
    assert!(matches!(
        accepted.bind(View(&another), View(&target), &ctl, ROOT_WORK),
        Err(Error::Changed(Table::Roots))
    ));
}

#[test]
fn accepted_engine_view_rejects_a_swapped_compile_target() {
    let (original, p, ..) = nested();
    let (target, record) = prepared(&original);
    let ctl = control();
    let accepted = bv_roots::check(
        View(&original),
        View(&target),
        &record.roots,
        &ctl,
        ROOT_WORK,
    )
    .unwrap();
    let swapped = original
        .with_roots(
            vec![BvRootOccurrence {
                ordinal: 0,
                node: p,
            }],
            &ctl,
        )
        .unwrap();
    assert!(matches!(
        accepted.bind(View(&original), View(&swapped), &ctl, ROOT_WORK),
        Err(Error::Changed(Table::Roots))
    ));
    assert!(matches!(
        compile_input(&original, &swapped, &record, &ctl, ROOT_WORK),
        Err(ComposeError::RootNormalization(Error::InvalidTarget))
    ));
}

#[test]
fn flatten_only_keeps_definitions_and_embedded_atoms_unchanged() {
    let mut fx = Fx::new(&[("x", W), ("y", W)]);
    let x = fx.var("x");
    let y = fx.var("y");
    let one = fx.const_(1);
    let definition = fx.equal(x, one);
    let alias = fx.equal(y, x);
    let atom = fx.ult(x, one);
    let negated = fx.not(atom);
    let clause = fx
        .arena
        .intern_ground(Operator::Or, fx.context.bool_sort(), &[negated, alias])
        .unwrap();
    let conjunction = fx.and(definition, alias);
    let original = fx.finish(&[conjunction, atom, clause]);
    let (target, record) = prepared(&original);
    assert!(record.steps.is_empty());
    assert_eq!(
        record.value_source,
        (0..original.nodes().len()).collect::<Vec<_>>()
    );
    assert_eq!(target.epoch(), original.epoch());
    assert_eq!(target.nodes(), original.nodes());
    assert_eq!(target.widths(), original.widths());
    assert_eq!(target.atoms(), original.atoms());
    assert_eq!(
        target
            .roots()
            .iter()
            .map(|root| root.node)
            .collect::<Vec<_>>(),
        [definition, alias, atom, clause]
    );
    assert!(target
        .nodes()
        .iter()
        .any(|node| node.id == clause && node.arguments.as_ref() == [negated, alias]));
    compile_input(&original, &target, &record, &control(), ROOT_WORK).unwrap();
}

fn shared_false_problem() -> BvProblem {
    let mut fx = Fx::new(&[]);
    let mut root = fx.bconst(false);
    for _ in 0..4096 {
        root = fx.and(root, root);
    }
    fx.finish(&[root])
}

#[test]
fn zero_root_work_cannot_publish_even_an_empty_normalization() {
    let mut fx = Fx::new(&[]);
    let original = fx.finish(&[]);
    assert!(matches!(
        crate::engine::bv_preprocess::passes::normalize(&original, &control(), 0),
        Err(Error::WorkLimit { limit: 0 })
    ));
    let (roots, records) =
        crate::engine::bv_preprocess::passes::normalize(&original, &control(), 1).unwrap();
    assert!(roots.is_empty() && records.is_empty());
}

#[test]
fn shared_conjunction_work_exhaustion_cannot_publish_early_unsat() {
    let original = shared_false_problem();
    let limit = 50_000;
    let reason = StopReason::ResourceExhausted(ResourceKind::Steps);
    assert!(matches!(
        preprocess_with_limit(&original, &control(), limit),
        Err(ComposeError::Stopped(found)) if found == reason
    ));
    let mut limits = ComposeLimits::for_budget(&budget());
    limits.max_nodes = limit;
    assert_eq!(
        decide_preprocessed_with_limits(&original, &budget(), &limits, &control())
            .unwrap()
            .0,
        BvOutcome::Unknown(reason)
    );
}

fn timed(after: usize) -> CheckControl {
    let polls = Rc::new(Cell::new(0));
    CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(Duration::from_secs(1)),
            ..CheckLimits::default()
        },
        move || {
            let count = polls.get();
            polls.set(count + 1);
            if count >= after {
                Duration::from_secs(1)
            } else {
                Duration::ZERO
            }
        },
    )
}

#[test]
fn shared_conjunction_timeout_cannot_publish_early_unsat() {
    let original = shared_false_problem();
    assert!(matches!(
        preprocess_with_limit(&original, &timed(40_000), ROOT_WORK),
        Err(ComposeError::Stopped(StopReason::TimedOut))
    ));
    assert_eq!(
        decide_preprocessed_with_limits(
            &original,
            &budget(),
            &ComposeLimits::for_budget(&budget()),
            &timed(40_000),
        )
        .unwrap()
        .0,
        BvOutcome::Unknown(StopReason::TimedOut)
    );
}
