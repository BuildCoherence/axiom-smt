use super::*;
use crate::check_control::{ProducerFailure, StopReason};
use crate::engine::bv_compose::{ComposeLimits, DecodedNode};
use crate::engine::bv_preprocess::passes::*;
use crate::engine::bv_preprocess::reconstruction::{bits_to_word, build_eval_problem};
use crate::engine::bv_preprocess::{decide_preprocessed_with_limits, Walk};
use crate::engine::hash::FxHashSet;
use crate::query::CancellationToken;
use std::cell::Cell;
use std::rc::Rc;
use std::time::Duration;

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

fn large() -> (BvProblem, IrId, IrId) {
    let mut fx = Fx::new(&[("x", W)]);
    let x = fx.var("x");
    let one = fx.const_(1);
    let mut sum = x;
    for _ in 0..600 {
        sum = fx.add(sum, one);
    }
    let eq = fx.equal(sum, one);
    (fx.finish(&vec![eq; 1024]), x, sum)
}

fn candidate(problem: &BvProblem) -> Candidate {
    Candidate {
        nodes: problem
            .nodes()
            .iter()
            .map(|node| DecodedNode {
                source: node.id,
                width: node.width.map(|w| w.get()),
                bits: vec![false; usize::try_from(node.width.map_or(1, |w| w.get())).unwrap()],
            })
            .collect(),
    }
}

#[test]
fn flatten_polls_inside_large_root_walk() {
    let (problem, _, _) = large();
    let ctl = timed(3);
    assert_eq!(
        flatten_roots(&problem, &mut Walk::new(&ctl)),
        Err(StopReason::TimedOut)
    );
}

#[test]
fn definition_selection_polls_inside_large_input() {
    let (problem, _, _) = large();
    let ctl = timed(3);
    assert!(matches!(
        find_definitions(&problem, problem.roots(), &mut Walk::new(&ctl)),
        Err(StopReason::TimedOut)
    ));
}

#[test]
fn occurs_polls_inside_deep_rhs() {
    let (problem, x, rhs) = large();
    let ctl = control();
    let pos = positions(problem.nodes(), &mut Walk::new(&ctl)).unwrap();
    let stopped = timed(3);
    assert_eq!(
        occurs(x, rhs, problem.nodes(), &pos, &mut Walk::new(&stopped)),
        Err(StopReason::TimedOut)
    );
}

#[test]
fn cycle_walk_polls_inside_deep_rhs() {
    let (problem, x, rhs) = large();
    let ctl = control();
    let pos = positions(problem.nodes(), &mut Walk::new(&ctl)).unwrap();
    let stopped = timed(3);
    assert_eq!(
        substitutes_into_its_own_definition(
            x,
            rhs,
            &FxHashMap::default(),
            problem.nodes(),
            &pos,
            &mut Walk::new(&stopped)
        ),
        Err(StopReason::TimedOut)
    );
}

#[test]
fn substitution_selection_polls_even_for_duplicate_definitions() {
    let (problem, x, _) = large();
    let ctl = control();
    let pos = positions(problem.nodes(), &mut Walk::new(&ctl)).unwrap();
    let definitions: Vec<_> = (0..1024)
        .map(|ordinal| Definition {
            ordinal,
            variable: x,
            rhs: x,
        })
        .collect();
    let stopped = timed(3);
    assert!(matches!(
        build_substitution(
            &definitions,
            problem.nodes(),
            &pos,
            &mut Walk::new(&stopped)
        ),
        Err(StopReason::TimedOut)
    ));
}

#[test]
fn embedded_selection_polls_inside_large_root_list() {
    let (problem, _, _) = large();
    let ctl = control();
    let pos = positions(problem.nodes(), &mut Walk::new(&ctl)).unwrap();
    let stopped = timed(3);
    assert!(matches!(
        find_embedded(&problem, &pos, &mut Walk::new(&stopped)),
        Err(FoldFailure::Stopped(StopReason::TimedOut))
    ));
}

#[test]
fn fold_polls_before_finishing_large_root_list() {
    let (problem, _, _) = large();
    let stopped = timed(3);
    assert_eq!(
        fold_boolean_roots(&problem, &mut Walk::new(&stopped)),
        Err(FoldFailure::Stopped(StopReason::TimedOut))
    );
}

#[test]
fn ir_substitution_returns_the_typed_stop_without_cycle_fallback() {
    let (problem, _, _) = large();
    let stopped = timed(3);
    assert!(matches!(
        problem.substitute(&FxHashMap::default(), &FxHashSet::default(), &stopped),
        Err(ProducerFailure::Stopped(StopReason::TimedOut))
    ));
}

#[test]
fn identity_substitution_polls_the_image_loop() {
    let (problem, _, _) = large();
    let polls = Rc::new(Cell::new(0));
    let count = Rc::clone(&polls);
    let measured = CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(Duration::from_secs(1)),
            ..CheckLimits::default()
        },
        move || {
            count.set(count.get() + 1);
            Duration::ZERO
        },
    );
    problem
        .with_roots(problem.roots().to_vec(), &measured)
        .unwrap();
    Walk::new(&measured).copy(problem.roots()).unwrap();
    // The deadline admits entry and all snapshot polls, but requires image-loop polling to expire.
    let stopped = timed(polls.get() + 1);
    assert!(matches!(
        problem.substitute(&FxHashMap::default(), &FxHashSet::default(), &stopped),
        Err(ProducerFailure::Stopped(StopReason::TimedOut))
    ));
}

#[test]
fn ir_root_snapshot_polls_node_and_argument_copies() {
    let (problem, _, _) = large();
    let stopped = timed(3);
    assert!(matches!(
        problem.with_roots(Vec::new(), &stopped),
        Err(StopReason::TimedOut)
    ));
}

#[test]
fn ir_constant_snapshot_polls_node_and_argument_copies() {
    let (problem, _, _) = large();
    let stopped = timed(3);
    assert!(matches!(
        problem.with_boolean_constants(&stopped),
        Err(StopReason::TimedOut)
    ));
}

#[test]
fn reconstruction_polls_inside_model_copy() {
    let (problem, _, _) = large();
    let model = candidate(&problem);
    let record = SubstitutionRecord {
        steps: Vec::new(),
        value_source: (0..problem.nodes().len()).collect(),
        #[cfg(feature = "certify")]
        roots: Vec::new(),
        #[cfg(feature = "certify")]
        rewrites: None,
    };
    let stopped = timed(3);
    assert!(matches!(
        reconstruct(&problem, &problem, &model, &record, &stopped),
        Err(StopReason::TimedOut)
    ));
}

#[test]
fn evaluator_mapping_polls_before_independent_evaluation() {
    let (problem, _, _) = large();
    let model = candidate(&problem);
    let stopped = timed(3);
    assert!(matches!(
        build_eval_problem(&problem, &model, &stopped),
        Err(StopReason::TimedOut)
    ));
}

#[test]
fn wide_word_reconstruction_polls_inside_bit_loop() {
    let stopped = timed(3);
    assert!(matches!(
        bits_to_word(1024, &vec![true; 1024], &mut Walk::new(&stopped)),
        Err(StopReason::TimedOut)
    ));
}

#[test]
fn both_decision_entries_normalize_preprocessing_stops_to_unknown() {
    let mut fx = Fx::new(&[("x", W)]);
    let falsehood = fx.bconst(false);
    let problem = fx.finish(&vec![falsehood; 1024]);
    let token = CancellationToken::new();
    token.cancel();
    let cancelled = CheckControl::new(&CheckLimits {
        cancellation: Some(token),
        ..CheckLimits::default()
    });
    for ctl in [cancelled, timed(3)] {
        let reason = if ctl.poll() == Err(StopReason::Cancelled) {
            StopReason::Cancelled
        } else {
            StopReason::TimedOut
        };
        assert_eq!(
            decide_preprocessed(&problem, &budget(), &ctl).unwrap(),
            BvOutcome::Unknown(reason)
        );
        assert_eq!(
            decide_preprocessed_with_limits(
                &problem,
                &budget(),
                &ComposeLimits::for_budget(&budget()),
                &ctl
            )
            .unwrap()
            .0,
            BvOutcome::Unknown(reason)
        );
    }
}
