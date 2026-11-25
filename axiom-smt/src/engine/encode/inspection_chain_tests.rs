use super::*;
use crate::engine::artifact::inspection_differential::Guard;

#[test]
fn inspection_pass_matches_fresh_on_searched_mutating_repeat() {
    let comparison = Guard::start();
    current_readiness_mutating_repeat(None);
    let counts = comparison.counts();
    assert!(counts.passes >= 5);
    assert!(counts.roots > 1000);
    assert!(counts.visits > 1000);
}

#[test]
fn inspection_pass_matches_fresh_on_append_normalization_and_recaptured_pop() {
    let comparison = Guard::start();
    checked_pop_replays_reasoned_normalization_and_second_search_delta();
    let counts = comparison.counts();
    assert!(counts.passes >= 10);
    assert!(counts.roots > 100);
    assert!(counts.visits > 100);
}

#[test]
fn inspection_pass_matches_fresh_on_searched_theory_repeat() {
    let comparison = Guard::start();
    warm_repeat_model(&diag15_script(3), false, false);
    let counts = comparison.counts();
    assert!(counts.passes >= 5);
    assert!(counts.roots > 20);
}

#[test]
fn checked_readiness_fault_still_runs_its_test_candidate_census() {
    current_readiness_quiet_refusal(1, 0);
    OBSERVATION.with(|state| assert_eq!(state.borrow().readiness_copies, 1));
}

#[test]
fn ancestry_matches_private_on_searched_mutating_repeat() {
    let comparison = crate::engine::artifact::ancestry_differential::Guard::start();
    current_readiness_mutating_repeat(None);
    assert!(comparison.roots() > 1000);
}

#[test]
fn ancestry_matches_private_on_append_normalization_and_recaptured_pop() {
    let comparison = crate::engine::artifact::ancestry_differential::Guard::start();
    checked_pop_replays_reasoned_normalization_and_second_search_delta();
    assert!(comparison.roots() > 100);
}

#[test]
fn ancestry_matches_private_on_searched_theory_repeat() {
    let comparison = crate::engine::artifact::ancestry_differential::Guard::start();
    warm_repeat_model(&diag15_script(3), false, false);
    assert!(comparison.roots() > 20);
}

#[test]
fn ancestry_matches_private_on_original_searched_theory_repeat() {
    let comparison = crate::engine::artifact::ancestry_differential::Guard::start();
    warm_repeat_model(include_str!("searched_theory_original.smt2"), false, true);
    assert!(comparison.roots() > 0);
}

#[test]
#[ignore = "compares every searched root after every artifact mutation; run in release"]
fn ancestry_matches_private_after_every_searched_mutation() {
    let comparison = crate::engine::artifact::ancestry_differential::Guard::exhaustive();
    current_readiness_mutating_repeat(None);
    checked_pop_replays_reasoned_normalization_and_second_search_delta();
    warm_repeat_model(&diag15_script(3), false, false);
    let (steps, roots) = comparison.mutation_counts();
    eprintln!("ancestry mutation comparisons steps={steps} roots={roots}");
    assert!(steps > 1000);
    assert!(roots > 100000);
}
