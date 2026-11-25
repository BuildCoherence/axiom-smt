use super::*;
use crate::query::{CancellationToken, CheckLimits};

fn graph(snapshot: &QuerySnapshot, arguments: &[&[usize]]) -> StructuralCapture {
    let mut graph = StructuralCapture::default();
    for children in arguments {
        graph.push_introduction_for_test(IntroductionRecipe::Term {
            sort: snapshot.bool_sort(),
            operator: Operator::BoolConst(true),
            arguments: children
                .iter()
                .copied()
                .map(CapturedTerm::Derived)
                .collect(),
        });
    }
    graph
}

fn provider(graph: &mut StructuralCapture, record: usize) {
    graph.push_introduction_for_test(IntroductionRecipe::Atom {
        variable: Var(record as u32),
        term: CapturedTerm::Derived(0),
    });
}

fn definition(graph: &mut StructuralCapture, direction: DefinitionDirection) {
    graph.push_introduction_for_test(IntroductionRecipe::Definition {
        variable: Var(1),
        term: CapturedTerm::Derived(0),
        direction,
        auxiliaries: Box::new([]),
        clauses: Box::new([]),
        scope: 0,
    });
}

#[test]
fn semantic_interval_uses_both_half_open_endpoints() {
    let interval = SemanticInterval { lower: 3, upper: 7 };
    assert!(!interval.contains(2));
    assert!(interval.contains(3));
    assert!(interval.contains(6));
    assert!(!interval.contains(7));
    let mut intersection = SemanticInterval {
        lower: 1,
        upper: 10,
    };
    intersection.intersect(interval);
    assert_eq!(intersection, interval);
}

#[test]
fn semantic_memo_skips_shared_descendants_and_duplicate_edges() {
    let (_, snapshot, control) =
        super::super::tests::prepared_script("(set-logic QF_UF)(check-sat)");
    let graph = graph(&snapshot, &[&[], &[0, 0], &[0, 1]]);
    let mut closure = NeededRecords::new(&graph, &snapshot, &control).unwrap();
    let visits_before = semantic_observations::work().0;
    closure.semantic_terms(CapturedTerm::Derived(1), 3).unwrap();
    assert_eq!(semantic_observations::work().0 - visits_before, 2);
    let (visits, hits) = semantic_observations::work();
    closure.semantic_terms(CapturedTerm::Derived(2), 3).unwrap();
    let (after_visits, after_hits) = semantic_observations::work();
    assert_eq!(after_visits - visits, 1);
    assert!(after_hits > hits);
    assert_eq!(closure.needed, vec![true, true, true]);
}

#[test]
fn semantic_memo_recomputes_across_first_and_replaced_provider() {
    let (_, snapshot, control) =
        super::super::tests::prepared_script("(set-logic QF_UF)(check-sat)");
    let mut graph = graph(&snapshot, &[&[]]);
    provider(&mut graph, 1);
    provider(&mut graph, 2);
    let mut closure = NeededRecords::new(&graph, &snapshot, &control).unwrap();
    closure.semantic_terms(CapturedTerm::Derived(0), 1).unwrap();
    assert_eq!(
        closure.semantic_intervals[&CapturedTerm::Derived(0)],
        SemanticInterval { lower: 1, upper: 2 }
    );
    closure.semantic_terms(CapturedTerm::Derived(0), 2).unwrap();
    assert_eq!(closure.needed, vec![true, true, false]);
    assert_eq!(
        closure.semantic_intervals[&CapturedTerm::Derived(0)],
        SemanticInterval { lower: 2, upper: 3 }
    );
    closure.semantic_terms(CapturedTerm::Derived(0), 3).unwrap();
    assert_eq!(closure.needed, vec![true, true, true]);
    assert_eq!(
        closure.semantic_intervals[&CapturedTerm::Derived(0)],
        SemanticInterval {
            lower: 3,
            upper: usize::MAX
        }
    );
    let (visits, _) = semantic_observations::work();
    closure.semantic_terms(CapturedTerm::Derived(0), 2).unwrap();
    assert_eq!(semantic_observations::work().0, visits + 1);
}

#[test]
fn semantic_memo_recomputes_when_definition_prefix_changes() {
    let (_, snapshot, control) =
        super::super::tests::prepared_script("(set-logic QF_UF)(check-sat)");
    let mut graph = graph(&snapshot, &[&[]]);
    provider(&mut graph, 1);
    definition(&mut graph, DefinitionDirection::Forward);
    definition(&mut graph, DefinitionDirection::Reverse);
    let mut closure = NeededRecords::new(&graph, &snapshot, &control).unwrap();
    for before in [2, 3, 4, 3, 2] {
        closure
            .semantic_terms(CapturedTerm::Derived(0), before)
            .unwrap();
        assert_eq!(
            closure.semantic_intervals[&CapturedTerm::Derived(0)].lower,
            before
        );
        assert_eq!(
            closure.semantic_intervals[&CapturedTerm::Derived(0)].upper,
            if before == 4 { usize::MAX } else { before + 1 }
        );
    }
    assert!(closure.needed.iter().all(|&needed| needed));
}

#[test]
fn semantic_memo_carries_cached_child_bounds_into_new_parent() {
    let (_, snapshot, control) =
        super::super::tests::prepared_script("(set-logic QF_UF)(check-sat)");
    let mut graph = graph(&snapshot, &[&[], &[0]]);
    provider(&mut graph, 2);
    let mut closure = NeededRecords::new(&graph, &snapshot, &control).unwrap();
    closure.semantic_terms(CapturedTerm::Derived(0), 2).unwrap();
    closure.semantic_terms(CapturedTerm::Derived(1), 2).unwrap();
    assert_eq!(
        closure.semantic_intervals[&CapturedTerm::Derived(1)].upper,
        3
    );
    closure.semantic_terms(CapturedTerm::Derived(1), 3).unwrap();
    assert_eq!(closure.needed, vec![true, true, true]);
    assert_eq!(
        closure.semantic_intervals[&CapturedTerm::Derived(1)].lower,
        3
    );
}

#[test]
fn semantic_memo_does_not_require_non_boolean_provider() {
    let (_, snapshot, control) = super::super::tests::prepared_script("(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(assert (= a b))(check-sat)");
    let root = snapshot.term(snapshot.assertions()[0].term).unwrap();
    let sort = snapshot.term(root.arguments[0]).unwrap().sort;
    let mut graph = StructuralCapture::default();
    graph.push_introduction_for_test(IntroductionRecipe::Term {
        sort,
        operator: Operator::BoolConst(true),
        arguments: Box::new([]),
    });
    provider(&mut graph, 1);
    let mut closure = NeededRecords::new(&graph, &snapshot, &control).unwrap();
    closure.semantic_terms(CapturedTerm::Derived(0), 2).unwrap();
    assert_eq!(closure.needed, vec![true, false]);
    assert_eq!(
        closure.semantic_intervals[&CapturedTerm::Derived(0)],
        SemanticInterval {
            lower: 1,
            upper: usize::MAX
        }
    );
}

#[test]
fn semantic_memo_does_not_reuse_a_later_derived_bound() {
    let (_, snapshot, control) =
        super::super::tests::prepared_script("(set-logic QF_UF)(check-sat)");
    let graph = graph(&snapshot, &[&[], &[0]]);
    let mut closure = NeededRecords::new(&graph, &snapshot, &control).unwrap();
    closure.semantic_terms(CapturedTerm::Derived(1), 2).unwrap();
    assert_eq!(
        closure.semantic_terms(CapturedTerm::Derived(1), 1),
        Err(rejected(ReplayIncompatibility::CyclicRecipe))
    );
    assert!(closure.semantic_intervals.is_empty());
}

#[test]
fn semantic_memo_keeps_active_ancestor_bounds() {
    let (_, snapshot, control) =
        super::super::tests::prepared_script("(set-logic QF_UF)(check-sat)");
    let graph = graph(&snapshot, &[&[1], &[0]]);
    let mut closure = NeededRecords::new(&graph, &snapshot, &control).unwrap();
    closure.semantic_terms(CapturedTerm::Derived(1), 2).unwrap();
    assert_eq!(
        closure.semantic_intervals[&CapturedTerm::Derived(0)].lower,
        2
    );
    assert_eq!(
        closure.semantic_terms(CapturedTerm::Derived(0), 1),
        Err(rejected(ReplayIncompatibility::CyclicRecipe))
    );
    assert!(closure.semantic_intervals.is_empty());
}

#[test]
fn semantic_memo_clears_previous_entries_on_missing_recipe() {
    let (_, snapshot, control) =
        super::super::tests::prepared_script("(set-logic QF_UF)(check-sat)");
    let graph = graph(&snapshot, &[&[]]);
    let mut closure = NeededRecords::new(&graph, &snapshot, &control).unwrap();
    closure.semantic_terms(CapturedTerm::Derived(0), 1).unwrap();
    assert!(!closure.semantic_intervals.is_empty());
    assert_eq!(
        closure.semantic_terms(CapturedTerm::Derived(1), 2),
        Err(rejected(ReplayIncompatibility::MissingRecipe))
    );
    assert!(closure.semantic_intervals.is_empty());
}

#[test]
fn semantic_memo_polls_a_hit_and_clears_on_stop() {
    let (_, snapshot, _) = super::super::tests::prepared_script("(set-logic QF_UF)(check-sat)");
    let token = CancellationToken::new();
    let control = CheckControl::new(&CheckLimits {
        timeout: None,
        cancellation: Some(token.clone()),
    });
    let graph = graph(&snapshot, &[&[]]);
    let mut closure = NeededRecords::new(&graph, &snapshot, &control).unwrap();
    closure.semantic_terms(CapturedTerm::Derived(0), 1).unwrap();
    token.cancel();
    assert!(matches!(
        closure.semantic_terms(CapturedTerm::Derived(0), 1),
        Err(RetainedPreparationError::Aborted(RetainedAbort::Stopped(_)))
    ));
    assert!(closure.semantic_intervals.is_empty());
}

#[test]
fn semantic_memo_observes_original_boolean_provider_boundaries() {
    let (_, snapshot, control) = super::super::tests::prepared_script(
        "(set-logic QF_UF)(declare-const p Bool)(assert p)(check-sat)",
    );
    let term = CapturedTerm::Original(snapshot.ir_id(snapshot.assertions()[0].term).unwrap());
    let mut graph = StructuralCapture::default();
    graph.push_introduction_for_test(IntroductionRecipe::Atom {
        variable: Var(0),
        term,
    });
    let mut closure = NeededRecords::new(&graph, &snapshot, &control).unwrap();
    closure.semantic_terms(term, 0).unwrap();
    assert_eq!(
        closure.semantic_intervals[&term],
        SemanticInterval { lower: 0, upper: 1 }
    );
    closure.semantic_terms(term, 1).unwrap();
    assert_eq!(
        closure.semantic_intervals[&term],
        SemanticInterval {
            lower: 1,
            upper: usize::MAX
        }
    );
    assert_eq!(closure.needed, vec![true]);
}

#[test]
fn semantic_oracle_preserves_actual_control_poll_counts() {
    use std::cell::Cell;
    use std::rc::Rc;
    use std::time::Duration;

    let (_, snapshot, _) = super::super::tests::prepared_script("(set-logic QF_UF)(check-sat)");
    let ticks = Rc::new(Cell::new(0));
    let counter = Rc::clone(&ticks);
    let control = CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(Duration::from_secs(1)),
            cancellation: None,
        },
        move || {
            counter.set(counter.get() + 1);
            Duration::ZERO
        },
    );
    let graph = graph(&snapshot, &[&[]]);
    let mut closure = NeededRecords::new(&graph, &snapshot, &control).unwrap();
    ticks.set(0);
    let comparisons = semantic_observations::counts().0;
    closure.semantic_terms(CapturedTerm::Derived(0), 1).unwrap();
    assert_eq!(ticks.get(), 2);
    assert_eq!(semantic_observations::counts().0, comparisons + 1);
    closure.semantic_terms(CapturedTerm::Derived(0), 1).unwrap();
    assert_eq!(ticks.get(), 3);
    assert_eq!(semantic_observations::counts().0, comparisons + 2);
}

#[test]
fn semantic_memo_randomized_bounds_match_full_traversal() {
    let (_, snapshot, control) =
        super::super::tests::prepared_script("(set-logic QF_UF)(check-sat)");
    let mut graph = graph(&snapshot, &[&[], &[0], &[0, 1], &[1, 2], &[3, 0]]);
    provider(&mut graph, 5);
    definition(&mut graph, DefinitionDirection::Forward);
    provider(&mut graph, 7);
    definition(&mut graph, DefinitionDirection::Reverse);
    let mut state = 719_u32;
    for _ in 0..100 {
        let mut closure = NeededRecords::new(&graph, &snapshot, &control).unwrap();
        for _ in 0..20 {
            state = state.wrapping_mul(1664525).wrapping_add(1013904223);
            let root = (state as usize >> 4) % 5;
            let before = (state as usize >> 12) % 10;
            let _ = closure.semantic_terms(CapturedTerm::Derived(root), before);
        }
    }
    let (compared, mismatches) = semantic_observations::counts();
    assert!(compared >= 2000);
    assert_eq!(mismatches, 0);
    eprintln!("semantic differential: {mismatches} mismatches of {compared} uses");
}

#[test]
#[should_panic(expected = "semantic traversal disagrees with full recomputation")]
fn semantic_oracle_detects_a_bad_cached_record_bound() {
    let (_, snapshot, control) =
        super::super::tests::prepared_script("(set-logic QF_UF)(check-sat)");
    let graph = graph(&snapshot, &[&[]]);
    let mut closure = NeededRecords::new(&graph, &snapshot, &control).unwrap();
    closure.semantic_terms(CapturedTerm::Derived(0), 1).unwrap();
    closure
        .semantic_intervals
        .get_mut(&CapturedTerm::Derived(0))
        .unwrap()
        .lower = 0;
    let _ = closure.semantic_terms(CapturedTerm::Derived(0), 0);
}

#[test]
#[should_panic(expected = "semantic traversal disagrees with full recomputation")]
fn semantic_oracle_detects_unrecorded_dependencies() {
    let (_, snapshot, control) =
        super::super::tests::prepared_script("(set-logic QF_UF)(check-sat)");
    let graph = graph(&snapshot, &[&[]]);
    let mut closure = NeededRecords::new(&graph, &snapshot, &control).unwrap();
    closure.semantic_intervals.insert(
        CapturedTerm::Derived(0),
        SemanticInterval {
            lower: 1,
            upper: usize::MAX,
        },
    );
    let _ = closure.semantic_terms(CapturedTerm::Derived(0), 1);
}

#[test]
fn semantic_memo_preserves_drained_pending_and_growing_coverage() {
    let (_, snapshot, control) =
        super::super::tests::prepared_script("(set-logic QF_UF)(check-sat)");
    let graph = graph(&snapshot, &[&[], &[0, 0], &[1, 0]]);
    let mut closure = NeededRecords::new(&graph, &snapshot, &control).unwrap();
    closure.semantic_terms(CapturedTerm::Derived(1), 3).unwrap();
    assert_eq!(closure.pending, vec![1, 0]);
    closure.pending.clear();
    closure.need(2, 3).unwrap();
    let hits = semantic_observations::work().1;
    closure.semantic_terms(CapturedTerm::Derived(1), 3).unwrap();
    assert_eq!(semantic_observations::work().1, hits + 1);
    assert_eq!(closure.pending, vec![2]);
    assert_eq!(closure.needed, vec![true, true, true]);
}

#[test]
fn semantic_memo_tracks_provider_between_definition_directions() {
    let (_, snapshot, control) =
        super::super::tests::prepared_script("(set-logic QF_UF)(check-sat)");
    let mut graph = graph(&snapshot, &[&[]]);
    provider(&mut graph, 1);
    definition(&mut graph, DefinitionDirection::Forward);
    provider(&mut graph, 3);
    definition(&mut graph, DefinitionDirection::Reverse);
    let mut closure = NeededRecords::new(&graph, &snapshot, &control).unwrap();
    for before in [2, 4, 3, 5, 2, 3, 4] {
        closure
            .semantic_terms(CapturedTerm::Derived(0), before)
            .unwrap();
        assert_eq!(
            closure.semantic_intervals[&CapturedTerm::Derived(0)],
            SemanticInterval {
                lower: before,
                upper: if before == 5 { usize::MAX } else { before + 1 },
            }
        );
    }
    assert_eq!(closure.pending, vec![0, 1, 3, 2, 4]);
}

#[test]
fn semantic_memo_ignores_definitions_until_a_provider_exists() {
    let (_, snapshot, control) =
        super::super::tests::prepared_script("(set-logic QF_UF)(check-sat)");
    let mut graph = graph(&snapshot, &[&[]]);
    definition(&mut graph, DefinitionDirection::Forward);
    provider(&mut graph, 2);
    definition(&mut graph, DefinitionDirection::Reverse);
    let mut closure = NeededRecords::new(&graph, &snapshot, &control).unwrap();
    closure.semantic_terms(CapturedTerm::Derived(0), 2).unwrap();
    assert_eq!(closure.needed, vec![true, false, false, false]);
    assert_eq!(
        closure.semantic_intervals[&CapturedTerm::Derived(0)],
        SemanticInterval { lower: 1, upper: 3 }
    );
    closure.semantic_terms(CapturedTerm::Derived(0), 3).unwrap();
    assert_eq!(closure.pending, vec![0, 2, 1]);
    closure.semantic_terms(CapturedTerm::Derived(0), 4).unwrap();
    assert_eq!(closure.pending, vec![0, 2, 1, 3]);
}

#[test]
fn semantic_memo_preserves_first_error_after_cached_sibling() {
    let (_, snapshot, control) =
        super::super::tests::prepared_script("(set-logic QF_UF)(check-sat)");
    let graph = graph(&snapshot, &[&[], &[99, 2, 0], &[], &[2, 99, 0]]);
    let mut closure = NeededRecords::new(&graph, &snapshot, &control).unwrap();
    closure.semantic_terms(CapturedTerm::Derived(0), 2).unwrap();
    assert_eq!(
        closure.semantic_terms(CapturedTerm::Derived(1), 2),
        Err(rejected(ReplayIncompatibility::CyclicRecipe))
    );
    assert!(closure.semantic_intervals.is_empty());
    closure.semantic_terms(CapturedTerm::Derived(0), 4).unwrap();
    assert_eq!(
        closure.semantic_terms(CapturedTerm::Derived(3), 4),
        Err(rejected(ReplayIncompatibility::MissingRecipe))
    );
    assert!(closure.semantic_intervals.is_empty());
}

#[test]
fn semantic_memo_new_plan_has_no_previous_coverage() {
    let (_, snapshot, control) =
        super::super::tests::prepared_script("(set-logic QF_UF)(check-sat)");
    let graph = graph(&snapshot, &[&[], &[0]]);
    let mut first = NeededRecords::new(&graph, &snapshot, &control).unwrap();
    first.semantic_terms(CapturedTerm::Derived(1), 2).unwrap();
    drop(first);
    let mut second = NeededRecords::new(&graph, &snapshot, &control).unwrap();
    assert!(second.semantic_intervals.is_empty());
    assert_eq!(second.needed, vec![false, false]);
    second.semantic_terms(CapturedTerm::Derived(0), 1).unwrap();
    assert_eq!(second.needed, vec![true, false]);
    assert_eq!(second.pending, vec![0]);
}

#[test]
fn semantic_memo_hit_observes_deadline_on_next_walk() {
    use std::cell::Cell;
    use std::rc::Rc;
    use std::time::Duration;

    let (_, snapshot, _) = super::super::tests::prepared_script("(set-logic QF_UF)(check-sat)");
    let elapsed = Rc::new(Cell::new(Duration::ZERO));
    let clock = Rc::clone(&elapsed);
    let control = CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(Duration::from_secs(1)),
            cancellation: None,
        },
        move || clock.get(),
    );
    let graph = graph(&snapshot, &[&[]]);
    let mut closure = NeededRecords::new(&graph, &snapshot, &control).unwrap();
    closure.semantic_terms(CapturedTerm::Derived(0), 1).unwrap();
    elapsed.set(Duration::from_millis(999));
    closure.semantic_terms(CapturedTerm::Derived(0), 1).unwrap();
    elapsed.set(Duration::from_secs(1));
    assert!(matches!(
        closure.semantic_terms(CapturedTerm::Derived(0), 1),
        Err(RetainedPreparationError::Aborted(RetainedAbort::Stopped(_)))
    ));
    assert!(closure.semantic_intervals.is_empty());
}

#[test]
fn semantic_root_hit_avoids_traversal_state() {
    let _references = crate::engine::recompute_switch::set_off_for_test(true);
    let (_, snapshot, control) =
        super::super::tests::prepared_script("(set-logic QF_UF)(check-sat)");
    let graph = graph(&snapshot, &[&[], &[0]]);
    let mut closure = NeededRecords::new(&graph, &snapshot, &control).unwrap();
    let before = semantic_observations::traversals();
    closure.semantic_terms(CapturedTerm::Derived(1), 2).unwrap();
    assert_eq!(semantic_observations::traversals(), before + 1);
    let needed = closure.needed.clone();
    let pending = closure.pending.clone();
    let hits = semantic_observations::work().1;
    closure.semantic_terms(CapturedTerm::Derived(1), 2).unwrap();
    assert_eq!(semantic_observations::traversals(), before + 1);
    assert_eq!(semantic_observations::work().1, hits + 1);
    assert_eq!(closure.needed, needed);
    assert_eq!(closure.pending, pending);
}

#[test]
fn semantic_root_probe_misses_outside_both_interval_bounds() {
    let _references = crate::engine::recompute_switch::set_off_for_test(true);
    let (_, snapshot, control) =
        super::super::tests::prepared_script("(set-logic QF_UF)(check-sat)");
    let mut graph = graph(&snapshot, &[&[]]);
    provider(&mut graph, 1);
    provider(&mut graph, 2);
    let mut closure = NeededRecords::new(&graph, &snapshot, &control).unwrap();
    let root = CapturedTerm::Derived(0);
    closure.semantic_terms(root, 2).unwrap();
    let traversals = semantic_observations::traversals();
    closure.semantic_terms(root, 1).unwrap();
    assert_eq!(semantic_observations::traversals(), traversals + 1);
    closure.semantic_terms(root, 2).unwrap();
    assert_eq!(semantic_observations::traversals(), traversals + 2);
    closure.semantic_terms(root, 3).unwrap();
    assert_eq!(semantic_observations::traversals(), traversals + 3);
    assert!(closure.needed.iter().all(|needed| *needed));
}

#[test]
fn semantic_root_hit_keeps_the_complete_counted_reference() {
    use crate::engine::recompute_switch as sw;
    let _references = sw::set_off_for_test(false);
    let (_, snapshot, control) =
        super::super::tests::prepared_script("(set-logic QF_UF)(check-sat)");
    let graph = graph(&snapshot, &[&[]]);
    let mut closure = NeededRecords::new(&graph, &snapshot, &control).unwrap();
    let references = sw::reference_walks();
    let compared = semantic_observations::counts();
    for _ in 0..2 {
        closure.semantic_terms(CapturedTerm::Derived(0), 1).unwrap();
    }
    assert_eq!(sw::reference_walks(), references + 2);
    assert_eq!(
        semantic_observations::counts(),
        (compared.0 + 2, compared.1)
    );
}
