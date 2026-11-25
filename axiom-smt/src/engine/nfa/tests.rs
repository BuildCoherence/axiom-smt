//! Structural, alphabet, membership, budget, and structural-identity tests for
//! the checked NFA builder and its frozen contents.

use super::*;
use crate::engine::hash::FxHashSet;

fn cp(raw: u32) -> CodePoint {
    CodePoint::new(raw).expect("test code point is in the alphabet")
}

fn contains(contents: &NfaContents, word: &[CodePoint]) -> bool {
    let mut live = start_closure(contents);
    for &symbol in word {
        let mut next = Vec::new();
        for &state in &live {
            for &(label, to) in contents.labelled(state) {
                if label.contains(symbol) && !next.contains(&to) {
                    next.push(to);
                }
            }
        }
        live = epsilon_closure(contents, next);
    }
    live.iter().any(|&state| contents.is_accepting(state))
}

fn start_closure(contents: &NfaContents) -> Vec<NfaStateId> {
    let start = (0..contents.state_count())
        .filter(|&index| contents.is_start(NfaStateId::from_index(index)))
        .map(NfaStateId::from_index)
        .collect();
    epsilon_closure(contents, start)
}

fn epsilon_closure(contents: &NfaContents, seeds: Vec<NfaStateId>) -> Vec<NfaStateId> {
    let mut seen: FxHashSet<NfaStateId> = FxHashSet::default();
    let mut stack: Vec<NfaStateId> = Vec::new();
    for seed in seeds {
        if seen.insert(seed) {
            stack.push(seed);
        }
    }
    while let Some(state) = stack.pop() {
        for &to in contents.epsilon(state) {
            if seen.insert(to) {
                stack.push(to);
            }
        }
    }
    let mut out: Vec<NfaStateId> = seen.into_iter().collect();
    out.sort();
    out
}

fn single_symbol_edge(lo: u32, hi: u32) -> Nfa {
    let mut builder = NfaBuilder::unbounded(NfaSource::Mathematical);
    let from = builder.add_state().expect("state fits");
    let to = builder.add_state().expect("state fits");
    builder.set_start(from).expect("flag fits");
    builder.set_accepting(to).expect("flag fits");
    builder.add_labelled(from, lo, hi, to).expect("label fits");
    builder.freeze().expect("build fits")
}

#[test]
fn the_fixed_alphabet_ends_at_0x2ffff() {
    for raw in [0, 0xd7ff, 0xd800, 0xdfff, 0xe000, 0xffff, 0x10000, 0x2ffff] {
        assert!(CodePoint::new(raw).is_some(), "{raw:#x} accepted");
    }
    assert!(
        CodePoint::new(0x30000).is_none(),
        "one past the alphabet is refused"
    );
}

#[test]
fn an_interval_keeps_ordered_in_alphabet_endpoints() {
    assert!(Interval::new(cp(5), cp(3)).is_none(), "reversed endpoints");
    assert!(Interval::new(cp(3), cp(5)).is_some());
    assert!(Interval::new(cp(5), cp(5)).is_some(), "a singleton");
}

#[test]
fn a_destination_outside_the_state_set_is_refused() {
    let mut builder = NfaBuilder::unbounded(NfaSource::Mathematical);
    let s0 = builder.add_state().expect("first state fits");
    assert_eq!(
        builder.add_epsilon(s0, NfaStateId::from_index(3)),
        Err(NfaError::Invalid(NfaInvalid::DestinationOutOfRange))
    );
    assert_eq!(
        builder.freeze(),
        Err(NfaError::Invalid(NfaInvalid::DestinationOutOfRange)),
        "a failed build commits nothing"
    );
}

#[test]
fn an_unordered_or_out_of_alphabet_label_is_refused() {
    let mut builder = NfaBuilder::unbounded(NfaSource::Mathematical);
    let s0 = builder.add_state().expect("state fits");
    let s1 = builder.add_state().expect("state fits");
    assert_eq!(
        builder.add_labelled(s0, 5, 3, s1),
        Err(NfaError::Invalid(NfaInvalid::UnorderedInterval))
    );

    let mut builder = NfaBuilder::unbounded(NfaSource::Mathematical);
    let s0 = builder.add_state().expect("state fits");
    let s1 = builder.add_state().expect("state fits");
    assert_eq!(
        builder.add_labelled(s0, 0x30000, 0x30000, s1),
        Err(NfaError::Invalid(NfaInvalid::OutOfAlphabet))
    );
    assert_eq!(
        builder.freeze(),
        Err(NfaError::Invalid(NfaInvalid::OutOfAlphabet)),
        "a failed build commits nothing"
    );
}

#[test]
fn a_builder_freezes_exactly_once() {
    let mut builder = NfaBuilder::unbounded(NfaSource::Mathematical);
    let start = builder.add_state().expect("state fits");
    builder.set_start(start).expect("start flag fits");
    assert!(builder.freeze().is_ok(), "the first freeze succeeds");
    assert_eq!(
        builder.freeze(),
        Err(NfaError::Invalid(NfaInvalid::SecondFreeze)),
        "a second freeze is refused and commits nothing"
    );
}

#[test]
fn a_size_overflow_is_refused() {
    let mut builder = NfaBuilder::unbounded(NfaSource::Mathematical);
    builder.add_state().expect("first state fits");
    assert_eq!(
        builder.reserve(u32::MAX),
        Err(NfaError::Invalid(NfaInvalid::SizeOverflow)),
        "one plus u32::MAX overflows the state count"
    );
}

#[test]
fn a_size_overflow_poisons_the_builder_like_every_other_refusal() {
    let mut builder = NfaBuilder::unbounded(NfaSource::Mathematical);
    builder.add_state().expect("first state fits");
    assert_eq!(
        builder.reserve(u32::MAX),
        Err(NfaError::Invalid(NfaInvalid::SizeOverflow))
    );
    assert_eq!(
        builder.add_state(),
        Err(NfaError::Invalid(NfaInvalid::SizeOverflow)),
        "the refused builder stays refused"
    );
    assert_eq!(
        builder.freeze(),
        Err(NfaError::Invalid(NfaInvalid::SizeOverflow)),
        "the refused builder commits nothing"
    );
}

#[test]
fn empty_epsilon_single_and_all_are_four_languages() {
    let c = cp(97);
    let d = cp(98);
    let two = [c, d];

    let empty = Nfa::empty();
    let empty = empty.contents();
    let epsilon = Nfa::epsilon();
    let epsilon = epsilon.contents();
    let single = Nfa::literal(&[c]);
    let single = single.contents();
    let all = Nfa::universal();
    let all = all.contents();

    assert!(!contains(empty, &[]));
    assert!(!contains(empty, &[c]));
    assert!(!contains(empty, &two));

    assert!(contains(epsilon, &[]));
    assert!(!contains(epsilon, &[c]));
    assert!(!contains(epsilon, &two));

    assert!(!contains(single, &[]));
    assert!(contains(single, &[c]));
    assert!(!contains(single, &two));

    assert!(contains(all, &[]));
    assert!(contains(all, &[c]));
    assert!(contains(all, &two));
}

#[test]
fn a_range_is_one_symbol_and_reversed_bounds_are_empty() {
    let lo = cp(65);
    let hi = cp(67);
    let range = Nfa::range(lo, hi);
    let range = range.contents();
    assert!(!contains(range, &[]));
    assert!(contains(range, &[cp(66)]), "B is in A..=C");
    assert!(!contains(range, &[cp(68)]), "D is not in A..=C");
    assert!(!contains(range, &[cp(65), cp(66)]), "a range is one symbol");

    let reversed = Nfa::range(cp(67), cp(65));
    let reversed = reversed.contents();
    assert!(!contains(reversed, &[]), "reversed bounds are empty");
    assert!(!contains(reversed, &[cp(66)]), "reversed bounds are empty");
}

#[test]
fn a_range_with_equal_endpoints_is_that_one_symbol() {
    let single = Nfa::range(cp(66), cp(66));
    let single = single.contents();
    assert!(!contains(single, &[]));
    assert!(contains(single, &[cp(66)]), "B is in B..=B");
    assert!(!contains(single, &[cp(65)]), "A is not in B..=B");
    assert!(!contains(single, &[cp(67)]), "C is not in B..=B");
}

#[test]
fn allchar_is_exactly_one_symbol_of_any_code_point() {
    let allchar = Nfa::allchar();
    let allchar = allchar.contents();
    assert!(!contains(allchar, &[]));
    assert!(contains(allchar, &[cp(0)]));
    assert!(contains(allchar, &[cp(0x2ffff)]));
    assert!(!contains(allchar, &[cp(0), cp(0x2ffff)]));
}

#[test]
fn a_state_budget_exhausted_before_the_build_is_incomplete_and_commits_nothing() {
    let mut builder = NfaBuilder::with_budget(
        NfaBudget::new(0, u32::MAX, u64::MAX),
        NfaSource::Mathematical,
    );
    assert_eq!(
        builder.add_state(),
        Err(NfaError::Incomplete {
            operation: NfaOperation::Build,
            bound: NfaBound::States
        }),
        "no state is allowed before the build"
    );
    assert!(builder.freeze().is_err(), "a failed build commits nothing");
}

#[test]
fn a_state_budget_exhausted_mid_build_is_incomplete_and_commits_nothing() {
    let mut builder = NfaBuilder::with_budget(
        NfaBudget::new(2, u32::MAX, u64::MAX),
        NfaSource::Mathematical,
    );
    let s0 = builder.add_state().expect("first state fits");
    let s1 = builder.add_state().expect("second state fits");
    builder.set_start(s0).expect("start flag fits");
    builder.set_accepting(s1).expect("accepting flag fits");
    assert_eq!(
        builder.add_state(),
        Err(NfaError::Incomplete {
            operation: NfaOperation::Build,
            bound: NfaBound::States
        }),
        "a third state exceeds a budget of two"
    );
    assert!(builder.freeze().is_err(), "a failed build commits nothing");
}

#[test]
fn the_same_build_succeeds_under_an_adequate_budget() {
    let mut builder = NfaBuilder::with_budget(
        NfaBudget::new(8, u32::MAX, u64::MAX),
        NfaSource::Mathematical,
    );
    let s0 = builder.add_state().expect("state fits");
    let s1 = builder.add_state().expect("state fits");
    builder.set_start(s0).expect("flag fits");
    builder.set_accepting(s1).expect("flag fits");
    let nfa = builder.freeze().expect("adequate budget");
    assert_eq!(nfa.contents().state_count(), 2);
}

#[test]
fn an_edge_budget_exhausted_mid_build_is_incomplete_and_commits_nothing() {
    let mut builder = NfaBuilder::with_budget(
        NfaBudget::new(u32::MAX, 1, u64::MAX),
        NfaSource::Mathematical,
    );
    let s0 = builder.add_state().expect("state fits");
    let s1 = builder.add_state().expect("state fits");
    builder.add_epsilon(s0, s1).expect("first edge fits");
    assert_eq!(
        builder.add_epsilon(s1, s0),
        Err(NfaError::Incomplete {
            operation: NfaOperation::Build,
            bound: NfaBound::Edges
        }),
        "a second edge exceeds a budget of one"
    );
    assert!(builder.freeze().is_err(), "a failed build commits nothing");
}

#[test]
fn a_work_budget_exhausted_mid_build_is_incomplete_and_commits_nothing() {
    let mut builder = NfaBuilder::with_budget(
        NfaBudget::new(u32::MAX, u32::MAX, 1),
        NfaSource::Mathematical,
    );
    builder.add_state().expect("first unit of work fits");
    assert_eq!(
        builder.add_state(),
        Err(NfaError::Incomplete {
            operation: NfaOperation::Build,
            bound: NfaBound::Work
        }),
        "a second unit of work exceeds a budget of one"
    );
    assert!(builder.freeze().is_err(), "a failed build commits nothing");
}

#[test]
fn equal_contents_share_one_structural_identity() {
    let a = Nfa::literal(&[cp(5), cp(7)]);
    let b = Nfa::literal(&[cp(5), cp(7)]);
    assert_eq!(a.structural(), b.structural());
}

#[test]
fn a_changed_label_endpoint_breaks_the_structural_identity() {
    let a = single_symbol_edge(5, 7);
    let b = single_symbol_edge(5, 8);
    assert_ne!(
        a.structural(),
        b.structural(),
        "same lower endpoint, different upper endpoint"
    );
}

#[test]
fn a_changed_accepting_flag_breaks_the_structural_identity() {
    assert_ne!(
        Nfa::empty().structural(),
        Nfa::epsilon().structural(),
        "the empty and empty-word languages differ by the accepting flag"
    );
}

#[test]
fn a_changed_edge_structure_breaks_the_structural_identity() {
    assert_ne!(
        Nfa::allchar().structural(),
        Nfa::universal().structural(),
        "allchar and all words differ by their edge structure"
    );
}

#[test]
fn an_added_epsilon_edge_breaks_the_structural_identity() {
    let plain = Nfa::literal(&[cp(5)]);
    let mut builder = NfaBuilder::unbounded(NfaSource::Mathematical);
    let s0 = builder.add_state().expect("state fits");
    let s1 = builder.add_state().expect("state fits");
    builder.set_start(s0).expect("flag fits");
    builder.set_accepting(s1).expect("flag fits");
    builder.add_labelled(s0, 5, 5, s1).expect("label fits");
    builder.add_epsilon(s0, s1).expect("epsilon edge fits");
    let with_epsilon = builder.freeze().expect("build fits");
    assert_ne!(plain.structural(), with_epsilon.structural());
}

#[test]
fn two_source_occurrences_of_one_literal_stay_distinct() {
    let a = Nfa::literal_occurrence(&[cp(5)], 1);
    let b = Nfa::literal_occurrence(&[cp(5)], 2);
    assert_eq!(a.structural(), b.structural(), "equal contents");
    assert_ne!(a.source(), b.source(), "distinct source occurrences");
    assert_ne!(a, b, "the frozen languages are not the same value");
}

use crate::check_control::{CheckControl, StopReason};
use crate::query::{CancellationToken, CheckLimits};

use super::operations::*;

fn live_control() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

fn stopped_control() -> CheckControl {
    let token = CancellationToken::new();
    let control = CheckControl::new(&CheckLimits {
        cancellation: Some(token.clone()),
        ..CheckLimits::default()
    });
    token.cancel();
    control
}

fn assert_incomplete(op: NfaOperation, bound: NfaBound, result: Result<Provenanced, NfaError>) {
    match result {
        Err(actual) => assert_eq!(
            actual,
            NfaError::Incomplete {
                operation: op,
                bound
            },
            "the refusal must name the operation and the bound"
        ),
        Ok(nfa) => panic!(
            "expected an incomplete build named {:?} {:?}; the build completed at {} states",
            op,
            bound,
            nfa.contents().state_count()
        ),
    }
}

/// The exact budget succeeds; one below each bound refuses with the
/// operation and that bound, building nothing.
fn check_construction_budgets(
    op: NfaOperation,
    need_states: u32,
    need_edges: u32,
    need_work: u64,
    build: impl Fn(&NfaBudget) -> Result<Provenanced, NfaError>,
) {
    build(&NfaBudget::new(need_states, need_edges, need_work)).expect("the exact budget succeeds");
    assert_incomplete(
        op,
        NfaBound::States,
        build(&NfaBudget::new(need_states - 1, u32::MAX, u64::MAX)),
    );
    if need_edges > 0 {
        assert_incomplete(
            op,
            NfaBound::Edges,
            build(&NfaBudget::new(need_states, need_edges - 1, u64::MAX)),
        );
    }
    assert_incomplete(
        op,
        NfaBound::Work,
        build(&NfaBudget::new(need_states, need_edges, need_work - 1)),
    );
}

#[test]
fn construction_budgets_are_checked_before_the_build_and_name_the_operation() {
    let control = live_control();
    let a = Nfa::literal(&[cp(0x61)]);
    let b = Nfa::literal(&[cp(0x62)]);
    check_construction_budgets(NfaOperation::Union, 5, 4, 12, |budget| {
        union(&a, &b, budget, &control)
    });
    check_construction_budgets(NfaOperation::Concat, 4, 3, 9, |budget| {
        concat(&a, &b, budget, &control)
    });
    check_construction_budgets(NfaOperation::Star, 4, 5, 11, |budget| {
        star(&a, budget, &control)
    });
    check_construction_budgets(NfaOperation::Plus, 4, 4, 10, |budget| {
        plus(&a, budget, &control)
    });
    check_construction_budgets(NfaOperation::Option, 4, 4, 10, |budget| {
        option(&a, budget, &control)
    });
    check_construction_budgets(NfaOperation::Power, 4, 3, 9, |budget| {
        power(&a, 2, budget, &control)
    });
    check_construction_budgets(NfaOperation::Power, 1, 0, 3, |budget| {
        power(&a, 0, budget, &control)
    });
    check_construction_budgets(NfaOperation::Loop, 5, 4, 12, |budget| {
        loop_(&a, 1, 2, budget, &control)
    });
    check_construction_budgets(NfaOperation::Loop, 3, 2, 9, |budget| {
        loop_(&a, 0, 1, budget, &control)
    });
    check_construction_budgets(NfaOperation::Loop, 1, 0, 2, |budget| {
        loop_(&a, 2, 1, budget, &control)
    });
}

#[test]
fn a_long_bounded_loop_is_a_linear_chain_of_copies() {
    let control = live_control();
    let a = Nfa::literal(&[cp(0x61)]);
    let budget = NfaBudget::new(5_000, u32::MAX, u64::MAX);
    let nfa = loop_(&a, 1, 1_000, &budget, &control)
        .expect("a thousand copies of a two-state operand fit five thousand states");
    assert_eq!(
        nfa.contents().state_count(),
        1 + 1_000 * 2,
        "one fresh start state plus one copy per count, no more"
    );
    for (copies, accepted) in [(0, false), (1, true), (1_000, true), (1_001, false)] {
        let word: Vec<CodePoint> = vec![cp(0x61); copies];
        assert_eq!(
            membership(&nfa, &word, &NfaBudget::unbounded(), &control)
                .expect("membership completes"),
            accepted,
            "{copies} copies of a"
        );
    }
}

#[test]
fn membership_work_is_counted_per_visited_state_position() {
    let control = live_control();
    let literal = Nfa::literal(&[cp(0x61)]);
    let word = [cp(0x61)];
    assert!(membership(
        &literal,
        &word,
        &NfaBudget::new(u32::MAX, u32::MAX, 2),
        &control
    )
    .expect("the exact work budget succeeds"));
    assert_eq!(
        membership(
            &literal,
            &word,
            &NfaBudget::new(u32::MAX, u32::MAX, 1),
            &control
        ),
        Err(NfaError::Incomplete {
            operation: NfaOperation::Membership,
            bound: NfaBound::Work
        })
    );
}

#[test]
fn a_huge_power_and_loop_index_refuse_at_once_without_a_long_run() {
    let control = live_control();
    let a = Nfa::literal(&[cp(0x61)]);
    let start = std::time::Instant::now();
    assert_incomplete(
        NfaOperation::Power,
        NfaBound::States,
        power(
            &a,
            u32::MAX,
            &NfaBudget::new(4, u32::MAX, u64::MAX),
            &control,
        ),
    );
    assert_incomplete(
        NfaOperation::Loop,
        NfaBound::States,
        loop_(
            &a,
            0,
            u32::MAX,
            &NfaBudget::new(4, u32::MAX, u64::MAX),
            &control,
        ),
    );
    assert_incomplete(
        NfaOperation::Loop,
        NfaBound::States,
        loop_(
            &a,
            1,
            u32::MAX,
            &NfaBudget::new(4, u32::MAX, u64::MAX),
            &control,
        ),
    );
    assert!(
        start.elapsed() < std::time::Duration::from_secs(1),
        "huge indices refuse at once, not after a long run"
    );
}

#[test]
fn an_already_stopped_control_stops_every_operation() {
    let control = stopped_control();
    let a = Nfa::literal(&[cp(0x61)]);
    let b = Nfa::literal(&[cp(0x62)]);
    let word = [cp(0x61)];
    let stopped = Err(NfaError::Stopped(StopReason::Cancelled));
    assert_eq!(
        membership(&a, &word, &NfaBudget::unbounded(), &control),
        stopped
    );
    let stopped_nfa = Err::<Provenanced, NfaError>(NfaError::Stopped(StopReason::Cancelled));
    assert_eq!(
        union(&a, &b, &NfaBudget::unbounded(), &control),
        stopped_nfa
    );
    assert_eq!(
        concat(&a, &b, &NfaBudget::unbounded(), &control),
        stopped_nfa
    );
    assert_eq!(star(&a, &NfaBudget::unbounded(), &control), stopped_nfa);
    assert_eq!(plus(&a, &NfaBudget::unbounded(), &control), stopped_nfa);
    assert_eq!(option(&a, &NfaBudget::unbounded(), &control), stopped_nfa);
    assert_eq!(power(&a, 2, &NfaBudget::unbounded(), &control), stopped_nfa);
    assert_eq!(
        loop_(&a, 0, 2, &NfaBudget::unbounded(), &control),
        stopped_nfa
    );
}

#[test]
fn a_refused_operation_leaves_the_operands_unchanged_and_succeeds_at_a_adequate_budget() {
    let a = Nfa::literal(&[cp(0x61)]);
    let b = Nfa::literal(&[cp(0x62)]);
    let before_a = a.structural().clone();
    let before_b = b.structural().clone();
    let control = live_control();
    assert_incomplete(
        NfaOperation::Union,
        NfaBound::States,
        union(&a, &b, &NfaBudget::new(4, u32::MAX, u64::MAX), &control),
    );
    assert_incomplete(
        NfaOperation::Power,
        NfaBound::States,
        power(
            &a,
            u32::MAX,
            &NfaBudget::new(4, u32::MAX, u64::MAX),
            &control,
        ),
    );
    assert_eq!(
        a.structural(),
        &before_a,
        "a refused operation does not touch its operand"
    );
    assert_eq!(
        b.structural(),
        &before_b,
        "a refused operation does not touch its operand"
    );
    union(&a, &b, &NfaBudget::unbounded(), &control)
        .expect("the same call succeeds at an adequate budget");
}

use super::boolean::{
    alphabet_partition, complement, determinize, difference, emptiness, intersection,
};

fn accepted(contents: &NfaContents, word: &[CodePoint]) -> bool {
    let nfa = Nfa::frozen(contents.clone(), NfaSource::Mathematical)
        .expect("a small identity is reserved");
    membership(&nfa, word, &NfaBudget::unbounded(), &live_control()).expect("membership completes")
}

#[test]
fn emptiness_reports_empty_and_a_witness_for_one_epsilon_edge_to_acceptance() {
    let mut builder = NfaBuilder::unbounded(NfaSource::Mathematical);
    let s0 = builder.add_state().expect("state fits");
    let s1 = builder.add_state().expect("state fits");
    builder.set_start(s0).expect("start flag fits");
    builder.add_epsilon(s0, s1).expect("edge fits");
    builder.set_accepting(s1).expect("accepting flag fits");
    let nfa = builder.freeze().expect("build fits");
    assert_eq!(
        emptiness(&nfa, &NfaBudget::unbounded(), &live_control()),
        Ok(Some(Vec::new())),
        "the epsilon edge to the accepting state is the empty-word witness"
    );
    assert_eq!(
        emptiness(&Nfa::empty(), &NfaBudget::unbounded(), &live_control()),
        Ok(None),
        "a dead start state is empty"
    );
}

#[test]
fn emptiness_ignores_unreachable_accepting_states() {
    let mut builder = NfaBuilder::unbounded(NfaSource::Mathematical);
    let s0 = builder.add_state().expect("state fits");
    let s1 = builder.add_state().expect("state fits");
    builder.set_start(s0).expect("start flag fits");
    builder
        .add_labelled(s0, 0x61, 0x61, s0)
        .expect("label fits");
    builder.set_accepting(s1).expect("accepting flag fits");
    let nfa = builder.freeze().expect("build fits");
    assert_eq!(
        emptiness(&nfa, &NfaBudget::unbounded(), &live_control()),
        Ok(None),
        "the accepting state has no incoming path from the start"
    );
}

#[test]
fn the_emptiness_witness_is_the_shortest_accepted_word() {
    let mut builder = NfaBuilder::unbounded(NfaSource::Mathematical);
    let s0 = builder.add_state().expect("state fits");
    let s1 = builder.add_state().expect("state fits");
    let s2 = builder.add_state().expect("state fits");
    builder.set_start(s0).expect("start flag fits");
    builder
        .add_labelled(s0, 0x61, 0x61, s1)
        .expect("label fits");
    builder
        .add_labelled(s1, 0x62, 0x62, s2)
        .expect("label fits");
    builder.set_accepting(s2).expect("accepting flag fits");
    let nfa = builder.freeze().expect("build fits");
    let word = emptiness(&nfa, &NfaBudget::unbounded(), &live_control())
        .expect("emptiness completes")
        .expect("a witness exists");
    assert_eq!(
        word,
        [cp(0x61), cp(0x62)],
        "the two-symbol word, not a longer one"
    );
    let mut builder = NfaBuilder::unbounded(NfaSource::Mathematical);
    let t0 = builder.add_state().expect("state fits");
    let t1 = builder.add_state().expect("state fits");
    let t2 = builder.add_state().expect("state fits");
    let t3 = builder.add_state().expect("state fits");
    builder.set_start(t0).expect("start flag fits");
    builder
        .add_labelled(t0, 0x61, 0x61, t1)
        .expect("label fits");
    builder
        .add_labelled(t0, 0x62, 0x62, t2)
        .expect("label fits");
    builder
        .add_labelled(t2, 0x63, 0x63, t3)
        .expect("label fits");
    builder.set_accepting(t1).expect("accepting flag fits");
    builder.set_accepting(t3).expect("accepting flag fits");
    let nfa = builder.freeze().expect("build fits");
    let word = emptiness(&nfa, &NfaBudget::unbounded(), &live_control())
        .expect("emptiness completes")
        .expect("a witness exists");
    assert_eq!(
        word,
        [cp(0x61)],
        "the one-symbol word, not the two-symbol detour"
    );
    assert!(
        accepted(nfa.contents(), &word),
        "the detour witness is accepted by membership"
    );
    assert!(
        accepted(nfa.contents(), &word),
        "the witness is accepted by membership"
    );
}

#[test]
fn a_labelled_edge_contributes_the_lowest_code_point_of_its_range() {
    let range = Nfa::range(cp(65), cp(70));
    let word = emptiness(&range, &NfaBudget::unbounded(), &live_control())
        .expect("emptiness completes")
        .expect("a witness exists");
    assert_eq!(
        word,
        [cp(65)],
        "the lowest code point of the range, not one past the highest"
    );
}

#[test]
fn determinize_closes_the_start_state_over_epsilon_edges() {
    let mut builder = NfaBuilder::unbounded(NfaSource::Mathematical);
    let s0 = builder.add_state().expect("state fits");
    let s1 = builder.add_state().expect("state fits");
    let s2 = builder.add_state().expect("state fits");
    builder.set_start(s0).expect("start flag fits");
    builder.add_epsilon(s0, s1).expect("edge fits");
    builder
        .add_labelled(s1, 0x62, 0x62, s2)
        .expect("label fits");
    builder.set_accepting(s2).expect("accepting flag fits");
    let nfa = builder.freeze().expect("build fits");
    let det =
        determinize(&nfa, &NfaBudget::unbounded(), &live_control()).expect("determinization fits");
    let det = det.contents();
    assert!(
        accepted(det, &[cp(0x62)]),
        "the epsilon-closed start reaches the b transition"
    );
    assert!(!accepted(det, &[]), "the empty word is not accepted");
    assert!(!accepted(det, &[cp(0x61)]), "only b is accepted");
}

#[test]
fn the_product_of_two_epsilon_cycle_operands_keeps_the_language() {
    fn cycle(accept_second: bool) -> Nfa {
        let mut builder = NfaBuilder::unbounded(NfaSource::Mathematical);
        let s0 = builder.add_state().expect("state fits");
        let s1 = builder.add_state().expect("state fits");
        builder.set_start(s0).expect("start flag fits");
        builder.add_epsilon(s0, s1).expect("edge fits");
        builder.add_epsilon(s1, s0).expect("edge fits");
        let accepting = if accept_second { s1 } else { s0 };
        builder
            .set_accepting(accepting)
            .expect("accepting flag fits");
        builder.freeze().expect("build fits")
    }
    let a = cycle(true);
    let b = cycle(false);
    let product =
        intersection(&a, &b, &NfaBudget::unbounded(), &live_control()).expect("the product fits");
    let product = product.contents();
    assert!(
        accepted(product, &[]),
        "the closure of both starts reaches acceptance"
    );
    assert!(
        !accepted(product, &[cp(0x61)]),
        "neither language contains a symbol"
    );
}

#[test]
fn the_alphabet_partition_touching_and_overlapping_ranges() {
    let touching = alphabet_partition(&[(65, 70), (71, 80)]);
    assert_eq!(
        touching,
        [(0, 64), (65, 70), (71, 80), (81, 0x2FFFF)],
        "touching ranges are two classes, plus the two outer classes"
    );
    let overlapping = alphabet_partition(&[(65, 75), (70, 80)]);
    assert_eq!(
        overlapping,
        [(0, 64), (65, 69), (70, 75), (76, 80), (81, 0x2FFFF)],
        "the overlap splits into three inner classes"
    );
    let single = alphabet_partition(&[(0, 0x2FFFF)]);
    assert_eq!(single, [(0, 0x2FFFF)], "one full interval is one class");
}

#[test]
fn complement_of_none_is_everything_and_of_everything_is_none() {
    let control = live_control();
    let comp_none =
        complement(&Nfa::empty(), &NfaBudget::unbounded(), &control).expect("complement fits");
    let comp_all =
        complement(&Nfa::universal(), &NfaBudget::unbounded(), &control).expect("complement fits");
    let comp_none = comp_none.contents();
    let comp_all = comp_all.contents();
    for word in [
        Vec::new(),
        vec![cp(0)],
        vec![cp(0xD800)],
        vec![cp(0x2FFFF)],
        vec![cp(0x61), cp(0x62)],
    ] {
        assert!(
            accepted(comp_none, &word),
            "the complement of the empty language accepts {word:?}"
        );
        assert!(
            !accepted(comp_all, &word),
            "the complement of everything rejects {word:?}"
        );
    }
}

#[test]
fn the_sink_of_a_complement_accepts_every_longer_word() {
    let a = Nfa::literal(&[cp(0x61)]);
    let comp = complement(&a, &NfaBudget::unbounded(), &live_control()).expect("complement fits");
    let comp = comp.contents();
    assert!(accepted(comp, &[]), "the empty word is not a");
    for symbol in [0u32, 0x62, 0xD800, 0x2FFFF] {
        assert!(
            accepted(comp, &[cp(symbol)]),
            "the single symbol {symbol:#x} is not a"
        );
    }
    for word in [
        vec![cp(0x61), cp(0x61)],
        vec![cp(0x61), cp(0x62)],
        vec![cp(0), cp(0xD800), cp(0x2FFFF)],
    ] {
        assert!(accepted(comp, &word), "every longer word is not a");
    }
    assert!(!accepted(comp, &[cp(0x61)]), "the word a is rejected");
}

#[test]
fn difference_rejects_the_second_operand_and_keeps_the_first() {
    let a = Nfa::literal(&[cp(0x61)]);
    let b = Nfa::literal(&[cp(0x62)]);
    let diff =
        difference(&a, &b, &NfaBudget::unbounded(), &live_control()).expect("difference fits");
    let diff = diff.contents();
    assert!(accepted(diff, &[cp(0x61)]), "a stays in a \\ b");
    assert!(!accepted(diff, &[cp(0x62)]), "b is removed from a \\ b");
    assert!(!accepted(diff, &[]), "the empty word is not in a");
}

/// The classic blow-up operand: a chain of `n` all-symbol states guessed
/// from the looping start on an `a`; the word's `n`-th symbol from the
/// end is `a` exactly when the guess succeeded, and the reachable subset
/// is the set of the last `n` symbols' `a`-bits.
fn blowup_operand(n: u32) -> Nfa {
    let mut builder = NfaBuilder::unbounded(NfaSource::Mathematical);
    for _ in 0..=n {
        builder.add_state().expect("state fits");
    }
    let start = NfaStateId::from_index(0);
    let chain = |i: u32| NfaStateId::from_index(i);
    builder.set_start(start).expect("start flag fits");
    builder
        .add_labelled(start, 0, 0x2FFFF, start)
        .expect("label fits");
    builder
        .add_labelled(start, 0x61, 0x61, chain(1))
        .expect("label fits");
    for i in 1..n {
        builder
            .add_labelled(chain(i), 0, 0x2FFFF, chain(i + 1))
            .expect("label fits");
    }
    builder
        .add_labelled(chain(n), 0, 0x2FFFF, chain(n))
        .expect("label fits");
    builder
        .set_accepting(chain(n))
        .expect("accepting flag fits");
    builder.freeze().expect("build fits")
}

#[test]
fn the_classic_blowup_determinizes_to_exactly_two_to_the_n_subset_states() {
    let control = live_control();
    let operand = blowup_operand(4);
    assert_eq!(operand.contents().state_count(), 5);
    assert_incomplete(
        NfaOperation::Determinize,
        NfaBound::States,
        determinize(&operand, &NfaBudget::new(15, u32::MAX, u64::MAX), &control),
    );
    let det = determinize(&operand, &NfaBudget::new(16, u32::MAX, u64::MAX), &control)
        .expect("the exact state budget succeeds");
    assert_eq!(
        det.contents().state_count(),
        16,
        "16 reachable subsets, and no sink: every class has a successor"
    );
    for (word, accepted_expected) in [
        ([0x61, 0x62, 0x61, 0x61].as_slice(), true),
        ([0x62, 0x61, 0x61, 0x61].as_slice(), false),
        ([0x61, 0x62, 0x61, 0x62, 0x61].as_slice(), true),
        ([0x62, 0x62, 0x61, 0x62, 0x61].as_slice(), false),
        ([0x62, 0x61, 0x61, 0x62, 0x61].as_slice(), true),
        ([0x61, 0x61].as_slice(), false),
    ] {
        let word_cp: Vec<CodePoint> = word.iter().map(|&c| cp(c)).collect();
        assert_eq!(
            accepted(det.contents(), &word_cp),
            accepted_expected,
            "an a at least three symbols before the end: {word:?}"
        );
    }
}

#[test]
fn boolean_operation_work_budgets_are_exhausted_with_the_right_operation_and_bound() {
    let control = live_control();
    let a = Nfa::literal(&[cp(0x61)]);
    let b = Nfa::literal(&[cp(0x62)]);
    assert_eq!(
        emptiness(&Nfa::empty(), &NfaBudget::new(0, 0, 1), &control),
        Ok(None),
        "the exact work budget succeeds; nothing is allocated, so the other bounds stay zero"
    );
    assert_eq!(
        emptiness(&Nfa::empty(), &NfaBudget::new(0, 0, 0), &control),
        Err(NfaError::Incomplete {
            operation: NfaOperation::Emptiness,
            bound: NfaBound::Work
        })
    );
    determinize(&a, &NfaBudget::new(3, 7, 14), &control).expect("the exact budget succeeds");
    assert_eq!(
        determinize(&a, &NfaBudget::new(2, u32::MAX, u64::MAX), &control),
        Err(NfaError::Incomplete {
            operation: NfaOperation::Determinize,
            bound: NfaBound::States
        })
    );
    assert_eq!(
        determinize(&a, &NfaBudget::new(3, 6, u64::MAX), &control),
        Err(NfaError::Incomplete {
            operation: NfaOperation::Determinize,
            bound: NfaBound::Edges
        })
    );
    assert_eq!(
        determinize(&a, &NfaBudget::new(3, 7, 13), &control),
        Err(NfaError::Incomplete {
            operation: NfaOperation::Determinize,
            bound: NfaBound::Work
        })
    );
    complement(&a, &NfaBudget::new(3, 7, 27), &control).expect("the exact budget succeeds");
    assert_eq!(
        complement(&a, &NfaBudget::new(2, u32::MAX, u64::MAX), &control),
        Err(NfaError::Incomplete {
            operation: NfaOperation::Complement,
            bound: NfaBound::States
        })
    );
    assert_eq!(
        complement(&a, &NfaBudget::new(3, 6, u64::MAX), &control),
        Err(NfaError::Incomplete {
            operation: NfaOperation::Complement,
            bound: NfaBound::Edges
        })
    );
    assert_eq!(
        complement(&a, &NfaBudget::new(3, 7, 26), &control),
        Err(NfaError::Incomplete {
            operation: NfaOperation::Complement,
            bound: NfaBound::Work
        })
    );
    intersection(&a, &a, &NfaBudget::new(4, 1, 15), &control).expect("the exact budget succeeds");
    assert_eq!(
        intersection(&a, &a, &NfaBudget::new(3, u32::MAX, u64::MAX), &control),
        Err(NfaError::Incomplete {
            operation: NfaOperation::Intersection,
            bound: NfaBound::States
        })
    );
    assert_eq!(
        intersection(&a, &a, &NfaBudget::new(4, 0, u64::MAX), &control),
        Err(NfaError::Incomplete {
            operation: NfaOperation::Intersection,
            bound: NfaBound::Edges
        })
    );
    assert_eq!(
        intersection(&a, &a, &NfaBudget::new(4, 1, 14), &control),
        Err(NfaError::Incomplete {
            operation: NfaOperation::Intersection,
            bound: NfaBound::Work
        })
    );
    difference(&a, &b, &NfaBudget::new(6, 7, 36), &control).expect("the exact budget succeeds");
    assert_eq!(
        difference(&a, &b, &NfaBudget::new(5, u32::MAX, u64::MAX), &control),
        Err(NfaError::Incomplete {
            operation: NfaOperation::Difference,
            bound: NfaBound::States
        })
    );
    assert_eq!(
        difference(&a, &b, &NfaBudget::new(6, 6, u64::MAX), &control),
        Err(NfaError::Incomplete {
            operation: NfaOperation::Difference,
            bound: NfaBound::Edges
        })
    );
    assert_eq!(
        difference(&a, &b, &NfaBudget::new(6, 7, 35), &control),
        Err(NfaError::Incomplete {
            operation: NfaOperation::Difference,
            bound: NfaBound::Work
        })
    );
}

/// One table over all thirteen operations: every bound each operation
/// checks, exceeded by exactly one, answers Incomplete naming the
/// operation and the bound; a stopped control answers Stopped with the
/// reason; no cell returns an automaton.
#[test]
fn the_incomplete_and_stopped_table_is_complete_over_all_thirteen_operations() {
    let live = live_control();
    let stopped = stopped_control();
    let a = Nfa::literal(&[cp(0x61)]);
    let b = Nfa::literal(&[cp(0x62)]);
    let blowup = blowup_operand(4);
    let word = [cp(0x61)];
    let cells = std::cell::Cell::new(0usize);
    let cell = |op: NfaOperation, bound: NfaBound, result: Result<Provenanced, NfaError>| {
        cells.set(cells.get() + 1);
        assert_incomplete(op, bound, result);
    };
    let stop_cell = |result: Result<Provenanced, NfaError>| {
        cells.set(cells.get() + 1);
        assert_eq!(result, Err(NfaError::Stopped(StopReason::Cancelled)));
    };
    // The seven constructions, one below each of their three bounds.
    cell(
        NfaOperation::Union,
        NfaBound::States,
        union(&a, &b, &NfaBudget::new(4, u32::MAX, u64::MAX), &live),
    );
    cell(
        NfaOperation::Union,
        NfaBound::Edges,
        union(&a, &b, &NfaBudget::new(5, 3, u64::MAX), &live),
    );
    cell(
        NfaOperation::Union,
        NfaBound::Work,
        union(&a, &b, &NfaBudget::new(5, 4, 11), &live),
    );
    cell(
        NfaOperation::Concat,
        NfaBound::States,
        concat(&a, &b, &NfaBudget::new(3, u32::MAX, u64::MAX), &live),
    );
    cell(
        NfaOperation::Concat,
        NfaBound::Edges,
        concat(&a, &b, &NfaBudget::new(4, 2, u64::MAX), &live),
    );
    cell(
        NfaOperation::Concat,
        NfaBound::Work,
        concat(&a, &b, &NfaBudget::new(4, 3, 8), &live),
    );
    cell(
        NfaOperation::Star,
        NfaBound::States,
        star(&a, &NfaBudget::new(3, u32::MAX, u64::MAX), &live),
    );
    cell(
        NfaOperation::Star,
        NfaBound::Edges,
        star(&a, &NfaBudget::new(4, 4, u64::MAX), &live),
    );
    cell(
        NfaOperation::Star,
        NfaBound::Work,
        star(&a, &NfaBudget::new(4, 5, 10), &live),
    );
    cell(
        NfaOperation::Plus,
        NfaBound::States,
        plus(&a, &NfaBudget::new(3, u32::MAX, u64::MAX), &live),
    );
    cell(
        NfaOperation::Plus,
        NfaBound::Edges,
        plus(&a, &NfaBudget::new(4, 3, u64::MAX), &live),
    );
    cell(
        NfaOperation::Plus,
        NfaBound::Work,
        plus(&a, &NfaBudget::new(4, 4, 9), &live),
    );
    cell(
        NfaOperation::Option,
        NfaBound::States,
        option(&a, &NfaBudget::new(3, u32::MAX, u64::MAX), &live),
    );
    cell(
        NfaOperation::Option,
        NfaBound::Edges,
        option(&a, &NfaBudget::new(4, 3, u64::MAX), &live),
    );
    cell(
        NfaOperation::Option,
        NfaBound::Work,
        option(&a, &NfaBudget::new(4, 4, 9), &live),
    );
    cell(
        NfaOperation::Power,
        NfaBound::States,
        power(&a, 2, &NfaBudget::new(3, u32::MAX, u64::MAX), &live),
    );
    cell(
        NfaOperation::Power,
        NfaBound::Edges,
        power(&a, 2, &NfaBudget::new(4, 2, u64::MAX), &live),
    );
    cell(
        NfaOperation::Power,
        NfaBound::Work,
        power(&a, 2, &NfaBudget::new(4, 3, 8), &live),
    );
    cell(
        NfaOperation::Loop,
        NfaBound::States,
        loop_(&a, 0, 2, &NfaBudget::new(4, u32::MAX, u64::MAX), &live),
    );
    cell(
        NfaOperation::Loop,
        NfaBound::Edges,
        loop_(&a, 0, 2, &NfaBudget::new(5, 3, u64::MAX), &live),
    );
    cell(
        NfaOperation::Loop,
        NfaBound::Work,
        loop_(&a, 0, 2, &NfaBudget::new(5, 4, 11), &live),
    );
    // The determinization's subset count is its state bound.
    cell(
        NfaOperation::Determinize,
        NfaBound::States,
        determinize(&a, &NfaBudget::new(2, u32::MAX, u64::MAX), &live),
    );
    cell(
        NfaOperation::Determinize,
        NfaBound::Edges,
        determinize(&a, &NfaBudget::new(3, 6, u64::MAX), &live),
    );
    cell(
        NfaOperation::Determinize,
        NfaBound::Work,
        determinize(&a, &NfaBudget::new(3, 7, 13), &live),
    );
    cell(
        NfaOperation::Complement,
        NfaBound::States,
        complement(&a, &NfaBudget::new(2, u32::MAX, u64::MAX), &live),
    );
    cell(
        NfaOperation::Complement,
        NfaBound::Edges,
        complement(&a, &NfaBudget::new(3, 6, u64::MAX), &live),
    );
    cell(
        NfaOperation::Complement,
        NfaBound::Work,
        complement(&a, &NfaBudget::new(3, 7, 26), &live),
    );
    cell(
        NfaOperation::Intersection,
        NfaBound::States,
        intersection(&a, &a, &NfaBudget::new(3, u32::MAX, u64::MAX), &live),
    );
    cell(
        NfaOperation::Intersection,
        NfaBound::Edges,
        intersection(&a, &a, &NfaBudget::new(4, 0, u64::MAX), &live),
    );
    cell(
        NfaOperation::Intersection,
        NfaBound::Work,
        intersection(&a, &a, &NfaBudget::new(4, 1, 14), &live),
    );
    // The product phase of the difference.
    cell(
        NfaOperation::Difference,
        NfaBound::States,
        difference(&a, &b, &NfaBudget::new(5, u32::MAX, u64::MAX), &live),
    );
    cell(
        NfaOperation::Difference,
        NfaBound::Edges,
        difference(&a, &b, &NfaBudget::new(6, 6, u64::MAX), &live),
    );
    cell(
        NfaOperation::Difference,
        NfaBound::Work,
        difference(&a, &b, &NfaBudget::new(6, 7, 35), &live),
    );
    // The determinization phase of the difference, on the blowup operand:
    // every refusal still names the difference, not the determinization.
    cell(
        NfaOperation::Difference,
        NfaBound::States,
        difference(&a, &blowup, &NfaBudget::new(15, u32::MAX, u64::MAX), &live),
    );
    cell(
        NfaOperation::Difference,
        NfaBound::Edges,
        difference(&a, &blowup, &NfaBudget::new(32, 47, u64::MAX), &live),
    );
    cell(
        NfaOperation::Difference,
        NfaBound::Work,
        difference(&a, &blowup, &NfaBudget::new(32, 48, 314), &live),
    );
    // The two decisions check the work bound only.
    assert_eq!(
        membership(&a, &word, &NfaBudget::new(u32::MAX, u32::MAX, 1), &live),
        Err(NfaError::Incomplete {
            operation: NfaOperation::Membership,
            bound: NfaBound::Work
        })
    );
    cells.set(cells.get() + 1);
    assert_eq!(
        emptiness(&Nfa::empty(), &NfaBudget::new(0, 0, 0), &live),
        Err(NfaError::Incomplete {
            operation: NfaOperation::Emptiness,
            bound: NfaBound::Work
        })
    );
    cells.set(cells.get() + 1);
    // One stopped control per operation, with the reason named.
    assert_eq!(
        membership(&a, &word, &NfaBudget::unbounded(), &stopped),
        Err(NfaError::Stopped(StopReason::Cancelled))
    );
    cells.set(cells.get() + 1);
    stop_cell(union(&a, &b, &NfaBudget::unbounded(), &stopped));
    stop_cell(concat(&a, &b, &NfaBudget::unbounded(), &stopped));
    stop_cell(star(&a, &NfaBudget::unbounded(), &stopped));
    stop_cell(plus(&a, &NfaBudget::unbounded(), &stopped));
    stop_cell(option(&a, &NfaBudget::unbounded(), &stopped));
    stop_cell(power(&a, 2, &NfaBudget::unbounded(), &stopped));
    stop_cell(loop_(&a, 0, 2, &NfaBudget::unbounded(), &stopped));
    stop_cell(determinize(&a, &NfaBudget::unbounded(), &stopped));
    stop_cell(complement(&a, &NfaBudget::unbounded(), &stopped));
    stop_cell(intersection(&a, &b, &NfaBudget::unbounded(), &stopped));
    stop_cell(difference(&a, &b, &NfaBudget::unbounded(), &stopped));
    assert_eq!(
        emptiness(&Nfa::empty(), &NfaBudget::unbounded(), &stopped),
        Err(NfaError::Stopped(StopReason::Cancelled))
    );
    cells.set(cells.get() + 1);
    assert_eq!(
        cells.get(),
        51,
        "thirteen operations, every bound they check, one stop each"
    );
}

#[test]
fn an_already_stopped_control_stops_the_boolean_operations_never_a_budget() {
    let control = stopped_control();
    let a = Nfa::literal(&[cp(0x61)]);
    let b = Nfa::literal(&[cp(0x62)]);
    let stopped_empty =
        Err::<Option<Vec<CodePoint>>, NfaError>(NfaError::Stopped(StopReason::Cancelled));
    assert_eq!(
        emptiness(&a, &NfaBudget::unbounded(), &control),
        stopped_empty
    );
    let stopped_nfa = Err::<Provenanced, NfaError>(NfaError::Stopped(StopReason::Cancelled));
    assert_eq!(
        determinize(&a, &NfaBudget::unbounded(), &control),
        stopped_nfa
    );
    assert_eq!(
        complement(&a, &NfaBudget::unbounded(), &control),
        stopped_nfa
    );
    assert_eq!(
        intersection(&a, &b, &NfaBudget::unbounded(), &control),
        stopped_nfa
    );
    assert_eq!(
        difference(&a, &b, &NfaBudget::unbounded(), &control),
        stopped_nfa
    );
}

/// The intersection's pair enumeration polls once per reachable state pair.
#[test]
fn the_intersection_polls_every_state_pair() {
    use std::cell::Cell;
    use std::rc::Rc;
    use std::time::Duration;
    let word: Vec<CodePoint> = (0..6).map(|_| cp(u32::from('a'))).collect();
    let a = Nfa::literal(&word).nfa().clone();
    let n = u64::from(a.contents().state_count());
    let polls = Rc::new(Cell::new(0u64));
    let seen = polls.clone();
    let control = crate::check_control::CheckControl::with_test_clock(
        &crate::query::CheckLimits {
            timeout: Some(Duration::from_secs(3600)),
            ..crate::query::CheckLimits::default()
        },
        move || {
            seen.set(seen.get() + 1);
            Duration::ZERO
        },
    );
    boolean::intersection(
        &a,
        &a,
        &NfaBudget::new(10_000, 100_000, 1_000_000),
        &control,
    )
    .unwrap();
    assert!(
        polls.get() >= n * n,
        "{} polls for {n} x {n} pairs",
        polls.get()
    );
}

use crate::engine::sat::tests::refusing_allocations_from;

/// A chain of `states` states joined by one labelled and one epsilon edge
/// each: its structural identity is 12 + 2n + 4n + 4(n - 1) + 4n + 12(n - 1)
/// bytes, held in one buffer.
fn chain_builder(states: u32) -> NfaBuilder {
    let mut builder = NfaBuilder::unbounded(NfaSource::Mathematical);
    let ids: Vec<NfaStateId> = (0..states)
        .map(|_| builder.add_state().expect("state fits"))
        .collect();
    for pair in ids.windows(2) {
        builder
            .add_labelled(pair[0], 97, 97, pair[1])
            .expect("edge fits");
        builder.add_epsilon(pair[0], pair[1]).expect("edge fits");
    }
    builder
}

fn memory_refusal() -> NfaError {
    NfaError::Stopped(StopReason::ResourceExhausted(ResourceKind::Memory))
}

#[test]
fn a_freeze_reserves_its_identity_at_its_exact_length_or_is_a_memory_refusal() {
    // 12 + 6,000 + 12,000 + 11,996 + 12,000 + 35,988 bytes, in one reservation.
    let identity = 77_996;
    let mut held = chain_builder(3_000);
    assert!(refusing_allocations_from(identity + 1, || held.freeze()).is_ok());
    let mut refused = chain_builder(3_000);
    assert_eq!(
        refusing_allocations_from(identity, || refused.freeze()),
        Err(memory_refusal())
    );
    assert_eq!(
        refused.freeze(),
        Err(memory_refusal()),
        "a refused freeze poisons the builder"
    );
}

#[test]
fn a_state_the_allocator_cannot_hold_is_a_memory_refusal_that_commits_nothing() {
    let mut builder = NfaBuilder::unbounded(NfaSource::Mathematical);
    // The per-state edge lists grow from 128 to 256 slots of 24 bytes at state 129.
    let added = refusing_allocations_from(4_096, || {
        (0..1_000).map_while(|_| builder.add_state().ok()).count()
    });
    assert_eq!(added, 128);
    assert_eq!(builder.states, 128);
    assert_eq!(builder.add_state(), Err(memory_refusal()));
}

#[test]
fn every_state_slot_list_is_reserved_before_a_state_is_added() {
    // Each list in turn is the only one without spare capacity: a list of
    // flags grows to 4,096 bytes at state 2,049, a list of edge lists to
    // 6,144 bytes at state 129.
    for (slot, refused_after) in [(0, 2_048), (1, 2_048), (2, 128), (3, 128)] {
        let mut builder = NfaBuilder::unbounded(NfaSource::Mathematical);
        if slot != 0 {
            builder.starts.reserve(10_000);
        }
        if slot != 1 {
            builder.accepting.reserve(10_000);
        }
        if slot != 2 {
            builder.epsilon.reserve(10_000);
        }
        if slot != 3 {
            builder.labelled.reserve(10_000);
        }
        let added = refusing_allocations_from(4_096, || {
            (0..10_000).map_while(|_| builder.add_state().ok()).count()
        });
        assert_eq!(added, refused_after, "slot list {slot}");
        assert_eq!(builder.states as usize, refused_after);
    }
}

#[test]
fn an_edge_the_allocator_cannot_hold_is_a_memory_refusal_that_commits_nothing() {
    let mut labelled = NfaBuilder::unbounded(NfaSource::Mathematical);
    let state = labelled.add_state().expect("state fits");
    // A labelled list grows from 256 to 512 slots of 12 bytes at edge 257.
    let added = refusing_allocations_from(4_096, || {
        (0..1_000)
            .map_while(|_| labelled.add_labelled(state, 97, 97, state).ok())
            .count()
    });
    assert_eq!(added, 256);
    assert_eq!(labelled.used_edges, 256);
    assert_eq!(labelled.add_epsilon(state, state), Err(memory_refusal()));

    let mut epsilon = NfaBuilder::unbounded(NfaSource::Mathematical);
    let state = epsilon.add_state().expect("state fits");
    // An epsilon list grows from 512 to 1,024 slots of 4 bytes at edge 513.
    let added = refusing_allocations_from(4_096, || {
        (0..2_000)
            .map_while(|_| epsilon.add_epsilon(state, state).ok())
            .count()
    });
    assert_eq!(added, 512);
    assert_eq!(epsilon.used_edges, 512);
}

#[test]
fn a_latched_memory_refusal_stops_the_check_and_other_errors_pass_unchanged() {
    let control = live_control();
    let bound = NfaError::Incomplete {
        operation: NfaOperation::Build,
        bound: NfaBound::States,
    };
    assert_eq!(latched(bound, &control), bound);
    assert_eq!(control.poll(), Ok(()));
    assert_eq!(latched(memory_refusal(), &control), memory_refusal());
    assert_eq!(
        control.poll(),
        Err(StopReason::ResourceExhausted(ResourceKind::Memory))
    );

    let cancelled = stopped_control();
    assert_eq!(
        latched(memory_refusal(), &cancelled),
        NfaError::Stopped(StopReason::Cancelled),
        "an earlier stop keeps its priority"
    );
}
