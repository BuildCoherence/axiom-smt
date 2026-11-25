use super::*;
use crate::query::{CancellationToken, CheckLimits};

fn live() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

fn automaton(
    states: u32,
    starts: &[u32],
    accepting: &[u32],
    epsilon: &[(u32, u32)],
    full: &[(u32, u32)],
) -> Nfa {
    let mut builder = NfaBuilder::unbounded(NfaSource::Mathematical);
    for _ in 0..states {
        builder.add_state().unwrap();
    }
    let id = NfaStateId::from_index;
    for &state in starts {
        builder.set_start(id(state)).unwrap();
    }
    for &state in accepting {
        builder.set_accepting(id(state)).unwrap();
    }
    for &(from, to) in epsilon {
        builder.add_epsilon(id(from), id(to)).unwrap();
    }
    for &(from, to) in full {
        builder
            .add_labelled(id(from), 0, MAX_STRING_CODE_POINT, id(to))
            .unwrap();
    }
    builder.freeze().unwrap()
}

#[test]
fn subset_identity_survives_density_and_word_boundaries() {
    for states in [63u32, 64, 65] {
        let nfa = automaton(states, &[], &[], &[], &[]);
        let mut scratch = ClosureScratch::new(states);
        let mut checked = Checked::new(NfaOperation::Determinize, NfaBudget::unbounded());
        let dense_count = (states as usize).div_ceil(u64::BITS as usize) * 2 + 1;
        let selected: Vec<u32> = (0..dense_count as u32 - 1).chain([states - 1]).collect();
        scratch
            .close(nfa.contents(), &selected, &mut checked, &live())
            .unwrap();
        let original = scratch.subset();
        assert!(matches!(original, Subset::Dense(_)));
        assert_eq!(original.iter().collect::<Vec<_>>(), selected);
        scratch
            .close(
                nfa.contents(),
                &selected[..selected.len() - 1],
                &mut checked,
                &live(),
            )
            .unwrap();
        let sparse = scratch.subset();
        assert!(matches!(sparse, Subset::Sparse(_)));
        assert_eq!(
            sparse.iter().collect::<Vec<_>>(),
            selected[..selected.len() - 1]
        );
        assert_ne!(original, sparse);
        scratch
            .close(nfa.contents(), &[], &mut checked, &live())
            .unwrap();
        assert_eq!(scratch.subset().iter().count(), 0);
        assert_eq!(original.iter().collect::<Vec<_>>(), selected);
        let reversed: Vec<u32> = selected
            .iter()
            .rev()
            .chain(selected.iter())
            .copied()
            .collect();
        scratch
            .close(nfa.contents(), &reversed, &mut checked, &live())
            .unwrap();
        assert_eq!(scratch.subset(), original);
    }
}

#[test]
fn closure_reuse_preserves_discovery_work_and_recovers_after_failure() {
    let nfa = automaton(65, &[0], &[64], &[(0, 1), (1, 64), (64, 0)], &[]);
    let mut scratch = ClosureScratch::new(65);
    let mut checked = Checked::new(NfaOperation::Determinize, NfaBudget::unbounded());
    scratch
        .close(nfa.contents(), &[0, 1, 0], &mut checked, &live())
        .unwrap();
    assert_eq!(scratch.out, [1, 64, 0]);
    assert_eq!(checked.work, 3);
    scratch
        .close(nfa.contents(), &[2], &mut checked, &live())
        .unwrap();
    assert_eq!(scratch.out, [2]);
    assert_eq!(checked.work, 4);
    let mut short = Checked::new(
        NfaOperation::Determinize,
        NfaBudget::new(u32::MAX, u32::MAX, 2),
    );
    assert!(matches!(
        scratch.close(nfa.contents(), &[0, 1, 0], &mut short, &live()),
        Err(NfaError::Incomplete {
            bound: NfaBound::Work,
            ..
        })
    ));
    scratch
        .close(nfa.contents(), &[0], &mut checked, &live())
        .unwrap();
    assert_eq!(scratch.out, [0, 1, 64]);
    let token = CancellationToken::new();
    token.cancel();
    let stopped = CheckControl::new(&CheckLimits {
        cancellation: Some(token),
        ..Default::default()
    });
    assert!(matches!(
        scratch.close(nfa.contents(), &[], &mut checked, &stopped),
        Err(NfaError::Stopped(_))
    ));
    scratch
        .close(nfa.contents(), &[0], &mut checked, &live())
        .unwrap();
    assert_eq!(scratch.out, [0, 1, 64]);
}

#[test]
fn deterministic_layout_keeps_empty_start_sink_and_dense_rejecting_cycle() {
    let all: Vec<u32> = (0..8).collect();
    let loops: Vec<(u32, u32)> = all.iter().map(|&s| (s, s)).collect();
    let cases = [
        (
            automaton(0, &[], &[], &[], &[]),
            automaton(2, &[0], &[], &[], &[(0, 1), (1, 1)]),
        ),
        (
            automaton(2, &[0], &[1], &[(0, 1)], &[]),
            automaton(2, &[0], &[0], &[], &[(0, 1), (1, 1)]),
        ),
        (
            automaton(8, &all, &[], &[], &loops),
            automaton(1, &[0], &[], &[], &[(0, 0)]),
        ),
        (
            automaton(3, &[0], &[1], &[], &[(0, 1), (1, 2), (2, 2)]),
            automaton(3, &[0], &[1], &[], &[(0, 1), (1, 2), (2, 2)]),
        ),
    ];
    for (input, expected) in cases {
        assert_eq!(
            determinize(&input, &NfaBudget::unbounded(), &live())
                .unwrap()
                .into_nfa(),
            expected
        );
    }
}

#[test]
fn dense_closure_retains_the_exact_work_boundary() {
    let all: Vec<u32> = (0..8).collect();
    let loops: Vec<(u32, u32)> = all.iter().map(|&s| (s, s)).collect();
    let input = automaton(8, &all, &[], &[], &loops);
    assert!(determinize(&input, &NfaBudget::new(1, 1, 19), &live()).is_ok());
    assert_eq!(
        determinize(&input, &NfaBudget::new(1, 1, 18), &live()),
        Err(NfaError::Incomplete {
            operation: NfaOperation::Determinize,
            bound: NfaBound::Work
        })
    );
}

#[test]
fn unequal_product_universes_keep_epsilon_and_nonempty_words() {
    let a = automaton(65, &[0], &[64], &[(0, 64)], &[(64, 64)]);
    let b = automaton(2, &[0], &[1], &[], &[(0, 1), (1, 1)]);
    let inter = intersection(&a, &b, &NfaBudget::unbounded(), &live()).unwrap();
    let diff = difference(&a, &b, &NfaBudget::unbounded(), &live()).unwrap();
    let comp = complement(&a, &NfaBudget::unbounded(), &live()).unwrap();
    for length in 0..=2 {
        let word = vec![CodePoint::new(97).unwrap(); length];
        for (nfa, expected) in [
            (&*inter, length > 0),
            (&*diff, length == 0),
            (&*comp, false),
        ] {
            assert_eq!(
                crate::engine::nfa::operations::membership(
                    nfa,
                    &word,
                    &NfaBudget::unbounded(),
                    &live()
                )
                .unwrap(),
                expected
            );
        }
    }
}
