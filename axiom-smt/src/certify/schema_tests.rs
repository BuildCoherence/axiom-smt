use super::*;
use crate::query::CheckLimits;
use crate::session::Session;

/// A binding of three assertions and two assumptions, with the assertion ids and terms in
/// assertion order.
fn binding() -> (CheckBinding, Vec<AssertionOccurrence>) {
    let mut session = Session::new();
    let bool_sort = session.bool_sort();
    let mut terms = Vec::new();
    for index in 0..5 {
        let declaration = session
            .declare(format!("p{index}"), &[], bool_sort)
            .unwrap();
        terms.push(session.apply(declaration, &[]).unwrap());
    }
    let occurrences = terms[..3]
        .iter()
        .map(|&term| AssertionOccurrence {
            id: session.assert(term, None).unwrap(),
            term,
        })
        .collect::<Vec<_>>();
    let snapshot = session
        .prepare_query(&[terms[3], terms[4]], CheckLimits::default())
        .unwrap();
    let binding = CheckBinding::for_snapshot(&snapshot).unwrap();
    assert!(occurrences.windows(2).all(|pair| pair[0].id < pair[1].id));
    assert_eq!(&*binding.assertions, &occurrences[..]);
    (binding, occurrences)
}

fn with_assertions(binding: &CheckBinding, assertions: &[AssertionOccurrence]) -> CheckBinding {
    CheckBinding {
        assertions: BindingSlice::Shared(assertions.into()),
        ..binding.clone()
    }
}

fn with_assumptions(binding: &CheckBinding, ordinals: &[u32]) -> CheckBinding {
    let assumptions = ordinals
        .iter()
        .map(|&ordinal| BoundAssumption {
            ordinal,
            ..binding.assumptions[0]
        })
        .collect::<Arc<[_]>>();
    CheckBinding {
        assumptions: BindingSlice::Shared(assumptions),
        ..binding.clone()
    }
}

#[test]
fn positional_needs_strictly_increasing_ids_and_ordinals_at_their_positions() {
    let (binding, occurrences) = binding();
    let [a, b, c] = [occurrences[0], occurrences[1], occurrences[2]];
    assert!(binding.positional());
    assert!(with_assertions(&binding, &[]).positional());
    assert!(with_assertions(&binding, &[a, c]).positional());
    assert!(!with_assertions(&binding, &[a, a]).positional());
    assert!(!with_assertions(&binding, &[a, b, b]).positional());
    assert!(!with_assertions(&binding, &[b, a]).positional());
    assert!(!with_assertions(&binding, &[a, c, b]).positional());
    assert!(with_assumptions(&binding, &[0, 1]).positional());
    assert!(!with_assumptions(&binding, &[1, 0]).positional());
    assert!(!with_assumptions(&binding, &[0, 0]).positional());
    assert!(!with_assumptions(&binding, &[1]).positional());
    assert!(!with_assumptions(&binding, &[0, 2]).positional());
}

#[test]
fn assertion_near_finds_every_bound_id_from_any_hint_and_no_id_in_a_gap() {
    let (binding, occurrences) = binding();
    let [a, b, c] = [occurrences[0], occurrences[1], occurrences[2]];
    let gapped = with_assertions(&binding, &[a, c]);
    for hint in [0, 1, 2, usize::MAX] {
        for (expected, occurrence) in [(1, c), (0, a)] {
            assert_eq!(
                gapped.assertion_near(occurrence.id, hint),
                Some((expected, occurrence.term)),
                "hint={hint}",
            );
        }
        assert_eq!(gapped.assertion_near(b.id, hint), None, "hint={hint}");
        for (expected, occurrence) in [(2, c), (0, a), (1, b)] {
            assert_eq!(
                binding.assertion_near(occurrence.id, hint),
                Some((expected, occurrence.term)),
                "hint={hint}",
            );
        }
    }
    assert_eq!(gapped.assertion_at(b.id), None);
}
