//! Where a term first occurs among the conjuncts of a query, against the reference walk.

use super::tests::prepared_script;
use super::*;

#[test]
fn symmetry_occurrence_reference_is_counted_when_enabled() {
    let (_, snapshot, _) =
        prepared_script("(set-logic QF_UF)(declare-const p Bool)(assert p)(check-sat)");
    let _references = crate::engine::recompute_switch::set_off_for_test(false);
    let before = crate::engine::recompute_switch::reference_walks();
    assert!(crate::engine::encode::symmetry_range_occurrence(
        &snapshot,
        snapshot.assertions()[0].term,
    )
    .is_some());
    assert_eq!(
        crate::engine::recompute_switch::reference_walks(),
        before + 1
    );
}

#[test]
fn symmetry_occurrences_keep_first_conjunction_paths_and_input_occurrences() {
    let (_, snapshot, _) = prepared_script(
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)
         (declare-const r Bool)(declare-const s Bool)(declare-const t Bool)
         (assert (and (and p q) (and q r)))
         (assert (and r s))(assert (and r s))(check-sat-assuming (s t))",
    );
    let first = &snapshot.assertions()[0];
    let second = &snapshot.assertions()[1];
    let top = snapshot.term(first.term).unwrap();
    let left = snapshot.term(top.arguments[0]).unwrap();
    let right = snapshot.term(top.arguments[1]).unwrap();
    let second_args = snapshot.term(second.term).unwrap();
    for (term, occurrence, path) in [
        (first.term, InputOccurrence::Assertion(first.id), vec![]),
        (
            left.arguments[0],
            InputOccurrence::Assertion(first.id),
            vec![0, 0],
        ),
        (
            left.arguments[1],
            InputOccurrence::Assertion(first.id),
            vec![0, 1],
        ),
        (
            right.arguments[1],
            InputOccurrence::Assertion(first.id),
            vec![1, 1],
        ),
        (
            second_args.arguments[1],
            InputOccurrence::Assertion(second.id),
            vec![1],
        ),
        (
            snapshot.assumptions()[1].term,
            InputOccurrence::Assumption(1),
            vec![],
        ),
    ] {
        assert_eq!(
            symmetry_range_occurrence(&snapshot, term),
            Some((occurrence, path.into_boxed_slice())),
        );
    }
    for id in 0..snapshot.term_table().len() as u32 {
        let term = snapshot.term_table().node(id).term;
        assert_eq!(
            symmetry_range_occurrence(&snapshot, term),
            symmetry_range_occurrence_reference(&snapshot, term),
        );
    }
}

#[test]
fn symmetry_occurrences_do_not_descend_disjunctions_or_alias_foreign_terms() {
    let (_, snapshot, _) = prepared_script(
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)
         (assert (or p q))(check-sat)",
    );
    for &term in &snapshot
        .term(snapshot.assertions()[0].term)
        .unwrap()
        .arguments
    {
        assert_eq!(symmetry_range_occurrence(&snapshot, term), None);
    }
    let (_, foreign, _) = prepared_script(
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)
         (assert (or p q))(check-sat)",
    );
    assert_eq!(
        symmetry_range_occurrence(&snapshot, foreign.assertions()[0].term),
        None,
    );
}
