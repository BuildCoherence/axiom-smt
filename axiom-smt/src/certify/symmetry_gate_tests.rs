use super::*;
use crate::certify::schema::FreshTermId;
use crate::session::Session;

fn fixture_term<'a>(
    session: &'a Session,
) -> impl Fn(TermRef) -> Option<OrbitTerm<std::vec::IntoIter<TermRef>>> + 'a {
    move |reference: TermRef| -> Option<OrbitTerm<std::vec::IntoIter<TermRef>>> {
        let bool_sort = session.bool_sort();
        let fresh = |index: u32| TermRef::Fresh(FreshTermId::new(index));
        Some(match reference {
            r if r == fresh(0) => OrbitTerm {
                operator: Operator::Or,
                sort: bool_sort,
                arguments: vec![fresh(1), fresh(2)].into_iter(),
            },
            r if r == fresh(1) => OrbitTerm {
                operator: Operator::And,
                sort: bool_sort,
                arguments: vec![fresh(3), fresh(4)].into_iter(),
            },
            r if r == fresh(2) => OrbitTerm {
                operator: Operator::BoolConst(false),
                sort: bool_sort,
                arguments: std::vec::Vec::new().into_iter(),
            },
            r if r == fresh(3) => OrbitTerm {
                operator: Operator::BoolConst(true),
                sort: bool_sort,
                arguments: std::vec::Vec::new().into_iter(),
            },
            r if r == fresh(4) => OrbitTerm {
                operator: Operator::BoolConst(false),
                sort: bool_sort,
                arguments: std::vec::Vec::new().into_iter(),
            },
            _ => return None,
        })
    }
}

fn run_canonicalize() -> usize {
    let session = Session::new();
    let term = fixture_term(&session);
    let root = TermRef::Fresh(FreshTermId::new(0));
    let mut arena = QfUfOrbitCanonicalArenaV1::default();
    let mut memo = HashMap::default();
    let mut scratch = QfUfOrbitCanonicalScratchV1::<std::vec::IntoIter<TermRef>>::default();
    canonicalize(root, &[], &[], &term, &mut arena, &mut memo, &mut scratch).unwrap()
}

#[test]
fn symmetry_reference_gate_runs_and_catches_wrong_with_switch_unset() {
    let _on = reference_gate::set_off_for_test(false);
    let before = reference_gate::skipped();
    let before_run = reference_gate::run();
    let result = run_canonicalize();
    assert_eq!(
        reference_gate::run(),
        before_run + 1,
        "the reference did not run on the canonicalize call with the switch unset"
    );
    assert_eq!(
        reference_gate::skipped(),
        before,
        "the reference ran with the switch unset but was counted as skipped"
    );
    let session = Session::new();
    let term = fixture_term(&session);
    let root = TermRef::Fresh(FreshTermId::new(0));
    let mut arena = QfUfOrbitCanonicalArenaV1::default();
    let mut memo = HashMap::default();
    let mut scratch = QfUfOrbitCanonicalScratchV1::<std::vec::IntoIter<TermRef>>::default();
    let _ = canonicalize(root, &[], &[], &term, &mut arena, &mut memo, &mut scratch).unwrap();
    let previous_arena = arena.clone();
    let previous_memo = memo.clone();
    let caught = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        symmetry_canonical_matches(
            result + 1,
            result,
            &arena,
            &previous_arena,
            &memo,
            &previous_memo,
        );
    }));
    assert!(
        caught.is_err(),
        "a deliberately wrong current result was not caught with the switch unset"
    );
}

#[test]
fn symmetry_reference_gate_skips_and_counts_with_switch_set() {
    let _off = reference_gate::set_off_for_test(true);
    let before = reference_gate::skipped();
    let before_run = reference_gate::run();
    for _ in 0..3 {
        run_canonicalize();
    }
    assert_eq!(
        reference_gate::run(),
        before_run,
        "the reference ran even though the switch set"
    );
    assert_eq!(
        reference_gate::skipped(),
        before + 3,
        "the reference was not counted as skipped on each call with the switch set"
    );
}
