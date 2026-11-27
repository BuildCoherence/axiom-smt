//! The kernel publishes an UNSAT only when a checked certificate covers its closures.

use super::*;
use crate::query::CheckLimits;

fn live() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

fn system(assertions: &str) -> System {
    super::super::stab_reader::read_text(&format!(
        "(set-logic QF_S)\n(declare-const x String)\n(declare-const y String)\n{assertions}\n(check-sat)\n"
    ))
    .unwrap()
}

fn bounded() -> NfaBudget {
    NfaBudget::new(200_000, 800_000, 10_000)
}

/// `xx = "ab"` closes all three refined branches on empty noodle variables.
fn only_noodle_closures() -> System {
    system("(assert (= (str.++ x x) \"ab\"))")
}

#[test]
fn an_empty_noodle_variable_alone_is_incomplete_not_unsat() {
    let answer = decide_system(&only_noodle_closures(), bounded(), &live()).unwrap();
    assert!(
        matches!(
            answer,
            Answer::Incomplete(IncompleteReason::UncheckedClosure(
                ClosureKind::EmptyNoodleVariable
            ))
        ),
        "{answer:?}"
    );
}

#[test]
fn the_search_keeps_the_unchecked_closure_records() {
    let answer = search_system_using(
        &only_noodle_closures(),
        bounded(),
        &live(),
        build_independent_witness,
    )
    .unwrap();
    let Answer::Unsat {
        closures,
        membership_certificate: None,
        ..
    } = answer
    else {
        panic!("expected the uncertified closures, got {answer:?}");
    };
    assert_eq!(
        closures,
        (0..3)
            .map(|noodle| BranchClosure::EmptyNoodleVariable {
                assertion: 0,
                direction: 0,
                noodle,
                variable: 0
            })
            .collect::<Vec<_>>()
    );
}

#[test]
fn a_pin_contradiction_is_incomplete_not_unsat() {
    let answer = decide_system(
        &system("(assert (= x \"a\"))\n(assert (str.in_re x (str.to_re \"b\")))"),
        bounded(),
        &live(),
    )
    .unwrap();
    assert!(
        matches!(
            answer,
            Answer::Incomplete(IncompleteReason::UncheckedClosure(
                ClosureKind::PinMembership
            ))
        ),
        "{answer:?}"
    );
}

#[test]
fn a_certified_membership_emptiness_stays_unsat() {
    let answer = decide_system(
        &system("(assert (str.in_re x (re.inter (str.to_re \"a\") (str.to_re \"b\"))))"),
        bounded(),
        &live(),
    )
    .unwrap();
    assert!(
        matches!(
            answer,
            Answer::Unsat {
                membership_certificate: Some(_),
                ..
            }
        ),
        "{answer:?}"
    );
}

#[test]
fn an_empty_letter_inverse_is_unsat_only_with_its_certificate() {
    let text = "(set-logic QF_S)\n(declare-const y String)\n(declare-const y1 String)\n(declare-const x String)\n(declare-const z String)\n(assert (= y1 (str.replace_all y \"u\" \"A\")))\n(assert (= x (str.replace_all y1 \"a\" \"T\")))\n(assert (= x \"u\"))\n(assert (= z \"\"))\n(assert (str.contains y z))\n";
    let answer = super::super::stab_letter::decide(
        &super::super::stab_letter_reader::read(text).unwrap(),
        bounded(),
        &live(),
    )
    .unwrap();
    assert!(
        matches!(
            answer,
            Answer::Unsat {
                membership_certificate: Some(_),
                ref closures,
                ..
            } if *closures == vec![BranchClosure::EmptyVariable { variable: 0 }]
        ),
        "{answer:?}"
    );
}
