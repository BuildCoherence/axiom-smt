//! Prefix cancellation preserves equation solutions and original-variable witnesses.

use super::super::stab::{
    decide_system, search_system, Answer, BranchClosure, ClosureKind, Equation, IncompleteReason,
};
use super::*;
use crate::query::{CancellationToken, CheckLimits};
use crate::regular_language::CodePoint;

fn live() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

fn word(text: &str) -> Vec<CodePoint> {
    text.chars()
        .map(|c| CodePoint::new(u32::from(c)).unwrap())
        .collect()
}

fn lit(text: &str) -> Piece {
    Piece::Lit(word(text))
}

fn one(lhs: Vec<Piece>, rhs: Vec<Piece>) -> System {
    System {
        nvars: 3,
        equations: vec![Equation { idx: 7, lhs, rhs }],
        memberships: vec![],
    }
}

fn cancel(system: &System) -> System {
    cancel_prefixes(system, NfaBudget::unbounded(), &live()).unwrap()
}

#[test]
fn equal_variable_prefixes_are_removed_from_both_sides() {
    let original = one(
        vec![Piece::Var(0), Piece::Var(1)],
        vec![Piece::Var(0), lit("a")],
    );
    let reduced = cancel(&original);
    assert_eq!(reduced.equations[0].lhs, vec![Piece::Var(1)]);
    assert_eq!(reduced.equations[0].rhs, vec![lit("a")]);
    assert_eq!(reduced.equations[0].idx, 7);
}

#[test]
fn unequal_variable_prefixes_are_preserved() {
    let original = one(vec![Piece::Var(0)], vec![Piece::Var(1), Piece::Var(0)]);
    let reduced = cancel(&original);
    assert_eq!(reduced.equations[0].lhs, original.equations[0].lhs);
    assert_eq!(reduced.equations[0].rhs, original.equations[0].rhs);
    assert!(matches!(
        decide_system(&original, NfaBudget::unbounded(), &live()).unwrap(),
        Answer::Incomplete(IncompleteReason::NotChainFree)
    ));
}

#[test]
fn partial_literal_prefixes_keep_the_remaining_letters() {
    let reduced = cancel(&one(
        vec![lit("abcd"), Piece::Var(0)],
        vec![lit("ab"), Piece::Var(1)],
    ));
    assert_eq!(reduced.equations[0].lhs, vec![lit("cd"), Piece::Var(0)]);
    assert_eq!(reduced.equations[0].rhs, vec![Piece::Var(1)]);
}

#[test]
fn a_literal_mismatch_ends_cancellation() {
    let reduced = cancel(&one(
        vec![lit("ab"), Piece::Var(0)],
        vec![lit("ac"), Piece::Var(1)],
    ));
    assert_eq!(reduced.equations[0].lhs, vec![lit("b"), Piece::Var(0)]);
    assert_eq!(reduced.equations[0].rhs, vec![lit("c"), Piece::Var(1)]);
}

#[test]
fn a_fully_consumed_literal_allows_the_next_prefix() {
    let reduced = cancel(&one(
        vec![lit("ab"), Piece::Var(0), Piece::Var(1)],
        vec![lit("ab"), Piece::Var(0), lit("z")],
    ));
    assert_eq!(reduced.equations[0].lhs, vec![Piece::Var(1)]);
    assert_eq!(reduced.equations[0].rhs, vec![lit("z")]);
}

#[test]
fn small_witnesses_satisfy_exactly_the_same_equations() {
    let original = one(
        vec![Piece::Var(0), lit("ab"), Piece::Var(1)],
        vec![Piece::Var(0), lit("a"), Piece::Var(2)],
    );
    let reduced = cancel(&original);
    for p in ["", "a", "b", "ab"] {
        for x in ["", "a", "b", "ab"] {
            for y in ["", "a", "b", "ab", "ba", "bab"] {
                let witness = vec![(0, word(p)), (1, word(x)), (2, word(y))];
                let check = |input| {
                    super::super::stab_solve::recheck_witness(
                        input,
                        &witness,
                        NfaBudget::unbounded(),
                        &live(),
                    )
                    .unwrap()
                };
                assert_eq!(check(&original), check(&reduced));
            }
        }
    }
}

fn read(assertions: &str) -> System {
    super::super::stab_reader::read_text(&format!("(set-logic QF_S)\n(declare-const p String)\n(declare-const x String)\n(declare-const unused String)\n(declare-const alias String)\n{assertions}\n(check-sat)\n")).unwrap()
}

#[test]
fn prefix_reduction_reconstructs_pins_and_aliases() {
    let input = read("(assert (= alias p))\n(assert (= (str.++ p \"a\" x) (str.++ p \"ab\")))\n(assert (str.in_re x (str.to_re \"b\")))");
    let answer = decide_system(&input, NfaBudget::unbounded(), &live()).unwrap();
    let Answer::Sat { witness } = answer else {
        panic!("expected a reconstructed witness, got {answer:?}");
    };
    assert_eq!(witness.iter().find(|(v, _)| *v == 1).unwrap().1, word("b"));
    assert_eq!(
        witness.iter().find(|(v, _)| *v == 0).unwrap().1,
        witness.iter().find(|(v, _)| *v == 3).unwrap().1
    );
    assert!(super::super::stab_solve::recheck_witness(
        &input,
        &witness,
        NfaBudget::unbounded(),
        &live()
    )
    .unwrap());
}

#[test]
fn a_cancelled_pin_uses_the_existing_membership_contradiction() {
    let input = read("(assert (= (str.++ p \"a\" x) (str.++ p \"ab\")))\n(assert (str.in_re x (str.to_re \"c\")))");
    let answer = decide_system(&input, NfaBudget::unbounded(), &live()).unwrap();
    assert!(matches!(
        answer,
        Answer::Incomplete(IncompleteReason::UncheckedClosure(
            ClosureKind::PinMembership
        ))
    ));
    let answer = search_system(&input, NfaBudget::unbounded(), &live()).unwrap();
    assert!(
        matches!(answer, Answer::Unsat { closures, .. } if matches!(&closures[..], [BranchClosure::PinMembership { .. }]))
    );
}

#[test]
fn unproved_literal_mismatches_remain_incomplete() {
    let input = read("(assert (= (str.++ p \"ab\") (str.++ p \"ac\")))");
    assert!(matches!(
        decide_system(&input, NfaBudget::unbounded(), &live()).unwrap(),
        Answer::Incomplete(IncompleteReason::WitnessRecheck)
    ));
}

#[test]
fn prefix_work_exhaustion_is_preserved() {
    let literals = one(
        vec![lit("abcdef"), Piece::Var(0)],
        vec![lit("abcdef"), Piece::Var(1)],
    );
    let variables = one(vec![Piece::Var(0); 4], vec![Piece::Var(0); 4]);
    for input in [literals, variables] {
        assert!(matches!(
            cancel_prefixes(&input, NfaBudget::new(100, 100, 4), &live()),
            Err(NfaError::Incomplete { .. })
        ));
    }
}

#[test]
fn prefix_cancellation_preserves_stop_control() {
    let token = CancellationToken::new();
    token.cancel();
    let control = CheckControl::new(&CheckLimits {
        cancellation: Some(token),
        ..CheckLimits::default()
    });
    assert!(matches!(
        cancel_prefixes(
            &System {
                nvars: 0,
                equations: vec![],
                memberships: vec![]
            },
            NfaBudget::unbounded(),
            &control
        ),
        Err(NfaError::Stopped(_))
    ));
}

#[test]
fn a_stop_after_inner_preprocessing_precedes_its_contradiction() {
    let input = read("(assert (= (str.++ p \"a\" x) (str.++ p \"ab\")))\n(assert (str.in_re x (str.to_re \"c\")))");
    let control = super::super::stab_tests::stop_at(8);
    assert!(matches!(
        decide_system(&input, NfaBudget::unbounded(), &control).unwrap(),
        Answer::Stopped
    ));
}
