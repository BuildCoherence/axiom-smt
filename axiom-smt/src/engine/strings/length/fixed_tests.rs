//! The fixed-length word construction: equations equate positions,
//! literals fix letters, automata read words through the fixed letters,
//! and free positions take their class's own letter.

use std::rc::Rc;

use super::{explained_conflict, fixed_words, FixedFailure, FixedInput};
use crate::check_control::CheckControl;
use crate::engine::strings::driver::LENGTH_BUDGETS;
use crate::engine::strings::length::Piece;
use crate::engine::strings::Builder;
use crate::engine::strings::RegExpr;
use crate::query::CheckLimits;
use crate::regular_language::{CodePoint, Nfa};

fn word(text: &str) -> Vec<CodePoint> {
    text.chars()
        .map(|c| CodePoint::new(u32::from(c)).unwrap())
        .collect()
}

fn control() -> Rc<CheckControl> {
    Rc::new(CheckControl::new(&CheckLimits::default()))
}

fn automaton(expr: &RegExpr) -> Nfa {
    let control = control();
    Builder::new(LENGTH_BUDGETS.automaton)
        .build(expr, &control)
        .unwrap()
        .nfa()
        .clone()
}

fn universal() -> Nfa {
    Nfa::universal().nfa().clone()
}

fn build(
    lengths: &[u64],
    automata: &[Nfa],
    constrained: &[bool],
    equations: &[(Vec<Piece>, Vec<Piece>)],
) -> Result<Vec<Vec<CodePoint>>, FixedFailure> {
    let fresh = word("xyz");
    let input = FixedInput {
        lengths,
        automata,
        constrained,
        equations,
        fresh: &fresh,
    };
    fixed_words(&input, &LENGTH_BUDGETS, &control())
}

#[test]
fn an_equation_carries_literal_letters_onto_its_variables() {
    // x = "ab" ++ y and y = "c": x is "abc".
    let equations = vec![
        (
            vec![Piece::Var(0)],
            vec![Piece::Word(word("ab")), Piece::Var(1)],
        ),
        (vec![Piece::Var(1)], vec![Piece::Word(word("c"))]),
    ];
    let words = build(
        &[3, 1],
        &[universal(), universal()],
        &[false, false],
        &equations,
    )
    .unwrap();
    assert_eq!(words, vec![word("abc"), word("c")]);
}

#[test]
fn free_positions_take_distinct_class_letters() {
    // Two unrelated variables of length one get different letters.
    let words = build(&[1, 1], &[universal(), universal()], &[false, false], &[]).unwrap();
    assert_ne!(words[0], words[1]);
}

#[test]
fn a_membership_reads_its_word_through_the_fixed_letters() {
    // x = y ++ "b", x in a*b: y must be "a"s.
    let star_a_b = RegExpr::Concat {
        e0: Box::new(RegExpr::Star(Box::new(RegExpr::ToRe { word: word("a") }))),
        e1: Box::new(RegExpr::ToRe { word: word("b") }),
    };
    let equations = vec![(
        vec![Piece::Var(0)],
        vec![Piece::Var(1), Piece::Word(word("b"))],
    )];
    let words = build(
        &[3, 2],
        &[automaton(&star_a_b), universal()],
        &[true, false],
        &equations,
    )
    .unwrap();
    assert_eq!(words, vec![word("aab"), word("aa")]);
}

#[test]
fn conflicting_letters_and_lengths_are_failures() {
    let clash = vec![
        (vec![Piece::Var(0)], vec![Piece::Word(word("a"))]),
        (vec![Piece::Var(0)], vec![Piece::Word(word("b"))]),
    ];
    assert_eq!(
        build(&[1], &[universal()], &[false], &clash),
        Err(FixedFailure::Conflict)
    );
    let long = vec![(vec![Piece::Var(0)], vec![Piece::Word(word("ab"))])];
    assert_eq!(
        build(&[1], &[universal()], &[false], &long),
        Err(FixedFailure::Conflict)
    );
    let none = automaton(&RegExpr::ToRe { word: word("a") });
    let fixed = vec![(vec![Piece::Var(0)], vec![Piece::Word(word("b"))])];
    assert_eq!(
        build(&[1], &[none], &[true], &fixed),
        Err(FixedFailure::NoWord { var: 0 })
    );
}

#[test]
fn a_variable_that_reads_no_word_reads_first_on_the_next_try() {
    // x in a|b reads first, being shortest, and takes "a"; y = x ++ z and
    // y in "bb" then reads nothing until y reads first.
    let a_or_b = RegExpr::Union {
        e0: Box::new(RegExpr::ToRe { word: word("a") }),
        e1: Box::new(RegExpr::ToRe { word: word("b") }),
    };
    let equations = vec![(vec![Piece::Var(1)], vec![Piece::Var(0), Piece::Var(2)])];
    let words = build(
        &[1, 2, 1],
        &[
            automaton(&a_or_b),
            automaton(&RegExpr::ToRe { word: word("bb") }),
            universal(),
        ],
        &[true, true, false],
        &equations,
    )
    .unwrap();
    assert_eq!(words, vec![word("b"), word("bb"), word("b")]);
}

#[test]
fn every_constrained_variable_can_move_ahead_after_reading_no_word() {
    let a_or_b = RegExpr::Union {
        e0: Box::new(RegExpr::ToRe { word: word("a") }),
        e1: Box::new(RegExpr::ToRe { word: word("b") }),
    };
    let mut lengths = Vec::new();
    let mut automata = Vec::new();
    let mut constrained = Vec::new();
    let mut equations = Vec::new();
    let mut expected = Vec::new();
    for pair in 0..6 {
        let x = pair * 3;
        let y = x + 1;
        let z = x + 2;
        lengths.extend([1, 2, 1]);
        automata.extend([
            automaton(&a_or_b),
            automaton(&RegExpr::ToRe { word: word("bb") }),
            universal(),
        ]);
        constrained.extend([true, true, false]);
        equations.push((vec![Piece::Var(y)], vec![Piece::Var(x), Piece::Var(z)]));
        expected.extend([word("b"), word("bb"), word("b")]);
    }
    assert_eq!(
        build(&lengths, &automata, &constrained, &equations).unwrap(),
        expected
    );
}

#[test]
fn a_free_position_keeps_its_own_letter_when_the_automaton_allows_it() {
    // x in "ab" | "xy": its positions prefer the fresh letters x and y.
    let either = RegExpr::Union {
        e0: Box::new(RegExpr::ToRe { word: word("ab") }),
        e1: Box::new(RegExpr::ToRe { word: word("xy") }),
    };
    let words = build(&[2], &[automaton(&either)], &[true], &[]).unwrap();
    assert_eq!(words, vec![word("xy")]);
}

#[test]
fn a_clash_is_explained_by_the_chain_of_alignments_between_two_words() {
    // x = p ++ "b" ++ q and x = r ++ "E" ++ s with |p| = |r| = 0.
    let equations = vec![
        (
            vec![Piece::Var(0)],
            vec![Piece::Var(1), Piece::Word(word("b")), Piece::Var(2)],
        ),
        (
            vec![Piece::Var(0)],
            vec![Piece::Var(3), Piece::Word(word("E")), Piece::Var(4)],
        ),
    ];
    let steps = explained_conflict(&[2, 0, 1, 0, 1], &equations)
        .unwrap()
        .expect("a clash");
    // From the word "b" into x, then from x out to the word "E".
    assert_eq!(steps.len(), 2, "{steps:?}");
    assert_eq!((steps[0].0.equation, steps[0].1), (0, false));
    assert_eq!((steps[1].0.equation, steps[1].1), (1, true));
    // With |p| = 0 and |r| = 1 the letters meet no clash.
    assert_eq!(explained_conflict(&[2, 0, 1, 1, 0], &equations), Ok(None));
}

#[test]
fn a_clash_through_two_variables_names_every_alignment_between() {
    // x = y, y = "a" ++ z, x = "b" ++ w: the clash runs from "a" through y
    // and x to "b".
    let equations = vec![
        (vec![Piece::Var(0)], vec![Piece::Var(1)]),
        (
            vec![Piece::Var(1)],
            vec![Piece::Word(word("a")), Piece::Var(2)],
        ),
        (
            vec![Piece::Var(0)],
            vec![Piece::Word(word("b")), Piece::Var(3)],
        ),
    ];
    let steps = explained_conflict(&[1, 1, 0, 0], &equations)
        .unwrap()
        .expect("a clash");
    let used: Vec<usize> = steps.iter().map(|(a, _)| a.equation).collect();
    assert_eq!(used, vec![1, 0, 2], "{steps:?}");
    // The chain enters x = y at y, its right side.
    assert!(!steps[1].1, "{steps:?}");
}
