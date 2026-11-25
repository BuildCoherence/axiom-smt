//! The split of memberships of concatenations by hand: the reader's
//! pieces, a refutation in every case, a model in one, a shared variable,
//! negation through the complement, the case and complement bounds, and a
//! seeded comparison against every assignment of short words.

use super::generated_tests::{regex, Rng};
use super::reader::read_script;
use super::recheck::recheck;
use super::tests::{budgets, live};
use super::{
    solve, Formula, IntRelation, IntTerm, LengthBudgets, LengthIncomplete, LengthVerdict, Piece,
    Script, UnsatBasis,
};
use crate::certify::string_eval::{StrEvalResult, WorkBudget};
use crate::engine::nfa::{NfaBudget, NfaError, NfaOperation};
use crate::exact::ExactInteger;
use crate::regular_language::CodePoint;

fn cp(c: char) -> CodePoint {
    CodePoint::new(c as u32).expect("a letter")
}

fn word(text: &str) -> Vec<CodePoint> {
    text.chars().map(cp).collect()
}

fn declare(vars: &str) -> String {
    vars.split(' ')
        .map(|v| format!("(declare-const {v} String)"))
        .collect()
}

fn verdict_with(text: &str, budgets: &LengthBudgets) -> LengthVerdict {
    let read = read_script(text).expect("a script the reader reads");
    solve(&read.script, budgets, &live())
}

fn verdict(text: &str) -> LengthVerdict {
    verdict_with(text, &budgets())
}

#[test]
fn the_reader_flattens_a_concatenation_into_pieces() {
    let text = declare("x y")
        + "(assert (str.in_re (str.++ x (str.++ \"a\" \"\") (str.++ \"b\" y) x) re.all))\
           (assert (str.in_re (str.++ \"\" x) re.all))\
           (assert (not (str.in_re (str.++ \"ab\" \"c\") re.none)))";
    let read = read_script(&text).expect("a read script");
    let Formula::InConcat { pieces, .. } = &read.script.assertions[0] else {
        panic!("a membership of a concatenation");
    };
    let expected = vec![
        Piece::Var(0),
        Piece::Word(word("ab")),
        Piece::Var(1),
        Piece::Var(0),
    ];
    assert_eq!(pieces, &expected);
    assert!(matches!(
        read.script.assertions[1],
        Formula::InRe { var: 0, .. }
    ));
    let Formula::Not(inner) = &read.script.assertions[2] else {
        panic!("a negation");
    };
    let Formula::InConcat { pieces, .. } = inner.as_ref() else {
        panic!("a membership of a concatenation");
    };
    assert_eq!(pieces, &vec![Piece::Word(word("abc"))]);
    let other = declare("x") + "(assert (str.in_re (str.at x 0) re.all))";
    assert!(read_script(&other).is_err());
}

#[test]
fn a_concatenation_refuted_in_every_case_is_unsat_by_the_split() {
    // The library's shape: x z y in z*, x and y over a..u, x not empty.
    // The minimal automaton of z* has one live state: every piece starts
    // and ends there, one case, and x in z* and in a..u+ is empty.
    let text = declare("x y")
        + "(assert (str.in_re (str.++ x \"z\" y) (re.* (str.to_re \"z\"))))\
           (assert (str.in_re y (re.* (re.range \"a\" \"u\"))))\
           (assert (str.in_re x (re.* (re.range \"a\" \"u\"))))\
           (assert (not (str.in_re x (str.to_re \"\"))))";
    assert_eq!(
        verdict(&text),
        LengthVerdict::Unsat(UnsatBasis::CaseSplit { cases: 1 })
    );
}

#[test]
fn a_model_in_one_case_is_sat_and_rechecked() {
    let text = declare("x y")
        + "(assert (str.in_re (str.++ x \"b\" y) (re.++ (re.* (str.to_re \"a\")) (str.to_re \"b\") (re.* (str.to_re \"c\")))))\
           (assert (= (str.len x) 2))\
           (assert (= (str.len y) 1))";
    let LengthVerdict::Sat { words, .. } = verdict(&text) else {
        panic!("sat expected");
    };
    assert_eq!(words, vec![word("aa"), word("c")]);
}

#[test]
fn a_shared_variable_lies_in_every_one_of_its_segments() {
    // x x in a b*: the first x starts with a, the second has no a.
    let unsat = declare("x")
        + "(assert (str.in_re (str.++ x x) (re.++ (str.to_re \"a\") (re.* (str.to_re \"b\")))))";
    assert!(matches!(
        verdict(&unsat),
        LengthVerdict::Unsat(UnsatBasis::CaseSplit { .. })
    ));
    // x x in (ab)*, x of two letters: x = ab.
    let sat = declare("x")
        + "(assert (str.in_re (str.++ x x) (re.* (str.to_re \"ab\"))))\
           (assert (= (str.len x) 2))";
    let LengthVerdict::Sat { words, .. } = verdict(&sat) else {
        panic!("sat expected");
    };
    assert_eq!(words, vec![word("ab")]);
}

#[test]
fn a_negated_concatenation_splits_over_the_complement() {
    // x a is in a* whenever x is: the negation is refuted.
    let unsat = declare("x")
        + "(assert (not (str.in_re (str.++ x \"a\") (re.* (str.to_re \"a\")))))\
           (assert (str.in_re x (re.* (str.to_re \"a\"))))";
    assert!(matches!(
        verdict(&unsat),
        LengthVerdict::Unsat(UnsatBasis::CaseSplit { .. })
    ));
    let sat = declare("x")
        + "(assert (not (str.in_re (str.++ x \"a\") (re.* (str.to_re \"a\")))))\
           (assert (= (str.len x) 1))";
    let LengthVerdict::Sat { words, .. } = verdict(&sat) else {
        panic!("sat expected");
    };
    assert_eq!(words.len(), 1);
    assert_ne!(words[0], word("a"));
}

#[test]
fn an_exhausted_complement_budget_is_incomplete_never_unsat() {
    let text = declare("x")
        + "(assert (not (str.in_re (str.++ x \"a\") (re.* (str.to_re \"ab\")))))\
           (assert (str.in_re x (str.to_re \"b\")))";
    let tight = LengthBudgets {
        automaton: NfaBudget::new(100_000, 1_000_000, 40),
        ..budgets()
    };
    assert!(matches!(
        verdict_with(&text, &tight),
        LengthVerdict::Incomplete(LengthIncomplete::Automaton(NfaError::Incomplete {
            operation: NfaOperation::Complement,
            ..
        }))
    ));
}

#[test]
fn more_cases_than_the_bound_is_incomplete_never_unsat() {
    // Two refuted cases: x and y each a, or x empty and y aa; x is b.
    let text = declare("x y")
        + "(assert (str.in_re (str.++ x y) (re.union (str.to_re \"aa\") (str.to_re \"a\"))))\
           (assert (str.in_re x (str.to_re \"b\")))";
    let all = verdict(&text);
    let LengthVerdict::Unsat(UnsatBasis::CaseSplit { cases }) = all else {
        panic!("unsat expected, got {all:?}");
    };
    assert!(cases >= 2, "{cases} cases");
    let one_short = LengthBudgets {
        cases: cases - 1,
        ..budgets()
    };
    assert_eq!(
        verdict_with(&text, &one_short),
        LengthVerdict::Incomplete(LengthIncomplete::CaseBound { cases: cases - 1 })
    );
}

#[test]
fn more_choices_across_memberships_than_the_bound_is_incomplete() {
    // x y in {a, aa}, twice: the minimal automaton has three live states,
    // so five sequences each, under the bound; the choices are five for
    // the first membership and five under each of them for the second,
    // thirty, every case refuted by |x| = 5.
    let membership =
        "(assert (str.in_re (str.++ x y) (re.union (str.to_re \"a\") (str.to_re \"aa\"))))";
    let text = declare("x y") + membership + membership + "(assert (= (str.len x) 5))";
    assert_eq!(
        verdict(&text),
        LengthVerdict::Unsat(UnsatBasis::CaseSplit { cases: 30 })
    );
    let one_short = LengthBudgets {
        cases: 29,
        ..budgets()
    };
    assert_eq!(
        verdict_with(&text, &one_short),
        LengthVerdict::Incomplete(LengthIncomplete::CaseBound { cases: 29 })
    );
}

#[test]
fn every_case_is_enumerated_before_unsat() {
    // The automaton of (a|b)(a|b)c has four live states on its one path:
    // x ends at each, y ends at the last, and |x| = 3 refutes all four.
    let text = declare("x y")
        + "(assert (str.in_re (str.++ x y) (re.++ (re.range \"a\" \"b\") (re.range \"a\" \"b\") (str.to_re \"c\"))))\
           (assert (= (str.len x) 3))\
           (assert (= y \"c\"))";
    assert_eq!(
        verdict(&text),
        LengthVerdict::Unsat(UnsatBasis::CaseSplit { cases: 4 })
    );
}

#[test]
fn an_undecided_case_is_incomplete_never_unsat() {
    // The one case of x y in re.all has a model with x of five letters,
    // beyond a witness bound of two: that case is undecided.
    let text = declare("x y")
        + "(assert (str.in_re (str.++ x y) re.all))\
           (assert (= (str.len x) 5))";
    assert!(matches!(verdict(&text), LengthVerdict::Sat { .. }));
    let tight = LengthBudgets {
        witness_length: 2,
        ..budgets()
    };
    let found = verdict_with(&text, &tight);
    assert!(
        matches!(
            found,
            LengthVerdict::Incomplete(LengthIncomplete::WitnessBound { var: 0 })
        ),
        "{found:?}"
    );
}

/// A seeded script over two string variables: one or two memberships of
/// concatenations, either polarity, of the variables and short literals,
/// and sometimes a membership of a variable alone.
fn seeded(seed: u64) -> Script {
    let mut rng = Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
    let mut assertions = Vec::new();
    for _ in 0..1 + rng.below(2) {
        let pieces: Vec<Piece> = (0..1 + rng.below(3))
            .map(|_| match rng.below(4) {
                0 => Piece::Word(word(["a", "b", "ab"][rng.below(3) as usize])),
                k => Piece::Var((k % 2) as u32),
            })
            .collect();
        let depth = 1 + rng.below(2) as u32;
        let membership = Formula::InConcat {
            pieces,
            language: regex(&mut rng, depth),
        };
        assertions.push(if rng.below(3) == 0 {
            Formula::Not(Box::new(membership))
        } else {
            membership
        });
    }
    if rng.below(2) == 0 {
        let depth = 1 + rng.below(2) as u32;
        assertions.push(Formula::InRe {
            var: rng.below(2) as u32,
            language: regex(&mut rng, depth),
        });
    }
    if rng.below(2) == 0 {
        assertions.push(Formula::Compare(
            IntTerm::Len(rng.below(2) as u32),
            IntRelation::Le,
            IntTerm::Const(ExactInteger::from(rng.below(3) as i64)),
        ));
    }
    Script {
        string_vars: 2,
        int_vars: 0,
        assertions,
    }
}

/// Every word over {a, b, c} of at most two letters.
fn short_words() -> Vec<Vec<CodePoint>> {
    let mut out = vec![Vec::new()];
    for c in ['a', 'b', 'c'] {
        out.push(vec![cp(c)]);
    }
    for c in ['a', 'b', 'c'] {
        for d in ['a', 'b', 'c'] {
            out.push(vec![cp(c), cp(d)]);
        }
    }
    out
}

#[test]
fn seeded_splits_never_refute_a_short_model() {
    let words = short_words();
    let (mut sat, mut unsat, mut other) = (0, 0, 0);
    for seed in 1..=400 {
        let script = seeded(seed);
        let verdict = solve(&script, &budgets(), &live());
        let short_model = words.iter().any(|x| {
            words.iter().any(|y| {
                let assignment = [x.clone(), y.clone()];
                recheck(
                    &script,
                    &assignment,
                    &[],
                    WorkBudget::new(1_000_000),
                    &live(),
                ) == StrEvalResult::Valid
            })
        });
        match verdict {
            LengthVerdict::Sat { .. } => sat += 1,
            LengthVerdict::Unsat(basis) => {
                assert!(!short_model, "seed {seed}: {basis:?} with a short model");
                unsat += 1;
            }
            _ => other += 1,
        }
    }
    assert!(
        sat > 100 && unsat > 30,
        "sat {sat} unsat {unsat} other {other}"
    );
    assert!(other <= 20, "sat {sat} unsat {unsat} other {other}");
}
