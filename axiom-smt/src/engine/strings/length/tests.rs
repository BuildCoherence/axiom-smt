//! The slice by hand: lasso pairs against enumerated lengths, isolated
//! lengths, variables tied by a sum, an empty intersection, a length
//! outside every pair, the integer relaxation, the witness, the
//! refusals, and the bounds.

use std::rc::Rc;

use super::lasso::{length_pairs, variable_automaton, LassoPair};
use super::reader::read_script;
use super::witness::word_of_length;
use super::{
    covering, solve, IntegerIncomplete, LengthBudgets, LengthIncomplete, LengthRefusal,
    LengthVerdict, UnsatBasis,
};
use crate::certify::string_eval::{StrEvalResult, StrIncompleteReason, WorkBudget};
use crate::check_control::CheckControl;
use crate::engine::nfa::operations::membership;
use crate::engine::nfa::{NfaBudget, NfaError};
use crate::exact::ExactInteger;
use crate::query::{CancellationToken, CheckLimits};
use crate::regular_language::CodePoint;

pub(super) fn budgets() -> LengthBudgets {
    LengthBudgets {
        automaton: NfaBudget::new(100_000, 1_000_000, 100_000_000),
        branches: 1_000,
        witness_length: 100_000,
        witness_work: 100_000_000,
        recheck: WorkBudget::new(10_000_000_000),
        cases: 10_000,
    }
}

pub(super) fn live() -> Rc<CheckControl> {
    Rc::new(CheckControl::new(&CheckLimits::default()))
}

/// The verdict of a script in SMT-LIB text.
fn verdict(text: &str) -> LengthVerdict {
    let read = read_script(text).expect("a script the reader reads");
    solve(&read.script, &budgets(), &live())
}

fn declare(vars: &str) -> String {
    vars.split(' ')
        .map(|v| format!("(declare-const {v} String)"))
        .collect()
}

/// The lasso pairs of the one membership `regex`.
fn pairs_of(regex: &str) -> Vec<LassoPair> {
    let text = format!("(declare-const x String)(assert (str.in_re x {regex}))");
    let read = read_script(&text).expect("a membership");
    let super::Formula::InRe { language, .. } = &read.script.assertions[0] else {
        panic!("a membership");
    };
    let control = live();
    let nfa = variable_automaton(&[(language.clone(), true)], &budgets().automaton, &control)
        .expect("an automaton");
    length_pairs(&nfa, &budgets().automaton, &control).expect("the pairs")
}

fn in_pairs(pairs: &[LassoPair], n: u32) -> bool {
    pairs.iter().any(|p| {
        if p.period == 0 {
            n == p.offset
        } else {
            n >= p.offset && (n - p.offset).is_multiple_of(p.period)
        }
    })
}

#[test]
fn covering_checks_periods_relative_to_the_pairs() {
    let pairs = (0..1025)
        .map(|offset| LassoPair {
            offset,
            period: 1025,
        })
        .collect();
    assert_eq!(
        covering(pairs),
        vec![LassoPair {
            offset: 0,
            period: 1,
        }]
    );
}

#[test]
fn covering_keeps_simplifying_small_unions_with_redundant_periods() {
    let pairs = [(0, 2), (1, 2), (0, 3), (0, 5)]
        .map(|(offset, period)| LassoPair { offset, period })
        .to_vec();
    assert_eq!(
        covering(pairs),
        vec![LassoPair {
            offset: 0,
            period: 1,
        }]
    );
}

#[test]
fn covering_keeps_pairs_when_some_lengths_are_missing() {
    let pairs = vec![LassoPair {
        offset: 0,
        period: 2,
    }];
    assert_eq!(covering(pairs.clone()), pairs);
}

#[test]
fn covering_keeps_pairs_when_the_common_period_exceeds_their_size() {
    let pairs = [2, 3]
        .map(|period| LassoPair { offset: 0, period })
        .to_vec();
    assert_eq!(covering(pairs.clone()), pairs);
}

#[test]
fn covering_keeps_pairs_when_the_common_period_overflows() {
    let pairs = [2, 3_000_000_001, 4_294_967_291]
        .map(|period| LassoPair { offset: 0, period })
        .to_vec();
    assert_eq!(covering(pairs.clone()), pairs);
}

const ENUMERATED: &[&str] = &[
    "(re.* (str.to_re \"aa\"))",
    "(re.++ (str.to_re \"a\") (re.* (str.to_re \"aaa\")))",
    "(re.union (str.to_re \"ab\") (re.* (str.to_re \"bbb\")))",
    "(re.++ (re.* (str.to_re \"ab\")) (re.opt (str.to_re \"b\")))",
    "(re.inter (re.* (re.range \"a\" \"b\")) (re.* (str.to_re \"aaa\")))",
    "(re.comp (re.* (str.to_re \"aa\")))",
    "((_ re.loop 2 5) (re.union (str.to_re \"a\") (str.to_re \"bb\")))",
    "((_ re.^ 3) (re.+ (str.to_re \"ab\")))",
    "(re.diff (re.* re.allchar) (re.++ re.all (str.to_re \"a\")))",
    "(re.union (re.++ (str.to_re \"aaaa\") (re.* (str.to_re \"aaaaaa\"))) (str.to_re \"b\"))",
    "(re.inter (re.* (str.to_re \"aa\")) (re.* (str.to_re \"aaa\")))",
    "re.none",
];

#[test]
fn lasso_pairs_match_the_enumerated_lengths() {
    // Every word over {a, b} up to length 10, by the library's own
    // membership, against the lengths the pairs denote.
    let control = live();
    let budget = budgets().automaton;
    for regex in ENUMERATED {
        let text = format!("(declare-const x String)(assert (str.in_re x {regex}))");
        let read = read_script(&text).expect("a membership");
        let super::Formula::InRe { language, .. } = &read.script.assertions[0] else {
            panic!("a membership");
        };
        let nfa = variable_automaton(&[(language.clone(), true)], &budget, &control).unwrap();
        let pairs = length_pairs(&nfa, &budget, &control).unwrap();
        for n in 0..=10u32 {
            let accepted = (0..1u32 << n).any(|bits| {
                let word: Vec<CodePoint> = (0..n)
                    .map(|i| CodePoint::new(0x61 + ((bits >> i) & 1)).unwrap())
                    .collect();
                membership(&nfa, &word, &budget, &control).unwrap()
            });
            assert_eq!(
                in_pairs(&pairs, n),
                accepted,
                "{regex} at length {n}: {pairs:?}"
            );
        }
    }
}

#[test]
fn isolated_lengths_have_no_period() {
    let pairs = pairs_of("(re.union (str.to_re \"ab\") (str.to_re \"abcd\"))");
    assert_eq!(
        pairs,
        vec![
            LassoPair {
                offset: 2,
                period: 0
            },
            LassoPair {
                offset: 4,
                period: 0
            }
        ]
    );
}

#[test]
fn a_periodic_language_has_its_tail_and_cycle_pairs() {
    // The determinized path is not minimized: length 1 is a tail state,
    // and the cycle of period 3 starts at length 4.
    let pairs = pairs_of("(re.++ (str.to_re \"a\") (re.* (str.to_re \"aaa\")))");
    assert_eq!(
        pairs,
        vec![
            LassoPair {
                offset: 1,
                period: 0
            },
            LassoPair {
                offset: 4,
                period: 3
            }
        ]
    );
}

#[test]
fn two_variables_tied_by_a_sum_are_sat_with_rechecked_words() {
    let text = declare("x y")
        + "(assert (str.in_re x (re.* (str.to_re \"ab\"))))\
           (assert (str.in_re y (re.++ (str.to_re \"c\") (re.* (str.to_re \"cc\")))))\
           (assert (= (+ (str.len x) (str.len y)) 7))\
           (assert (>= (str.len x) 4))";
    let LengthVerdict::Sat { words, .. } = verdict(&text) else {
        panic!("sat expected");
    };
    assert_eq!(words[0].len() + words[1].len(), 7);
    assert!(words[0].len() >= 4 && words[0].len() % 2 == 0);
}

#[test]
fn an_empty_intersection_is_unsat_before_the_integer_step() {
    let text = declare("x")
        + "(assert (str.in_re x (re.* (str.to_re \"a\"))))\
           (assert (str.in_re x (re.+ (str.to_re \"b\"))))";
    assert_eq!(
        verdict(&text),
        LengthVerdict::Unsat(UnsatBasis::EmptyLanguage { var: 0 })
    );
}

#[test]
fn a_length_outside_every_pair_is_unsat_by_the_integer_step() {
    let text =
        declare("x") + "(assert (str.in_re x (re.* (str.to_re \"aa\"))))(assert (= (str.len x) 5))";
    assert_eq!(
        verdict(&text),
        LengthVerdict::Unsat(UnsatBasis::IntegerUnchecked)
    );
}

#[test]
fn a_length_in_the_last_pair_is_sat() {
    // Pairs (0,0), (2,0), (3,0), (4,2): length 6 is only in the last.
    let regex = "(re.union (str.to_re \"abc\") (re.* (str.to_re \"dd\")))";
    for (n, sat) in [(3, true), (6, true), (5, false)] {
        let text =
            declare("x") + &format!("(assert (str.in_re x {regex}))(assert (= (str.len x) {n}))");
        match verdict(&text) {
            LengthVerdict::Sat { words, .. } => {
                assert!(sat, "length {n}");
                assert_eq!(words[0].len(), n);
            }
            other => assert!(!sat, "length {n}: {other:?}"),
        }
    }
}

#[test]
fn a_negated_membership_complements_the_language() {
    let empty = declare("x")
        + "(assert (not (str.in_re x (re.* (str.to_re \"a\")))))(assert (= (str.len x) 0))";
    assert_eq!(
        verdict(&empty),
        LengthVerdict::Unsat(UnsatBasis::IntegerUnchecked)
    );
    let one = declare("x")
        + "(assert (not (str.in_re x (re.* (str.to_re \"a\")))))(assert (= (str.len x) 1))";
    let LengthVerdict::Sat { words, .. } = verdict(&one) else {
        panic!("sat expected");
    };
    assert_ne!(words[0], vec![CodePoint::new(0x61).unwrap()]);
}

#[test]
fn a_word_literal_is_a_singleton_membership() {
    let text = declare("x") + "(assert (= x \"abc\"))(assert (<= (str.len x) 2))";
    assert_eq!(
        verdict(&text),
        LengthVerdict::Unsat(UnsatBasis::IntegerUnchecked)
    );
    let text = declare("x") + "(assert (not (= x \"\")))(assert (<= (str.len x) 1))";
    let LengthVerdict::Sat { words, .. } = verdict(&text) else {
        panic!("sat expected");
    };
    assert_eq!(words[0].len(), 1);
}

#[test]
fn a_rational_solution_without_an_integer_one_is_unsat() {
    // Even plus even is never three, though k = 3/4 solves the
    // relaxation.
    let text = declare("x y")
        + "(assert (str.in_re x (re.* (str.to_re \"aa\"))))\
           (assert (str.in_re y (re.* (str.to_re \"bb\"))))\
           (assert (= (+ (str.len x) (str.len y)) 3))";
    assert_eq!(
        verdict(&text),
        LengthVerdict::Unsat(UnsatBasis::IntegerUnchecked)
    );
}

#[test]
fn an_integer_variable_is_solved_with_the_lengths() {
    let text = declare("x")
        + "(declare-const i Int)(assert (str.in_re x (re.+ (str.to_re \"a\"))))\
           (assert (= i (+ (str.len x) 2)))(assert (<= i 3))";
    let LengthVerdict::Sat { words, integers } = verdict(&text) else {
        panic!("sat expected");
    };
    assert_eq!(words[0].len(), 1);
    assert_eq!(integers, vec![ExactInteger::from(3)]);
}

#[test]
fn a_disjunction_of_length_atoms_picks_a_true_disjunct() {
    let text = declare("x")
        + "(assert (str.in_re x (re.* (str.to_re \"aaa\"))))\
           (assert (or (= (str.len x) 4) (= (str.len x) 6) (< (str.len x) 0)))";
    let LengthVerdict::Sat { words, .. } = verdict(&text) else {
        panic!("sat expected");
    };
    assert_eq!(words[0].len(), 6);
}

#[test]
fn every_length_is_nonnegative() {
    let text = declare("x") + "(assert (< (str.len x) 1))";
    let LengthVerdict::Sat { words, .. } = verdict(&text) else {
        panic!("sat expected");
    };
    assert!(words[0].is_empty());
    let text = declare("x") + "(assert (< (str.len x) 0))";
    assert_eq!(
        verdict(&text),
        LengthVerdict::Unsat(UnsatBasis::IntegerUnchecked)
    );
}

#[test]
fn the_witness_has_the_chosen_length_and_is_accepted() {
    let text = "(declare-const x String)(assert (str.in_re x (re.++ (re.* (str.to_re \"ab\")) (str.to_re \"c\"))))";
    let read = read_script(text).unwrap();
    let super::Formula::InRe { language, .. } = &read.script.assertions[0] else {
        panic!("a membership");
    };
    let control = live();
    let nfa =
        variable_automaton(&[(language.clone(), true)], &budgets().automaton, &control).unwrap();
    let word = word_of_length(&nfa, &ExactInteger::from(5), &budgets(), &control)
        .unwrap()
        .unwrap();
    let spelled: Vec<u32> = word.iter().map(|c| c.as_u32()).collect();
    assert_eq!(spelled, vec![0x61, 0x62, 0x61, 0x62, 0x63]);
    assert_eq!(
        word_of_length(&nfa, &ExactInteger::from(4), &budgets(), &control).unwrap(),
        None
    );
}

#[test]
fn the_witness_spells_the_lowest_letter_of_each_edge() {
    let text = "(declare-const x String)(assert (str.in_re x (re.* (re.range \"b\" \"d\"))))";
    let read = read_script(text).unwrap();
    let super::Formula::InRe { language, .. } = &read.script.assertions[0] else {
        panic!("a membership");
    };
    let control = live();
    let nfa =
        variable_automaton(&[(language.clone(), true)], &budgets().automaton, &control).unwrap();
    let word = word_of_length(&nfa, &ExactInteger::from(3), &budgets(), &control)
        .unwrap()
        .unwrap();
    let spelled: Vec<u32> = word.iter().map(|c| c.as_u32()).collect();
    assert_eq!(spelled, vec![0x62, 0x62, 0x62]);
}

#[test]
fn a_membership_under_a_disjunction_is_refused() {
    let text = declare("x") + "(assert (or (str.in_re x (str.to_re \"a\")) (= (str.len x) 3)))";
    assert_eq!(
        verdict(&text),
        LengthVerdict::Refused(LengthRefusal::MembershipUnderConnective)
    );
}

#[test]
fn a_product_of_two_lengths_is_refused() {
    let text = declare("x y") + "(assert (= (* (str.len x) (str.len y)) 6))";
    assert_eq!(
        verdict(&text),
        LengthVerdict::Refused(LengthRefusal::NonlinearTerm)
    );
}

#[test]
fn a_stopped_control_is_incomplete_never_a_verdict() {
    let token = CancellationToken::new();
    let control = Rc::new(CheckControl::new(&CheckLimits {
        cancellation: Some(token.clone()),
        ..Default::default()
    }));
    token.cancel();
    let text = declare("x") + "(assert (str.in_re x (re.* (str.to_re \"aa\"))))";
    let read = read_script(&text).unwrap();
    assert!(matches!(
        solve(&read.script, &budgets(), &control),
        LengthVerdict::Incomplete(LengthIncomplete::Automaton(NfaError::Stopped(_)))
    ));
}

#[test]
fn a_candidate_the_recheck_does_not_confirm_is_incomplete_never_sat() {
    // The same script and candidate: confirmed under the full re-check
    // budget, unconfirmed under a budget too small for the evaluator.
    let text = declare("x")
        + "(assert (str.in_re x (re.* (str.to_re \"ab\"))))\
         (assert (= (str.len x) 6))";
    let read = read_script(&text).unwrap();
    assert!(matches!(
        solve(&read.script, &budgets(), &live()),
        LengthVerdict::Sat { .. }
    ));
    let tight = LengthBudgets {
        recheck: WorkBudget::new(1),
        ..budgets()
    };
    assert!(matches!(
        solve(&read.script, &tight, &live()),
        LengthVerdict::Incomplete(LengthIncomplete::Recheck(StrEvalResult::Incomplete {
            reason: StrIncompleteReason::WorkBound { bound: 1 },
            ..
        }))
    ));
}

#[test]
fn an_automaton_bound_is_incomplete_never_unsat() {
    let text = declare("x")
        + "(assert (str.in_re x (re.* (str.to_re \"aaaaaaaa\"))))(assert (= (str.len x) 5))";
    let read = read_script(&text).unwrap();
    let mut small = budgets();
    small.automaton = NfaBudget::new(4, 64, 1_000);
    assert!(matches!(
        solve(&read.script, &small, &live()),
        LengthVerdict::Incomplete(LengthIncomplete::Automaton(NfaError::Incomplete { .. }))
    ));
}

#[test]
fn branching_beyond_the_budget_is_incomplete() {
    // 3a + 5b = 7 needs integer branching; with no branches allowed the
    // relaxation's answer is never taken.
    let text = declare("x y")
        + "(assert (str.in_re x (re.* (str.to_re \"aaa\"))))\
           (assert (str.in_re y (re.* (str.to_re \"bbbbb\"))))\
           (assert (= (+ (str.len x) (str.len y)) 7))";
    let read = read_script(&text).unwrap();
    let mut none = budgets();
    none.branches = 0;
    assert_eq!(
        solve(&read.script, &none, &live()),
        LengthVerdict::Incomplete(LengthIncomplete::Integer(IntegerIncomplete::BranchBudget))
    );
    assert_eq!(
        verdict(&text),
        LengthVerdict::Unsat(UnsatBasis::IntegerUnchecked)
    );
}

#[test]
fn a_witness_beyond_its_bound_is_incomplete() {
    let text = declare("x") + "(assert (= (str.len x) 50))";
    let read = read_script(&text).unwrap();
    let mut short = budgets();
    short.witness_length = 49;
    assert_eq!(
        solve(&read.script, &short, &live()),
        LengthVerdict::Incomplete(LengthIncomplete::WitnessBound { var: 0 })
    );
}

#[test]
fn constant_parts_fold_in_conjunctions_and_disjunctions() {
    let text = declare("x")
        + "(assert (str.in_re x (re.* (str.to_re \"aa\"))))\
           (assert (or (= (str.len x) 3) (<= 0 1)))";
    assert!(matches!(verdict(&text), LengthVerdict::Sat { .. }));
    let text = declare("x") + "(assert (and (> (str.len x) 0) (< 2 1)))";
    assert_eq!(
        verdict(&text),
        LengthVerdict::Unsat(UnsatBasis::ConstantFalse)
    );
}

/// A variable beyond the declared string variables is refused, never an
/// index panic, wherever it occurs.
#[test]
fn a_variable_out_of_range_is_refused() {
    use super::{Formula, Piece, Script};
    use crate::engine::strings::RegExpr;
    for formula in [
        Formula::InRe {
            var: 1,
            language: RegExpr::All,
        },
        Formula::WordIs {
            var: 1,
            word: Vec::new(),
        },
        Formula::InConcat {
            pieces: vec![Piece::Var(0), Piece::Var(1)],
            language: RegExpr::All,
        },
    ] {
        let script = Script {
            string_vars: 1,
            int_vars: 0,
            assertions: vec![formula],
        };
        assert_eq!(
            solve(&script, &budgets(), &live()),
            LengthVerdict::Refused(LengthRefusal::VariableOutOfRange)
        );
    }
}

#[test]
fn unary_lasso_keeps_unminimized_transients_and_dead_cycles() {
    use crate::engine::nfa::NfaBuilder;
    use crate::regular_language::{NfaSource, NfaStateId, MAX_STRING_CODE_POINT};
    let build = |states: u32, accepting: &[u32], epsilon: &[(u32, u32)], edges: &[(u32, u32)]| {
        let mut b = NfaBuilder::unbounded(NfaSource::Mathematical);
        for _ in 0..states {
            b.add_state().unwrap();
        }
        let id = NfaStateId::from_index;
        b.set_start(id(0)).unwrap();
        for &s in accepting {
            b.set_accepting(id(s)).unwrap();
        }
        for &(a, c) in epsilon {
            b.add_epsilon(id(a), id(c)).unwrap();
        }
        for &(a, c) in edges {
            b.add_labelled(id(a), 0, MAX_STRING_CODE_POINT, id(c))
                .unwrap();
        }
        b.freeze().unwrap()
    };
    let transient = build(2, &[1], &[(0, 1)], &[(1, 1)]);
    let minimal = build(1, &[0], &[], &[(0, 0)]);
    let finite = build(3, &[1], &[], &[(0, 1), (1, 2), (2, 2)]);
    assert_eq!(
        length_pairs(&transient, &NfaBudget::unbounded(), &live()).unwrap(),
        vec![
            LassoPair {
                offset: 0,
                period: 0
            },
            LassoPair {
                offset: 1,
                period: 1
            }
        ]
    );
    assert_eq!(
        length_pairs(&minimal, &NfaBudget::unbounded(), &live()).unwrap(),
        vec![LassoPair {
            offset: 0,
            period: 1
        }]
    );
    assert_eq!(
        length_pairs(&finite, &NfaBudget::unbounded(), &live()).unwrap(),
        vec![LassoPair {
            offset: 1,
            period: 0
        }]
    );
}
