//! The decision entry: each decider's path, its order, the reasoned unknown,
//! stops inside each decider and a budget.

use std::rc::Rc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;
use std::time::Duration;

use super::*;
use crate::certify::string_eval::WorkBudget;
use crate::engine::strings::length::{Formula, LengthBudgets, Script, UnsatBasis};
use crate::engine::strings::stab::ClosureKind;
use crate::engine::strings::RegExpr;
use crate::query::CheckLimits;
use crate::regular_language::CodePoint;

fn live() -> Rc<CheckControl> {
    Rc::new(CheckControl::new(&CheckLimits::default()))
}

/// A control that stops at its `poll`-th poll.
fn stop_at(poll: u64) -> Rc<CheckControl> {
    let counter = Arc::new(AtomicUsize::new(0));
    let elapsed = move || {
        let n = counter.fetch_add(1, Ordering::SeqCst);
        Duration::from_millis(u64::try_from(n).expect("a poll count fits a u64"))
    };
    Rc::new(CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(Duration::from_millis(poll - 1)),
            ..CheckLimits::default()
        },
        elapsed,
    ))
}

fn budgets(stab: NfaBudget) -> StringBudgets {
    StringBudgets {
        stab,
        length: LengthBudgets {
            automaton: NfaBudget::new(100_000, 1_000_000, 100_000_000),
            branches: 1_000,
            witness_length: 100_000,
            witness_work: 100_000_000,
            recheck: WorkBudget::new(10_000_000_000),
            cases: 10_000,
        },
    }
}

fn wide() -> StringBudgets {
    budgets(NfaBudget::new(200_000, 800_000, 10_000))
}

fn equations(assertions: &str) -> System {
    super::super::stab_reader::read_text(&format!(
        "(set-logic QF_S)\n(declare-const x String)\n(declare-const y String)\n{assertions}\n(check-sat)\n"
    ))
    .unwrap()
}

fn word(text: &str) -> Vec<CodePoint> {
    text.chars()
        .map(|c| CodePoint::new(u32::from(c)).unwrap())
        .collect()
}

/// `x = w` and `x in to_re(r)` as a length script.
fn pinned_membership(w: &str, r: &str) -> Script {
    Script {
        string_vars: 1,
        int_vars: 0,
        assertions: vec![
            Formula::WordIs {
                var: 0,
                word: word(w),
            },
            Formula::InRe {
                var: 0,
                language: RegExpr::ToRe { word: word(r) },
            },
        ],
    }
}

fn decide(
    stab: Option<StabInput<'_>>,
    length: Option<&Script>,
    budgets: &StringBudgets,
    control: &Rc<CheckControl>,
) -> StringDecision {
    decide_strings(&StringInputs { stab, length }, budgets, control).unwrap()
}

#[test]
fn the_stabilization_kernel_answers_first() {
    let system = equations("(assert (= x \"a\"))");
    let script = pinned_membership("a", "a");
    let decision = decide(
        Some(StabInput::Equations(&system)),
        Some(&script),
        &wide(),
        &live(),
    );
    let StringDecision::Sat(StringModel::Stab(witness)) = decision else {
        panic!("expected the stabilization witness, got {decision:?}");
    };
    assert_eq!(witness[0].1, word("a"));
}

#[test]
fn a_certified_membership_emptiness_is_unsat() {
    let system = equations("(assert (str.in_re x (re.inter (str.to_re \"a\") (str.to_re \"b\"))))");
    let decision = decide(Some(StabInput::Equations(&system)), None, &wide(), &live());
    assert!(
        matches!(decision, StringDecision::Unsat(StringUnsat::Stab { .. })),
        "{decision:?}"
    );
}

#[test]
fn an_unchecked_stabilization_closure_falls_through_to_the_length_kernel() {
    let system = equations("(assert (= x \"a\"))\n(assert (str.in_re x (str.to_re \"b\")))");
    let script = pinned_membership("a", "b");
    let decision = decide(
        Some(StabInput::Equations(&system)),
        Some(&script),
        &wide(),
        &live(),
    );
    assert!(
        matches!(
            decision,
            StringDecision::Unsat(StringUnsat::Length(UnsatBasis::EmptyLanguage { var: 0 }))
        ),
        "{decision:?}"
    );
}

#[test]
fn the_length_kernel_answers_when_the_stabilization_kernel_has_no_input() {
    let script = pinned_membership("ab", "ab");
    let decision = decide(None, Some(&script), &wide(), &live());
    let StringDecision::Sat(StringModel::Length { words, .. }) = decision else {
        panic!("expected the length witness, got {decision:?}");
    };
    assert_eq!(words, vec![word("ab")]);
}

#[test]
fn the_letter_class_is_decided_by_the_stabilization_kernel() {
    let text = "(set-logic QF_S)\n(declare-const y String)\n(declare-const y1 String)\n(declare-const x String)\n(declare-const z String)\n(assert (= y1 (str.replace_all y \"u\" \"A\")))\n(assert (= x (str.replace_all y1 \"a\" \"T\")))\n(assert (= x \"ATT\"))\n(assert (= z \"ua\"))\n(assert (str.contains y z))\n";
    let system = super::super::stab_letter_reader::read(text).unwrap();
    let decision = decide(Some(StabInput::Letters(&system)), None, &wide(), &live());
    let StringDecision::Sat(StringModel::Stab(witness)) = decision else {
        panic!("expected the letter witness, got {decision:?}");
    };
    assert_eq!(witness[0].1, word("uaT"));
}

#[test]
fn no_answer_is_a_reasoned_unknown_naming_each_decider() {
    let system = equations("(assert (= x \"a\"))\n(assert (str.in_re x (str.to_re \"b\")))");
    let decision = decide(Some(StabInput::Equations(&system)), None, &wide(), &live());
    assert!(
        matches!(
            decision,
            StringDecision::Unknown {
                stab: StabDeclined::Incomplete(IncompleteReason::UncheckedClosure(
                    ClosureKind::PinMembership
                )),
                length: LengthDeclined::OutsideFragment,
            }
        ),
        "{decision:?}"
    );
    let decision = decide(None, None, &wide(), &live());
    assert!(
        matches!(
            decision,
            StringDecision::Unknown {
                stab: StabDeclined::OutsideFragment,
                length: LengthDeclined::OutsideFragment,
            }
        ),
        "{decision:?}"
    );
}

#[test]
fn a_stabilization_budget_declines_with_its_reason() {
    let system = equations("(assert (str.in_re x (re.* (re.union (str.to_re \"ab\") (str.to_re \"ba\")))))\n(assert (str.in_re x (re.comp (re.* (str.to_re \"ab\")))))");
    let decision = decide(
        Some(StabInput::Equations(&system)),
        None,
        &budgets(NfaBudget::new(2, 2, 2)),
        &live(),
    );
    assert!(
        matches!(
            decision,
            StringDecision::Unknown {
                stab: StabDeclined::Incomplete(IncompleteReason::Budget),
                length: LengthDeclined::OutsideFragment,
            }
        ),
        "{decision:?}"
    );
}

#[test]
fn a_stop_inside_the_stabilization_kernel_is_stopped() {
    let system = equations("(assert (= x \"a\"))");
    let script = pinned_membership("a", "a");
    let decision = decide(
        Some(StabInput::Equations(&system)),
        Some(&script),
        &wide(),
        &stop_at(2),
    );
    assert!(matches!(decision, StringDecision::Stopped), "{decision:?}");
}

#[test]
fn a_stop_inside_the_length_kernel_is_stopped() {
    let script = pinned_membership("ab", "ab");
    let decision = decide(None, Some(&script), &wide(), &stop_at(3));
    assert!(matches!(decision, StringDecision::Stopped), "{decision:?}");
}

/// The stop arrives at the first poll after the stabilization kernel's own
/// polls, the entry's poll between the deciders: with no length input,
/// nothing else would see it.
#[test]
fn a_stop_between_the_deciders_is_stopped() {
    let system = equations("(assert (= x \"a\"))\n(assert (str.in_re x (str.to_re \"b\")))");
    let polls = Arc::new(AtomicUsize::new(0));
    let counted = polls.clone();
    let counting = Rc::new(CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(Duration::from_secs(3600)),
            ..CheckLimits::default()
        },
        move || {
            counted.fetch_add(1, Ordering::SeqCst);
            Duration::ZERO
        },
    ));
    let kernel = decide_system(&system, wide().stab, &counting).unwrap();
    assert!(matches!(kernel, Answer::Incomplete(_)), "{kernel:?}");
    let kernel_polls = u64::try_from(polls.load(Ordering::SeqCst)).unwrap();
    assert!(
        kernel_polls > 1,
        "the counting control saw {kernel_polls} polls"
    );
    let decision = decide(
        Some(StabInput::Equations(&system)),
        None,
        &wide(),
        &stop_at(kernel_polls + 1),
    );
    assert!(matches!(decision, StringDecision::Stopped), "{decision:?}");
}

#[test]
fn an_uncertified_stabilization_unsat_never_becomes_a_decision() {
    let closure = BranchClosure::EmptyProduct {
        assertion: 0,
        direction: 0,
    };
    let outcome = stab_outcome(Answer::Unsat {
        dead_branches: 1,
        branch_tree: 1,
        closures: vec![closure],
        membership_certificate: None,
    });
    assert!(matches!(outcome, Err(StabDeclined::UncertifiedUnsat)));
}

#[test]
fn a_kernel_stop_is_the_entry_stop() {
    assert!(matches!(
        stab_outcome(Answer::Stopped),
        Ok(StringDecision::Stopped)
    ));
}

/// The certificate rule's answer for an UNSAT that records no closure.
#[test]
fn an_unsat_without_closures_is_an_unclosed_branch() {
    let answer = super::super::stab::certified_only(Answer::Unsat {
        dead_branches: 0,
        branch_tree: 0,
        closures: Vec::new(),
        membership_certificate: None,
    });
    assert!(matches!(
        answer,
        Answer::Incomplete(IncompleteReason::UnclosedBranch)
    ));
}

/// A length UNSAT stands only on its checked basis: an empty language the
/// stabilization checker accepts. A basis without a check, a claimed empty
/// language the checker does not accept, and a variable out of range are
/// declined by name.
#[test]
fn a_length_unsat_publishes_only_its_checked_basis() {
    let empty = UnsatBasis::EmptyLanguage { var: 0 };
    // `x = w` and `x` not in `r`: empty exactly when `w` is in `r`.
    let excluded = |w: &str, r: &str| {
        let mut script = pinned_membership(w, r);
        let membership = script.assertions.pop().unwrap();
        script.assertions.push(Formula::Not(Box::new(membership)));
        script
    };
    for script in [pinned_membership("a", "b"), excluded("a", "a")] {
        assert!(matches!(
            checked_length_unsat(&script, empty, &wide(), &live()),
            Ok(StringDecision::Unsat(StringUnsat::Length(basis))) if basis == empty
        ));
    }
    for (script, basis) in [
        (pinned_membership("a", "a"), empty),
        (excluded("a", "b"), empty),
        (
            pinned_membership("a", "b"),
            UnsatBasis::EmptyLanguage { var: 1 },
        ),
        (pinned_membership("a", "b"), UnsatBasis::IntegerUnchecked),
        (pinned_membership("a", "b"), UnsatBasis::ConstantFalse),
        (
            pinned_membership("a", "b"),
            UnsatBasis::CaseSplit { cases: 3 },
        ),
    ] {
        assert_eq!(
            checked_length_unsat(&script, basis, &wide(), &live()).err(),
            Some(LengthDeclined::UncheckedUnsat(basis)),
            "{basis:?}"
        );
    }
    assert!(matches!(
        checked_length_unsat(&pinned_membership("a", "b"), empty, &wide(), &stop_at(1)),
        Ok(StringDecision::Stopped)
    ));
}
