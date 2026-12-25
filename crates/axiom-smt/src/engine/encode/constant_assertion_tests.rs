//! Checked answers for assertions that fold to a constant, alone and across session scopes.

use super::tests::prepared_script;
use super::*;
use crate::command::{execute, CommandOutcomeKind, CommandRequest};
use crate::query::CheckLimits;
use crate::reader::{ReadOutcome, SExprReader};
use crate::session::{CheckStatus, Session};

fn checked_answer(script: &str) -> SolveResult {
    let (_session, snapshot, control) = prepared_script(script);
    let mut stats = EngineStats::default();
    let (answer, evidence) = solve_checked(&snapshot, &control, &mut stats);
    match answer {
        EngineAnswer::Sat(_) => SolveResult::Sat,
        EngineAnswer::Unsat(_) => {
            assert_eq!(evidence, Some(UnsatEvidenceLevel::Lemma), "{script}");
            SolveResult::Unsat
        }
        _ => panic!("inconclusive checked answer: {script}"),
    }
}

fn session_answers(script: &str) -> Vec<SolveResult> {
    let mut session = Session::new();
    let mut reader = SExprReader::new("session.smt2");
    reader.feed(script.as_bytes()).unwrap();
    reader.finish();
    let mut answers = Vec::new();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        let outcome = execute(&mut session, form, CheckLimits::default()).unwrap();
        if let CommandOutcomeKind::Request(CommandRequest::Check(prepared)) = outcome.kind {
            answers.push(match session.check_prepared(prepared).unwrap() {
                CheckStatus::Sat => SolveResult::Sat,
                CheckStatus::Unsat => SolveResult::Unsat,
                CheckStatus::Unknown(reason) => panic!("{reason:?}: {script}"),
            });
        }
    }
    answers
}

const HEADER: &str = "(set-logic QF_UF)(declare-sort U 0)(declare-fun a () U)(declare-fun b () U)\
    (declare-fun c () U)(declare-fun d () U)";

#[test]
fn constant_assertions_have_checked_answers() {
    for (assertions, expected) in [
        ("(assert (not (= a a)))", SolveResult::Unsat),
        ("(assert (= a a))", SolveResult::Sat),
        ("(assert (= a a))(assert (= a a))", SolveResult::Sat),
        (
            "(assert (not (= a a)))(assert (not (= a a)))",
            SolveResult::Unsat,
        ),
        ("(assert (= a a))(assert (not (= a a)))", SolveResult::Unsat),
        (
            "(assert (not (= a a)))(assert (not (not (= a a))))",
            SolveResult::Unsat,
        ),
        ("(assert (= a b))(assert (= a b))", SolveResult::Sat),
        (
            "(assert (= a b))(assert (not (not (= a b))))",
            SolveResult::Sat,
        ),
        ("(assert true)", SolveResult::Sat),
        ("(assert true)(assert false)", SolveResult::Unsat),
        ("(assert (not (= a a)))(assert (= a b))", SolveResult::Unsat),
        (
            "(assert (not (= a a)))(assert (not (= b b)))",
            SolveResult::Unsat,
        ),
    ] {
        let script = format!("{HEADER}{assertions}(check-sat)");
        assert_eq!(checked_answer(&script), expected, "{assertions}");
    }
}

#[test]
fn a_refuted_scope_constrains_only_itself() {
    let inner = "(push 1)(assert (not (= a b)))(push 1)(assert false)(assert (= a b))";
    for (body, expected) in [
        (
            "(push 1)(assert (not (= a a)))(assert (= a b))",
            SolveResult::Unsat,
        ),
        (
            "(push 1)(assert (not (= a a)))(assert (= a b))(assert (= a b))",
            SolveResult::Unsat,
        ),
        (inner, SolveResult::Unsat),
        (&format!("{inner}(pop 1)"), SolveResult::Sat),
        (
            &format!("{inner}(pop 1)(pop 1)(assert (= a b))"),
            SolveResult::Sat,
        ),
    ] {
        let script = format!("{HEADER}{body}(check-sat)");
        assert_eq!(checked_answer(&script), expected, "{body}");
    }
}

#[test]
fn a_session_restores_its_answer_after_a_refuted_scope() {
    use SolveResult::{Sat, Unsat};
    for (body, expected) in [
        (
            "(assert (not (= a a)))(assert (not (not (= a a))))(check-sat)(check-sat)",
            [Unsat, Unsat],
        ),
        (
            "(assert (= a b))(push 1)(assert (not (= c c)))(assert (= a b))(check-sat)(pop 1)(check-sat)",
            [Unsat, Sat],
        ),
        (
            "(assert (not (= c c)))(push 1)(assert (not (= a a)))(assert (not (= c c)))(check-sat)(pop 1)(check-sat)",
            [Unsat, Unsat],
        ),
        (
            "(assert (not (= a a)))(check-sat)(assert (not (= b b)))(check-sat)",
            [Unsat, Unsat],
        ),
    ] {
        assert_eq!(session_answers(&format!("{HEADER}{body}")), expected, "{body}");
    }
}

/// Random push, pop and assert sequences: each check of a session answers as a checked encoding of
/// the assertions then active.
#[test]
fn session_push_pop_assert_answers_match_checked_encoding() {
    let vars = ["a", "b", "c", "d"];
    let mut state: u64 = 0x9e37_79b9_7f4a_7c15;
    let mut next = move || {
        state = state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        (state >> 33) as usize
    };
    for sequence in 0..200 {
        let mut levels: Vec<Vec<String>> = vec![Vec::new()];
        let mut body = String::new();
        let mut active = Vec::new();
        for _ in 0..(8 + next() % 16) {
            let roll = next() % 6;
            if roll == 0 && levels.len() <= 3 {
                levels.push(Vec::new());
                body.push_str("(push 1)");
            } else if roll == 1 && levels.len() > 1 {
                levels.pop();
                body.push_str("(pop 1)");
            } else {
                let left = next() % vars.len();
                let right = if roll == 2 || roll == 3 {
                    left
                } else {
                    (left + 1 + next() % (vars.len() - 1)) % vars.len()
                };
                let equality = format!("(= {} {})", vars[left], vars[right]);
                let assertion = if roll == 3 || roll == 4 {
                    format!("(assert {equality})")
                } else {
                    format!("(assert (not {equality}))")
                };
                body.push_str(&assertion);
                levels.last_mut().unwrap().push(assertion);
            }
            body.push_str("(check-sat)");
            active.push(levels.concat().concat());
        }
        let answers = session_answers(&format!("{HEADER}{body}"));
        assert_eq!(answers.len(), active.len(), "sequence {sequence}");
        for (answer, assertions) in answers.into_iter().zip(active) {
            let script = format!("{HEADER}{assertions}(check-sat)");
            assert_eq!(answer, checked_answer(&script), "{sequence}: {assertions}");
        }
    }
}
