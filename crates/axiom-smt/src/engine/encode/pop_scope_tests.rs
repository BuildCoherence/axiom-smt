//! What a check after a pop still accepts: solves of a snapshot whose scope the session popped, and
//! certificate steps that name the popped scope's terms, assertions or assumptions.

use super::tests::{append_prepared, prepared_script};
use super::*;
use crate::certify::{
    CertificateBuilder, CertificateChecker, CertificateError, CertificateOutcome, CertificateSink,
    CheckBinding,
};
use crate::query::CheckLimits;

// Incomplete, and both ledger forms report the scope-context rejection class.
#[test]
fn popped_scope_fresh_solve_refused_with_scope_context_on_both_forms() {
    let script = "(set-logic QF_UF)(set-info :status unsat)(declare-sort U 0)(declare-fun f3 (U U) U)(declare-fun f2 (U) U)(declare-fun f1 (U) U)(declare-fun c6 () U)(declare-fun c4 () U)(declare-fun c5 () U)(declare-fun c7 () U)(declare-fun c_0 () U)(declare-fun c_1 () U)(check-sat)(push 1)(assert (let ((?v_22 (f3 c_0 c_0)) (?v_0 (f2 c_0)) (?v_1 (f1 c_0))) (let ((?v_21 (not (= ?v_1 ?v_0))) (?v_24 (f3 c_0 c_1)) (?v_2 (f2 c_1))) (let ((?v_23 (not (= ?v_1 ?v_2))) (?v_26 (f3 c_1 c_0)) (?v_3 (f1 c_1))) (let ((?v_25 (not (= ?v_3 ?v_0))) (?v_28 (f3 c_1 c_1)) (?v_27 (not (= ?v_3 ?v_2))) (?v_4 (f3 c4 c5)) (?v_6 (= c_0 c_0)) (?v_7 (f3 c_0 c5))) (let ((?v_5 (not (= ?v_7 c_0))) (?v_16 (f2 c4))) (let ((?v_8 (not (= ?v_1 ?v_16))) (?v_11 (f2 c5))) (let ((?v_9 (not (= ?v_1 ?v_11))) (?v_10 (not (= ?v_7 c_1))) (?v_12 (= c_0 c_1)) (?v_13 (not (= ?v_3 ?v_11))) (?v_14 (f3 c_1 c5))) (let ((?v_15 (not (= ?v_14 c_0))) (?v_18 (not (= ?v_14 c_1))) (?v_17 (= c_1 c_0)) (?v_19 (not (= ?v_3 ?v_16))) (?v_20 (= c_1 c_1)) (?v_30 (f3 c_0 c4))) (let ((?v_29 (not (= ?v_30 c_0))) (?v_31 (not (= ?v_30 c_1))) (?v_32 (f3 c_1 c4))) (let ((?v_33 (not (= ?v_32 c_0))) (?v_34 (not (= ?v_32 c_1))) (?v_35 (f2 ?v_4))) (and (= (f3 c6 ?v_4) (f3 c7 ?v_4)) (or ?v_17 ?v_15 ?v_19 ?v_9 ?v_5) (or ?v_17 ?v_18 ?v_19 ?v_9 ?v_10) (= (f2 ?v_3) ?v_3) (or ?v_17 ?v_19 ?v_29 ?v_33 ?v_9) (or ?v_17 ?v_19 ?v_31 ?v_34 ?v_9) (= (f1 c6) ?v_35) (= (f1 c7) ?v_35) (= (f3 c_0 ?v_1) c_0) (= (f3 c_1 ?v_3) c_1) (not (= c6 c7)) (or (= ?v_22 c_0) (= ?v_22 c_1)) (or (= ?v_24 c_0) (= ?v_24 c_1)) (or (= ?v_26 c_0) (= ?v_26 c_1)) (or (= ?v_28 c_0) (= ?v_28 c_1)) (or (= ?v_3 c_0) (= ?v_3 c_1)) (or (= c6 c_0) (= c6 c_1)) (or (= c4 c_0) (= c4 c_1)) (or (= c5 c_0) (= c5 c_1)) (or (= c7 c_0) (= c7 c_1))))))))))))))(check-sat)(pop 1)(check-sat)";
    let (mut session, _first, _control) = prepared_script(script);
    let tail2 = script[script.find("(push 1)").unwrap()..script.find("(pop 1)").unwrap()].trim();
    let (second, _second_control) = append_prepared(&mut session, tail2);
    let (_third, _third_control) = append_prepared(&mut session, "(pop 1)(check-sat)");
    assert_eq!(second.assertions().len(), 1);
    assert_eq!(second.scope().depth, 1);
    assert!(
        !second.scope().is_live(),
        "scope must be retired by the pop"
    );
    // Reset so the recorded class is this fresh solve's, not any earlier check's.
    crate::engine::artifact::ShadowAudit::reset_rejection();
    let limits = CheckLimits {
        timeout: Some(std::time::Duration::from_secs(60)),
        cancellation: None,
    };
    let control = CheckControl::new(&limits);
    let answer = solve(&second, &control, &mut EngineStats::default());
    assert!(
        matches!(answer, EngineAnswer::Incomplete),
        "popped-scope fresh solve must be refused"
    );
    assert_eq!(
        crate::engine::artifact::ShadowAudit::last_rejection(),
        Some(crate::engine::artifact::ArtifactError::IncompatibleScopedContexts),
        "both ledger forms must report the scope-context rejection class"
    );
}

// The ordinary session — first check, push, assert, check, pop, check, each check solved as the CLI
// drives it — answers sat, unsat, sat, with the agreement assertion active at every check.
#[test]
fn popped_scope_session_answers_sat_unsat_sat_with_agreement_active() {
    let script = "(set-logic QF_UF)(set-info :status unsat)(declare-sort U 0)(declare-fun f3 (U U) U)(declare-fun f2 (U) U)(declare-fun f1 (U) U)(declare-fun c6 () U)(declare-fun c4 () U)(declare-fun c5 () U)(declare-fun c7 () U)(declare-fun c_0 () U)(declare-fun c_1 () U)(check-sat)(push 1)(assert (let ((?v_22 (f3 c_0 c_0)) (?v_0 (f2 c_0)) (?v_1 (f1 c_0))) (let ((?v_21 (not (= ?v_1 ?v_0))) (?v_24 (f3 c_0 c_1)) (?v_2 (f2 c_1))) (let ((?v_23 (not (= ?v_1 ?v_2))) (?v_26 (f3 c_1 c_0)) (?v_3 (f1 c_1))) (let ((?v_25 (not (= ?v_3 ?v_0))) (?v_28 (f3 c_1 c_1)) (?v_27 (not (= ?v_3 ?v_2))) (?v_4 (f3 c4 c5)) (?v_6 (= c_0 c_0)) (?v_7 (f3 c_0 c5))) (let ((?v_5 (not (= ?v_7 c_0))) (?v_16 (f2 c4))) (let ((?v_8 (not (= ?v_1 ?v_16))) (?v_11 (f2 c5))) (let ((?v_9 (not (= ?v_1 ?v_11))) (?v_10 (not (= ?v_7 c_1))) (?v_12 (= c_0 c_1)) (?v_13 (not (= ?v_3 ?v_11))) (?v_14 (f3 c_1 c5))) (let ((?v_15 (not (= ?v_14 c_0))) (?v_18 (not (= ?v_14 c_1))) (?v_17 (= c_1 c_0)) (?v_19 (not (= ?v_3 ?v_16))) (?v_20 (= c_1 c_1)) (?v_30 (f3 c_0 c4))) (let ((?v_29 (not (= ?v_30 c_0))) (?v_31 (not (= ?v_30 c_1))) (?v_32 (f3 c_1 c4))) (let ((?v_33 (not (= ?v_32 c_0))) (?v_34 (not (= ?v_32 c_1))) (?v_35 (f2 ?v_4))) (and (= (f3 c6 ?v_4) (f3 c7 ?v_4)) (or ?v_17 ?v_15 ?v_19 ?v_9 ?v_5) (or ?v_17 ?v_18 ?v_19 ?v_9 ?v_10) (= (f2 ?v_3) ?v_3) (or ?v_17 ?v_19 ?v_29 ?v_33 ?v_9) (or ?v_17 ?v_19 ?v_31 ?v_34 ?v_9) (= (f1 c6) ?v_35) (= (f1 c7) ?v_35) (= (f3 c_0 ?v_1) c_0) (= (f3 c_1 ?v_3) c_1) (not (= c6 c7)) (or (= ?v_22 c_0) (= ?v_22 c_1)) (or (= ?v_24 c_0) (= ?v_24 c_1)) (or (= ?v_26 c_0) (= ?v_26 c_1)) (or (= ?v_28 c_0) (= ?v_28 c_1)) (or (= ?v_3 c_0) (= ?v_3 c_1)) (or (= c6 c_0) (= c6 c_1)) (or (= c4 c_0) (= c4 c_1)) (or (= c5 c_0) (= c5 c_1)) (or (= c7 c_0) (= c7 c_1))))))))))))))(check-sat)(pop 1)(check-sat)";
    let (mut session, first, _first_control) = prepared_script(script);
    let limits = CheckLimits {
        timeout: Some(std::time::Duration::from_secs(60)),
        cancellation: None,
    };
    let control = CheckControl::new(&limits);
    assert!(
        matches!(
            solve(&first, &control, &mut EngineStats::default()),
            EngineAnswer::Sat(_)
        ),
        "first check must be sat"
    );
    let tail2 = script[script.find("(push 1)").unwrap()..script.find("(pop 1)").unwrap()].trim();
    let (second, _second_control) = append_prepared(&mut session, tail2);
    assert!(
        matches!(
            solve(&second, &control, &mut EngineStats::default()),
            EngineAnswer::Unsat(_)
        ),
        "scoped check must be unsat"
    );
    let (third, _third_control) = append_prepared(&mut session, "(pop 1)(check-sat)");
    assert!(
        matches!(
            solve(&third, &control, &mut EngineStats::default()),
            EngineAnswer::Sat(_)
        ),
        "post-pop check must be sat"
    );
}

// A fresh solve of a snapshot whose scope was popped is refused at admission: the pair side refuses
// the scoped composition there, the list ledger defers the same refusal to its conclusion, and the
// answer is Incomplete with both forms reporting the scope-context rejection class.
#[test]
fn popped_scope_fresh_solve_refused_at_admission_with_scope_context_on_both_forms() {
    let script = "(set-info :smt-lib-version 2.6)(set-logic QF_UF)(set-info :category \"crafted\")(set-info :status unsat)(declare-sort U 0)(declare-fun c3 () U)(declare-fun c4 () U)(declare-fun c5 () U)(declare-fun c6 () U)(declare-fun c7 () U)(declare-fun c_0 () U)(declare-fun c_1 () U)(declare-fun c_2 () U)(declare-fun c_3 () U)(declare-fun c_4 () U)(declare-fun f1 (U U) U)(declare-fun f2 (U) U)(declare-fun f3 (U U) U)(declare-fun f4 (U U) U)(check-sat)(push 1)(assert (let ((?v_18 (f1 c_0 c_1)) (?v_85 (f4 c_0 c_0)) (?v_161 (= c_4 c_3)) (?v_162 (f4 c_4 c_3))) (and (distinct c_0 c_1 c_2 c_3 c_4) (or ?v_161 (= (f1 c7 ?v_162) c5)) (= (f1 ?v_85 c_1) (f4 ?v_18 ?v_18)))))(check-sat)(pop 1)(check-sat)";
    let (mut session, _first, _control) = prepared_script(script);
    let tail2 = script[script.find("(push 1)").unwrap()..script.find("(pop 1)").unwrap()].trim();
    let (second, _second_control) = append_prepared(&mut session, tail2);
    let (_third, _third_control) = append_prepared(&mut session, "(pop 1)(check-sat)");
    assert_eq!(second.assertions().len(), 1);
    assert_eq!(second.scope().depth, 1);
    assert!(
        !second.scope().is_live(),
        "scope must be retired by the pop"
    );
    crate::engine::artifact::ShadowAudit::reset_rejection();
    let limits = CheckLimits {
        timeout: Some(std::time::Duration::from_secs(60)),
        cancellation: None,
    };
    let control = CheckControl::new(&limits);
    let answer = solve(&second, &control, &mut EngineStats::default());
    assert!(
        matches!(answer, EngineAnswer::Incomplete),
        "popped-scope fresh solve must be refused"
    );
    assert_eq!(
        crate::engine::artifact::ShadowAudit::last_rejection(),
        Some(crate::engine::artifact::ArtifactError::IncompatibleScopedContexts),
        "both ledger forms must report the scope-context rejection class"
    );
}

fn support_checker(snapshot: &QuerySnapshot) -> (CertificateBuilder, CertificateChecker<'_>) {
    let builder = CertificateBuilder::new(snapshot).unwrap();
    let checker = CertificateChecker::new(
        snapshot,
        builder.binding().clone(),
        UnsatEvidenceLevel::Lemma,
    )
    .unwrap();
    (builder, checker)
}

fn support_truth(
    snapshot: &QuerySnapshot,
    builder: &mut CertificateBuilder,
    checker: &mut CertificateChecker<'_>,
) -> TermRef {
    let (truth, step) = builder.fresh_term(
        snapshot.bool_sort(),
        Operator::BoolConst(true),
        Box::new([]),
    );
    assert!(matches!(
        checker.submit(step),
        CertificateOutcome::Accepted(_)
    ));
    let truth = TermRef::Fresh(truth);
    for rule in [
        CertificateRule::SatAtom {
            variable: 0,
            term: truth,
        },
        CertificateRule::SatDefinition {
            variable: 0,
            term: truth,
            direction: DefinitionDirection::Both,
            auxiliaries: Box::new([]),
            clauses: Box::new([Box::new([SatLiteral {
                variable: 0,
                positive: true,
            }])]),
            scope: ScopeId::FULL,
        },
    ] {
        assert!(matches!(
            checker.submit(builder.step(rule)),
            CertificateOutcome::Accepted(_)
        ));
    }
    truth
}

#[test]
fn a_popped_declaration_is_refused() {
    let (mut session, first, _) =
        prepared_script("(set-logic QF_UF)(push 1)(declare-const p Bool)(assert p)(check-sat)");
    let old = first.term(first.assertions()[0].term).unwrap().operator;
    let (second, _) = append_prepared(
        &mut session,
        "(pop 1)(push 1)(declare-const p Bool)(assert p)(check-sat)",
    );
    let current = second.term(second.assertions()[0].term).unwrap().operator;
    assert_ne!(old, current);
    let (mut builder, mut checker) = support_checker(&second);
    let (_, step) = builder.fresh_term(second.bool_sort(), current, Box::new([]));
    assert!(matches!(
        checker.submit(step),
        CertificateOutcome::Accepted(_)
    ));
    let (_, step) = builder.fresh_term(second.bool_sort(), old, Box::new([]));
    assert_eq!(
        checker.submit(step),
        CertificateOutcome::Rejected(CertificateError::InvalidFreshTerm)
    );
}

#[test]
fn a_child_term_absent_after_the_pop_is_refused() {
    let (mut session, first, _) = prepared_script(
        "(set-logic QF_UF)(declare-const p Bool)(push 1)(assert (not p))(check-sat)",
    );
    let child = first.term(first.assertions()[0].term).unwrap().arguments[0];
    let operator = first.term(child).unwrap().operator;
    let (second, _) = append_prepared(&mut session, "(pop 1)(assert true)(check-sat)");
    assert!(second.ir_term(first.ir_id(child).unwrap()).is_none());
    let (mut builder, mut checker) = support_checker(&second);
    let (_, step) = builder.fresh_term(second.bool_sort(), operator, Box::new([]));
    assert!(matches!(
        checker.submit(step),
        CertificateOutcome::Accepted(_)
    ));
    let (_, step) = builder.fresh_term(
        second.bool_sort(),
        Operator::Not,
        Box::new([TermRef::Original(child)]),
    );
    assert_eq!(
        checker.submit(step),
        CertificateOutcome::Rejected(CertificateError::UnknownTerm)
    );
}

#[test]
fn a_definition_of_a_bound_head_is_refused() {
    let (_, snapshot, _) = prepared_script("(set-logic QF_UF)(assert true)(check-sat)");
    let (mut builder, mut checker) = support_checker(&snapshot);
    let truth = support_truth(&snapshot, &mut builder, &mut checker);
    let (unbound, step) = builder.fresh_term(
        snapshot.bool_sort(),
        Operator::And,
        Box::new([truth, truth]),
    );
    assert!(matches!(
        checker.submit(step),
        CertificateOutcome::Accepted(_)
    ));
    assert!(matches!(
        checker.submit(builder.step(CertificateRule::SatDefaultEncoding {
            term: TermRef::Fresh(unbound),
            literal: SatLiteral {
                variable: 0,
                positive: true
            },
            direction: DefinitionDirection::Both,
            auxiliaries: Box::new([]),
            clauses: Box::new([]),
            scope: ScopeId::FULL,
        })),
        CertificateOutcome::Accepted(_)
    ));
    let (head, step) = builder.fresh_term(
        snapshot.bool_sort(),
        Operator::And,
        Box::new([truth, truth]),
    );
    assert!(matches!(
        checker.submit(step),
        CertificateOutcome::Accepted(_)
    ));
    let head = TermRef::Fresh(head);
    assert!(matches!(
        checker.submit(builder.step(CertificateRule::SatAtom {
            variable: 1,
            term: head
        })),
        CertificateOutcome::Accepted(_)
    ));
    let step = builder.step(CertificateRule::SatDefaultEncoding {
        term: head,
        literal: SatLiteral {
            variable: 0,
            positive: true,
        },
        direction: DefinitionDirection::Both,
        auxiliaries: Box::new([]),
        clauses: Box::new([]),
        scope: ScopeId::FULL,
    });
    assert_eq!(
        checker.submit(step),
        CertificateOutcome::Rejected(CertificateError::InvalidDefinition)
    );
}

#[test]
fn a_definition_with_the_wrong_polarity_is_refused() {
    let (_, snapshot, _) = prepared_script("(set-logic QF_UF)(assert true)(check-sat)");
    let (mut builder, mut checker) = support_checker(&snapshot);
    support_truth(&snapshot, &mut builder, &mut checker);
    let (valid, step) = builder.fresh_term(
        snapshot.bool_sort(),
        Operator::BoolConst(false),
        Box::new([]),
    );
    assert!(matches!(
        checker.submit(step),
        CertificateOutcome::Accepted(_)
    ));
    assert!(matches!(
        checker.submit(builder.step(CertificateRule::SatDefaultEncoding {
            term: TermRef::Fresh(valid),
            literal: SatLiteral {
                variable: 0,
                positive: false
            },
            direction: DefinitionDirection::Both,
            auxiliaries: Box::new([]),
            clauses: Box::new([]),
            scope: ScopeId::FULL,
        })),
        CertificateOutcome::Accepted(_)
    ));
    let (head, step) = builder.fresh_term(
        snapshot.bool_sort(),
        Operator::BoolConst(false),
        Box::new([]),
    );
    assert!(matches!(
        checker.submit(step),
        CertificateOutcome::Accepted(_)
    ));
    let step = builder.step(CertificateRule::SatDefaultEncoding {
        term: TermRef::Fresh(head),
        literal: SatLiteral {
            variable: 0,
            positive: true,
        },
        direction: DefinitionDirection::Both,
        auxiliaries: Box::new([]),
        clauses: Box::new([]),
        scope: ScopeId::FULL,
    });
    assert_eq!(
        checker.submit(step),
        CertificateOutcome::Rejected(CertificateError::InvalidDefinition)
    );
}

#[test]
fn a_popped_assertion_or_assumption_is_refused() {
    let (mut session, first, _) = prepared_script(
        "(set-logic QF_UF)(declare-const p Bool)(push 1)(assert p)(check-sat-assuming (p))",
    );
    let assertion = first.assertions()[0].id;
    let old_assumption = CheckBinding::for_snapshot(&first).unwrap().assumptions()[0];
    let (second, _) = append_prepared(&mut session, "(pop 1)(assert (not p))(check-sat)");
    for (support, assumptions) in [
        (Box::new([assertion]) as Box<[_]>, Box::new([]) as Box<[_]>),
        (
            Box::new([]) as Box<[_]>,
            Box::new([old_assumption]) as Box<[_]>,
        ),
    ] {
        let (mut builder, mut checker) = support_checker(&second);
        let (_, step) = builder.guarded_scope(support, assumptions);
        assert_eq!(
            checker.submit(step),
            CertificateOutcome::Rejected(CertificateError::InvalidGuard)
        );
    }
}
