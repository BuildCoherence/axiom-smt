use super::*;
use crate::certify::{
    CertificateBuilder, CertificateChecker, CertificateError, CertificateOutcome, CertificateSink,
};
use crate::engine::encode::retained_continuation::{
    complete_append, complete_scope_change, search_append, search_scope_change, PopFailure,
    UnsealedAnswer, SEARCH_PHASES, SEARCH_PRIORITY,
};

fn scope_change_result<'old, 'new, T>(result: Result<T, PopFailure<'old, 'new>>) -> T {
    match result {
        Ok(value) => value,
        Err(PopFailure::Search(error)) => panic!("scope change search: {error:?}"),
        Err(PopFailure::Continuation(ContinuationRefusal::Consumed(error))) => {
            panic!("scope change consumed: {error:?}")
        }
        Err(PopFailure::Continuation(ContinuationRefusal::Reusable { reason, .. })) => {
            panic!("scope change reusable: {reason:?}")
        }
    }
}

fn scope_change_boolean_script(suffix: &str) {
    let script = "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert (or p q))(push 1)(assert p)(check-sat)";
    let (mut session, first, control) = prepared_script(script);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_append_owner(&first, &control, &dag);
    let source = first.assertions().last().unwrap().id;
    let dropped: Vec<_> = owner
        .solver
        .certificate
        .structural_capture
        .clauses()
        .iter()
        .filter(|clause| {
            owner
                .solver
                .artifact_metadata(clause.artifact)
                .unwrap()
                .provenance()
                .as_slice()
                .contains(&source)
        })
        .map(|clause| clause.artifact)
        .collect();
    assert!(!dropped.is_empty());
    let retired = match continue_checked(owner, fresh(&first, &control), &first, &control) {
        Ok(retired) => retired,
        Err(_) => panic!("first scope retires"),
    };
    let (second, _) = append_prepared(&mut session, suffix);
    let completed = scope_change_result(complete_scope_change(
        retired,
        &second,
        &control,
        &mut EngineStats::default(),
    ));
    for artifact in &dropped {
        assert!(completed
            .retired
            .owner()
            .solver
            .artifact_metadata(*artifact)
            .is_err());
    }
    let EngineAnswer::Sat(candidate) = completed.answer else {
        panic!("replacement must be SAT");
    };
    let model = retained_driver_model(&second, candidate);
    let root = second.term(second.assertions()[0].term).unwrap();
    assert_eq!(model.value(root.arguments[0]), Some(model.boolean(false)));
    let EngineAnswer::Sat(candidate) = solve(&second, &control, &mut EngineStats::default()) else {
        panic!("fresh replacement must be SAT");
    };
    retained_driver_model(&second, candidate);
    let (third, _) = append_prepared(&mut session, "(assert p)(check-sat)");
    let retired = match continue_checked(
        completed.retired.into_owner(),
        fresh(&third, &control),
        &third,
        &control,
    ) {
        Ok(retired) => retired,
        Err(_) => panic!("replacement answer must retain the append owner"),
    };
    let completed =
        complete_append(retired, &third, &control, &mut EngineStats::default()).unwrap();
    assert!(matches!(completed.answer, EngineAnswer::Unsat(_)));
    assert!(matches!(
        solve(&third, &control, &mut EngineStats::default()),
        EngineAnswer::Unsat(_)
    ));
}

#[test]
fn checked_scope_change_completes_sibling_scope_and_later_append() {
    scope_change_boolean_script("(pop 1)(push 1)(assert (not p))(check-sat)");
}

#[test]
fn checked_scope_change_completes_pop_and_surviving_depth_append() {
    scope_change_boolean_script("(pop 1)(assert (not p))(check-sat)");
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

#[test]
fn obsolete_definition_selection_is_exact_and_read_only() {
    let (mut session, first, control) = prepared_script(
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-fun f (Bool) Bool)(push 1)(assert (f (or p q)))(check-sat)",
    );
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_append_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let before = owner.solver.preview_readback_for_test();
    let selected = owner
        .solver
        .preview_obsolete_occurrences_for_test(&second, &control)
        .unwrap();
    assert_eq!(selected.len(), 9);
    assert!(selected.iter().all(|source| matches!(
        source,
        sat::retained::CheckedOccurrenceSource::Binary { .. }
            | sat::retained::CheckedOccurrenceSource::Long { role: 0, .. }
    )));
    assert!(owner.solver.preview_readback_for_test() == before);
}

#[test]
fn current_definition_selection_keeps_every_store() {
    let (mut session, first, control) = prepared_script(
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-fun f (Bool) Bool)(push 1)(assert (f (or p q)))(check-sat)",
    );
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_append_owner(&first, &control, &dag);
    let (second, _) = append_prepared(
        &mut session,
        "(pop 1)(push 1)(assert (f (or p q)))(check-sat)",
    );
    assert!(owner
        .solver
        .preview_obsolete_occurrences_for_test(&second, &control)
        .unwrap()
        .is_empty());
}

fn assert_fresh_sat(snapshot: &QuerySnapshot, control: &CheckControl) {
    let EngineAnswer::Sat(candidate) = solve(snapshot, control, &mut EngineStats::default()) else {
        panic!("fresh commands must be SAT");
    };
    retained_driver_model(snapshot, candidate);
}

#[test]
fn retired_boolean_argument_is_encoded_again_when_the_assertion_returns() {
    use super::super::super::structural_capture::{CapturedTerm, IntroductionRecipe};
    let (mut session, first, control) = prepared_script(
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-fun f (Bool) Bool)(assert p)(check-sat)",
    );
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_append_owner(&first, &control, &dag);
    assert_fresh_sat(&first, &control);
    let retired = continue_checked(owner, fresh(&first, &control), &first, &control)
        .unwrap_or_else(|_| panic!("base must retain"));
    let (second, _) = append_prepared(&mut session, "(push 1)(assert (f (or p q)))(check-sat)");
    let retired = continue_checked(
        retired.into_owner(),
        fresh(&second, &control),
        &second,
        &control,
    )
    .unwrap_or_else(|_| panic!("push must retain"));
    let pushed = complete_append(retired, &second, &control, &mut EngineStats::default()).unwrap();
    let EngineAnswer::Sat(candidate) = pushed.answer else {
        panic!("push must be SAT");
    };
    retained_driver_model(&second, candidate);
    assert_fresh_sat(&second, &control);
    let assertion = second.assertions()[1].term;
    let head = second
        .ir_id(second.term(assertion).unwrap().arguments[0])
        .unwrap();
    let (atom, _) = AtomProjection::new(&second).boolean_atom(second.ir_id(assertion).unwrap());
    let old_atom = pushed
        .retired
        .owner()
        .solver
        .theory()
        .atom_lit(atom)
        .unwrap();
    let old_literal = pushed
        .retired
        .owner()
        .solver
        .certificate
        .structural_capture
        .introductions()
        .iter()
        .find_map(|recipe| match recipe {
            IntroductionRecipe::DefaultEncoding {
                term: CapturedTerm::Original(id),
                literal,
                clauses,
                ..
            } if *id == head && !clauses.is_empty() => Some(*literal),
            _ => None,
        })
        .unwrap();
    let (third, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    assert!(third.ir_term(head).is_none());
    let popped = scope_change_result(complete_scope_change(
        pushed.retired,
        &third,
        &control,
        &mut EngineStats::default(),
    ));
    let EngineAnswer::Sat(candidate) = popped.answer else {
        panic!("pop must be SAT");
    };
    retained_driver_model(&third, candidate);
    assert_fresh_sat(&third, &control);
    assert!(popped
        .retired
        .owner()
        .solver
        .theory()
        .atom_lit(atom)
        .is_none());
    let retired_variables: Vec<_> = (0..popped.retired.owner().solver.num_vars())
        .map(Var)
        .filter(|variable| popped.retired.owner().solver.is_retired_variable(*variable))
        .collect();
    assert!(!retired_variables.is_empty());
    let (fourth, _) = append_prepared(&mut session, "(assert (f (or p q)))(check-sat)");
    assert!(fourth.ir_term(head).is_some());
    let retired = match continue_checked(
        popped.retired.into_owner(),
        fresh(&fourth, &control),
        &fourth,
        &control,
    ) {
        Ok(retired) => retired,
        Err(ContinuationRefusal::Reusable { reason, .. }) => panic!("return reusable: {reason:?}"),
        Err(ContinuationRefusal::Consumed(error)) => panic!("return consumed: {error:?}"),
    };
    let returned =
        complete_append(retired, &fourth, &control, &mut EngineStats::default()).unwrap();
    assert!(retired_variables.iter().all(|variable| returned
        .retired
        .owner()
        .solver
        .is_retired_variable(*variable)));
    let new_atom = returned
        .retired
        .owner()
        .solver
        .theory()
        .atom_lit(atom)
        .unwrap();
    assert_ne!(new_atom.var(), old_atom.var());
    let new_literal = returned
        .retired
        .owner()
        .solver
        .certificate
        .structural_capture
        .introductions()
        .iter()
        .find_map(|recipe| match recipe {
            IntroductionRecipe::DefaultEncoding {
                term: CapturedTerm::Original(id),
                literal,
                ..
            } if *id == head => Some(*literal),
            _ => None,
        })
        .unwrap();
    assert_ne!(new_literal.var(), old_literal.var());
    let EngineAnswer::Sat(candidate) = returned.answer else {
        panic!("return must be SAT");
    };
    retained_driver_model(&fourth, candidate);
    assert_fresh_sat(&fourth, &control);
}

#[test]
fn current_boolean_gate_support_survives_pop_and_return() {
    let (mut session, first, control) = prepared_script(
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(declare-const s Bool)(assert (or p q r s))(push 1)(assert (= (and p q) (or r s)))(check-sat)",
    );
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_append_owner(&first, &control, &dag);
    let retired = match continue_checked(owner, fresh(&first, &control), &first, &control) {
        Ok(retired) => retired,
        Err(_) => panic!("first gates must retain their owner"),
    };
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let completed = scope_change_result(complete_scope_change(
        retired,
        &second,
        &control,
        &mut EngineStats::default(),
    ));
    assert!(matches!(completed.answer, EngineAnswer::Sat(_)));
    let (third, _) = append_prepared(
        &mut session,
        "(push 1)(assert (= (and p q) (or r s)))(check-sat)",
    );
    let retired = match continue_checked(
        completed.retired.into_owner(),
        fresh(&third, &control),
        &third,
        &control,
    ) {
        Ok(retired) => retired,
        Err(_) => panic!("returned gates must retain their owner"),
    };
    let completed =
        complete_append(retired, &third, &control, &mut EngineStats::default()).unwrap();
    let EngineAnswer::Sat(candidate) = completed.answer else {
        panic!("returned gates must be SAT");
    };
    retained_driver_model(&third, candidate);
    let EngineAnswer::Sat(candidate) = solve(&third, &control, &mut EngineStats::default()) else {
        panic!("fresh returned gates must be SAT");
    };
    retained_driver_model(&third, candidate);
}

#[test]
fn obsolete_definition_sharing_a_current_binding_is_refused() {
    use super::super::super::structural_capture::{CapturedTerm, IntroductionRecipe};
    let (mut session, first, control) = prepared_script(
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-fun f (Bool) Bool)(push 1)(assert (f (or p q)))(check-sat)",
    );
    let dag = Dag::build(&first, &control).unwrap();
    let mut owner = checked_append_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(pop 1)(assert q)(check-sat)");
    let capture = &mut owner.solver.certificate.structural_capture;
    let literal = capture
        .introductions()
        .iter()
        .find_map(|recipe| match recipe {
            IntroductionRecipe::DefaultEncoding {
                term: CapturedTerm::Original(_),
                literal,
                clauses,
                ..
            } if !clauses.is_empty() => Some(*literal),
            _ => None,
        })
        .unwrap();
    capture.push_introduction_for_test(IntroductionRecipe::Alias {
        term: CapturedTerm::Original(second.ir_id(second.assertions()[0].term).unwrap()),
        literal,
    });
    assert_eq!(
        owner
            .solver
            .preview_obsolete_occurrences_for_test(&second, &control)
            .unwrap_err(),
        RetainedPreparationError::Rejected(ReuseRejection::CheckedReplay(
            ReplayIncompatibility::MissingRecipe
        )),
    );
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
fn restated_support_retired_declaration_is_refused() {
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
fn restated_support_missing_child_is_refused() {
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
fn restated_support_bound_definition_head_is_refused() {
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
fn restated_support_wrong_literal_polarity_is_refused() {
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
fn restated_support_popped_assertion_and_assumption_are_refused() {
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

#[test]
fn checked_scope_change_completes_nested_scopes_and_definition() {
    let script = "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert (or p q))(push 1)(assert p)(push 1)(assert q)(check-sat)";
    let (mut session, first, control) = prepared_script(script);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_append_owner(&first, &control, &dag);
    let retired = match continue_checked(owner, fresh(&first, &control), &first, &control) {
        Ok(retired) => retired,
        Err(_) => panic!("nested first scope retires"),
    };
    let (second, _) = append_prepared(
        &mut session,
        "(pop 1)(pop 1)(push 1)(define-fun negative () Bool (not p))(push 1)(assert negative)(assert q)(check-sat)",
    );
    let completed = scope_change_result(complete_scope_change(
        retired,
        &second,
        &control,
        &mut EngineStats::default(),
    ));
    let EngineAnswer::Sat(candidate) = completed.answer else {
        panic!("nested replacement must be SAT");
    };
    let model = retained_driver_model(&second, candidate);
    let root = second.term(second.assertions()[0].term).unwrap();
    assert_eq!(model.value(root.arguments[0]), Some(model.boolean(false)));
    assert_eq!(model.value(root.arguments[1]), Some(model.boolean(true)));
    let EngineAnswer::Sat(candidate) = solve(&second, &control, &mut EngineStats::default()) else {
        panic!("fresh nested replacement must be SAT");
    };
    retained_driver_model(&second, candidate);
}

#[test]
fn checked_scope_change_popped_original_cannot_support_the_new_answer() {
    scope_change_boolean_script("(pop 1)(push 1)(assert (not p))(check-sat)");
}

#[test]
fn checked_scope_change_popped_equality_cannot_support_the_new_answer() {
    let diamond = "(or (and (= a c) (= c b)) (and (= a d) (= d b)))";
    let script = format!("(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-const d U)(declare-const p Bool)(declare-const escape Bool)(assert (= p (= a b)))(assert (or {diamond} escape))(check-sat)");
    let (mut session, first, control) = prepared_script(&script);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_append_owner(&first, &control, &dag);
    let (second, _) = append_prepared(
        &mut session,
        &format!("(push 1)(assert {diamond})(check-sat)"),
    );
    let source = second.assertions().last().unwrap().id;
    let retired = match continue_checked(owner, fresh(&second, &control), &second, &control) {
        Ok(retired) => retired,
        Err(_) => panic!("diamond append retires"),
    };
    let completed =
        complete_append(retired, &second, &control, &mut EngineStats::default()).unwrap();
    let solver = &completed.retired.owner().solver;
    let equalities: Vec<_> = solver
        .certificate
        .structural_capture
        .clauses()
        .iter()
        .filter(|clause| {
            clause.source == ClauseSource::EqualityLearning
                && solver
                    .artifact_metadata(clause.artifact)
                    .unwrap()
                    .provenance()
                    .as_slice()
                    == [source]
        })
        .map(|clause| clause.artifact)
        .collect();
    assert!(!equalities.is_empty());
    let EngineAnswer::Sat(candidate) = completed.answer else {
        panic!("inside diamond must be SAT");
    };
    retained_driver_model(&second, candidate);
    let (third, _) = append_prepared(&mut session, "(pop 1)(push 1)(assert (not p))(check-sat)");
    let completed = scope_change_result(complete_scope_change(
        completed.retired,
        &third,
        &control,
        &mut EngineStats::default(),
    ));
    for artifact in equalities {
        assert!(completed
            .retired
            .owner()
            .solver
            .artifact_metadata(artifact)
            .is_err());
    }
    let EngineAnswer::Sat(candidate) = completed.answer else {
        panic!("popped equality must permit its negation");
    };
    let model = retained_driver_model(&third, candidate);
    let root = third.term(third.assertions()[0].term).unwrap();
    let equality = root.arguments[1];
    assert_eq!(model.value(equality), Some(model.boolean(false)));
    let sides = third.term(equality).unwrap();
    assert_ne!(
        model.value(sides.arguments[0]),
        model.value(sides.arguments[1])
    );
    let EngineAnswer::Sat(candidate) = solve(&third, &control, &mut EngineStats::default()) else {
        panic!("fresh popped equality must be SAT");
    };
    retained_driver_model(&third, candidate);
}

#[test]
fn checked_scope_change_popped_learning_cannot_support_the_new_answer() {
    let script = format!("(set-logic QF_UF)(declare-const must Bool)(declare-const keep Bool)(declare-const p Bool)(declare-const q Bool)(declare-const u Bool)(declare-const v Bool)(declare-const x Bool)(declare-const y Bool)(declare-const r Bool)(declare-const s Bool)(declare-const t Bool)(declare-const escape Bool)(assert (or must keep))(assert (or keep (and (or must x) (or must (not x)))))(assert (or escape {POP_GATE_ONE}))(assert (or escape {POP_GATE_TWO}))(assert (or keep (and (or {POP_GATE_ONE} {POP_GATE_TWO} r s) t)))(check-sat)");
    let (mut session, first, control) = prepared_script(&script);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_append_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, &format!("(push 1)(assert (or must x))(assert (or must (not x)))(assert (and (or {POP_GATE_ONE} {POP_GATE_TWO} r s) t))(check-sat)"));
    let must = (0..dag.len() as u32).find_map(|id| {
        let node = dag.node(id);
        matches!(node.operator, Operator::Apply(decl) if first.declaration(decl).unwrap().name == "must").then_some(node.term)
    }).unwrap();
    let scoped = second.assertions()[first.assertions().len()].id;
    let retired = match continue_checked(owner, fresh(&second, &control), &second, &control) {
        Ok(r) => r,
        Err(ContinuationRefusal::Reusable { reason, .. }) => panic!("preview {reason:?}"),
        Err(ContinuationRefusal::Consumed(e)) => panic!("consumed {e:?}"),
    };
    let before = retired.owner().solver.stats().clone();
    SEARCH_PHASES.with(|phases| *phases.borrow_mut() = vec![(TermRef::Original(must), false)]);
    SEARCH_PRIORITY.with(|terms| *terms.borrow_mut() = vec![TermRef::Original(must)]);
    let result = search_append(retired, &second, &control, &mut EngineStats::default()).unwrap();
    SEARCH_PRIORITY.with(|terms| terms.borrow_mut().clear());
    SEARCH_PHASES.with(|phases| phases.borrow_mut().clear());
    let solver = &result.retired.owner().solver;
    let graph = &solver.certificate.structural_capture;
    eprintln!(
        "discriminating pop before={before:?} inside={:?} normalization-count={}",
        solver.stats(),
        graph.normalizations().len()
    );
    assert!(solver.stats().learned_clauses > before.learned_clauses);
    let (_, records, _) = solver
        .current_occurrence_records(&second, &control)
        .unwrap();
    let dependent: Vec<_> = graph
        .links()
        .iter()
        .filter(|link| {
            matches!(
                graph.introductions()[link.record],
                IntroductionRecipe::TrustedLearned { .. }
            ) && solver
                .artifact_metadata(link.artifact)
                .ok()
                .is_some_and(|metadata| metadata.provenance().as_slice().contains(&scoped))
        })
        .map(|link| link.artifact)
        .collect();
    assert_eq!(
        dependent.len(),
        1,
        "one native learned clause depends on both scoped constraints"
    );
    let metadata = solver.artifact_metadata(dependent[0]).unwrap();
    assert!(metadata
        .provenance()
        .as_slice()
        .contains(&second.assertions()[first.assertions().len() + 1].id));
    eprintln!(
        "scope-dependent learned artifact={:?} support={:?}",
        dependent[0],
        metadata.provenance().as_slice()
    );
    let scoped_events: Vec<_> = graph
        .normalizations()
        .iter()
        .filter_map(|event| match event.outcome {
            sat::certificate::RootNormalizationOutcome::Simplified(output)
                if !event.reasons.is_empty()
                    && [event.source_artifact, output].iter().any(|&artifact| {
                        solver
                            .artifact_metadata(artifact)
                            .ok()
                            .is_some_and(|metadata| {
                                metadata
                                    .provenance()
                                    .as_slice()
                                    .iter()
                                    .any(|id| !first.assertions().iter().any(|a| a.id == *id))
                            })
                    }) =>
            {
                Some(output)
            }
            _ => None,
        })
        .collect();
    assert!(
        !scoped_events.is_empty(),
        "a normalization source or reason belongs to the popped scope"
    );
    drop(records);
    let UnsealedAnswer::Sat(candidate) = result.answer else {
        panic!("inside SAT")
    };
    let model = retained_driver_model(&second, *candidate);
    assert_eq!(model.value(must), Some(model.boolean(true)));
    let (fresh, _) = solve_with_certificate(
        &second,
        &control,
        &mut EngineStats::default(),
        CheckingCertificate::<NoLrat>::with_level(&second, UnsatEvidenceLevel::Lemma),
    );
    let EngineAnswer::Sat(candidate) = fresh else {
        panic!("fresh inside SAT")
    };
    let fresh_model = retained_driver_model(&second, candidate);
    assert_eq!(fresh_model.value(must), Some(fresh_model.boolean(true)));
    let (third, _) = append_prepared(
        &mut session,
        "(pop 1)(push 1)(assert (not must))(check-sat)",
    );
    let result = match search_scope_change(
        result.retired,
        &third,
        &control,
        &mut EngineStats::default(),
    ) {
        Ok(r) => r,
        Err(crate::engine::encode::retained_continuation::PopFailure::Search(e)) => {
            panic!("third search {e:?}")
        }
        Err(_) => panic!("third continuation refuses"),
    };
    let (_, records, _) = result
        .retired
        .owner()
        .solver
        .current_occurrence_records(&third, &control)
        .unwrap();
    assert!(records
        .iter()
        .all(|(_, emission, _)| !dependent.contains(&emission.artifact())
            && !scoped_events.contains(&emission.artifact())));
    let UnsealedAnswer::Sat(candidate) = result.answer else {
        panic!("outside SAT")
    };
    let model = retained_driver_model(&third, *candidate);
    assert_eq!(model.value(must), Some(model.boolean(false)));
    let (fresh, _) = solve_with_certificate(
        &third,
        &control,
        &mut EngineStats::default(),
        CheckingCertificate::<NoLrat>::with_level(&third, UnsatEvidenceLevel::Lemma),
    );
    let EngineAnswer::Sat(candidate) = fresh else {
        panic!("fresh outside SAT")
    };
    let fresh_model = retained_driver_model(&third, candidate);
    assert_eq!(fresh_model.value(must), Some(fresh_model.boolean(false)));
}

#[test]
fn checked_scope_change_reintroduces_cached_predicate_before_alias() {
    let script = "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-fun f (U) Bool)(assert (distinct a b))(push 1)(assert (f a))(check-sat)";
    let (mut session, first, control) = prepared_script(script);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_append_owner(&first, &control, &dag);
    let predicate = first.assertions().last().unwrap().term;
    let (atom, _) = AtomProjection::new(&first).boolean_atom(first.ir_id(predicate).unwrap());
    let literal = owner.solver.theory().atom_lit(atom).unwrap();
    let retired = match continue_checked(owner, fresh(&first, &control), &first, &control) {
        Ok(retired) => retired,
        Err(_) => panic!("predicate scope retires"),
    };
    let (second, _) = append_prepared(
        &mut session,
        "(pop 1)(push 1)(assert (not (f a)))(check-sat)",
    );
    let completed = scope_change_result(complete_scope_change(
        retired,
        &second,
        &control,
        &mut EngineStats::default(),
    ));
    let predicate = second
        .term(second.assertions().last().unwrap().term)
        .unwrap()
        .arguments[0];
    assert_eq!(
        completed
            .retired
            .owner()
            .solver
            .certificate
            .current_literal(TermRef::Original(predicate)),
        Some(literal)
    );
    let EngineAnswer::Sat(candidate) = completed.answer else {
        panic!("new predicate scope is SAT")
    };
    let model = retained_driver_model(&second, candidate);
    assert_eq!(model.value(predicate), Some(model.boolean(false)));
    let EngineAnswer::Sat(candidate) = solve(&second, &control, &mut EngineStats::default()) else {
        panic!("fresh predicate scope is SAT")
    };
    retained_driver_model(&second, candidate);
}

#[test]
fn checked_scope_change_reintroduces_cached_equality_before_alias() {
    let script = "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-const d U)(assert (distinct c d))(push 1)(assert (= a b))(check-sat)";
    let (mut session, first, control) = prepared_script(script);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_append_owner(&first, &control, &dag);
    let retired = match continue_checked(owner, fresh(&first, &control), &first, &control) {
        Ok(retired) => retired,
        Err(_) => panic!("equality scope retires"),
    };
    let (second, _) = append_prepared(
        &mut session,
        "(pop 1)(push 1)(assert (distinct a b))(check-sat)",
    );
    let completed = scope_change_result(complete_scope_change(
        retired,
        &second,
        &control,
        &mut EngineStats::default(),
    ));
    let EngineAnswer::Sat(candidate) = completed.answer else {
        panic!("new equality scope is SAT")
    };
    let model = retained_driver_model(&second, candidate);
    let distinct = second
        .term(second.assertions().last().unwrap().term)
        .unwrap();
    assert_ne!(
        model.value(distinct.arguments[0]),
        model.value(distinct.arguments[1])
    );
    let EngineAnswer::Sat(candidate) = solve(&second, &control, &mut EngineStats::default()) else {
        panic!("fresh equality scope is SAT")
    };
    retained_driver_model(&second, candidate);
}

#[test]
fn checked_scope_change_reintroduces_cached_constant_before_allocation() {
    let script = "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const p Bool)(assert (distinct a b))(push 1)(assert p)(check-sat)";
    let (mut session, first, control) = prepared_script(script);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_append_owner(&first, &control, &dag);
    let predicate = first.assertions().last().unwrap().term;
    let (atom, _) = AtomProjection::new(&first).boolean_atom(first.ir_id(predicate).unwrap());
    let literal = owner.solver.theory().atom_lit(atom).unwrap();
    let retired = match continue_checked(owner, fresh(&first, &control), &first, &control) {
        Ok(retired) => retired,
        Err(_) => panic!("constant scope retires"),
    };
    let (second, _) = append_prepared(&mut session, "(pop 1)(push 1)(assert (not p))(check-sat)");
    let completed = scope_change_result(complete_scope_change(
        retired,
        &second,
        &control,
        &mut EngineStats::default(),
    ));
    let predicate = second
        .term(second.assertions().last().unwrap().term)
        .unwrap()
        .arguments[0];
    assert_eq!(
        completed
            .retired
            .owner()
            .solver
            .certificate
            .current_literal(TermRef::Original(predicate)),
        Some(literal)
    );
    let EngineAnswer::Sat(candidate) = completed.answer else {
        panic!("new constant scope is SAT")
    };
    let model = retained_driver_model(&second, candidate);
    assert_eq!(model.value(predicate), Some(model.boolean(false)));
    let EngineAnswer::Sat(candidate) = solve(&second, &control, &mut EngineStats::default()) else {
        panic!("fresh constant scope is SAT")
    };
    retained_driver_model(&second, candidate);
}

#[test]
fn scope_change_refused_while_repeat_scope_is_still_live() {
    let script = "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert (or p q))(push 1)(assert p)(check-sat)";
    let (_session, first, control) = prepared_script(script);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_append_owner(&first, &control, &dag);
    let retired = match continue_checked(owner, fresh(&first, &control), &first, &control) {
        Ok(retired) => retired,
        Err(_) => panic!("first scope retires"),
    };
    let result = complete_scope_change(retired, &first, &control, &mut EngineStats::default());
    match result {
        Err(PopFailure::Continuation(ContinuationRefusal::Consumed(error))) => {
            assert!(
                matches!(
                    error,
                    RetainedTransportError::Preparation(RetainedPreparationError::Aborted(
                        RetainedAbort::FailedOwner
                    ))
                ),
                "live repeat scope must refuse the scope change: {error:?}"
            );
        }
        Err(PopFailure::Search(_))
        | Err(PopFailure::Continuation(ContinuationRefusal::Reusable { .. })) => {
            panic!("expected the live-scope consumed refusal, got another refusal class")
        }
        Ok(_) => panic!("a scope change with a live repeat scope must be refused"),
    }
}

#[test]
fn scope_change_introduction_order_is_deterministic_across_runs() {
    let script = "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-const p Bool)(declare-fun f (U) Bool)(assert (distinct a c))(push 1)(assert p)(assert (f a))(assert (= a b))(check-sat)";
    let run = || -> (u32, u32) {
        let (mut session, first, control) = prepared_script(script);
        let dag = Dag::build(&first, &control).unwrap();
        let owner = checked_append_owner(&first, &control, &dag);
        let retired = match continue_checked(owner, fresh(&first, &control), &first, &control) {
            Ok(retired) => retired,
            Err(_) => panic!("scope retires"),
        };
        let (second, _) = append_prepared(
            &mut session,
            "(pop 1)(push 1)(assert p)(assert (f a))(assert (= a b))(check-sat)",
        );
        let completed = scope_change_result(complete_scope_change(
            retired,
            &second,
            &control,
            &mut EngineStats::default(),
        ));
        let owner2 = completed.retired.owner();
        (
            owner2.solver.certificate.checker.emitted_step_count(),
            owner2.solver.num_vars(),
        )
    };
    assert_eq!(
        run(),
        run(),
        "two runs must produce the same certificate stream"
    );
}

fn driven_boolean_definition_session(unsat_after_pop: bool) {
    let declarations = concat!(
        "(set-logic QF_UF)(declare-sort U 0)",
        "(declare-fun TRUE () U)(declare-fun FALSE () U)(declare-fun bool (Bool) U)",
        "(declare-fun mem (U U) Bool)(declare-fun apply (U U) U)(declare-fun dom (U) U)(declare-fun ran (U) U)",
        "(declare-fun g_s13_15 () U)(declare-fun g_s54_56 () U)(declare-fun g_s55$1_62 () U)",
        "(declare-fun g_s57$1_64 () U)(declare-fun g_s58$1_65 () U)(declare-fun g_s59$1_66 () U)",
        "(declare-fun g_s61_67 () U)(declare-fun g_s62_68 () U)(declare-fun g_s63_69 () U)",
    );
    let assertion = concat!(
        "(assert (= (bool (and (mem g_s61_67 (dom g_s54_56)) ",
        "(not (mem (apply g_s54_56 g_s61_67) (ran g_s55$1_62))) ",
        "(not (mem g_s61_67 g_s57$1_64))(not (mem g_s61_67 g_s58$1_65)) ",
        "(not (mem g_s61_67 g_s59$1_66))(= g_s63_69 FALSE)(= g_s62_68 g_s13_15))) TRUE))",
    );
    let (mut session, first, control) = prepared_script(&format!(
        "{declarations}(assert (not (= TRUE FALSE)))(check-sat)"
    ));
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_append_owner(&first, &control, &dag);
    assert_fresh_sat(&first, &control);
    let retired = continue_checked(owner, fresh(&first, &control), &first, &control)
        .unwrap_or_else(|_| panic!("base must retain"));
    let (second, _) = append_prepared(&mut session, &format!("(push 1){assertion}(check-sat)"));
    let retired = continue_checked(
        retired.into_owner(),
        fresh(&second, &control),
        &second,
        &control,
    )
    .unwrap_or_else(|_| panic!("definition push must retain"));
    let pushed = complete_append(retired, &second, &control, &mut EngineStats::default()).unwrap();
    let EngineAnswer::Sat(candidate) = pushed.answer else {
        panic!("definition push must be SAT");
    };
    retained_driver_model(&second, candidate);
    assert_fresh_sat(&second, &control);
    let replacement = if unsat_after_pop {
        "(assert (= TRUE FALSE))"
    } else {
        ""
    };
    let (third, _) = append_prepared(&mut session, &format!("(pop 1){replacement}(check-sat)"));
    let popped = scope_change_result(complete_scope_change(
        pushed.retired,
        &third,
        &control,
        &mut EngineStats::default(),
    ));
    if unsat_after_pop {
        assert!(matches!(popped.answer, EngineAnswer::Unsat(_)));
        assert!(matches!(
            solve(&third, &control, &mut EngineStats::default()),
            EngineAnswer::Unsat(_)
        ));
    } else {
        let EngineAnswer::Sat(candidate) = popped.answer else {
            panic!("pop must be SAT");
        };
        retained_driver_model(&third, candidate);
        assert_fresh_sat(&third, &control);
    }
    let (fourth, _) = append_prepared(&mut session, &format!("{assertion}(check-sat)"));
    let retired = match continue_checked(
        popped.retired.into_owner(),
        fresh(&fourth, &control),
        &fourth,
        &control,
    ) {
        Ok(retired) => retired,
        Err(ContinuationRefusal::Reusable { reason, .. }) => panic!("return reusable: {reason:?}"),
        Err(ContinuationRefusal::Consumed(error)) if unsat_after_pop => {
            assert!(matches!(
                error,
                RetainedTransportError::Preparation(RetainedPreparationError::Aborted(
                    RetainedAbort::FailedOwner
                ))
            ));
            let (answer, certificate) = solve_with_certificate(
                &fourth,
                &control,
                &mut EngineStats::default(),
                fresh(&fourth, &control),
            );
            assert!(matches!(answer, EngineAnswer::Unsat(_)));
            assert!(!certificate.failed.get());
            assert!(matches!(
                solve(&fourth, &control, &mut EngineStats::default()),
                EngineAnswer::Unsat(_)
            ));
            return;
        }
        Err(ContinuationRefusal::Consumed(error)) => panic!("return consumed: {error:?}"),
    };
    let returned =
        complete_append(retired, &fourth, &control, &mut EngineStats::default()).unwrap();
    if unsat_after_pop {
        assert!(matches!(returned.answer, EngineAnswer::Unsat(_)));
        assert!(matches!(
            solve(&fourth, &control, &mut EngineStats::default()),
            EngineAnswer::Unsat(_)
        ));
    } else {
        let EngineAnswer::Sat(candidate) = returned.answer else {
            panic!("return must be SAT");
        };
        retained_driver_model(&fourth, candidate);
        assert_fresh_sat(&fourth, &control);
    }
}

#[test]
fn checked_scope_change_reintroduces_popped_boolean_argument_definition() {
    driven_boolean_definition_session(false);
}

#[test]
fn checked_scope_change_retires_definitions_before_current_unsat() {
    driven_boolean_definition_session(true);
}

#[test]
fn checked_scope_change_renews_boolean_argument_needed_for_unsat() {
    let (mut session, first, control) = prepared_script(
        "(set-logic QF_UF)(declare-sort U 0)(declare-fun f (Bool) U)\
         (declare-const a U)(declare-const b U)(declare-const x U)(declare-const y U)\
         (assert true)(check-sat)",
    );
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_append_owner(&first, &control, &dag);
    let (second, _) = append_prepared(
        &mut session,
        "(push 1)(assert (= (f (not (= a b))) x))(check-sat)",
    );
    let retired = continue_checked(owner, fresh(&second, &control), &second, &control)
        .unwrap_or_else(|_| panic!("definition push must retain"));
    let pushed = complete_append(retired, &second, &control, &mut EngineStats::default()).unwrap();
    let EngineAnswer::Sat(candidate) = pushed.answer else {
        panic!("definition push must be SAT");
    };
    retained_driver_model(&second, candidate);
    let (third, _) = append_prepared(&mut session, "(pop 1)(push 1)(assert true)(check-sat)");
    let popped = scope_change_result(complete_scope_change(
        pushed.retired,
        &third,
        &control,
        &mut EngineStats::default(),
    ));
    let EngineAnswer::Sat(candidate) = popped.answer else {
        panic!("replacement scope must be SAT");
    };
    retained_driver_model(&third, candidate);
    let (fourth, _) = append_prepared(
        &mut session,
        "(assert (= a b))(assert (= (f (not (= a b))) x))\
         (assert (= (f false) y))(assert (distinct x y))(check-sat)",
    );
    let retired = continue_checked(
        popped.retired.into_owner(),
        fresh(&fourth, &control),
        &fourth,
        &control,
    )
    .unwrap_or_else(|_| panic!("return handoff must retain"));
    let returned =
        complete_append(retired, &fourth, &control, &mut EngineStats::default()).unwrap();
    assert!(matches!(returned.answer, EngineAnswer::Unsat(_)));
    let (answer, certificate) = solve_with_certificate(
        &fourth,
        &control,
        &mut EngineStats::default(),
        fresh(&fourth, &control),
    );
    assert!(matches!(answer, EngineAnswer::Unsat(_)));
    assert!(!certificate.failed.get());
    assert!(matches!(
        solve(&fourth, &control, &mut EngineStats::default()),
        EngineAnswer::Unsat(_)
    ));
}

#[test]
fn current_assumption_keeps_popped_definition_support() {
    let (mut session, first, control) = prepared_script(
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-fun f (Bool) Bool)(define-fun gate () Bool (f (or p q)))(push 1)(assert gate)(check-sat)",
    );
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_append_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat-assuming (gate))");
    assert!(!second.assumptions().is_empty());
    assert!(owner
        .solver
        .preview_obsolete_occurrences_for_test(&second, &control)
        .unwrap()
        .is_empty());
}

#[test]
fn obsolete_definition_selection_refuses_inexact_bodies_and_popped_scopes() {
    use super::super::super::structural_capture::IntroductionRecipe;
    for damage_scope in [false, true] {
        let (mut session, first, control) = prepared_script(
            "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-fun f (Bool) Bool)(push 1)(assert (f (or p q)))(check-sat)",
        );
        let popped = first.assertions()[0].id;
        let dag = Dag::build(&first, &control).unwrap();
        let mut owner = checked_append_owner(&first, &control, &dag);
        let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
        let capture = &mut owner.solver.certificate.structural_capture;
        if damage_scope {
            let scope = capture.introductions().len();
            let definitions: Vec<_> = capture
                .introductions()
                .iter()
                .enumerate()
                .filter_map(|(index, recipe)| {
                    if let IntroductionRecipe::DefaultEncoding {
                        term,
                        literal,
                        direction,
                        auxiliaries,
                        clauses,
                        ..
                    } = recipe
                    {
                        if !clauses.is_empty() {
                            return Some((
                                index,
                                IntroductionRecipe::DefaultEncoding {
                                    term: *term,
                                    literal: *literal,
                                    direction: *direction,
                                    auxiliaries: auxiliaries.clone(),
                                    clauses: clauses.clone(),
                                    scope,
                                },
                            ));
                        }
                    }
                    None
                })
                .collect();
            capture.push_introduction_for_test(IntroductionRecipe::Scope {
                support: vec![popped].into_boxed_slice(),
                assumptions: Box::new([]),
            });
            for (old, recipe) in definitions {
                let new = capture.introductions().len();
                let clauses: Vec<_> = capture
                    .clauses()
                    .iter()
                    .enumerate()
                    .filter_map(|(index, clause)| (clause.record == old).then_some(index))
                    .collect();
                capture.push_introduction_for_test(recipe);
                for index in clauses {
                    capture.set_clause_record_to(index, new);
                }
            }
        } else {
            for recipe in capture.introductions_mut_for_test() {
                if let IntroductionRecipe::DefaultEncoding { clauses, .. } = recipe {
                    for clause in clauses.iter_mut() {
                        for literal in clause.iter_mut() {
                            *literal = !*literal;
                        }
                    }
                }
            }
        }
        let before = owner.solver.preview_readback_for_test();
        assert!(
            owner
                .solver
                .preview_obsolete_occurrences_for_test(&second, &control)
                .is_err(),
            "damaged scope={damage_scope}"
        );
        assert!(owner.solver.preview_readback_for_test() == before);
    }
}

#[test]
fn obsolete_assumption_support_takes_the_read_only_classification_walk() {
    use crate::engine::encode::replay_plan::ReplayPlan;
    use std::cell::Cell;
    use std::rc::Rc;
    use std::time::Duration;
    let (mut session, first, control) =
        prepared_script("(set-logic QF_UF)(declare-const p Bool)(check-sat-assuming (p))");
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_append_owner(&first, &control, &dag);
    let seed = owner
        .solver
        .preview_compatibility_seed(&first, &control, &[])
        .unwrap();
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    assert!(second.ir_id(first.assumptions()[0].term).is_none());
    let before = owner.solver.preview_readback_for_test();
    let ticks = Rc::new(Cell::new(0));
    let counter = Rc::clone(&ticks);
    let counted = CheckControl::with_test_clock(
        &crate::query::CheckLimits {
            timeout: Some(Duration::from_secs(1)),
            ..Default::default()
        },
        move || {
            counter.set(counter.get() + 1);
            Duration::ZERO
        },
    );
    let prefix = ticks.get();
    let selected = ReplayPlan::obsolete_occurrences(
        &owner.solver.certificate.structural_capture,
        &second,
        &counted,
        &seed.projection,
        &[],
    )
    .unwrap();
    assert!(selected.is_empty());
    assert!(ticks.get() > prefix);
    assert!(owner.solver.preview_readback_for_test() == before);
}

#[test]
fn obsolete_provider_sharing_a_current_atom_is_refused_for_each_provider_kind() {
    use super::super::super::structural_capture::{CapturedTerm, IntroductionRecipe};
    for kind in 0..3 {
        let (mut session, first, control) = prepared_script(
            "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-fun f (Bool) Bool)(push 1)(assert (f (or p q)))(check-sat)",
        );
        let dag = Dag::build(&first, &control).unwrap();
        let mut owner = checked_append_owner(&first, &control, &dag);
        let (second, _) = append_prepared(&mut session, "(pop 1)(assert q)(check-sat)");
        let current = CapturedTerm::Original(second.ir_id(second.assertions()[0].term).unwrap());
        let capture = &mut owner.solver.certificate.structural_capture;
        let (index, variable) = capture
            .introductions()
            .iter()
            .enumerate()
            .find_map(|(index, recipe)| match recipe {
                IntroductionRecipe::DefaultEncoding {
                    term: CapturedTerm::Original(_),
                    literal,
                    clauses,
                    ..
                } if !clauses.is_empty() => Some((index, literal.var())),
                _ => None,
            })
            .unwrap();
        if kind == 1 {
            let IntroductionRecipe::DefaultEncoding {
                term,
                literal,
                direction,
                auxiliaries,
                clauses,
                scope,
            } = capture.introductions()[index].clone()
            else {
                unreachable!()
            };
            capture.introductions_mut_for_test()[index] = IntroductionRecipe::Definition {
                variable: literal.var(),
                term,
                direction,
                auxiliaries,
                clauses,
                scope,
            };
        }
        if kind == 2 {
            let (variable, _) = capture
                .introductions()
                .iter()
                .find_map(|recipe| match recipe {
                    IntroductionRecipe::Atom {
                        variable,
                        term: CapturedTerm::Original(id),
                    } if second.ir_term(*id).is_none() => Some((*variable, *id)),
                    _ => None,
                })
                .unwrap();
            capture.push_introduction_for_test(IntroductionRecipe::Alias {
                term: current,
                literal: variable.pos(),
            });
        } else {
            let atom = capture.introductions_mut_for_test().iter_mut().find(|recipe| matches!(recipe, IntroductionRecipe::Atom { variable: candidate, .. } if *candidate == variable)).unwrap();
            let IntroductionRecipe::Atom { term, .. } = atom else {
                unreachable!()
            };
            *term = current;
        }
        let before = owner.solver.preview_readback_for_test();
        assert_eq!(
            owner
                .solver
                .preview_obsolete_occurrences_for_test(&second, &control)
                .unwrap_err(),
            RetainedPreparationError::Rejected(ReuseRejection::CheckedReplay(
                ReplayIncompatibility::MissingRecipe
            )),
            "kind {kind}"
        );
        assert!(owner.solver.preview_readback_for_test() == before);
    }
}

#[test]
fn current_input_semantic_selection_skips_every_classification_poll() {
    use crate::engine::encode::replay_plan::ReplayPlan;
    use std::cell::Cell;
    use std::rc::Rc;
    use std::time::Duration;
    let (_, snapshot, control) =
        prepared_script("(set-logic QF_UF)(declare-const p Bool)(assert p)(check-sat)");
    let dag = Dag::build(&snapshot, &control).unwrap();
    let owner = checked_append_owner(&snapshot, &control, &dag);
    let seed = owner
        .solver
        .preview_compatibility_seed(&snapshot, &control, &[])
        .unwrap();
    let ticks = Rc::new(Cell::new(0));
    let counter = Rc::clone(&ticks);
    let counted = CheckControl::with_test_clock(
        &crate::query::CheckLimits {
            timeout: Some(Duration::from_secs(1)),
            ..Default::default()
        },
        move || {
            counter.set(counter.get() + 1);
            Duration::ZERO
        },
    );
    let before = ticks.get();
    let selected = ReplayPlan::obsolete_occurrences(
        &owner.solver.certificate.structural_capture,
        &snapshot,
        &counted,
        &seed.projection,
        &seed.survivors,
    )
    .unwrap();
    assert!(selected.is_empty());
    assert_eq!(ticks.get(), before);
}

#[test]
fn obsolete_definition_used_as_a_root_reason_is_refused_read_only() {
    use super::super::super::structural_capture::{CapturedTerm, IntroductionRecipe};
    use crate::engine::encode::replay_plan::ReplayPlan;
    let (mut session, first, control) = prepared_script("(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-fun f (Bool) Bool)(push 1)(assert (f (or p q)))(check-sat)");
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_append_owner(&first, &control, &dag);
    let seed = owner
        .solver
        .preview_compatibility_seed(&first, &control, &[])
        .unwrap();
    let capture = &owner.solver.certificate.structural_capture;
    let clauses = capture
        .introductions()
        .iter()
        .find_map(|recipe| match recipe {
            IntroductionRecipe::DefaultEncoding {
                term: CapturedTerm::Original(_),
                clauses,
                ..
            } if !clauses.is_empty() => Some(clauses),
            _ => None,
        })
        .unwrap();
    let (source, emission, administrative) = seed
        .survivors
        .into_iter()
        .find(|(_, emission, administrative)| {
            !*administrative
                && clauses
                    .iter()
                    .any(|clause| clause.as_ref() == emission.raw())
        })
        .unwrap();
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let before = owner.solver.preview_readback_for_test();
    let reason = sat::retained::CheckedOccurrenceSource::Reason {
        trail: 0,
        literal: emission.raw()[0],
        packed: 0,
    };
    let mut survivors = [(reason, emission, administrative)];
    assert_eq!(
        ReplayPlan::obsolete_occurrences(capture, &second, &control, &seed.projection, &survivors)
            .unwrap_err(),
        RetainedPreparationError::Rejected(ReuseRejection::CheckedReplay(
            ReplayIncompatibility::MissingRecipe
        ))
    );
    assert!(owner.solver.preview_readback_for_test() == before);
    assert!(!matches!(
        source,
        sat::retained::CheckedOccurrenceSource::Reason { .. }
    ));

    survivors[0].2 = true;
    assert!(ReplayPlan::obsolete_occurrences(
        capture,
        &second,
        &control,
        &seed.projection,
        &survivors,
    )
    .unwrap()
    .is_empty());
    assert!(owner.solver.preview_readback_for_test() == before);
}

#[test]
fn retired_theory_with_an_unbound_absent_witness_answers_retained() {
    use super::super::super::structural_capture::{
        CapturedTerm, CapturedUfNode, CapturedUfStep, CapturedUfTerm, IntroductionRecipe,
    };
    let script = include_str!("obsolete_theory_witness.smt2");
    let (declarations, _) = script.split_once("(assert").unwrap();
    let (mut session, first, control) = prepared_script(&format!("{declarations}(check-sat)"));
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_append_owner(&first, &control, &dag);
    let retired = match continue_checked(owner, fresh(&first, &control), &first, &control) {
        Ok(retired) => retired,
        Err(_) => panic!("empty first check must retain"),
    };
    let (second, _) = append_prepared(
        &mut session,
        &format!("(push 1){}(check-sat)", &script[declarations.len()..]),
    );
    let retired = match continue_checked(
        retired.into_owner(),
        fresh(&second, &control),
        &second,
        &control,
    ) {
        Ok(retired) => retired,
        Err(_) => panic!("pushed theory input must retain"),
    };
    let completed =
        complete_append(retired, &second, &control, &mut EngineStats::default()).unwrap();
    let (third, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let capture = &completed
        .retired
        .owner()
        .solver
        .certificate
        .structural_capture;
    let witness = capture.introductions().iter().find_map(|recipe| {
        let IntroductionRecipe::Theory(theory) = recipe else { return None; };
        let nodes = theory.literals.iter().copied().chain(theory.steps.iter().flat_map(|step| match *step {
            CapturedUfStep::Congruence { left, right, .. } => vec![left, right],
            CapturedUfStep::EqualityTrue { node } | CapturedUfStep::EqualityFalse { node } | CapturedUfStep::EqualityArguments { node } => vec![node],
        }));
        nodes.flat_map(|node| match node {
            CapturedUfNode::Term(term) => vec![term],
            CapturedUfNode::Bool(_) => vec![],
            CapturedUfNode::Equality(terms) => terms.into_iter().filter_map(|term| match term { CapturedUfTerm::Term(term) => Some(term), CapturedUfTerm::Bool(_) => None }).collect(),
        }).find_map(|term| {
            let CapturedTerm::Original(id) = term else { return None; };
            (third.ir_term(id).is_none() && !capture.introductions().iter().any(|binding| matches!(binding, IntroductionRecipe::Atom { term: CapturedTerm::Original(bound), .. } | IntroductionRecipe::Alias { term: CapturedTerm::Original(bound), .. } if *bound == id))).then_some(id)
        })
    }).expect("theory has an absent witness without a SAT binding");
    assert!(third.ir_term(witness).is_none());
    let completed = scope_change_result(complete_scope_change(
        completed.retired,
        &third,
        &control,
        &mut EngineStats::default(),
    ));
    let EngineAnswer::Sat(candidate) = completed.answer else {
        panic!("empty pop must be SAT");
    };
    retained_driver_model(&third, candidate);
    let EngineAnswer::Sat(candidate) = solve(&third, &control, &mut EngineStats::default()) else {
        panic!("fresh empty pop must be SAT");
    };
    retained_driver_model(&third, candidate);
}

#[test]
fn obsolete_head_support_is_selected_without_an_obsolete_clause_variable() {
    use super::super::super::structural_capture::{CapturedTerm, IntroductionRecipe};
    use crate::engine::encode::replay_plan::ReplayPlan;
    let (mut session, first, control) = prepared_script("(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-fun f (Bool) Bool)(push 1)(assert (f (or p q)))(check-sat)");
    let dag = Dag::build(&first, &control).unwrap();
    let mut owner = checked_append_owner(&first, &control, &dag);
    let seed = owner
        .solver
        .preview_compatibility_seed(&first, &control, &[])
        .unwrap();
    let capture = &mut owner.solver.certificate.structural_capture;
    let index = capture.introductions().iter().position(|recipe| matches!(recipe, IntroductionRecipe::DefaultEncoding { term: CapturedTerm::Original(_), clauses, .. } if !clauses.is_empty())).unwrap();
    let IntroductionRecipe::DefaultEncoding {
        clauses, literal, ..
    } = &capture.introductions()[index]
    else {
        unreachable!()
    };
    let original_literal = *literal;
    let selected_source = seed
        .survivors
        .into_iter()
        .find(|(_, emission, _)| {
            clauses
                .iter()
                .any(|clause| clause.as_ref() == emission.raw())
        })
        .unwrap();
    let target = selected_source.0;
    let IntroductionRecipe::DefaultEncoding { literal, .. } =
        &mut capture.introductions_mut_for_test()[index]
    else {
        unreachable!()
    };
    *literal = Var(10000).pos();
    let (second, _) = append_prepared(
        &mut session,
        "(pop 1)(assert (= p p))(assert (= q q))(check-sat)",
    );
    let before = owner.solver.preview_readback_for_test();
    let selected = ReplayPlan::obsolete_occurrences(
        &owner.solver.certificate.structural_capture,
        &second,
        &control,
        &seed.projection,
        &[selected_source],
    )
    .unwrap();
    assert!(selected.contains(&target));
    assert!(owner.solver.preview_readback_for_test() == before);
    let IntroductionRecipe::DefaultEncoding { literal, .. } = &mut owner
        .solver
        .certificate
        .structural_capture
        .introductions_mut_for_test()[index]
    else {
        unreachable!()
    };
    *literal = original_literal;
}

#[test]
#[should_panic(expected = "semantic retirement preview differs at detach")]
fn semantic_retirement_prediction_difference_fails_at_detach() {
    let (mut session, first, control) = prepared_script(
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-fun f (Bool) Bool)(push 1)(assert (f (or p q)))(check-sat)",
    );
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_append_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    retained_continuation::prediction_difference_for_test(
        owner,
        fresh(&second, &control),
        &second,
        &control,
    );
}

#[test]
fn absent_theory_witness_needed_by_a_retained_reason_still_refuses_read_only() {
    use super::super::super::structural_capture::{
        CapturedTerm, CapturedUfNode, CapturedUfStep, CapturedUfTerm, IntroductionRecipe,
    };
    use crate::engine::encode::replay_plan::{NeededRecords, ReplayPlan};
    let script = include_str!("obsolete_theory_witness.smt2");
    let (declarations, _) = script.split_once("(assert").unwrap();
    let (mut session, first, control) = prepared_script(&format!(
        "{declarations}(push 1){}(check-sat)",
        &script[declarations.len()..]
    ));
    let dag = Dag::build(&first, &control).unwrap();
    let owner = super::checked_search_owner(&first, &control, &dag, false);
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let seed = owner
        .solver
        .preview_unfiltered_occurrences_for_test(&second, &control)
        .unwrap();
    let capture = &owner.solver.certificate.structural_capture;
    let (source, record, witness) = seed.survivors.iter().find_map(|(source, emission, administrative)| {
        if *administrative { return None; }
        let (origin, _, _) = NeededRecords::resolve_inspected_for_test(capture, &second, &control, *source, emission, &seed.projection).ok()??;
        let IntroductionRecipe::Theory(theory) = &capture.introductions()[origin.record] else { return None; };
        let nodes = theory.literals.iter().copied().chain(theory.steps.iter().flat_map(|step| match *step {
            CapturedUfStep::Congruence { left, right, .. } => vec![left, right],
            CapturedUfStep::EqualityTrue { node } | CapturedUfStep::EqualityFalse { node } | CapturedUfStep::EqualityArguments { node } => vec![node],
        }));
        nodes.flat_map(|node| match node {
            CapturedUfNode::Term(term) => vec![term],
            CapturedUfNode::Bool(_) => vec![],
            CapturedUfNode::Equality(terms) => terms.into_iter().filter_map(|term| match term { CapturedUfTerm::Term(term) => Some(term), CapturedUfTerm::Bool(_) => None }).collect(),
        }).find_map(|term| {
            let CapturedTerm::Original(id) = term else { return None; };
            (second.ir_term(id).is_none() && !capture.introductions().iter().any(|binding| matches!(binding,
                IntroductionRecipe::Atom { term: CapturedTerm::Original(bound), .. }
                | IntroductionRecipe::Alias { term: CapturedTerm::Original(bound), .. } if *bound == id
            ))).then_some((*source, origin.record, id))
        })
    }).expect("the checked Theory emission needs an unbound absent witness");
    assert!(matches!(
        capture.introductions()[record],
        IntroductionRecipe::Theory(_)
    ));
    assert!(second.ir_term(witness).is_none());
    assert!(matches!(
        NeededRecords::close_for_test(capture, &second, &control, &[record]),
        Err(RetainedPreparationError::Rejected(
            ReuseRejection::CheckedReplay(ReplayIncompatibility::MissingRecipe)
        ))
    ));
    let (_, emission, _) = seed
        .survivors
        .into_iter()
        .find(|(candidate, _, _)| *candidate == source)
        .unwrap();
    let reason = sat::retained::CheckedOccurrenceSource::Reason {
        trail: 0,
        literal: emission.raw()[0],
        packed: 0,
    };
    let storage = owner.solver.preview_readback_for_test();
    let steps = owner.solver.certificate.checker.emitted_step_count();
    let sink = fresh(&second, &control);
    super::retirement_continuation_tests::reset_observation();
    assert_eq!(
        ReplayPlan::obsolete_occurrences(
            capture,
            &second,
            &control,
            &seed.projection,
            &[(reason, emission, false)]
        )
        .unwrap_err(),
        RetainedPreparationError::Rejected(ReuseRejection::CheckedReplay(
            ReplayIncompatibility::MissingRecipe
        ))
    );
    assert_eq!(owner.solver.preview_readback_for_test(), storage);
    assert_eq!(owner.solver.certificate.checker.emitted_step_count(), steps);
    assert!(sink.compatibility_sink_unused());
    crate::engine::sat::transport::TRANSPORT_MOVES
        .with(|moves| assert_eq!(*moves.borrow(), (0, 0)));
}

#[test]
fn unpreviewed_engine_detach_keeps_the_generic_full_preflight() {
    let (_, snapshot, control) =
        prepared_script("(set-logic QF_UF)(declare-const p Bool)(assert p)(check-sat)");
    let dag = Dag::build(&snapshot, &control).unwrap();
    let owner = checked_append_owner(&snapshot, &control, &dag);
    let _references = crate::engine::recompute_switch::set_off_for_test(true);
    let before = crate::engine::sat::retained::generic_preflight_walks_for_test();
    owner.detach_for_check(&snapshot, &control).unwrap();
    assert_eq!(
        crate::engine::sat::retained::generic_preflight_walks_for_test(),
        before + 1
    );
}

fn detach_comparison_count(off: bool, owning: bool) -> u64 {
    let (_, snapshot, control) =
        prepared_script("(set-logic QF_UF)(declare-const p Bool)(assert p)(check-sat)");
    let dag = Dag::build(&snapshot, &control).unwrap();
    let owner = checked_append_owner(&snapshot, &control, &dag);
    let _references = crate::engine::recompute_switch::set_off_for_test(off);
    let before = crate::engine::recompute_switch::detach_comparisons();
    if owning {
        assert!(continue_checked(owner, fresh(&snapshot, &control), &snapshot, &control).is_ok());
    } else {
        owner.detach_for_check(&snapshot, &control).unwrap();
    }
    crate::engine::recompute_switch::detach_comparisons() - before
}

#[test]
fn detach_comparison_is_counted_once_on_both_paths() {
    assert_eq!(detach_comparison_count(false, false), 1);
    assert_eq!(detach_comparison_count(false, true), 1);
}

#[test]
fn detach_comparison_is_off_on_both_paths_for_measurement() {
    assert_eq!(detach_comparison_count(true, false), 0);
    assert_eq!(detach_comparison_count(true, true), 0);
}

#[test]
fn detach_comparison_counter_is_independent() {
    use crate::engine::recompute_switch as sw;
    let _references = sw::set_off_for_test(false);
    let counts = || {
        [
            sw::reference_walks(),
            sw::differential_seals(),
            sw::plan_recomputes(),
            sw::census_recaptures(),
            sw::structural_audits(),
            sw::plan_inputs(),
            sw::readiness_consumptions(),
            sw::preview_handoffs(),
            sw::replay_records(),
            sw::introduction_indexes(),
            sw::query_dags(),
        ]
    };
    let before = counts();
    let own = sw::detach_comparisons();
    assert!(sw::gate_detach_comparison());
    assert_eq!(sw::detach_comparisons(), own + 1);
    assert_eq!(counts(), before);
}

#[test]
fn detach_comparison_records_only_with_references_enabled() {
    for off in [true, false] {
        let (_, snapshot, control) =
            prepared_script("(set-logic QF_UF)(declare-const p Bool)(assert p)(check-sat)");
        let dag = Dag::build(&snapshot, &control).unwrap();
        let owner = checked_append_owner(&snapshot, &control, &dag);
        let sink = fresh(&snapshot, &control);
        let _references = crate::engine::recompute_switch::set_off_for_test(off);
        owner
            .preview_compatibility(&sink, &snapshot, &control)
            .unwrap();
        assert_eq!(
            owner.solver.semantic_preview_count_for_test(),
            usize::from(!off)
        );
    }
}

#[test]
fn owning_preview_handoff_uses_a_counted_reference_on_every_detach() {
    let (_, snapshot, control) =
        prepared_script("(set-logic QF_UF)(declare-const p Bool)(assert p)(check-sat)");
    let dag = Dag::build(&snapshot, &control).unwrap();
    let owner = checked_append_owner(&snapshot, &control, &dag);
    let _references = crate::engine::recompute_switch::set_off_for_test(false);
    let before = crate::engine::recompute_switch::preview_handoffs();
    assert!(continue_checked(owner, fresh(&snapshot, &control), &snapshot, &control).is_ok());
    assert_eq!(
        crate::engine::recompute_switch::preview_handoffs(),
        before + 1
    );
}

#[test]
fn owning_preview_handoff_skips_the_generic_walk_with_references_off() {
    let (_, snapshot, control) =
        prepared_script("(set-logic QF_UF)(declare-const p Bool)(assert p)(check-sat)");
    let dag = Dag::build(&snapshot, &control).unwrap();
    let owner = checked_append_owner(&snapshot, &control, &dag);
    let _references = crate::engine::recompute_switch::set_off_for_test(true);
    let before = crate::engine::sat::retained::generic_preflight_walks_for_test();
    let references = crate::engine::recompute_switch::preview_handoffs();
    assert!(continue_checked(owner, fresh(&snapshot, &control), &snapshot, &control).is_ok());
    assert_eq!(
        crate::engine::sat::retained::generic_preflight_walks_for_test(),
        before
    );
    assert_eq!(
        crate::engine::recompute_switch::preview_handoffs(),
        references
    );
}

fn altered_owning_handoff(field: usize, references_off: bool) -> bool {
    let (mut session, first, control) = prepared_script(
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert (or p q))(push 1)(assert p)(check-sat)",
    );
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_append_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(pop 1)(push 1)(assert q)(check-sat)");
    let _references = crate::engine::recompute_switch::set_off_for_test(references_off);
    crate::engine::encode::retained_continuation::preview_handoff::altered_handoff_for_test(
        owner,
        fresh(&second, &control),
        &second,
        &control,
        field,
    )
}

#[test]
#[should_panic(expected = "preview root inspection differs at detach")]
fn owning_handoff_reference_rejects_changed_roots() {
    altered_owning_handoff(0, false);
}

#[test]
#[should_panic(expected = "preview checkpoint differs at detach")]
fn owning_handoff_reference_rejects_changed_checkpoint() {
    altered_owning_handoff(1, false);
}

#[test]
#[should_panic(expected = "preview census differs at detach")]
fn owning_handoff_reference_rejects_changed_census() {
    altered_owning_handoff(2, false);
}

#[test]
#[should_panic(expected = "preview retirement differs at detach")]
fn owning_handoff_reference_rejects_changed_retirement() {
    altered_owning_handoff(3, false);
}

#[test]
#[should_panic(expected = "semantic retirement preview differs at detach")]
fn owning_handoff_reference_rejects_changed_selection() {
    altered_owning_handoff(4, false);
}

#[test]
fn owning_handoff_refuses_an_unpreviewed_issuance_without_references() {
    assert!(altered_owning_handoff(5, true));
}

#[test]
fn engine_detach_inspects_projections_only_without_an_owning_preview() {
    let (_, snapshot, control) =
        prepared_script("(set-logic QF_UF)(declare-const p Bool)(assert p)(check-sat)");
    let dag = Dag::build(&snapshot, &control).unwrap();
    let _references = crate::engine::recompute_switch::set_off_for_test(true);
    let before = crate::engine::retained::generic_detach_inspections_for_test();
    let owner = checked_append_owner(&snapshot, &control, &dag);
    owner.detach_for_check(&snapshot, &control).unwrap();
    assert_eq!(
        crate::engine::retained::generic_detach_inspections_for_test(),
        before + 1
    );
    let before = crate::engine::retained::generic_detach_inspections_for_test();
    let owner = checked_append_owner(&snapshot, &control, &dag);
    assert!(continue_checked(owner, fresh(&snapshot, &control), &snapshot, &control).is_ok());
    assert_eq!(
        crate::engine::retained::generic_detach_inspections_for_test(),
        before
    );
}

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
fn symmetry_occurrence_reference_stays_off_for_measurement() {
    let (_, snapshot, _) =
        prepared_script("(set-logic QF_UF)(declare-const p Bool)(assert p)(check-sat)");
    let _references = crate::engine::recompute_switch::set_off_for_test(true);
    let before = crate::engine::recompute_switch::reference_walks();
    assert!(crate::engine::encode::symmetry_range_occurrence(
        &snapshot,
        snapshot.assertions()[0].term,
    )
    .is_some());
    assert_eq!(crate::engine::recompute_switch::reference_walks(), before);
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
