use super::*;
use crate::engine::encode::retained_continuation::{
    search_append, search_pop, UnsealedAnswer, SEARCH_PHASES, SEARCH_PRIORITY,
};

#[test]
fn checked_pop_changes_assumptions_on_either_side() {
    for prior in [false, true] {
        let script = format!("(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert (or p q))(push 1){}", if prior { "(check-sat-assuming (p p))" } else { "(check-sat)" });
        let (mut session, first, control) = prepared_script(&script);
        let dag = Dag::build(&first, &control).unwrap();
        let owner = checked_append_owner(&first, &control, &dag);
        let (second, _) = append_prepared(
            &mut session,
            if prior {
                "(check-sat-assuming (p p))"
            } else {
                "(check-sat)"
            },
        );
        let retired = match continue_checked(owner, fresh(&second, &control), &second, &control) {
            Ok(r) => r,
            Err(_) => panic!("assumption fixture retires"),
        };
        let (third, _) = append_prepared(
            &mut session,
            "(pop 1)(check-sat-assuming ((not p) (not p)))",
        );
        let result = match search_pop(retired, &third, &control, &mut EngineStats::default()) {
            Ok(r) => r,
            Err(_) => panic!("pop with changed ordered assumptions"),
        };
        let UnsealedAnswer::Sat(candidate) = result.answer else {
            panic!("SAT")
        };
        let model = retained_driver_model(&third, *candidate);
        let p = third.assumptions()[0].atom;
        assert_eq!(model.value(p), Some(model.boolean(false)));
        let (fresh, _) = solve_with_certificate(
            &third,
            &control,
            &mut EngineStats::default(),
            CheckingCertificate::<NoLrat>::with_level(&third, UnsatEvidenceLevel::Lemma),
        );
        let EngineAnswer::Sat(candidate) = fresh else {
            panic!("fresh SAT")
        };
        let fresh_model = retained_driver_model(&third, candidate);
        assert_eq!(fresh_model.value(p), Some(fresh_model.boolean(false)));
    }
}

#[test]
fn checked_pop_retires_scope_dependent_learning_and_changes_model() {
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
    let (third, _) = append_prepared(&mut session, "(pop 1)(check-sat-assuming ((not must)))");
    let result = match search_pop(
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

// A fresh solve of a snapshot whose scope was popped is refused: the answer is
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
