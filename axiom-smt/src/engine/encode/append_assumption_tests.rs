use super::*;
use crate::engine::encode::retained_continuation::{
    search_append, search_repeat, Fault, RepeatFailure, SearchDeficit, UnsealedAnswer, FAULT,
};

#[test]
fn checked_append_direction_delta_rejection_is_consumed_before_search() {
    let script = "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(declare-const s Bool)(assert (or (and p q) r))(check-sat)";
    let (mut session, first, control) = prepared_script(script);
    let dag = Dag::build(&first, &control).unwrap();
    let mut owner = checked_append_owner(&first, &control, &dag);
    assert!(owner.solver.certificate.structural_capture.introductions().iter().any(|recipe| {
        matches!(recipe, IntroductionRecipe::DefaultEncoding {
            term: CapturedTerm::Original(term), direction: DefinitionDirection::Forward, ..
        } if first.ir_term(*term).is_some_and(|term| first.term(term).unwrap().operator == Operator::And))
    }));
    let events = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
    owner.continuation_probe = Some(PayloadDropProbe::new(events.clone(), "append-delta"));
    let (second, _) = append_prepared(&mut session, "(assert (or (not (and p q)) s))(check-sat)");
    let retired = match continue_checked(owner, fresh(&second, &control), &second, &control) {
        Ok(retired) => retired,
        Err(_) => panic!("opposite-direction fixture must retire"),
    };
    reset_observation();
    FAULT.with(|fault| *fault.borrow_mut() = Some(Fault::AppendDeltaAdmission));
    let mut stats = EngineStats::default();
    let result = search_append(retired, &second, &control, &mut stats);
    FAULT.with(|fault| *fault.borrow_mut() = None);
    match result {
        Err(RepeatFailure::Execution(actual)) => assert_eq!(
            actual,
            RetainedTransportError::Certificate(TransientCertificateFailure::MISSING_PAYLOAD)
        ),
        Err(error) => panic!("wrong delta admission refusal: {error:?}"),
        Ok(_) => panic!("damaged native direction delta was admitted"),
    }
    OBSERVATION.with(|state| {
        let state = state.borrow();
        assert!(state.fault_hit);
        assert_eq!(state.phase, "delta");
        assert!(state.search_result.is_none());
    });
    assert_eq!(stats.search_time, Duration::ZERO);
    crate::check_control::finish_disposal();
    assert_eq!(events.lock().unwrap().len(), 1);
}

#[test]
fn checked_append_and_compound_ordered_assumptions_use_current_scope() {
    let suffix = "(define-fun gate () Bool (xor p q))(assert (or gate q))(check-sat-assuming (gate gate (not q)))";
    let (mut session, first, control) = prepared_script(APPEND_DELTA_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_append_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, suffix);
    assert_eq!(second.assertions().len(), first.assertions().len() + 1);
    assert_eq!(second.assumptions().len(), 3);
    let assumption = second.assumptions()[0].atom;
    assert_eq!(second.assumptions()[1].atom, assumption);
    assert!(!second.assumptions()[0].negated);
    assert!(!second.assumptions()[1].negated);
    assert!(second.assumptions()[2].negated);
    assert_eq!(second.term(assumption).unwrap().operator, Operator::Xor);
    assert!(first.ir_id(assumption).is_none());
    let appended = second
        .term(second.assertions().last().unwrap().term)
        .unwrap();
    assert!(appended.arguments.contains(&assumption));
    let retired = match continue_checked(owner, fresh(&second, &control), &second, &control) {
        Ok(retired) => retired,
        Err(_) => panic!("append and assumptions fixture must retire"),
    };
    let result = search_append(retired, &second, &control, &mut EngineStats::default()).unwrap();
    let solver = &result.retired.owner().solver;
    let graph = &solver.certificate.structural_capture;
    let captured = CapturedTerm::Original(second.ir_id(assumption).unwrap());
    let (record, scope) = graph
        .introductions()
        .iter()
        .enumerate()
        .find_map(|(record, recipe)| match recipe {
            IntroductionRecipe::Definition { term, scope, .. }
            | IntroductionRecipe::DefaultEncoding { term, scope, .. }
                if *term == captured =>
            {
                Some((record, *scope))
            }
            _ => None,
        })
        .expect("compound assumption has a current accepted definition");
    let IntroductionRecipe::Scope { assumptions, .. } = &graph.introductions()[scope] else {
        panic!("compound definition must name its accepted scope");
    };
    assert_eq!(assumptions.len(), 3);
    for (ordinal, (captured, current)) in assumptions.iter().zip(second.assumptions()).enumerate() {
        assert_eq!(captured.ordinal as usize, ordinal);
        assert_eq!(
            captured.atom,
            CapturedTerm::Original(second.ir_id(current.atom).unwrap())
        );
        assert_eq!(captured.negated, current.negated);
    }
    let rows: Vec<_> = graph
        .clauses()
        .iter()
        .filter(|row| row.record == record)
        .collect();
    assert!(!rows.is_empty());
    #[cfg(any(feature = "proofs", feature = "certify"))]
    {
        let (_, _, registry) = solver
            .current_occurrence_records(&second, &control)
            .unwrap();
        let artifact = super::super::super::super::replay_approval::direction_artifact_for_test(
            graph, record, registry, &second, &control,
        )
        .unwrap();
        assert_eq!(artifact, rows[0].artifact);
        assert!(!artifact.is_local());
    }
    for row in rows {
        assert!(!row.artifact.is_local());
        let metadata = solver.artifact_metadata(row.artifact).unwrap();
        let key = metadata
            .single_query_key()
            .expect("compound assumption is query-scoped");
        assert!(key.is_valid_for(&second));
        assert!(!key.is_valid_for(&first));
    }
    graph.audit_structure(&second, &control).unwrap();
    let UnsealedAnswer::Sat(candidate) = result.answer else {
        panic!("append with compound assumptions must be SAT");
    };
    retained_driver_model(&second, *candidate);
    let independent_script = APPEND_DELTA_FIRST.replace("(check-sat)", "") + suffix;
    let (_, independent, independent_control) = prepared_script(&independent_script);
    let EngineAnswer::Sat(candidate) = solve(
        &independent,
        &independent_control,
        &mut EngineStats::default(),
    ) else {
        panic!("fresh append with compound assumptions must be SAT");
    };
    retained_driver_model(&independent, candidate);
}

#[test]
fn checked_repeat_keeps_assumption_deficit_append_removes_it() {
    for append in [false, true] {
        let (mut session, first, control) = prepared_script(APPEND_DELTA_FIRST);
        let dag = Dag::build(&first, &control).unwrap();
        let owner = checked_append_owner(&first, &control, &dag);
        let (second, _) = append_prepared(&mut session, "(check-sat)");
        let retired = match continue_checked(owner, fresh(&second, &control), &second, &control) {
            Ok(retired) => retired,
            Err(_) => panic!("same-query deficit fixture must retire"),
        };
        assert!(retired
            .deficits()
            .iter()
            .any(|(deficit, _)| *deficit == SearchDeficit::Assumptions));
        let result = if append {
            search_append(retired, &second, &control, &mut EngineStats::default())
        } else {
            search_repeat(retired, &second, &control, &mut EngineStats::default())
        }
        .unwrap();
        assert_eq!(
            result
                .retired
                .deficits()
                .iter()
                .any(|(deficit, _)| *deficit == SearchDeficit::Assumptions),
            !append
        );
        let UnsealedAnswer::Sat(candidate) = result.answer else {
            panic!("same-query check must be SAT");
        };
        retained_driver_model(&second, *candidate);
    }
}

#[test]
fn checked_repeat_after_successful_append_assumptions_is_consumed() {
    let (mut session, first, control) = prepared_script(APPEND_DELTA_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_append_owner(&first, &control, &dag);
    let (second, _) = append_prepared(
        &mut session,
        "(assert (or p q))(check-sat-assuming (p p (not q)))",
    );
    assert_eq!(second.assertions().len(), first.assertions().len() + 1);
    assert_eq!(second.assumptions().len(), 3);
    let retired = match continue_checked(owner, fresh(&second, &control), &second, &control) {
        Ok(retired) => retired,
        Err(_) => panic!("append assumptions fixture must retire"),
    };
    let mut result =
        search_append(retired, &second, &control, &mut EngineStats::default()).unwrap();
    let UnsealedAnswer::Sat(candidate) = result.answer else {
        panic!("append assumptions must be SAT");
    };
    retained_driver_model(&second, *candidate);
    let events = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
    result.retired.owner_mut().continuation_probe = Some(PayloadDropProbe::new(
        events.clone(),
        "repeat-after-assumptions",
    ));
    let (third, _) = append_prepared(&mut session, "(check-sat)");
    assert!(third.assumptions().is_empty());
    reset_observation();
    let mut stats = EngineStats::default();
    assert!(matches!(
        search_repeat(result.retired, &third, &control, &mut stats),
        Err(RepeatFailure::UserAssumptions)
    ));
    assert_eq!(stats.search_time, Duration::ZERO);
    OBSERVATION.with(|state| assert!(state.borrow().search_result.is_none()));
    crate::check_control::finish_disposal();
    assert_eq!(events.lock().unwrap().len(), 1);
}
