use super::*;
use crate::certify::TransientSite;
use crate::command::{CommandOutcomeKind, CommandRequest};
use crate::engine::encode::solve_with_transient_fault;

#[test]
fn transient_certificate_abort_finalizes_unknown_and_next_session_check_recovers() {
    let mut session = Session::try_with_config(SessionConfig {
        #[cfg(feature = "proofs")]
        proof_mode: ProofMode::Enabled,
        ..SessionConfig::default()
    })
    .unwrap();
    let mut reader = SExprReader::new("transient-abort.smt2");
    reader.feed(b"(set-logic QF_UF)(declare-sort U 0)(declare-fun f (Bool) U)(declare-const p Bool)(assert (distinct (f true) (f false) (f p)))").unwrap();
    reader.finish();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        execute(&mut session, form, CheckLimits::default()).unwrap();
    }
    assert_eq!(
        session.check(&[], CheckLimits::default()),
        Ok(CheckStatus::Unsat)
    );
    #[cfg(feature = "proofs")]
    assert!(session.cached_search.is_some());
    let prepared = session
        .prepare_controlled_query(&[], CheckLimits::default())
        .unwrap();
    session.ensure_current_prepared_check(&prepared).unwrap();
    let tag = prepared.admission.result_tag();
    let (snapshot, control) = prepared.into_ready().unwrap();
    let mut stats = CheckStats::default();
    let answer = solve_with_transient_fault(
        &snapshot,
        &control,
        stats.engine.insert(EngineStats::default()),
        TransientSite::RequestConflict,
    );
    assert!(stats.engine.as_ref().unwrap().sat.decisions > 0);
    assert_eq!(
        session
            .commit_certificate_engine_result(tag, snapshot, control, &mut stats, answer)
            .unwrap(),
        CheckStatus::Unknown(UnknownReason::CertificateRejected)
    );
    assert_eq!(
        session.check_status(),
        Some(CheckStatus::Unknown(UnknownReason::CertificateRejected))
    );
    assert!(session.current_model_handle().is_none());
    assert!(matches!(session.backend_health, BackendHealth::Rebuild));
    #[cfg(feature = "proofs")]
    {
        assert!(session.current_terminal().is_none());
        assert!(session.cached_search.is_none());
    }
    assert_eq!(
        session.check(&[], CheckLimits::default()),
        Ok(CheckStatus::Unsat)
    );
    assert!(matches!(session.backend_health, BackendHealth::Ready));
}

#[test]
fn ordinary_engine_incomplete_preserves_reason_and_ready_backend() {
    let mut session = Session::new();
    let falsity = session.bool_const(false).unwrap();
    session.assert(falsity, None).unwrap();
    assert_eq!(
        session.check(&[], CheckLimits::default()),
        Ok(CheckStatus::Unsat)
    );
    let prepared = session
        .prepare_controlled_query(&[], CheckLimits::default())
        .unwrap();
    let tag = prepared.admission.result_tag();
    let (snapshot, control) = prepared.into_ready().unwrap();
    let mut stats = CheckStats::default();
    assert_eq!(
        session
            .commit_certificate_engine_result(
                tag,
                snapshot,
                control,
                &mut stats,
                EngineAnswer::Incomplete,
            )
            .unwrap(),
        CheckStatus::Unknown(UnknownReason::IncompleteReasoning)
    );
    assert_eq!(
        session.check_status(),
        Some(CheckStatus::Unknown(UnknownReason::IncompleteReasoning))
    );
    assert!(matches!(session.backend_health, BackendHealth::Ready));
    assert!(session.current_model_handle().is_none());
    #[cfg(feature = "proofs")]
    {
        assert!(session.current_terminal().is_none());
        assert!(session.cached_search.is_none());
    }
    assert_eq!(
        session.check(&[], CheckLimits::default()),
        Ok(CheckStatus::Unsat)
    );
}

#[test]
fn missing_transient_payload_finalizes_with_build_selected_policy() {
    let mut session = Session::new();
    let mut reader = SExprReader::new("missing-transient.smt2");
    reader.feed(b"(set-logic QF_UF)(declare-sort U 0)(declare-fun f (Bool) U)(declare-const p Bool)(assert (distinct (f true) (f false) (f p)))").unwrap();
    reader.finish();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        execute(&mut session, form, CheckLimits::default()).unwrap();
    }
    let prepared = session
        .prepare_controlled_query(&[], CheckLimits::default())
        .unwrap();
    let tag = prepared.admission.result_tag();
    let (snapshot, control) = prepared.into_ready().unwrap();
    let mut stats = CheckStats::default();
    let answer = crate::engine::encode::solve_with_missing_transient_payload(
        &snapshot,
        &control,
        stats.engine.insert(EngineStats::default()),
    );
    assert!(stats.engine.as_ref().unwrap().sat.decisions > 0);
    assert_eq!(
        session
            .commit_certificate_engine_result(tag, snapshot, control, &mut stats, answer)
            .unwrap(),
        CheckStatus::Unknown(if cfg!(feature = "certify") {
            UnknownReason::CertificateRejected
        } else {
            UnknownReason::IncompleteReasoning
        })
    );
    #[cfg(feature = "certify")]
    assert!(matches!(session.backend_health, BackendHealth::Rebuild));
    #[cfg(not(feature = "certify"))]
    assert!(matches!(session.backend_health, BackendHealth::Ready));
    assert!(session.current_model_handle().is_none());
    assert_eq!(
        session.check(&[], CheckLimits::default()),
        Ok(CheckStatus::Unsat)
    );
}

impl Session {
    fn commit_certificate_engine_result(
        &mut self,
        tag: ResultTag,
        snapshot: QuerySnapshot,
        control: CheckControl,
        stats: &mut CheckStats,
        answer: EngineAnswer<crate::certify::TransientCertificateFailure>,
    ) -> Result<CheckStatus, FinalizeError> {
        let started = Instant::now();
        let decision = Self::propose_engine_decision(snapshot, &control, stats, answer);
        self.finalize_decision(
            tag,
            Some(&control),
            std::mem::take(stats),
            started,
            decision,
            |_| {},
        )
    }
}

#[test]
fn rejected_root_certificate_survives_preprocessing_abort_and_rebuilds() {
    let mut session = Session::new();
    let mut reader = SExprReader::new("root-transient-abort.smt2");
    reader.feed(b"(set-logic QF_UF)(assert false)").unwrap();
    reader.finish();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        execute(&mut session, form, CheckLimits::default()).unwrap();
    }
    let prepared = session
        .prepare_controlled_query(&[], CheckLimits::default())
        .unwrap();
    let tag = prepared.admission.result_tag();
    let (snapshot, control) = prepared.into_ready().unwrap();
    let mut stats = CheckStats::default();
    let answer = solve_with_transient_fault(
        &snapshot,
        &control,
        stats.engine.insert(EngineStats::default()),
        TransientSite::TerminalConflict,
    );
    assert_eq!(stats.engine.as_ref().unwrap().search_time, Duration::ZERO);
    assert_eq!(
        session
            .commit_certificate_engine_result(tag, snapshot, control, &mut stats, answer)
            .unwrap(),
        CheckStatus::Unknown(UnknownReason::CertificateRejected)
    );
    assert!(matches!(session.backend_health, BackendHealth::Rebuild));
    assert_eq!(
        session.check(&[], CheckLimits::default()),
        Ok(CheckStatus::Unsat)
    );
    assert!(matches!(session.backend_health, BackendHealth::Ready));
}

fn rejected_euf_witness_recovers(fault: crate::engine::encode::EufFault) {
    let mut session = Session::try_with_config(SessionConfig {
        #[cfg(feature = "proofs")]
        proof_mode: ProofMode::Enabled,
        ..SessionConfig::default()
    })
    .unwrap();
    let mut reader = SExprReader::new("euf-witness-abort.smt2");
    reader.feed(b"(set-logic QF_UF)(declare-sort U 0)(declare-fun f (Bool) U)(declare-const p Bool)(assert (distinct (f true) (f false) (f p)))").unwrap();
    reader.finish();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        execute(&mut session, form, CheckLimits::default()).unwrap();
    }
    assert_eq!(
        session.check(&[], CheckLimits::default()),
        Ok(CheckStatus::Unsat)
    );
    #[cfg(feature = "proofs")]
    assert!(session.cached_search.is_some());
    let prepared = session
        .prepare_controlled_query(&[], CheckLimits::default())
        .unwrap();
    session.ensure_current_prepared_check(&prepared).unwrap();
    let tag = prepared.admission.result_tag();
    let (snapshot, control) = prepared.into_ready().unwrap();
    let mut stats = CheckStats::default();
    let answer = crate::engine::encode::solve_with_euf_fault(
        &snapshot,
        &control,
        stats.engine.insert(EngineStats::default()),
        fault,
    );
    assert!(matches!(answer, EngineAnswer::CertificateFailure(error) if error.is_rejected()));
    assert!(stats.engine.as_ref().unwrap().sat.decisions > 0);
    assert_eq!(stats.engine.as_ref().unwrap().sat.conflicts, 0);
    assert_eq!(
        session
            .commit_certificate_engine_result(tag, snapshot, control, &mut stats, answer)
            .unwrap(),
        CheckStatus::Unknown(UnknownReason::CertificateRejected)
    );
    assert_eq!(
        session.check_status(),
        Some(CheckStatus::Unknown(UnknownReason::CertificateRejected))
    );
    assert!(session.current_model_handle().is_none());
    assert!(matches!(session.backend_health, BackendHealth::Rebuild));
    #[cfg(feature = "proofs")]
    {
        assert!(session.current_terminal().is_none());
        assert!(session.cached_search.is_none());
    }
    assert_eq!(
        session.check(&[], CheckLimits::default()),
        Ok(CheckStatus::Unsat)
    );
    assert!(matches!(session.backend_health, BackendHealth::Ready));
}

#[test]
fn dropped_euf_edge_is_rejected_before_analysis_and_session_recovers() {
    rejected_euf_witness_recovers(crate::engine::encode::EufFault::DroppedEdge);
}

#[test]
fn wrong_euf_congruence_argument_is_rejected_before_analysis_and_session_recovers() {
    rejected_euf_witness_recovers(crate::engine::encode::EufFault::WrongArgument);
}

#[test]
fn stale_euf_literal_is_rejected_before_analysis_and_session_recovers() {
    rejected_euf_witness_recovers(crate::engine::encode::EufFault::StaleLiteral);
}

#[test]
fn symmetry_certificate_veto_uses_public_status_and_recovers() {
    let _recording = crate::engine::encode::enable_history_recording();
    use crate::engine::encode::{solve_with_symmetry_fault, SymmetryFault, SYMMETRY_CASES};
    for index in 0..5 {
        let mut session = Session::try_with_config(SessionConfig {
            #[cfg(feature = "proofs")]
            proof_mode: ProofMode::Enabled,
            ..SessionConfig::default()
        })
        .unwrap();
        let mut reader = SExprReader::new("symmetry-veto.smt2");
        reader.feed(SYMMETRY_CASES[1].1.as_bytes()).unwrap();
        reader.finish();
        let mut query_assumptions = Vec::new();
        while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
            let outcome = execute(&mut session, form, CheckLimits::default()).unwrap();
            if let CommandOutcomeKind::Request(CommandRequest::Check(prepared)) = outcome.kind {
                let (snapshot, _) = prepared.into_ready().unwrap();
                query_assumptions = snapshot
                    .assumptions()
                    .iter()
                    .map(|assumption| assumption.term)
                    .collect();
            }
        }
        let fault = match index {
            0 => SymmetryFault::Generator,
            1 => SymmetryFault::Binding,
            2 => SymmetryFault::Rule,
            3 => SymmetryFault::Clause,
            _ => SymmetryFault::Assumption(
                crate::certify::CheckBinding::for_snapshot(
                    &session.prepare_query(&[], CheckLimits::default()).unwrap(),
                )
                .unwrap(),
            ),
        };
        let label = format!("{fault:?}");
        assert_eq!(
            session.check(&query_assumptions, CheckLimits::default()),
            Ok(CheckStatus::Unsat)
        );
        let prepared = session
            .prepare_controlled_query(&query_assumptions, CheckLimits::default())
            .unwrap();
        session.ensure_current_prepared_check(&prepared).unwrap();
        let tag = prepared.admission.result_tag();
        let (snapshot, control) = prepared.into_ready().unwrap();
        let mut stats = CheckStats::default();
        let commits = session.result_commits;
        let answer = solve_with_symmetry_fault(
            &snapshot,
            &control,
            stats.engine.insert(EngineStats::default()),
            fault,
        );
        assert_eq!(
            session
                .commit_certificate_engine_result(tag, snapshot, control, &mut stats, answer)
                .unwrap(),
            CheckStatus::Unknown(UnknownReason::CertificateRejected),
            "{label}"
        );
        assert_eq!(session.result_commits, commits + 1);
        assert_eq!(
            session.check_status(),
            Some(CheckStatus::Unknown(UnknownReason::CertificateRejected))
        );
        assert!(session.current_model_handle().is_none());
        assert!(matches!(session.backend_health, BackendHealth::Rebuild));
        #[cfg(feature = "proofs")]
        {
            assert!(session.current_terminal().is_none());
            assert!(session.cached_search.is_none());
        }
        assert_eq!(
            session.check(&[], CheckLimits::default()),
            Ok(CheckStatus::Unsat)
        );
        assert!(matches!(session.backend_health, BackendHealth::Ready));
    }
}

#[test]
fn checked_symmetry_answers_validate_originals_through_session_finalizer() {
    use crate::engine::encode::{solve_with_checked_symmetry, SYMMETRY_CASES};
    for &(name, script, expected) in SYMMETRY_CASES {
        let mut session = Session::new();
        let mut reader = SExprReader::new(name);
        reader.feed(script.as_bytes()).unwrap();
        reader.finish();
        while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
            let outcome = execute(&mut session, form, CheckLimits::default()).unwrap();
            if let CommandOutcomeKind::Request(CommandRequest::Check(prepared)) = outcome.kind {
                let tag = prepared.admission.result_tag();
                let (snapshot, control) = prepared.into_ready().unwrap();
                let mut stats = CheckStats::default();
                let answer = solve_with_checked_symmetry(
                    &snapshot,
                    &control,
                    stats.engine.insert(EngineStats::default()),
                );
                assert!(stats.engine.as_ref().unwrap().symmetry_clauses > 0);
                assert_eq!(
                    session
                        .commit_certificate_engine_result(
                            tag, snapshot, control, &mut stats, answer
                        )
                        .unwrap(),
                    if expected == "sat" {
                        CheckStatus::Sat
                    } else {
                        CheckStatus::Unsat
                    }
                );
                assert_eq!(session.current_model_handle().is_some(), expected == "sat");
            }
        }
    }
}

fn checked_script_statuses(script: &[u8]) -> Vec<CheckStatus> {
    let mut session = Session::new();
    let mut reader = SExprReader::new("checked-ingress.smt2");
    reader.feed(script).unwrap();
    reader.finish();
    let mut statuses = Vec::new();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        let outcome = execute(&mut session, form, CheckLimits::default()).unwrap();
        if let CommandOutcomeKind::Request(CommandRequest::Check(prepared)) = outcome.kind {
            #[cfg(feature = "certify")]
            let status = session.check_prepared(prepared).unwrap();
            #[cfg(not(feature = "certify"))]
            let status = {
                let tag = prepared.admission.result_tag();
                let (snapshot, control) = prepared.into_ready().unwrap();
                let mut stats = CheckStats::default();
                let (answer, _) = crate::engine::encode::solve_checked(
                    &snapshot,
                    &control,
                    stats.engine.insert(EngineStats::default()),
                );
                session
                    .commit_certificate_engine_result(tag, snapshot, control, &mut stats, answer)
                    .unwrap()
            };
            assert_eq!(
                session.current_model_handle().is_some(),
                status == CheckStatus::Sat
            );
            statuses.push(status);
        }
    }
    statuses
}

#[test]
fn checked_folded_ite_reduced_queries_reach_answer_ingress() {
    for (script, expected) in [
        (
            include_str!("../../../tests/fixtures/checked-folded-ite/case-01.smt2"),
            CheckStatus::Sat,
        ),
        (
            include_str!("../../../tests/fixtures/checked-folded-ite/case-02.smt2"),
            CheckStatus::Sat,
        ),
        (
            include_str!("../../../tests/fixtures/checked-folded-ite/case-03.smt2"),
            CheckStatus::Unsat,
        ),
        (
            include_str!("../../../tests/fixtures/checked-folded-ite/case-04.smt2"),
            CheckStatus::Sat,
        ),
        (
            include_str!("../../../tests/fixtures/checked-folded-ite/case-05.smt2"),
            CheckStatus::Unsat,
        ),
        (
            include_str!("../../../tests/fixtures/checked-folded-ite/case-06.smt2"),
            CheckStatus::Unsat,
        ),
        (
            include_str!("../../../tests/fixtures/checked-folded-ite/case-07.smt2"),
            CheckStatus::Sat,
        ),
        (
            include_str!("../../../tests/fixtures/checked-folded-ite/case-08.smt2"),
            CheckStatus::Sat,
        ),
        (
            include_str!("../../../tests/fixtures/checked-folded-ite/case-09.smt2"),
            CheckStatus::Unsat,
        ),
        (
            include_str!("../../../tests/fixtures/checked-folded-ite/case-10.smt2"),
            CheckStatus::Sat,
        ),
        (
            include_str!("../../../tests/fixtures/checked-folded-ite/case-11.smt2"),
            CheckStatus::Unsat,
        ),
        (
            include_str!("../../../tests/fixtures/checked-folded-ite/case-12.smt2"),
            CheckStatus::Unsat,
        ),
        (
            include_str!("../../../tests/fixtures/checked-folded-ite/case-13.smt2"),
            CheckStatus::Sat,
        ),
        (
            include_str!("../../../tests/fixtures/checked-folded-ite/case-14.smt2"),
            CheckStatus::Sat,
        ),
        (
            include_str!("../../../tests/fixtures/checked-folded-ite/case-15.smt2"),
            CheckStatus::Unsat,
        ),
        (
            include_str!("../../../tests/fixtures/checked-folded-ite/case-16.smt2"),
            CheckStatus::Sat,
        ),
        (
            include_str!("../../../tests/fixtures/checked-folded-ite/case-17.smt2"),
            CheckStatus::Sat,
        ),
        (
            include_str!("../../../tests/fixtures/checked-folded-ite/case-18.smt2"),
            CheckStatus::Sat,
        ),
        (
            include_str!("../../../tests/fixtures/checked-folded-ite/case-19.smt2"),
            CheckStatus::Sat,
        ),
        (
            include_str!("../../../tests/fixtures/checked-folded-ite/case-20.smt2"),
            CheckStatus::Sat,
        ),
    ] {
        assert_eq!(
            checked_script_statuses(script.as_bytes()),
            [expected],
            "{script}"
        );
    }
    for script in [
        "(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-const p Bool)(assert (= a a b c))(assert (= (ite p a a) c))(check-sat)",
        "(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-const p Bool)(assert (= a b (ite p a a) c))(check-sat)",
    ] {
        assert_eq!(checked_script_statuses(script.as_bytes()), [CheckStatus::Sat]);
    }
}

#[test]
fn checked_boolean_term_alias_assumptions_reach_public_answer_ingress() {
    for suffix in [
        "(check-sat-assuming ((not p)))",
        "(assert (not p))(check-sat)",
    ] {
        let script = format!(
            "(declare-sort U 0)(declare-const p Bool)(declare-fun f (Bool) U)             (assert (not (= (f (or p p)) (f false)))){suffix}"
        );
        assert_eq!(
            checked_script_statuses(script.as_bytes()),
            [CheckStatus::Unsat]
        );
    }
}

#[test]
fn checked_boolean_term_alias_query_reaches_answer_ingress() {
    let script = include_str!("../../../tests/fixtures/checked-folded-ite/boolean-term-alias.smt2");
    assert_eq!(
        checked_script_statuses(script.as_bytes()),
        [CheckStatus::Unsat]
    );
}

#[test]
#[ignore = "full theory corpus audit; ENCODING_INPUT selects one SMT-LIB file"]
fn checked_theory_corpus_input_through_session_finalizer() {
    let path = std::env::var("ENCODING_INPUT").unwrap();
    let statuses = checked_script_statuses(&std::fs::read(&path).unwrap());
    assert_eq!(statuses.len(), 1, "{path}");
    let logical = match statuses[0] {
        CheckStatus::Sat => "sat",
        CheckStatus::Unsat => "unsat",
        CheckStatus::Unknown(reason) => panic!("{path}: {reason:?}"),
    };
    println!("CORPUS_RESULT\t{logical}");
}

#[test]
#[ignore = "artifact corruption audit; ENCODING_INPUT and ENCODING_FAULT select a fixture"]
fn corrupted_answer_ingress_input_through_session_finalizer() {
    let path = std::env::var("ENCODING_INPUT").unwrap();
    let fault = std::env::var("ENCODING_FAULT").unwrap();
    let mut session = Session::new();
    let mut reader = SExprReader::new(path.as_str());
    reader.feed(&std::fs::read(&path).unwrap()).unwrap();
    reader.finish();
    let mut checks = 0;
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        let outcome = execute(&mut session, form, CheckLimits::default()).unwrap();
        if let CommandOutcomeKind::Request(CommandRequest::Check(prepared)) = outcome.kind {
            let tag = prepared.admission.result_tag();
            let (snapshot, control) = prepared.into_ready().unwrap();
            let mut stats = CheckStats::default();
            let answer = if fault == "sat-model" {
                let (mut answer, _) = crate::engine::encode::solve_checked(
                    &snapshot,
                    &control,
                    stats.engine.insert(EngineStats::default()),
                );
                let EngineAnswer::Sat(candidate) = &mut answer else {
                    panic!("expected SAT candidate")
                };
                let table = snapshot.term_table();
                let term = snapshot
                    .assertions()
                    .iter()
                    .map(|assertion| assertion.term)
                    .find(|term| {
                        let id = table.find(*term).unwrap();
                        table.node(id).sort == snapshot.bool_sort()
                            && matches!(table.node(id).operator, Operator::Apply(_))
                            && table.args(id).is_empty()
                    })
                    .expect("positive Boolean assertion");
                candidate.set_value_for_test(table.find(term).unwrap() as usize, 0);
                answer
            } else {
                use crate::engine::encode::EufFault;
                let kind = match fault.as_str() {
                    "unsat-dropped-edge" => EufFault::DroppedEdge,
                    "unsat-wrong-argument" => EufFault::WrongArgument,
                    "unsat-stale-literal" => EufFault::StaleLiteral,
                    _ => panic!("unknown fault"),
                };
                crate::engine::encode::solve_with_euf_fault(
                    &snapshot,
                    &control,
                    stats.engine.insert(EngineStats::default()),
                    kind,
                )
            };
            let result = session
                .commit_certificate_engine_result(tag, snapshot, control, &mut stats, answer);
            if fault == "sat-model" {
                assert!(
                    matches!(result, Err(FinalizeError::Certification(_))),
                    "{result:?}"
                );
            } else {
                assert!(
                    matches!(
                        result,
                        Ok(CheckStatus::Unknown(UnknownReason::CertificateRejected))
                    ),
                    "{result:?}"
                );
            }
            assert!(session.current_model_handle().is_none());
            #[cfg(feature = "proofs")]
            {
                assert!(session.current_terminal().is_none());
                assert!(session.cached_search.is_none());
            }
            assert_eq!(
                session.check(&[], CheckLimits::default()),
                Ok(if fault == "sat-model" {
                    CheckStatus::Sat
                } else {
                    CheckStatus::Unsat
                })
            );
            let kind = if fault == "sat-model" {
                "ModelRejected"
            } else {
                "CertificateRejected"
            };
            println!("CORRUPTION_REJECTED\t{fault}\t{kind}");
            checks += 1;
        }
    }
    assert_eq!(checks, 1);
}

#[cfg(feature = "certify")]
#[test]
fn public_selected_certificate_faults_veto_artifacts_and_cold_rebuild() {
    use crate::engine::encode::{set_certificate_fault, SYMMETRY_CASES};
    for (site, script) in [
        ("producer", "(assert false)"),
        ("unfinished-root", "(assert false)"),
        ("missing-transient", "(declare-sort U 0)(declare-fun f (Bool) U)(declare-const p Bool)(assert (distinct (f true) (f false) (f p)))"),
        ("euf", "(declare-sort U 0)(declare-fun f (Bool) U)(declare-const p Bool)(assert (distinct (f true) (f false) (f p)))"),
        ("final-conflict", "(assert false)"),
        ("symmetry", SYMMETRY_CASES[1].1),
    ] {
        let mut session = Session::new();
        session.set_produce_unsat_cores(true).unwrap();
        let mut reader = SExprReader::new(site);
        reader.feed(script.as_bytes()).unwrap();
        reader.finish();
        while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
            execute(&mut session, form, CheckLimits::default()).unwrap();
        }
        assert_eq!(session.check(&[], CheckLimits::default()), Ok(CheckStatus::Unsat), "{site}");
        assert!(matches!(&session.current_result().unwrap().kind,
            ResultKind::CertifiedUnsat(_, crate::certify::UnsatEvidenceLevel::Lemma)));
        set_certificate_fault(site);
        assert_eq!(session.check(&[], CheckLimits::default()),
            Ok(CheckStatus::Unknown(UnknownReason::CertificateRejected)), "{site}");
        assert!(session.current_model_handle().is_none());
        assert!(matches!(session.named_core_check(), Err(NamedCoreAccessError::NotUnsat)));
        assert!(matches!(session.backend_health, BackendHealth::Rebuild));
        #[cfg(feature = "proofs")]
        { assert!(session.current_terminal().is_none()); assert!(session.cached_search.is_none()); }
        assert_eq!(session.check(&[], CheckLimits::default()), Ok(CheckStatus::Unsat), "{site}");
        assert!(matches!(session.backend_health, BackendHealth::Ready));
        assert!(matches!(&session.current_result().unwrap().kind,
            ResultKind::CertifiedUnsat(_, crate::certify::UnsatEvidenceLevel::Lemma)));
    }
}

#[cfg(feature = "certify")]
#[test]
fn public_selected_fixed_census_covers_producers_and_transient_handoff() {
    use crate::engine::encode::{
        certificate_census, CertificateCensus, ClauseSource, CASES, SYMMETRY_CASES,
    };
    let mut total = CertificateCensus::default();
    let producer = "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)
        (declare-const p Bool)(declare-const q Bool)(declare-fun f (Bool) U)
        (assert (= (f (not p)) a))(assert (= (f (and p q)) b))
        (assert (= (f (and p p)) b))(assert (= (f (or p p)) b))
        (assert (= (f (ite q p p)) b))(assert (or (distinct a b) (= a b)))
        (assert (= (ite p a b) a))(assert (or (= a b) (= b a)))
        (assert (not (not p)))(assert (= a a))(assert q)(check-sat)";
    let inputs = CASES
        .iter()
        .map(|&(name, script, expected)| {
            (
                name,
                format!("(set-logic QF_UF){script}(check-sat)"),
                expected,
            )
        })
        .chain(
            SYMMETRY_CASES
                .iter()
                .map(|&(name, script, expected)| (name, script.to_owned(), expected)),
        )
        .chain(std::iter::once(("producer", producer.to_owned(), "sat")));
    for (name, script, expected) in inputs {
        let mut session = Session::new();
        let mut reader = SExprReader::new(name);
        reader.feed(script.as_bytes()).unwrap();
        reader.finish();
        while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
            let outcome = execute(&mut session, form, CheckLimits::default()).unwrap();
            if let CommandOutcomeKind::Request(CommandRequest::Check(prepared)) = outcome.kind {
                assert_eq!(
                    session.check_prepared(prepared).unwrap(),
                    if expected == "sat" {
                        CheckStatus::Sat
                    } else {
                        CheckStatus::Unsat
                    },
                    "{name}"
                );
                let census = certificate_census();
                assert!(census.lowered_roots > 0, "{name}");
                assert_eq!(
                    census.final_conflicts,
                    usize::from(expected == "unsat"),
                    "{name}"
                );
                total.sources |= census.sources;
                total.rewrites |= census.rewrites;
                total.operators |= census.operators;
                total.transient_sites |= census.transient_sites;
                total.roots += census.roots;
                total.aliases += census.aliases;
                if name == "producer" {
                    assert_eq!(census.sources & (1 << ClauseSource::Symmetry as u8), 0);
                }
                if expected == "unsat" {
                    assert!(matches!(
                        &session.current_result().unwrap().kind,
                        ResultKind::CertifiedUnsat(_, crate::certify::UnsatEvidenceLevel::Lemma)
                    ));
                }
            }
        }
    }
    assert_eq!(total.sources, 0b1111_1110);
    assert_eq!(
        total.rewrites,
        (1 << crate::certify::RewriteRuleId::ALL.len()) - 1
    );
    assert_eq!(total.operators, 0b11_1111_1111);
    assert!(total.aliases > 0 && total.roots > 0);
    for site in [
        TransientSite::RequestConflict,
        TransientSite::LearnedClause,
        TransientSite::TerminalConflict,
    ] {
        assert_ne!(total.transient_sites & (1 << site as u16), 0, "{site:?}");
    }
}

#[cfg(feature = "certify")]
#[test]
fn public_selected_fixed_census_counts_lowered_root_operators() {
    use crate::engine::encode::certificate_census;
    let script = "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)\
                  (declare-const c U)(declare-const p Bool)(declare-const q Bool)\
                  (assert (= a b))(assert (distinct c a))(assert (=> p q))\
                  (assert (not (not p)))(assert (or p q))(check-sat)";
    let mut session = Session::new();
    let mut reader = SExprReader::new("lowered-root-census.smt2");
    reader.feed(script.as_bytes()).unwrap();
    reader.finish();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        let outcome = execute(&mut session, form, CheckLimits::default()).unwrap();
        if let CommandOutcomeKind::Request(CommandRequest::Check(prepared)) = outcome.kind {
            assert_eq!(session.check_prepared(prepared).unwrap(), CheckStatus::Sat);
            let census = certificate_census();
            assert!(census.lowered_roots > 0);
            // BoolConst, Equal, Distinct, Not, Or, Implies.
            assert_eq!(census.operators, 221);
        }
    }
}

#[cfg(all(feature = "certify", target_os = "linux"))]
#[test]
fn selected_repeated_memory_stops_account_retired_allocations_and_drain_disposal() {
    const CHILD: &str = "AXIOM_SMT_CERTIFY_DISPOSAL_CHILD";
    const RETIRED_BYTES: usize = 32 * 1024 * 1024;
    const REPEATS: usize = 4;
    const WAIT: Duration = Duration::from_secs(5);
    if std::env::var_os(CHILD).is_none() {
        let output = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", "session::tests::certify_tests::selected_repeated_memory_stops_account_retired_allocations_and_drain_disposal", "--nocapture"])
            .env(CHILD, "1").output().unwrap();
        assert!(output.status.success(), "{output:?}");
        assert!(
            String::from_utf8_lossy(&output.stdout).contains("ACCOUNTED_DISPOSAL_OK"),
            "{output:?}"
        );
        return;
    }
    fn usage() -> usize {
        std::fs::read_to_string("/proc/self/status")
            .unwrap()
            .lines()
            .filter(|line| line.starts_with("VmRSS:") || line.starts_with("VmSwap:"))
            .map(|line| {
                line.split_whitespace()
                    .nth(1)
                    .unwrap()
                    .parse::<usize>()
                    .unwrap()
                    * 1024
            })
            .sum()
    }
    struct Retired {
        bytes: Box<[u8]>,
        started: std::sync::mpsc::Sender<std::thread::ThreadId>,
        release: std::sync::mpsc::Receiver<()>,
        freed: Arc<std::sync::atomic::AtomicBool>,
    }
    impl Drop for Retired {
        fn drop(&mut self) {
            self.started.send(std::thread::current().id()).unwrap();
            self.release.recv_timeout(WAIT).unwrap();
            self.bytes = Box::new([]);
            self.freed.store(true, Ordering::Release);
        }
    }
    let mut worker = None;
    let mut session = Session::new();
    let falsity = session.bool_const(false).unwrap();
    session.assert(falsity, None).unwrap();
    for _ in 0..REPEATS {
        let prepared = session
            .prepare_controlled_query(&[], CheckLimits::default())
            .unwrap();
        let baseline = usage();
        let bytes = vec![0x5a; RETIRED_BYTES].into_boxed_slice();
        assert!(usage() >= baseline + RETIRED_BYTES / 2);
        let (started, observed) = std::sync::mpsc::channel();
        let (release, released) = std::sync::mpsc::channel();
        let freed = Arc::new(std::sync::atomic::AtomicBool::new(false));
        crate::check_control::defer_drop(Retired {
            bytes,
            started,
            release: released,
            freed: Arc::clone(&freed),
        });
        let current_worker = observed.recv_timeout(WAIT).unwrap();
        if let Some(worker) = worker {
            assert_eq!(current_worker, worker);
        } else {
            worker = Some(current_worker);
        }
        assert!(!freed.load(Ordering::Acquire));
        assert!(usage() >= baseline + RETIRED_BYTES / 2);
        let (stop, stopped) = std::sync::mpsc::channel();
        let releaser = std::thread::spawn(move || {
            stopped.recv_timeout(WAIT).unwrap();
            release.send(()).unwrap();
        });
        assert_eq!(
            session
                .finalize_prepared_check_with_hook(
                    prepared,
                    #[cfg(feature = "proofs")]
                    finalizer_limits(),
                    |control| {
                        let _ = control.exhaust(crate::check_control::ResourceKind::Memory);
                        stop.send(()).unwrap();
                    }
                )
                .unwrap(),
            CheckStatus::Unknown(UnknownReason::Stopped(StopReason::ResourceExhausted(
                crate::check_control::ResourceKind::Memory
            )))
        );
        releaser.join().unwrap();
        assert!(freed.load(Ordering::Acquire));
        assert!(session.memory_shed);
        assert!(session.current_model_handle().is_none());
        assert_eq!(
            session.check(&[], CheckLimits::default()),
            Ok(CheckStatus::Unsat)
        );
        assert!(!session.memory_shed);
    }
    println!("ACCOUNTED_DISPOSAL_OK");
}

#[cfg(feature = "certify")]
#[test]
fn public_selected_checker_stops_preserve_resource_reason() {
    for site in ["stop-producer", "stop-transient"] {
        let mut session = Session::new();
        let mut reader = SExprReader::new("checker-stop.smt2");
        reader.feed(b"(declare-sort U 0)(declare-fun f (Bool) U)(declare-const p Bool)(assert (distinct (f true) (f false) (f p)))").unwrap();
        reader.finish();
        while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
            execute(&mut session, form, CheckLimits::default()).unwrap();
        }
        crate::engine::encode::set_certificate_fault(site);
        assert_eq!(
            session.check(&[], CheckLimits::default()),
            Ok(CheckStatus::Unknown(UnknownReason::Stopped(
                StopReason::ResourceExhausted(crate::check_control::ResourceKind::Steps)
            ))),
            "{site}"
        );
        let engine = session.check_stats().unwrap().engine.as_ref().unwrap();
        assert_eq!(engine.sat.decisions > 0, site == "stop-transient");
        assert!(session.current_model_handle().is_none());
        assert!(!session.is_unusable());
        assert_eq!(
            session.check(&[], CheckLimits::default()),
            Ok(CheckStatus::Unsat)
        );
    }
}

#[cfg(feature = "certify")]
#[test]
#[ignore = "fuzz_certifier.py supplies AXIOM_FUZZ_INPUT and AXIOM_FUZZ_FAULT"]
fn fuzz_certifier_artifact_input() {
    use crate::engine::encode::set_certificate_fault;

    let path = std::env::var("AXIOM_FUZZ_INPUT").unwrap();
    let fault = std::env::var("AXIOM_FUZZ_FAULT").unwrap();
    let mut session = Session::new();
    let mut reader = SExprReader::new(path.as_str());
    reader.feed(&std::fs::read(&path).unwrap()).unwrap();
    reader.finish();
    let mut checks = 0;
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        let outcome = execute(&mut session, form.clone(), CheckLimits::default()).unwrap();
        if let CommandOutcomeKind::Request(CommandRequest::Check(prepared)) = outcome.kind {
            checks += 1;
            match fault.as_str() {
                "clean" => {}
                "sat-model" => set_certificate_fault("sat-model"),
                "unsat-dropped-edge" => set_certificate_fault("unsat-dropped-edge"),
                "unsat-wrong-argument" => set_certificate_fault("unsat-wrong-argument"),
                "unsat-stale-literal" => set_certificate_fault("unsat-stale-literal"),
                _ => panic!("unknown fault: {fault}"),
            }
            let commits = session.result_commits;
            let result = session.check_prepared(prepared);
            let label = match result {
                Err(CheckError::Internal(CheckPhase::OriginalEvaluation)) => {
                    assert_eq!(fault, "sat-model");
                    assert_eq!(session.result_commits, commits);
                    assert!(session.check_status().is_none());
                    "model-rejected"
                }
                Ok(CheckStatus::Unknown(UnknownReason::CertificateRejected)) => {
                    assert_eq!(session.result_commits, commits + 1);
                    assert_eq!(
                        session.check_status(),
                        Some(CheckStatus::Unknown(UnknownReason::CertificateRejected))
                    );
                    assert!(matches!(session.backend_health, BackendHealth::Rebuild));
                    if fault.starts_with("unsat-") {
                        "unsat-rejected"
                    } else {
                        "certificate-rejected"
                    }
                }
                Ok(CheckStatus::Sat) => "sat",
                Ok(CheckStatus::Unsat) => "unsat",
                other => panic!("unexpected certifier outcome: {other:?}"),
            };
            if label.ends_with("rejected") {
                assert!(session.current_model_handle().is_none());
                #[cfg(feature = "proofs")]
                {
                    assert!(session.current_terminal().is_none());
                    assert!(session.cached_search.is_none());
                }
            }
            let repeated = execute(&mut session, form, CheckLimits::default()).unwrap();
            let CommandOutcomeKind::Request(CommandRequest::Check(prepared)) = repeated.kind else {
                panic!("recovery must prepare the same public check");
            };
            let recovered = session.check_prepared(prepared).unwrap();
            let recovery = match recovered {
                CheckStatus::Sat => "sat",
                CheckStatus::Unsat => "unsat",
                other => panic!("recovery failed: {other:?}"),
            };
            assert!(matches!(session.backend_health, BackendHealth::Ready));
            assert_eq!(session.current_model_handle().is_some(), recovery == "sat");
            if label == "model-rejected" {
                assert_eq!(recovery, "sat");
            } else if label == "unsat-rejected" {
                assert_eq!(recovery, "unsat");
            }
            println!("CERTIFIER_RESULT\t{fault}\t{label}\t{recovery}");
        }
    }
    assert_eq!(checks, 1);
}

fn load_script(session: &mut Session, script: &str) {
    let mut reader = SExprReader::new("checked-symmetry.smt2");
    reader.feed(script.as_bytes()).unwrap();
    reader.finish();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        execute(session, form, CheckLimits::default()).unwrap();
    }
}

/// The status of each check of `script` and whether symmetry broke it, through the checked
/// symmetry path; every status agrees with the engine run without a certificate.
fn checked_symmetry_statuses(script: &str) -> Vec<(CheckStatus, bool)> {
    use crate::engine::encode::{solve, solve_with_checked_symmetry, EngineAnswer};

    let mut session = Session::new();
    let mut reader = SExprReader::new("checked-symmetry.smt2");
    reader.feed(script.as_bytes()).unwrap();
    reader.finish();
    let mut statuses = Vec::new();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        let outcome = execute(&mut session, form, CheckLimits::default()).unwrap();
        if let CommandOutcomeKind::Request(CommandRequest::Check(prepared)) = outcome.kind {
            let tag = prepared.admission.result_tag();
            let (snapshot, control) = prepared.into_ready().unwrap();
            let unchecked = match solve(&snapshot, &control, &mut EngineStats::default()) {
                EngineAnswer::Sat(_) => CheckStatus::Sat,
                EngineAnswer::Unsat(_) => CheckStatus::Unsat,
                _ => panic!("the engine left a check of {script} undecided"),
            };
            let mut stats = CheckStats::default();
            let answer = solve_with_checked_symmetry(
                &snapshot,
                &control,
                stats.engine.insert(EngineStats::default()),
            );
            let broken = stats.engine.as_ref().unwrap().symmetry_clauses > 0;
            if let EngineAnswer::CertificateFailure(failure) = &answer {
                panic!("{failure:?} for a check of {script}");
            }
            let status = session
                .commit_certificate_engine_result(tag, snapshot, control, &mut stats, answer)
                .unwrap();
            assert_eq!(status, unchecked, "{script}");
            assert_eq!(
                session.current_model_handle().is_some(),
                status == CheckStatus::Sat
            );
            statuses.push((status, broken));
        }
    }
    statuses
}

#[test]
fn checked_symmetry_answers_orbits_spelled_in_folded_normal_forms() {
    const SAT: (CheckStatus, bool) = (CheckStatus::Sat, true);
    const UNSAT: (CheckStatus, bool) = (CheckStatus::Unsat, true);
    const FALSE: (CheckStatus, bool) = (CheckStatus::Unsat, false);
    for (name, script, expected) in [
        (
            "seed7610-4876-minimized",
            include_str!(
                "../../../tests/fixtures/checked-symmetry-normal-forms/seed7610-4876-minimized.smt2"
            ),
            &[SAT, SAT, UNSAT, UNSAT, UNSAT][..],
        ),
        (
            "seed7610-4876-original",
            include_str!(
                "../../../tests/fixtures/checked-symmetry-normal-forms/seed7610-4876-original.smt2"
            ),
            &[SAT, SAT, FALSE, FALSE, FALSE],
        ),
        (
            "seed7602-7892-minimized",
            include_str!(
                "../../../tests/fixtures/checked-symmetry-normal-forms/seed7602-7892-minimized.smt2"
            ),
            &[UNSAT, UNSAT, UNSAT, UNSAT],
        ),
        (
            "seed7606-9441-minimized",
            include_str!(
                "../../../tests/fixtures/checked-symmetry-normal-forms/seed7606-9441-minimized.smt2"
            ),
            &[UNSAT],
        ),
        (
            "seed7606-9441-original",
            include_str!(
                "../../../tests/fixtures/checked-symmetry-normal-forms/seed7606-9441-original.smt2"
            ),
            &[UNSAT],
        ),
        (
            "seed7608-1717-minimized",
            include_str!(
                "../../../tests/fixtures/checked-symmetry-normal-forms/seed7608-1717-minimized.smt2"
            ),
            &[UNSAT],
        ),
        (
            "seed7608-1717-original",
            include_str!(
                "../../../tests/fixtures/checked-symmetry-normal-forms/seed7608-1717-original.smt2"
            ),
            &[UNSAT],
        ),
    ] {
        assert_eq!(checked_symmetry_statuses(script), expected, "{name}");
    }
}

#[test]
fn checked_symmetry_accepts_every_orbit_detected_under_folded_spellings() {
    use crate::certify::orbit_spellings::{symmetric_script, Rng};

    let mut rng = Rng::new(0x0842_0003);
    let (mut broken, mut satisfiable) = (0, 0);
    for _ in 0..300 {
        let script = format!("{}(check-sat)", symmetric_script(&mut rng, 35));
        let [(status, symmetric)] = checked_symmetry_statuses(&script)[..] else {
            panic!("one check");
        };
        broken += usize::from(symmetric);
        satisfiable += usize::from(symmetric && status == CheckStatus::Sat);
    }
    assert!(broken > 150 && satisfiable > 100, "{broken} {satisfiable}");
}

#[test]
fn orbit_checker_identity_is_as_coarse_as_the_symmetry_detector_normal_form() {
    use crate::certify::{captured_canonical_identities, orbit_spellings, TermRef};
    use crate::engine::dag::Dag;
    use crate::engine::normal::Normal;
    use std::collections::HashMap;

    let mut rng = orbit_spellings::Rng::new(0x0842_0002);
    let mut shared = 0;
    for case in 0..400 {
        let script = orbit_spellings::folded_script(&mut rng);
        let mut session = Session::new();
        load_script(&mut session, &script);
        let members = orbit_spellings::ORBIT.map(|name| {
            let declaration = session.lookup_declaration(name).unwrap();
            TermRef::Original(session.apply(declaration, &[]).unwrap())
        });
        let (snapshot, control) = session
            .prepare_controlled_query(&[], CheckLimits::default())
            .unwrap()
            .into_ready()
            .unwrap();
        let dag = Dag::build(&snapshot, &control).unwrap();
        let normal = Normal::build(&dag);
        let terms = (0..dag.len() as u32)
            .map(|id| TermRef::Original(dag.node(id).term))
            .collect::<Vec<_>>();
        let identities = captured_canonical_identities(&snapshot, &members, &terms).unwrap();
        let mut classes = HashMap::new();
        for (id, &identity) in identities.iter().enumerate() {
            let Some(form) = normal.of(id as u32) else {
                continue;
            };
            if let Some(&(first, class)) = classes.get(&form) {
                shared += 1;
                assert_eq!(
                    identity, class,
                    "case {case}: nodes {first} and {id} share a normal form: {script}"
                );
            } else {
                classes.insert(form, (id, identity));
            }
        }
    }
    assert!(shared > 6000, "{shared}");
}

#[test]
fn folded_orbit_spellings_keep_the_symmetry_certificate_vetoes() {
    let _recording = crate::engine::encode::enable_history_recording();
    use crate::engine::encode::{solve_with_symmetry_fault, SymmetryFault};

    for fault in [
        SymmetryFault::Generator,
        SymmetryFault::Binding,
        SymmetryFault::Rule,
        SymmetryFault::Clause,
    ] {
        let label = format!("{fault:?}");
        let mut session = Session::new();
        load_script(
            &mut session,
            "(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)\
             (declare-const p Bool)(declare-fun f (Bool U) U)\
             (assert (not (not (or (= (f p b) c) (= (f p b) b)))))\
             (assert (or (= (f p c) c) (= (f p c) b)))(assert (or (= a c) (= a b)))",
        );
        let prepared = session
            .prepare_controlled_query(&[], CheckLimits::default())
            .unwrap();
        session.ensure_current_prepared_check(&prepared).unwrap();
        let tag = prepared.admission.result_tag();
        let (snapshot, control) = prepared.into_ready().unwrap();
        let mut stats = CheckStats::default();
        let answer = solve_with_symmetry_fault(
            &snapshot,
            &control,
            stats.engine.insert(EngineStats::default()),
            fault,
        );
        assert_eq!(
            session
                .commit_certificate_engine_result(tag, snapshot, control, &mut stats, answer)
                .unwrap(),
            CheckStatus::Unknown(UnknownReason::CertificateRejected),
            "{label}"
        );
        assert!(session.current_model_handle().is_none());
        assert_eq!(
            session.check(&[], CheckLimits::default()),
            Ok(CheckStatus::Sat),
            "{label}"
        );
    }
}

#[test]
fn checked_symmetry_accepts_a_clause_widened_by_a_skipped_restriction() {
    for script in [
        include_str!("../../../tests/fixtures/checked-symmetry-wider-clause/plain.smt2"),
        include_str!("../../../tests/fixtures/checked-symmetry-wider-clause/folded.smt2"),
    ] {
        assert_eq!(
            checked_symmetry_statuses(script),
            [(CheckStatus::Sat, true)],
            "{script}"
        );
    }
}

#[cfg(feature = "two-worker")]
#[test]
fn checked_workers_from_one_base_answer_through_session_finalizer() {
    use crate::certify::UnsatEvidenceLevel;
    use crate::engine::encode::worker_check::solve_checked_from_base;
    use crate::engine::encode::{build_worker_base, solve_checked};
    use crate::engine::worker::exchange::LemmaExchange;
    const DECLARATIONS: &str = "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)\
        (declare-const b U)(declare-const c U)(declare-fun f (U) U)\
        (declare-const p Bool)(declare-const q Bool)";
    for (script, expected) in [
        (
            "(assert (or (= a b) (= a c)))(assert (not (= (f a) (f b))))\
            (assert (not (= (f a) (f c))))(check-sat)",
            CheckStatus::Unsat,
        ),
        (
            "(assert (or (= a b) (= b c)))(assert (= (f a) (f c)))(check-sat)",
            CheckStatus::Sat,
        ),
        (
            "(assert (xor p q))(check-sat-assuming (p q))",
            CheckStatus::Unsat,
        ),
        (
            "(assert (or p (= a b)))(check-sat-assuming ((not p)))",
            CheckStatus::Sat,
        ),
    ] {
        let mut session = Session::new();
        let mut reader = SExprReader::new("checked-workers.smt2");
        reader
            .feed(format!("{DECLARATIONS}{script}").as_bytes())
            .unwrap();
        reader.finish();
        let mut committed = 0;
        while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
            let outcome = execute(&mut session, form, CheckLimits::default()).unwrap();
            let CommandOutcomeKind::Request(CommandRequest::Check(prepared)) = outcome.kind else {
                continue;
            };
            let tag = prepared.admission.result_tag();
            let (snapshot, control) = prepared.into_ready().unwrap();
            let base = build_worker_base(std::sync::Arc::new(snapshot.clone()), &control).unwrap();
            let fresh = solve_checked(&snapshot, &control, &mut EngineStats::default());
            let workers = [(); 2].map(|()| {
                solve_checked_from_base(
                    &base,
                    &snapshot,
                    &control,
                    &mut EngineStats::default(),
                    &mut LemmaExchange::default(),
                )
                .unwrap()
            });
            let mut stats = CheckStats::default();
            let mut proposals = Vec::new();
            for (answer, evidence) in std::iter::once(fresh).chain(workers) {
                assert_eq!(
                    evidence,
                    (expected == CheckStatus::Unsat).then_some(UnsatEvidenceLevel::Lemma),
                    "{script}"
                );
                let Ok(FinalDecision::Proposed(proposal)) = Session::propose_engine_decision(
                    snapshot.clone(),
                    &control,
                    &mut stats,
                    answer,
                ) else {
                    panic!("the finalizer proposes every checked answer of {script}");
                };
                assert_eq!(proposal.kind.status(), expected, "{script}");
                proposals.push(proposal);
            }
            let winner = proposals.pop().expect("a worker proposal");
            assert_eq!(
                session
                    .finalize_decision(
                        tag,
                        Some(&control),
                        stats,
                        Instant::now(),
                        Ok(FinalDecision::Proposed(winner)),
                        |_| {},
                    )
                    .unwrap(),
                expected,
                "{script}"
            );
            assert_eq!(
                session.current_model_handle().is_some(),
                expected == CheckStatus::Sat
            );
            committed += 1;
        }
        assert_eq!(committed, 1);
    }
}

// Tests alone reach the two-worker check, so the test tree declares its entry.
#[cfg(all(feature = "certify", feature = "two-worker"))]
#[path = "two_worker_check.rs"]
mod two_worker_check;
