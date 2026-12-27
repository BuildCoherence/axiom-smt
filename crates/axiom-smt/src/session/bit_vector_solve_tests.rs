use super::*;
use crate::command::execute;
use crate::elaboration::elaborate;
use crate::engine::bv_compose::census;
use crate::reader::{ReadOutcome, SExpr, SExprReader};

fn form(text: &str) -> SExpr {
    let mut reader = SExprReader::new("bv-wire.smt2");
    reader.feed(text.as_bytes()).unwrap();
    reader.finish();
    let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
        panic!("one form")
    };
    form
}

fn session() -> Session {
    let mut session = Session::try_with_config(SessionConfig {
        logic: Logic::QfBv,
        proof_mode: ProofMode::Disabled,
    })
    .unwrap();
    let sort = session.bit_vector_sort(4).unwrap();
    let declaration = session.declare("x", &[], sort).unwrap();
    let x = session.apply(declaration, &[]).unwrap();
    let one = session.bit_vector_literal("1", 4).unwrap();
    let sum = session
        .bit_vector_apply(crate::term::BitVectorOperator::Add, &[x, one])
        .unwrap();
    let two = session.bit_vector_literal("2", 4).unwrap();
    let root = session.construct(Operator::Equal, &[sum, two]).unwrap();
    session.assert(root, None).unwrap();
    session
}

fn recovers(session: &mut Session) {
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        CheckStatus::Sat
    );
    let model = session.current_model_handle().unwrap();
    let x = elaborate(session, form("x")).unwrap().term;
    let value = session.get_value(model, x).unwrap();
    assert_eq!(session.serialize_value(model, value).unwrap(), "#b0001");
}

fn wide_arithmetic(width: u32) -> (Session, Term, Term, Term) {
    use crate::term::BitVectorOperator;
    let mut session = Session::try_with_config(SessionConfig {
        logic: Logic::QfBv,
        proof_mode: ProofMode::Disabled,
    })
    .unwrap();
    let sort = session.bit_vector_sort(width).unwrap();
    let a = session.declare("a", &[], sort).unwrap();
    let a = session.apply(a, &[]).unwrap();
    let b = session.declare("b", &[], sort).unwrap();
    let b = session.apply(b, &[]).unwrap();
    let product = session
        .bit_vector_apply(BitVectorOperator::Multiply, &[a, b])
        .unwrap();
    let quotient = session
        .bit_vector_apply(BitVectorOperator::Udiv, &[a, b])
        .unwrap();
    let distinct = session
        .construct(Operator::Distinct, &[product, quotient])
        .unwrap();
    session.assert(distinct, None).unwrap();
    (session, a, b, quotient)
}

#[test]
fn wide_zero_models_recompute_division_and_original_values() {
    for width in [65, 1024] {
        let (mut session, a, b, quotient) = wide_arithmetic(width);
        let zero = session.bit_vector_literal("0", width).unwrap();
        for term in [a, b] {
            let root = session.construct(Operator::Equal, &[term, zero]).unwrap();
            session.assert(root, None).unwrap();
        }
        assert_eq!(
            session.check(&[], CheckLimits::default()).unwrap(),
            CheckStatus::Sat
        );
        let model = session.current_model_handle().unwrap();
        let value = session.get_value(model, quotient).unwrap();
        assert_eq!(
            session.serialize_value(model, value).unwrap(),
            format!("#b{}", "1".repeat(width as usize))
        );
    }
}

#[test]
fn false_zero_models_resume_checked_search_under_assumptions() {
    let (mut session, a, b, _) = wide_arithmetic(65);
    let zero = session.bit_vector_literal("0", 65).unwrap();
    let one = session.bit_vector_literal("1", 65).unwrap();
    let a_zero = session.construct(Operator::Equal, &[a, zero]).unwrap();
    let a_one = session.construct(Operator::Equal, &[a, one]).unwrap();
    let b_zero = session.construct(Operator::Equal, &[b, zero]).unwrap();
    let b_one = session.construct(Operator::Equal, &[b, one]).unwrap();
    let p = session.declare("p", &[], session.bool_sort()).unwrap();
    let p = session.apply(p, &[]).unwrap();
    let q = session.declare("q", &[], session.bool_sort()).unwrap();
    let q = session.apply(q, &[]).unwrap();
    for (selector, equalities) in [(p, [a_one, b_zero]), (q, [a_zero, b_one])] {
        let body = session.construct(Operator::And, &equalities).unwrap();
        let guarded = session
            .construct(Operator::Implies, &[selector, body])
            .unwrap();
        session.assert(guarded, None).unwrap();
    }
    assert_eq!(
        session.check(&[p], CheckLimits::default()).unwrap(),
        CheckStatus::Sat
    );
    assert_eq!(
        session.check(&[q], CheckLimits::default()).unwrap(),
        CheckStatus::Unsat
    );
    assert!(session.current_model_handle().is_none());
    let not_p = session.construct(Operator::Not, &[p]).unwrap();
    let not_q = session.construct(Operator::Not, &[q]).unwrap();
    assert_eq!(
        session
            .check(&[not_p, not_q], CheckLimits::default())
            .unwrap(),
        CheckStatus::Sat
    );
}

#[test]
fn integer_model_proposal_evaluates_the_capture_and_commits_no_answer() {
    let mut session = session();
    let x = elaborate(&mut session, form("x")).unwrap().term;
    let sort = session.bit_vector_sort(4).unwrap();
    let unused = session.declare("unused", &[], sort).unwrap();
    let unused = session.apply(unused, &[]).unwrap();
    let unused_bool = session
        .declare("unused_bool", &[], session.bool_sort())
        .unwrap();
    let unused_bool = session.apply(unused_bool, &[]).unwrap();
    let prepared = session
        .prepare_controlled_query(&[], CheckLimits::default())
        .unwrap();
    let model = Session::propose_integer_model(prepared).unwrap().unwrap();
    assert_eq!(
        model
            .bit_vector_text(model.value(x).unwrap())
            .unwrap()
            .unwrap(),
        "#b0001"
    );
    assert!(session.current_model_handle().is_none());
    let value = crate::model_eval::evaluate_current_term(&model, &session, unused).unwrap();
    assert_eq!(model.bit_vector_text(value).unwrap().unwrap(), "#b0000");
    let value = crate::model_eval::evaluate_current_term(&model, &session, unused_bool).unwrap();
    assert_eq!(value.as_bool(), Some(false));
    recovers(&mut session);
}

#[test]
fn integer_model_proposal_withholds_false_or_malformed_models_and_checked_circuits() {
    let mut session = session();
    let prepared = session
        .prepare_controlled_query(&[], CheckLimits::default())
        .unwrap();
    FAULT.set(Fault::MalformedModel);
    let proposed = Session::propose_integer_model(prepared);
    assert!(matches!(proposed, Err(ProducerFailure::Invalid(_))));
    assert!(session.current_model_handle().is_none());
    let prepared = session
        .prepare_controlled_query(&[], CheckLimits::default())
        .unwrap();
    crate::engine::bv_compose::plant_public_template_fault();
    assert!(Session::propose_integer_model(prepared).unwrap().is_none());
    recovers(&mut session);

    let mut boolean = Session::try_with_config(SessionConfig {
        logic: Logic::QfBv,
        proof_mode: ProofMode::Disabled,
    })
    .unwrap();
    let declaration = boolean.declare("b", &[], boolean.bool_sort()).unwrap();
    let b = boolean.apply(declaration, &[]).unwrap();
    boolean.assert(b, None).unwrap();
    let prepared = boolean
        .prepare_controlled_query(&[], CheckLimits::default())
        .unwrap();
    FAULT.set(Fault::FalseModel);
    assert!(matches!(Session::propose_integer_model(prepared), Ok(None)));
    assert!(boolean.current_model_handle().is_none());
}

#[test]
fn integer_model_proposal_preserves_memory_stops_and_incomplete_capture() {
    let mut session = session();
    let mut prepared = session
        .prepare_controlled_query(&[], CheckLimits::default())
        .unwrap();
    let PreparedCheckState::Ready(ready) = &mut prepared.state else {
        panic!("ready capture")
    };
    ready
        .control
        .exhaust(crate::check_control::ResourceKind::Memory)
        .unwrap_err();
    assert!(matches!(
        Session::propose_integer_model(prepared),
        Err(ProducerFailure::Stopped(StopReason::ResourceExhausted(
            crate::check_control::ResourceKind::Memory
        )))
    ));
    let mut prepared = session
        .prepare_controlled_query(&[], CheckLimits::default())
        .unwrap();
    prepared.state = PreparedCheckState::Incomplete;
    assert!(Session::propose_integer_model(prepared).unwrap().is_none());
    recovers(&mut session);
}

#[test]
fn integer_model_proposal_never_refutes_and_keeps_cancellation() {
    let mut session = session();
    let falsehood = session.bool_const(false).unwrap();
    session.assert(falsehood, None).unwrap();
    let prepared = session
        .prepare_controlled_query(&[], CheckLimits::default())
        .unwrap();
    assert!(Session::propose_integer_model(prepared).unwrap().is_none());
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        CheckStatus::Unsat
    );
    let cancellation = crate::query::CancellationToken::new();
    cancellation.cancel();
    let prepared = session
        .prepare_controlled_query(
            &[],
            CheckLimits {
                cancellation: Some(cancellation),
                ..CheckLimits::default()
            },
        )
        .unwrap();
    assert!(matches!(
        Session::propose_integer_model(prepared),
        Err(ProducerFailure::Stopped(StopReason::Cancelled))
    ));
}

#[test]
fn model_proposal_failures_keep_artifacts_stops_and_refusals_distinct() {
    use crate::engine::encode::bv_terminal::Reason;
    let control = CheckControl::new(&CheckLimits::default());
    assert!(matches!(
        compose_error(
            ComposeError::ModelProposal(Reason::Stopped(StopReason::Cancelled)),
            &control
        ),
        Err(ProducerFailure::Stopped(StopReason::Cancelled))
    ));
    assert!(matches!(
        compose_error(
            ComposeError::ModelProposal(Reason::Artifact(ArtifactError::AnswerContextMismatch)),
            &control
        ),
        Err(ProducerFailure::Invalid(FinalizeError::Artifact(
            ArtifactError::AnswerContextMismatch
        )))
    ));
    assert!(matches!(
        compose_error(
            ComposeError::ModelProposal(Reason::Certificate(
                crate::certify::TransientCertificateFailure::MISSING_PAYLOAD
            )),
            &control
        ),
        Ok(FinalDecision::CertificateRejected)
    ));
    let Ok(FinalDecision::Proposed(proposed)) =
        compose_error(ComposeError::ModelProposal(Reason::Incomplete), &control)
    else {
        panic!("incomplete proposal")
    };
    assert!(matches!(proposed.kind.status(), CheckStatus::Unknown(_)));
}

#[test]
fn incorrect_bv_template_vetoes_publication_and_subsequent_valid_check_recovers() {
    let mut session = session();
    crate::engine::bv_compose::plant_public_template_fault();
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        CheckStatus::Unknown(UnknownReason::CertificateRejected)
    );
    assert!(session.current_model_handle().is_none());
    recovers(&mut session);
}

#[test]
fn alien_bv_scope_is_an_internal_artifact_error_and_subsequent_valid_check_recovers() {
    let mut session = session();
    FAULT.set(Fault::AlienScope);
    assert_eq!(
        session.check(&[], CheckLimits::default()),
        Err(CheckError::Internal(CheckPhase::EncodingCheck))
    );
    assert!(session.current_model_handle().is_none());
    recovers(&mut session);
}

#[test]
fn malformed_completed_bv_model_is_an_internal_error_and_subsequent_valid_check_recovers() {
    let mut session = session();
    FAULT.set(Fault::MalformedModel);
    assert_eq!(
        session.check(&[], CheckLimits::default()),
        Err(CheckError::Internal(CheckPhase::Model))
    );
    assert!(session.current_model_handle().is_none());
    recovers(&mut session);
}

#[test]
fn slice_equalities_stay_local_to_each_disjunct() {
    let mut session = Session::try_with_config(SessionConfig {
        logic: Logic::QfBv,
        proof_mode: ProofMode::Disabled,
    })
    .unwrap();
    for text in [
        "(declare-const x (_ BitVec 8))",
        "(declare-const y (_ BitVec 4))",
        "(declare-const z (_ BitVec 4))",
        "(assert (or (distinct ((_ extract 7 6) x) ((_ extract 3 2) x))
                     (not (= ((_ extract 5 4) x) ((_ extract 1 0) x)))))",
        "(assert (or (= x (concat y y)) (= (concat z z) x)
                     (and (= z ((_ extract 7 4) x)) (= y ((_ extract 3 0) x)))))",
    ] {
        execute(&mut session, form(text), CheckLimits::default()).unwrap();
    }
    let refuted = |session: &mut Session| {
        let query = session.prepare_query(&[], CheckLimits::default()).unwrap();
        crate::certify::bv_slices::refutes(&query, &CheckControl::new(&CheckLimits::default()))
            .unwrap()
    };
    assert!(!refuted(&mut session));
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        CheckStatus::Sat
    );
    execute(
        &mut session,
        form("(assert (= y z))"),
        CheckLimits::default(),
    )
    .unwrap();
    assert!(refuted(&mut session));
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        CheckStatus::Unsat
    );
}

#[test]
fn checked_bv_unsat_retains_lemma_evidence_and_exact_capture() {
    let mut session = Session::try_with_config(SessionConfig {
        logic: Logic::QfBv,
        proof_mode: ProofMode::Disabled,
    })
    .unwrap();
    let falsehood = session.bool_const(false).unwrap();
    session.assert(falsehood, None).unwrap();
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        CheckStatus::Unsat
    );
    let ResultKind::BitVectorUnsat(checked) = &session.current_result().unwrap().kind else {
        panic!("checked BV UNSAT")
    };
    assert_eq!(checked.evidence, crate::certify::UnsatEvidenceLevel::Lemma);
    assert!(checked.validate(&checked.snapshot).is_ok());
    let foreign = Session::new()
        .prepare_query(&[], CheckLimits::default())
        .unwrap();
    assert_eq!(
        checked.validate(&foreign),
        Err(ArtifactError::AnswerContextMismatch)
    );
}

#[test]
fn public_bit_vector_check_runs_elimination_and_checks_its_prefix() {
    let mut session = Session::try_with_config(SessionConfig {
        logic: Logic::QfBv,
        proof_mode: ProofMode::Disabled,
    })
    .unwrap();
    for text in [
        "(declare-const x (_ BitVec 1))",
        "(declare-const y (_ BitVec 1))",
        "(assert (= x y))",
    ] {
        execute(&mut session, form(text), CheckLimits::default()).unwrap();
    }
    census::start();
    let status = session.check(&[], CheckLimits::default()).unwrap();
    let counters = census::take();
    assert_eq!(status, CheckStatus::Sat);
    assert!(counters.bve_variables > 0);
    assert!(counters.bve_prefix_checked);
    assert!(!counters.bve_fallback);
}

fn eliminates(session: &mut Session) -> bool {
    census::start();
    let status = session.check(&[], CheckLimits::default()).unwrap();
    let counters = census::take();
    assert_eq!(status, CheckStatus::Sat);
    counters.bve_prefix_checked
}

#[test]
fn later_and_scoped_bit_vector_checks_skip_elimination() {
    let declare = |session: &mut Session| {
        for text in [
            "(declare-const x (_ BitVec 1))",
            "(declare-const y (_ BitVec 1))",
            "(assert (= x y))",
        ] {
            execute(session, form(text), CheckLimits::default()).unwrap();
        }
    };
    let config = || SessionConfig {
        logic: Logic::QfBv,
        proof_mode: ProofMode::Disabled,
    };
    let mut repeated = Session::try_with_config(config()).unwrap();
    declare(&mut repeated);
    assert!(eliminates(&mut repeated));
    assert!(!eliminates(&mut repeated));
    repeated.reset_with_config(config()).unwrap();
    declare(&mut repeated);
    assert!(eliminates(&mut repeated));
    let mut scoped = Session::try_with_config(config()).unwrap();
    scoped.push(1).unwrap();
    declare(&mut scoped);
    assert!(!eliminates(&mut scoped));
}

#[test]
fn an_unsat_problem_unbound_to_the_query_is_rejected_and_a_bound_one_is_unsat() {
    let mut session = session();
    let zero = elaborate(&mut session, form("(= x #x0)")).unwrap().term;
    session.assert(zero, None).unwrap();
    FAULT.set(Fault::UnboundProblem);
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        CheckStatus::Unknown(UnknownReason::CertificateRejected)
    );
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        CheckStatus::Unsat
    );
}

/// An eliminating check parks its remains in the session; the next check frees them before it
/// starts, and an incremental check, which skips elimination, parks nothing.
#[test]
fn eliminating_checks_park_their_remains_until_the_next_check() {
    let mut session = Session::try_with_config(SessionConfig {
        logic: Logic::QfBv,
        proof_mode: ProofMode::Disabled,
    })
    .unwrap();
    for text in [
        "(declare-const x (_ BitVec 1))",
        "(declare-const y (_ BitVec 1))",
        "(assert (= x y))",
    ] {
        execute(&mut session, form(text), CheckLimits::default()).unwrap();
    }
    assert!(!session.parked_remains());
    assert!(eliminates(&mut session));
    assert!(session.parked_remains());
    for _ in 0..3 {
        assert!(!eliminates(&mut session));
        assert!(!session.parked_remains());
    }
}

/// A query past the local-search floor that the search solves publishes its certified model.
#[test]
fn local_search_publishes_a_certified_model_for_a_large_sum() {
    let mut session = Session::try_with_config(SessionConfig {
        logic: Logic::QfBv,
        proof_mode: ProofMode::Disabled,
    })
    .unwrap();
    let mut sum = String::from("#x0001");
    for index in 0..600 {
        execute(
            &mut session,
            form(&format!("(declare-const v{index} (_ BitVec 16))")),
            CheckLimits::default(),
        )
        .unwrap();
        sum = format!("(bvadd (bvmul #x0003 v{index}) {sum})");
    }
    execute(
        &mut session,
        form(&format!("(assert (= {sum} #xbeef))")),
        CheckLimits::default(),
    )
    .unwrap();
    census::start();
    let status = session.check(&[], CheckLimits::default()).unwrap();
    let counters = census::take();
    assert_eq!(status, CheckStatus::Sat);
    assert!(counters.local_search_model);
    let model = session.current_model_handle().unwrap();
    let mut total = 1u32;
    for index in 0..600 {
        let term = elaborate(&mut session, form(&format!("v{index}")))
            .unwrap()
            .term;
        let value = session.get_value(model, term).unwrap();
        let text = session.serialize_value(model, value).unwrap();
        let bits = u32::from_str_radix(&text[2..], 2).unwrap();
        total = total.wrapping_add(3u32.wrapping_mul(bits));
    }
    assert_eq!(total & 0xffff, 0xbeef);
}
