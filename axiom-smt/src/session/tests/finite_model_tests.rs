use super::*;
use crate::command::{CommandOutcomeKind, CommandRequest};

fn script(
    session: &mut Session,
    text: &str,
) -> Result<Option<PreparedCheck>, crate::command::CommandError> {
    let mut reader = SExprReader::new("finite-model.smt2");
    reader.feed(text.as_bytes()).unwrap();
    reader.finish();
    let mut check = None;
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        let outcome = execute(session, form, CheckLimits::default())?;
        match outcome.kind {
            CommandOutcomeKind::Request(CommandRequest::Check(prepared)) => check = Some(prepared),
            CommandOutcomeKind::Request(CommandRequest::SetLogic(logic)) => {
                session.set_logic(logic).unwrap()
            }
            _ => {}
        }
    }
    Ok(check)
}

fn decide(text: &str) -> (Session, CheckStatus) {
    let mut session = Session::new();
    let prepared = script(&mut session, text).unwrap().unwrap();
    let status = session.check_prepared(prepared).unwrap();
    (session, status)
}

#[test]
fn coupled_cardinalities_decide_late_mixed_domains() {
    let mut text =
        String::from("(set-logic UF)(declare-sort B 0)(declare-sort A 0)(declare-fun a () A)");
    for i in 0..20 {
        text.push_str(&format!("(declare-sort C{i} 0)"));
    }
    text.push_str(
        "(assert (forall ((x A)) (= x a)))
         (assert (exists ((x B)(y B)) (not (= x y))))(check-sat)",
    );
    let (session, status) = decide(&text);
    #[cfg(feature = "certify")]
    {
        assert_eq!(status, CheckStatus::Sat);
        let printed = session
            .serialize_model(session.current_model_handle().unwrap())
            .unwrap();
        assert!(printed.contains("cardinality of |A| is 1"), "{printed}");
        assert!(printed.contains("cardinality of |B| is 2"), "{printed}");
        for i in 0..20 {
            assert!(
                printed.contains(&format!("cardinality of |C{i}| is")),
                "{printed}"
            );
        }
    }
    #[cfg(not(feature = "certify"))]
    {
        assert!(matches!(status, CheckStatus::Unknown(_)));
        assert!(session.current_model_handle().is_none());
    }
}

#[test]
fn ground_applications_seed_a_mixed_finite_model() {
    let signature = ["A"; 17].join(" ");
    let (session, status) = decide(&format!(
        "(set-logic UF)(declare-sort A 0)(declare-sort B 0)
         (declare-fun a () A)(declare-fun p (A) B)(declare-fun q (A) B)
         (declare-fun r (B) Bool)(declare-fun f ({signature}) A)
         (assert (r (p a)))(assert (not (r (q a))))
         (assert (forall ((x A)) (= x a)))(check-sat)"
    ));
    #[cfg(feature = "certify")]
    {
        assert_eq!(status, CheckStatus::Sat);
        let printed = session
            .serialize_model(session.current_model_handle().unwrap())
            .unwrap();
        assert!(printed.contains("cardinality of |A| is 1"), "{printed}");
        assert!(printed.contains("cardinality of |B| is 2"), "{printed}");
    }
    #[cfg(not(feature = "certify"))]
    {
        assert!(matches!(status, CheckStatus::Unknown(_)));
        assert!(session.current_model_handle().is_none());
    }
}

#[test]
fn mixed_finite_seed_precedes_an_oversized_uniform_table() {
    // The uniform two-element table exceeds the producer's cell allowance.
    let signature = ["A"; 17].join(" ");
    for (fact, cardinality) in [("(distinct b c d)", 3), ("(not (= b c))", 2)] {
        let (session, status) = decide(&format!(
            "(set-logic UF)(declare-sort A 0)(declare-sort B 0)
             (declare-fun a () A)(declare-fun b () B)(declare-fun c () B)(declare-fun d () B)
             (declare-fun f ({signature}) A)
             (assert (and {fact} (forall ((x A)) (= x a))))(check-sat)"
        ));
        #[cfg(feature = "certify")]
        {
            assert_eq!(status, CheckStatus::Sat);
            let printed = session
                .serialize_model(session.current_model_handle().unwrap())
                .unwrap();
            assert!(printed.contains("cardinality of |A| is 1"), "{printed}");
            assert!(
                printed.contains(&format!("cardinality of |B| is {cardinality}")),
                "{printed}"
            );
        }
        #[cfg(not(feature = "certify"))]
        {
            let _ = cardinality;
            assert!(matches!(status, CheckStatus::Unknown(_)));
            assert!(session.current_model_handle().is_none());
        }
    }
}

#[cfg(feature = "certify")]
#[test]
fn finite_model_sat_has_every_binder_only_universe() {
    let (session, status) = decide(
        "(set-logic UF)(declare-sort S 0)(declare-sort T 0)
        (assert (forall ((x S) (y T)) (= x x)))(check-sat)",
    );
    assert_eq!(status, CheckStatus::Sat);
    let model = session.current_model().unwrap();
    assert!(model.is_quantified_finite());
    assert_eq!(model.domains().len(), 3);
    assert!(model
        .domains()
        .iter()
        .all(|domain| !domain.values().is_empty()));
    let printed = session
        .serialize_model(session.current_model_handle().unwrap())
        .unwrap();
    assert!(printed.contains("cardinality of |S| is 1"), "{printed}");
    assert!(printed.contains("cardinality of |T| is 1"), "{printed}");
    assert_eq!(printed.matches("representatives:").count(), 3);
    let quantified = session.scopes[0].assertions[0].term;
    assert!(matches!(
        session.get_value(session.current_model_handle().unwrap(), quantified),
        Err(ModelAccessError::Input(SessionError::UnsupportedModelQuery))
    ));
}

#[cfg(feature = "certify")]
#[test]
fn finite_model_enlarges_domains_and_checks_boolean_binders() {
    let (session, status) = decide(
        "(set-logic UF)(declare-sort S 0)
        (declare-fun a () S)(declare-fun b () S)(assert (distinct a b))
        (assert (forall ((x S)) (or (= x a) (= x b))))
        (assert (forall ((p Bool)) (or p (not p))))(check-sat)",
    );
    assert_eq!(status, CheckStatus::Sat);
    assert!(session
        .current_model()
        .unwrap()
        .domains()
        .iter()
        .any(|domain| domain.values().len() == 2));
    let (_, status) = decide("(set-logic UF)(assert (forall ((p Bool)) p))(check-sat)");
    assert_ne!(status, CheckStatus::Sat);
}

#[cfg(feature = "certify")]
#[test]
fn finite_model_never_promotes_a_partial_or_inconsistent_model() {
    for text in [
        "(set-logic UF)(declare-sort S 0)(declare-fun a () S)(declare-fun b () S)
         (assert (distinct a b))(assert (forall ((x S)) (= x a)))(check-sat)",
        "(set-logic UF)(declare-sort S 0)(declare-fun a () S)(declare-fun f (S) S)
         (assert (forall ((x S)) (not (= (f x) x))))
         (assert (forall ((x S)(y S)) (= x y)))(check-sat)",
        "(set-logic UF)(declare-sort S 0)(assert (forall ((x S)) false))(check-sat)",
    ] {
        assert_ne!(decide(text).1, CheckStatus::Sat, "{text}");
    }
}

#[cfg(feature = "certify")]
#[test]
fn finite_model_source_provenance_excludes_erased_sessions() {
    let mut session = Session::try_with_config(SessionConfig {
        logic: Logic::Uf,
        ..SessionConfig::default()
    })
    .unwrap();
    let check = script(
        &mut session,
        "(declare-sort S 0)(assert (forall ((x S)) (= x x)))(check-sat)",
    )
    .unwrap()
    .unwrap();
    assert!(matches!(
        session.check_prepared(check).unwrap(),
        CheckStatus::Unknown(_)
    ));
    assert!(session.current_model_handle().is_none());
}

#[cfg(feature = "certify")]
#[test]
fn finite_model_expansion_respects_definition_and_let_shadowing() {
    for body in [
        "(define-fun p ((x S)) Bool (exists ((y S)) (not (= x y))))
         (assert (forall ((x S)(y S)) (= x y)))(assert (forall ((y S)) (p y)))",
        "(assert (forall ((x S)) (let ((x false)) x)))",
        "(assert (forall ((x S)) (let ((y x)) (exists ((x S)) (not (= x y))))))
         (assert (forall ((x S)(y S)) (= x y)))",
    ] {
        let text = format!("(set-logic UF)(declare-sort S 0){body}(check-sat)");
        assert_ne!(decide(&text).1, CheckStatus::Sat, "{body}");
    }
    let (_, status) = decide(
        "(set-logic UF)(declare-sort S 0)
        (define-fun p ((x S)) Bool (forall ((y S)) (= x y)))
        (assert (forall ((y S)) (p y)))(check-sat)",
    );
    assert_eq!(status, CheckStatus::Sat);
}

#[test]
fn finite_model_refuses_recursive_definitions() {
    let mut session = Session::new();
    assert!(script(
        &mut session,
        "(set-logic UF)(define-fun-rec f ((p Bool)) Bool (f p))"
    )
    .is_err());
}

#[test]
fn finite_model_refuses_named_quantifier_bodies() {
    let mut session = Session::new();
    assert!(script(
        &mut session,
        "(set-logic UF)(assert (forall ((p Bool)) (! (or p (not p)) :named n)))(check-sat)",
    )
    .is_err());
}

#[test]
fn finite_model_refuses_cardinality_extensions() {
    let mut session = Session::new();
    assert!(script(
        &mut session,
        "(set-logic UF)(declare-sort S 0)(assert (fmf.card S 2))"
    )
    .is_err());
}

#[test]
fn finite_model_refuses_interpreted_binder_sorts() {
    for sort in ["Int", "Real", "(_ BitVec 2)"] {
        let mut session = Session::new();
        let text = format!("(set-logic UF)(assert (forall ((x {sort})) (= x x)))(check-sat)");
        assert!(script(&mut session, &text).is_err(), "{sort}");
    }
}

#[cfg(not(feature = "certify"))]
#[test]
fn default_quantified_uf_stays_unknown() {
    let (session, status) =
        decide("(set-logic UF)(declare-sort S 0)(assert (forall ((x S)) (= x x)))(check-sat)");
    assert!(matches!(status, CheckStatus::Unknown(_)));
    assert!(session.current_model_handle().is_none());
}

#[cfg(feature = "certify")]
#[test]
fn finite_model_push_pop_invalidates_the_receipt() {
    let (mut session, status) =
        decide("(set-logic UF)(declare-sort S 0)(assert (forall ((x S)) (= x x)))(check-sat)");
    assert_eq!(status, CheckStatus::Sat);
    let handle = session.current_model_handle().unwrap();
    session.push(1).unwrap();
    assert!(session.current_model_handle().is_none());
    assert!(session.model_for_handle(handle).is_err());
    let no = session.bool_const(false).unwrap();
    session.assert(no, None).unwrap();
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        CheckStatus::Unsat
    );
    session.pop(1).unwrap();
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        CheckStatus::Sat
    );
    assert!(session.model_for_handle(handle).is_err());
}

#[cfg(feature = "certify")]
#[test]
fn finite_model_assumptions_are_checked_and_new_checks_invalidate() {
    let (mut session, status) = decide(
        "(set-logic UF)(declare-sort S 0)(declare-fun p () Bool)
        (assert (forall ((x S)) p))(check-sat)",
    );
    assert_eq!(status, CheckStatus::Sat);
    let old = session.current_model_handle().unwrap();
    let prepared = script(&mut session, "(check-sat-assuming ((not p)))")
        .unwrap()
        .unwrap();
    assert_ne!(session.check_prepared(prepared).unwrap(), CheckStatus::Sat);
    assert!(session.model_for_handle(old).is_err());
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        CheckStatus::Sat
    );
}

#[cfg(feature = "certify")]
#[test]
fn finite_model_stop_before_publication_withholds_the_model() {
    for memory in [false, true] {
        let mut session = Session::new();
        let prepared = script(
            &mut session,
            "(set-logic UF)(declare-sort S 0)
            (assert (forall ((x S)) (= x x)))(check-sat)",
        )
        .unwrap()
        .unwrap();
        let status = session
            .finalize_prepared_check_with_hook(
                prepared,
                #[cfg(feature = "proofs")]
                finalizer_limits(),
                |control| {
                    let kind = if memory {
                        crate::check_control::ResourceKind::Memory
                    } else {
                        crate::check_control::ResourceKind::Steps
                    };
                    let _ = control.exhaust(kind);
                },
            )
            .unwrap();
        assert!(matches!(
            status,
            CheckStatus::Unknown(UnknownReason::Stopped(_))
        ));
        assert!(session.current_model_handle().is_none());
    }
}

#[cfg(feature = "certify")]
#[test]
fn finite_model_does_not_publish_an_infinite_only_model() {
    let (_, status) = decide(
        "(set-logic UF)(declare-sort U 0)(declare-fun f (U) U)(declare-fun a () U)
         (assert (forall ((x U)) (not (= (f x) a))))
         (assert (forall ((x U)(y U)) (=> (= (f x) (f y)) (= x y))))(check-sat)",
    );
    assert_ne!(status, CheckStatus::Sat);
}

#[cfg(feature = "certify")]
fn finite_receipt(
    snapshot: &QuerySnapshot,
    control: &CheckControl,
) -> crate::certify::quantified_eval::handoff::CertifiedFiniteCandidate {
    use crate::certify::quantified_eval::{finite, handoff};
    crate::engine::quantified::finite_model::find_model(snapshot, control, |candidate| {
        match handoff::certify_finite(
            snapshot,
            candidate,
            control,
            finite::EvaluationBudget::default(),
        ) {
            Ok(handoff::FiniteCertification::Certified(receipt)) => Ok(Some(receipt)),
            _ => panic!("finite fixture must certify"),
        }
    })
    .unwrap()
    .unwrap()
}

#[cfg(feature = "certify")]
#[test]
fn finite_model_materialization_uses_live_parent_after_child_work_is_spent() {
    let mut session = Session::new();
    let prepared = script(
        &mut session,
        "(set-logic UF)(declare-sort S 0)(assert (forall ((x S)) (= x x)))(check-sat)",
    )
    .unwrap()
    .unwrap();
    let tag = prepared.admission.result_tag();
    let (snapshot, control) = prepared.into_ready().unwrap();
    let child = control.within_work(100_000);
    let receipt = finite_receipt(&snapshot, &child);
    child.account_work(100_000);
    assert!(child.poll().is_err());
    assert!(control.poll().is_ok());
    let proposal = Session::propose_finite_model(snapshot, receipt, &control);
    let status = session
        .finalize_decision(
            tag,
            Some(&control),
            CheckStats::default(),
            Instant::now(),
            proposal,
            |_| {},
        )
        .unwrap();
    assert_eq!(status, CheckStatus::Sat);
    assert!(session.current_model_handle().is_some());
}

#[cfg(feature = "certify")]
#[test]
fn finite_model_materialization_failure_publishes_unknown() {
    let mut session = Session::new();
    let prepared = script(
        &mut session,
        "(set-logic UF)(declare-sort S 0)(assert (forall ((x S)) (= x x)))(check-sat)",
    )
    .unwrap()
    .unwrap();
    let (snapshot, control) = prepared.into_ready().unwrap();
    let receipt = finite_receipt(&snapshot, &control);
    session.push(1).unwrap();
    let prepared = script(&mut session, "(check-sat)").unwrap().unwrap();
    let tag = prepared.admission.result_tag();
    let (snapshot, _) = prepared.into_ready().unwrap();
    let proposal = Session::propose_finite_model(snapshot, receipt, &control);
    assert!(matches!(proposal, Ok(FinalDecision::CertificateRejected)));
    let status = session
        .finalize_decision(
            tag,
            Some(&control),
            CheckStats::default(),
            Instant::now(),
            proposal,
            |_| {},
        )
        .unwrap();
    assert_eq!(
        status,
        CheckStatus::Unknown(UnknownReason::CertificateRejected)
    );
    assert!(session.current_model_handle().is_none());
}

#[cfg(feature = "certify")]
#[test]
fn finite_model_live_capture_checks_reject_generation_and_epoch_mismatches() {
    for generation in [true, false] {
        let mut session = Session::new();
        let prepared = script(
            &mut session,
            "(set-logic UF)(declare-sort S 0)(assert (forall ((x S)) (= x x)))(check-sat)",
        )
        .unwrap()
        .unwrap();
        let tag = prepared.admission.result_tag();
        let (snapshot, control) = prepared.into_ready().unwrap();
        let receipt = finite_receipt(&snapshot, &control);
        let proposal = Session::propose_finite_model(snapshot, receipt, &control);
        if generation {
            session.query_generation += 1;
        } else {
            session.mutation_epoch += 1;
        }
        let tag = ResultTag {
            generation: session.query_generation,
            mutation_epoch: session.mutation_epoch,
            ..tag
        };
        let status = session
            .finalize_decision(
                tag,
                Some(&control),
                CheckStats::default(),
                Instant::now(),
                proposal,
                |_| {},
            )
            .unwrap();
        assert_eq!(
            status,
            CheckStatus::Unknown(UnknownReason::CertificateRejected)
        );
        assert!(session.current_model_handle().is_none());
    }
}
