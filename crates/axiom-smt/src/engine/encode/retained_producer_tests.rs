pub(super) fn checked_retained_producer<'a>(
    snapshot: &'a QuerySnapshot,
    control: &'a CheckControl,
    dag: &'a Dag,
) -> Encoder<'a, CheckingCertificate<'a>> {
    checked_producer_with_retention::<()>(snapshot, control, dag)
}

fn checked_producer_with_retention<'a, R: CapturePolicy>(
    snapshot: &'a QuerySnapshot,
    control: &'a CheckControl,
    dag: &'a Dag,
) -> Encoder<'a, CheckingCertificate<'a, sat::certificate::NoLrat, R>> {
    let mut certificate = CheckingCertificate::<sat::certificate::NoLrat, R>::with_level(
        snapshot,
        UnsatEvidenceLevel::Lemma,
    );
    certificate.control = Some(control);
    let mut solver = Solver::new_with_certificate(TheoryHub::new_uf_only(), certificate);
    let transaction = solver.initialize_empty_retained_for_test(snapshot).unwrap();
    while solver.num_vars() < 17 {
        let var = solver.new_var();
        solver.freeze_var(var);
    }
    let view = solver
        .checked_selector_view(snapshot, &transaction)
        .unwrap();
    solver.certificate.bind_current_map(view).unwrap();
    Encoder::new_with_solver(snapshot, dag, solver)
        .unwrap_or_else(|certificate| panic!("{:?}", certificate.failure))
}

#[test]
fn retained_producer_dense_definitions_use_checked_raw_insertion() {
    for script in [
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert (or p q))(check-sat)",
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-fun f (Bool) Bool)(assert (f (and p q)))(check-sat)",
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (xor p q r))(check-sat)",
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (ite p q r))(check-sat)",
        "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const p Bool)(declare-fun f (Bool) U)(assert (= (ite p a b) (f (and p (not p)))))(check-sat)",
    ] {
        let (_session, snapshot, control) = prepared_script(script);
        let dag = Dag::build(&snapshot, &control).unwrap();
        let encoder = checked_retained_producer(&snapshot, &control, &dag);
        assert_eq!(encoder.true_lit.var(), Var(17));
        assert_eq!(encoder.solver.certificate.project_literal(encoder.true_lit.into()).unwrap().unwrap().variable, 0);
        let (answer, certificate) = solve_with_encoder(&snapshot, &control,
            &mut EngineStats::default(), encoder, &mut Instant::now());
        assert!(certificate.failure.is_none(), "{script}: {:?}", certificate.failure);
        assert!(certificate.ready_for_search(), "{script}: pending={} raw={}", certificate.pending.len(), certificate.raw_pending.is_some());
        let (answer, _) = certificate.finish_answer(answer);
        match answer {
            EngineAnswer::Sat(candidate) => { retained_driver_model(&snapshot, candidate); },
            _ => panic!("{script}: no checked SAT model"),
        }
    }
}

#[test]
fn retained_producer_assumptions_and_conflicts_drain_raw_receipts() {
    for script in [
        "(set-logic QF_UF)(declare-const p Bool)(assert p)(assert (not p))(assert p)(check-sat)",
        "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-fun f (U) U)(define-fun ab () Bool (= a b))(define-fun bc () Bool (= b c))(define-fun fac () Bool (= (f a) (f c)))(check-sat-assuming (ab bc (not fac)))",
        "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-fun f (U) U)(assert (= a b))(assert (distinct (f a) (f b)))(check-sat)",
    ] {
        let (_session, snapshot, control) = prepared_script(script);
        let dag = Dag::build(&snapshot, &control).unwrap();
        let encoder = checked_retained_producer(&snapshot, &control, &dag);
        let (answer, certificate) = solve_with_encoder(&snapshot, &control,
            &mut EngineStats::default(), encoder, &mut Instant::now());
        assert!(certificate.failure.is_none(), "{script}: {:?}", certificate.failure);
        assert!(certificate.ready_for_search(), "{script}: pending={} raw={}", certificate.pending.len(), certificate.raw_pending.is_some());
        let (answer, evidence) = certificate.finish_answer(answer);
        match answer {
            EngineAnswer::Unsat(_) => {},
            EngineAnswer::Rejected(error) => panic!("{script}: artifact {error:?}"),
            EngineAnswer::CertificateFailure(error) => panic!("{script}: certificate {error:?}"),
            EngineAnswer::Stopped(error) => panic!("{script}: stopped {error:?}"),
            EngineAnswer::Incomplete => panic!("{script}: incomplete"),
            EngineAnswer::Sat(_) => panic!("{script}: SAT"),
        }
        assert_eq!(evidence, Some(UnsatEvidenceLevel::Lemma));
    }
}

#[test]
fn retained_producer_checked_encoding_and_orbits_match_original_models() {
    let _recording = super::enable_history_recording();
    for &(name, body, expected) in cases::CASES.iter().chain(cases::SYMMETRY_CASES) {
        let script = format!("(set-logic QF_UF){body}(check-sat)");
        let (_session, snapshot, control) = prepared_script(&script);
        let dag = Dag::build(&snapshot, &control).unwrap();
        let encoder = checked_retained_producer(&snapshot, &control, &dag);
        let (answer, certificate) = solve_with_encoder(
            &snapshot,
            &control,
            &mut EngineStats::default(),
            encoder,
            &mut Instant::now(),
        );
        assert!(
            certificate.failure.is_none(),
            "{name}: {:?}",
            certificate.failure
        );
        assert_eq!(
            certificate.consumed().len(),
            certificate.raw_emissions().len(),
            "{name}"
        );
        for ((_, body), (raw, semantic)) in certificate
            .consumed()
            .iter()
            .zip(certificate.raw_emissions())
        {
            assert_eq!(sat_clause(body), *semantic, "{name}");
            assert_eq!(&raw[..semantic.len()], &**semantic, "{name}");
            for guard in &raw[semantic.len()..] {
                assert_eq!(certificate.project_literal(*guard), Ok(None), "{name}");
            }
        }
        assert!(
            certificate.ready_for_search(),
            "{name}: pending={} raw={}",
            certificate.pending.len(),
            certificate.raw_pending.is_some()
        );
        let (answer, evidence) = certificate.finish_answer(answer);
        match answer {
            EngineAnswer::Sat(candidate) => {
                assert_eq!(expected, "sat", "{name}");
                retained_driver_model(&snapshot, candidate);
            }
            EngineAnswer::Unsat(_) => {
                assert_eq!(expected, "unsat", "{name}");
                assert_eq!(evidence, Some(UnsatEvidenceLevel::Lemma), "{name}");
            }
            EngineAnswer::CertificateFailure(error) => panic!("{name}: {error:?}"),
            EngineAnswer::Rejected(error) => panic!("{name}: {error:?}"),
            _ => panic!("{name}: inconclusive"),
        }
    }
}

#[test]
fn retained_producer_real_euf_events_use_current_dense_aliases() {
    let _recording = super::enable_history_recording();
    use crate::certify::TransientSite;
    for (body, expected_sites) in [
        ("(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-fun f (U) U)(declare-fun g (U) U)(define-fun ab () Bool (= a b))(define-fun bc () Bool (= b c))(assert (not (and (= (f a) (f c)) (= (g a) (g c)))))(check-sat-assuming (ab bc))", vec![TransientSite::CachedExplanation]),
        ("(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-fun f (U) U)(declare-const r Bool)(declare-fun h (Bool) U)(declare-const d U)(assert (= (h r) d))(define-fun ab () Bool (= a b))(define-fun bc () Bool (= b c))(assert (or (not (= (f a) (f c))) r))(check-sat-assuming (ab bc (not r)))", vec![TransientSite::UncachedExplanation]),
        ("(declare-sort U 0)(declare-fun f (Bool) U)(declare-const p Bool)(assert (distinct (f true) (f false) (f p)))(check-sat)", vec![TransientSite::RequestConflict, TransientSite::TheoryConflict]),
        ("(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-fun f (U) U)(define-fun ab () Bool (= a b))(define-fun bc () Bool (= b c))(define-fun fac () Bool (= (f a) (f c)))(check-sat-assuming (ab bc (not fac)))", vec![TransientSite::AssumptionAnalysis]),
    ] {
        let (_session, snapshot, control) = prepared_script(&format!("(set-logic QF_UF){body}"));
        let dag = Dag::build(&snapshot, &control).unwrap();
        let mut encoder = checked_retained_producer(&snapshot, &control, &dag);
        let requests = encoder.solver.theory_mut().observe_bound_certificate_requests();
        let (answer, certificate) = solve_with_encoder(&snapshot, &control,
            &mut EngineStats::default(), encoder, &mut Instant::now());
        assert!(certificate.failure.is_none(), "{:?}", certificate.failure);
        for site in expected_sites {
            assert!(
                certificate.transient_sites().contains(&site),
                "missing {site:?}: {:?}",
                certificate.transient_sites()
            );
            assert!(
                certificate.transient_theory_payloads().iter().any(|(observed, _)| *observed == site),
                "no EUF payload at {site:?}"
            );
        }
        retained_bound_witness_tests::assert_exact_bound_events(&certificate, &requests.lock().unwrap());
        let (answer, evidence) = certificate.finish_answer(answer);
        assert!(matches!(answer, EngineAnswer::Unsat(_)));
        assert_eq!(evidence, Some(UnsatEvidenceLevel::Lemma));
    }
}

#[test]
fn retained_theory_conflict_keeps_its_second_check_when_selector_guards_are_added() {
    let _recording = super::enable_history_recording();
    use crate::certify::TransientSite;
    let (_session, snapshot, control) = prepared_script("(set-logic QF_UF)(declare-sort U 0)(declare-fun f (Bool) U)(declare-const p Bool)(assert (distinct (f true) (f false) (f p)))(check-sat)");
    let dag = Dag::build(&snapshot, &control).unwrap();
    let encoder = checked_retained_producer(&snapshot, &control, &dag);
    let selectors: Vec<u32> = encoder
        .solver
        .certificate
        .activation_prefix()
        .iter()
        .map(|lit| lit.var().0)
        .collect();
    assert!(!selectors.is_empty(), "the retained check has selectors");
    sat::observe::take_repeated_checks_for_test();
    let (answer, certificate) = solve_with_encoder(
        &snapshot,
        &control,
        &mut EngineStats::default(),
        encoder,
        &mut Instant::now(),
    );
    let repeats = sat::observe::take_repeated_checks_for_test();
    assert!(certificate.failure.is_none(), "{:?}", certificate.failure);
    let raw = certificate.transient_raw();
    let mut second_checks = 0;
    for (index, (site, clause, _)) in raw.iter().enumerate() {
        if *site != TransientSite::TheoryConflict {
            continue;
        }
        let (_, produced, _) = raw[..index]
            .iter()
            .rev()
            .find(|(site, ..)| {
                matches!(
                    site,
                    TransientSite::RequestConflict | TransientSite::FalsePropagation
                )
            })
            .expect("the conflict's producer submitted it first");
        // The second check holds the producer's literals, each once, and the appended guards.
        let mut added = clause.clone();
        for lit in produced {
            let at = added
                .iter()
                .position(|other| other == lit)
                .unwrap_or_else(|| panic!("{lit:?} of {produced:?} is missing from {clause:?}"));
            added.swap_remove(at);
        }
        assert!(!added.is_empty(), "an unchanged conflict was checked again");
        assert!(
            added.iter().all(|lit| selectors.contains(&lit.variable)),
            "{added:?} are not selector guards"
        );
        second_checks += 1;
    }
    assert!(second_checks > 0, "no conflict kept its second check: {raw:?}");
    assert!(repeats.kept >= second_checks, "{repeats:?}");
    let (answer, _) = certificate.finish_answer(answer);
    assert!(matches!(answer, EngineAnswer::Unsat(_)));
}

fn retained_producer_answer_status<F>(snapshot: &QuerySnapshot, answer: EngineAnswer<F>) -> bool {
    match answer {
        EngineAnswer::Sat(candidate) => {
            retained_driver_model(snapshot, candidate);
            true
        }
        EngineAnswer::Unsat(artifacts) => {
            artifacts.validate_for(snapshot).unwrap();
            false
        }
        _ => panic!("producer comparison returned no conclusive answer"),
    }
}

#[test]
fn retained_producer_initial_driver_matches_disabled_and_fresh_checks() {
    for script in [
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert (or p q))(check-sat)",
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert (or p q))(check-sat-assuming ((not p) (not p) (not q)))",
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert (or p q))(check-sat-assuming (q (not p) q))",
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert (or p q))(push 1)(assert (not q))(pop 1)(check-sat-assuming (p))",
        "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-fun f (U) U)(assert (= a b))(assert (distinct (f a) (f b)))(check-sat)",
    ] {
        let (_session, snapshot, control) = prepared_script(script);
        let dag = Dag::build(&snapshot, &control).unwrap();
        let encoder = checked_retained_producer(&snapshot, &control, &dag);
        let (answer, certificate) = solve_with_encoder(
            &snapshot, &control, &mut EngineStats::default(), encoder, &mut Instant::now(),
        );
        assert!(certificate.failure.is_none(), "{script}: {:?}", certificate.failure);
        assert!(certificate.ready_for_search(), "{script}");
        let (answer, evidence) = certificate.finish_answer(answer);
        let checked = retained_producer_answer_status(&snapshot, answer);
        if !checked { assert_eq!(evidence, Some(UnsatEvidenceLevel::Lemma)); }
        let disabled = solve_retained(
            &snapshot, &control, &mut EngineStats::default(), RetainedEngine::new(DisabledCertificateSink),
        );
        assert!(disabled.preparation_error.is_none(), "{script}: {:?}", disabled.preparation_error);
        assert_eq!(checked, retained_producer_answer_status(&snapshot, disabled.answer), "{script}");
        let (fresh, _) = solve_checked(&snapshot, &control, &mut EngineStats::default());
        assert_eq!(checked, retained_producer_answer_status(&snapshot, fresh), "{script}");
    }
}

#[test]
fn retained_producer_raw_gate_veto_precedes_sat_mutation() {
    use crate::certify::{CertificateError, TransientCertificateFailure};
    for missing in [false, true] {
        let (_session, snapshot, control) =
            prepared_script("(set-logic QF_UF)(declare-const p Bool)(assert p)(check-sat)");
        let dag = Dag::build(&snapshot, &control).unwrap();
        let mut encoder = checked_retained_producer(&snapshot, &control, &dag);
        encoder.encode(&control).unwrap();
        let lit = encoder.lit(dag.assertions[0]);
        let artifact = encoder.assertion_artifacts[0];
        if !missing {
            let metadata = encoder.solver.artifact_metadata(artifact).unwrap();
            let mut clause = vec![lit];
            assert!(encoder.solver.certificate.original_root(
                &snapshot,
                InputOccurrence::Assertion(snapshot.assertions()[0].id),
                snapshot.assertions()[0].term,
                &mut clause,
                &metadata,
            ));
            assert_eq!(clause, [lit]);
            assert!(encoder.solver.certificate.before_clause(
                &clause,
                ClauseSource::OriginalAssertion,
                artifact,
            ));
        }
        let before = encoder.solver.consumers_for_test();
        let result = CheckingCertificate::insert_emission(
            &mut encoder.engine.solver,
            &snapshot,
            &[if missing { lit } else { !lit }],
            artifact,
            true,
        );
        let expected = if missing {
            TransientCertificateFailure::MISSING_PAYLOAD
        } else {
            TransientCertificateFailure::rejected(CertificateError::InvalidDefinition)
        };
        assert!(
            matches!(result, Err(sat::certificate::ConsumptionError::Certificate(error)) if error == expected)
        );
        assert_eq!(encoder.solver.consumers_for_test(), before);
        assert!(encoder.solver.certificate.failed());
        let (answer, evidence) = encoder
            .solver
            .certificate
            .finish_answer(EngineAnswer::Incomplete);
        assert!(matches!(answer, EngineAnswer::CertificateFailure(error) if error == expected));
        assert_eq!(evidence, None);
    }
}

#[test]
fn retained_producer_raw_gate_preserves_artifact_failure() {
    let (_session, snapshot, control) =
        prepared_script("(set-logic QF_UF)(declare-const p Bool)(assert p)(check-sat)");
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = checked_retained_producer(&snapshot, &control, &dag);
    encoder.encode(&control).unwrap();
    let lit = encoder.lit(dag.assertions[0]);
    let artifact = encoder.assertion_artifacts[0];
    let metadata = encoder.solver.artifact_metadata(artifact).unwrap();
    let mut clause = vec![lit];
    assert!(encoder.solver.certificate.original_root(
        &snapshot,
        InputOccurrence::Assertion(snapshot.assertions()[0].id),
        snapshot.assertions()[0].term,
        &mut clause,
        &metadata,
    ));
    let (other, transaction, _) = retained_bridge_fixture(&snapshot, &control);
    encoder.solver.certificate.current_map = Some(certificate_map::CurrentCertificateMap::new(
        other
            .checked_selector_view(&snapshot, &transaction)
            .unwrap(),
    ));
    let before = encoder.solver.consumers_for_test();
    encoder.add_clause_slice(&clause, ClauseSource::OriginalAssertion, artifact);
    assert_eq!(encoder.solver.consumers_for_test(), before);
    let (answer, certificate) = encoder.abort_answer(EngineAnswer::Incomplete, &control);
    let (answer, evidence) = certificate.finish_answer(answer);
    assert!(matches!(
        answer,
        EngineAnswer::Rejected(super::super::artifact::ArtifactError::InvalidRetainedContext)
    ));
    assert_eq!(evidence, None);
}

#[test]
fn retained_producer_selector_roles_and_lineage_reject_before_consumption() {
    for corruption in 0..9 {
        let (_session, snapshot, control) =
            prepared_script("(set-logic QF_UF)(declare-const p Bool)(assert p)(check-sat)");
        let dag = Dag::build(&snapshot, &control).unwrap();
        let mut encoder = checked_retained_producer(&snapshot, &control, &dag);
        encoder.encode(&control).unwrap();
        let lit = encoder.lit(dag.assertions[0]);
        let artifact = encoder.assertion_artifacts[0];
        encoder.solver.certificate.raw_pending = Some(vec![lit]);
        let pending = encoder.solver.certificate.raw_pending.clone();
        let before = encoder.solver.consumers_for_test();
        encoder.solver.corrupt_retained_binding_for_test(corruption);
        let expected = match corruption {
            0 | 4 | 6 | 7 => super::super::artifact::ArtifactError::InvalidRetainedContext,
            _ => super::super::artifact::ArtifactError::InvalidPhysicalGuard,
        };
        let result = CheckingCertificate::insert_emission(
            &mut encoder.engine.solver,
            &snapshot,
            &[lit],
            artifact,
            true,
        );
        assert!(
            matches!(result, Err(sat::certificate::ConsumptionError::Artifact(error)) if error == expected),
            "selector role/lineage {corruption}: {result:?}"
        );
        assert_eq!(encoder.solver.consumers_for_test(), before);
        assert_eq!(encoder.solver.certificate.raw_pending, pending);
    }
}

#[test]
fn retained_producer_initial_guard_matrix_rejects_exactly_before_receipt() {
    use super::super::artifact::ArtifactError;
    for mutation in 0..16 {
        let (_session, snapshot, control) = prepared_script(
            "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(push 1)(assert p)(assert q)(check-sat)",
        );
        let dag = Dag::build(&snapshot, &control).unwrap();
        let mut encoder = checked_retained_producer(&snapshot, &control, &dag);
        encoder.encode(&control).unwrap();
        let semantic = [
            encoder.lit(dag.assertions[0]),
            encoder.lit(dag.assertions[1]),
            encoder.lit(dag.assertions[0]),
        ];
        let transaction = encoder
            .solver
            .certificate
            .current_map
            .as_ref()
            .unwrap()
            .transaction()
            .clone();
        let guards = encoder
            .solver
            .artifact_metadata(encoder.assumption_artifact)
            .unwrap()
            .guards()
            .to_vec();
        assert_eq!(guards.len(), 3);
        let mut raw = semantic.to_vec();
        raw.extend_from_slice(&guards);
        let mut artifact = encoder.assumption_artifact;
        match mutation {
            0..=2 => {
                raw.remove(semantic.len() + mutation);
            }
            3..=5 => {
                raw[semantic.len() + mutation - 3] = !guards[mutation - 3];
            }
            6..=8 => {
                raw.push(guards[mutation - 6]);
            }
            9 => {
                raw.push(Var(encoder.solver.num_vars()).neg());
            }
            10 => {
                raw.push(Var(encoder.solver.num_vars()).pos());
            }
            11 => {
                artifact = encoder.local_artifact;
            }
            12..=14 => {
                artifact = encoder.assertion_artifacts[0];
                raw.truncate(semantic.len());
                let scoped = encoder
                    .solver
                    .artifact_metadata(artifact)
                    .unwrap()
                    .guards()
                    .to_vec();
                raw.extend_from_slice(&scoped);
                let extra = guards
                    .iter()
                    .copied()
                    .find(|guard| !scoped.contains(guard))
                    .unwrap();
                raw.push(if mutation == 13 { !extra } else { extra });
                if mutation == 14 {
                    raw.push(extra);
                }
            }
            15 => {
                raw.truncate(semantic.len());
            }
            _ => unreachable!(),
        }
        encoder.solver.certificate.raw_pending = Some(semantic.to_vec());
        let pending = encoder.solver.certificate.raw_pending.clone();
        let before = encoder.solver.consumers_for_test();
        let result =
            encoder
                .solver
                .bind_checked_raw_emission(&snapshot, &transaction, &raw, artifact);
        assert!(
            matches!(result, Err(ArtifactError::InvalidPhysicalGuard)),
            "guard mutation {mutation}"
        );
        assert_eq!(
            encoder.solver.certificate.raw_pending, pending,
            "guard mutation {mutation}"
        );
        assert_eq!(
            encoder.solver.consumers_for_test(),
            before,
            "guard mutation {mutation}"
        );
    }
}

#[test]
fn retained_producer_initial_semantic_matrix_rejects_exactly_before_receipt() {
    use crate::certify::{CertificateError, TransientCertificateFailure};
    for mutation in 0..8 {
        let (_session, snapshot, control) = prepared_script(
            "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert p)(assert q)(check-sat)",
        );
        let dag = Dag::build(&snapshot, &control).unwrap();
        let mut encoder = checked_retained_producer(&snapshot, &control, &dag);
        encoder.encode(&control).unwrap();
        let p = encoder.lit(dag.assertions[0]);
        let q = encoder.lit(dag.assertions[1]);
        let semantic = [p, q, p];
        let mut changed = semantic.to_vec();
        match mutation {
            0 => {
                changed.remove(0);
            }
            1 => {
                changed.remove(1);
            }
            2 => {
                changed.pop();
            }
            3 => {
                changed.push(q);
            }
            4 => {
                changed[0] = !p;
            }
            5 => {
                changed[1] = !q;
            }
            6 => {
                changed.swap(0, 1);
            }
            7 => {
                changed.push(p);
            }
            _ => unreachable!(),
        }
        encoder.solver.certificate.raw_pending = Some(semantic.to_vec());
        let pending = encoder.solver.certificate.raw_pending.clone();
        let before = encoder.solver.consumers_for_test();
        let result = CheckingCertificate::insert_emission(
            &mut encoder.engine.solver,
            &snapshot,
            &changed,
            encoder.assumption_artifact,
            true,
        );
        let expected = TransientCertificateFailure::rejected(CertificateError::InvalidDefinition);
        assert!(
            matches!(result, Err(sat::certificate::ConsumptionError::Certificate(error)) if error == expected),
            "semantic mutation {mutation}: {result:?}"
        );
        assert_eq!(
            encoder.solver.certificate.raw_pending, pending,
            "semantic mutation {mutation}"
        );
        assert_eq!(
            encoder.solver.consumers_for_test(),
            before,
            "semantic mutation {mutation}"
        );
    }
}

#[test]
fn retained_producer_initial_ancestry_rejects_exactly_before_receipt() {
    let (_session, snapshot, control) =
        prepared_script("(set-logic QF_UF)(declare-const p Bool)(assert p)(check-sat)");
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = checked_retained_producer(&snapshot, &control, &dag);
    encoder.encode(&control).unwrap();
    let semantic = [encoder.lit(dag.assertions[0])];
    let artifact = encoder.assertion_artifacts[0];
    let transaction = encoder
        .solver
        .certificate
        .current_map
        .as_ref()
        .unwrap()
        .transaction()
        .clone();
    let mut raw = semantic.to_vec();
    raw.extend_from_slice(encoder.solver.artifact_metadata(artifact).unwrap().guards());
    let emission = encoder
        .solver
        .bind_checked_raw_emission(&snapshot, &transaction, &raw, artifact)
        .unwrap();
    let replacement = encoder.local_artifact;
    encoder
        .solver
        .replace_retained_leaf_ancestry_for_test(artifact, replacement);
    encoder.solver.certificate.raw_pending = Some(semantic.to_vec());
    let pending = encoder.solver.certificate.raw_pending.clone();
    let before = encoder.solver.consumers_for_test();
    let result = encoder
        .solver
        .add_checked_raw_emission(&snapshot, &transaction, emission);
    assert!(
        matches!(
            result,
            Err(sat::certificate::ConsumptionError::Artifact(
                super::super::artifact::ArtifactError::InvalidRetainedContext
            ))
        ),
        "{result:?}"
    );
    assert_eq!(encoder.solver.certificate.raw_pending, pending);
    assert_eq!(encoder.solver.consumers_for_test(), before);
}

#[test]
fn retained_producer_initial_occurrence_authority_matrix_preserves_receipts() {
    use super::super::artifact::ArtifactError;
    use super::super::retained::{RetainedAbort, RetainedPreparationError};
    use sat::retained::CheckedOccurrenceError;
    for mutation in 0..4 {
        let (_session, snapshot, control) = prepared_script(
            "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert (or p q))(check-sat)",
        );
        let dag = Dag::build(&snapshot, &control).unwrap();
        let mut encoder = checked_retained_producer(&snapshot, &control, &dag);
        encoder.encode(&control).unwrap();
        let transaction = encoder
            .solver
            .certificate
            .current_map
            .as_ref()
            .unwrap()
            .transaction()
            .clone();
        let mut other = checked_retained_producer(&snapshot, &control, &dag);
        other.encode(&control).unwrap();
        let foreign_transaction = other
            .solver
            .certificate
            .current_map
            .as_ref()
            .unwrap()
            .transaction()
            .clone();
        let foreign = {
            let mut census = other
                .solver
                .checked_occurrences(&snapshot, &foreign_transaction, &control)
                .unwrap();
            census.occurrence(0).unwrap()
        };
        let stale = {
            let mut census = encoder
                .solver
                .checked_occurrences(&snapshot, &transaction, &control)
                .unwrap();
            census.occurrence(0).unwrap()
        };
        let before = encoder.solver.consumers_for_test();
        {
            let mut census = encoder
                .solver
                .checked_occurrences(&snapshot, &transaction, &control)
                .unwrap();
            let invalid = match mutation {
                0 => foreign,
                1 => stale,
                2 => census.invalid_occurrence_for_test(),
                3 => {
                    let first = census.occurrence(0).unwrap();
                    let duplicate = census.occurrence(0).unwrap();
                    let semantic = census.emission(&first).unwrap().semantic().to_vec();
                    census.certificate().raw_pending = Some(semantic);
                    census.approve(first).unwrap();
                    duplicate
                }
                _ => unreachable!(),
            };
            census.certificate().raw_pending = Some(vec![Var(17).pos()]);
            let pending = census.certificate().raw_pending.clone();
            let result = census.approve(invalid);
            assert!(
                matches!(
                    result,
                    Err(CheckedOccurrenceError::Preparation(
                        RetainedPreparationError::Aborted(RetainedAbort::Artifact(
                            ArtifactError::InvalidRetainedContext
                        ))
                    ))
                ),
                "occurrence mutation {mutation}: {result:?}"
            );
            assert_eq!(
                census.certificate().raw_pending,
                pending,
                "occurrence mutation {mutation}"
            );
        }
        assert_eq!(
            encoder.solver.consumers_for_test(),
            before,
            "occurrence mutation {mutation}"
        );
    }
}

#[test]
fn retained_producer_initial_transaction_matrix_preserves_receipts() {
    use super::super::artifact::ArtifactError;
    for mutation in 0..6 {
        let (mut session, snapshot, control) =
            prepared_script("(set-logic QF_UF)(declare-const p Bool)(assert p)(check-sat)");
        let (different, _) = append_prepared(&mut session, "(check-sat)");
        let dag = Dag::build(&snapshot, &control).unwrap();
        let mut encoder = checked_retained_producer(&snapshot, &control, &dag);
        encoder.encode(&control).unwrap();
        let other = checked_retained_producer(&snapshot, &control, &dag);
        let transaction = encoder
            .solver
            .certificate
            .current_map
            .as_ref()
            .unwrap()
            .transaction()
            .clone();
        let foreign = other
            .solver
            .certificate
            .current_map
            .as_ref()
            .unwrap()
            .transaction();
        let bad = transaction.corrupted_for_test(mutation, &different, foreign);
        let semantic = [encoder.lit(dag.assertions[0])];
        let artifact = encoder.assertion_artifacts[0];
        let mut raw = semantic.to_vec();
        raw.extend_from_slice(encoder.solver.artifact_metadata(artifact).unwrap().guards());
        encoder.solver.certificate.raw_pending = Some(semantic.to_vec());
        let pending = encoder.solver.certificate.raw_pending.clone();
        let before = encoder.solver.consumers_for_test();
        let result = encoder
            .solver
            .bind_checked_raw_emission(&snapshot, &bad, &raw, artifact);
        assert!(
            matches!(result, Err(ArtifactError::InvalidRetainedContext)),
            "transaction mutation {mutation}"
        );
        assert_eq!(
            encoder.solver.certificate.raw_pending, pending,
            "transaction mutation {mutation}"
        );
        assert_eq!(
            encoder.solver.consumers_for_test(),
            before,
            "transaction mutation {mutation}"
        );
    }
}

#[test]
fn retained_producer_initial_metadata_and_frozen_roles_preserve_receipts() {
    use super::super::artifact::ArtifactError;
    for mutation in 0..5 {
        let (_session, snapshot, control) =
            prepared_script("(set-logic QF_UF)(declare-const p Bool)(push 1)(assert p)(check-sat)");
        let dag = Dag::build(&snapshot, &control).unwrap();
        let mut encoder = checked_retained_producer(&snapshot, &control, &dag);
        encoder.encode(&control).unwrap();
        let transaction = encoder
            .solver
            .certificate
            .current_map
            .as_ref()
            .unwrap()
            .transaction()
            .clone();
        let semantic = [encoder.lit(dag.assertions[0])];
        let artifact = if mutation == 0 {
            encoder.assertion_artifacts[0]
        } else {
            encoder.assumption_artifact
        };
        let mut raw = semantic.to_vec();
        raw.extend_from_slice(encoder.solver.artifact_metadata(artifact).unwrap().guards());
        encoder.solver.certificate.raw_pending = Some(semantic.to_vec());
        let pending = encoder.solver.certificate.raw_pending.clone();
        let before = encoder.solver.consumers_for_test();
        if mutation < 2 {
            encoder
                .solver
                .clear_retained_artifact_guards_for_test(artifact);
        } else {
            let view = encoder
                .solver
                .checked_selector_view(&snapshot, &transaction)
                .unwrap();
            encoder
                .solver
                .corrupt_frozen_variable_for_test(view.activation()[mutation - 2].var());
        }
        let result =
            encoder
                .solver
                .bind_checked_raw_emission(&snapshot, &transaction, &raw, artifact);
        assert!(
            matches!(result, Err(ArtifactError::InvalidPhysicalGuard)),
            "metadata/frozen mutation {mutation}"
        );
        assert_eq!(
            encoder.solver.certificate.raw_pending, pending,
            "metadata/frozen mutation {mutation}"
        );
        assert_eq!(
            encoder.solver.consumers_for_test(),
            before,
            "metadata/frozen mutation {mutation}"
        );
    }
}

#[test]
fn retained_producer_initial_frozen_semantic_guard_impostors_reject() {
    use crate::certify::{CertificateError, TransientCertificateFailure};
    for mutation in 0..2 {
        let (_session, snapshot, control) =
            prepared_script("(set-logic QF_UF)(declare-const p Bool)(assert p)(check-sat)");
        let dag = Dag::build(&snapshot, &control).unwrap();
        let mut encoder = checked_retained_producer(&snapshot, &control, &dag);
        encoder.encode(&control).unwrap();
        let semantic = [encoder.lit(dag.assertions[0])];
        let impostor = Var(16).lit(mutation == 0);
        assert!(encoder.solver.is_frozen(impostor.var()));
        let artifact = encoder.assertion_artifacts[0];
        let transaction = encoder
            .solver
            .certificate
            .current_map
            .as_ref()
            .unwrap()
            .transaction()
            .clone();
        let view = encoder
            .solver
            .checked_selector_view(&snapshot, &transaction)
            .unwrap();
        assert!(!view.is_selector(impostor.var()));
        let mut raw = semantic.to_vec();
        raw.extend_from_slice(encoder.solver.artifact_metadata(artifact).unwrap().guards());
        raw.push(impostor);
        let emission = encoder
            .solver
            .bind_checked_raw_emission(&snapshot, &transaction, &raw, artifact)
            .unwrap();
        assert_eq!(emission.semantic(), [semantic[0], impostor]);
        encoder.solver.certificate.raw_pending = Some(semantic.to_vec());
        let pending = encoder.solver.certificate.raw_pending.clone();
        let before = encoder.solver.consumers_for_test();
        let result = encoder
            .solver
            .add_checked_raw_emission(&snapshot, &transaction, emission);
        let expected = TransientCertificateFailure::rejected(CertificateError::InvalidDefinition);
        assert!(
            matches!(result, Err(sat::certificate::ConsumptionError::Certificate(error)) if error == expected),
            "frozen semantic impostor {mutation}: {result:?}"
        );
        assert_eq!(encoder.solver.certificate.raw_pending, pending);
        assert_eq!(encoder.solver.consumers_for_test(), before);
    }
}

#[test]
fn retained_producer_initial_equal_bodies_keep_distinct_guard_occurrences() {
    use super::super::artifact::ArtifactError;
    for mutation in 0..2 {
        let (_session, snapshot, control) = prepared_script(
            "(set-logic QF_UF)(declare-const p Bool)(assert p)(push 1)(assert p)(check-sat)",
        );
        let dag = Dag::build(&snapshot, &control).unwrap();
        let mut encoder = checked_retained_producer(&snapshot, &control, &dag);
        encoder.encode(&control).unwrap();
        let p = encoder.lit(dag.assertions[0]);
        assert_eq!(p, encoder.lit(dag.assertions[1]));
        let artifacts = [
            encoder.assertion_artifacts[0],
            encoder.assertion_artifacts[1],
        ];
        let guards = artifacts.map(|artifact| {
            encoder
                .solver
                .artifact_metadata(artifact)
                .unwrap()
                .guards()
                .to_vec()
        });
        assert_ne!(guards[0], guards[1]);
        let transaction = encoder
            .solver
            .certificate
            .current_map
            .as_ref()
            .unwrap()
            .transaction()
            .clone();
        let mut crossed = vec![p];
        crossed.extend_from_slice(&guards[mutation]);
        encoder.solver.certificate.raw_pending = Some(vec![p]);
        let pending = encoder.solver.certificate.raw_pending.clone();
        let before = encoder.solver.consumers_for_test();
        let result = encoder.solver.bind_checked_raw_emission(
            &snapshot,
            &transaction,
            &crossed,
            artifacts[1 - mutation],
        );
        assert!(
            matches!(result, Err(ArtifactError::InvalidPhysicalGuard)),
            "equal-body crossed guard {mutation}"
        );
        assert_eq!(encoder.solver.certificate.raw_pending, pending);
        assert_eq!(encoder.solver.consumers_for_test(), before);
        {
            let mut census = encoder
                .solver
                .checked_occurrences(&snapshot, &transaction, &control)
                .unwrap();
            let mut sources = Vec::new();
            for (artifact, guards) in artifacts.iter().zip(&guards) {
                let ordinal = (0..census.len())
                    .find(|&ordinal| {
                        let occurrence = census.occurrence(ordinal).unwrap();
                        let emission = census.emission(&occurrence).unwrap();
                        emission.artifact() == *artifact && emission.semantic() == [p]
                    })
                    .unwrap();
                let occurrence = census.occurrence(ordinal).unwrap();
                let source = census.source(&occurrence).unwrap();
                assert!(!sources.contains(&source));
                sources.push(source);
                let emission = census.emission(&occurrence).unwrap();
                assert!(guards.iter().all(|guard| emission.raw().contains(guard)));
                census.certificate().raw_pending = Some(vec![p]);
                census.approve(occurrence).unwrap();
                assert!(census.certificate().raw_pending.is_none());
            }
        }
        assert_eq!(encoder.solver.consumers_for_test(), before);
    }
}

mod initial_user_assumption_tests {
    include!("initial_user_assumption_tests.rs");
}
