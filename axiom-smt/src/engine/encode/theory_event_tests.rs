const THEORY_EVENT_SCRIPT: &str = "(set-logic QF_UF)(declare-sort U 0)(declare-fun f (Bool) U)(declare-const p Bool)(assert (distinct (f true) (f false) (f p)))(check-sat)";

fn theory_event_with_search(
    test: impl FnOnce(
        &mut CheckingCertificate<'_>,
        &CheckControl,
        super::sat::retained::CheckedSelectorView,
        crate::certify::TransientEvidence,
    ),
) {
    let _recording = super::enable_history_recording();
    let (_session, snapshot, control) = prepared_script(THEORY_EVENT_SCRIPT);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut certificate = CheckingCertificate::with_level(&snapshot, UnsatEvidenceLevel::Lemma);
    certificate.control = Some(&control);
    let mut solver = Solver::new_with_certificate(TheoryHub::new_uf_only(), certificate);
    let transaction = solver
        .initialize_empty_retained_for_test(&snapshot)
        .unwrap();
    while solver.num_vars() < 17 {
        let variable = solver.new_var();
        solver.freeze_var(variable);
    }
    let view = solver
        .checked_selector_view(&snapshot, &transaction)
        .unwrap();
    solver.certificate.bind_current_map(view.clone()).unwrap();
    let mut encoder = Encoder::new_with_solver(&snapshot, &dag, solver)
        .unwrap_or_else(|_| panic!("checked fixture"));
    encoder.encode(&control).unwrap();
    encoder.try_symmetry_breaking().unwrap();
    encoder.assert_implied_equalities().unwrap();
    encoder.bind_certificate_nodes();
    let mut assumptions = encoder.solver.certificate.activation_prefix();
    assumptions.extend(encoder.assumption_lits());
    let before = encoder.solver.certificate.checker.ordered_checks;
    assert_eq!(
        encoder.solver.solve(&assumptions, &mut || false),
        SolveResult::Unsat
    );
    assert!(encoder.solver.stats().theory_conflicts > 0);
    assert_eq!(
        encoder.solver.certificate.checker.ordered_checks - before,
        encoder.solver.stats().theory_conflicts as usize,
    );
    let entries = super::history_recording::take_events();
    assert!(entries
        .iter()
        .any(|row| row.0 == crate::certify::TransientSite::LearnedClause));
    for (site, open) in entries {
        if matches!(
            site,
            crate::certify::TransientSite::LearnedClause
                | crate::certify::TransientSite::CachedExplanation
                | crate::certify::TransientSite::UncachedExplanation
                | crate::certify::TransientSite::AssumptionAnalysis
        ) {
            assert!(!open, "{site:?} entered inside a conflict event");
        }
    }
    let certificate = &encoder.solver.certificate;
    assert!(!certificate.checker.theory_event_is_open());
    assert!(!certificate.checker.theory_event_has_witness());
    let site = crate::certify::TransientSite::RequestConflict;
    let clause = certificate
        .transient_raw
        .iter()
        .find(|row| row.0 == site)
        .unwrap()
        .1
        .clone();
    let payload = certificate
        .transient_theory_payloads
        .iter()
        .find(|row| row.0 == site)
        .unwrap()
        .1
        .clone();

    test(
        &mut encoder.solver.certificate,
        &control,
        view,
        crate::certify::TransientEvidence {
            site,
            clause: clause.into_boxed_slice(),
            payload: crate::certify::TransientPayload::Theory(Some(payload)),
        },
    );
}

fn theory_event_copy(
    evidence: &crate::certify::TransientEvidence,
) -> crate::certify::TransientEvidence {
    crate::certify::TransientEvidence {
        site: crate::certify::TransientSite::TheoryConflict,
        clause: evidence.clause.clone(),
        payload: match &evidence.payload {
            crate::certify::TransientPayload::Theory(payload) => {
                crate::certify::TransientPayload::Theory(payload.clone())
            }
            _ => unreachable!(),
        },
    }
}

#[test]
fn theory_event_real_conflicts_validate_once_without_history() {
    let (_session, snapshot, control) = prepared_script(THEORY_EVENT_SCRIPT);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let encoder = checked_retained_producer(&snapshot, &control, &dag);
    let mut stats = EngineStats::default();
    let (answer, certificate) = solve_with_encoder(
        &snapshot,
        &control,
        &mut stats,
        encoder,
        &mut Instant::now(),
    );
    assert!(matches!(answer, EngineAnswer::Unsat(_)));
    assert!(stats.sat.theory_conflicts > 0);
    assert_eq!(
        certificate.checker.ordered_checks,
        stats.sat.theory_conflicts as usize
    );
    assert!(!certificate.record_history.is_on());
    assert!(certificate.transient_raw.is_empty());
    assert!(!certificate.checker.theory_event_has_witness());
    assert!(!certificate.checker.theory_event_is_open());
}

#[test]
fn theory_event_reordered_duplicate_forms_keep_submission_writes() {
    theory_event_with_search(|certificate, _, _, evidence| {
        certificate.begin_theory_event();
        let mut derived = theory_event_copy(&evidence);
        derived.clause = derived
            .clause
            .iter()
            .rev()
            .copied()
            .chain(derived.clause.first().copied())
            .collect();
        let crate::certify::TransientPayload::Theory(Some(
            crate::certify::TheoryPayload::QfUfOrderedConflict { literals, .. },
        )) = &mut derived.payload
        else {
            unreachable!()
        };
        *literals = literals
            .iter()
            .rev()
            .copied()
            .chain(literals.first().copied())
            .collect();
        let checks = certificate.checker.ordered_checks;
        let steps = certificate.checker.emitted_step_count();
        assert_eq!(certificate.check_transient(evidence), Ok(()));
        assert!(certificate
            .theory_event_payload(&derived.clause)
            .unwrap()
            .is_some());
        assert_eq!(certificate.check_transient(derived), Ok(()));
        assert_eq!(certificate.checker.ordered_checks - checks, 1);
        assert_eq!(certificate.checker.emitted_step_count() - steps, 2);
        certificate.end_theory_event();
    });
}

#[test]
fn theory_event_extra_non_guard_literal_is_validated_by_closure() {
    theory_event_with_search(|certificate, _, _, evidence| {
        certificate.begin_theory_event();
        let mut derived = theory_event_copy(&evidence);
        let mut clause = derived.clause.into_vec();
        let mut extra = clause[0];
        extra.positive = !extra.positive;
        clause.push(extra);
        derived.clause = clause.into_boxed_slice();
        let crate::certify::TransientPayload::Theory(Some(
            crate::certify::TheoryPayload::QfUfOrderedConflict { literals, .. },
        )) = &mut derived.payload
        else {
            unreachable!()
        };
        let mut nodes = literals.to_vec();
        nodes.push(nodes[0]);
        *literals = nodes.into_boxed_slice();
        let checks = certificate.checker.ordered_checks;
        assert_eq!(certificate.check_transient(evidence), Ok(()));
        assert!(certificate
            .theory_event_payload(&derived.clause)
            .unwrap()
            .is_none());
        assert!(certificate
            .theory_event_payload(&derived.clause[..derived.clause.len() - 2])
            .unwrap()
            .is_none());
        assert_eq!(certificate.check_transient(derived), Ok(()));
        assert_eq!(certificate.checker.ordered_checks - checks, 2);
        certificate.end_theory_event();
    });
}

#[test]
fn theory_event_end_of_event_requires_fresh_validation() {
    theory_event_with_search(|certificate, _, _, evidence| {
        certificate.begin_theory_event();
        let derived = theory_event_copy(&evidence);
        let checks = certificate.checker.ordered_checks;
        assert_eq!(certificate.check_transient(evidence), Ok(()));
        certificate.end_theory_event();
        assert_eq!(certificate.check_transient(derived), Ok(()));
        assert_eq!(certificate.checker.ordered_checks - checks, 2);
    });
}

#[test]
fn theory_event_non_theory_submission_ends_lifetime() {
    theory_event_with_search(|certificate, _, _, evidence| {
        certificate.begin_theory_event();
        let derived = theory_event_copy(&evidence);
        let checks = certificate.checker.ordered_checks;
        assert_eq!(certificate.check_transient(evidence), Ok(()));
        let step = certificate
            .builder
            .trusted_learned_clause(Box::new([]), ScopeId::FULL);
        assert!(certificate
            .submit_with_disposition(step, false, SubmissionDisposition::Committed)
            .is_some());
        assert!(!certificate.checker.theory_event_is_open());
        assert!(!certificate.checker.theory_event_has_witness());
        assert_eq!(certificate.check_transient(derived), Ok(()));
        assert_eq!(certificate.checker.ordered_checks - checks, 2);
        certificate.end_theory_event();
    });
}

#[test]
fn theory_event_map_refresh_ends_lifetime() {
    theory_event_with_search(|certificate, _, view, evidence| {
        certificate.begin_theory_event();
        let derived = theory_event_copy(&evidence);
        let checks = certificate.checker.ordered_checks;
        assert_eq!(certificate.check_transient(evidence), Ok(()));
        certificate.refresh_current_map(view).unwrap();
        assert!(!certificate.checker.theory_event_has_witness());
        assert_eq!(certificate.check_transient(derived), Ok(()));
        assert_eq!(certificate.checker.ordered_checks - checks, 2);
    });
}

#[test]
fn theory_event_rejected_first_witness_leaves_no_reuse() {
    theory_event_with_search(|certificate, _, _, mut evidence| {
        certificate.begin_theory_event();
        let derived = theory_event_copy(&evidence);
        let crate::certify::TransientPayload::Theory(Some(
            crate::certify::TheoryPayload::QfUfOrderedConflict { literals, .. },
        )) = &mut evidence.payload
        else {
            unreachable!()
        };
        *literals = Box::new([]);
        let steps = certificate.checker.emitted_step_count();
        assert_eq!(
            certificate.check_transient(evidence),
            Err(crate::certify::TransientCertificateFailure::rejected(
                crate::certify::CertificateError::InvalidQfUfWitness
            ))
        );
        assert!(!certificate.checker.theory_event_is_open());
        assert!(!certificate.checker.theory_event_has_witness());
        assert_eq!(certificate.checker.emitted_step_count(), steps);
        assert_eq!(
            certificate.check_transient(derived),
            Err(crate::certify::TransientCertificateFailure::rejected(
                crate::certify::CertificateError::InvalidQfUfWitness
            ))
        );
    });
}

#[test]
fn theory_event_malformed_derived_witness_keeps_rejection() {
    theory_event_with_search(|certificate, _, _, evidence| {
        certificate.begin_theory_event();
        let mut derived = theory_event_copy(&evidence);
        let crate::certify::TransientPayload::Theory(Some(
            crate::certify::TheoryPayload::QfUfOrderedConflict { literals, .. },
        )) = &mut derived.payload
        else {
            unreachable!()
        };
        *literals = Box::new([]);
        assert_eq!(certificate.check_transient(evidence), Ok(()));
        let checks = certificate.checker.ordered_checks;
        assert_eq!(
            certificate.check_transient(derived),
            Err(crate::certify::TransientCertificateFailure::rejected(
                crate::certify::CertificateError::InvalidQfUfWitness
            ))
        );
        assert_eq!(certificate.checker.ordered_checks - checks, 1);
        assert!(!certificate.checker.theory_event_has_witness());
        assert!(!certificate.checker.theory_event_is_open());
    });
}

#[test]
fn theory_event_stopped_derived_submission_closes_both_caches() {
    theory_event_with_search(|certificate, control, _, evidence| {
        certificate.begin_theory_event();
        let derived = theory_event_copy(&evidence);
        assert_eq!(certificate.check_transient(evidence), Ok(()));
        let steps = certificate.checker.emitted_step_count();
        let _ = control.exhaust(crate::check_control::ResourceKind::Steps);
        assert!(certificate.check_transient(derived).is_err());
        assert_eq!(
            certificate.stopped,
            Some(crate::check_control::StopReason::ResourceExhausted(
                crate::check_control::ResourceKind::Steps
            ))
        );
        assert_eq!(certificate.checker.emitted_step_count(), steps);
        assert!(!certificate.checker.theory_event_is_open());
        assert!(!certificate.checker.theory_event_has_witness());
    });
}

#[test]
fn theory_event_changed_ordered_steps_are_validated_afresh() {
    theory_event_with_search(|certificate, _, _, evidence| {
        certificate.begin_theory_event();
        let mut derived = theory_event_copy(&evidence);
        let crate::certify::TransientPayload::Theory(Some(
            crate::certify::TheoryPayload::QfUfOrderedConflict { steps, .. },
        )) = &mut derived.payload
        else {
            unreachable!()
        };
        assert!(!steps.is_empty());
        *steps = Box::new([]);
        assert_eq!(certificate.check_transient(evidence), Ok(()));
        let checks = certificate.checker.ordered_checks;
        assert_eq!(
            certificate.check_transient(derived),
            Err(crate::certify::TransientCertificateFailure::rejected(
                crate::certify::CertificateError::InvalidQfUfWitness
            ))
        );
        assert_eq!(certificate.checker.ordered_checks - checks, 1);
        assert!(!certificate.checker.theory_event_is_open());
    });
}

#[test]
fn theory_event_changed_node_association_is_validated_afresh() {
    theory_event_with_search(|certificate, _, _, evidence| {
        certificate.begin_theory_event();
        let mut derived = theory_event_copy(&evidence);
        let crate::certify::TransientPayload::Theory(Some(
            crate::certify::TheoryPayload::QfUfOrderedConflict { literals, .. },
        )) = &mut derived.payload
        else {
            unreachable!()
        };
        assert_ne!(literals[0], crate::certify::QfUfNode::Bool(false));
        literals[0] = crate::certify::QfUfNode::Bool(false);
        assert_eq!(certificate.check_transient(evidence), Ok(()));
        let checks = certificate.checker.ordered_checks;
        assert_eq!(
            certificate.check_transient(derived),
            Err(crate::certify::TransientCertificateFailure::rejected(
                crate::certify::CertificateError::InvalidQfUfWitness
            ))
        );
        assert_eq!(certificate.checker.ordered_checks - checks, 1);
        assert!(!certificate.checker.theory_event_is_open());
    });
}

#[test]
fn theory_event_duplicate_literal_without_node_is_rejected() {
    theory_event_with_search(|certificate, _, _, evidence| {
        certificate.begin_theory_event();
        let mut derived = theory_event_copy(&evidence);
        let mut clause = derived.clause.into_vec();
        clause.push(clause[0]);
        derived.clause = clause.into_boxed_slice();
        assert_eq!(certificate.check_transient(evidence), Ok(()));
        let checks = certificate.checker.ordered_checks;
        assert_eq!(
            certificate.check_transient(derived),
            Err(crate::certify::TransientCertificateFailure::rejected(
                crate::certify::CertificateError::InvalidQfUfWitness
            ))
        );
        assert_eq!(certificate.checker.ordered_checks - checks, 1);
    });
}

#[test]
fn theory_event_new_event_cannot_use_previous_witness() {
    theory_event_with_search(|certificate, _, _, evidence| {
        certificate.begin_theory_event();
        let derived = theory_event_copy(&evidence);
        let checks = certificate.checker.ordered_checks;
        assert_eq!(certificate.check_transient(evidence), Ok(()));
        certificate.begin_theory_event();
        assert!(!certificate.checker.theory_event_has_witness());
        assert_eq!(certificate.check_transient(derived), Ok(()));
        assert_eq!(certificate.checker.ordered_checks - checks, 2);
        certificate.end_theory_event();
    });
}

#[test]
fn theory_event_post_submission_poll_preserves_acceptance_and_stop() {
    theory_event_with_search(|certificate, _, _, evidence| {
        certificate.begin_theory_event();
        let derived = theory_event_copy(&evidence);
        assert_eq!(certificate.check_transient(evidence), Ok(()));
        let clause = derived
            .clause
            .iter()
            .map(|lit| {
                let &(term, positive) = certificate.sat_terms[lit.variable as usize]
                    .as_ref()
                    .unwrap();
                crate::certify::Literal {
                    atom: crate::certify::AtomRef::Term(term),
                    positive: lit.positive == positive,
                }
            })
            .collect();
        let crate::certify::TransientPayload::Theory(Some(payload)) = derived.payload else {
            unreachable!()
        };
        let step = certificate
            .builder
            .theory_lemma(clause, payload, ScopeId::FULL);
        let polls = std::cell::Cell::new(0);
        let control = CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::from_secs(1)),
                cancellation: None,
            },
            move || {
                let count = polls.get();
                polls.set(count + 1);
                Duration::from_secs(count)
            },
        );
        let steps = certificate.checker.emitted_step_count();
        let checks = certificate.checker.ordered_checks;
        assert_eq!(
            certificate
                .checker
                .submit_consumed_ref_with_control(&step, &control),
            Err(crate::check_control::StopReason::TimedOut)
        );
        assert_eq!(certificate.checker.emitted_step_count(), steps + 1);
        assert_eq!(certificate.checker.ordered_checks, checks);
        assert!(!certificate.checker.theory_event_is_open());
        certificate.end_theory_event();
    });
}

#[test]
fn theory_event_first_witness_is_retained_until_event_end() {
    theory_event_with_search(|certificate, _, _, evidence| {
        certificate.begin_theory_event();
        let original = theory_event_copy(&evidence);
        let mut other = theory_event_copy(&evidence);
        let mut clause = other.clause.into_vec();
        let mut extra = clause[0];
        extra.positive = !extra.positive;
        clause.push(extra);
        other.clause = clause.into_boxed_slice();
        let crate::certify::TransientPayload::Theory(Some(
            crate::certify::TheoryPayload::QfUfOrderedConflict { literals, .. },
        )) = &mut other.payload
        else {
            unreachable!()
        };
        let mut nodes = literals.to_vec();
        nodes.push(nodes[0]);
        *literals = nodes.into_boxed_slice();
        let checks = certificate.checker.ordered_checks;
        assert_eq!(certificate.check_transient(evidence), Ok(()));
        assert_eq!(certificate.check_transient(other), Ok(()));
        assert!(certificate
            .theory_event_payload(&original.clause)
            .unwrap()
            .is_some());
        assert_eq!(certificate.check_transient(original), Ok(()));
        assert_eq!(certificate.checker.ordered_checks - checks, 2);
        certificate.end_theory_event();
    });
}

#[test]
fn theory_event_guarded_first_form_projects_before_witness_capture() {
    theory_event_with_search(|certificate, _, _, mut evidence| {
        certificate.begin_theory_event();
        let original = theory_event_copy(&evidence);
        let guards = certificate.activation_prefix();
        assert!(!guards.is_empty());
        let mut clause = evidence.clause.into_vec();
        clause.extend(guards.into_iter().map(|lit| SatLiteral::from(!lit)));
        evidence.clause = clause.into_boxed_slice();
        let checks = certificate.checker.ordered_checks;
        assert_eq!(certificate.check_transient(evidence), Ok(()));
        assert!(certificate
            .theory_event_payload(&original.clause)
            .unwrap()
            .is_some());
        assert_eq!(certificate.check_transient(original), Ok(()));
        assert_eq!(certificate.checker.ordered_checks - checks, 1);
        certificate.end_theory_event();
    });
}

#[test]
fn theory_event_invalid_projection_does_not_provide_event_payload() {
    theory_event_with_search(|certificate, _, _, evidence| {
        certificate.begin_theory_event();
        assert_eq!(certificate.check_transient(evidence), Ok(()));
        let invalid = SatLiteral {
            variable: u32::MAX,
            positive: true,
        };
        assert!(certificate.theory_event_payload(&[invalid]).is_err());
        certificate.end_theory_event();
    });
}

#[test]
fn theory_event_changed_atom_with_same_nodes_is_validated_afresh() {
    theory_event_with_search(|certificate, _, _, evidence| {
        certificate.begin_theory_event();
        let mut derived = theory_event_copy(&evidence);
        assert_ne!(derived.clause[0].variable, derived.clause[1].variable);
        derived.clause[0].variable = derived.clause[1].variable;
        assert_eq!(certificate.check_transient(evidence), Ok(()));
        let checks = certificate.checker.ordered_checks;
        assert_eq!(
            certificate.check_transient(derived),
            Err(crate::certify::TransientCertificateFailure::rejected(
                crate::certify::CertificateError::InvalidQfUfWitness
            ))
        );
        assert_eq!(certificate.checker.ordered_checks - checks, 1);
        certificate.end_theory_event();
    });
}

#[test]
fn theory_event_guarded_derived_form_uses_first_witness() {
    theory_event_with_search(|certificate, _, _, evidence| {
        certificate.begin_theory_event();
        let mut derived = theory_event_copy(&evidence);
        let guards = certificate.activation_prefix();
        assert!(!guards.is_empty());
        let mut clause = derived.clause.into_vec();
        clause.extend(guards.into_iter().map(|lit| SatLiteral::from(!lit)));
        derived.clause = clause.into_boxed_slice();
        let checks = certificate.checker.ordered_checks;
        assert_eq!(certificate.check_transient(evidence), Ok(()));
        assert!(certificate
            .theory_event_payload(&derived.clause)
            .unwrap()
            .is_some());
        assert_eq!(certificate.check_transient(derived), Ok(()));
        assert_eq!(certificate.checker.ordered_checks - checks, 1);
        certificate.end_theory_event();
    });
}

#[test]
fn theory_event_checker_pre_poll_ends_event_without_acceptance() {
    theory_event_with_search(|certificate, _, _, evidence| {
        certificate.begin_theory_event();
        assert_eq!(certificate.check_transient(evidence), Ok(()));
        let step = certificate
            .builder
            .trusted_learned_clause(Box::new([]), ScopeId::FULL);
        let control = CheckControl::new(&CheckLimits {
            timeout: None,
            cancellation: None,
        });
        let _ = control.exhaust(crate::check_control::ResourceKind::Steps);
        let steps = certificate.checker.emitted_step_count();
        assert_eq!(
            certificate
                .checker
                .submit_consumed_ref_with_control(&step, &control),
            Err(crate::check_control::StopReason::ResourceExhausted(
                crate::check_control::ResourceKind::Steps
            ))
        );
        assert_eq!(certificate.checker.emitted_step_count(), steps);
        assert!(!certificate.checker.theory_event_is_open());
        certificate.end_theory_event();
    });
}

#[test]
fn theory_event_checker_non_theory_submission_ends_event() {
    theory_event_with_search(|certificate, _, _, evidence| {
        certificate.begin_theory_event();
        assert_eq!(certificate.check_transient(evidence), Ok(()));
        let step = certificate
            .builder
            .trusted_learned_clause(Box::new([]), ScopeId::FULL);
        assert!(matches!(
            certificate.checker.submit_consumed_ref(&step),
            CertificateOutcome::Accepted(_)
        ));
        assert!(!certificate.checker.theory_event_is_open());
        certificate.end_theory_event();
    });
}

#[test]
fn theory_event_checker_with_lrat_never_opens_event() {
    let (_session, snapshot, _control) = prepared_script(THEORY_EVENT_SCRIPT);
    let builder = CertificateBuilder::new(&snapshot).unwrap();
    let mut checker = CertificateChecker::new(
        &snapshot,
        builder.binding().clone(),
        UnsatEvidenceLevel::Lemma,
    )
    .unwrap();
    checker.begin_theory_event();
    assert!(!checker.theory_event_is_open());
}

#[test]
fn event_reuse_recomputes_each_submitted_witness() {
    theory_event_with_search(|certificate, _, _, evidence| {
        certificate.begin_theory_event();
        let second = theory_event_copy(&evidence);
        let third = theory_event_copy(&evidence);
        let checks = certificate.checker.ordered_checks;
        let rechecks = certificate.checker.ordered_rechecks;
        assert_eq!(certificate.check_transient(evidence), Ok(()));
        assert_eq!(certificate.check_transient(second), Ok(()));
        assert_eq!(certificate.check_transient(third), Ok(()));
        assert_eq!(certificate.checker.ordered_checks - checks, 1);
        assert_eq!(certificate.checker.ordered_rechecks - rechecks, 2);
        certificate.end_theory_event();
    });
}

#[test]
fn event_opposite_polarity_reaches_original_closure() {
    theory_event_with_search(|certificate, _, _, evidence| {
        certificate.begin_theory_event();
        let mut changed = theory_event_copy(&evidence);
        changed.clause[0].positive = !changed.clause[0].positive;
        assert_eq!(certificate.check_transient(evidence), Ok(()));
        let checks = certificate.checker.ordered_checks;
        assert_eq!(
            certificate.check_transient(changed),
            Err(crate::certify::TransientCertificateFailure::rejected(
                crate::certify::CertificateError::InvalidQfUfWitness
            ))
        );
        assert_eq!(certificate.checker.ordered_checks - checks, 1);
    });
}

#[test]
fn event_swapped_node_associations_reach_original_closure() {
    theory_event_with_search(|certificate, _, _, evidence| {
        certificate.begin_theory_event();
        let mut changed = theory_event_copy(&evidence);
        let crate::certify::TransientPayload::Theory(Some(
            crate::certify::TheoryPayload::QfUfOrderedConflict { literals, .. },
        )) = &mut changed.payload
        else {
            unreachable!()
        };
        assert_ne!(literals[0], literals[1]);
        literals.swap(0, 1);
        assert_eq!(certificate.check_transient(evidence), Ok(()));
        let checks = certificate.checker.ordered_checks;
        assert_eq!(
            certificate.check_transient(changed),
            Err(crate::certify::TransientCertificateFailure::rejected(
                crate::certify::CertificateError::InvalidQfUfWitness
            ))
        );
        assert_eq!(certificate.checker.ordered_checks - checks, 1);
    });
}

#[test]
fn event_reordered_steps_reach_original_closure() {
    let mut session = Session::new();
    let sort = session.declare_sort("OrderU").unwrap();
    let [a, b] = ["order_a", "order_b"].map(|name| {
        let declaration = session.declare(name, &[], sort).unwrap();
        session.apply(declaration, &[]).unwrap()
    });
    let f = session.declare("order_f", &[sort], sort).unwrap();
    let [fa, fb] = [a, b].map(|term| session.apply(f, &[term]).unwrap());
    let [ffa, ffb] = [fa, fb].map(|term| session.apply(f, &[term]).unwrap());
    let equal = session.construct(Operator::Equal, &[a, b]).unwrap();
    let outer = session.construct(Operator::Equal, &[ffa, ffb]).unwrap();
    let distinct = session.construct(Operator::Not, &[outer]).unwrap();
    session.assert(equal, None).unwrap();
    session.assert(distinct, None).unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let mut builder = CertificateBuilder::new(&snapshot).unwrap();
    let mut checker = CertificateChecker::new_lemma(&snapshot, builder.binding().clone()).unwrap();
    let node = |term| crate::certify::QfUfNode::Term(TermRef::Original(term));
    let clause: crate::certify::Clause = vec![
        crate::certify::Literal::negative(crate::certify::AtomRef::Term(TermRef::Original(equal))),
        crate::certify::Literal::positive(crate::certify::AtomRef::Term(TermRef::Original(outer))),
    ]
    .into_boxed_slice();
    let mut steps: Box<[_]> = vec![
        crate::certify::QfUfOrderedStep::Congruence {
            left: node(fa),
            right: node(fb),
            swapped: false,
        },
        crate::certify::QfUfOrderedStep::Congruence {
            left: node(ffa),
            right: node(ffb),
            swapped: false,
        },
    ]
    .into_boxed_slice();
    let payload = |steps| crate::certify::TheoryPayload::QfUfOrderedConflict {
        literals: vec![node(equal), node(outer)].into_boxed_slice(),
        steps,
    };
    checker.begin_theory_event();
    let first = builder.theory_lemma(clause.clone(), payload(steps.clone()), ScopeId::FULL);
    assert!(matches!(
        checker.submit_consumed_ref(&first),
        CertificateOutcome::Accepted(_)
    ));
    let checks = checker.ordered_checks;
    steps.reverse();
    let changed = builder.theory_lemma(clause, payload(steps), ScopeId::FULL);
    assert_eq!(
        checker.submit_consumed_ref(&changed),
        CertificateOutcome::Rejected(crate::certify::CertificateError::InvalidQfUfWitness)
    );
    assert_eq!(checker.ordered_checks - checks, 1);
    assert!(!checker.theory_event_is_open());
}

fn event_certificate_clause(
    certificate: &CheckingCertificate<'_>,
    evidence: &crate::certify::TransientEvidence,
) -> crate::certify::Clause {
    evidence
        .clause
        .iter()
        .map(|lit| {
            let &(term, sign) = certificate.sat_terms[lit.variable as usize]
                .as_ref()
                .unwrap();
            crate::certify::Literal {
                atom: crate::certify::AtomRef::Term(term),
                positive: lit.positive == sign,
            }
        })
        .collect()
}

#[test]
fn event_different_scope_reaches_original_closure() {
    theory_event_with_search(|certificate, _, _, evidence| {
        let (scope, step) = certificate
            .builder
            .guarded_scope(Box::new([]), Box::new([]));
        assert!(certificate.submit(step).is_some());
        let clause = event_certificate_clause(certificate, &evidence);
        let crate::certify::TransientPayload::Theory(Some(payload)) =
            theory_event_copy(&evidence).payload
        else {
            unreachable!()
        };
        certificate.begin_theory_event();
        assert_eq!(certificate.check_transient(evidence), Ok(()));
        let checks = certificate.checker.ordered_checks;
        let step = certificate.builder.theory_lemma(clause, payload, scope);
        assert!(matches!(
            certificate.checker.submit_consumed_ref(&step),
            CertificateOutcome::Accepted(_)
        ));
        assert_eq!(certificate.checker.ordered_checks - checks, 1);
        certificate.end_theory_event();
    });
}

#[test]
fn event_variable_frontier_advance_invalidates_reuse() {
    theory_event_with_search(|certificate, _, view, evidence| {
        certificate.begin_theory_event();
        let next = theory_event_copy(&evidence);
        assert_eq!(certificate.check_transient(evidence), Ok(()));
        let bound = certificate.sat_terms.len() as u32;
        let variable = Var(next.clause[0].variable);
        assert_eq!(
            certificate.advance_if_issued(&view, bound, variable),
            Some(Ok(()))
        );
        assert!(!certificate.checker.theory_event_has_witness());
        assert!(!certificate.checker.theory_event_is_open());
        let checks = certificate.checker.ordered_checks;
        assert_eq!(certificate.check_transient(next), Ok(()));
        assert_eq!(certificate.checker.ordered_checks - checks, 1);
    });
}

#[test]
fn event_introduction_invalidates_reuse() {
    theory_event_with_search(|certificate, _, _, evidence| {
        certificate.begin_theory_event();
        let next = theory_event_copy(&evidence);
        assert_eq!(certificate.check_transient(evidence), Ok(()));
        assert!(certificate
            .fresh_term(
                certificate.snapshot.bool_sort(),
                Operator::BoolConst(true),
                Box::new([])
            )
            .is_some());
        assert!(!certificate.checker.theory_event_has_witness());
        assert!(!certificate.checker.theory_event_is_open());
        let checks = certificate.checker.ordered_checks;
        assert_eq!(certificate.check_transient(next), Ok(()));
        assert_eq!(certificate.checker.ordered_checks - checks, 1);
    });
}

#[test]
fn event_disposal_prevents_witness_reuse() {
    theory_event_with_search(|certificate, _, _, evidence| {
        let clause = event_certificate_clause(certificate, &evidence);
        let crate::certify::TransientPayload::Theory(Some(payload)) =
            theory_event_copy(&evidence).payload
        else {
            unreachable!()
        };
        certificate.begin_theory_event();
        assert_eq!(certificate.check_transient(evidence), Ok(()));
        let disposal = certificate.checker.take_disposal();
        assert!(!certificate.checker.theory_event_is_open());
        let checks = certificate.checker.ordered_checks;
        let step = certificate
            .builder
            .theory_lemma(clause, payload, ScopeId::FULL);
        assert_eq!(
            certificate.checker.submit_consumed_ref(&step),
            CertificateOutcome::Rejected(crate::certify::CertificateError::StreamPoisoned)
        );
        assert_eq!(certificate.checker.ordered_checks, checks);
        drop(disposal);
        certificate.end_theory_event();
    });
}

#[test]
fn event_map_rebinding_attempt_invalidates_reuse() {
    theory_event_with_search(|certificate, _, view, evidence| {
        certificate.begin_theory_event();
        let next = theory_event_copy(&evidence);
        assert_eq!(certificate.check_transient(evidence), Ok(()));
        assert_eq!(
            certificate.bind_current_map(view),
            Err(crate::certify::TransientCertificateFailure::rejected(
                crate::certify::CertificateError::InvalidDefinition
            ))
        );
        assert!(!certificate.checker.theory_event_has_witness());
        assert!(!certificate.checker.theory_event_is_open());
        let checks = certificate.checker.ordered_checks;
        assert_eq!(certificate.check_transient(next), Ok(()));
        assert_eq!(certificate.checker.ordered_checks - checks, 1);
    });
}

#[test]
fn event_checker_witness_observer_preserves_projection_and_lifetime() {
    theory_event_with_search(|certificate, _, _, evidence| {
        let invalid = SatLiteral {
            variable: u32::MAX,
            positive: true,
        };
        assert!(matches!(
            certificate.theory_event_payload(&[invalid]),
            Ok(None)
        ));
        certificate.begin_theory_event();
        assert!(matches!(
            certificate.theory_event_payload(&[invalid]),
            Ok(None)
        ));
        let original = theory_event_copy(&evidence);
        assert_eq!(certificate.check_transient(evidence), Ok(()));
        let observed = certificate
            .theory_event_payload(&original.clause)
            .unwrap()
            .unwrap();
        let crate::certify::TransientPayload::Theory(Some(observed)) = observed else {
            unreachable!()
        };
        let crate::certify::TransientPayload::Theory(Some(expected)) = original.payload else {
            unreachable!()
        };
        assert_eq!(observed, expected);
        let variable = original.clause[0].variable as usize;
        let binding = certificate.sat_terms[variable].take();
        assert!(
            matches!(certificate.theory_event_payload(&original.clause), Err(error) if error == crate::certify::TransientCertificateFailure::MISSING_PAYLOAD)
        );
        certificate.sat_terms[variable] = binding;
        certificate.end_theory_event();
        assert!(matches!(
            certificate.theory_event_payload(&[invalid]),
            Ok(None)
        ));
    });
}

#[test]
fn event_missing_payload_ends_witness_lifetime() {
    theory_event_with_search(|certificate, _, _, evidence| {
        certificate.begin_theory_event();
        let mut later = theory_event_copy(&evidence);
        assert_eq!(certificate.check_transient(evidence), Ok(()));
        assert!(certificate.checker.theory_event_has_witness());
        later.payload = crate::certify::TransientPayload::Theory(None);
        assert_eq!(
            certificate.check_transient(later),
            Err(crate::certify::TransientCertificateFailure::MISSING_PAYLOAD)
        );
        assert!(!certificate.checker.theory_event_has_witness());
        assert!(!certificate.checker.theory_event_is_open());
    });
}

#[test]
fn event_checker_begin_replaces_previous_witness() {
    theory_event_with_search(|certificate, _, _, evidence| {
        let clause = event_certificate_clause(certificate, &evidence);
        let crate::certify::TransientPayload::Theory(Some(payload)) =
            theory_event_copy(&evidence).payload
        else {
            unreachable!()
        };
        certificate.begin_theory_event();
        assert_eq!(certificate.check_transient(evidence), Ok(()));
        certificate.checker.begin_theory_event();
        assert!(!certificate.checker.theory_event_has_witness());
        let checks = certificate.checker.ordered_checks;
        let step = certificate
            .builder
            .theory_lemma(clause, payload, ScopeId::FULL);
        assert!(matches!(
            certificate.checker.submit_consumed_ref(&step),
            CertificateOutcome::Accepted(_)
        ));
        assert_eq!(certificate.checker.ordered_checks - checks, 1);
        certificate.end_theory_event();
    });
}

#[test]
fn event_retaining_checker_submission_clears_witness_on_stop() {
    for after_acceptance in [false, true] {
        theory_event_with_search(|certificate, _, _, evidence| {
            let clause = event_certificate_clause(certificate, &evidence);
            let crate::certify::TransientPayload::Theory(Some(payload)) =
                theory_event_copy(&evidence).payload
            else {
                unreachable!()
            };
            certificate.begin_theory_event();
            assert_eq!(certificate.check_transient(evidence), Ok(()));
            let step = certificate
                .builder
                .theory_lemma(clause, payload, ScopeId::FULL);
            let polls = std::cell::Cell::new(0);
            let control = CheckControl::with_test_clock(
                &CheckLimits {
                    timeout: Some(Duration::from_secs(1)),
                    cancellation: None,
                },
                move || {
                    let count = polls.get();
                    polls.set(count + 1);
                    Duration::from_secs(count + u64::from(!after_acceptance))
                },
            );
            let steps = certificate.checker.emitted_step_count();
            assert_eq!(
                certificate.checker.submit_ref_with_control(&step, &control),
                Err(crate::check_control::StopReason::TimedOut)
            );
            assert_eq!(
                certificate.checker.emitted_step_count(),
                steps + u32::from(after_acceptance)
            );
            assert!(!certificate.checker.theory_event_has_witness());
            assert!(!certificate.checker.theory_event_is_open());
        });
    }
}

#[test]
fn event_checker_introduction_ends_witness_lifetime() {
    theory_event_with_search(|certificate, _, _, evidence| {
        certificate.begin_theory_event();
        assert_eq!(certificate.check_transient(evidence), Ok(()));
        let (_, step) = certificate.builder.fresh_term(
            certificate.snapshot.bool_sort(),
            Operator::BoolConst(true),
            Box::new([]),
        );
        assert!(matches!(
            certificate.checker.submit_ref(&step),
            CertificateOutcome::Accepted(_)
        ));
        assert!(!certificate.checker.theory_event_is_open());
        assert!(!certificate.checker.theory_event_has_witness());
    });
}
