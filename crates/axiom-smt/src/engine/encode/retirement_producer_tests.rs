use super::*;
use sat::transport::CheckedExecutionError;

const SCRIPT: &str =
    "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert (or p q))(check-sat)";

fn foreign_metadata_failure(hook: usize, issued: bool) {
    let (_session, snapshot, control) = prepared_script(SCRIPT);
    let (_alien_session, alien, _) = prepared_script(SCRIPT);
    let metadata = if hook == 7 {
        ArtifactMeta::new(
            PassDiscipline::Scoped,
            ProvenanceSet::for_snapshot([alien.assertions()[0].id], &alien).unwrap(),
            ValidityContext::Scoped(ScopeToken::for_snapshot(&alien)),
        )
        .unwrap()
    } else {
        ArtifactMeta::new(
            PassDiscipline::Local,
            ProvenanceSet::for_local_scaffolding(&alien),
            ValidityContext::Local,
        )
        .unwrap()
    };
    assert!(metadata.validate_for(&snapshot).is_err());
    let (mut owner, artifact) = retirement_barrier_fixture(&snapshot, &control);
    let seal = if issued {
        let mut census = owner.checked_occurrences(&snapshot).unwrap();
        accept_retirement_occurrences(&mut census, &snapshot, artifact);
        Some(census.seal_retirement().unwrap())
    } else {
        None
    };
    let before = owner.replay_storage_for_test();
    let root = snapshot.assertions()[0].term;
    let occurrence = InputOccurrence::Assertion(snapshot.assertions()[0].id);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let rejected = match hook {
        0 => owner
            .certificate()
            .local_truth(&snapshot, Var(0).pos(), &metadata),
        1 => owner.certificate().original_root(
            &snapshot,
            occurrence,
            root,
            &mut vec![Var(1).pos(), Var(2).pos()],
            &metadata,
        ),
        2 => owner.certificate().lowered_root(
            &snapshot,
            occurrence,
            &mut vec![vec![Var(1).pos(), Var(2).pos()]],
            &metadata,
        ),
        3 => owner.certificate().rewrite(
            &snapshot,
            &dag,
            0,
            RewriteIdentity::ReflexiveEquality,
            &metadata,
        ),
        4 => owner.certificate().default_definition(
            &snapshot,
            DefaultDefinition {
                term: TermRef::Original(root),
                lit: Var(0).pos(),
                auxiliaries: &[],
                direction: DefinitionDirection::Forward,
                clauses: &mut vec![vec![Var(0).neg(), Var(1).pos(), Var(2).pos()]],
            },
            &metadata,
        ),
        5 => owner.certificate().term_ite(
            &snapshot,
            TermRef::Original(root),
            &mut Vec::new(),
            &metadata,
        ),
        6 => owner.certificate().proxy_alias(
            &snapshot,
            TermRef::Original(root),
            Var(0).pos(),
            Var(1).pos(),
            &mut Vec::new(),
            &metadata,
        ),
        7 => owner
            .certificate()
            .implied_equality(&snapshot, &dag, 0, 0, Var(1).pos(), &metadata),
        _ => unreachable!(),
    };
    assert!(!rejected);
    assert_eq!(owner.replay_storage_for_test(), before);
    let ready = owner.certificate().ready_for_search();
    let result = match seal {
        Some(seal) => owner
            .retire_after_replay(&snapshot, &control, seal)
            .map(|_| ()),
        None => {
            let seal = owner.checked_occurrences(&snapshot).and_then(|mut census| {
                accept_retirement_occurrences(&mut census, &snapshot, artifact);
                census.seal_retirement()
            });
            seal.and_then(|seal| {
                owner
                    .retire_after_replay(&snapshot, &control, seal)
                    .map(|_| ())
            })
        }
    };
    assert!(
        matches!(result, Err(CheckedExecutionError::Certificate(error)) if error == crate::certify::TransientCertificateFailure::MISSING_PAYLOAD),
        "hook={hook}, issued={issued}, result={result:?}"
    );
    assert!(!ready);
}

#[test]
fn retained_retirement_producer_local_truth_revokes_fresh_census() {
    foreign_metadata_failure(0, false);
}
#[test]
fn retained_retirement_producer_local_truth_revokes_issued_seal() {
    foreign_metadata_failure(0, true);
}
#[test]
fn retained_retirement_producer_original_root_revokes_fresh_census() {
    foreign_metadata_failure(1, false);
}
#[test]
fn retained_retirement_producer_original_root_revokes_issued_seal() {
    foreign_metadata_failure(1, true);
}
#[test]
fn retained_retirement_producer_lowered_root_revokes_fresh_census() {
    foreign_metadata_failure(2, false);
}
#[test]
fn retained_retirement_producer_lowered_root_revokes_issued_seal() {
    foreign_metadata_failure(2, true);
}

#[test]
fn retained_retirement_producer_scope_descendants_revoke_authority() {
    for hook in 3..=7 {
        for issued in [false, true] {
            foreign_metadata_failure(hook, issued);
        }
    }
}

#[test]
fn retained_retirement_producer_literal_term_missing_revokes_authority() {
    for issued in [false, true] {
        let (_session, snapshot, control) = prepared_script(SCRIPT);
        let (mut owner, artifact) = retirement_barrier_fixture(&snapshot, &control);
        let seal = if issued {
            let mut census = owner.checked_occurrences(&snapshot).unwrap();
            accept_retirement_occurrences(&mut census, &snapshot, artifact);
            Some(census.seal_retirement().unwrap())
        } else {
            None
        };
        assert_eq!(
            owner.certificate().literal_term(&snapshot, Var(17).pos()),
            None
        );
        let result = match seal {
            Some(seal) => owner
                .retire_after_replay(&snapshot, &control, seal)
                .map(|_| ()),
            None => {
                let seal = owner.checked_occurrences(&snapshot).and_then(|mut census| {
                    accept_retirement_occurrences(&mut census, &snapshot, artifact);
                    census.seal_retirement()
                });
                seal.and_then(|seal| {
                    owner
                        .retire_after_replay(&snapshot, &control, seal)
                        .map(|_| ())
                })
            }
        };
        assert!(
            matches!(result, Err(CheckedExecutionError::Certificate(error)) if error == crate::certify::TransientCertificateFailure::MISSING_PAYLOAD),
            "issued={issued}, result={result:?}"
        );
    }
}

#[test]
fn retained_retirement_producer_implied_cardinality_revokes_authority() {
    for issued in [false, true] {
        let (_session, snapshot, control) = prepared_script(SCRIPT);
        let metadata = ArtifactMeta::new(
            PassDiscipline::Local,
            ProvenanceSet::for_local_scaffolding(&snapshot),
            ValidityContext::Local,
        )
        .unwrap();
        assert!(metadata.validate_for(&snapshot).is_ok());
        let dag = Dag::build(&snapshot, &control).unwrap();
        let (mut owner, artifact) = retirement_barrier_fixture(&snapshot, &control);
        let seal = if issued {
            let mut census = owner.checked_occurrences(&snapshot).unwrap();
            accept_retirement_occurrences(&mut census, &snapshot, artifact);
            Some(census.seal_retirement().unwrap())
        } else {
            None
        };
        assert!(!owner.certificate().implied_equality(
            &snapshot,
            &dag,
            0,
            0,
            Var(1).pos(),
            &metadata
        ));
        let result = match seal {
            Some(seal) => owner
                .retire_after_replay(&snapshot, &control, seal)
                .map(|_| ()),
            None => {
                let seal = owner.checked_occurrences(&snapshot).and_then(|mut census| {
                    accept_retirement_occurrences(&mut census, &snapshot, artifact);
                    census.seal_retirement()
                });
                seal.and_then(|seal| {
                    owner
                        .retire_after_replay(&snapshot, &control, seal)
                        .map(|_| ())
                })
            }
        };
        assert!(
            matches!(result, Err(CheckedExecutionError::Certificate(error)) if error == crate::certify::TransientCertificateFailure::MISSING_PAYLOAD)
        );
    }
}

#[test]
fn retained_retirement_producer_implied_missing_first_alias_latches_after_scope() {
    let (_session, snapshot, control) = prepared_script(SCRIPT);
    let metadata = ArtifactMeta::new(
        PassDiscipline::Scoped,
        ProvenanceSet::for_snapshot([snapshot.assertions()[0].id], &snapshot).unwrap(),
        ValidityContext::Scoped(ScopeToken::for_snapshot(&snapshot)),
    )
    .unwrap();
    assert!(metadata.validate_for(&snapshot).is_ok());
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut sink = CheckingCertificate::new(&snapshot);
    let before = sink.checker.emitted_step_count();
    assert!(!sink.implied_equality(&snapshot, &dag, 0, 0, Var(0).pos(), &metadata));
    assert!(sink.checker.emitted_step_count() > before);
    assert!(!sink.atom(
        TermRef::Original(snapshot.assertions()[0].term),
        Var(0).pos()
    ));
    assert!(!sink.ready_for_search());
}

#[test]
fn retained_retirement_producer_full_missing_terminal_latches() {
    let (_session, snapshot, _) = prepared_script(SCRIPT);
    let mut sink = CheckingCertificate::<sat::certificate::ProofIds>::with_level(
        &snapshot,
        UnsatEvidenceLevel::Full,
    );
    assert!(!sink.final_conflict());
    assert_eq!(sink.checker.emitted_step_count(), 0);
    assert!(!sink.atom(
        TermRef::Original(snapshot.assertions()[0].term),
        Var(0).pos()
    ));
    assert!(!sink.ready_for_search());
}

#[test]
fn retained_retirement_producer_valid_controls_preserve_readiness() {
    let (_session, snapshot, _) = prepared_script(SCRIPT);
    let metadata = ArtifactMeta::new(
        PassDiscipline::Local,
        ProvenanceSet::for_local_scaffolding(&snapshot),
        ValidityContext::Local,
    )
    .unwrap();
    for hook in 0..3 {
        let mut sink = CheckingCertificate::new(&snapshot);
        let root = snapshot.assertions()[0].term;
        let occurrence = InputOccurrence::Assertion(snapshot.assertions()[0].id);
        let body = if hook == 2 {
            let args = &snapshot.term(root).unwrap().arguments;
            for (variable, term) in [root, args[0], args[1]].into_iter().enumerate() {
                assert!(sink.atom(TermRef::Original(term), Var(variable as u32).pos()));
            }
            vec![Var(1).pos(), Var(2).pos()]
        } else {
            vec![Var(0).pos()]
        };
        let accepted = match hook {
            0 => sink.local_truth(&snapshot, Var(0).pos(), &metadata),
            1 => {
                assert!(sink.atom(TermRef::Original(root), Var(0).pos()));
                sink.original_root(&snapshot, occurrence, root, &mut body.clone(), &metadata)
            }
            2 => sink.lowered_root(&snapshot, occurrence, &mut vec![body.clone()], &metadata),
            _ => unreachable!(),
        };
        assert!(accepted, "hook={hook}, failure={:?}", sink.failure);
        assert!(sink.before_clause(
            &body,
            if hook == 0 {
                ClauseSource::LocalTruth
            } else {
                ClauseSource::OriginalAssertion
            },
            ArtifactId::LOCAL
        ));
        assert!(sink.ready_for_search());
    }
}

#[test]
fn retained_retirement_producer_disabled_controls_ignore_foreign_metadata() {
    let (_session, snapshot, control) = prepared_script(SCRIPT);
    let (_alien_session, alien, _) = prepared_script(SCRIPT);
    let metadata = ArtifactMeta::new(
        PassDiscipline::Local,
        ProvenanceSet::for_local_scaffolding(&alien),
        ValidityContext::Local,
    )
    .unwrap();
    let mut sink = DisabledCertificateSink;
    let root = snapshot.assertions()[0].term;
    let occurrence = InputOccurrence::Assertion(snapshot.assertions()[0].id);
    assert!(sink.local_truth(&snapshot, Var(0).pos(), &metadata));
    assert!(sink.original_root(
        &snapshot,
        occurrence,
        root,
        &mut vec![Var(0).pos()],
        &metadata
    ));
    assert!(sink.lowered_root(
        &snapshot,
        occurrence,
        &mut vec![vec![Var(0).pos()]],
        &metadata
    ));
    let dag = Dag::build(&snapshot, &control).unwrap();
    assert!(sink.implied_equality(&snapshot, &dag, 0, 0, Var(0).pos(), &metadata));
    assert!(sink.ready_for_search());
    assert!(!sink.failed());
}
