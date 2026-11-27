use super::super::structural_capture::{CapturedTerm, IntroductionRecipe};
use super::*;

#[test]
fn retained_capture_missing_scope_index_refuses_real_encode_continuation() {
    use crate::engine::retained::ReplayIncompatibility;
    let (_session,snapshot,control)=prepared_script(
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (xor (not p) q r))(check-sat)");
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = checked_producer_with_retention::<crate::engine::retained::RetainedTables>(
        &snapshot, &control, &dag,
    );
    let before = encoder
        .solver
        .certificate
        .structural_capture
        .introductions()
        .len();
    encoder
        .solver
        .certificate
        .structural_capture
        .discard_scope_index_for_test();
    assert!(encoder.encode(&control).is_err());
    assert_eq!(
        encoder.solver.certificate.structural_capture.failure(),
        Some(ReplayIncompatibility::MissingRecipe)
    );
    assert!(!encoder.solver.certificate.ready_for_search());
    assert!(
        encoder
            .solver
            .certificate
            .structural_capture
            .introductions()
            .len()
            >= before
    );
}

#[test]
fn retained_capture_duplicate_metadata_for_one_step_is_rejected() {
    use crate::engine::retained::ReplayIncompatibility;
    let (_session, snapshot, control) = prepared_script(
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert p)(assert (or (not p) q))(check-sat)");
    let mut certificate =
        RetainedCheckingCertificate::with_level(&snapshot, UnsatEvidenceLevel::Lemma);
    certificate.control = Some(&control);
    let metadata = ArtifactMeta::new(
        PassDiscipline::Local,
        ProvenanceSet::for_local_scaffolding(&snapshot),
        ValidityContext::Local,
    )
    .expect("local scaffolding metadata");
    let step = certificate.builder.step(CertificateRule::OriginalRoot {
        occurrence: InputOccurrence::Assertion(snapshot.assertions()[0].id),
        term: TermRef::Original(snapshot.assertions()[0].term),
    });
    let handle = certificate
        .submit_metadata(step, &metadata)
        .expect("root step accepted with its first metadata");
    let replacement = ArtifactMeta::new(
        PassDiscipline::Local,
        ProvenanceSet::for_snapshot([snapshot.assertions()[1].id], &snapshot).unwrap(),
        ValidityContext::Local,
    )
    .expect("assertion-provenance metadata");
    assert_eq!(
        certificate
            .structural_capture
            .record_metadata(handle, &replacement),
        Err(ReplayIncompatibility::InvalidRecipe)
    );
    assert_eq!(certificate.structural_capture.metadata().len(), 1);
    assert!(certificate
        .structural_capture
        .metadata()
        .values()
        .all(|m| *m == metadata));
}

#[test]
fn retained_capture_typed_refinement_preserves_real_detailed_failure() {
    use crate::engine::sat::certificate::AttachmentSink;
    let (_session,snapshot,control)=prepared_script(
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (xor (not p) q r))(check-sat)");
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = checked_producer_with_retention::<crate::engine::retained::RetainedTables>(
        &snapshot, &control, &dag,
    );
    encoder
        .solver
        .certificate
        .structural_capture
        .discard_scope_index_for_test();
    assert!(encoder.encode(&control).is_err());
    assert_eq!(
        encoder.solver.certificate.structural_capture.failure(),
        Some(crate::engine::retained::ReplayIncompatibility::MissingRecipe)
    );
    let mut other = checked_retained_producer(&snapshot, &control, &dag);
    other.encode(&control).unwrap();
    assert!(!other.solver.certificate.atom(
        TermRef::Original(snapshot.assertions()[0].term),
        Var(0).pos()
    ));
    let detailed = other.solver.certificate.symmetry_failure().unwrap();
    assert!(detailed.is_rejected());
    assert_eq!(
        encoder
            .solver
            .certificate
            .attachment_replay_failure(detailed),
        None
    );
    assert_eq!(
        other.solver.certificate.attachment_replay_failure(detailed),
        None
    );
}

#[test]
fn retained_capture_step_deletion_is_refused_with_unsupported_policy() {
    use crate::engine::retained::ReplayIncompatibility;
    let (_session, snapshot, control) = prepared_script(
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert p)(check-sat)",
    );
    let mut certificate =
        RetainedCheckingCertificate::with_level(&snapshot, UnsatEvidenceLevel::Lemma);
    certificate.control = Some(&control);
    let root = certificate.builder.step(CertificateRule::OriginalRoot {
        occurrence: InputOccurrence::Assertion(snapshot.assertions()[0].id),
        term: TermRef::Original(snapshot.assertions()[0].term),
    });
    let handle = certificate.submit(root).expect("root step accepted");
    let records = certificate.structural_capture.introductions().len();
    let delete = certificate.builder.step(CertificateRule::Delete {
        steps: vec![handle].into_boxed_slice(),
    });
    assert_eq!(
        certificate.submit(delete),
        None,
        "the retained capture refuses a step deletion"
    );
    assert_eq!(
        certificate.structural_capture.failure(),
        Some(ReplayIncompatibility::UnsupportedPolicy)
    );
    assert!(certificate.failed());
    assert!(!certificate.ready_for_search());
    assert_eq!(
        certificate.structural_capture.introductions().len(),
        records,
        "no record committed for the refused deletion"
    );
}

#[test]
fn non_retaining_certificate_still_accepts_step_deletion() {
    let (_session, snapshot, control) = prepared_script(
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert p)(check-sat)",
    );
    let mut certificate = CheckingCertificate::new(&snapshot);
    certificate.control = Some(&control);
    let root = certificate.builder.step(CertificateRule::OriginalRoot {
        occurrence: InputOccurrence::Assertion(snapshot.assertions()[0].id),
        term: TermRef::Original(snapshot.assertions()[0].term),
    });
    let handle = certificate.submit(root).expect("root step accepted");
    let delete = certificate.builder.step(CertificateRule::Delete {
        steps: vec![handle].into_boxed_slice(),
    });
    assert!(
        certificate.submit(delete).is_some(),
        "the checker still accepts a step deletion"
    );
    assert!(!certificate.failed());
}

#[test]
fn retained_capture_definition_bodies_equal_real_consumed_bodies() {
    let _recording = super::super::enable_history_recording();
    for script in [
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (xor (not p) q r))(check-sat)",
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (= (and p q) r))(check-sat)",
    ] {
        let (_session, snapshot, control) = prepared_script(script);
        let dag = Dag::build(&snapshot, &control).unwrap();
        let encoder = capture_encoder(&snapshot, &control, &dag);
        let sink = &encoder.solver.certificate;
        let records = sink.structural_capture.introductions();
        let captured: Vec<_> = records.iter().flat_map(|record| match record {
            IntroductionRecipe::Definition {clauses,..} | IntroductionRecipe::DefaultEncoding {clauses,..} => clauses.iter().map(|clause|clause.to_vec()).collect::<Vec<_>>(),
            _=>Vec::new(),
        }).collect();
        let accepted: Vec<_> = sink.sources().iter().zip(sink.consumed()).filter_map(|(source,(_,clause))| {
            matches!(source,ClauseSource::LocalTruth|ClauseSource::BooleanDefinition).then_some(clause.clone())
        }).collect();
        assert!(captured.len() > 1);
        assert_eq!(captured,accepted);

        let directions: Vec<_> = records.iter().filter_map(|record| match record {
            IntroductionRecipe::DefaultEncoding {direction,..}=>Some(*direction),
            _=>None,
        }).collect();
        assert_eq!(directions,sink.definition_trace().iter().map(|(_,direction,_)|*direction).collect::<Vec<_>>());
        assert!(records.iter().any(|record|matches!(record,IntroductionRecipe::Definition {direction:DefinitionDirection::Both,..})));

        for (index, record) in records.iter().enumerate() {
            if let IntroductionRecipe::Definition {scope,..}|IntroductionRecipe::DefaultEncoding {scope,..} = record {
                assert!(*scope < index);
                assert!(matches!(records[*scope],IntroductionRecipe::Scope {..}));
            }
        }
    }
}

pub(super) fn rebuild_owned_introductions<P: super::super::sat::certificate::ProofPolicy>(
    snapshot: &QuerySnapshot,
    capture: &super::super::structural_capture::StructuralCapture,
    requested: UnsatEvidenceLevel,
) -> usize {
    rebuild_records::<P>(snapshot, capture, requested, false).len
}

pub(super) struct RebuildSummary {
    pub(super) len: usize,
    pub(super) emitted: u32,
    pub(super) live: usize,
    pub(super) certified: Option<UnsatEvidenceLevel>,
    pub(super) clauses: FxHashMap<Vec<Lit>, usize>,
    pub(super) var_map: FxHashMap<Var, Var>,
    /// For each `Delete` record, in record order: the drop in the rebuilt checker's
    /// retained-literal count while the record is replayed.
    pub(super) delete_deltas: Vec<usize>,
    pub(super) orbit_blocks: Vec<(usize, crate::certify::QfUfOrbitBlockId)>,
}

pub(super) fn rebuild_owned_introductions_summary(
    snapshot: &QuerySnapshot,
    capture: &super::super::structural_capture::StructuralCapture,
) -> RebuildSummary {
    rebuild_records::<super::super::sat::certificate::NoLrat>(
        snapshot,
        capture,
        UnsatEvidenceLevel::Lemma,
        true,
    )
}

pub(super) fn rebuild_owned_introductions_full_summary<
    P: super::super::sat::certificate::ProofPolicy,
>(
    snapshot: &QuerySnapshot,
    capture: &super::super::structural_capture::StructuralCapture,
    requested: UnsatEvidenceLevel,
) -> RebuildSummary {
    rebuild_records::<P>(snapshot, capture, requested, false)
}

fn rebuild_records<P: super::super::sat::certificate::ProofPolicy>(
    snapshot: &QuerySnapshot,
    capture: &super::super::structural_capture::StructuralCapture,
    requested: UnsatEvidenceLevel,
    consume: bool,
) -> RebuildSummary {
    rebuild_selected_records::<P>(
        snapshot,
        capture,
        &(0..capture.introductions().len()).collect::<Vec<_>>(),
        requested,
        consume,
    )
}

fn rebuild_selected_records<P: super::super::sat::certificate::ProofPolicy>(
    snapshot: &QuerySnapshot,
    capture: &super::super::structural_capture::StructuralCapture,
    selected: &[usize],
    requested: UnsatEvidenceLevel,
    consume: bool,
) -> RebuildSummary {
    try_rebuild_selected_records::<P>(snapshot, capture, selected, requested, consume)
        .unwrap_or_else(|(index, failure)| {
            panic!("rebuilt {:?}: {failure:?}", capture.introductions()[index])
        })
}

fn try_rebuild_selected_records<P: super::super::sat::certificate::ProofPolicy>(
    snapshot: &QuerySnapshot,
    capture: &super::super::structural_capture::StructuralCapture,
    selected: &[usize],
    requested: UnsatEvidenceLevel,
    consume: bool,
) -> Result<RebuildSummary, (usize, Option<crate::certify::CertificateOutcome>)> {
    let _recording = super::super::enable_history_recording();
    use super::super::replay::ReplayBindings;
    use crate::certify::AtomRef;
    let mut rebuilt = CheckingCertificate::<P>::with_level(snapshot, requested);
    let mut storage = Solver::new(super::super::super::theory::NoTheory);
    let limit = capture
        .introductions()
        .iter()
        .filter_map(|recipe| match recipe {
            IntroductionRecipe::Atom { variable, .. } => Some(variable.0),
            _ => None,
        })
        .max()
        .unwrap_or(0);
    while storage.num_vars() <= limit {
        storage.new_var();
    }
    let transaction = storage
        .initialize_empty_retained_for_test(snapshot)
        .unwrap();
    let view = storage
        .checked_selector_view(snapshot, &transaction)
        .unwrap();
    let map = super::super::CurrentCertificateMap::new(view);
    rebuilt.replay_stream = Some(map.stream().clone());
    rebuilt.current_map = Some(map);
    assert!(rebuilt
        .fresh_term(
            snapshot.bool_sort(),
            Operator::BoolConst(false),
            Box::new([])
        )
        .is_some());

    let mut bindings = ReplayBindings::default();
    let mut alias_lits = FxHashMap::default();
    let mut variables = FxHashMap::default();
    let mut delete_deltas = Vec::new();
    let mut orbit_blocks = Vec::new();
    for &index in selected {
        let recipe = &capture.introductions()[index];
        let prepared = bindings
            .prepare(recipe, snapshot, &mut rebuilt.builder)
            .expect("owned record rebuild");
        let step = prepared.step.clone();
        if let CertificateRule::QfUfOrbitRestrictionV1 { restriction, .. } = &step.rule {
            orbit_blocks.push((index, restriction.block));
        }
        if let CertificateRule::SatLiteralAlias { term, literal } = &step.rule {
            alias_lits.insert(*term, Var(literal.variable).lit(!literal.positive));
        }
        let source = match &step.rule {
            CertificateRule::SatRoot { .. } | CertificateRule::SatRootLowering { .. } => {
                Some(ClauseSource::OriginalAssertion)
            }
            CertificateRule::SatDefinition { .. } | CertificateRule::SatDefaultEncoding { .. } => {
                Some(ClauseSource::BooleanDefinition)
            }
            CertificateRule::SatImpliedEquality { .. } => Some(ClauseSource::EqualityLearning),
            CertificateRule::SatProxy { .. } => Some(ClauseSource::ProxyDefinition),
            CertificateRule::SatTermIte { .. } => Some(ClauseSource::TermIteDefinition),
            _ => None,
        };
        let source = source.map(|fallback| {
            capture
                .clauses()
                .iter()
                .find(|clause| clause.record == index)
                .map_or(fallback, |clause| clause.source)
        });
        let orbit = match &step.rule {
            CertificateRule::QfUfOrbitRestrictionV1 { restriction, .. } => Some(
                restriction
                    .clause
                    .iter()
                    .map(|literal| {
                        let positive = match literal.atom {
                            AtomRef::Term(term) => alias_lits[&term],
                            AtomRef::SatVariable(variable) => Var(variable).pos(),
                            AtomRef::Fresh(_) => panic!("unbound fresh orbit atom"),
                        };
                        if literal.positive {
                            positive
                        } else {
                            !positive
                        }
                    })
                    .collect::<Vec<Lit>>(),
            ),
            _ => None,
        };
        let delete_before = matches!(recipe, IntroductionRecipe::Delete { .. })
            .then(|| rebuilt.checker.retained_lrat_literals_for_test());
        let handle = if consume {
            if let Some(source) = source {
                rebuilt.submit_clauses(step, source)
            } else {
                rebuilt.submit(step)
            }
        } else {
            rebuilt.submit(step)
        };
        let Some(handle) = handle else {
            return Err((index, rebuilt.failure));
        };
        if let IntroductionRecipe::Atom { variable, .. } = recipe {
            let dense = rebuilt.schedule_current_variable(*variable).unwrap();
            variables.insert(*variable, Var(dense));
        }
        if let Some(before) = delete_before {
            delete_deltas.push(before - rebuilt.checker.retained_lrat_literals_for_test());
        }
        if consume {
            if let Some(clause) = orbit {
                rebuilt.pending.push_back((
                    AcceptedClauseId::new(handle, 0),
                    ClauseSource::Symmetry,
                    PendingClause::Original(clause),
                ));
            }
            while let Some((_, source, pending)) = rebuilt.pending.front() {
                let source = *source;
                let lits = match pending {
                    PendingClause::Original(lits) => lits.clone(),
                    PendingClause::Encoded(clause) => clause
                        .iter()
                        .map(|literal| Var(literal.variable).lit(!literal.positive))
                        .collect(),
                };
                assert!(rebuilt.before_clause(&lits, source, ArtifactId::LOCAL));
                rebuilt
                    .check_raw_clause(&sat_clause(&lits), &sat_clause(&lits))
                    .unwrap();
            }
        }
        prepared.commit(index, handle, &mut bindings);
        assert!(rebuilt.ready_for_search());
    }
    assert_eq!(
        rebuilt.checker.emitted_step_count() as usize,
        selected.len() + 1
    );
    let mut clauses = FxHashMap::default();
    for (_, clause) in rebuilt.consumed() {
        let dense: Vec<_> = clause
            .iter()
            .map(|lit| variables[&lit.var()].lit(lit.is_negated()))
            .collect();
        *clauses.entry(canonical_clause(&dense)).or_insert(0) += 1;
    }
    Ok(RebuildSummary {
        len: selected.len(),
        emitted: rebuilt.checker.emitted_step_count(),
        live: rebuilt.checker.live_step_count(),
        certified: rebuilt.checker.certified_level(),
        clauses,
        var_map: variables,
        delete_deltas,
        orbit_blocks,
    })
}

#[test]
fn retained_capture_owned_introductions_rederive_after_index_and_mirrors_destroyed() {
    let _recording = super::super::enable_history_recording();
    for script in [
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (xor (not p) q r))(check-sat)",
        "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(assert (= a b))(assert (= (ite true a c) b))(check-sat)",
        "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(assert (= a b))(assert (= (ite true a c) b))(assert (= (ite true a c) a))(check-sat)",
    ] {
        let (_session, snapshot, control) = prepared_script(script);
        let dag = Dag::build(&snapshot, &control).unwrap();
        let mut encoder = capture_encoder(&snapshot, &control, &dag);
        let mut capture = std::mem::take(&mut encoder.solver.certificate.structural_capture);
        assert!(capture.introductions().iter().any(|r|matches!(r,IntroductionRecipe::Alias {..}|IntroductionRecipe::EqualityAlias {..})));
        capture.discard_fresh_index_for_test();
        encoder.solver.certificate.sat_terms.fill(None);
        encoder.solver.certificate.equality_lits.clear();
        drop(encoder);
        assert!(rebuild_owned_introductions::<super::super::sat::certificate::NoLrat>(
            &snapshot, &capture, UnsatEvidenceLevel::Lemma
        ) > 3);
    }
}

fn capture_encoder<'a>(
    snapshot: &'a QuerySnapshot,
    control: &'a CheckControl,
    dag: &'a Dag,
) -> Encoder<'a, RetainedCheckingCertificate<'a>> {
    let mut encoder = checked_producer_with_retention::<
        super::super::super::retained::RetainedTables,
    >(snapshot, control, dag);
    encoder.encode(control).unwrap();
    assert!(encoder.solver.certificate.ready_for_search());
    assert!(encoder.solver.certificate.failure.is_none());
    encoder
}

#[test]
fn retained_capture_fresh_owner_ignores_real_retained_projection() {
    let (_session, snapshot, control) =
        prepared_script("(set-logic QF_UF)(declare-const p Bool)(assert p)(check-sat)");
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = checked_retained_producer(&snapshot, &control, &dag);
    encoder.encode(&control).unwrap();
    assert!(encoder.solver.certificate.ready_for_search());
    assert!(
        CaptureStorage::introductions(&encoder.solver.certificate.structural_capture).is_empty()
    );
}

#[test]
fn retained_capture_local_truth_is_owned_structure() {
    let (_session, snapshot, control) =
        prepared_script("(set-logic QF_UF)(declare-const p Bool)(assert p)(check-sat)");
    let dag = Dag::build(&snapshot, &control).unwrap();
    let encoder = capture_encoder(&snapshot, &control, &dag);
    assert!(encoder
        .solver
        .certificate
        .structural_capture
        .introductions()
        .contains(&IntroductionRecipe::Term {
            sort: snapshot.bool_sort(),
            operator: Operator::BoolConst(true),
            arguments: Box::new([]),
        }));
}

#[test]
fn retained_capture_atom_keeps_physical_identity_before_dense_translation() {
    let (_session, snapshot, control) =
        prepared_script("(set-logic QF_UF)(declare-const p Bool)(assert p)(check-sat)");
    let dag = Dag::build(&snapshot, &control).unwrap();
    let encoder = capture_encoder(&snapshot, &control, &dag);
    let root = snapshot.assertions()[0].term;
    let (physical, _) = encoder
        .solver
        .certificate
        .sat_terms
        .iter()
        .enumerate()
        .find(|(_, term)| **term == Some((TermRef::Original(root), true)))
        .unwrap();
    assert!(physical >= 17);
    let dense = encoder
        .solver
        .certificate
        .project_literal(Var(physical as u32).pos().into())
        .unwrap()
        .unwrap();
    assert_ne!(dense.variable, physical as u32);
    assert!(encoder
        .solver
        .certificate
        .structural_capture
        .introductions()
        .contains(&IntroductionRecipe::Atom {
            variable: Var(physical as u32),
            term: CapturedTerm::Original(snapshot.ir_id(root).unwrap()),
        }));
}

#[test]
fn retained_capture_alias_and_shared_arguments_keep_order_sign_and_multiplicity() {
    let (_session, snapshot, control) = prepared_script(
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (xor (not p) q r))(check-sat)",
    );
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = capture_encoder(&snapshot, &control, &dag);
    let root = snapshot.assertions()[0].term;
    let args = &snapshot.term(root).unwrap().arguments;
    let inner = args[0];
    let first = &snapshot.term(inner).unwrap().arguments;
    let p = snapshot.term(first[0]).unwrap().arguments[0];
    let p = CapturedTerm::Original(snapshot.ir_id(p).unwrap());
    let q = CapturedTerm::Original(snapshot.ir_id(first[1]).unwrap());
    let r = CapturedTerm::Original(snapshot.ir_id(args[1]).unwrap());
    let capture = encoder
        .solver
        .certificate
        .structural_capture
        .introductions();
    let not_key = capture
        .iter()
        .position(|recipe| {
            *recipe
                == IntroductionRecipe::Term {
                    sort: snapshot.bool_sort(),
                    operator: Operator::Not,
                    arguments: Box::new([p]),
                }
        })
        .expect("real negated operand introduction");
    let _first_key = capture
        .iter()
        .position(|recipe| {
            *recipe
                == IntroductionRecipe::Term {
                    sort: snapshot.bool_sort(),
                    operator: Operator::Xor,
                    arguments: Box::new([CapturedTerm::Derived(not_key), q]),
                }
        })
        .expect("real first XOR auxiliary");
    assert!(capture.contains(&IntroductionRecipe::Term {
        sort: snapshot.bool_sort(),
        operator: Operator::Xor,
        arguments: Box::new([CapturedTerm::Original(snapshot.ir_id(inner).unwrap()), r]),
    }));
    let p_variable = capture
        .iter()
        .find_map(|recipe| match recipe {
            IntroductionRecipe::Atom { variable, term } if *term == p => Some(*variable),
            _ => None,
        })
        .unwrap();
    assert!(capture.contains(&IntroductionRecipe::Alias {
        term: CapturedTerm::Derived(not_key),
        literal: p_variable.neg(),
    }));
    let stable = format!("{capture:?}");
    encoder.solver.certificate.sat_terms.fill(None);
    encoder.solver.certificate.equality_lits.clear();
    assert_eq!(
        format!(
            "{:?}",
            encoder
                .solver
                .certificate
                .structural_capture
                .introductions()
        ),
        stable,
    );
}

#[test]
fn retained_capture_equality_atoms_aliases_and_reflexivity_use_real_encoder() {
    let (_session, snapshot, control) = prepared_script(
        "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(assert (= a b))(assert (= (ite true a c) b))(assert (= (ite true a c) a))(check-sat)",
    );
    let dag = Dag::build(&snapshot, &control).unwrap();
    let encoder = capture_encoder(&snapshot, &control, &dag);
    let pair = |i: usize| {
        let args = &snapshot
            .term(snapshot.assertions()[i].term)
            .unwrap()
            .arguments;
        (
            CapturedTerm::Original(snapshot.ir_id(args[0]).unwrap()),
            CapturedTerm::Original(snapshot.ir_id(args[1]).unwrap()),
        )
    };
    let binding = encoder.equalities.values().next().unwrap();
    let a = CapturedTerm::Original(snapshot.ir_id(dag.node(binding.terms.0).term).unwrap());
    let b = CapturedTerm::Original(snapshot.ir_id(dag.node(binding.terms.1).term).unwrap());
    let capture = encoder
        .solver
        .certificate
        .structural_capture
        .introductions();
    let variable = capture
        .iter()
        .find_map(|recipe| match recipe {
            IntroductionRecipe::EqualityAtom {
                variable,
                left,
                right,
            } if *left == a && *right == b => Some(*variable),
            _ => None,
        })
        .expect("real equality atom");
    let (left, right) = if (a, b) == pair(0) { pair(1) } else { pair(0) };
    assert!(capture.contains(&IntroductionRecipe::EqualityAlias {
        left,
        right,
        literal: variable.pos(),
    }));
    let (left, right) = pair(2);
    assert!(capture.contains(&IntroductionRecipe::ReflexiveEquality {
        left,
        right,
        literal: encoder.true_lit,
    }));
}

#[test]
fn retained_capture_fresh_checked_owner_keeps_capture_empty() {
    let (_session, snapshot, control) =
        prepared_script("(set-logic QF_UF)(declare-const p Bool)(assert p)(check-sat)");
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut certificate = CheckingCertificate::new(&snapshot);
    certificate.control = Some(&control);
    let mut encoder = Encoder::new_with_certificate(&snapshot, &dag, certificate)
        .unwrap_or_else(|_| panic!("fresh encoding"));
    encoder.encode(&control).unwrap();
    assert!(encoder.solver.certificate.ready_for_search());
    assert!(
        CaptureStorage::introductions(&encoder.solver.certificate.structural_capture).is_empty()
    );
}

#[test]
fn retained_capture_rejected_atom_commits_no_structure() {
    let (_session, snapshot, control) =
        prepared_script("(set-logic QF_UF)(declare-const p Bool)(assert p)(check-sat)");
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = capture_encoder(&snapshot, &control, &dag);
    let sink = &mut encoder.solver.certificate;
    let before = format!("{:?}", sink.structural_capture.introductions());
    assert!(!sink.atom(
        TermRef::Original(snapshot.assertions()[0].term),
        Var(0).pos()
    ));
    assert!(sink.symmetry_failure().unwrap().is_rejected());
    assert_eq!(
        format!("{:?}", sink.structural_capture.introductions()),
        before
    );
    assert_eq!(sink.structural_capture.failure(), None);
}

#[test]
fn retained_capture_natural_checker_rejection_commits_no_structure() {
    let (_session, snapshot, control) =
        prepared_script("(set-logic QF_UF)(declare-const p Bool)(assert p)(check-sat)");
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = capture_encoder(&snapshot, &control, &dag);
    let sink = &mut encoder.solver.certificate;
    let before = format!("{:?}", sink.structural_capture.introductions());
    assert!(sink
        .fresh_boolean(
            &snapshot,
            FreshBoolean {
                operator: Operator::Not,
                arguments: Box::new([]),
            },
        )
        .is_none());
    assert!(sink.symmetry_failure().unwrap().is_rejected());
    assert_eq!(
        format!("{:?}", sink.structural_capture.introductions()),
        before
    );
    assert_eq!(sink.structural_capture.failure(), None);
}

#[test]
fn retained_capture_direct_stop_commits_no_structure_and_revokes_owner() {
    use crate::check_control::{ResourceKind, StopReason};
    let (_session, snapshot, control) =
        prepared_script("(set-logic QF_UF)(declare-const p Bool)(assert p)(check-sat)");
    let dag = Dag::build(&snapshot, &control).unwrap();
    let next_control = CheckControl::new(&crate::query::CheckLimits::default());
    let mut encoder = capture_encoder(&snapshot, &control, &dag);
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
    let sink = &mut encoder.solver.certificate;
    let before = format!("{:?}", sink.structural_capture.introductions());
    let stopped = StopReason::ResourceExhausted(ResourceKind::Steps);
    assert_eq!(control.exhaust(ResourceKind::Steps), Err(stopped));
    assert!(sink
        .fresh_boolean(
            &snapshot,
            FreshBoolean {
                operator: Operator::Not,
                arguments: Box::new([TermRef::Original(snapshot.assertions()[0].term)]),
            }
        )
        .is_none());
    assert_eq!(sink.stopped, Some(stopped));
    assert!(sink.failure.is_none());
    assert_eq!(
        format!("{:?}", sink.structural_capture.introductions()),
        before
    );
    assert_eq!(sink.structural_capture.failure(), None);
    assert!(encoder
        .engine
        .0
        .prepare_transaction(&snapshot, &transaction, &control)
        .is_err());
    assert!(!encoder.solver.certificate.ready_for_search());
    let mut replacement =
        RetainedCheckingCertificate::with_level(&snapshot, UnsatEvidenceLevel::Lemma);
    replacement.control = Some(&next_control);
    replacement.bind_current_map(view).unwrap();
    assert!(replacement.ready_for_search());
    encoder.solver.certificate = replacement;
    assert!(matches!(
        encoder
            .engine
            .0
            .prepare_transaction(&snapshot, &transaction, &next_control),
        Err(sat::transport::RetainedTransportError::Preparation(
            crate::engine::retained::RetainedPreparationError::Aborted(
                crate::engine::retained::RetainedAbort::FailedOwner
            )
        ))
    ));
    assert!(!encoder.solver.certificate.ready_for_search());
}

#[test]
fn retained_capture_missing_fresh_parent_revokes_real_sink() {
    use crate::engine::retained::ReplayIncompatibility;
    let (_session, snapshot, control) =
        prepared_script("(set-logic QF_UF)(declare-const p Bool)(assert p)(check-sat)");
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = capture_encoder(&snapshot, &control, &dag);
    let sink = &mut encoder.solver.certificate;
    let (physical, _) = sink
        .sat_terms
        .iter()
        .enumerate()
        .find(|(_, term)| **term == Some((TermRef::Original(snapshot.assertions()[0].term), true)))
        .unwrap();
    let not_p = sink
        .literal_term(&snapshot, Var(physical as u32).neg())
        .unwrap();
    let before = format!("{:?}", sink.structural_capture.introductions());
    sink.structural_capture.discard_fresh_index_for_test();
    assert!(sink
        .fresh_boolean(
            &snapshot,
            FreshBoolean {
                operator: Operator::Not,
                arguments: Box::new([not_p]),
            }
        )
        .is_none());
    assert_eq!(
        sink.structural_capture.failure(),
        Some(ReplayIncompatibility::MissingRecipe)
    );
    assert!(sink.failed());
    assert!(!sink.ready_for_search());
    assert_eq!(
        format!("{:?}", sink.structural_capture.introductions()),
        before
    );
    let emitted = sink.checker.emitted_step_count();
    assert!(!sink.alias(not_p, Var(physical as u32).neg()));
    assert_eq!(sink.checker.emitted_step_count(), emitted);
    let transaction = sink.current_map.as_ref().unwrap().transaction().clone();
    let view = encoder
        .solver
        .checked_selector_view(&snapshot, &transaction)
        .unwrap();
    assert!(matches!(
        encoder
            .engine
            .0
            .prepare_transaction(&snapshot, &transaction, &control),
        Err(sat::transport::RetainedTransportError::Preparation(
            crate::engine::retained::RetainedPreparationError::Rejected(
                crate::engine::retained::ReuseRejection::CheckedReplay(
                    ReplayIncompatibility::MissingRecipe
                )
            )
        ))
    ));
    let mut replacement =
        RetainedCheckingCertificate::with_level(&snapshot, UnsatEvidenceLevel::Lemma);
    replacement.control = Some(&control);
    replacement.bind_current_map(view).unwrap();
    assert!(replacement.ready_for_search());
    encoder.solver.certificate = replacement;
    assert!(matches!(
        encoder
            .engine
            .0
            .prepare_transaction(&snapshot, &transaction, &control),
        Err(sat::transport::RetainedTransportError::Preparation(
            crate::engine::retained::RetainedPreparationError::Aborted(
                crate::engine::retained::RetainedAbort::FailedOwner
            )
        ))
    ));
    assert!(!encoder.solver.certificate.ready_for_search());
}

#[test]
fn retained_capture_shared_fresh_arguments_preserve_exact_multiplicity() {
    let (_session, snapshot, control) =
        prepared_script("(set-logic QF_UF)(declare-const p Bool)(assert p)(check-sat)");
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = capture_encoder(&snapshot, &control, &dag);
    let sink = &mut encoder.solver.certificate;
    let (physical, _) = sink
        .sat_terms
        .iter()
        .enumerate()
        .find(|(_, term)| **term == Some((TermRef::Original(snapshot.assertions()[0].term), true)))
        .unwrap();
    let negated = sink
        .literal_term(&snapshot, Var(physical as u32).neg())
        .unwrap();
    let key = sink
        .structural_capture
        .introductions()
        .iter()
        .position(|recipe| {
            *recipe
                == IntroductionRecipe::Term {
                    sort: snapshot.bool_sort(),
                    operator: Operator::Not,
                    arguments: Box::new([CapturedTerm::Original(
                        snapshot.ir_id(snapshot.assertions()[0].term).unwrap(),
                    )]),
                }
        })
        .unwrap();
    assert!(sink
        .fresh_boolean(
            &snapshot,
            FreshBoolean {
                operator: Operator::And,
                arguments: Box::new([negated, negated]),
            }
        )
        .is_some());
    assert!(sink
        .structural_capture
        .introductions()
        .contains(&IntroductionRecipe::Term {
            sort: snapshot.bool_sort(),
            operator: Operator::And,
            arguments: Box::new([CapturedTerm::Derived(key), CapturedTerm::Derived(key)]),
        }));
}

#[test]
fn retained_capture_foreign_source_revokes_real_sink_without_committing() {
    use crate::engine::retained::ReplayIncompatibility;
    let script = "(set-logic QF_UF)(declare-const p Bool)(assert p)(check-sat)";
    let (_session, snapshot, control) = prepared_script(script);
    let (_other, foreign, _) = prepared_script(script);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = capture_encoder(&snapshot, &control, &dag);
    let sink = &mut encoder.solver.certificate;
    let before = format!("{:?}", sink.structural_capture.introductions());
    sink.capture_source = &foreign;
    assert!(sink
        .fresh_boolean(
            &snapshot,
            FreshBoolean {
                operator: Operator::Not,
                arguments: Box::new([TermRef::Original(snapshot.assertions()[0].term)]),
            }
        )
        .is_none());
    assert_eq!(
        sink.structural_capture.failure(),
        Some(ReplayIncompatibility::AlienRecipe)
    );
    assert!(sink.failed());
    assert!(!sink.ready_for_search());
    assert_eq!(
        format!("{:?}", sink.structural_capture.introductions()),
        before
    );

    let transaction = sink.current_map.as_ref().unwrap().transaction().clone();
    let view = encoder
        .solver
        .checked_selector_view(&snapshot, &transaction)
        .unwrap();
    assert!(matches!(
        encoder
            .engine
            .0
            .prepare_transaction(&snapshot, &transaction, &control),
        Err(sat::transport::RetainedTransportError::Preparation(
            crate::engine::retained::RetainedPreparationError::Rejected(
                crate::engine::retained::ReuseRejection::CheckedReplay(
                    ReplayIncompatibility::AlienRecipe
                )
            )
        ))
    ));
    assert!(!encoder.solver.certificate.ready_for_search());
    let mut replacement =
        RetainedCheckingCertificate::with_level(&snapshot, UnsatEvidenceLevel::Lemma);
    replacement.control = Some(&control);
    replacement.bind_current_map(view).unwrap();
    assert!(replacement.ready_for_search());
    encoder.solver.certificate = replacement;
    assert!(matches!(
        encoder
            .engine
            .0
            .prepare_transaction(&snapshot, &transaction, &control),
        Err(sat::transport::RetainedTransportError::Preparation(
            crate::engine::retained::RetainedPreparationError::Aborted(
                crate::engine::retained::RetainedAbort::FailedOwner
            )
        ))
    ));
    assert!(!encoder.solver.certificate.ready_for_search());
}

#[test]
fn retained_capture_stop_during_ancestry_finishes_as_that_stop() {
    use crate::check_control::StopReason;
    use crate::engine::sat::certificate::AttachmentSink;
    use std::cell::Cell;
    use std::rc::Rc;
    use std::time::{Duration, Instant};
    // Poll-count set-up copied from retained_driver_purge_stop_and_unwind_drop_owner.
    // With this script the stop at poll 32 fires inside the ancestry capture: the
    // clause artifact is not committed, whereas the same control at poll 34 is
    // after the commit.
    let script =
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert (or p q))(check-sat)";
    let (_session, snapshot, _default) = prepared_script(script);
    let stop_at = 32usize;
    let polls = Rc::new(Cell::new(0));
    let control = CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(Duration::from_secs(1)),
            ..CheckLimits::default()
        },
        {
            let polls = polls.clone();
            move || {
                let n = polls.get() + 1;
                polls.set(n);
                if n >= stop_at {
                    Duration::from_secs(1)
                } else {
                    Duration::ZERO
                }
            }
        },
    );
    let dag = Dag::build(&snapshot, &control).unwrap();
    let encoder = checked_producer_with_retention::<crate::engine::retained::RetainedTables>(
        &snapshot, &control, &dag,
    );
    let artifacts_before = encoder
        .solver
        .certificate
        .structural_capture
        .artifacts()
        .len();
    let (answer, sink) = solve_with_encoder(
        &snapshot,
        &control,
        &mut EngineStats::default(),
        encoder,
        &mut Instant::now(),
    );
    // No capture record is committed for the interrupted step.
    assert_eq!(
        sink.structural_capture.artifacts().len(),
        artifacts_before,
        "no capture record is committed for the interrupted step"
    );
    // The sink is failed.
    assert!(
        sink.failed(),
        "the sink is failed after the stop during capture"
    );
    // The sink records the control's stop reason.
    assert_eq!(
        sink.attachment_stop(),
        Some(StopReason::TimedOut),
        "the sink records the injected stop reason"
    );
    // A following check on a fresh encoder with the same script succeeds.
    let (_session2, snapshot2, control2) = prepared_script(script);
    let dag2 = Dag::build(&snapshot2, &control2).unwrap();
    let fresh = capture_encoder(&snapshot2, &control2, &dag2);
    assert!(
        fresh.solver.certificate.ready_for_search(),
        "a fresh encoder with the same script is ready for search"
    );
    // The SAT core carries the interruption out as an artifact error; the certificate's
    // finish reports the recorded stop, as it does for a stop inside a submission.
    assert!(matches!(
        answer,
        EngineAnswer::Rejected(crate::engine::artifact::ArtifactError::InvalidRetainedContext)
    ));
    assert!(matches!(
        sink.finish_answer(answer).0,
        EngineAnswer::Stopped(StopReason::TimedOut)
    ));
}

#[test]
fn retained_capture_fence_still_refuses_retained_check_with_captured_structure() {
    use crate::engine::retained::{RetainedAbort, RetainedPreparationError};
    use crate::engine::sat::certificate::AttachmentSink;
    let (_session, snapshot, control) = prepared_script(
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (xor (not p) q r))(check-sat)",
    );
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = capture_encoder(&snapshot, &control, &dag);
    let capture = &encoder.solver.certificate.structural_capture;
    assert!(!capture.introductions().is_empty());
    assert!(encoder.solver.certificate.ready_for_search());
    assert_eq!(encoder.solver.certificate.failure, None);
    assert!(capture.failure().is_none());
    assert!(encoder.solver.certificate.preflight_replay_policy().is_ok());
    let next_control = CheckControl::new(&crate::query::CheckLimits::default());
    assert!(matches!(
        encoder
            .solver
            .begin_retained_check(&snapshot, &next_control),
        Err(RetainedPreparationError::Aborted(
            RetainedAbort::FailedOwner
        ))
    ));
    assert_eq!(encoder.solver.certificate.failure, None);
    assert!(encoder
        .solver
        .certificate
        .structural_capture
        .failure()
        .is_none());
}

#[test]
fn retained_capture_clause_artifact_error_labels_invalid_recipe() {
    use crate::engine::artifact::{ArtifactError, ArtifactRegistry};
    use crate::engine::retained::ReplayIncompatibility;
    use crate::engine::sat::certificate::ProofPolicy;
    let (_session, snapshot, control) =
        prepared_script("(set-logic QF_UF)(declare-const p Bool)(assert p)(check-sat)");
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = capture_encoder(&snapshot, &control, &dag);
    let artifact = encoder.assertion_artifacts[0];
    let sink = &mut encoder.solver.certificate;
    let before = format!("{:?}", sink.structural_capture.introductions());
    sink.structural_capture.discard_fresh_index_for_test();
    let registry = ArtifactRegistry::default();
    assert!(matches!(
        ProofPolicy::capture_clause_artifact(sink, artifact, &registry),
        Err(ArtifactError::UnknownArtifactId(id)) if id == artifact.raw()
    ));
    assert_eq!(
        sink.structural_capture.failure(),
        Some(ReplayIncompatibility::InvalidRecipe)
    );
    assert!(sink.failed());
    assert!(!sink.ready_for_search());
    assert_eq!(
        format!("{:?}", sink.structural_capture.introductions()),
        before
    );
    let transaction = sink.current_map.as_ref().unwrap().transaction().clone();
    assert!(matches!(
        encoder
            .engine
            .0
            .prepare_transaction(&snapshot, &transaction, &control),
        Err(sat::transport::RetainedTransportError::Preparation(
            crate::engine::retained::RetainedPreparationError::Rejected(
                crate::engine::retained::ReuseRejection::CheckedReplay(
                    ReplayIncompatibility::InvalidRecipe
                )
            )
        ))
    ));
}

#[test]
fn retained_capture_stop_sweep_finishes_as_that_stop_at_every_poll() {
    use crate::check_control::StopReason;
    use crate::engine::artifact::ArtifactError;
    use crate::engine::sat::certificate::AttachmentSink;
    use std::cell::Cell;
    use std::collections::BTreeMap;
    use std::rc::Rc;
    use std::time::{Duration, Instant};

    // First script: the one of
    // retained_capture_stop_during_ancestry_finishes_as_that_stop
    // (structural_capture_tests.rs:971), where the stop at poll 32 fires inside the
    // ancestry capture. Second: the definition script of
    // retained_capture_definition_bodies_equal_real_consumed_bodies
    // (structural_capture_tests.rs:126), whose retained capture records definition
    // introductions and several clauses.
    for script in [
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert (or p q))(check-sat)",
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (= (and p q) r))(check-sat)",
    ] {
        // Step 1: the counting run — every poll is counted, the timeout is never
        // reached.
        let (_session, snapshot, _default) = prepared_script(script);
        let polls = Rc::new(Cell::new(0));
        let counting = CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::from_secs(1)),
                ..CheckLimits::default()
            },
            {
                let polls = polls.clone();
                move || {
                    polls.set(polls.get() + 1);
                    Duration::ZERO
                }
            },
        );
        let dag = Dag::build(&snapshot, &counting).unwrap();
        let encoder = match cap_stop_producer_with_retention(&snapshot, &counting, &dag) {
            Ok(encoder) => encoder,
            Err(certificate) => panic!(
                "the counting run stops during construction: stop={:?} failed={}",
                certificate.attachment_stop(),
                certificate.failed()
            ),
        };
        let (answer, sink) = solve_with_encoder(
            &snapshot,
            &counting,
            &mut EngineStats::default(),
            encoder,
            &mut Instant::now(),
        );
        assert!(
            matches!(answer, EngineAnswer::Sat(_) | EngineAnswer::Unsat(_)),
            "the counting run of {script} answers {}",
            cap_stop_answer_detail(&answer)
        );
        assert!(
            !sink.structural_capture.clauses().is_empty(),
            "the counting run of {script} captures at least one clause"
        );
        assert!(
            !sink.structural_capture.artifacts().is_empty(),
            "the counting run of {script} captures at least one owned artifact"
        );
        let counting_total = polls.get();
        let counting_kind = cap_stop_answer_detail(&sink.finish_answer(answer).0);
        let counting_intros = sink.structural_capture.introductions().len();
        let counting_clauses = sink.structural_capture.clauses().len();
        assert!(counting_total > 0);
        println!("CAP-STOP {script}: total polls {counting_total}");

        // Step 2: the sweep — the check times out at clock call n, for every
        // n in 1..=total.
        let mut raw_tally: BTreeMap<String, usize> = BTreeMap::new();
        let mut hook_stops = 0usize;
        let mut construction_stops = 0usize;
        let mut not_stopped = Vec::new();
        for n in 1..=counting_total {
            let (_session, snapshot, _default) = prepared_script(script);
            let polls = Rc::new(Cell::new(0));
            let control = CheckControl::with_test_clock(
                &CheckLimits {
                    timeout: Some(Duration::from_secs(1)),
                    ..CheckLimits::default()
                },
                {
                    let polls = polls.clone();
                    let stop_at = n;
                    move || {
                        let call = polls.get() + 1;
                        polls.set(call);
                        if call >= stop_at {
                            Duration::from_secs(1)
                        } else {
                            Duration::ZERO
                        }
                    }
                },
            );
            let dag = match Dag::build(&snapshot, &control) {
                Ok(dag) => dag,
                Err(StopReason::TimedOut) => continue,
                Err(reason) => {
                    not_stopped.push((n, format!("Dag::build -> {reason:?}")));
                    continue;
                }
            };
            let built = cap_stop_producer_with_retention(&snapshot, &control, &dag);
            let encoder = match built {
                Ok(encoder) => encoder,
                Err(certificate) => {
                    // The stop fires while the encoder is built: the caller gets
                    // the certificate back with the stop attached and no
                    // failure recorded.
                    construction_stops += 1;
                    assert!(
                        certificate.failed()
                            && certificate.attachment_stop() == Some(StopReason::TimedOut),
                        "{script}: poll {n}: the construction stop is recorded on the \
                         certificate (failed={}, stop={:?})",
                        certificate.failed(),
                        certificate.attachment_stop()
                    );
                    let finished = certificate.finish_answer(EngineAnswer::Incomplete).0;
                    if !matches!(finished, EngineAnswer::Stopped(StopReason::TimedOut)) {
                        not_stopped.push((
                            n,
                            format!(
                                "construction stop: finished={}",
                                cap_stop_answer_detail(&finished)
                            ),
                        ));
                    }
                    continue;
                }
            };
            let (answer, sink) = solve_with_encoder(
                &snapshot,
                &control,
                &mut EngineStats::default(),
                encoder,
                &mut Instant::now(),
            );
            let raw = cap_stop_answer_detail(&answer);
            *raw_tally.entry(raw.clone()).or_default() += 1;
            // Step 3: a stop inside the capture hook reaches the caller as the raw
            // artifact error with the stop attached to the sink.
            if matches!(
                answer,
                EngineAnswer::Rejected(ArtifactError::InvalidRetainedContext)
            ) && sink.attachment_stop() == Some(StopReason::TimedOut)
            {
                hook_stops += 1;
            }
            // Step 4: per stopped run.
            if !matches!(answer, EngineAnswer::Stopped(_)) {
                assert!(
                    sink.failed(),
                    "{script}: poll {n}: the sink is failed for {raw}"
                );
            }
            let intros = sink.structural_capture.introductions().len();
            for clause in sink.structural_capture.clauses() {
                assert!(
                    clause.record < intros,
                    "{script}: poll {n}: captured clause record {} is not below \
                     introductions {intros}",
                    clause.record
                );
            }
            let finished = sink.finish_answer(answer).0;
            if !matches!(finished, EngineAnswer::Stopped(StopReason::TimedOut)) {
                not_stopped.push((
                    n,
                    format!("raw={raw} finished={}", cap_stop_answer_detail(&finished)),
                ));
            }
        }
        println!("CAP-STOP {script}: raw answer variants {raw_tally:?}");
        println!("CAP-STOP {script}: stops inside the capture hook {hook_stops}");
        println!("CAP-STOP {script}: stops inside encoder construction {construction_stops}");
        assert!(
            hook_stops >= 1,
            "{script}: the sweep never stopped inside the capture hook"
        );
        assert!(
            not_stopped.is_empty(),
            "{script}: the finished answer was not the stop at: {not_stopped:?}"
        );

        // Step 5: recovery — a fresh encoder with an ordinary control.
        let (_session, snapshot, control) = prepared_script(script);
        let dag = Dag::build(&snapshot, &control).unwrap();
        let encoder = match cap_stop_producer_with_retention(&snapshot, &control, &dag) {
            Ok(encoder) => encoder,
            Err(certificate) => panic!(
                "the recovered run stops during construction: stop={:?} failed={}",
                certificate.attachment_stop(),
                certificate.failed()
            ),
        };
        let (answer, sink) = solve_with_encoder(
            &snapshot,
            &control,
            &mut EngineStats::default(),
            encoder,
            &mut Instant::now(),
        );
        assert_eq!(
            cap_stop_answer_detail(&sink.finish_answer(answer).0),
            counting_kind,
            "{script}: the recovered run answers with the counting run's kind"
        );
        assert_eq!(
            sink.structural_capture.introductions().len(),
            counting_intros,
            "{script}: the recovered run captures the counting run's introductions"
        );
        assert_eq!(
            sink.structural_capture.clauses().len(),
            counting_clauses,
            "{script}: the recovered run captures the counting run's clauses"
        );
    }
}

fn cap_stop_answer_detail<F>(answer: &EngineAnswer<F>) -> String {
    match answer {
        EngineAnswer::Sat(_) => "Sat".to_owned(),
        EngineAnswer::Unsat(_) => "Unsat".to_owned(),
        EngineAnswer::Rejected(error) => format!("Rejected({error:?})"),
        EngineAnswer::Stopped(reason) => format!("Stopped({reason:?})"),
        EngineAnswer::Incomplete => "Incomplete".to_owned(),
        EngineAnswer::CertificateFailure(_) => "CertificateFailure".to_owned(),
    }
}

// Mirrors checked_producer_with_retention (retained_producer_tests.rs:9-31),
// except a stop during construction returns the certificate instead of
// panicking.
fn cap_stop_producer_with_retention<'a>(
    snapshot: &'a QuerySnapshot,
    control: &'a CheckControl,
    dag: &'a Dag,
) -> Result<Encoder<'a, RetainedCheckingCertificate<'a>>, Box<RetainedCheckingCertificate<'a>>> {
    let mut certificate = CheckingCertificate::<
        sat::certificate::NoLrat,
        crate::engine::retained::RetainedTables,
    >::with_level(snapshot, UnsatEvidenceLevel::Lemma);
    certificate.control = Some(control);
    let mut solver = Solver::new_with_certificate(TheoryHub::new_uf_only(), certificate);
    let Ok(transaction) = solver.initialize_empty_retained_for_test(snapshot) else {
        return Err(Box::new(solver.certificate));
    };
    while solver.num_vars() < 17 {
        let var = solver.new_var();
        solver.freeze_var(var);
    }
    let Ok(view) = solver.checked_selector_view(snapshot, &transaction) else {
        return Err(Box::new(solver.certificate));
    };
    let Ok(()) = solver.certificate.bind_current_map(view) else {
        return Err(Box::new(solver.certificate));
    };
    Encoder::new_with_solver(snapshot, dag, solver).map_err(Box::new)
}

mod replay_tests {
    include!("replay_tests.rs");
}

mod retained_expiring_selector_tests {
    include!("retained_expiring_selector_tests.rs");
}

mod replay_plan_tests {
    include!("replay_plan_tests.rs");
}

mod replay_plan_pin_tests {
    include!("replay_plan_pin_tests.rs");
}

pub(super) mod replay_approval_tests {
    include!("replay_approval_tests.rs");
}

mod replay_compatibility_tests {
    include!("replay_compatibility_tests.rs");
}

mod replay_compatibility_pin_tests {
    include!("replay_compatibility_pin_tests.rs");
}

mod structural_recapture_tests {
    include!("structural_recapture_tests.rs");
}

mod retirement_continuation_tests {
    include!("retirement_continuation_tests.rs");
}

mod structural_recapture_pin_tests {
    include!("structural_recapture_pin_tests.rs");
}

mod retention_reference_tests {
    include!("retention_reference_tests.rs");
}

mod retention_fingerprint_tests {
    include!("retention_fingerprint_tests.rs");
}

mod retention_differential_tests {
    include!("retention_differential_tests.rs");
}

mod structural_recapture_norm_pin_tests {
    include!("structural_recapture_norm_pin_tests.rs");
}

mod retention_release_tests {
    include!("retention_release_tests.rs");
}
mod pop_original_lifetime_tests {
    include!("pop_original_lifetime_tests.rs");
}
