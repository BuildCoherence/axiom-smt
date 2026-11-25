use super::*;
use crate::certify::StepId;
use crate::engine::encode::tests::prepared_script;

const SUPPORT_SCRIPT: &str =
    "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert (or p q))(assert p)(check-sat)";

fn retaining_producer<'a>(
    snapshot: &'a QuerySnapshot,
    control: &'a CheckControl,
    dag: &'a Dag,
) -> Encoder<'a, RetainedCheckingCertificate<'a>> {
    let mut certificate =
        RetainedCheckingCertificate::with_level(snapshot, UnsatEvidenceLevel::Lemma);
    certificate.control = Some(control);
    let mut solver = Solver::new_with_certificate(TheoryHub::new_uf_only(), certificate);
    let transaction = solver.initialize_empty_retained_for_test(snapshot).unwrap();
    while solver.num_vars() < 17 {
        let variable = solver.new_var();
        solver.freeze_var(variable);
    }
    let view = solver
        .checked_selector_view(snapshot, &transaction)
        .unwrap();
    solver.certificate.bind_current_map(view).unwrap();
    Encoder::new_with_solver(snapshot, dag, solver)
        .unwrap_or_else(|_| panic!("retaining encoder must initialize"))
}

fn handle(index: u32) -> AcceptedStepId {
    AcceptedStepId::new(1, StepId::new(index))
}

fn definition(term: TermRef, direction: DefinitionDirection, default: bool) -> CertificateRule {
    let mut clauses = Vec::new();
    if direction != DefinitionDirection::Reverse {
        clauses.push(sat_clause(&[Var(0).neg(), Var(1).pos(), Var(2).pos()]));
    }
    if direction != DefinitionDirection::Forward {
        clauses.push(sat_clause(&[Var(0).pos(), Var(1).neg()]));
        clauses.push(sat_clause(&[Var(0).pos(), Var(2).neg()]));
    }
    if default {
        CertificateRule::SatDefaultEncoding {
            term,
            literal: SatLiteral {
                variable: 0,
                positive: true,
            },
            direction,
            auxiliaries: Box::new([]),
            clauses: clauses.into_boxed_slice(),
            scope: ScopeId::FULL,
        }
    } else {
        CertificateRule::SatDefinition {
            variable: 0,
            term,
            direction,
            auxiliaries: Box::new([]),
            clauses: clauses.into_boxed_slice(),
            scope: ScopeId::FULL,
        }
    }
}

fn admit(approval: &mut ReplayApproval, handle: AcceptedStepId, count: u32) {
    for ordinal in 0..count {
        approval.pending_native_clause(AcceptedClauseId::new(handle, ordinal));
        approval.finish_native_clause(true);
    }
}

#[test]
fn encoding_support_requires_every_current_output() {
    let (_session, snapshot, _control) = prepared_script(SUPPORT_SCRIPT);
    let term = TermRef::Original(snapshot.assertions()[0].term);
    let mut approval = ReplayApproval::default();
    approval.record_encoding(
        &definition(term, DefinitionDirection::Reverse, false),
        handle(0),
    );
    assert!(!approval.formula_supported(term, Var(0).pos(), NEG, false));
    admit(&mut approval, handle(1), 2);
    assert!(!approval.formula_supported(term, Var(0).pos(), NEG, false));
    admit(&mut approval, handle(0), 1);
    assert!(!approval.formula_supported(term, Var(0).pos(), NEG, false));
    approval.pending_native_clause(AcceptedClauseId::new(handle(0), 1));
    approval.finish_native_clause(true);
    assert!(approval.formula_supported(term, Var(0).pos(), NEG, false));
    assert!(!approval.formula_supported(term, Var(0).neg(), NEG, false));
    assert!(!approval.formula_supported(
        TermRef::Original(snapshot.assertions()[1].term),
        Var(0).pos(),
        NEG,
        false,
    ));
}

#[test]
fn encoding_support_native_admission_consumes_pending_output() {
    let (_session, snapshot, _control) = prepared_script(SUPPORT_SCRIPT);
    let term = TermRef::Original(snapshot.assertions()[0].term);
    let mut approval = ReplayApproval::default();
    approval.record_encoding(
        &definition(term, DefinitionDirection::Forward, false),
        handle(0),
    );
    approval.finish_native_clause(true);
    assert!(!approval.formula_supported(term, Var(0).pos(), POS, false));
    approval.pending_native_clause(AcceptedClauseId::new(handle(0), 0));
    approval.finish_native_clause(false);
    approval.finish_native_clause(true);
    assert!(!approval.formula_supported(term, Var(0).pos(), POS, false));
    admit(&mut approval, handle(0), 1);
    assert!(approval.formula_supported(term, Var(0).pos(), POS, false));
}

#[test]
fn encoding_support_requires_a_finished_physical_receipt() {
    let (_session, snapshot, _control) = prepared_script(SUPPORT_SCRIPT);
    let term = TermRef::Original(snapshot.assertions()[0].term);
    for (finished, approvals, normalized, expected) in [
        (false, 0, false, false),
        (false, 1, false, false),
        (false, 0, true, false),
        (true, 0, false, false),
        (true, 1, false, true),
        (true, 0, true, true),
    ] {
        let mut approval = ReplayApproval::default();
        approval.record_encoding(
            &definition(term, DefinitionDirection::Forward, false),
            handle(0),
        );
        let clause = AcceptedClauseId::new(handle(0), 0);
        approval.entries.push(ReceiptUse {
            clause: AcceptedReplayClause {
                record: 0,
                handle: clause,
                body: vec![],
            },
            approvals,
            finished,
            normalized,
            direction_delta: None,
        });
        approval.clauses.insert(
            clause,
            ClauseCoverage {
                replay: Some(0),
                admitted: false,
            },
        );
        assert_eq!(
            approval.formula_supported(term, Var(0).pos(), POS, false),
            expected
        );
    }
}

#[test]
fn encoding_support_respects_each_definition_direction() {
    let (_session, snapshot, _control) = prepared_script(SUPPORT_SCRIPT);
    let term = TermRef::Original(snapshot.assertions()[0].term);
    for default in [false, true] {
        for (direction, count, supported) in [
            (DefinitionDirection::Forward, 1, POS),
            (DefinitionDirection::Reverse, 2, NEG),
            (DefinitionDirection::Both, 3, BOTH),
        ] {
            let mut approval = ReplayApproval::default();
            approval.record_encoding(&definition(term, direction, default), handle(0));
            admit(&mut approval, handle(0), count);
            for required in [POS, NEG, BOTH] {
                assert_eq!(
                    approval.formula_supported(term, Var(0).pos(), required, false),
                    supported & required == required,
                );
            }
        }
    }
}

#[test]
fn encoding_support_distinguishes_atoms_and_signed_aliases() {
    let (_session, snapshot, _control) = prepared_script(SUPPORT_SCRIPT);
    let term = TermRef::Original(snapshot.assertions()[1].term);
    let mut approval = ReplayApproval::default();
    approval.record_encoding(&CertificateRule::SatAtom { variable: 1, term }, handle(0));
    assert!(approval.formula_supported(term, Var(1).pos(), BOTH, true));
    assert!(!approval.formula_supported(term, Var(1).pos(), BOTH, false));
    assert!(!approval.formula_supported(term, Var(1).neg(), BOTH, true));
    approval.record_encoding(
        &CertificateRule::SatLiteralAlias {
            term,
            literal: SatLiteral {
                variable: 1,
                positive: false,
            },
        },
        handle(1),
    );
    assert!(approval.formula_supported(term, Var(1).neg(), BOTH, false));
    assert!(!approval.formula_supported(term, Var(2).neg(), BOTH, false));
}

#[test]
fn encoding_support_proxy_needs_both_exact_links_and_source_direction() {
    let (_session, snapshot, _control) = prepared_script(SUPPORT_SCRIPT);
    let term = TermRef::Original(snapshot.assertions()[0].term);
    let other = TermRef::Original(snapshot.assertions()[1].term);
    let mut approval = ReplayApproval::default();
    let proxy = CertificateRule::SatProxy {
        variable: 3,
        term,
        source: SatLiteral {
            variable: 0,
            positive: false,
        },
        clauses: Box::new([
            sat_clause(&[Var(3).neg(), Var(0).neg()]),
            sat_clause(&[Var(3).pos(), Var(0).pos()]),
        ]),
        scope: ScopeId::FULL,
    };
    approval.record_encoding(&proxy, handle(0));
    assert!(approval.proxy_supported(other, Var(4).neg(), Var(4).neg()));
    assert!(!approval.proxy_supported(term, Var(3).pos(), Var(0).neg()));
    admit(&mut approval, handle(0), 1);
    assert!(!approval.proxy_supported(term, Var(3).pos(), Var(0).neg()));
    admit(&mut approval, handle(0), 2);
    assert!(approval.proxy_supported(term, Var(3).pos(), Var(0).neg()));
    assert!(!approval.proxy_supported(other, Var(3).pos(), Var(0).neg()));
    assert!(!approval.proxy_supported(term, Var(3).neg(), Var(0).neg()));
    assert!(!approval.proxy_supported(term, Var(3).pos(), Var(0).pos()));
    assert!(!approval.formula_supported(term, Var(3).pos(), POS, false));
    approval.record_encoding(
        &CertificateRule::SatDefaultEncoding {
            term,
            literal: SatLiteral {
                variable: 0,
                positive: false,
            },
            direction: DefinitionDirection::Forward,
            auxiliaries: Box::new([]),
            clauses: Box::new([sat_clause(&[Var(0).pos(), Var(1).pos(), Var(2).pos()])]),
            scope: ScopeId::FULL,
        },
        handle(1),
    );
    assert!(!approval.formula_supported(term, Var(3).pos(), POS, false));
    admit(&mut approval, handle(1), 1);
    assert!(approval.formula_supported(term, Var(3).pos(), POS, false));
    approval
        .clauses
        .get_mut(&AcceptedClauseId::new(handle(0), 1))
        .unwrap()
        .admitted = false;
    assert!(!approval.formula_supported(term, Var(3).pos(), POS, false));
    admit(&mut approval, handle(0), 2);
    assert!(!approval.formula_supported(term, Var(3).neg(), POS, false));
    assert!(!approval.formula_supported(term, Var(3).pos(), BOTH, false));
}

#[test]
fn encoding_support_ite_needs_its_kind_and_every_output() {
    let (_session, snapshot, _control) = prepared_script(SUPPORT_SCRIPT);
    let term = TermRef::Original(snapshot.assertions()[0].term);
    let other = TermRef::Original(snapshot.assertions()[1].term);
    let mut approval = ReplayApproval::default();
    approval.record_encoding(
        &definition(term, DefinitionDirection::Both, true),
        handle(0),
    );
    admit(&mut approval, handle(0), 3);
    assert!(!approval.term_ite_supported(term));
    approval.record_encoding(
        &CertificateRule::SatTermIte {
            term,
            clauses: Box::new([
                sat_clause(&[Var(1).neg(), Var(3).pos()]),
                sat_clause(&[Var(1).pos(), Var(4).pos()]),
            ]),
            scope: ScopeId::FULL,
        },
        handle(1),
    );
    assert!(!approval.term_ite_supported(term));
    admit(&mut approval, handle(1), 1);
    assert!(!approval.term_ite_supported(term));
    admit(&mut approval, handle(1), 2);
    assert!(approval.term_ite_supported(term));
    assert!(!approval.term_ite_supported(other));
}

#[test]
fn encoding_support_excludes_unrelated_accepted_rules() {
    let (_session, snapshot, _control) = prepared_script(SUPPORT_SCRIPT);
    let term = TermRef::Original(snapshot.assertions()[0].term);
    let other = TermRef::Original(snapshot.assertions()[1].term);
    let mut approval = ReplayApproval::default();
    approval.record_encoding(
        &CertificateRule::SatEqualityAtom {
            variable: 0,
            left: term,
            right: other,
        },
        handle(0),
    );
    assert!(!approval.formula_supported(term, Var(0).pos(), BOTH, true));
    assert!(!approval.proxy_supported(term, Var(0).pos(), Var(1).pos()));
    assert!(!approval.term_ite_supported(term));
}

fn zero_output_support(tautology: bool, damage: u8) {
    zero_output_support_among(tautology, damage, 0);
}

/// The same with `others` further literals, each over a variable of its own, between the two
/// literals of the body.
fn zero_output_support_among(tautology: bool, damage: u8, others: u32) {
    use sat::certificate::{RootNormalization, RootNormalizationOutcome};
    let (_session, snapshot, control) = prepared_script(SUPPORT_SCRIPT);
    let mut sink = RetainedCheckingCertificate::with_level(&snapshot, UnsatEvidenceLevel::Lemma);
    sink.control = Some(&control);
    let mut solver = Solver::new_with_certificate(TheoryHub::new_uf_only(), sink);
    let transaction = solver
        .initialize_empty_retained_for_test(&snapshot)
        .unwrap();
    let view = solver
        .checked_selector_view(&snapshot, &transaction)
        .unwrap();
    solver.certificate.bind_current_map(view).unwrap();
    let mut sink = solver.certificate;
    let mut registry = ArtifactRegistry::default();
    let metadata = ArtifactMeta::new(
        PassDiscipline::Local,
        ProvenanceSet::for_local_scaffolding(&snapshot),
        ValidityContext::Local,
    )
    .unwrap();
    let artifact = registry.admit(metadata, &snapshot).unwrap();
    let literal = Var(1).pos();
    let other = Var(2).pos();
    let term = TermRef::Original(snapshot.assertions()[0].term);
    sink.replay_approval.record_encoding(
        &definition(term, DefinitionDirection::Forward, false),
        handle(0),
    );
    let mut body = if tautology {
        vec![literal, !literal]
    } else {
        vec![literal, other]
    };
    if damage == 4 {
        body = vec![other];
    }
    body.splice(1..1, (0..others).map(|index| Var(3 + index).pos()));
    let receipt = sink.issue_replay_receipt(0, AcceptedClauseId::new(handle(0), 0), body.clone());
    let mut event = RootNormalization {
        source_artifact: artifact,
        source: body.into_boxed_slice(),
        output: Box::new([]),
        outcome: if tautology {
            RootNormalizationOutcome::Tautology
        } else {
            RootNormalizationOutcome::Satisfied(literal)
        },
        reasons: if tautology {
            Box::new([])
        } else {
            Box::new([(!literal, artifact)])
        },
    };
    let rows = [(
        CheckedOccurrenceSource::Reason {
            trail: 0,
            literal,
            packed: 0,
        },
        artifact,
        vec![literal],
    )];
    let mut index =
        NormalizationIndex::new(rows.iter().enumerate().map(
            |(position, (source, artifact, raw))| (position, *source, *artifact, raw.as_slice()),
        ));
    match damage {
        1 => event.source = Box::new([other]),
        2 => sink.replay_approval.entries[receipt.slot].finished = true,
        3 => event.output = Box::new([other]),
        5 => event.reasons = Box::new([]),
        6 => event.reasons = Box::new([(literal, artifact)]),
        7 => index.reasons.clear(),
        8 => event.reasons = Box::new([(!literal, artifact), (!other, artifact)]),
        9 => {
            let unit = [(
                CheckedOccurrenceSource::Unit { slot: 0, role: 0 },
                artifact,
                vec![literal],
            )];
            index = NormalizationIndex::new(unit.iter().enumerate().map(
                |(position, (source, artifact, raw))| {
                    (position, *source, *artifact, raw.as_slice())
                },
            ));
        }
        10 => {
            event.reasons = Box::new([(!other, artifact)]);
            index.reasons.insert((other, artifact));
        }
        _ => {}
    }
    let accepted = sink
        .recapture_normalization_indexed(&receipt, &event, &rows, None, &registry, &index)
        .unwrap();
    assert_eq!(
        accepted,
        damage == 0,
        "tautology={tautology} damage={damage}"
    );
    assert_eq!(
        sink.replay_approval.entries[receipt.slot].normalized,
        damage == 0
    );
    assert_eq!(
        sink.structural_capture.normalizations().len(),
        usize::from(damage == 0)
    );
    if accepted {
        let before = sink.structural_capture.normalizations().len();
        assert!(sink
            .recapture_normalization_indexed(&receipt, &event, &rows, None, &registry, &index)
            .unwrap());
        assert_eq!(sink.structural_capture.normalizations().len(), before);
        let captured = &sink.structural_capture.normalizations()[0];
        assert_eq!(captured.source_artifact, event.source_artifact);
        assert_eq!(captured.source, event.source);
        assert_eq!(captured.output, event.output);
        assert_eq!(captured.reasons, event.reasons);
        assert!(match (&captured.outcome, &event.outcome) {
            (RootNormalizationOutcome::Tautology, RootNormalizationOutcome::Tautology) => true,
            (RootNormalizationOutcome::Satisfied(a), RootNormalizationOutcome::Satisfied(b)) =>
                a == b,
            _ => false,
        });
        sink.finish_replay_receipt(&receipt).unwrap();
        assert!(sink
            .replay_approval
            .formula_supported(term, Var(0).pos(), POS, false));
    }
}

#[test]
fn encoding_support_zero_output_requires_a_real_tautology() {
    for damage in [0, 1, 2, 3, 4] {
        zero_output_support(true, damage);
    }
}

#[test]
fn encoding_support_zero_output_decides_a_tautology_among_many_literals() {
    zero_output_support_among(true, 0, 20_000);
    zero_output_support_among(true, 4, 20_000);
}

#[test]
fn encoding_support_zero_output_requires_every_current_root_reason() {
    for damage in 0..11 {
        zero_output_support(false, damage);
    }
}

#[test]
fn encoding_support_is_only_recorded_with_a_current_map() {
    let (_session, snapshot, control) =
        prepared_script("(set-logic QF_UF)(declare-const p Bool)(assert p)(check-sat)");
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = retaining_producer(&snapshot, &control, &dag);
    encoder.encode(&control).unwrap();
    let term = TermRef::Original(snapshot.assertions()[0].term);
    assert!(encoder
        .solver
        .certificate
        .replay_approval
        .formula_supported(term, encoder.lit(dag.assertions[0]), BOTH, true,));
    assert!(!encoder
        .solver
        .certificate
        .replay_approval
        .encoding
        .is_empty());
    assert!(!encoder
        .solver
        .certificate
        .replay_approval
        .clauses
        .is_empty());
    assert!(encoder
        .solver
        .certificate
        .replay_approval
        .native_pending
        .is_none());
    let certificate: CheckingCertificate<'_> =
        CheckingCertificate::with_level(&snapshot, UnsatEvidenceLevel::Lemma);
    let mut fresh = Encoder::new_with_certificate(&snapshot, &dag, certificate)
        .unwrap_or_else(|_| panic!("fresh encoder must initialize"));
    fresh.encode(&control).unwrap();
    assert!(fresh.solver.certificate.replay_approval.encoding.is_empty());
    assert!(fresh.solver.certificate.replay_approval.clauses.is_empty());
    let mut unbound = Encoder::new_with_certificate(
        &snapshot,
        &dag,
        RetainedCheckingCertificate::with_level(&snapshot, UnsatEvidenceLevel::Lemma),
    )
    .unwrap_or_else(|_| panic!("unbound retaining encoder must initialize"));
    unbound.encode(&control).unwrap();
    assert!(unbound.solver.certificate.current_map.is_none());
    assert!(unbound
        .solver
        .certificate
        .replay_approval
        .encoding
        .is_empty());
    assert!(unbound
        .solver
        .certificate
        .replay_approval
        .clauses
        .is_empty());
}

#[test]
fn encoding_support_native_emission_distinguishes_approval_and_admission() {
    for (insert, damage) in [(false, false), (true, false), (true, true)] {
        let (_session, snapshot, control) =
            prepared_script("(set-logic QF_UF)(declare-const p Bool)(assert p)(check-sat)");
        let dag = Dag::build(&snapshot, &control).unwrap();
        let mut encoder = retaining_producer(&snapshot, &control, &dag);
        encoder.encode(&control).unwrap();
        let literal = encoder.lit(dag.assertions[0]);
        let artifact = encoder.assertion_artifacts[0];
        let metadata = encoder.solver.artifact_metadata(artifact).unwrap();
        let mut clause = vec![literal];
        assert!(encoder.solver.certificate.original_root(
            &snapshot,
            InputOccurrence::Assertion(snapshot.assertions()[0].id),
            snapshot.assertions()[0].term,
            &mut clause,
            &metadata,
        ));
        assert!(encoder.solver.certificate.before_clause(
            &clause,
            ClauseSource::OriginalAssertion,
            artifact
        ));
        let pending = encoder
            .solver
            .certificate
            .replay_approval
            .native_pending
            .unwrap();
        let emitted = [if damage { !literal } else { literal }];
        let result = CheckingCertificate::insert_emission(
            &mut encoder.engine.solver,
            &snapshot,
            &emitted,
            artifact,
            insert,
        );
        assert_eq!(result.is_ok(), !damage);
        let admitted = encoder
            .solver
            .certificate
            .replay_approval
            .clauses
            .get(&pending)
            .is_some_and(|coverage| coverage.admitted);
        assert_eq!(admitted, insert && !damage);
        assert!(encoder
            .solver
            .certificate
            .replay_approval
            .native_pending
            .is_none());
    }
}

#[test]
fn encoding_support_records_an_admitted_root_conflict() {
    let (_session, snapshot, control) = prepared_script(
        "(set-logic QF_UF)(declare-const p Bool)(assert p)(assert (not p))(check-sat)",
    );
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = retaining_producer(&snapshot, &control, &dag);
    encoder.encode(&control).unwrap();
    let sink = &encoder.solver.certificate;
    let last = sink
        .checker
        .accepted_handle_for_test(sink.checker.emitted_step_count() - 1)
        .unwrap();
    assert!(sink
        .replay_approval
        .clauses
        .get(&AcceptedClauseId::new(last, 0))
        .is_some_and(|coverage| coverage.admitted));
    assert!(sink.replay_approval.native_pending.is_none());
}

#[test]
fn encoding_support_plain_mapped_owner_does_not_record_or_consume_effects() {
    let (_session, snapshot, control) =
        prepared_script("(set-logic QF_UF)(declare-const p Bool)(assert p)(check-sat)");
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder =
        crate::engine::encode::tests::checked_retained_producer(&snapshot, &control, &dag);
    encoder.encode(&control).unwrap();
    assert!(encoder.solver.certificate.current_map.is_some());
    assert!(encoder
        .solver
        .certificate
        .replay_approval
        .encoding
        .is_empty());
    assert!(encoder
        .solver
        .certificate
        .replay_approval
        .clauses
        .is_empty());
    assert!(encoder
        .solver
        .certificate
        .replay_approval
        .native_pending
        .is_none());
    let literal = encoder.lit(dag.assertions[0]);
    let artifact = encoder.assertion_artifacts[0];
    let metadata = encoder.solver.artifact_metadata(artifact).unwrap();
    let mut clause = vec![literal];
    assert!(encoder.solver.certificate.original_root(
        &snapshot,
        InputOccurrence::Assertion(snapshot.assertions()[0].id),
        snapshot.assertions()[0].term,
        &mut clause,
        &metadata,
    ));
    assert!(encoder.solver.certificate.before_clause(
        &clause,
        ClauseSource::OriginalAssertion,
        artifact
    ));
    assert!(encoder
        .solver
        .certificate
        .replay_approval
        .native_pending
        .is_none());
    let sentinel = AcceptedClauseId::new(handle(0), 0);
    encoder.solver.certificate.replay_approval.native_pending = Some(sentinel);
    assert!(CheckingCertificate::insert_emission(
        &mut encoder.engine.solver,
        &snapshot,
        &clause,
        artifact,
        true,
    )
    .is_ok());
    assert_eq!(
        encoder.solver.certificate.replay_approval.native_pending,
        Some(sentinel)
    );
    assert!(encoder
        .solver
        .certificate
        .replay_approval
        .clauses
        .is_empty());
}

#[test]
fn encoding_support_fresh_binding_conflicts_unwind() {
    for surviving_atom in [false, true] {
        let (_session, snapshot, control) = prepared_script(
            "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert (or p q))(check-sat)",
        );
        let dag = Dag::build(&snapshot, &control).unwrap();
        let arguments = dag.args(dag.assertions[0]);
        let id = arguments[0];
        let other = arguments[1];
        let mut encoder = Encoder::new(&snapshot, &dag);
        let node = encoder.fresh_constant(dag.ir_id(id), dag.node(id).sort);
        let source = encoder.new_var().pos();
        let (atom, kind, literal, target) = if surviving_atom {
            let (atom, kind) = encoder.projection.boolean_atom(dag.ir_id(id));
            (atom, kind, encoder.new_var().pos(), node)
        } else {
            let target = encoder.fresh_constant(dag.ir_id(other), dag.node(other).sort);
            let (atom, kind) = encoder.projection.boolean_atom(dag.ir_id(other));
            (atom, kind, source, target)
        };
        encoder
            .solver
            .theory_mut()
            .register_boolean_atom(atom, kind, literal, target)
            .unwrap();
        encoder.lits[id as usize] = source;
        let failure = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| encoder.proxy(id)))
            .expect_err("fresh binding conflicts must unwind");
        let message = failure
            .downcast_ref::<String>()
            .map(String::as_str)
            .or_else(|| failure.downcast_ref::<&str>().copied())
            .unwrap();
        assert!(message.contains(if surviving_atom {
            "captured Boolean atom has one Hub binding"
        } else {
            "captured Boolean proxy has one Hub binding"
        }));
    }
}

#[test]
fn encoding_support_unchecked_retained_binding_conflicts_return_errors() {
    for surviving_atom in [false, true] {
        let (_session, snapshot, control) = prepared_script(
            "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert (or p q))(check-sat)",
        );
        let dag = Dag::build(&snapshot, &control).unwrap();
        let arguments = dag.args(dag.assertions[0]);
        let id = arguments[0];
        let other = arguments[1];
        let mut owner = RetainedEngine::new(DisabledCertificateSink);
        let mut encoder = Encoder::view(&snapshot, &dag, &mut owner)
            .unwrap_or_else(|_| panic!("retained view must initialize"));
        let node = encoder.fresh_constant(dag.ir_id(id), dag.node(id).sort);
        let source = encoder.new_var().pos();
        let (atom, kind, literal, target) = if surviving_atom {
            let (atom, kind) = encoder.projection.boolean_atom(dag.ir_id(id));
            (atom, kind, encoder.new_var().pos(), node)
        } else {
            let target = encoder.fresh_constant(dag.ir_id(other), dag.node(other).sort);
            let (atom, kind) = encoder.projection.boolean_atom(dag.ir_id(other));
            (atom, kind, source, target)
        };
        encoder
            .solver
            .theory_mut()
            .register_boolean_atom(atom, kind, literal, target)
            .unwrap();
        encoder.lits[id as usize] = source;
        assert!(matches!(
            encoder.proxy(id),
            Err(EncodeAbort::BooleanBinding)
        ));
    }
}
