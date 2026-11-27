use super::*;
use crate::engine::artifact::{AnswerArtifactId, AnswerLedgerIdentity, ArtifactExport};
#[cfg(test)]
use crate::engine::encode::structural_capture::IntroductionRecipe;
use crate::engine::reconstruct::ReconstructionLog;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in crate::engine::encode) enum CompletionFailure {
    MissingSeal,
    Issuer,
    AnswerRoots,
    ReconstructionRoots,
    Terminal,
}

pub(super) enum Payload {
    Sat {
        values: Vec<u32>,
        reconstruction: ReconstructionLog,
    },
    Unsat,
}

impl Payload {
    pub(super) fn into_answer(
        self,
        ledger: crate::engine::artifact::CheckedArtifactLedger,
    ) -> EngineAnswer<TransientCertificateFailure> {
        match self {
            Self::Sat {
                values,
                reconstruction,
            } => EngineAnswer::Sat(EngineCandidate::new(values, reconstruction, ledger)),
            Self::Unsat => EngineAnswer::Unsat(ledger),
        }
    }
}

// No constructor, Clone or Default escapes this module. Readiness alone cannot mint completion.
type BoundRoots = Vec<(ArtifactId, AnswerArtifactId)>;

pub(super) struct CurrentCompletion {
    closure: CurrentReplayReady,
    issuer: AnswerLedgerIdentity,
    answer_roots: BoundRoots,
    reconstruction_roots: BoundRoots,
    terminal: Option<AcceptedStepId>,
}

pub(super) struct Finished {
    _private: (),
}

fn failed(reason: CompletionFailure) -> RepeatFailure {
    RepeatFailure::Completion(reason)
}

type EncoderView<'e, 'a> = Encoder<'e, Sink<'a, sat::certificate::NoLrat>, SearchView<'e, 'a>>;

fn roots(
    encoder: &mut EncoderView<'_, '_>,
    snapshot: &QuerySnapshot,
    control: &CheckControl,
    exported: &ArtifactExport,
    terminal: Option<AcceptedStepId>,
) -> Result<(BoundRoots, BoundRoots), RepeatFailure> {
    if exported.ids.identity() != exported.ledger.identity() {
        return Err(failed(CompletionFailure::Issuer));
    }
    if encoder.assertion_artifacts.len() != snapshot.assertions().len() {
        return Err(failed(CompletionFailure::AnswerRoots));
    }
    let mut answer = Vec::new();
    for (assertion, &source) in snapshot
        .assertions()
        .iter()
        .zip(&encoder.assertion_artifacts)
    {
        control.poll().map_err(repeat_stopped)?;
        let metadata = encoder
            .solver
            .artifact_metadata(source)
            .map_err(|e| repeat_inspection(e.into()))?;
        let scope = ScopeToken::for_assertion(snapshot, assertion.id)
            .map_err(|e| repeat_inspection(e.into()))?;
        if metadata.provenance().as_slice() != [assertion.id]
            || metadata.validity() != &ValidityContext::Scoped(scope)
        {
            return Err(failed(CompletionFailure::AnswerRoots));
        }
        answer.push(source);
    }
    if !snapshot.assumptions().is_empty() {
        answer.push(encoder.assumption_artifact);
    }
    let sink = &encoder.solver.certificate;
    if terminal != sink.terminal
        || terminal.is_some() != sink.structural_capture.search_terminal().is_some()
    {
        return Err(failed(CompletionFailure::Terminal));
    }
    if let Some(event) = sink.structural_capture.search_terminal() {
        answer.push(event.source());
    }
    let bind = |sources: Vec<ArtifactId>, failure| -> Result<Vec<_>, RepeatFailure> {
        sources
            .into_iter()
            .map(|source| {
                let id = exported
                    .ids
                    .answer_id(source)
                    .map_err(|_| failed(failure))?;
                let metadata = encoder
                    .solver
                    .artifact_metadata(source)
                    .map_err(|e| repeat_inspection(e.into()))?;
                if exported.ledger.try_get(id).ok() != Some(&metadata) {
                    return Err(failed(failure));
                }
                Ok((source, id))
            })
            .collect()
    };
    let answer = bind(answer, CompletionFailure::AnswerRoots)?;
    let mut reconstruction = Vec::new();
    if terminal.is_none() {
        for id in 0..encoder.dag.len() as u32 {
            control.poll().map_err(repeat_stopped)?;
            reconstruction.push(
                encoder
                    .reconstruction_artifact(id)
                    .map_err(|e| repeat_inspection(e.into()))?,
            );
        }
    }
    Ok((
        answer,
        bind(reconstruction, CompletionFailure::ReconstructionRoots)?,
    ))
}

impl CurrentCompletion {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn seal(
        encoder: &mut EncoderView<'_, '_>,
        snapshot: &QuerySnapshot,
        control: &CheckControl,
        activation: &[Lit],
        assumptions: &[Lit],
        exported: &ArtifactExport,
        export: &controlled_export::ControlledExport,
        memo: &mut PlanMemo<'_>,
    ) -> Result<Self, RepeatFailure> {
        // Independent post-export physical census; not a readiness token or a queue/level test.
        let closure = CurrentReplayReady::seal_with_plan(
            &mut encoder.engine,
            snapshot,
            control,
            activation,
            assumptions,
            memo,
        )?;
        let (answer_roots, reconstruction_roots) =
            roots(encoder, snapshot, control, exported, export.terminal)?;
        if export.issuer != exported.ledger.identity() {
            return Err(failed(CompletionFailure::Issuer));
        }
        if export.answer_roots != answer_roots {
            return Err(failed(CompletionFailure::AnswerRoots));
        }
        if export.reconstruction_roots != reconstruction_roots {
            return Err(failed(CompletionFailure::ReconstructionRoots));
        }
        Ok(Self {
            closure,
            issuer: exported.ledger.identity(),
            answer_roots,
            reconstruction_roots,
            terminal: export.terminal,
        })
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn finish(
        self,
        encoder: &mut EncoderView<'_, '_>,
        snapshot: &QuerySnapshot,
        control: &CheckControl,
        activation: &[Lit],
        assumptions: &[Lit],
        exported: ArtifactExport,
        export: &controlled_export::ControlledExport,
        payload: Payload,
        memo: &mut PlanMemo<'_>,
    ) -> Result<(EngineAnswer<TransientCertificateFailure>, Finished), RepeatFailure> {
        #[cfg(test)]
        let (exported, export_override) =
            finish_export_fault(encoder, snapshot, control, &self, exported, export)?;
        #[cfg(test)]
        let export = export_override.as_ref().unwrap_or(export);
        #[cfg(test)]
        let mut subject = if hit_fault(Fault::Completion(27)) {
            let before = encoder
                .solver
                .certificate
                .structural_capture
                .mutation_epoch();
            assert!(encoder.solver.delete_one_unlocked_long_for_test());
            assert!(
                encoder
                    .solver
                    .certificate
                    .structural_capture
                    .mutation_epoch()
                    > before
            );
            Self::seal(
                encoder,
                snapshot,
                control,
                activation,
                assumptions,
                &exported,
                export,
                memo,
            )?
        } else {
            self
        };
        #[cfg(not(test))]
        let subject = self;
        #[cfg(test)]
        subject.inject(encoder, snapshot, control)?;
        let sink = &encoder.solver.certificate;
        if let Some(failure) = sink.attachment_failure() {
            return Err(RepeatFailure::Execution(Failure::Certificate(failure)));
        }
        if let Some(reason) = sink.attachment_stop() {
            return Err(repeat_stopped(reason));
        }
        let (answer_roots, reconstruction_roots) =
            roots(encoder, snapshot, control, &exported, subject.terminal)?;
        if subject.issuer != exported.ledger.identity() || export.issuer != subject.issuer {
            return Err(failed(CompletionFailure::Issuer));
        }
        if subject.answer_roots != answer_roots {
            return Err(failed(CompletionFailure::AnswerRoots));
        }
        if subject.reconstruction_roots != reconstruction_roots {
            return Err(failed(CompletionFailure::ReconstructionRoots));
        }
        subject.closure.consume(
            &mut encoder.engine,
            snapshot,
            control,
            activation,
            assumptions,
            memo,
        )?;
        #[cfg(test)]
        if hit_fault(Fault::Completion(17)) {
            let _ = control.exhaust(crate::check_control::ResourceKind::Memory);
        }
        control.poll().map_err(repeat_stopped)?;
        let mut answer = payload.into_answer(exported.ledger);
        if let EngineAnswer::Sat(candidate) = &mut answer {
            #[cfg(test)]
            if hit_fault(Fault::Completion(18)) {
                candidate.remove_projection_for_test();
            }
            candidate
                .reconstruct(snapshot)
                .map_err(|e| repeat_inspection(e.into()))?;
        }
        #[cfg(test)]
        if hit_fault(Fault::Completion(19)) {
            encoder.solver.certificate.failure =
                Some(crate::certify::CertificateOutcome::Rejected(
                    crate::certify::CertificateError::InvalidDefinition,
                ));
            encoder.solver.certificate.stopped = Some(StopReason::ResourceExhausted(
                crate::check_control::ResourceKind::Memory,
            ));
        }
        #[cfg(test)]
        if hit_fault(Fault::Completion(29)) {
            encoder.solver.certificate.stopped = Some(StopReason::ResourceExhausted(
                crate::check_control::ResourceKind::Memory,
            ));
        }
        let sink = &mut encoder.solver.certificate;
        let (answer, _) = sink.finish_answer(answer);
        match answer {
            EngineAnswer::Sat(_) | EngineAnswer::Unsat(_) => {
                // The completed owner outlives its check; later disposal takes the caller's control.
                sink.control = None;
                Ok((answer, Finished { _private: () }))
            }
            EngineAnswer::CertificateFailure(failure) => {
                Err(RepeatFailure::Execution(Failure::Certificate(failure)))
            }
            EngineAnswer::Stopped(reason) => Err(repeat_stopped(reason)),
            _ => Err(failed(CompletionFailure::MissingSeal)),
        }
    }

    #[cfg(test)]
    fn inject(
        &mut self,
        encoder: &mut EncoderView<'_, '_>,
        snapshot: &QuerySnapshot,
        control: &CheckControl,
    ) -> Result<(), RepeatFailure> {
        let selected = FAULT.with(|fault| *fault.borrow());
        let Some(Fault::Completion(case)) = selected else {
            return Ok(());
        };
        if (17..=25).contains(&case) || (27..=31).contains(&case) || (33..=38).contains(&case) {
            return Ok(());
        }
        if !hit_fault(Fault::Completion(case)) {
            return Ok(());
        }
        match case {
            1 => {
                self.issuer = encoder
                    .solver
                    .export_checked_artifacts_controlled(snapshot, Vec::new(), control)
                    .map_err(repeat_inspection)?
                    .ledger
                    .identity()
            }
            2 => {
                self.answer_roots.pop().expect("answer root reached");
            }
            3 => {
                self.reconstruction_roots
                    .pop()
                    .expect("SAT reconstruction root reached");
            }
            4..=8 | 13..=15 => self.closure.corrupt_completion_for_test(case),
            9 => encoder
                .solver
                .certificate
                .structural_capture
                .record_storage_mutation(),
            10 => encoder.solver.certificate.failed.set(true),
            11 => {
                encoder.solver.certificate.stopped = Some(StopReason::ResourceExhausted(
                    crate::check_control::ResourceKind::Memory,
                ))
            }
            12 => {
                encoder
                    .solver
                    .certificate
                    .structural_capture
                    .clear_search_terminal();
            }
            26 => {
                let before = encoder
                    .solver
                    .certificate
                    .structural_capture
                    .mutation_epoch();
                assert!(
                    encoder.solver.delete_one_unlocked_long_for_test(),
                    "actual stored clause deletion reached"
                );
                assert!(
                    encoder
                        .solver
                        .certificate
                        .structural_capture
                        .mutation_epoch()
                        > before
                );
            }
            16 => {
                encoder.solver.certificate.failure =
                    Some(crate::certify::CertificateOutcome::Rejected(
                        crate::certify::CertificateError::InvalidDefinition,
                    ));
                encoder.solver.certificate.stopped = Some(StopReason::ResourceExhausted(
                    crate::check_control::ResourceKind::Memory,
                ));
            }
            _ => unreachable!(),
        }
        Ok(())
    }
}

#[cfg(test)]
pub(super) fn corrupt_before_seal(
    encoder: &mut EncoderView<'_, '_>,
    snapshot: &QuerySnapshot,
    control: &CheckControl,
    exported: &mut ArtifactExport,
    export: &mut controlled_export::ControlledExport,
) -> Result<(), RepeatFailure> {
    let selected = FAULT.with(|fault| *fault.borrow());
    let Some(Fault::Completion(case)) = selected else {
        return Ok(());
    };
    if !((20..=25).contains(&case) || case == 28 || (30..=35).contains(&case))
        || !hit_fault(Fault::Completion(case))
    {
        return Ok(());
    }
    match case {
        33 | 34 => {
            let assertion = &snapshot.assertions()[0];
            let original = encoder
                .solver
                .artifact_metadata(encoder.assertion_artifacts[0])
                .unwrap();
            let scope = ScopeToken::for_assertion(snapshot, assertion.id).unwrap();
            assert_eq!(original.provenance().as_slice(), [assertion.id]);
            assert_eq!(original.validity(), &ValidityContext::Scoped(scope.clone()));
            if case == 33 {
                let different = ScopeToken::for_snapshot(snapshot);
                assert_ne!(
                    scope, different,
                    "ancestor assertion and current child differ"
                );
                let metadata = ArtifactMeta::new(
                    PassDiscipline::Scoped,
                    original.provenance().clone(),
                    ValidityContext::Scoped(different),
                )
                .unwrap();
                encoder.assertion_artifacts[0] =
                    <Sink<'_, sat::certificate::NoLrat> as CertificateEmission>::admit_metadata(
                        &mut encoder.solver,
                        snapshot,
                        metadata,
                    )
                    .unwrap();
            } else {
                let other = encoder
                    .assertion_artifacts
                    .iter()
                    .copied()
                    .find(|&source| {
                        let metadata = encoder.solver.artifact_metadata(source).unwrap();
                        metadata.validity() == original.validity()
                            && metadata.provenance() != original.provenance()
                    })
                    .expect("two assertion roots share scope but differ in provenance");
                encoder.assertion_artifacts[0] = other;
            }
            let actual = encoder
                .solver
                .artifact_metadata(encoder.assertion_artifacts[0])
                .unwrap();
            if case == 33 {
                assert_eq!(actual.provenance(), original.provenance());
                assert_ne!(actual.validity(), original.validity());
            } else {
                assert_ne!(actual.provenance(), original.provenance());
                assert_eq!(actual.validity(), original.validity());
            }
            let terminal_source = encoder
                .solver
                .certificate
                .structural_capture
                .search_terminal()
                .map(|event| event.source());
            let (replacement, controlled) = controlled_export::export(
                encoder,
                snapshot,
                control,
                export.terminal,
                terminal_source,
            )?;
            *exported = replacement;
            *export = controlled;
        }
        35 => corrupt_exported_root_metadata(encoder, exported, export),
        32 => {
            use structural_capture::{CapturedTerm, IntroductionRecipe};
            let sink = &mut encoder.solver.certificate;
            let candidates: Vec<_> = sink
                .structural_capture
                .introductions()
                .iter()
                .enumerate()
                .filter_map(|(record, recipe)| {
                    let IntroductionRecipe::DefaultEncoding {
                        term: CapturedTerm::Original(id),
                        literal,
                        ..
                    } = recipe
                    else {
                        return None;
                    };
                    let term = snapshot.ir_term(*id)?;
                    let node = snapshot.term(term)?;
                    (node.operator == Operator::And
                        && sink.current_literal(TermRef::Original(term)) == Some(*literal))
                    .then_some((record, *id, *literal))
                })
                .collect();
            let (record, old, literal) = candidates[0];
            let (_, replacement, other_literal) = candidates
                .iter()
                .copied()
                .find(|(_, term, other)| *term != old && *other != literal)
                .expect("distinct accepted compound bindings");
            let IntroductionRecipe::DefaultEncoding { term, .. } =
                &mut sink.structural_capture.introductions_mut_for_test()[record]
            else {
                unreachable!();
            };
            *term = CapturedTerm::Original(replacement);
            eprintln!("valid definition retarget record={record} term={old:?}->{replacement:?} output={literal:?} accepted replacement output={other_literal:?}");
        }
        20 => {
            encoder
                .assertion_artifacts
                .pop()
                .expect("populated assertions");
            export.answer_roots.pop().expect("populated export roots");
        }
        21 => {
            let last = encoder.assertion_artifacts.len() - 1;
            encoder.assertion_artifacts.swap(0, last);
            export.answer_roots.swap(0, last);
        }
        22 => {
            export.issuer = encoder
                .solver
                .export_checked_artifacts_controlled(snapshot, Vec::new(), control)
                .map_err(repeat_inspection)?
                .ledger
                .identity()
        }
        23 => {
            export.answer_roots.pop().expect("populated answer roots");
        }
        24 => {
            export
                .reconstruction_roots
                .pop()
                .expect("SAT reconstruction roots");
        }
        25 => encoder.solver.certificate.terminal = None,
        28 => {
            exported.ids = encoder
                .solver
                .export_checked_artifacts_controlled(snapshot, Vec::new(), control)
                .map_err(repeat_inspection)?
                .ids;
        }
        30 | 31 => {
            let mut reached = 0;
            for recipe in encoder
                .solver
                .certificate
                .structural_capture
                .introductions_mut_for_test()
            {
                if let IntroductionRecipe::ReflexiveEquality {
                    left,
                    right,
                    literal,
                } = recipe
                {
                    if left != right {
                        reached += 1;
                        if case == 30 {
                            *right = *left;
                        } else {
                            *literal = !*literal;
                        }
                    }
                }
            }
            assert!(
                reached > 0,
                "current checker accepted a nonidentical folded spelling"
            );
        }
        _ => unreachable!(),
    }
    Ok(())
}

#[cfg(test)]
fn corrupt_exported_root_metadata(
    encoder: &EncoderView<'_, '_>,
    exported: &mut ArtifactExport,
    export: &controlled_export::ControlledExport,
) {
    let (source, id) = export.answer_roots[0];
    let metadata = encoder.solver.artifact_metadata(source).unwrap();
    let other = export
        .answer_roots
        .iter()
        .find_map(|&(source, _)| {
            let candidate = encoder.solver.artifact_metadata(source).unwrap();
            (candidate != metadata).then_some(candidate)
        })
        .expect("different native answer-root metadata reached");
    assert_eq!(exported.ids.answer_id(source).unwrap(), id);
    assert_eq!(exported.ledger.try_get(id).unwrap(), &metadata);
    exported.replace_answer_metadata_for_test(id, other);
    assert_eq!(exported.ids.answer_id(source).unwrap(), id);
    assert_ne!(exported.ledger.try_get(id).unwrap(), &metadata);
}

#[cfg(test)]
fn finish_export_fault(
    encoder: &mut EncoderView<'_, '_>,
    snapshot: &QuerySnapshot,
    control: &CheckControl,
    subject: &CurrentCompletion,
    mut exported: ArtifactExport,
    export: &controlled_export::ControlledExport,
) -> Result<(ArtifactExport, Option<controlled_export::ControlledExport>), RepeatFailure> {
    if hit_fault(Fault::Completion(36)) {
        corrupt_exported_root_metadata(encoder, &mut exported, export);
    }
    if hit_fault(Fault::Completion(37)) {
        let foreign = encoder
            .solver
            .export_checked_artifacts_controlled(snapshot, Vec::new(), control)
            .map_err(repeat_inspection)?
            .ledger
            .identity();
        assert_eq!(subject.issuer, exported.ledger.identity());
        assert_ne!(foreign, subject.issuer);
        return Ok((
            exported,
            Some(controlled_export::ControlledExport {
                issuer: foreign,
                answer_roots: export.answer_roots.clone(),
                reconstruction_roots: export.reconstruction_roots.clone(),
                terminal: export.terminal,
                unsat_ledger: None,
            }),
        ));
    }
    if hit_fault(Fault::Completion(38)) {
        let selected: Vec<_> = export
            .answer_roots
            .iter()
            .chain(&export.reconstruction_roots)
            .map(|&(source, _)| source)
            .collect();
        exported = encoder
            .solver
            .export_checked_artifacts_controlled(snapshot, selected, control)
            .map_err(repeat_inspection)?;
        assert_eq!(export.issuer, subject.issuer);
        assert_ne!(exported.ledger.identity(), subject.issuer);
        assert_eq!(exported.ids.identity(), exported.ledger.identity());
    }
    Ok((exported, None))
}
