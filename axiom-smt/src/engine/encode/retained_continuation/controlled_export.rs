use super::*;
use crate::engine::artifact::{
    AnswerArtifactId, AnswerLedgerIdentity, ArtifactExport, CheckedArtifactLedger,
};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in crate::engine::encode) enum ExportFailure {
    Issuer,
    AnswerRoots,
    ReconstructionRoots,
}

#[allow(dead_code, reason = "The checked export remains fenced and unsealed.")]
pub(in crate::engine::encode) struct ControlledExport {
    pub(in crate::engine::encode) issuer: AnswerLedgerIdentity,
    pub(in crate::engine::encode) answer_roots: Vec<(ArtifactId, AnswerArtifactId)>,
    pub(in crate::engine::encode) reconstruction_roots: Vec<(ArtifactId, AnswerArtifactId)>,
    pub(in crate::engine::encode) terminal: Option<AcceptedStepId>,
    pub(in crate::engine::encode) unsat_ledger: Option<CheckedArtifactLedger>,
}

fn bind_roots(
    solver: &sat::Solver<TheoryHub<UfOnly>, Sink<'_, sat::certificate::NoLrat>>,
    exported: &ArtifactExport,
    roots: &[ArtifactId],
    failure: ExportFailure,
) -> Result<Vec<(ArtifactId, AnswerArtifactId)>, RepeatFailure> {
    let bound = roots
        .iter()
        .map(|&source| {
            exported
                .ids
                .answer_id(source)
                .map(|id| (source, id))
                .map_err(|_| RepeatFailure::Export(failure))
        })
        .collect::<Result<Vec<_>, _>>()?;
    #[cfg(test)]
    let mut bound = bound;
    #[cfg(test)]
    if failure == ExportFailure::ReconstructionRoots && hit_fault(Fault::Export(1)) {
        bound.pop().expect("SAT reconstruction root reached");
    }
    #[cfg(test)]
    if failure == ExportFailure::AnswerRoots && hit_fault(Fault::Export(3)) {
        let different = bound
            .iter()
            .position(|(_, id)| *id != bound[0].1)
            .expect("distinct answer roots reached");
        let other = bound[different].1;
        bound[0].1 = other;
    }
    #[cfg(test)]
    if failure == ExportFailure::AnswerRoots && hit_fault(Fault::Export(4)) {
        let last = bound.len() - 1;
        let first_id = bound[0].1;
        let last_id = bound[last].1;
        assert_ne!(first_id, last_id);
        assert_eq!(
            exported.ledger.try_get(first_id).unwrap(),
            exported.ledger.try_get(last_id).unwrap()
        );
        assert_eq!(
            solver.artifact_metadata(bound[0].0).unwrap(),
            solver.artifact_metadata(bound[last].0).unwrap()
        );
        bound[0].1 = last_id;
        bound[last].1 = first_id;
    }
    if bound.len() != roots.len() {
        return Err(RepeatFailure::Export(failure));
    }
    for (&source, &(actual_source, id)) in roots.iter().zip(&bound) {
        let metadata = solver
            .artifact_metadata(source)
            .map_err(|error| repeat_inspection(error.into()))?;
        if actual_source != source
            || exported.ids.answer_id(source).ok() != Some(id)
            || exported.ledger.try_get(id).ok() != Some(&metadata)
        {
            return Err(RepeatFailure::Export(failure));
        }
    }
    Ok(bound)
}

pub(super) fn export<'a>(
    encoder: &mut Encoder<'_, Sink<'a, sat::certificate::NoLrat>, SearchView<'_, 'a>>,
    snapshot: &QuerySnapshot,
    control: &CheckControl,
    terminal: Option<AcceptedStepId>,
    terminal_source: Option<ArtifactId>,
) -> Result<(ArtifactExport, ControlledExport), RepeatFailure> {
    let mut answer_roots = encoder.assertion_artifacts.clone();
    if !snapshot.assumptions().is_empty() {
        answer_roots.push(encoder.assumption_artifact);
    }
    if let Some(source) = terminal_source {
        answer_roots.push(source);
    }
    let mut reconstruction_roots = Vec::new();
    if terminal.is_none() {
        for id in 0..encoder.dag.len() as u32 {
            control.poll().map_err(repeat_stopped)?;
            reconstruction_roots.push(
                encoder
                    .reconstruction_artifact(id)
                    .map_err(|error| repeat_inspection(error.into()))?,
            );
        }
    }
    #[cfg(test)]
    if FAULT.with(|fault| *fault.borrow() == Some(Fault::Export(4))) {
        let duplicate = encoder.solver.duplicate_artifact_for_test(answer_roots[0]);
        assert_ne!(duplicate, answer_roots[0]);
        answer_roots.push(duplicate);
    }
    let mut selected = answer_roots.clone();
    selected.extend_from_slice(&reconstruction_roots);
    #[cfg(test)]
    if hit_fault(Fault::Export(0)) {
        selected.retain(|source| !answer_roots.contains(source));
    }
    let exported = encoder
        .solver
        .export_checked_artifacts_controlled(snapshot, selected, control)
        .map_err(repeat_inspection)?;
    #[cfg(test)]
    let mut exported = exported;
    #[cfg(test)]
    if FAULT.with(|fault| *fault.borrow() == Some(Fault::Export(4))) {
        exported.duplicate_answer_entry_for_test(*answer_roots.last().unwrap());
    }
    #[cfg(test)]
    if hit_fault(Fault::Export(5)) {
        let source = answer_roots[0];
        let metadata = encoder.solver.artifact_metadata(source).unwrap();
        let other = answer_roots
            .iter()
            .find_map(|&other| {
                let candidate = encoder.solver.artifact_metadata(other).unwrap();
                (candidate != metadata).then_some(candidate)
            })
            .expect("different native root metadata reached");
        let id = exported.ids.answer_id(source).unwrap();
        exported.replace_answer_metadata_for_test(id, other);
        assert_eq!(exported.ids.answer_id(source).unwrap(), id);
        assert_ne!(exported.ledger.try_get(id).unwrap(), &metadata);
    }
    let issuer = exported.ids.identity();
    #[cfg(test)]
    let issuer = if hit_fault(Fault::Export(2)) {
        encoder
            .solver
            .export_checked_artifacts_controlled(snapshot, Vec::new(), control)
            .map_err(repeat_inspection)?
            .ids
            .identity()
    } else {
        issuer
    };
    if issuer != exported.ledger.identity() {
        return Err(RepeatFailure::Export(ExportFailure::Issuer));
    }
    let answer_roots = bind_roots(
        &encoder.solver,
        &exported,
        &answer_roots,
        ExportFailure::AnswerRoots,
    )?;
    let reconstruction_roots = bind_roots(
        &encoder.solver,
        &exported,
        &reconstruction_roots,
        ExportFailure::ReconstructionRoots,
    )?;
    Ok((
        exported,
        ControlledExport {
            issuer,
            answer_roots,
            reconstruction_roots,
            terminal,
            unsat_ledger: None,
        },
    ))
}
