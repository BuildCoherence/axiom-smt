use super::*;
use crate::engine::artifact::ArtifactRetirement;
use crate::engine::retained::CompatibilityEvidence;
use crate::engine::sat::retained::{ConsumerCounts, ProspectiveCheck, RootCheckpoint};

type OwnerGuard<'old, 'a, P> =
    MoveGuard<'a, Owner<'old, P>, Failure, fn(Owner<'old, P>, &CheckControl, Option<Failure>)>;
type SinkGuard<'a, P> =
    MoveGuard<'a, Sink<'a, P>, Failure, fn(Sink<'a, P>, &CheckControl, Option<Failure>)>;
type Detached<'a, P> = crate::engine::retained::DetachedRetainedEngine<
    'a,
    TransientCertificateFailure,
    <P as ProofPolicy>::ProofClauses,
    <Sink<'a, P> as sat::certificate::ConsumptionSink>::Error,
>;
type DetachResult<'old, 'a, P> = Result<
    (
        Detached<'a, P>,
        Sink<'old, P>,
        SinkGuard<'a, P>,
        CompatibilityEvidence,
    ),
    ContinuationRefusal<'old, 'a, P>,
>;

pub(super) struct PreviewHandoff<'old, 'a, P: ProofPolicy> {
    owner: OwnerGuard<'old, 'a, P>,
    sink: SinkGuard<'a, P>,
    evidence: CompatibilityEvidence,
    snapshot: &'a QuerySnapshot,
    control: &'a CheckControl,
}

// Only the consuming handoff constructs this evidence, without exposing its owner.
pub(in crate::engine) struct DetachPreparation {
    _roots: Vec<ArtifactId>,
    descriptor: ProspectiveCheck,
    root: RootCheckpoint,
    consumers: ConsumerCounts,
    retirement: ArtifactRetirement,
    obsolete: crate::engine::hash::FxHashSet<CheckedOccurrenceSource>,
}

impl DetachPreparation {
    pub(in crate::engine) fn into_parts(
        self,
    ) -> (
        ProspectiveCheck,
        RootCheckpoint,
        ConsumerCounts,
        ArtifactRetirement,
        crate::engine::hash::FxHashSet<CheckedOccurrenceSource>,
    ) {
        (
            self.descriptor,
            self.root,
            self.consumers,
            self.retirement,
            self.obsolete,
        )
    }
}

impl<'old, 'a, P: ProofPolicy> PreviewHandoff<'old, 'a, P>
where
    P::ProofClauses: Send + 'static,
{
    pub(super) fn new(
        mut owner: OwnerGuard<'old, 'a, P>,
        mut sink: SinkGuard<'a, P>,
        snapshot: &'a QuerySnapshot,
        control: &'a CheckControl,
    ) -> Result<Self, ContinuationRefusal<'old, 'a, P>> {
        #[cfg(test)]
        OBSERVATION.with(|state| state.borrow_mut().compatibility_passes += 1);
        let evidence = match owner.preview_compatibility(&*sink, snapshot, control) {
            Ok(evidence) => evidence,
            Err(Failure::Preparation(RetainedPreparationError::Rejected(
                ReuseRejection::CheckedReplay(
                    reason @ (ReplayIncompatibility::MissingRecipe
                    | ReplayIncompatibility::CyclicRecipe
                    | ReplayIncompatibility::AlienRecipe),
                ),
            ))) => {
                return Err(ContinuationRefusal::Reusable {
                    owner: Box::new(owner.take()),
                    sink: Box::new(sink.take()),
                    reason,
                })
            }
            Err(error) => {
                let _ = owner.record::<()>(Err(error));
                let _ = sink.record::<()>(Err(error));
                return Err(ContinuationRefusal::Consumed(consuming(error)));
            }
        };
        Ok(Self {
            owner,
            sink,
            evidence,
            snapshot,
            control,
        })
    }

    pub(super) fn repeat_context(&self) -> (Vec<crate::session::AssertionId>, bool) {
        let binding = self
            .owner
            .solver
            .certificate
            .structural_capture
            .capture_binding();
        (
            binding
                .map(|binding| binding.assertion_ids().collect())
                .unwrap_or_default(),
            binding.is_none_or(|binding| !binding.assumptions().is_empty()),
        )
    }

    pub(super) fn detach(mut self) -> DetachResult<'old, 'a, P> {
        let snapshot = self.snapshot;
        let control = self.control;
        #[cfg(test)]
        {
            if hit_fault(Fault::DetachFailure) {
                self.owner.solver.invalidate_retained_owner_for_test();
            }
            if hit_fault(Fault::DetachRejected) {
                self.owner.solver.foreign_detach_owner_for_test(snapshot);
            }
            if hit_fault(Fault::IssueCapacity) {
                self.owner.solver.exhaust_retained_ordinals_for_test();
            }
            if crate::engine::recompute_switch::gate_preview_handoff() {
                let reference =
                    match self
                        .owner
                        .preview_compatibility(&*self.sink, snapshot, control)
                    {
                        Ok(reference) => reference,
                        Err(error) => {
                            let _ = self.owner.record::<()>(Err(error));
                            let _ = self.sink.record::<()>(Err(error));
                            return Err(ContinuationRefusal::Consumed(consuming(error)));
                        }
                    };
                assert_eq!(
                    self.evidence.roots, reference.roots,
                    "preview root inspection differs at detach"
                );
                assert_eq!(
                    self.evidence.seed.root, reference.seed.root,
                    "preview checkpoint differs at detach"
                );
                assert_eq!(
                    self.evidence.seed.consumers, reference.seed.consumers,
                    "preview census differs at detach"
                );
                assert!(
                    self.evidence
                        .seed
                        .retirement
                        .same_retirement_for_test(&reference.seed.retirement),
                    "preview retirement differs at detach"
                );
                assert_eq!(
                    self.evidence.seed.obsolete, reference.seed.obsolete,
                    "semantic retirement preview differs at detach"
                );
                self.owner
                    .solver
                    .compare_semantic_preview_for_test(&reference.seed);
            } else {
                self.owner.solver.discard_semantic_previews_for_test();
            }
        }
        let preparation = DetachPreparation {
            _roots: std::mem::take(&mut self.evidence.roots),
            descriptor: self.evidence.seed.descriptor.clone(),
            root: self.evidence.seed.root,
            consumers: self.evidence.seed.consumers,
            retirement: std::mem::take(&mut self.evidence.seed.retirement),
            obsolete: std::mem::take(&mut self.evidence.seed.obsolete),
        };
        #[cfg(test)]
        if hit_fault(Fault::DescriptorDifference) {
            self.evidence.seed.descriptor.shift_ordinal_for_test();
        }
        let detached = self
            .owner
            .take()
            .detach_checked_previewed(snapshot, control, preparation);
        let (detached, old) = match self.sink.record(detached) {
            Ok(pair) => pair,
            Err(error) => return Err(ContinuationRefusal::Consumed(consuming(error))),
        };
        Ok((detached, old, self.sink, self.evidence))
    }
}

#[cfg(test)]
pub(super) fn prediction_difference_for_test<'old, 'a>(
    owner: Owner<'old, sat::certificate::NoLrat>,
    sink: Sink<'a, sat::certificate::NoLrat>,
    snapshot: &'a QuerySnapshot,
    control: &'a CheckControl,
) {
    let owner: OwnerGuard<'old, 'a, sat::certificate::NoLrat> =
        MoveGuard::new(owner, control, dispose_owner::<sat::certificate::NoLrat>);
    let sink: SinkGuard<'a, sat::certificate::NoLrat> =
        MoveGuard::new(sink, control, dispose_sink::<sat::certificate::NoLrat>);
    let handoff =
        PreviewHandoff::new(owner, sink, snapshot, control).unwrap_or_else(|_| panic!("preview"));
    handoff.owner.solver.clear_semantic_preview_for_test();
    let _ = handoff.detach();
}

#[cfg(test)]
pub(in crate::engine::encode) fn altered_handoff_for_test<'old, 'a>(
    owner: Owner<'old, sat::certificate::NoLrat>,
    sink: Sink<'a, sat::certificate::NoLrat>,
    snapshot: &'a QuerySnapshot,
    control: &'a CheckControl,
    field: usize,
) -> bool {
    let owner: OwnerGuard<'old, 'a, sat::certificate::NoLrat> =
        MoveGuard::new(owner, control, dispose_owner::<sat::certificate::NoLrat>);
    let sink: SinkGuard<'a, sat::certificate::NoLrat> =
        MoveGuard::new(sink, control, dispose_sink::<sat::certificate::NoLrat>);
    let mut handoff =
        PreviewHandoff::new(owner, sink, snapshot, control).unwrap_or_else(|_| panic!("preview"));
    match field {
        0 => {
            handoff
                .evidence
                .roots
                .push(handoff.evidence.seed.survivors[0].1.artifact());
        }
        1 => handoff.evidence.seed.root.trail += 1,
        2 => handoff.evidence.seed.consumers.units += 1,
        3 => handoff.evidence.seed.retirement = ArtifactRetirement::default(),
        4 => {
            assert!(handoff
                .evidence
                .seed
                .obsolete
                .insert(handoff.evidence.seed.survivors[0].0));
        }
        5 => {
            let mut descriptor = handoff.evidence.seed.descriptor.clone();
            descriptor.shift_ordinal_for_test();
            let preparation = DetachPreparation {
                _roots: handoff.evidence.roots,
                descriptor,
                root: handoff.evidence.seed.root,
                consumers: handoff.evidence.seed.consumers,
                retirement: handoff.evidence.seed.retirement,
                obsolete: handoff.evidence.seed.obsolete,
            };
            return handoff
                .owner
                .take()
                .detach_checked_previewed(snapshot, control, preparation)
                .is_err();
        }
        _ => panic!("unknown handoff field"),
    }
    handoff.detach().is_err()
}
