use super::*;
use crate::engine::artifact::{ArtifactAncestry, ArtifactRegistry, OccurrenceRegistryStamp};
use crate::engine::encode::structural_capture::{CaptureRevision, StructuralCapture};
#[cfg(test)]
use crate::engine::encode::structural_capture::{
    CapturedClause, CapturedTransientLink, TransientLinkTarget,
};
#[cfg(test)]
use crate::engine::sat::certificate::{RootNormalization, RootNormalizationOutcome};

struct ConsumerInput {
    source: CheckedOccurrenceSource,
    administrative: bool,
    artifact: ArtifactId,
    raw: Vec<Lit>,
    semantic: Vec<Lit>,
    positions: Vec<Option<u32>>,
    ancestry: ArtifactAncestry,
}

#[cfg(test)]
impl PartialEq for ConsumerInput {
    fn eq(&self, other: &Self) -> bool {
        self.source == other.source
            && self.administrative == other.administrative
            && self.artifact == other.artifact
            && self.raw == other.raw
            && self.semantic == other.semantic
            && self.positions == other.positions
            && self.ancestry.same_ids(&other.ancestry)
    }
}

#[cfg(test)]
use crate::engine::artifact::ArtifactMeta;

struct PlanInputs {
    graph_revision: Option<CaptureRevision>,
    #[cfg(test)]
    has_reference: bool,
    view: Arc<CheckedSelectorView>,
    #[cfg(test)]
    introductions: Vec<IntroductionRecipe>,
    #[cfg(test)]
    clauses: Vec<CapturedClause>,
    #[cfg(test)]
    links: Vec<CapturedTransientLink>,
    #[cfg(test)]
    normalizations: Vec<RootNormalization>,
    #[cfg(test)]
    metadata: FxHashMap<usize, ArtifactMeta>,
    #[cfg(test)]
    binding: Option<crate::certify::CheckBinding>,
    #[cfg(test)]
    local_context: Option<ArtifactId>,
    consumers: Vec<ConsumerInput>,
    registry: Option<OccurrenceRegistryStamp>,
}

#[cfg(test)]
fn reference_input<T: Default>(capture: impl FnOnce() -> T) -> T {
    if crate::engine::recompute_switch::reference_walk_enabled() {
        capture()
    } else {
        T::default()
    }
}

impl PlanInputs {
    fn capture(
        graph: &StructuralCapture,
        view: &Arc<CheckedSelectorView>,
        consumers: &[Consumer],
        registry: &ArtifactRegistry,
    ) -> Self {
        Self {
            graph_revision: graph.input_revision(),
            #[cfg(test)]
            has_reference: crate::engine::recompute_switch::reference_walk_enabled(),
            view: view.clone(),
            #[cfg(test)]
            introductions: reference_input(|| graph.introductions().to_vec()),
            #[cfg(test)]
            clauses: reference_input(|| {
                graph
                    .clauses()
                    .iter()
                    .map(|clause| CapturedClause {
                        record: clause.record,
                        ordinal: clause.ordinal,
                        source: clause.source,
                        artifact: clause.artifact,
                    })
                    .collect()
            }),
            #[cfg(test)]
            links: reference_input(|| {
                graph
                    .links()
                    .iter()
                    .map(|link| CapturedTransientLink {
                        artifact: link.artifact,
                        handle: link.handle,
                        record: link.record,
                        target: match &link.target {
                            TransientLinkTarget::Clause(body) => {
                                TransientLinkTarget::Clause(body.clone())
                            }
                            TransientLinkTarget::RootUnit(literal) => {
                                TransientLinkTarget::RootUnit(*literal)
                            }
                        },
                    })
                    .collect()
            }),
            #[cfg(test)]
            normalizations: reference_input(|| {
                graph
                    .normalizations()
                    .iter()
                    .map(|event| RootNormalization {
                        source_artifact: event.source_artifact,
                        source: event.source.clone(),
                        output: event.output.clone(),
                        outcome: match event.outcome {
                            RootNormalizationOutcome::Simplified(id) => {
                                RootNormalizationOutcome::Simplified(id)
                            }
                            RootNormalizationOutcome::Tautology => {
                                RootNormalizationOutcome::Tautology
                            }
                            RootNormalizationOutcome::Satisfied(literal) => {
                                RootNormalizationOutcome::Satisfied(literal)
                            }
                        },
                        reasons: event.reasons.clone(),
                    })
                    .collect()
            }),
            #[cfg(test)]
            metadata: reference_input(|| graph.metadata().clone()),
            #[cfg(test)]
            binding: reference_input(|| graph.capture_binding().cloned()),
            #[cfg(test)]
            local_context: reference_input(|| graph.local_context()),
            consumers: consumers
                .iter()
                .map(|(source, emission, administrative)| ConsumerInput {
                    source: *source,
                    administrative: *administrative,
                    artifact: emission.artifact(),
                    raw: emission.raw().to_vec(),
                    semantic: emission.semantic().to_vec(),
                    positions: emission.positions().to_vec(),
                    ancestry: emission.ancestry().clone(),
                })
                .collect(),
            registry: registry.occurrence_registry_stamp(),
        }
    }

    fn same_current(
        &self,
        graph: &StructuralCapture,
        view: &Arc<CheckedSelectorView>,
        consumers: &[Consumer],
        registry: &ArtifactRegistry,
    ) -> bool {
        let current = self
            .graph_revision
            .as_ref()
            .zip(graph.input_revision().as_ref())
            .is_some_and(|(previous, current)| previous.same_state(current))
            && self.view.same_check(view)
            && self.view.limit() == view.limit()
            && self.consumers.len() == consumers.len()
            && self.consumers.iter().zip(consumers).all(
                |(cached, (source, emission, administrative))| {
                    cached.source == *source
                        && cached.administrative == *administrative
                        && cached.artifact == emission.artifact()
                        && cached.raw.as_slice() == emission.raw()
                        && cached.semantic.as_slice() == emission.semantic()
                        && cached.positions.as_slice() == emission.positions()
                        && cached.ancestry.same_ids(emission.ancestry())
                },
            )
            && matches!((&self.registry, registry.occurrence_registry_stamp()), (Some(left), Some(right)) if left.same_state(&right));
        #[cfg(test)]
        {
            if crate::engine::recompute_switch::reference_walk_enabled() && !self.has_reference {
                return false;
            }
            if self.has_reference && crate::engine::recompute_switch::gate_plan_inputs() {
                let reference = self.same_current_reference(graph, view, consumers, registry);
                return current && reference;
            }
        }
        current
    }
    #[cfg(test)]
    fn same_current_reference(
        &self,
        graph: &StructuralCapture,
        view: &Arc<CheckedSelectorView>,
        consumers: &[Consumer],
        registry: &ArtifactRegistry,
    ) -> bool {
        self.view.same_check(view)
            && self.view.limit() == view.limit()
            && self.introductions.as_slice() == graph.introductions()
            && &self.metadata == graph.metadata()
            && match (&self.binding, graph.capture_binding()) {
                (None, None) => true,
                (Some(left), Some(right)) => left.same_check(right),
                _ => false,
            }
            && self.local_context == graph.local_context()
            && self.clauses.as_slice() == graph.clauses()
            && self.links.as_slice() == graph.links()
            && self.normalizations.as_slice() == graph.normalizations()
            && self.consumers.len() == consumers.len()
            && self.consumers.iter().zip(consumers).all(
                |(cached, (source, emission, administrative))| {
                    cached.source == *source
                        && cached.administrative == *administrative
                        && cached.artifact == emission.artifact()
                        && cached.raw.as_slice() == emission.raw()
                        && cached.semantic.as_slice() == emission.semantic()
                        && cached.positions.as_slice() == emission.positions()
                        && cached.ancestry.same_ids(emission.ancestry())
                },
            )
            && matches!((&self.registry, registry.occurrence_registry_stamp()), (Some(left), Some(right)) if left.same_state(&right))
    }

    #[cfg(test)]
    fn same_inputs(&self, other: &Self) -> bool {
        self.view.same_check(&other.view)
            && self.view.limit() == other.view.limit()
            && self.introductions == other.introductions
            && self.metadata == other.metadata
            && match (&self.binding, &other.binding) {
                (None, None) => true,
                (Some(left), Some(right)) => left.same_check(right),
                _ => false,
            }
            && self.local_context == other.local_context
            && self.clauses == other.clauses
            && self.links == other.links
            && self.normalizations == other.normalizations
            && self.consumers == other.consumers
            && matches!((&self.registry, &other.registry), (Some(left), Some(right)) if left.same_state(right))
    }
}

pub(super) struct PendingPlan {
    inputs: PlanInputs,
    pub(super) plan: replay_plan::ReplayPlan,
    named: Vec<ArtifactId>,
    bound: bool,
}

// The borrows pin every immutable query input and keep a candidate within one request.
pub(in crate::engine::encode::retained_continuation) struct PlanMemo<'a> {
    snapshot: &'a QuerySnapshot,
    control: &'a CheckControl,
    entry: Option<PendingPlan>,
    introductions: Option<(CaptureRevision, Arc<IntroductionIndex>)>,
    dag: Option<Arc<Dag>>,
}

fn missing_recipe() -> RepeatFailure {
    RepeatFailure::Execution(consuming(
        RetainedPreparationError::Rejected(ReuseRejection::CheckedReplay(
            ReplayIncompatibility::MissingRecipe,
        ))
        .into(),
    ))
}

impl<'a> PlanMemo<'a> {
    pub(in crate::engine::encode::retained_continuation) fn new(
        snapshot: &'a QuerySnapshot,
        control: &'a CheckControl,
    ) -> Self {
        Self {
            snapshot,
            control,
            entry: None,
            introductions: None,
            dag: None,
        }
    }

    pub(in crate::engine::encode::retained_continuation) fn introductions(
        &mut self,
        graph: &StructuralCapture,
        control: &CheckControl,
    ) -> Result<Arc<IntroductionIndex>, RepeatFailure> {
        control.poll().map_err(repeat_stopped)?;
        let revision = graph.input_revision();
        let previous = self.introductions.take().filter(|(recorded, _)| {
            revision
                .as_ref()
                .is_some_and(|current| recorded.same_state(current))
        });
        let index = match previous {
            Some((_, index)) => index,
            None => Arc::new(IntroductionIndex::new(graph)),
        };
        #[cfg(test)]
        if crate::engine::recompute_switch::gate_introduction_index() {
            let full = IntroductionIndex::new(graph);
            assert_eq!(
                *index, full,
                "memoized introduction index differs from recomputation"
            );
        }
        self.introductions = revision.map(|revision| (revision, index.clone()));
        Ok(index)
    }

    pub(in crate::engine::encode::retained_continuation) fn dag(
        &mut self,
        snapshot: &QuerySnapshot,
        control: &CheckControl,
    ) -> Result<Arc<Dag>, RepeatFailure> {
        control.poll().map_err(repeat_stopped)?;
        if !std::ptr::eq(self.snapshot, snapshot) || !std::ptr::eq(self.control, control) {
            return Dag::build(snapshot, control)
                .map(Arc::new)
                .map_err(repeat_stopped);
        }
        if self.dag.is_none() {
            self.dag = Some(Arc::new(
                Dag::build(snapshot, control).map_err(repeat_stopped)?,
            ));
        }
        let dag = self.dag.as_ref().expect("a built query DAG").clone();
        #[cfg(test)]
        if crate::engine::recompute_switch::gate_query_dag() {
            let full = Dag::build(snapshot, control).map_err(repeat_stopped)?;
            assert!(
                dag.same_for_test(&full),
                "memoized query DAG differs from recomputation"
            );
        }
        Ok(dag)
    }

    pub(in crate::engine::encode::retained_continuation) fn clear(&mut self) {
        self.entry = None;
    }

    pub(super) fn publish(&mut self, candidate: PendingPlan) {
        self.entry = candidate.bound.then_some(candidate);
    }

    pub(super) fn selection(
        &mut self,
        graph: &StructuralCapture,
        snapshot: &QuerySnapshot,
        control: &CheckControl,
        view: &Arc<CheckedSelectorView>,
        consumers: &[Consumer],
        registry: &ArtifactRegistry,
    ) -> Result<PendingPlan, RepeatFailure> {
        control.poll().map_err(repeat_stopped)?;
        let bound = std::ptr::eq(self.snapshot, snapshot) && std::ptr::eq(self.control, control);
        let previous = self.entry.take();
        let previous = previous
            .filter(|entry| bound && entry.inputs.same_current(graph, view, consumers, registry));
        control.poll().map_err(repeat_stopped)?;
        let (inputs, plan, named) = if let Some(previous) = previous {
            // Reuse carries selections only; validity and readability are checked in this seal.
            for record in &previous.plan.records {
                control.poll().map_err(repeat_stopped)?;
                if let Some(metadata) = graph.metadata().get(record) {
                    metadata
                        .validate_for(snapshot)
                        .map_err(|_| missing_recipe())?;
                }
            }
            for &artifact in &previous.named {
                control.poll().map_err(repeat_stopped)?;
                if !registry.contains(artifact) {
                    return Err(missing_recipe());
                }
            }
            #[cfg(test)]
            record_selection_for_test(true);
            (previous.inputs, previous.plan, previous.named)
        } else {
            #[cfg(test)]
            record_selection_for_test(false);
            let inputs = PlanInputs::capture(graph, view, consumers, registry);
            control.poll().map_err(repeat_stopped)?;
            let named = std::cell::RefCell::new(Vec::new());
            let plan = replay_plan::ReplayPlan::from_survivors(
                graph,
                snapshot,
                control,
                view,
                consumers
                    .iter()
                    .map(|(source, emission, administrative)| (*source, emission, *administrative)),
                |artifact| {
                    named.borrow_mut().push(artifact);
                    registry.contains(artifact)
                },
            )
            .map_err(|error| RepeatFailure::Execution(consuming(error.into())))?;
            (inputs, plan, named.into_inner())
        };
        control.poll().map_err(repeat_stopped)?;
        #[cfg(test)]
        if !readiness_oracle_active_for_test() && crate::engine::recompute_switch::gate_plan() {
            let full = replay_plan::ReplayPlan::from_survivors(
                graph,
                snapshot,
                control,
                view,
                consumers
                    .iter()
                    .map(|(source, emission, administrative)| (*source, emission, *administrative)),
                |artifact| registry.contains(artifact),
            )
            .map_err(|error| RepeatFailure::Execution(consuming(error.into())))?;
            record_comparison_for_test(plan == full);
            assert_eq!(
                plan, full,
                "reused replay selection disagrees with recomputation"
            );
        }
        Ok(PendingPlan {
            inputs,
            plan,
            named,
            bound,
        })
    }
}

#[cfg(test)]
#[derive(Clone, Copy, Default, Debug)]
pub(in crate::engine::encode) struct PlanObservations {
    pub(in crate::engine::encode) computed: usize,
    pub(in crate::engine::encode) reused: usize,
    pub(in crate::engine::encode) compared: usize,
    pub(in crate::engine::encode) mismatches: usize,
}

#[cfg(test)]
thread_local! {
    static OBSERVATIONS: std::cell::RefCell<PlanObservations> = const {
        std::cell::RefCell::new(PlanObservations { computed: 0, reused: 0, compared: 0, mismatches: 0 })
    };
}

#[cfg(test)]
fn record_selection_for_test(reused: bool) {
    OBSERVATIONS.with(|observations| {
        let mut observations = observations.borrow_mut();
        if reused {
            observations.reused += 1;
        } else {
            observations.computed += 1;
        }
    });
}

#[cfg(test)]
fn record_comparison_for_test(equal: bool) {
    OBSERVATIONS.with(|observations| {
        let mut observations = observations.borrow_mut();
        observations.compared += 1;
        observations.mismatches += usize::from(!equal);
    });
}

#[cfg(test)]
pub(super) fn observations_for_test() -> PlanObservations {
    OBSERVATIONS.with(|observations| *observations.borrow())
}

#[cfg(test)]
mod tests;
