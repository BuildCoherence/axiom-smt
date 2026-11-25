//! The owned structural capture graph a checking certificate seals at
//! detach, carried by the retained owner through attach, purge, and
//! finish before the next detach re-seals it.

use super::super::sat::retained::RetainedCheckId;
use super::structural_capture::{CaptureStorage, StructuralCapture};
use crate::engine::retained::ReplayIncompatibility;

/// Record counts sealed with the graph so a partially transferred or
/// later-tampered graph is rejected without a census walk.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in crate::engine) struct RecordCounts {
    pub(super) introductions: usize,
    pub(super) clauses: usize,
    pub(super) metadata: usize,
    pub(super) links: usize,
    pub(super) local_context: Option<crate::engine::artifact::ArtifactId>,
    pub(super) artifacts: usize,
    pub(super) normalizations: usize,
}

/// The sealed capture graph plus the transaction stamp that owns it.
pub(crate) struct CaptureCarrier {
    graph: StructuralCapture,
    stamp: RetainedCheckId,
    counts: RecordCounts,
    #[cfg(test)]
    disposal_probe: Option<crate::engine::retained::PayloadDropProbe>,
}

impl CaptureCarrier {
    /// Seal the moved graph under the transaction the carrier is stored for.
    pub(super) fn seal(graph: StructuralCapture, stamp: RetainedCheckId) -> Self {
        let counts = graph.record_counts();
        Self {
            graph,
            stamp,
            counts,
            #[cfg(test)]
            disposal_probe: None,
        }
    }
    #[cfg(test)]
    pub(super) fn observe_disposal_for_test(
        &mut self,
        probe: crate::engine::retained::PayloadDropProbe,
    ) {
        self.disposal_probe = Some(probe);
    }
    #[allow(
        dead_code,
        reason = "Retained checked attachment hooks compile without a replay driver."
    )]
    pub(super) fn graph(&self) -> &StructuralCapture {
        &self.graph
    }
    #[allow(
        dead_code,
        reason = "Retained checked attachment hooks compile without a replay driver."
    )]
    pub(super) fn stamp(&self) -> &RetainedCheckId {
        &self.stamp
    }
    #[allow(
        dead_code,
        reason = "Retained checked attachment hooks compile without a replay driver."
    )]
    pub(super) fn counts(&self) -> &RecordCounts {
        &self.counts
    }
    /// Transfer validation against the transaction the sink is attaching for:
    /// a sealed failure, a foreign owner, a stale or recaptured transaction,
    /// or a graph that no longer matches its sealed counts is rejected.
    pub(in crate::engine) fn validate(
        &self,
        state: &RetainedCheckId,
    ) -> Result<(), ReplayIncompatibility> {
        if let Some(reason) = self.graph.failure() {
            return Err(reason);
        }
        if self.stamp.owner != state.owner || self.stamp.incarnation != state.incarnation {
            return Err(ReplayIncompatibility::AlienRecipe);
        }
        if self.stamp.ordinal != state.ordinal || !self.stamp.capture.same_identity(&state.capture)
        {
            return Err(ReplayIncompatibility::MissingRecipe);
        }
        if self.counts != self.graph.record_counts() {
            return Err(ReplayIncompatibility::InvalidRecipe);
        }
        Ok(())
    }

    #[cfg(test)]
    pub(super) fn reseal_counts_for_test(&mut self) {
        self.counts = self.graph.record_counts();
    }

    #[cfg(test)]
    pub(super) fn graph_mut_for_test(&mut self) -> &mut StructuralCapture {
        &mut self.graph
    }

    #[cfg(test)]
    pub(super) fn latch_failure_for_test(&mut self, reason: ReplayIncompatibility) {
        self.graph.reject(reason);
    }

    #[cfg(test)]
    pub(super) fn truncate_introductions_for_test(&mut self, keep: usize) {
        self.graph.truncate_introductions_for_test(keep);
    }

    #[cfg(test)]
    pub(super) fn truncate_links_for_test(&mut self, keep: usize) {
        self.graph.truncate_links_for_test(keep);
    }
}

#[cfg(test)]
impl Drop for CaptureCarrier {
    fn drop(&mut self) {
        if let Some(probe) = &mut self.disposal_probe {
            probe.introductions = self.graph.introductions().len();
            probe.capture_failure = self.graph.failure();
        }
    }
}
