use super::*;

impl AncestryStore {
    /// Captures current registry values before reading summaries of immutable slots.
    pub(crate) fn capture_with_metadata(
        self: &Arc<Self>,
        registry: &ArtifactRegistry,
        root: ArtifactId,
        poll: &mut dyn FnMut() -> Result<(), crate::check_control::StopReason>,
    ) -> Result<(ArtifactAncestry, ArtifactMeta), ArtifactInspectionError> {
        let ancestry = self.capture(registry, root, poll)?;
        let metadata = if root.is_local() {
            registry.metadata(root)?
        } else {
            self.summarized_metadata(root)?
        };
        #[cfg(test)]
        differential::metadata(registry, root, &metadata);
        Ok((ancestry, metadata))
    }

    fn summarized_metadata(&self, root: ArtifactId) -> Result<ArtifactMeta, ArtifactError> {
        // Slots keep their admitted values. These summaries contain assertion ids,
        // not registry liveness, validity decisions, or permission to skip a fill.
        let mut state = self.state.lock().unwrap();
        #[cfg(test)]
        let mut computations = 0;
        let State {
            nodes, supports, ..
        } = &mut *state;
        if supports.len() < nodes.len() {
            supports.resize_with(nodes.len(), || None);
        }
        let mut pending = vec![(root, false)];
        while let Some((id, ready)) = pending.pop() {
            let raw = id.raw() as usize;
            if supports[raw].is_some() {
                continue;
            }
            let node = nodes[raw].as_ref().ok_or(ArtifactError::SuspectLedger)?;
            if !ready {
                if let ArtifactAncestrySource::Join(left, right) = node.source {
                    pending.push((id, true));
                    pending.extend([(left, false), (right, false)]);
                    continue;
                }
            }
            let support = match &node.source {
                ArtifactAncestrySource::Leaf(metadata) => {
                    let ids = metadata.provenance.as_slice();
                    if ids.windows(2).all(|pair| pair[0] < pair[1]) {
                        metadata.provenance.ids.clone()
                    } else {
                        let mut ids = ids.to_vec();
                        ids.sort_unstable();
                        ids.dedup();
                        AssertionSupport::from_sorted(ids.into_boxed_slice().into_vec())
                    }
                }
                ArtifactAncestrySource::Join(left, right) => {
                    // Metadata materialization collects ids independently of leaf
                    // owners and uses the root context's owner for the result.
                    let left = supports[left.raw() as usize].as_ref().unwrap();
                    let right = supports[right.raw() as usize].as_ref().unwrap();
                    left.union_support(right)
                }
            };
            supports[raw] = Some(support);
            #[cfg(test)]
            {
                computations += 1;
            }
        }
        #[cfg(test)]
        {
            state.support_computations += computations;
        }
        let State {
            nodes, supports, ..
        } = &*state;
        let node = nodes[root.raw() as usize]
            .as_ref()
            .ok_or(ArtifactError::SuspectLedger)?;
        match &node.source {
            // A leaf returns its exact admitted metadata; only join support is
            // sorted and deduplicated by the materialization contract.
            ArtifactAncestrySource::Leaf(metadata) => Ok(metadata.clone()),
            ArtifactAncestrySource::Join(_, _) => {
                let support = supports[root.raw() as usize].as_ref().unwrap();
                let ids = match support.as_slice() {
                    [] => AssertionSupport::Empty,
                    &[id] => AssertionSupport::One(id),
                    &[first, second] => AssertionSupport::Two([first, second]),
                    _ => support.clone(),
                };
                ArtifactMeta::new(
                    node.context.validity.discipline(),
                    ProvenanceSet {
                        owner: node.context.owner,
                        ids,
                    },
                    node.context.validity.clone(),
                )
                .map(|metadata| metadata.with_guards(node.context.guards.clone()))
            }
        }
    }
}

#[cfg(test)]
impl PrivateAncestry {
    pub(super) fn metadata(&self, root: ArtifactId) -> Result<ArtifactMeta, ArtifactError> {
        let node = self
            .nodes
            .iter()
            .find(|node| node.id == root)
            .ok_or(ArtifactError::SuspectLedger)?;
        if let ArtifactAncestrySource::Leaf(metadata) = &node.source {
            return Ok(metadata.clone());
        }
        let mut ids = Vec::new();
        for node in &self.nodes {
            if let ArtifactAncestrySource::Leaf(metadata) = &node.source {
                ids.extend_from_slice(metadata.provenance.as_slice());
            }
        }
        ids.sort_unstable();
        ids.dedup();
        ArtifactMeta::new(
            node.context.validity.discipline(),
            ProvenanceSet {
                owner: node.context.owner,
                ids: AssertionSupport::from_sorted(ids),
            },
            node.context.validity.clone(),
        )
        .map(|metadata| metadata.with_guards(node.context.guards.clone()))
    }
}

#[cfg(test)]
mod tests;

impl AssertionSupport {
    pub(in crate::engine::artifact) fn union_support(&self, other: &Self) -> Self {
        if self.shares_storage(other) {
            return self.clone();
        }
        if ProvenanceSet::contains_ids(other.as_slice(), self.as_slice()) {
            return other.clone();
        }
        let mut union = ProvenanceSet {
            owner: 0,
            ids: self.clone(),
        };
        union
            .union_assign(&ProvenanceSet {
                owner: 0,
                ids: other.clone(),
            })
            .expect("equal support owners");
        if !union.ids.shares_storage(self) && !union.ids.shares_storage(other) {
            if let AssertionSupport::Many(ids) = &mut union.ids {
                let ids = Arc::get_mut(ids).unwrap();
                *ids = std::mem::take(ids).into_boxed_slice().into_vec();
            }
        }
        union.ids
    }
}
