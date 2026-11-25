use super::*;

const SLOT_BITS: usize = u64::BITS as usize;

struct StoreRead {
    store: Arc<AncestryStore>,
    marks: Vec<(usize, u64)>,
    generation: usize,
    values: Vec<Option<Result<bool, ArtifactError>>>,
}

impl StoreRead {
    fn select(&mut self, root: ArtifactId) {
        if self.generation == usize::MAX {
            self.marks.fill((0, 0));
            self.generation = 0;
        }
        self.generation += 1;
        if root.is_local() {
            return;
        }
        let state = self.store.state.lock().unwrap();
        self.marks
            .resize(state.nodes.len().div_ceil(SLOT_BITS), (0, 0));
        self.values.resize(state.nodes.len(), None);
        let mut pending = vec![root];
        while let Some(id) = pending.pop() {
            #[cfg(test)]
            record_node_visits_for_test(1);
            let raw = id.raw() as usize;
            let mark = &mut self.marks[raw / SLOT_BITS];
            if mark.0 != self.generation {
                *mark = (self.generation, 0);
            }
            let bit = 1u64 << (raw % SLOT_BITS);
            if mark.1 & bit != 0 {
                continue;
            }
            mark.1 |= bit;
            let node = state.nodes[raw].as_ref().unwrap();
            if let ArtifactAncestrySource::Join(left, right) = node.source {
                pending.extend([left, right]);
            }
        }
    }

    fn read(
        &mut self,
        registry: &ArtifactRegistry,
        raw: usize,
    ) -> (Result<bool, ArtifactError>, bool) {
        if let Some(result) = self.values[raw] {
            return (result, false);
        }
        let node = self.store.state.lock().unwrap().nodes[raw]
            .as_ref()
            .unwrap()
            .clone();
        let result = registry.ancestry_node_matches(node.id, &node);
        self.values[raw] = Some(result);
        (result, true)
    }
}

pub(crate) struct AncestryMatchingPass<'a> {
    registry: &'a ArtifactRegistry,
    stores: FxHashMap<usize, StoreRead>,
    #[cfg(test)]
    comparisons: usize,
}

impl<'a> AncestryMatchingPass<'a> {
    pub(crate) fn new(registry: &'a ArtifactRegistry) -> Self {
        Self {
            registry,
            stores: FxHashMap::default(),
            #[cfg(test)]
            comparisons: 0,
        }
    }

    pub(crate) fn matches(
        &mut self,
        ancestry: &ArtifactAncestry,
        poll: &mut dyn FnMut() -> Result<(), crate::check_control::StopReason>,
    ) -> Result<bool, ArtifactInspectionError> {
        let result = self.matches_root(ancestry, poll);
        #[cfg(test)]
        differential::matching(self.registry, ancestry, &result);
        result
    }

    fn matches_root(
        &mut self,
        ancestry: &ArtifactAncestry,
        poll: &mut dyn FnMut() -> Result<(), crate::check_control::StopReason>,
    ) -> Result<bool, ArtifactInspectionError> {
        if let ArtifactAncestry::Owned { .. } = ancestry {
            return ancestry.matches(self.registry, poll);
        }
        #[cfg(test)]
        if let ArtifactAncestry::Shared {
            private: Some(_), ..
        } = ancestry
        {
            return ancestry.matches(self.registry, poll);
        }
        let ArtifactAncestry::Shared { root, store, .. } = ancestry else {
            unreachable!("owned and private captures are dispatched above")
        };
        let key = Arc::as_ptr(store) as usize;
        let reader = self.stores.entry(key).or_insert_with(|| StoreRead {
            store: store.clone(),
            marks: Vec::new(),
            generation: 0,
            values: Vec::new(),
        });
        reader.select(*root);
        if !root.is_local() {
            for word in 0..=root.raw() as usize / SLOT_BITS {
                let (generation, mut bits) = reader.marks[word];
                if generation != reader.generation {
                    continue;
                }
                while bits != 0 {
                    let raw = word * SLOT_BITS + bits.trailing_zeros() as usize;
                    poll()?;
                    let (result, _fresh) = reader.read(self.registry, raw);
                    #[cfg(test)]
                    if _fresh {
                        self.comparisons += 1;
                    }
                    if !result? {
                        return Ok(false);
                    }
                    bits &= bits - 1;
                }
            }
        }
        poll()?;
        Ok(true)
    }

    #[cfg(test)]
    pub(super) fn comparisons_for_test(&self) -> usize {
        self.comparisons
    }
}

#[cfg(test)]
mod tests;

impl AncestryMatchingPass<'_> {
    #[cfg(any(test, feature = "certify", feature = "proofs"))]
    pub(crate) fn matches_current(
        &mut self,
        ancestry: &ArtifactAncestry,
        control: &crate::check_control::CheckControl,
    ) -> Result<bool, ArtifactInspectionError> {
        if ancestry.is_current_in(self.registry) {
            control.poll()?;
            #[cfg(test)]
            differential::matching(self.registry, ancestry, &Ok(true));
            return Ok(true);
        }
        self.matches(ancestry, &mut || control.poll())
    }
}

#[cfg(test)]
mod current_tests;
