use super::*;
use std::sync::Mutex;

#[derive(Debug, Default)]
pub(super) struct SupportMemo {
    containers: Option<[u64; 3]>,
    values: Vec<Option<AssertionSupport>>,
    #[cfg(test)]
    computations: usize,
    #[cfg(test)]
    pending_visits: usize,
}

impl SupportMemo {
    pub(super) fn clear(&mut self) {
        self.containers = None;
        self.values = Vec::new();
    }

    fn read(
        &mut self,
        containers: [u64; 3],
        entries: &[ArtifactEntry],
        metadata: &[ArtifactMeta],
        root: ArtifactId,
    ) -> Option<AssertionSupport> {
        if self.containers != Some(containers) {
            self.clear();
            self.containers = Some(containers);
        }
        if self.values.len() < entries.len() {
            self.values.resize_with(entries.len(), || None);
        }
        if let Some(known) = self.values.get(root.raw() as usize)?.as_ref() {
            return Some(known.clone());
        }
        let mut pending = vec![(root, false)];
        while let Some((id, ready)) = pending.pop() {
            #[cfg(test)]
            {
                self.pending_visits += 1;
            }
            let raw = id.raw() as usize;
            if self.values.get(raw)?.is_some() {
                continue;
            }
            let entry = entries.get(raw)?;
            if entry.lists_antecedents() {
                return None;
            }
            let support = if entry.right.is_local() {
                let ids = &metadata.get(entry.left.raw() as usize)?.provenance.ids;
                if ids.as_slice().windows(2).any(|pair| pair[0] >= pair[1]) {
                    return None;
                }
                ids.clone()
            } else {
                let (left, right) = entry.parents();
                if left.raw() >= id.raw() || right.raw() >= id.raw() {
                    return None;
                }
                if !ready {
                    pending.push((id, true));
                    pending.extend([(left, false), (right, false)]);
                    continue;
                }
                self.values[left.raw() as usize]
                    .as_ref()?
                    .union_support(self.values[right.raw() as usize].as_ref()?)
            };
            self.values[raw] = Some(support);
            #[cfg(test)]
            {
                self.computations += 1;
            }
        }
        self.values.get(root.raw() as usize)?.clone()
    }
}

pub(super) type BoundMemo<'a> = Option<(&'a Mutex<SupportMemo>, [u64; 3])>;

#[allow(
    clippy::needless_option_as_deref,
    reason = "The test oracle reborrows the same materializer."
)]
pub(super) fn read(
    entries: &[ArtifactEntry],
    metadata: &[ArtifactMeta],
    mut materialized: Option<&mut Vec<OnceLock<Box<ArtifactMeta>>>>,
    positions: Option<&FxHashMap<ArtifactId, usize>>,
    root: ArtifactId,
    memo: BoundMemo<'_>,
) -> Result<AssertionSupport, ArtifactError> {
    // The legacy materializer's shortcut values remain inputs to its own walk.
    let shared = if materialized.is_none() {
        memo.and_then(|(memo, containers)| {
            memo.lock()
                .unwrap()
                .read(containers, entries, metadata, root)
        })
    } else {
        None
    };
    let result = match shared {
        Some(support) => Ok(support),
        None => ArtifactRegistry::persistent_support(
            entries,
            metadata,
            materialized.as_deref_mut(),
            positions,
            root,
        )
        .map(AssertionSupport::from_sorted),
    };
    #[cfg(test)]
    if ancestry::differential::enabled() {
        let fresh =
            ArtifactRegistry::persistent_support(entries, metadata, materialized, positions, root);
        assert_eq!(
            result.as_ref().map(AssertionSupport::as_slice),
            fresh.as_ref().map(Vec::as_slice),
            "persistent support root {}",
            root.raw(),
        );
    }
    result
}

#[cfg(test)]
mod tests;
