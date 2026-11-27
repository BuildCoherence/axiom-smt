use super::*;
mod matching;
mod metadata;
mod validation;
use crate::engine::hash::FxHashSet;
pub(crate) use matching::AncestryMatchingPass;
use std::sync::Mutex;
pub(super) use validation::{RegistryIdentity, RegistryVec};

#[derive(Default)]
struct State {
    registry: Option<Arc<RegistryIdentity>>,
    containers: [u64; 3],
    nodes: Vec<Option<Arc<ArtifactAncestryNode>>>,
    validated: Vec<u64>,
    supports: Vec<Option<AssertionSupport>>,
    #[cfg(test)]
    validation_reads: usize,
    #[cfg(test)]
    support_computations: usize,
    #[cfg(any(test, feature = "certify", feature = "proofs"))]
    owner_memo: Option<(u64, Vec<Option<bool>>)>,
}

impl State {
    fn is_bound_to(&self, registry: &ArtifactRegistry) -> bool {
        self.registry
            .as_ref()
            .is_some_and(|known| Arc::ptr_eq(known, &registry.identity))
            && self.containers == registry.validation_containers()
    }
}

#[derive(Default)]
pub(crate) struct AncestryStore {
    state: Mutex<State>,
}

impl AncestryStore {
    fn bind(&self, registry: &ArtifactRegistry) -> Result<(), ArtifactError> {
        let mut state = self.state.lock().unwrap();
        match &state.registry {
            Some(identity) if !Arc::ptr_eq(identity, &registry.identity) => {
                Err(ArtifactError::SuspectLedger)
            }
            Some(_) => Ok(()),
            None => {
                state.registry = Some(registry.identity.clone());
                state.containers = registry.validation_containers();
                Ok(())
            }
        }
    }

    fn admit(
        &self,
        node: ArtifactAncestryNode,
    ) -> Result<Arc<ArtifactAncestryNode>, ArtifactError> {
        let mut state = self.state.lock().unwrap();
        let raw = node.id.raw() as usize;
        // One slot holds one raw id and one value. Joins name present lower slots,
        // so every admitted closure has unique nodes and no missing or cyclic edge.
        if let Some(known) = state.nodes.get(raw).and_then(Option::as_ref) {
            return if **known == node {
                Ok(known.clone())
            } else {
                Err(ArtifactError::SuspectLedger)
            };
        }
        if let ArtifactAncestrySource::Join(left, right) = node.source {
            for parent in [left, right] {
                if parent.raw() >= node.id.raw()
                    || state
                        .nodes
                        .get(parent.raw() as usize)
                        .is_none_or(Option::is_none)
                {
                    return Err(ArtifactError::SuspectLedger);
                }
            }
        }
        if state.nodes.len() <= raw {
            state.nodes.resize_with(raw + 1, || None);
        }
        let node = Arc::new(node);
        state.nodes[raw] = Some(node.clone());
        Ok(node)
    }

    fn refill(&self, registry: &ArtifactRegistry, id: ArtifactId) -> Result<(), ArtifactError> {
        #[cfg(test)]
        {
            self.state.lock().unwrap().validation_reads += 1;
        }
        let known = self
            .state
            .lock()
            .unwrap()
            .nodes
            .get(id.raw() as usize)
            .and_then(Option::as_ref)
            .cloned();
        if let Some(known) = known {
            return if registry.ancestry_node_matches(id, &known)? {
                Ok(())
            } else {
                Err(ArtifactError::SuspectLedger)
            };
        }
        self.admit(registry.ancestry_node(id)?)?;
        Ok(())
    }

    pub(crate) fn fill(
        &self,
        registry: &ArtifactRegistry,
        root: ArtifactId,
        poll: &mut dyn FnMut() -> Result<(), crate::check_control::StopReason>,
    ) -> Result<(), ArtifactInspectionError> {
        if let Some(error) = registry.failure {
            return Err(error.into());
        }
        registry.shape().require(JoinShape::Pairs)?;
        poll()?;
        let revision = registry.validation_revision().filter(|_| {
            let state = self.state.lock().unwrap();
            state.registry.is_none() || state.is_bound_to(registry)
        });
        let selected = self.select_unvalidated(registry, root, revision, poll)?;
        self.bind(registry)?;
        let revision = revision.filter(|_| self.state.lock().unwrap().is_bound_to(registry));
        for id in selected {
            poll()?;
            self.refill(registry, id)?;
            if let Some(revision) = revision {
                let mut state = self.state.lock().unwrap();
                let raw = id.raw() as usize;
                if state.validated.len() <= raw {
                    state.validated.resize(raw + 1, 0);
                }
                // Ascending refill publishes a join only after both parents succeed.
                state.validated[raw] = revision;
            }
        }
        poll()?;
        Ok(())
    }

    fn select_unvalidated(
        &self,
        registry: &ArtifactRegistry,
        root: ArtifactId,
        revision: Option<u64>,
        poll: &mut dyn FnMut() -> Result<(), crate::check_control::StopReason>,
    ) -> Result<Vec<ArtifactId>, ArtifactInspectionError> {
        let mut selected = Vec::new();
        let mut seen = FxHashSet::default();
        let mut pending = vec![root];
        while let Some(id) = pending.pop() {
            poll()?;
            if id.is_local() || !seen.insert(id) {
                continue;
            }
            let validated = revision.is_some_and(|revision| {
                let state = self.state.lock().unwrap();
                state.is_bound_to(registry)
                    && state.validated.get(id.raw() as usize) == Some(&revision)
            });
            if validated {
                continue;
            }
            selected.push(id);
            let entry = registry.entry(id)?;
            if !entry.right.is_local() {
                let (left, right) = entry.parents();
                if left.raw() >= id.raw() || right.raw() >= id.raw() {
                    return Err(ArtifactError::SuspectLedger.into());
                }
                pending.extend([left, right]);
            }
        }
        selected.sort_unstable_by_key(|id| id.raw());
        poll()?;
        Ok(selected)
    }

    #[cfg(test)]
    pub(crate) fn validation_reads_for_test(&self) -> usize {
        self.state.lock().unwrap().validation_reads
    }

    pub(crate) fn capture(
        self: &Arc<Self>,
        registry: &ArtifactRegistry,
        root: ArtifactId,
        poll: &mut dyn FnMut() -> Result<(), crate::check_control::StopReason>,
    ) -> Result<ArtifactAncestry, ArtifactInspectionError> {
        let result = self
            .fill(registry, root, poll)
            .map(|()| self.ancestry(root));
        #[cfg(test)]
        differential::check(registry, root, &result);
        result
    }

    fn ancestry(self: &Arc<Self>, root: ArtifactId) -> ArtifactAncestry {
        ArtifactAncestry::Shared {
            root,
            store: self.clone(),
            #[cfg(test)]
            private: None,
        }
    }

    #[cfg(any(test, feature = "certify"))]
    fn contains(&self, root: ArtifactId, target: ArtifactId) -> bool {
        if target.is_local() || root.is_local() || target.raw() > root.raw() {
            return false;
        }
        let state = self.state.lock().unwrap();
        let mut seen = FxHashSet::default();
        let mut pending = vec![root];
        while let Some(id) = pending.pop() {
            if !seen.insert(id) {
                continue;
            }
            if let Some(node) = state.nodes.get(id.raw() as usize).and_then(Option::as_ref) {
                if node.id == target {
                    return true;
                }
                if let ArtifactAncestrySource::Join(left, right) = node.source {
                    pending.extend(
                        [left, right]
                            .into_iter()
                            .filter(|id| id.raw() >= target.raw()),
                    );
                }
            }
        }
        false
    }

    #[cfg(test)]
    pub(crate) fn capacity(&self) -> usize {
        self.state.lock().unwrap().nodes.capacity()
    }

    fn closure(&self, root: ArtifactId) -> Vec<Arc<ArtifactAncestryNode>> {
        let mut nodes = Vec::new();
        {
            let state = self.state.lock().unwrap();
            let mut seen = FxHashSet::default();
            let mut pending = vec![root];
            while let Some(id) = pending.pop() {
                if id.is_local() || !seen.insert(id) {
                    continue;
                }
                if let Some(node) = state.nodes.get(id.raw() as usize).and_then(Option::as_ref) {
                    nodes.push(node.clone());
                    if let ArtifactAncestrySource::Join(left, right) = node.source {
                        pending.extend([left, right]);
                    }
                }
            }
        }
        nodes.sort_unstable_by_key(|node| node.id.raw());
        nodes
    }

    #[cfg(any(test, feature = "certify", feature = "proofs"))]
    fn same_owner(&self, root: ArtifactId, owner: u64) -> bool {
        if root.is_local() {
            return true;
        }
        let mut state = self.state.lock().unwrap();
        let State {
            nodes, owner_memo, ..
        } = &mut *state;
        if owner_memo.as_ref().is_none_or(|(known, _)| *known != owner) {
            *owner_memo = Some((owner, Vec::new()));
        }
        let table = &mut owner_memo.as_mut().unwrap().1;
        if table.len() < nodes.len() {
            table.resize(nodes.len(), None);
        }
        let mut pending = vec![(root, false)];
        while let Some((id, ready)) = pending.pop() {
            let raw = id.raw() as usize;
            if table.get(raw).is_none_or(Option::is_some) {
                continue;
            }
            let Some(node) = nodes[raw].as_ref() else {
                continue;
            };
            if !ready {
                if let ArtifactAncestrySource::Join(left, right) = node.source {
                    pending.push((id, true));
                    pending.extend([(left, false), (right, false)]);
                    continue;
                }
            }
            let mut valid = node.context.owner == owner;
            if let ArtifactAncestrySource::Join(left, right) = node.source {
                valid &= [left, right]
                    .into_iter()
                    .all(|parent| matches!(table.get(parent.raw() as usize), Some(Some(true))));
            }
            table[raw] = Some(valid);
        }
        matches!(table.get(root.raw() as usize), Some(Some(true)))
    }

    #[cfg(any(test, feature = "certify", feature = "proofs"))]
    fn structure_defect(&self, _root: ArtifactId) -> Option<AncestryDefect> {
        None
    }

    #[cfg(test)]
    pub(crate) fn node_count(&self) -> usize {
        self.state.lock().unwrap().nodes.iter().flatten().count()
    }
}

#[derive(Clone)]
pub(crate) enum ArtifactAncestry {
    /// A frozen node vector: a one-shot capture owns its closure, with no store
    /// to re-validate against or drop after the hand-over.
    Owned { nodes: Box<[ArtifactAncestryNode]> },
    /// A lineage inside a shared store, where several captures may hold into
    /// the same tables and each node re-validates per registry revision.
    Shared {
        root: ArtifactId,
        store: Arc<AncestryStore>,
        #[cfg(test)]
        private: Option<PrivateAncestry>,
    },
}

impl ArtifactAncestry {
    #[cfg(test)]
    pub(crate) fn held_allocations_for_test(
        &self,
        owned: &mut FxHashMap<usize, usize>,
        shared: &mut FxHashMap<usize, usize>,
    ) {
        fn vector<T>(value: &Vec<T>, allocations: &mut FxHashMap<usize, usize>) {
            if value.capacity() != 0 {
                allocations.insert(
                    value.as_ptr() as usize,
                    value.capacity() * std::mem::size_of::<T>(),
                );
            }
        }
        fn arc<T>(value: &Arc<T>, allocations: &mut FxHashMap<usize, usize>) -> bool {
            allocations
                .insert(
                    Arc::as_ptr(value) as usize,
                    std::mem::size_of::<T>() + 2 * std::mem::size_of::<usize>(),
                )
                .is_none()
        }
        fn scope(value: &ScopeToken, allocations: &mut FxHashMap<usize, usize>) {
            let mut next = Some(&value.0);
            while let Some(value) = next {
                if !arc(value, allocations) {
                    break;
                }
                next = value.parent.as_ref();
            }
        }
        fn validity(value: &ValidityContext, allocations: &mut FxHashMap<usize, usize>) {
            match value {
                ValidityContext::Local => {}
                ValidityContext::Scoped(value) => scope(value, allocations),
                ValidityContext::SingleQuery(value) => {
                    if arc(value, allocations) {
                        allocations.insert(
                            value.assumptions.as_ptr() as usize,
                            std::mem::size_of_val(&*value.assumptions),
                        );
                        scope(&value.scope, allocations);
                    }
                }
            }
        }
        fn guards(value: &PhysicalGuards, allocations: &mut FxHashMap<usize, usize>) {
            if let Some(value) = &value.0 {
                if arc(value, allocations) {
                    vector(value, allocations);
                }
            }
        }
        fn support(value: &AssertionSupport, allocations: &mut FxHashMap<usize, usize>) {
            if let AssertionSupport::Many(value) = value {
                if arc(value, allocations) {
                    vector(value, allocations);
                }
            }
        }
        fn node(value: &ArtifactAncestryNode, allocations: &mut FxHashMap<usize, usize>) {
            validity(&value.context.validity, allocations);
            guards(&value.context.guards, allocations);
            if let ArtifactAncestrySource::Leaf(value) = &value.source {
                validity(&value.validity, allocations);
                guards(&value.guards, allocations);
                support(&value.provenance.ids, allocations);
            }
        }
        let (store, private) = match self {
            Self::Owned { nodes } => {
                owned.insert(nodes.as_ptr() as usize, std::mem::size_of_val(&**nodes));
                for value in nodes {
                    node(value, shared);
                }
                return;
            }
            Self::Shared { store, private, .. } => (store, private),
        };
        if let Some(value) = private {
            owned.insert(
                value.nodes.as_ptr() as usize,
                std::mem::size_of_val(&*value.nodes),
            );
            for value in &value.nodes {
                node(value, shared);
            }
        }
        if !arc(store, owned) {
            return;
        }
        let state = store.state.lock().unwrap();
        vector(&state.nodes, owned);
        vector(&state.validated, owned);
        vector(&state.supports, owned);
        if let Some((_, values)) = &state.owner_memo {
            vector(values, owned);
        }
        for value in state.nodes.iter().flatten() {
            if arc(value, owned) {
                node(value, shared);
            }
        }
        for value in state.supports.iter().flatten() {
            support(value, shared);
        }
    }

    #[cfg(any(test, feature = "certify"))]
    pub(crate) fn contains(&self, id: ArtifactId) -> bool {
        #[cfg(test)]
        if let Self::Shared {
            private: Some(private),
            ..
        } = self
        {
            return private.contains(id);
        }
        match self {
            Self::Owned { nodes } => nodes.iter().any(|node| node.id == id),
            Self::Shared { root, store, .. } => store.contains(*root, id),
        }
    }

    #[cfg(any(test, feature = "certify", feature = "proofs"))]
    pub(crate) fn same_owner(&self, owner: u64) -> bool {
        #[cfg(test)]
        if let Self::Shared {
            private: Some(private),
            ..
        } = self
        {
            return private.same_owner(owner);
        }
        match self {
            Self::Owned { nodes } => nodes.iter().all(|node| node.context.owner == owner),
            Self::Shared { root, store, .. } => store.same_owner(*root, owner),
        }
    }

    #[cfg(any(test, feature = "certify", feature = "proofs"))]
    pub(crate) fn structure_defect(&self) -> Option<AncestryDefect> {
        #[cfg(test)]
        if let Self::Shared {
            private: Some(private),
            ..
        } = self
        {
            return private.structure_defect();
        }
        match self {
            Self::Owned { nodes } => structure_defect_of(nodes),
            Self::Shared { root, store, .. } => store.structure_defect(*root),
        }
    }

    #[cfg(any(test, feature = "certify"))]
    pub(crate) fn ids(&self) -> impl Iterator<Item = ArtifactId> {
        self.nodes().into_iter().map(|node| node.id)
    }

    fn nodes(&self) -> Vec<Arc<ArtifactAncestryNode>> {
        #[cfg(test)]
        if let Self::Shared {
            private: Some(private),
            ..
        } = self
        {
            let nodes: Vec<_> = private.nodes.iter().cloned().map(Arc::new).collect();
            record_node_visits_for_test(nodes.len());
            return nodes;
        }
        let nodes: Vec<_> = match self {
            Self::Owned { nodes } => nodes.iter().cloned().map(Arc::new).collect(),
            Self::Shared { root, store, .. } => store.closure(*root),
        };
        #[cfg(test)]
        record_node_visits_for_test(nodes.len());
        nodes
    }

    #[cfg(any(test, feature = "certify"))]
    fn same_shared(&self, other: &Self) -> bool {
        #[cfg(test)]
        if matches!(
            self,
            Self::Shared {
                private: Some(_),
                ..
            }
        ) || matches!(
            other,
            Self::Shared {
                private: Some(_),
                ..
            }
        ) {
            return false;
        }
        matches!((self, other),
            (Self::Shared { root: left, store: left_store, .. },
             Self::Shared { root: right, store: right_store, .. })
                if left == right && Arc::ptr_eq(left_store, right_store))
    }

    #[cfg(any(test, feature = "certify"))]
    pub(crate) fn same_ids(&self, other: &Self) -> bool {
        self.same_shared(other) || self.ids().eq(other.ids())
    }

    #[cfg(test)]
    pub(crate) fn replace_ids_for_test(&mut self, ids: Vec<ArtifactId>) {
        *self = Self::Owned {
            nodes: ids
                .into_iter()
                .map(|id| ArtifactAncestryNode {
                    id,
                    context: ArtifactContext {
                        owner: 0,
                        validity: ValidityContext::Local,
                        guards: PhysicalGuards::default(),
                    },
                    source: ArtifactAncestrySource::Join(ArtifactId::LOCAL, ArtifactId::LOCAL),
                })
                .collect(),
        };
    }

    pub(super) fn matches(
        &self,
        registry: &ArtifactRegistry,
        poll: &mut dyn FnMut() -> Result<(), crate::check_control::StopReason>,
    ) -> Result<bool, ArtifactInspectionError> {
        match self {
            Self::Owned { nodes } => {
                for node in nodes.iter() {
                    poll()?;
                    if !registry.ancestry_node_matches(node.id, node)? {
                        return Ok(false);
                    }
                }
                poll()?;
                Ok(true)
            }
            Self::Shared { .. } => {
                for node in self.nodes() {
                    poll()?;
                    if !registry.ancestry_node_matches(node.id, &node)? {
                        return Ok(false);
                    }
                }
                poll()?;
                Ok(true)
            }
        }
    }
}

fn structure_defect_of(nodes: &[ArtifactAncestryNode]) -> Option<AncestryDefect> {
    let mut index_of = FxHashMap::default();
    for (index, node) in nodes.iter().enumerate() {
        if index_of.insert(node.id, index).is_some() {
            return Some(AncestryDefect::Duplicate);
        }
    }
    for (index, node) in nodes.iter().enumerate() {
        if let ArtifactAncestrySource::Join(left, right) = node.source {
            for parent in [left, right] {
                match index_of.get(&parent) {
                    None => return Some(AncestryDefect::Missing),
                    Some(&parent_index) if parent_index >= index => {
                        return Some(AncestryDefect::Cyclic)
                    }
                    Some(_) => {}
                }
            }
        }
    }
    None
}

impl PartialEq for ArtifactAncestry {
    fn eq(&self, other: &Self) -> bool {
        self.nodes() == other.nodes()
    }
}
impl Eq for ArtifactAncestry {}

#[cfg(test)]
thread_local! {
    static MATERIALIZED_NODES: std::cell::Cell<Option<usize>> = const { std::cell::Cell::new(None) };
}

#[cfg(test)]
fn record_node_visits_for_test(nodes: usize) {
    MATERIALIZED_NODES.with(|count| {
        if let Some(previous) = count.get() {
            count.set(Some(previous + nodes));
        }
    });
}

#[cfg(test)]
pub(crate) fn count_node_visits_for_test(run: impl FnOnce()) -> usize {
    struct Restore(Option<usize>);
    impl Drop for Restore {
        fn drop(&mut self) {
            MATERIALIZED_NODES.with(|count| count.set(self.0));
        }
    }
    let _restore = Restore(MATERIALIZED_NODES.with(|count| count.replace(Some(0))));
    run();
    MATERIALIZED_NODES.with(|count| count.get().unwrap())
}

#[derive(Clone, Copy, Default)]
struct Summary {
    selection: Option<ArtifactError>,
    value: Option<(ArtifactId, ArtifactError)>,
}
impl Summary {
    fn result(self) -> Result<(), ArtifactInspectionError> {
        self.selection
            .or(self.value.map(|(_, error)| error))
            .map_or(Ok(()), |error| Err(error.into()))
    }
}

enum Pending {
    Visit(ArtifactId),
    Join(ArtifactId, ArtifactId, ArtifactId),
}

pub(super) struct CapturePass<'a> {
    registry: &'a ArtifactRegistry,
    store: Arc<AncestryStore>,
    summaries: FxHashMap<ArtifactId, Summary>,
    #[cfg(test)]
    visits: usize,
}
impl<'a> CapturePass<'a> {
    pub(super) fn new(registry: &'a ArtifactRegistry) -> Self {
        Self {
            registry,
            store: Arc::new(AncestryStore::default()),
            summaries: FxHashMap::default(),
            #[cfg(test)]
            visits: 0,
        }
    }

    pub(super) fn capture(
        &mut self,
        root: ArtifactId,
    ) -> Result<ArtifactAncestry, ArtifactInspectionError> {
        let result = self.capture_closure(root);
        #[cfg(test)]
        differential::check(self.registry, root, &result);
        result
    }

    fn capture_closure(
        &mut self,
        root: ArtifactId,
    ) -> Result<ArtifactAncestry, ArtifactInspectionError> {
        if let Some(error) = self.registry.failure {
            return Err(error.into());
        }
        self.registry.shape().require(JoinShape::Pairs)?;
        self.store.bind(self.registry)?;
        if root.is_local() {
            return Ok(self.store.ancestry(root));
        }
        let entry = self.registry.entry(root)?;
        if !entry.right.is_local() {
            let (left, right) = entry.parents();
            if left.raw() >= root.raw() || right.raw() >= root.raw() {
                return Err(ArtifactError::SuspectLedger.into());
            }
        }
        let mut pending = vec![Pending::Visit(root)];
        while let Some(next) = pending.pop() {
            match next {
                Pending::Visit(id) => {
                    if self.summaries.contains_key(&id) {
                        continue;
                    }
                    #[cfg(test)]
                    {
                        self.visits += 1;
                    }
                    let entry = match self.registry.entry(id) {
                        Ok(entry) => entry,
                        Err(error) => {
                            self.summaries.insert(
                                id,
                                Summary {
                                    selection: Some(error),
                                    value: None,
                                },
                            );
                            continue;
                        }
                    };
                    if entry.right.is_local() {
                        self.finish(id, Summary::default());
                    } else {
                        let (left, right) = entry.parents();
                        if left.raw() >= id.raw() || right.raw() >= id.raw() {
                            self.summaries.insert(
                                id,
                                Summary {
                                    selection: Some(ArtifactError::SuspectLedger),
                                    value: None,
                                },
                            );
                            continue;
                        }
                        pending.push(Pending::Join(id, left, right));
                        pending.push(Pending::Visit(left));
                        pending.push(Pending::Visit(right));
                    }
                }
                Pending::Join(id, left, right) => {
                    let left = self.summaries[&left];
                    let right = self.summaries[&right];
                    let inherited = Summary {
                        selection: right.selection.or(left.selection),
                        value: [left.value, right.value]
                            .into_iter()
                            .flatten()
                            .min_by_key(|(id, _)| id.raw()),
                    };
                    self.finish(id, inherited);
                }
            }
        }
        self.summaries[&root].result()?;
        if let Some(revision) = self.registry.validation_revision() {
            let mut state = self.store.state.lock().unwrap();
            let raw = root.raw() as usize;
            if state.validated.len() <= raw {
                state.validated.resize(raw + 1, 0);
            }
            // Successful exact admission and parent summaries qualify the complete closure.
            state.validated[raw] = revision;
        }
        Ok(self.store.ancestry(root))
    }

    fn finish(&mut self, id: ArtifactId, mut summary: Summary) {
        let value = self.registry.ancestry_node(id);
        if let Err(error) = &value {
            summary.value = [summary.value, Some((id, *error))]
                .into_iter()
                .flatten()
                .min_by_key(|(id, _)| id.raw());
        }
        if summary.result().is_ok() {
            if let Err(error) = self.store.admit(value.unwrap()) {
                summary.value = Some((id, error));
            }
        }
        self.summaries.insert(id, summary);
    }

    #[cfg(test)]
    pub(super) fn captured_nodes_for_test(&self) -> usize {
        self.visits
    }
}

#[cfg(test)]
#[derive(Clone, Eq, PartialEq)]
pub(crate) struct PrivateAncestry {
    nodes: Box<[ArtifactAncestryNode]>,
}
#[cfg(test)]
impl PrivateAncestry {
    fn capture(
        registry: &ArtifactRegistry,
        root: ArtifactId,
    ) -> Result<Self, ArtifactInspectionError> {
        Self::capture_controlled(registry, root, &mut || Ok(()))
    }
    fn capture_controlled(
        registry: &ArtifactRegistry,
        root: ArtifactId,
        poll: &mut dyn FnMut() -> Result<(), crate::check_control::StopReason>,
    ) -> Result<Self, ArtifactInspectionError> {
        let selected = registry.selected_roots([root], poll)?;
        let mut nodes = Vec::with_capacity(selected.len());
        for id in selected {
            poll()?;
            nodes.push(registry.ancestry_node(id)?);
        }
        poll()?;
        Ok(Self {
            nodes: nodes.into_boxed_slice(),
        })
    }
    fn contains(&self, id: ArtifactId) -> bool {
        self.nodes.iter().any(|node| node.id == id)
    }
    fn same_owner(&self, owner: u64) -> bool {
        self.nodes.iter().all(|node| node.context.owner == owner)
    }
    fn structure_defect(&self) -> Option<AncestryDefect> {
        structure_defect_of(&self.nodes)
    }
    fn matches(&self, registry: &ArtifactRegistry) -> Result<bool, ArtifactInspectionError> {
        for node in &self.nodes {
            if registry.ancestry_node(node.id)? != *node {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

#[cfg(test)]
impl ArtifactAncestry {
    pub(in crate::engine) fn assert_released_capture_for_test(&self, snapshot: &QuerySnapshot) {
        for node in self.nodes() {
            assert_released_validity(&node.context.validity, snapshot);
            if let ArtifactAncestrySource::Leaf(metadata) = &node.source {
                assert_released_validity(metadata.validity(), snapshot);
            }
        }
    }
    pub(crate) fn node_ids(&self) -> impl Iterator<Item = ArtifactId> {
        self.nodes().into_iter().map(|node| node.id)
    }
    fn private_mut(&mut self) -> &mut PrivateAncestry {
        let missing = matches!(self, Self::Shared { private: None, .. });
        let fresh = if missing {
            Some(
                self.nodes()
                    .into_iter()
                    .map(|node| (*node).clone())
                    .collect::<Box<[_]>>(),
            )
        } else {
            None
        };
        match self {
            Self::Owned { .. } => unreachable!("an owned capture carries no private copy"),
            Self::Shared { private, .. } => {
                if let Some(nodes) = fresh {
                    *private = Some(PrivateAncestry { nodes });
                }
                private.as_mut().unwrap()
            }
        }
    }
    pub(crate) fn foreignize_owner_for_test(&mut self, owner: u64) {
        match self {
            Self::Owned { nodes } => {
                for node in nodes.iter_mut() {
                    node.context.owner = owner;
                }
            }
            Self::Shared { .. } => {
                for node in self.private_mut().nodes.iter_mut() {
                    node.context.owner = owner;
                }
            }
        }
    }
    #[cfg(any(feature = "certify", feature = "proofs"))]
    pub(crate) fn cyclicize_first_node_for_test(&mut self) {
        match self {
            Self::Owned { nodes } => {
                let node = &mut nodes[0];
                node.source = ArtifactAncestrySource::Join(node.id, node.id);
            }
            Self::Shared { .. } => {
                let node = &mut self.private_mut().nodes[0];
                node.source = ArtifactAncestrySource::Join(node.id, node.id);
            }
        }
    }
}

#[cfg(test)]
pub(crate) mod differential {
    use super::*;
    #[derive(Default)]
    pub(crate) struct Counts {
        pub(crate) roots: usize,
        steps: usize,
        step_roots: usize,
        exhaustive: bool,
        in_step: bool,
        histories: FxHashMap<usize, FxHashMap<ArtifactId, (ArtifactAncestry, PrivateAncestry)>>,
    }
    std::thread_local! {
        static COUNTS: std::cell::RefCell<Option<Counts>> = const { std::cell::RefCell::new(None) };
    }
    pub(crate) struct Guard;
    impl Guard {
        pub(crate) fn exhaustive() -> Self {
            let guard = Self::start();
            COUNTS.with(|state| state.borrow_mut().as_mut().unwrap().exhaustive = true);
            guard
        }
        pub(crate) fn mutation_counts(&self) -> (usize, usize) {
            COUNTS.with(|state| {
                let counts = state.borrow();
                let counts = counts.as_ref().unwrap();
                (counts.steps, counts.step_roots)
            })
        }
        pub(crate) fn start() -> Self {
            COUNTS.with(|state| assert!(state.replace(Some(Counts::default())).is_none()));
            Self
        }
        pub(crate) fn roots(&self) -> usize {
            COUNTS.with(|state| state.borrow().as_ref().unwrap().roots)
        }
    }
    impl Drop for Guard {
        fn drop(&mut self) {
            COUNTS.with(|state| {
                state.replace(None);
            });
        }
    }
    pub(in crate::engine::artifact) fn check(
        registry: &ArtifactRegistry,
        root: ArtifactId,
        result: &Result<ArtifactAncestry, ArtifactInspectionError>,
    ) {
        if !COUNTS.with(|state| {
            state
                .borrow()
                .as_ref()
                .is_some_and(|counts| !counts.in_step)
        }) {
            return;
        }
        let private = PrivateAncestry::capture(registry, root);
        assert_eq!(
            result.as_ref().map(|_| ()).map_err(|error| *error),
            private.as_ref().map(|_| ()).map_err(|error| *error),
            "capture root {}",
            root.raw()
        );
        if let (Ok(ancestry), Ok(private)) = (result, private) {
            compare(registry, root, ancestry, &private);
            COUNTS.with(|state| {
                let mut counts = state.borrow_mut();
                let counts = counts.as_mut().unwrap();
                if counts.exhaustive {
                    counts
                        .histories
                        .entry(Arc::as_ptr(&registry.identity) as usize)
                        .or_default()
                        .insert(root, (ancestry.clone(), private));
                }
            });
        }
        COUNTS.with(|state| state.borrow_mut().as_mut().unwrap().roots += 1);
    }

    pub(in crate::engine::artifact) fn enabled() -> bool {
        COUNTS.with(|state| {
            state
                .borrow()
                .as_ref()
                .is_some_and(|counts| !counts.in_step)
        })
    }

    pub(super) fn metadata(registry: &ArtifactRegistry, root: ArtifactId, metadata: &ArtifactMeta) {
        if !COUNTS.with(|state| {
            state
                .borrow()
                .as_ref()
                .is_some_and(|counts| !counts.in_step)
        }) {
            return;
        }
        let fresh = PrivateAncestry::capture(registry, root).unwrap();
        assert_eq!(
            *metadata,
            fresh.metadata(root).unwrap(),
            "metadata root {}",
            root.raw()
        );
        assert_eq!(
            *metadata,
            registry.metadata(root).unwrap(),
            "registry metadata root {}",
            root.raw()
        );
    }

    pub(super) fn matching(
        registry: &ArtifactRegistry,
        ancestry: &ArtifactAncestry,
        result: &Result<bool, ArtifactInspectionError>,
    ) {
        if !COUNTS.with(|state| {
            state
                .borrow()
                .as_ref()
                .is_some_and(|counts| !counts.in_step)
        }) {
            return;
        }
        let private = PrivateAncestry {
            nodes: ancestry
                .nodes()
                .into_iter()
                .map(|node| (*node).clone())
                .collect(),
        };
        if !matches!(result, Err(ArtifactInspectionError::Stopped(_))) {
            assert_eq!(*result, private.matches(registry));
        }
    }

    fn compare(
        registry: &ArtifactRegistry,
        root: ArtifactId,
        ancestry: &ArtifactAncestry,
        private: &PrivateAncestry,
    ) {
        assert!(ancestry
            .nodes()
            .iter()
            .map(Arc::as_ref)
            .eq(private.nodes.iter()));
        for id in [
            root,
            ArtifactId::LOCAL,
            ArtifactId::from_raw(root.raw().saturating_sub(1)),
            ArtifactId::from_raw(root.raw().saturating_add(1)),
        ] {
            assert_eq!(ancestry.contains(id), private.contains(id));
        }
        let owner = private.nodes.first().map_or(0, |node| node.context.owner);
        if !COUNTS.with(|state| state.borrow().as_ref().is_some_and(|counts| counts.in_step)) {
            for owner in [owner, owner.wrapping_add(1), owner] {
                assert_eq!(ancestry.same_owner(owner), private.same_owner(owner));
            }
        }
        assert_eq!(ancestry.structure_defect(), private.structure_defect());
        assert_eq!(
            registry.matches_ancestry(ancestry, &mut || Ok(())),
            private.matches(registry)
        );
    }

    fn compare_owners<'a>(
        values: impl IntoIterator<Item = &'a (ArtifactAncestry, PrivateAncestry)>,
    ) {
        let values: Vec<_> = values.into_iter().collect();
        let owners: FxHashSet<_> = values
            .iter()
            .map(|(_, private)| private.nodes.first().map_or(0, |node| node.context.owner))
            .collect();
        for owner in owners {
            for owner in [owner, owner.wrapping_add(1), owner] {
                for (ancestry, private) in &values {
                    assert_eq!(ancestry.same_owner(owner), private.same_owner(owner));
                }
            }
        }
    }

    pub(crate) fn mutation(registry: &ArtifactRegistry) {
        let key = Arc::as_ptr(&registry.identity) as usize;
        let histories = COUNTS.with(|state| {
            let mut counts = state.borrow_mut();
            let counts = counts.as_mut()?;
            if !counts.exhaustive || counts.in_step {
                return None;
            }
            counts.in_step = true;
            counts.steps += 1;
            Some(counts.histories.remove(&key).unwrap_or_default())
        });
        let Some(histories) = histories else {
            return;
        };
        let mut pass = CapturePass::new(registry);
        let mut matching = AncestryMatchingPass::new(registry);
        let mut current = Vec::new();
        compare_owners(histories.values());
        for (&root, (ancestry, private)) in &histories {
            compare(registry, root, ancestry, private);
            assert_eq!(
                matching.matches(ancestry, &mut || Ok(())),
                private.matches(registry)
            );
            let incremental = match ancestry {
                ArtifactAncestry::Shared { store, .. } if root.is_local() => Some(
                    store
                        .capture(registry, root, &mut || Ok(()))
                        .map(|value| (value, None)),
                ),
                ArtifactAncestry::Shared { store, .. } => Some(
                    store
                        .capture_with_metadata(registry, root, &mut || Ok(()))
                        .map(|(value, metadata)| (value, Some(metadata))),
                ),
                ArtifactAncestry::Owned { .. } => None,
            };
            let shared = pass.capture(root);
            let fresh = PrivateAncestry::capture(registry, root);
            if let Some(incremental) = &incremental {
                assert_eq!(
                    incremental.as_ref().map(|_| ()).map_err(|error| *error),
                    fresh.as_ref().map(|_| ()).map_err(|error| *error)
                );
                if let (Ok((incremental, metadata)), Ok(fresh)) =
                    (incremental.as_ref(), fresh.as_ref())
                {
                    compare(registry, root, incremental, fresh);
                    if let Some(metadata) = metadata {
                        assert_eq!(*metadata, fresh.metadata(root).unwrap());
                    }
                }
            }
            assert_eq!(
                shared.as_ref().map(|_| ()).map_err(|error| *error),
                fresh.as_ref().map(|_| ()).map_err(|error| *error)
            );
            if let (Ok(shared), Ok(fresh)) = (shared, fresh) {
                compare(registry, root, &shared, &fresh);
                current.push((shared, fresh));
            }
        }
        compare_owners(&current);
        COUNTS.with(|state| {
            let mut counts = state.borrow_mut();
            let counts = counts.as_mut().unwrap();
            counts.step_roots += histories.len();
            counts.histories.insert(key, histories);
            counts.in_step = false;
        });
    }
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod incremental_tests;

#[cfg(test)]
pub(super) mod equality_tests;

impl ArtifactAncestry {
    fn is_current_in(&self, registry: &ArtifactRegistry) -> bool {
        #[cfg(test)]
        if matches!(
            self,
            Self::Shared {
                private: Some(_),
                ..
            }
        ) {
            return false;
        }
        let Self::Shared { root, store, .. } = self else {
            return false;
        };
        if registry.failure.is_some() || registry.shape() != JoinShape::Pairs {
            return false;
        }
        let Some(revision) = registry.validation_revision() else {
            return false;
        };
        let state = store.state.lock().unwrap();
        state.is_bound_to(registry) && state.validated.get(root.raw() as usize) == Some(&revision)
    }
}
