use super::*;
use std::ops::{Deref, DerefMut};
use std::sync::atomic::{AtomicU64, Ordering};

pub(in crate::engine::artifact) struct RegistryIdentity {
    revision: AtomicU64,
    support: std::sync::Mutex<super::super::persistent_support::SupportMemo>,
}
impl std::fmt::Debug for RegistryIdentity {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        // Formatting exposes the revision and leaves the support lock free.
        formatter
            .debug_struct("RegistryIdentity")
            .field("revision", &self.revision)
            .finish_non_exhaustive()
    }
}
impl Default for RegistryIdentity {
    fn default() -> Self {
        Self {
            revision: AtomicU64::new(1),
            support: Default::default(),
        }
    }
}
impl RegistryIdentity {
    fn revoke(&self) -> u64 {
        self.support.lock().unwrap().clear();
        self.revision
            .fetch_update(Ordering::Relaxed, Ordering::Relaxed, |value| {
                value.checked_add(1)
            })
            .expect("artifact validation revision space exhausted")
            + 1
    }
    pub(in crate::engine::artifact) fn revision(&self) -> u64 {
        self.revision.load(Ordering::Relaxed)
    }
    pub(in crate::engine::artifact) fn support_memo(
        &self,
    ) -> &std::sync::Mutex<super::super::persistent_support::SupportMemo> {
        &self.support
    }
}

#[derive(Debug)]
pub(in crate::engine::artifact) struct RegistryVec<T> {
    values: Vec<T>,
    identity: Arc<RegistryIdentity>,
    generation: u64,
}
impl<T> RegistryVec<T> {
    pub(in crate::engine::artifact) fn new(
        identity: Arc<RegistryIdentity>,
        values: Vec<T>,
    ) -> Self {
        let generation = identity.revoke();
        Self {
            values,
            identity,
            generation,
        }
    }
    pub(in crate::engine::artifact) fn bound_to(&self, identity: &Arc<RegistryIdentity>) -> bool {
        Arc::ptr_eq(&self.identity, identity)
    }
    pub(in crate::engine::artifact) fn generation(&self) -> u64 {
        self.generation
    }
    pub(in crate::engine::artifact) fn replace(&mut self, values: Vec<T>) {
        self.identity.revoke();
        self.values = values;
    }
    pub(in crate::engine::artifact) fn push(&mut self, value: T) {
        self.values.push(value);
    }
    pub(in crate::engine::artifact) fn reserve(&mut self, additional: usize) {
        self.values.reserve(additional);
    }
}
impl<T> Deref for RegistryVec<T> {
    type Target = Vec<T>;
    fn deref(&self) -> &Self::Target {
        &self.values
    }
}
impl<T> DerefMut for RegistryVec<T> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        // A mutable view revokes proofs before any existing value can change.
        self.identity.revoke();
        &mut self.values
    }
}
impl<'a, T> IntoIterator for &'a RegistryVec<T> {
    type Item = &'a T;
    type IntoIter = std::slice::Iter<'a, T>;
    fn into_iter(self) -> Self::IntoIter {
        self.values.iter()
    }
}
impl<'a, T> IntoIterator for &'a mut RegistryVec<T> {
    type Item = &'a mut T;
    type IntoIter = std::slice::IterMut<'a, T>;
    fn into_iter(self) -> Self::IntoIter {
        self.deref_mut().iter_mut()
    }
}
