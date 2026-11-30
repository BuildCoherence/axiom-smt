use std::ops::{Deref, DerefMut};
use std::sync::Arc;

use crate::certify::bitblast::BitBlast;

/// A circuit payload whose shared copies detach on mutation.
#[derive(Clone, Eq, PartialEq)]
pub(crate) struct SharedPayload(Arc<BitBlast<u32>>);

impl From<BitBlast<u32>> for SharedPayload {
    fn from(payload: BitBlast<u32>) -> Self {
        Self(Arc::new(payload))
    }
}

impl Deref for SharedPayload {
    type Target = BitBlast<u32>;

    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl DerefMut for SharedPayload {
    fn deref_mut(&mut self) -> &mut Self::Target {
        Arc::make_mut(&mut self.0)
    }
}
