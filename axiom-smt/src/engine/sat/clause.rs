use crate::engine::artifact::ArtifactId;
use crate::engine::lit::Lit;

/// Offset of a clause header in the arena.
pub(super) type CRef = u32;

/// Words before a clause's literals: size; flags, `used` and glue; artifact identity.
pub(super) const HEADER: usize = 3;

const LEARNT: u32 = 1 << 31;
const DELETED: u32 = 1 << 30;
/// Unwatched clause holding a materialized theory explanation; it lives while it is a reason.
const EXPLANATION: u32 = 1 << 29;
const USED_SHIFT: u32 = 24;
const USED_MASK: u32 = 0x1f << USED_SHIFT;
const GLUE_MASK: u32 = (1 << USED_SHIFT) - 1;
/// Usage recorded when a learned clause is created or takes part in conflict analysis; each
/// reduction decrements it (Kissat).
pub(super) const MAX_USED: u32 = 31;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Kind {
    Original,
    Learnt,
    Explanation,
}

/// Flat clause storage. Header words are stored as raw `Lit` values so literal slices need no cast.
#[derive(Default)]
pub(super) struct Arena {
    pub(super) data: Vec<Lit>,
    wasted: usize,
    clauses: usize,
    deleted_clauses: usize,
}

impl Arena {
    pub(super) fn alloc(
        &mut self,
        lits: &[Lit],
        kind: Kind,
        glue: u32,
        artifact: ArtifactId,
    ) -> CRef {
        let cref = self.data.len();
        assert!(
            cref < (1 << 31) - HEADER - lits.len(),
            "clause arena exceeds 2^31 words"
        );
        let flags = match kind {
            Kind::Original => 0,
            Kind::Learnt => LEARNT,
            Kind::Explanation => EXPLANATION,
        };
        self.data.push(Lit(lits.len() as u32));
        self.data.push(Lit(flags | glue.min(GLUE_MASK)));
        self.data.push(Lit(artifact.raw()));
        self.data.extend_from_slice(lits);
        self.clauses += 1;
        cref as CRef
    }

    #[inline]
    pub(super) fn size(&self, c: CRef) -> usize {
        self.data[c as usize].0 as usize
    }

    #[inline]
    pub(super) fn lits(&self, c: CRef) -> &[Lit] {
        let start = c as usize + HEADER;
        &self.data[start..start + self.size(c)]
    }

    #[inline]
    fn meta(&self, c: CRef) -> u32 {
        self.data[c as usize + 1].0
    }

    #[inline]
    fn set_meta(&mut self, c: CRef, meta: u32) {
        self.data[c as usize + 1] = Lit(meta);
    }

    #[inline]
    pub(super) fn artifact(&self, c: CRef) -> ArtifactId {
        ArtifactId::from_raw(self.data[c as usize + 2].0)
    }

    #[inline]
    pub(super) fn is_learnt(&self, c: CRef) -> bool {
        self.meta(c) & LEARNT != 0
    }

    #[inline]
    pub(super) fn is_explanation(&self, c: CRef) -> bool {
        self.meta(c) & EXPLANATION != 0
    }
    #[inline]
    pub(super) fn is_deleted(&self, c: CRef) -> bool {
        self.meta(c) & DELETED != 0
    }

    #[inline]
    pub(super) fn glue(&self, c: CRef) -> u32 {
        self.meta(c) & GLUE_MASK
    }

    #[inline]
    pub(super) fn set_glue(&mut self, c: CRef, glue: u32) {
        let meta = self.meta(c);
        self.set_meta(c, (meta & !GLUE_MASK) | glue.min(GLUE_MASK));
    }

    #[inline]
    pub(super) fn used(&self, c: CRef) -> u32 {
        (self.meta(c) & USED_MASK) >> USED_SHIFT
    }

    #[inline]
    pub(super) fn set_used(&mut self, c: CRef, used: u32) {
        let meta = self.meta(c);
        self.set_meta(c, (meta & !USED_MASK) | (used.min(MAX_USED) << USED_SHIFT));
    }

    pub(super) fn delete(&mut self, c: CRef) {
        debug_assert!(!self.is_deleted(c));
        let meta = self.meta(c);
        self.set_meta(c, meta | DELETED);
        self.wasted += HEADER + self.size(c);
        self.deleted_clauses += 1;
    }

    #[cfg(test)]
    pub(super) fn len(&self) -> usize {
        self.data.len()
    }

    #[cfg(test)]
    pub(super) fn wasted(&self) -> usize {
        self.wasted
    }

    pub(super) fn garbage_fraction(&self) -> f64 {
        (self.wasted - self.deleted_clauses) as f64 / (self.data.len() - self.clauses) as f64
    }

    /// Copies the live clauses of `lists` into a fresh arena in list order, rewriting each list.
    /// Returns the old arena, whose header size word of every moved clause now holds its new
    /// reference (see [`Arena::forwarded`]).
    pub(super) fn compact(&mut self, lists: [&mut Vec<CRef>; 3]) -> Arena {
        let live = self.data.len() - self.wasted;
        let mut old = std::mem::replace(
            self,
            Arena {
                data: Vec::with_capacity(live + live / 2),
                wasted: 0,
                clauses: 0,
                deleted_clauses: 0,
            },
        );
        for list in lists {
            list.retain_mut(|c| {
                if old.is_deleted(*c) {
                    return false;
                }
                let start = *c as usize;
                let end = start + HEADER + old.size(*c);
                let moved = self.data.len() as CRef;
                self.data.extend_from_slice(&old.data[start..end]);
                self.clauses += 1;
                old.data[start] = Lit(moved);
                *c = moved;
                true
            });
        }
        old
    }

    /// New reference of a clause moved by [`Arena::compact`]; only valid on the returned old arena.
    #[inline]
    pub(super) fn forwarded(&self, c: CRef) -> CRef {
        self.data[c as usize].0
    }
}

#[allow(private_bounds)]
impl<T: crate::engine::theory::Theory, C: super::certificate::ConsumptionSink> super::Solver<T, C> {
    /// Bytes the clause store holds. Its next growth requests twice this while still holding it,
    /// and a compaction copies its live part while holding it.
    pub(crate) fn clause_store_bytes(&self) -> usize {
        self.arena
            .data
            .capacity()
            .saturating_mul(std::mem::size_of::<Lit>())
    }
}

#[cfg(test)]
#[allow(private_bounds)]
impl<T: crate::engine::theory::Theory, C: super::certificate::ConsumptionSink> super::Solver<T, C> {
    /// Reserves at least `extra` literals of clause-store capacity beyond its length; returns the
    /// store's length and capacity in literals.
    pub(crate) fn reserve_clause_store_for_test(&mut self, extra: usize) -> (usize, usize) {
        self.arena.data.reserve_exact(extra);
        (self.arena.data.len(), self.arena.data.capacity())
    }
}
