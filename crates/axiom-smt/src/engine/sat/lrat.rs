use super::clause::CRef;

use super::clause::{Arena, Kind};
use crate::engine::{
    artifact::ArtifactId,
    hash::{FxBuildHasher, FxHashMap},
    lit::Lit,
};
use std::collections::hash_map::Entry;
use std::hash::BuildHasher;

#[derive(Default)]
pub(crate) struct NoLrat;

/// Sweeps that schedule RUP hints before more than `SWEEP_CANDIDATES` remaining candidates move to counting each
/// candidate's unassigned literals, which visits each candidate literal a bounded number of times. Candidates in an
/// order close to their propagation order finish within a few sweeps without building the counts.
const SWEEPS_BEFORE_COUNTS: usize = 4;
const SWEEP_CANDIDATES: usize = 64;

/// Continues ordering RUP hints by unit propagation over the remaining candidates, as the sweeps do, in time linear in
/// their literals.
///
/// `values` holds the negated clause and the units of `hints`. Each emitted hint is unit, or falsified as the last
/// hint, under the negated clause and the units of the hints before it, and no candidate is emitted twice.
fn schedule_by_counts(
    clauses: &ProofClauseTable,
    values: &mut [crate::engine::lit::LBool],
    touched_values: &mut Vec<Lit>,
    pending: &[ProofClauseId],
    mut hints: Vec<crate::certify::AcceptedClauseId>,
) -> Result<Box<[crate::certify::AcceptedClauseId]>, crate::certify::CertificateError> {
    use crate::certify::CertificateError;
    use crate::engine::lit::LBool;
    // Unassigned literals of each open candidate; a candidate closes once satisfied or emitted.
    let mut open = vec![true; pending.len()];
    let mut unassigned = vec![0u32; pending.len()];
    // The open candidates holding each unassigned literal.
    let mut holders: FxHashMap<Lit, Vec<u32>> = FxHashMap::default();
    let mut ready = Vec::new();
    for (position, id) in pending.iter().enumerate() {
        let premise = &clauses[id.index()];
        if !premise.live {
            return Err(CertificateError::RupHintDeleted);
        }
        if premise
            .canonical
            .iter()
            .any(|lit| values[lit.index()] == LBool::True)
        {
            open[position] = false;
            continue;
        }
        let position = u32::try_from(position).expect("candidate count fits u32");
        for &lit in &premise.canonical {
            if values[lit.index()] == LBool::Undef {
                unassigned[position as usize] += 1;
                holders.entry(lit).or_default().push(position);
            }
        }
        if unassigned[position as usize] <= 1 {
            ready.push(position);
        }
    }
    let mut next = 0;
    while next < ready.len() {
        let position = ready[next] as usize;
        next += 1;
        if !open[position] {
            continue;
        }
        let premise = &clauses[pending[position].index()];
        let mut unit = None;
        let mut satisfied = false;
        let mut nonunit = false;
        for &lit in &premise.canonical {
            match values[lit.index()] {
                LBool::True => {
                    satisfied = true;
                    break;
                }
                LBool::Undef if unit.is_none() => unit = Some(lit),
                LBool::Undef => nonunit = true,
                LBool::False => {}
            }
        }
        if satisfied {
            open[position] = false;
            continue;
        }
        if nonunit {
            continue;
        }
        open[position] = false;
        hints.push(premise.accepted.ok_or(CertificateError::RupHintMissing)?);
        let Some(lit) = unit else {
            return Ok(hints.into_boxed_slice());
        };
        touched_values.push(lit);
        values[lit.index()] = LBool::True;
        values[(!lit).index()] = LBool::False;
        if let Some(satisfied) = holders.get(&lit) {
            for &other in satisfied {
                open[other as usize] = false;
            }
        }
        if let Some(shortened) = holders.get(&!lit) {
            for &other in shortened {
                let other = other as usize;
                if open[other] {
                    unassigned[other] -= 1;
                    if unassigned[other] <= 1 {
                        ready.push(other as u32);
                    }
                }
            }
        }
    }
    Err(CertificateError::RupConflictExpected)
}

pub(crate) trait ClauseIds: Default {
    const ENABLED: bool;
    type Source: Default;

    fn save_source(source: &mut Self::Source, clause: impl FnOnce() -> Vec<Lit>);
    fn take_source(source: Self::Source) -> Vec<Lit>;
    type Id: Copy + Default;

    fn ensure(
        &mut self,
        id: Self::Id,
        clause: impl FnOnce() -> (Vec<Lit>, Kind, ArtifactId),
    ) -> Self::Id;
    fn enabled(&mut self) -> Option<&mut ProofIds> {
        None
    }

    fn insert(&mut self, clause: impl FnOnce() -> (Vec<Lit>, Kind, ArtifactId)) -> Self::Id;
    fn normalize(
        &mut self,
        original: Self::Id,
        clause: impl FnOnce() -> (Vec<Lit>, ArtifactId),
    ) -> Self::Id;
    fn delete(&mut self, id: Self::Id);
    fn store(&mut self, cref: CRef, id: Self::Id);
    fn binary(&mut self, edges: impl FnOnce() -> (Lit, usize, Lit, usize, Self::Id));
    fn unit(&mut self, lit: Lit, id: Self::Id);
    fn root(&mut self, clause: impl FnOnce() -> (Lit, ArtifactId)) -> Self::Id;
    fn bind(
        &mut self,
        id: Self::Id,
        accepted: impl FnOnce() -> Option<crate::certify::AcceptedClauseId>,
    );
    fn delete_stored(&mut self, cref: CRef);
    fn compact(&mut self, old: &Arena);
    fn retire(&mut self);
    fn reset_bindings(&mut self);
    fn backtrack(&mut self, unassigned: &[Lit]);
    fn cache_theory_reason(&mut self, lit: Lit, id: Self::Id);
}

impl ClauseIds for NoLrat {
    const ENABLED: bool = false;
    type Source = ();

    #[inline(always)]
    fn save_source(_: &mut (), _: impl FnOnce() -> Vec<Lit>) {}
    #[inline(always)]
    fn take_source(_: ()) -> Vec<Lit> {
        Vec::new()
    }
    type Id = ();

    #[inline(always)]
    fn ensure(&mut self, _: (), _: impl FnOnce() -> (Vec<Lit>, Kind, ArtifactId)) {}
    #[inline(always)]
    fn insert(&mut self, _: impl FnOnce() -> (Vec<Lit>, Kind, ArtifactId)) {}
    #[inline(always)]
    fn normalize(&mut self, _: (), _: impl FnOnce() -> (Vec<Lit>, ArtifactId)) {}
    #[inline(always)]
    fn delete(&mut self, _: ()) {}
    #[inline(always)]
    fn store(&mut self, _: CRef, _: ()) {}
    #[inline(always)]
    fn binary(&mut self, _: impl FnOnce() -> (Lit, usize, Lit, usize, ())) {}
    #[inline(always)]
    fn unit(&mut self, _: Lit, _: ()) {}
    #[inline(always)]
    fn root(&mut self, _: impl FnOnce() -> (Lit, ArtifactId)) {}
    #[inline(always)]
    fn bind(&mut self, _: (), _: impl FnOnce() -> Option<crate::certify::AcceptedClauseId>) {}
    #[inline(always)]
    fn delete_stored(&mut self, _: CRef) {}
    #[inline(always)]
    fn compact(&mut self, _: &Arena) {}
    #[inline(always)]
    fn retire(&mut self) {}
    #[inline(always)]
    fn reset_bindings(&mut self) {}
    #[inline(always)]
    fn backtrack(&mut self, _: &[Lit]) {}
    #[inline(always)]
    fn cache_theory_reason(&mut self, _: Lit, _: ()) {}
}

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(crate) struct ProofClauseId(u64);

impl ProofClauseId {
    pub(super) fn index(self) -> usize {
        usize::try_from(self.0 - 1).expect("proof clause index fits usize")
    }
}

#[derive(Debug)]
pub(super) struct ProofClause {
    pub(super) lits: Vec<Lit>,
    pub(super) canonical: Vec<Lit>,
    #[cfg(test)]
    pub(super) kind: Kind,
    #[cfg(test)]
    pub(super) artifact: ArtifactId,
    pub(super) live: bool,
    pub(super) accepted: Option<crate::certify::AcceptedClauseId>,
}

// What an ID reads as once the consumer has received its deletion.
static RELEASED: ProofClause = ProofClause {
    lits: Vec::new(),
    canonical: Vec::new(),
    #[cfg(test)]
    kind: Kind::Original,
    #[cfg(test)]
    artifact: ArtifactId::LOCAL,
    live: false,
    accepted: None,
};

const NO_STORAGE: u32 = u32::MAX;

// Clauses indexed by issued ID. A released ID keeps only its `positions` entry.
#[derive(Default)]
pub(super) struct ProofClauseTable {
    positions: Vec<u32>,
    stored: Vec<ProofClause>,
    owners: Vec<usize>,
}

impl ProofClauseTable {
    pub(super) fn len(&self) -> usize {
        self.positions.len()
    }

    fn push(&mut self, clause: ProofClause) {
        let position = u32::try_from(self.stored.len())
            .ok()
            .filter(|&position| position != NO_STORAGE)
            .expect("stored proof clauses fit u32");
        self.owners.push(self.len());
        self.positions.push(position);
        self.stored.push(clause);
    }

    fn stored_mut(&mut self, index: usize) -> Option<&mut ProofClause> {
        match *self.positions.get(index).expect("known proof clause") {
            NO_STORAGE => None,
            position => Some(&mut self.stored[position as usize]),
        }
    }

    fn release(&mut self, index: usize) -> ProofClause {
        let position = std::mem::replace(&mut self.positions[index], NO_STORAGE);
        assert_ne!(position, NO_STORAGE, "proof clause already released");
        self.owners.swap_remove(position as usize);
        let clause = self.stored.swap_remove(position as usize);
        if let Some(&moved) = self.owners.get(position as usize) {
            self.positions[moved] = position;
        }
        clause
    }

    fn stored_mut_with_index(&mut self) -> impl Iterator<Item = (usize, &mut ProofClause)> {
        self.owners.iter().copied().zip(&mut self.stored)
    }

    #[cfg(test)]
    pub(super) fn iter(&self) -> impl Iterator<Item = &ProofClause> {
        (0..self.len()).map(|index| &self[index])
    }

    #[cfg(test)]
    pub(super) fn last(&self) -> Option<&ProofClause> {
        self.len().checked_sub(1).map(|index| &self[index])
    }
}

impl std::ops::Index<usize> for ProofClauseTable {
    type Output = ProofClause;

    fn index(&self, index: usize) -> &ProofClause {
        match self.positions[index] {
            NO_STORAGE => &RELEASED,
            position => &self.stored[position as usize],
        }
    }
}

// Live clause IDs whose canonical literals share one content hash, oldest first.
enum Occurrences {
    One(ProofClauseId),
    Many(Vec<ProofClauseId>),
}

impl Occurrences {
    fn push(&mut self, id: ProofClauseId) {
        match self {
            Self::One(first) => *self = Self::Many(vec![*first, id]),
            Self::Many(ids) => ids.push(id),
        }
    }

    // Returns whether an ID remains.
    fn remove(&mut self, id: ProofClauseId) -> bool {
        match self {
            Self::One(only) => *only != id,
            Self::Many(ids) => {
                ids.retain(|&other| other != id);
                !ids.is_empty()
            }
        }
    }

    fn newest_first(&self) -> impl Iterator<Item = ProofClauseId> + '_ {
        let ids = match self {
            Self::One(id) => std::slice::from_ref(id),
            Self::Many(ids) => ids.as_slice(),
        };
        ids.iter().rev().copied()
    }
}

#[derive(Default)]
pub(crate) struct ProofIds {
    next: u64,
    pub(super) clauses: ProofClauseTable,
    pub(super) stored: FxHashMap<CRef, ProofClauseId>,
    pub(super) binaries: FxHashMap<(Lit, usize), ProofClauseId>,
    pub(super) roots: FxHashMap<Lit, ProofClauseId>,
    // Deletions the consumer has not received yet, in deletion order.
    pub(super) deleted: Vec<ProofClauseId>,
    // Keyed by `content_key`; a reader compares the canonical literals of each ID it finds.
    by_clause: FxHashMap<u64, Occurrences>,
    #[cfg(test)]
    collide: bool,
    accepted: FxHashMap<crate::certify::AcceptedClauseId, ProofClauseId>,
    values: Vec<crate::engine::lit::LBool>,
    pending: Vec<ProofClauseId>,
    touched_values: Vec<Lit>,
    visited: Vec<bool>,
    touched_visited: Vec<usize>,
    excluded: Vec<bool>,
    touched_excluded: Vec<Lit>,
    theory_reasons: FxHashMap<Lit, ProofClauseId>,
}

impl ClauseIds for ProofIds {
    const ENABLED: bool = true;
    type Source = Option<Vec<Lit>>;

    fn save_source(source: &mut Self::Source, clause: impl FnOnce() -> Vec<Lit>) {
        *source = Some(clause());
    }
    fn take_source(source: Self::Source) -> Vec<Lit> {
        source.expect("checked root explanation")
    }
    type Id = Option<ProofClauseId>;

    fn ensure(
        &mut self,
        id: Self::Id,
        clause: impl FnOnce() -> (Vec<Lit>, Kind, ArtifactId),
    ) -> Self::Id {
        id.or_else(|| self.insert(clause))
    }

    fn enabled(&mut self) -> Option<&mut ProofIds> {
        Some(self)
    }

    fn insert(
        &mut self,
        clause: impl FnOnce() -> (Vec<Lit>, Kind, ArtifactId),
    ) -> Option<ProofClauseId> {
        self.next = self
            .next
            .checked_add(1)
            .expect("proof clause IDs exhausted");
        let id = ProofClauseId(self.next);
        let (lits, _kind, _artifact) = clause();
        let mut canonical = lits.clone();
        canonical.sort_unstable();
        canonical.dedup();
        match self.by_clause.entry(self.content_key(&canonical)) {
            Entry::Occupied(mut occurrences) => occurrences.get_mut().push(id),
            Entry::Vacant(vacant) => {
                vacant.insert(Occurrences::One(id));
            }
        }
        self.clauses.push(ProofClause {
            lits,
            canonical,
            #[cfg(test)]
            kind: _kind,
            #[cfg(test)]
            artifact: _artifact,
            live: true,
            accepted: None,
        });
        Some(id)
    }

    fn normalize(
        &mut self,
        original: Option<ProofClauseId>,
        clause: impl FnOnce() -> (Vec<Lit>, ArtifactId),
    ) -> Option<ProofClauseId> {
        let original = original.expect("traced original clause");
        let (lits, artifact) = clause();
        if self.clauses[original.index()].lits == lits {
            return Some(original);
        }
        let replacement = self.insert(|| (lits, Kind::Learnt, artifact));
        self.delete(Some(original));
        replacement
    }

    fn delete(&mut self, id: Option<ProofClauseId>) {
        let id = id.expect("traced clause deletion");
        let clause = self
            .clauses
            .stored_mut(id.index())
            .filter(|clause| clause.live)
            .expect("proof clause already deleted");
        clause.live = false;
        clause.lits = Vec::new();
        let canonical = std::mem::take(&mut clause.canonical);
        if let Entry::Occupied(mut occurrences) = self.by_clause.entry(self.content_key(&canonical))
        {
            if !occurrences.get_mut().remove(id) {
                occurrences.remove();
            }
        }
        self.deleted.push(id);
    }

    fn store(&mut self, cref: CRef, id: Option<ProofClauseId>) {
        assert!(self
            .stored
            .insert(cref, id.expect("traced stored clause"))
            .is_none());
    }

    fn binary(&mut self, edges: impl FnOnce() -> (Lit, usize, Lit, usize, Option<ProofClauseId>)) {
        let (a, ai, b, bi, id) = edges();
        let id = id.expect("traced binary clause");
        assert!(self.binaries.insert((a, ai), id).is_none());
        assert!(self.binaries.insert((b, bi), id).is_none());
    }

    fn unit(&mut self, lit: Lit, id: Option<ProofClauseId>) {
        self.roots
            .entry(lit)
            .or_insert(id.expect("traced unit clause"));
    }

    fn root(&mut self, clause: impl FnOnce() -> (Lit, ArtifactId)) -> Self::Id {
        let (lit, artifact) = clause();
        if !self.roots.contains_key(&lit) {
            let id = self.insert(|| (vec![lit], Kind::Learnt, artifact));
            self.unit(lit, id);
        }
        Some(self.roots[&lit])
    }

    fn bind(
        &mut self,
        id: Self::Id,
        accepted: impl FnOnce() -> Option<crate::certify::AcceptedClauseId>,
    ) {
        let Some(id) = id else {
            return;
        };
        let Some(clause) = self.clauses.stored_mut(id.index()) else {
            return;
        };
        if clause.accepted.is_some() {
            return;
        }
        let Some(accepted) = accepted() else {
            return;
        };
        if self.accepted.contains_key(&accepted) {
            return;
        }
        clause.accepted = Some(accepted);
        self.accepted.insert(accepted, id);
    }

    fn delete_stored(&mut self, cref: CRef) {
        let id = self
            .stored
            .remove(&cref)
            .expect("traced stored clause deletion");
        self.delete(Some(id));
    }

    fn compact(&mut self, old: &Arena) {
        self.stored = std::mem::take(&mut self.stored)
            .into_iter()
            .map(|(cref, id)| (old.forwarded(cref), id))
            .collect();
    }

    fn reset_bindings(&mut self) {
        for id in self.deleted.drain(..) {
            self.clauses.release(id.index());
        }
        for (_, clause) in self.clauses.stored_mut_with_index() {
            clause.accepted = None;
        }
        self.accepted.clear();
        self.theory_reasons.clear();
        self.values.clear();
        self.pending.clear();
        self.touched_values.clear();
        self.visited.clear();
        self.touched_visited.clear();
        self.excluded.clear();
        self.touched_excluded.clear();
    }

    fn retire(&mut self) {
        let mut retired: Vec<_> = self
            .clauses
            .stored_mut_with_index()
            .filter(|(_, clause)| clause.live)
            .map(|(index, clause)| {
                clause.live = false;
                clause.lits = Vec::new();
                clause.canonical = Vec::new();
                ProofClauseId(index as u64 + 1)
            })
            .collect();
        retired.sort_unstable();
        self.deleted.append(&mut retired);
        self.by_clause.clear();
        self.stored.clear();
        self.binaries.clear();
        self.roots.clear();
        self.theory_reasons.clear();
    }

    fn cache_theory_reason(&mut self, lit: Lit, id: Self::Id) {
        let id = id.expect("traced theory explanation");
        if self.clauses[id.index()].accepted.is_some() {
            assert!(self.theory_reasons.insert(lit, id).is_none());
        }
    }

    fn backtrack(&mut self, unassigned: &[Lit]) {
        if self.theory_reasons.is_empty() {
            return;
        }
        for lit in unassigned {
            if let Some(id) = self.theory_reasons.remove(lit) {
                self.delete(Some(id));
            }
        }
    }
}

impl ProofIds {
    pub(super) fn begin_traversal(&mut self, variables: usize, clause: &[Lit]) {
        for lit in self.touched_excluded.drain(..) {
            self.excluded[lit.index()] = false;
        }
        self.excluded.resize(variables * 2, false);
        for &lit in clause {
            self.excluded[lit.index()] = true;
            self.touched_excluded.push(lit);
        }
        for v in self.touched_visited.drain(..) {
            self.visited[v] = false;
        }
        self.visited.resize(variables, false);
    }

    pub(super) fn excludes(&self, lit: Lit) -> bool {
        self.excluded[lit.index()]
    }

    pub(super) fn accepted_id(&self, id: ProofClauseId) -> Option<ProofClauseId> {
        let clause = &self.clauses[id.index()];
        (clause.live && clause.accepted.is_some()).then_some(id)
    }

    pub(super) fn theory_reason_id(&self, lit: Lit) -> Option<ProofClauseId> {
        self.theory_reasons
            .get(&lit)
            .copied()
            .and_then(|id| self.accepted_id(id))
    }

    pub(super) fn visit(&mut self, variable: usize) -> bool {
        if self.visited[variable] {
            return false;
        }
        self.visited[variable] = true;
        self.touched_visited.push(variable);
        true
    }

    pub(super) fn theory_reason(&self, lit: Lit) -> Option<&[Lit]> {
        self.theory_reasons.get(&lit).map(|id| {
            let clause = &self.clauses[id.index()];
            assert!(clause.live);
            clause.lits.as_slice()
        })
    }

    pub(super) fn deletions(&mut self) -> Box<[crate::certify::AcceptedClauseId]> {
        let mut delivered = Vec::with_capacity(self.deleted.len());
        for id in self.deleted.drain(..) {
            if let Some(accepted) = self.clauses.release(id.index()).accepted {
                self.accepted.remove(&accepted);
                delivered.push(accepted);
            }
        }
        delivered.into_boxed_slice()
    }

    fn content_key(&self, canonical: &[Lit]) -> u64 {
        #[cfg(test)]
        if self.collide {
            return 0;
        }
        FxBuildHasher::default().hash_one(canonical)
    }

    pub(super) fn known_premise(&self, canonical: &[Lit]) -> Option<ProofClauseId> {
        self.by_clause
            .get(&self.content_key(canonical))?
            .newest_first()
            .find(|id| {
                let clause = &self.clauses[id.index()];
                clause.live && clause.accepted.is_some() && clause.canonical == canonical
            })
    }

    pub(super) fn premise(
        &mut self,
        mut lits: Vec<Lit>,
        accepted: crate::certify::AcceptedClauseId,
    ) -> Result<ProofClauseId, crate::certify::CertificateError> {
        lits.sort_unstable();
        lits.dedup();
        if let Some(&id) = self.accepted.get(&accepted) {
            let clause = &self.clauses[id.index()];
            if !clause.live {
                return Err(crate::certify::CertificateError::RupHintDeleted);
            }
            if clause.canonical != lits {
                return Err(crate::certify::CertificateError::InvalidRupClause);
            }
            return Ok(id);
        }
        let id = self
            .by_clause
            .get(&self.content_key(&lits))
            .and_then(|ids| {
                ids.newest_first().find(|id| {
                    let clause = &self.clauses[id.index()];
                    clause.live && clause.accepted.is_none() && clause.canonical == lits
                })
            });
        let id = id.unwrap_or_else(|| {
            self.insert(|| (lits, Kind::Explanation, ArtifactId::LOCAL))
                .unwrap()
        });
        self.clauses
            .stored_mut(id.index())
            .expect("live proof clause")
            .accepted = Some(accepted);
        self.accepted.insert(accepted, id);
        Ok(id)
    }

    pub(super) fn schedule(
        &mut self,
        clause: &[Lit],
        candidates: &[ProofClauseId],
        variables: usize,
    ) -> Result<Box<[crate::certify::AcceptedClauseId]>, crate::certify::CertificateError> {
        use crate::certify::CertificateError;
        use crate::engine::lit::LBool;
        for lit in self.touched_values.drain(..) {
            self.values[lit.index()] = LBool::Undef;
            self.values[(!lit).index()] = LBool::Undef;
        }
        self.values.resize(variables * 2, LBool::Undef);
        let values = &mut self.values;
        for &lit in clause {
            self.touched_values.push(lit);
            values[lit.index()] = LBool::False;
            values[(!lit).index()] = LBool::True;
        }
        self.pending.clear();
        self.pending.extend_from_slice(candidates);
        let pending = &mut self.pending;
        pending.sort_unstable();
        pending.dedup();
        let mut hints = Vec::new();
        let mut sweeps = 0;
        loop {
            if sweeps == SWEEPS_BEFORE_COUNTS && pending.len() > SWEEP_CANDIDATES {
                return schedule_by_counts(
                    &self.clauses,
                    values,
                    &mut self.touched_values,
                    pending,
                    hints,
                );
            }
            sweeps += 1;
            let mut progress = false;
            let mut i = 0;
            while i < pending.len() {
                let premise = &self.clauses[pending[i].index()];
                if !premise.live {
                    return Err(CertificateError::RupHintDeleted);
                }
                let mut unit = None;
                let mut satisfied = false;
                let mut nonunit = false;
                for &lit in &premise.canonical {
                    match values[lit.index()] {
                        LBool::True => {
                            satisfied = true;
                            break;
                        }
                        LBool::Undef if unit.is_none() => unit = Some(lit),
                        LBool::Undef => nonunit = true,
                        LBool::False => {}
                    }
                }
                if satisfied {
                    pending.swap_remove(i);
                    continue;
                }
                if nonunit {
                    i += 1;
                    continue;
                }
                hints.push(premise.accepted.ok_or(CertificateError::RupHintMissing)?);
                let Some(lit) = unit else {
                    return Ok(hints.into_boxed_slice());
                };
                self.touched_values.push(lit);
                values[lit.index()] = LBool::True;
                values[(!lit).index()] = LBool::False;
                pending.swap_remove(i);
                progress = true;
            }
            if !progress {
                return Err(CertificateError::RupConflictExpected);
            }
        }
    }
}

#[cfg(test)]
pub(super) mod tests {
    use super::*;

    pub(crate) fn accepted_unit() -> crate::certify::AcceptedClauseId {
        with_accepted_unit(|_, _, accepted| accepted)
    }

    fn with_accepted_unit<R>(
        run: impl FnOnce(
            &mut crate::certify::CertificateBuilder,
            &mut crate::certify::CertificateChecker<'_>,
            crate::certify::AcceptedClauseId,
        ) -> R,
    ) -> R {
        use crate::certify::*;
        let mut session = crate::session::Session::new();
        let declaration = session.declare("a", &[], session.bool_sort()).unwrap();
        let term = session.apply(declaration, &[]).unwrap();
        let occurrence = session.assert(term, None).unwrap();
        let snapshot = session
            .prepare_query(&[], crate::query::CheckLimits::default())
            .unwrap();
        let mut builder = CertificateBuilder::new(&snapshot).unwrap();
        let mut checker = CertificateChecker::new(
            &snapshot,
            builder.binding().clone(),
            UnsatEvidenceLevel::Full,
        )
        .unwrap();
        assert!(matches!(
            checker.submit(builder.step(CertificateRule::SatAtom {
                variable: 0,
                term: TermRef::Original(term),
            })),
            CertificateOutcome::Accepted(_)
        ));
        let step = builder.step(CertificateRule::SatRootLowering {
            occurrence: InputOccurrence::Assertion(occurrence),
            clauses: vec![vec![SatLiteral::from(Lit(0))].into_boxed_slice()].into_boxed_slice(),
        });
        let CertificateOutcome::Accepted(handle) = checker.submit(step) else {
            panic!("accepted input unit")
        };
        run(&mut builder, &mut checker, AcceptedClauseId::new(handle, 0))
    }

    #[test]
    fn delivered_receipt_offered_again_is_rejected_by_the_checker() {
        use crate::certify::*;
        with_accepted_unit(|builder, checker, accepted| {
            let mut policy = ProofIds::default();
            let id = policy.insert(|| (vec![Lit(0)], Kind::Original, ArtifactId::LOCAL));
            policy.bind(id, || Some(accepted));
            policy.delete(id);
            let delivered = policy.deletions();
            assert_eq!(delivered.as_ref(), &[accepted]);
            assert!(matches!(
                checker.submit(builder.delete_clauses(delivered)),
                CertificateOutcome::Accepted(_)
            ));
            let stale = policy.premise(vec![Lit(0)], accepted).unwrap();
            assert!(stale > id.unwrap());
            let hints = policy.schedule(&[Lit(0)], &[stale], 1).unwrap();
            assert_eq!(hints.as_ref(), &[accepted]);
            let unit = SatLiteral::from(Lit(0));
            let clause = vec![Literal {
                atom: AtomRef::SatVariable(unit.variable),
                positive: unit.positive,
            }]
            .into_boxed_slice();
            assert_eq!(
                checker.submit(builder.rup(clause, hints, ScopeId::FULL)),
                CertificateOutcome::Rejected(CertificateError::RupHintDeleted)
            );
        });
    }

    #[test]
    fn retained_proof_binding_reset_requires_current_receipts_and_keeps_ids() {
        let mut policy = ProofIds::default();
        let old = accepted_unit();
        let id = policy
            .insert(|| (vec![Lit(0)], Kind::Original, ArtifactId::LOCAL))
            .unwrap();
        policy.bind(Some(id), || Some(old));
        policy.unit(Lit(0), Some(id));
        policy.cache_theory_reason(Lit(0), Some(id));
        policy.begin_traversal(4, &[Lit(2)]);
        assert!(policy.visit(3));
        assert_eq!(
            policy.schedule(&[Lit(0)], &[id], 4).unwrap().as_ref(),
            &[old]
        );
        policy.reset_bindings();
        assert_eq!(policy.accepted_id(id), None);
        assert_eq!(policy.theory_reason(Lit(0)), None);
        assert!(policy.deletions().is_empty());
        assert_eq!(
            policy.schedule(&[Lit(0)], &[id], 4),
            Err(crate::certify::CertificateError::RupHintMissing)
        );
        let current = accepted_unit();
        assert_ne!(current, old);
        policy.bind(Some(id), || Some(current));
        assert_eq!(
            policy.schedule(&[Lit(0)], &[id], 4).unwrap().as_ref(),
            &[current]
        );
        assert_eq!(policy.roots.get(&Lit(0)), Some(&id));
        let next = policy
            .insert(|| (vec![Lit(2)], Kind::Original, ArtifactId::LOCAL))
            .unwrap();
        assert!(next > id);
    }

    #[test]
    fn accepted_clause_handle_has_one_deletion_owner() {
        let mut policy = ProofIds::default();
        let accepted = accepted_unit();
        let first = policy.insert(|| (vec![Lit(0)], Kind::Original, ArtifactId::LOCAL));
        let duplicate = policy.insert(|| (vec![Lit(0)], Kind::Original, ArtifactId::LOCAL));
        policy.bind(first, || Some(accepted));
        policy.bind(duplicate, || Some(accepted));
        policy.delete(duplicate);
        assert!(policy.deletions().is_empty());
        assert_eq!(policy.premise(vec![Lit(0)], accepted), Ok(first.unwrap()));
        assert_eq!(
            policy
                .schedule(&[Lit(0)], &[first.unwrap()], 1)
                .unwrap()
                .as_ref(),
            &[accepted]
        );
        policy.delete(first);
        assert_eq!(policy.deletions().as_ref(), &[accepted]);
    }

    fn receipt(
        seed: crate::certify::AcceptedClauseId,
        index: u32,
    ) -> crate::certify::AcceptedClauseId {
        crate::certify::AcceptedClauseId::new(seed.premise, index)
    }

    fn retained_literals(policy: &ProofIds) -> usize {
        policy
            .clauses
            .iter()
            .map(|clause| clause.lits.len() + clause.canonical.len())
            .sum::<usize>()
    }

    fn occurrences(policy: &ProofIds, canonical: &[Lit]) -> Vec<ProofClauseId> {
        policy
            .by_clause
            .get(&policy.content_key(canonical))
            .map(|ids| ids.newest_first().collect())
            .unwrap_or_default()
    }

    fn retained_receipts(policy: &ProofIds) -> usize {
        policy
            .clauses
            .iter()
            .filter(|clause| clause.accepted.is_some())
            .count()
            + policy.accepted.len()
    }

    #[test]
    fn deleted_clause_releases_its_literals_and_content_alias() {
        let mut policy = ProofIds::default();
        let first = policy
            .insert(|| (vec![Lit(2), Lit(0)], Kind::Original, ArtifactId::LOCAL))
            .unwrap();
        let duplicate = policy
            .insert(|| (vec![Lit(0), Lit(2)], Kind::Original, ArtifactId::LOCAL))
            .unwrap();
        policy.delete(Some(first));
        assert!(!policy.clauses[first.index()].live);
        assert!(policy.clauses[first.index()].lits.is_empty());
        assert!(policy.clauses[first.index()].canonical.is_empty());
        assert_eq!(policy.clauses[duplicate.index()].lits, [Lit(0), Lit(2)]);
        assert_eq!(occurrences(&policy, &[Lit(0), Lit(2)]), [duplicate]);
        policy.delete(Some(duplicate));
        assert!(policy.by_clause.is_empty());
        assert_eq!(retained_literals(&policy), 0);
    }

    #[test]
    fn delivered_deletions_release_producer_state_across_a_long_trace() {
        const STEPS: u32 = 10_000;
        const WIDTH: u32 = 64;

        let seed = accepted_unit();
        let mut policy = ProofIds::default();
        let kept = policy
            .insert(|| (vec![Lit(1)], Kind::Original, ArtifactId::LOCAL))
            .unwrap();
        policy.bind(Some(kept), || Some(seed));
        for step in 0..STEPS {
            let handle = receipt(seed, step + 1);
            let id = policy
                .insert(|| {
                    (
                        (0..WIDTH)
                            .map(|var| Lit(2 * var + (step + var) % 2))
                            .collect(),
                        Kind::Learnt,
                        ArtifactId::LOCAL,
                    )
                })
                .unwrap();
            policy.bind(Some(id), || Some(handle));
            policy.delete(Some(id));
            assert_eq!(policy.deletions().as_ref(), &[handle]);
            assert!(policy.deleted.is_empty());
            assert_eq!(retained_literals(&policy), 2);
            assert_eq!(policy.by_clause.len(), 1);
            assert_eq!(retained_receipts(&policy), 2);
        }
        assert_eq!(policy.clauses.len(), STEPS as usize + 1);
        assert_eq!(policy.known_premise(&[Lit(1)]), Some(kept));
        assert!(policy.deletions().is_empty());
    }

    #[test]
    fn undelivered_deletion_keeps_its_receipt_until_flushed() {
        let mut policy = ProofIds::default();
        let accepted = accepted_unit();
        let id = policy
            .insert(|| (vec![Lit(0)], Kind::Original, ArtifactId::LOCAL))
            .unwrap();
        policy.bind(Some(id), || Some(accepted));
        policy.delete(Some(id));
        assert_eq!(
            policy.premise(vec![Lit(0)], accepted),
            Err(crate::certify::CertificateError::RupHintDeleted)
        );
        let duplicate = policy
            .insert(|| (vec![Lit(0)], Kind::Original, ArtifactId::LOCAL))
            .unwrap();
        policy.bind(Some(duplicate), || Some(accepted));
        assert_eq!(policy.accepted_id(duplicate), None);
        assert_eq!(policy.known_premise(&[Lit(0)]), None);
        assert_eq!(policy.deletions().as_ref(), &[accepted]);
        assert!(policy.deletions().is_empty());
    }

    #[test]
    fn released_ids_stay_deleted_and_are_never_reissued() {
        let mut policy = ProofIds::default();
        let accepted = accepted_unit();
        let id = policy
            .insert(|| (vec![Lit(0)], Kind::Original, ArtifactId::LOCAL))
            .unwrap();
        policy.bind(Some(id), || Some(accepted));
        policy.delete(Some(id));
        assert_eq!(policy.deletions().as_ref(), &[accepted]);
        assert!(!policy.clauses[id.index()].live);
        assert_eq!(policy.accepted_id(id), None);
        assert_eq!(policy.known_premise(&[Lit(0)]), None);
        assert_eq!(
            policy.schedule(&[Lit(0)], &[id], 1),
            Err(crate::certify::CertificateError::RupHintDeleted)
        );
        policy.bind(Some(id), || Some(receipt(accepted, 1)));
        assert_eq!(policy.accepted_id(id), None);
        assert_eq!(retained_receipts(&policy), 0);
        let next = policy
            .insert(|| (vec![Lit(0)], Kind::Original, ArtifactId::LOCAL))
            .unwrap();
        assert!(next > id);
        assert_eq!(policy.clauses.len(), 2);
        assert!(policy.clauses[next.index()].live);
        assert!(!policy.clauses[id.index()].live);
    }

    #[test]
    #[should_panic(expected = "proof clause already deleted")]
    fn released_clause_cannot_be_deleted_again() {
        let mut policy = ProofIds::default();
        let id = policy.insert(|| (vec![Lit(0)], Kind::Original, ArtifactId::LOCAL));
        policy.delete(id);
        assert!(policy.deletions().is_empty());
        policy.delete(id);
    }

    #[test]
    #[should_panic(expected = "proof clause already deleted")]
    fn deleted_clause_cannot_be_deleted_again_before_delivery() {
        let mut policy = ProofIds::default();
        let id = policy.insert(|| (vec![Lit(0)], Kind::Original, ArtifactId::LOCAL));
        policy.delete(id);
        policy.delete(id);
    }

    #[test]
    fn releasing_a_clause_keeps_every_other_clause_addressable() {
        const CLAUSES: u32 = 7;

        let seed = accepted_unit();
        for first in 0..CLAUSES {
            let mut policy = ProofIds::default();
            let ids: Vec<_> = (0..CLAUSES)
                .map(|index| {
                    let id = policy
                        .insert(|| {
                            (
                                vec![Lit(2 * index + 3), Lit(2 * index)],
                                Kind::Original,
                                ArtifactId::LOCAL,
                            )
                        })
                        .unwrap();
                    policy.bind(Some(id), || Some(receipt(seed, index)));
                    id
                })
                .collect();
            let mut released = Vec::new();
            for offset in 0..CLAUSES {
                let victim = (first + 3 * offset) % CLAUSES;
                policy.delete(Some(ids[victim as usize]));
                assert_eq!(policy.deletions().as_ref(), &[receipt(seed, victim)]);
                released.push(victim);
                for index in 0..CLAUSES {
                    let id = ids[index as usize];
                    let canonical = [Lit(2 * index), Lit(2 * index + 3)];
                    if released.contains(&index) {
                        assert!(!policy.clauses[id.index()].live);
                        assert_eq!(policy.known_premise(&canonical), None);
                    } else {
                        let clause = &policy.clauses[id.index()];
                        assert!(clause.live);
                        assert_eq!(clause.lits, [Lit(2 * index + 3), Lit(2 * index)]);
                        assert_eq!(clause.canonical, canonical);
                        assert_eq!(clause.accepted, Some(receipt(seed, index)));
                        assert_eq!(policy.known_premise(&canonical), Some(id));
                        assert_eq!(
                            policy.premise(canonical.to_vec(), receipt(seed, index)),
                            Ok(id)
                        );
                    }
                }
            }
            assert_eq!(retained_literals(&policy), 0);
            assert_eq!(retained_receipts(&policy), 0);
        }
    }

    #[test]
    fn clauses_sharing_a_content_key_stay_distinct_premises() {
        let mut policy = ProofIds {
            collide: true,
            ..ProofIds::default()
        };
        let seed = accepted_unit();
        let [a, b, c] = [vec![Lit(0)], vec![Lit(2)], vec![Lit(0), Lit(2)]].map(|lits| {
            policy
                .insert(|| (lits, Kind::Original, ArtifactId::LOCAL))
                .unwrap()
        });
        assert_eq!(policy.by_clause.len(), 1);
        assert_eq!(policy.known_premise(&[Lit(0)]), None);
        assert_eq!(policy.premise(vec![Lit(0)], receipt(seed, 0)), Ok(a));
        assert_eq!(policy.known_premise(&[Lit(0)]), Some(a));
        assert_eq!(policy.known_premise(&[Lit(2)]), None);
        assert_eq!(policy.known_premise(&[Lit(0), Lit(2)]), None);
        let fresh = policy.premise(vec![Lit(4)], receipt(seed, 3)).unwrap();
        assert_eq!(fresh.index(), 3);
        assert_eq!(policy.clauses[fresh.index()].canonical, [Lit(4)]);
        assert!(policy.clauses[b.index()].accepted.is_none());
        assert!(policy.clauses[c.index()].accepted.is_none());
        assert_eq!(
            policy.premise(vec![Lit(2), Lit(0)], receipt(seed, 2)),
            Ok(c)
        );
        assert_eq!(policy.premise(vec![Lit(2)], receipt(seed, 1)), Ok(b));
        assert_eq!(policy.known_premise(&[Lit(2)]), Some(b));
        assert_eq!(policy.known_premise(&[Lit(0), Lit(2)]), Some(c));
        assert_eq!(policy.clauses.len(), 4);

        policy.delete(Some(b));
        assert_eq!(policy.known_premise(&[Lit(2)]), None);
        assert_eq!(policy.known_premise(&[Lit(0)]), Some(a));
        assert_eq!(policy.known_premise(&[Lit(0), Lit(2)]), Some(c));
        assert_eq!(occurrences(&policy, &[Lit(0)]), [fresh, c, a]);
        policy.delete(Some(a));
        policy.delete(Some(fresh));
        assert_eq!(policy.known_premise(&[Lit(0), Lit(2)]), Some(c));
        policy.delete(Some(c));
        assert!(policy.by_clause.is_empty());
    }

    #[test]
    fn duplicate_clauses_sharing_a_content_key_keep_the_newest_accepted_premise() {
        let mut policy = ProofIds {
            collide: true,
            ..ProofIds::default()
        };
        let seed = accepted_unit();
        let add = |policy: &mut ProofIds, lits: Vec<Lit>, index: u32| {
            let id = policy
                .insert(|| (lits, Kind::Original, ArtifactId::LOCAL))
                .unwrap();
            policy.bind(Some(id), || Some(receipt(seed, index)));
            id
        };
        let older = add(&mut policy, vec![Lit(4), Lit(0)], 0);
        let other = add(&mut policy, vec![Lit(6)], 1);
        let newer = add(&mut policy, vec![Lit(0), Lit(4)], 2);
        let last = add(&mut policy, vec![Lit(6), Lit(8)], 3);
        assert_eq!(policy.known_premise(&[Lit(0), Lit(4)]), Some(newer));
        assert_eq!(policy.known_premise(&[Lit(6)]), Some(other));
        assert_eq!(policy.known_premise(&[Lit(6), Lit(8)]), Some(last));
        policy.delete(Some(newer));
        assert_eq!(policy.known_premise(&[Lit(0), Lit(4)]), Some(older));
        policy.delete(Some(older));
        assert_eq!(policy.known_premise(&[Lit(0), Lit(4)]), None);
        assert_eq!(policy.known_premise(&[Lit(6)]), Some(other));
        assert_eq!(
            policy.deletions().as_ref(),
            &[receipt(seed, 2), receipt(seed, 0)]
        );
    }

    #[test]
    fn duplicate_occurrences_survive_out_of_order_deletion() {
        let mut policy = ProofIds::default();
        let seed = accepted_unit();
        let ids: Vec<_> = (0..3)
            .map(|index| {
                let id = policy
                    .insert(|| (vec![Lit(4), Lit(0)], Kind::Original, ArtifactId::LOCAL))
                    .unwrap();
                policy.bind(Some(id), || Some(receipt(seed, index)));
                id
            })
            .collect();
        let unbound = policy
            .insert(|| (vec![Lit(0), Lit(4)], Kind::Original, ArtifactId::LOCAL))
            .unwrap();
        assert_eq!(policy.known_premise(&[Lit(0), Lit(4)]), Some(ids[2]));
        policy.delete(Some(ids[1]));
        assert_eq!(policy.deletions().as_ref(), &[receipt(seed, 1)]);
        assert_eq!(policy.known_premise(&[Lit(0), Lit(4)]), Some(ids[2]));
        policy.delete(Some(ids[2]));
        assert_eq!(policy.known_premise(&[Lit(0), Lit(4)]), Some(ids[0]));
        assert_eq!(policy.deletions().as_ref(), &[receipt(seed, 2)]);
        assert_eq!(
            policy.premise(vec![Lit(4), Lit(0)], receipt(seed, 0)),
            Ok(ids[0])
        );
        assert_eq!(
            policy.premise(vec![Lit(4), Lit(0)], receipt(seed, 7)),
            Ok(unbound)
        );
        policy.delete(Some(ids[0]));
        assert_eq!(policy.known_premise(&[Lit(0), Lit(4)]), Some(unbound));
        assert_eq!(policy.deletions().as_ref(), &[receipt(seed, 0)]);
    }

    #[test]
    fn retirement_delivers_every_receipt_in_id_order_and_releases_storage() {
        let mut policy = ProofIds::default();
        let seed = accepted_unit();
        let ids: Vec<_> = (0..6u32)
            .map(|index| {
                let id =
                    policy.insert(|| (vec![Lit(2 * index)], Kind::Original, ArtifactId::LOCAL));
                if index != 3 {
                    policy.bind(id, || Some(receipt(seed, index)));
                }
                id
            })
            .collect();
        policy.delete(ids[0]);
        assert_eq!(policy.deletions().as_ref(), &[receipt(seed, 0)]);
        policy.delete(ids[2]);
        policy.retire();
        assert_eq!(retained_literals(&policy), 0);
        assert_eq!(
            policy.deletions().as_ref(),
            &[2, 1, 4, 5].map(|index| receipt(seed, index))
        );
        assert_eq!(retained_receipts(&policy), 0);
        assert!(policy.clauses.iter().all(|clause| !clause.live));
        let next = policy
            .insert(|| (vec![Lit(0)], Kind::Original, ArtifactId::LOCAL))
            .unwrap();
        assert_eq!(next.index(), 6);
        assert_eq!(policy.known_premise(&[Lit(0)]), None);
        policy.bind(Some(next), || Some(receipt(seed, 20)));
        assert_eq!(policy.known_premise(&[Lit(0)]), Some(next));
    }

    #[test]
    fn binding_reset_drops_undelivered_deletions_and_their_receipts() {
        let mut policy = ProofIds::default();
        let seed = accepted_unit();
        let dead = policy.insert(|| (vec![Lit(0)], Kind::Original, ArtifactId::LOCAL));
        let live = policy.insert(|| (vec![Lit(2)], Kind::Original, ArtifactId::LOCAL));
        policy.bind(dead, || Some(receipt(seed, 0)));
        policy.bind(live, || Some(receipt(seed, 1)));
        policy.delete(dead);
        policy.reset_bindings();
        assert!(policy.deletions().is_empty());
        assert_eq!(retained_receipts(&policy), 0);
        assert_eq!(retained_literals(&policy), 2);
        assert_eq!(policy.by_clause.len(), 1);
        assert!(policy.clauses[live.unwrap().index()].live);
        assert!(!policy.clauses[dead.unwrap().index()].live);
        policy.bind(live, || Some(receipt(seed, 0)));
        assert_eq!(policy.known_premise(&[Lit(2)]), live);
    }

    #[test]
    fn proof_theory_cache_retires_only_unassigned_explanations() {
        let mut policy = ProofIds::default();
        let retained = policy.insert(|| (vec![Lit(2)], Kind::Original, ArtifactId::LOCAL));
        let exported = policy.insert(|| (vec![Lit(0)], Kind::Explanation, ArtifactId::LOCAL));
        let accepted = accepted_unit();
        policy.bind(exported, || Some(accepted));
        policy.cache_theory_reason(Lit(0), exported);
        assert_eq!(policy.theory_reason(Lit(0)), Some([Lit(0)].as_slice()));
        policy.backtrack(&[Lit(2)]);
        assert!(policy.deletions().is_empty());
        assert!(policy.theory_reason(Lit(0)).is_some());
        policy.backtrack(&[Lit(0)]);
        assert!(policy.theory_reason(Lit(0)).is_none());
        assert_eq!(policy.deletions().as_ref(), &[accepted]);
        assert!(policy.clauses[retained.unwrap().index()].live);
        policy.backtrack(&[Lit(0)]);
        assert!(policy.deletions().is_empty());
    }

    /// Replays `hints` under the checker's rule: each is distinct and unit under the negated clause and the units of
    /// the hints before it, except the last, which is falsified.
    fn replays(
        policy: &ProofIds,
        clause: &[Lit],
        hints: &[crate::certify::AcceptedClauseId],
    ) -> bool {
        let mut values: FxHashMap<Lit, bool> = FxHashMap::default();
        for &lit in clause {
            values.insert(lit, false);
            values.insert(!lit, true);
        }
        let mut seen = std::collections::HashSet::new();
        for (position, hint) in hints.iter().enumerate() {
            if !seen.insert(*hint) {
                return false;
            }
            let premise = &policy.clauses[policy.accepted[hint].index()];
            if premise
                .canonical
                .iter()
                .any(|lit| values.get(lit) == Some(&true))
            {
                return false;
            }
            let open: Vec<Lit> = premise
                .canonical
                .iter()
                .copied()
                .filter(|lit| !values.contains_key(lit))
                .collect();
            match open.as_slice() {
                [] => return position + 1 == hints.len(),
                &[unit] => {
                    values.insert(unit, true);
                    values.insert(!unit, false);
                }
                _ => return false,
            }
        }
        false
    }

    /// Whether unit propagation over `premises` from the negated clause reaches a conflict.
    fn propagation_refutes(clause: &[Lit], premises: &[Vec<Lit>]) -> bool {
        let mut values: FxHashMap<Lit, bool> = FxHashMap::default();
        for &lit in clause {
            values.insert(lit, false);
            values.insert(!lit, true);
        }
        loop {
            let mut progress = false;
            for premise in premises {
                if premise.iter().any(|lit| values.get(lit) == Some(&true)) {
                    continue;
                }
                let open: Vec<Lit> = premise
                    .iter()
                    .copied()
                    .filter(|lit| !values.contains_key(lit))
                    .collect();
                match open.as_slice() {
                    [] => return true,
                    &[unit] => {
                        values.insert(unit, true);
                        values.insert(!unit, false);
                        progress = true;
                    }
                    _ => {}
                }
            }
            if !progress {
                return false;
            }
        }
    }

    #[test]
    fn scheduled_hints_replay_exactly_when_unit_propagation_refutes() {
        use crate::engine::lit::Var;
        let seed = accepted_unit();
        let mut state = 0x9e37_79b9_7f4a_7c15_u64;
        let mut next = |bound: u64| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state % bound
        };
        let mut receipts = 0;
        let mut refuted = [0; 2];
        for round in 0..400 {
            let variables = 8 + next(40) as u32;
            let literal = |next: &mut dyn FnMut(u64) -> u64| {
                Var(next(u64::from(variables)) as u32).lit(next(2) == 0)
            };
            // Sets of either size; `long_chains_before_padding_finish_with_the_counts` forces the counts.
            let count = if round % 2 == 0 {
                2 + next(63)
            } else {
                65 + next(400)
            };
            let mut premises = Vec::new();
            for _ in 0..count {
                let width = 1 + next(4);
                let mut premise: Vec<Lit> = (0..width).map(|_| literal(&mut next)).collect();
                premise.sort_unstable();
                premise.dedup();
                premises.push(premise);
            }
            // Two chains from x0 whose ends a clause refutes together: refutations of several steps.
            if round % 3 == 0 {
                let length = 1 + next(u64::from((variables - 1) / 2)) as u32;
                let second = |step: u32| {
                    if step == 0 {
                        Var(0)
                    } else {
                        Var(length + step)
                    }
                };
                premises.push(vec![Var(length).neg(), second(length).neg()]);
                for link in (0..length).rev() {
                    premises.push(vec![Var(link).neg(), Var(link + 1).pos()]);
                    premises.push(vec![second(link).neg(), second(link + 1).pos()]);
                }
            }
            let width = 1 + next(3);
            let mut clause: Vec<Lit> = (0..width).map(|_| literal(&mut next)).collect();
            if round % 3 == 0 {
                clause.push(Var(0).neg());
            }
            clause.sort_unstable();
            clause.dedup();
            if clause.iter().any(|&lit| clause.contains(&!lit)) {
                continue;
            }
            let mut policy = ProofIds::default();
            let mut ids = Vec::new();
            for premise in &premises {
                receipts += 1;
                ids.push(
                    policy
                        .premise(premise.clone(), receipt(seed, receipts))
                        .unwrap(),
                );
            }
            let expected = propagation_refutes(&clause, &premises);
            let scheduled = policy.schedule(&clause, &ids, variables as usize + 1);
            match scheduled {
                Ok(hints) => {
                    assert!(
                        expected,
                        "round {round}: scheduled a refutation propagation lacks"
                    );
                    assert!(
                        replays(&policy, &clause, &hints),
                        "round {round}: hints do not replay"
                    );
                }
                Err(error) => {
                    assert!(!expected, "round {round}: missed a refutation");
                    assert_eq!(error, crate::certify::CertificateError::RupConflictExpected);
                }
            }
            refuted[usize::from(expected)] += 1;
        }
        assert!(refuted[0] > 40 && refuted[1] > 40, "{refuted:?}");
    }

    #[test]
    fn long_chains_before_padding_finish_with_the_counts() {
        use crate::engine::lit::Var;
        // Two chains from x0 listed against their propagation order, between the clause refuting their ends and
        // clauses over unassigned variables. Each emitted link's slot takes a padding clause, so every sweep
        // advances each chain one link, and after `SWEEPS_BEFORE_COUNTS` sweeps more than `SWEEP_CANDIDATES`
        // candidates remain for the counts.
        const LENGTH: u32 = 12;
        const PADDING: u32 = 80;
        let second = |step: u32| {
            if step == 0 {
                Var(0)
            } else {
                Var(LENGTH + step)
            }
        };
        let mut premises = vec![vec![Var(LENGTH).neg(), second(LENGTH).neg()]];
        for link in (0..LENGTH).rev() {
            premises.push(vec![Var(link).neg(), Var(link + 1).pos()]);
            premises.push(vec![second(link).neg(), second(link + 1).pos()]);
        }
        let free = 2 * LENGTH + 1;
        for pad in 0..PADDING {
            premises.push(vec![
                Var(free + 2 * pad).pos(),
                Var(free + 2 * pad + 1).pos(),
            ]);
        }
        assert!(premises.len() - 2 * SWEEPS_BEFORE_COUNTS > SWEEP_CANDIDATES);
        let seed = accepted_unit();
        let mut policy = ProofIds::default();
        let ids: Vec<_> = premises
            .iter()
            .zip(1..)
            .map(|(premise, index)| {
                policy
                    .premise(premise.clone(), receipt(seed, index))
                    .unwrap()
            })
            .collect();
        let clause = [Var(0).neg()];
        let hints = policy
            .schedule(&clause, &ids, (free + 2 * PADDING) as usize)
            .unwrap();
        assert_eq!(hints.len(), 2 * LENGTH as usize + 1);
        assert!(replays(&policy, &clause, &hints));
    }

    #[test]
    fn rup_scratch_resets_after_success_and_failure() {
        let mut policy = ProofIds::default();
        let accepted = accepted_unit();
        let id = policy
            .insert(|| (vec![Lit(0)], Kind::Original, ArtifactId::LOCAL))
            .unwrap();
        policy.bind(Some(id), || Some(accepted));
        assert!(policy.schedule(&[Lit(0)], &[id], 100_000).is_ok());
        assert_eq!(
            policy.schedule(&[], &[id], 100_000),
            Err(crate::certify::CertificateError::RupConflictExpected)
        );
        assert!(policy.schedule(&[Lit(0)], &[id], 100_000).is_ok());
        policy.begin_traversal(100_000, &[]);
        assert!(policy.visit(99_999));
        assert!(!policy.visit(99_999));
        policy.begin_traversal(100_000, &[]);
        assert!(policy.visit(99_999));
    }

    #[test]
    fn rup_traversal_excludes_only_current_candidate_literals() {
        let mut policy = ProofIds::default();
        policy.begin_traversal(100_000, &[Lit(0), Lit(199_999)]);
        assert!(policy.excludes(Lit(0)));
        assert!(!policy.excludes(Lit(1)));
        assert!(policy.excludes(Lit(199_999)));
        assert!(policy.visit(99_999));
        policy.begin_traversal(1, &[Lit(1)]);
        assert!(!policy.excludes(Lit(0)));
        assert!(policy.excludes(Lit(1)));
        policy.begin_traversal(100_000, &[]);
        assert!(!policy.excludes(Lit(199_999)));
        assert!(policy.visit(99_999));
    }

    #[test]
    fn disabled_lrat_policy_is_zero_cost() {
        assert_eq!(std::mem::size_of::<NoLrat>(), 0);
        let allocations = super::super::tests::measured_allocations(|| {
            let mut policy = NoLrat;
            policy.insert(|| panic!("disabled clause payload"));
            policy.normalize((), || panic!("disabled normalization"));
            policy.ensure((), || panic!("disabled ensured clause"));
            policy.binary(|| panic!("disabled binary payload"));
            policy.root(|| panic!("disabled root payload"));
            policy.delete(());
            policy.store(0, ());
            policy.unit(Lit(0), ());
            policy.delete_stored(0);
            policy.compact(&Arena::default());
            policy.retire();
            policy.bind((), || panic!("disabled accepted clause"));
            policy.backtrack(&[]);
            policy.cache_theory_reason(Lit(0), ());
        });
        assert_eq!(allocations, 0);
        let solver = super::super::Solver::new(crate::engine::theory::NoTheory);
        assert_eq!(std::mem::size_of_val(&solver.proof_clauses), 0);
        let (certificate, disposal) =
            solver.into_certificate_and_disposal(crate::engine::theory::NoTheory);
        assert_eq!(std::mem::size_of_val(&certificate), 0);
        let solver = super::super::Solver::new_with_certificate(
            crate::engine::theory::NoTheory,
            certificate,
        );
        assert_eq!(std::mem::size_of_val(&solver.proof_clauses), 0);
        drop(disposal);
    }

    #[test]
    #[should_panic(expected = "proof clause IDs exhausted")]
    fn proof_clause_id_exhaustion_never_wraps() {
        let mut policy = ProofIds {
            next: u64::MAX,
            ..ProofIds::default()
        };
        policy.insert(|| (vec![], Kind::Original, ArtifactId::LOCAL));
    }
}
