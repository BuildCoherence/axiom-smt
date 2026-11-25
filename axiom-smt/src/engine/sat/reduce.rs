use super::analyze::{TIER1_GLUE, TIER2_GLUE};
use super::certificate::ConsumptionSink;
use super::clause::{CRef, MAX_USED};
use super::lrat::ClauseIds;
use super::propagate::Watcher;
use super::{Reason, ReasonKind, Solver};
use crate::engine::lit::{LBool, Lit};
use crate::engine::theory::Theory;

/// Conflicts before the first reduction (Kissat `reduceinit`); ordinary search grows later gaps
/// with the square root of the reduction count (Kissat `reduceint`).
pub(super) const REDUCE_INIT: u64 = 1_000;
const REDUCE_INT: u64 = 300;
// CaDiCaL's conflict-scaled interval keeps reduced Boolean clause databases longer.
const REDUCED_INTERVAL_SCALE: u64 = 25;
/// Percentage of unprotected learned clauses deleted per reduction (CaDiCaL `reducetarget`).
const REDUCE_PERCENT: usize = 75;
/// Compact the arena once this fraction of it is garbage.
const GARBAGE_FRACTION: f64 = 0.25;

#[allow(private_bounds)]
impl<T: Theory, C: ConsumptionSink> Solver<T, C> {
    pub(crate) fn reduce(&mut self) {
        self.stats.reductions += 1;
        self.forget_root_reasons();
        self.remove_root_satisfied();

        let mut candidates = std::mem::take(&mut self.reduce_buf);
        candidates.clear();
        for &c in &self.learnts {
            if self.arena.is_deleted(c) || self.is_locked(c) {
                continue;
            }
            let used = self.arena.used(c);
            if used > 0 {
                self.arena.set_used(c, used - 1);
            }
            let glue = self.arena.glue(c);
            if glue <= TIER1_GLUE && used > 0 {
                continue;
            }
            if glue <= TIER2_GLUE && used >= MAX_USED - 1 {
                continue;
            }
            let size = self.arena.size(c) as u64;
            candidates.push((u64::from(glue) << 32 | size, c));
        }
        candidates.sort_unstable_by(|a, b| b.0.cmp(&a.0));
        let target = candidates.len() * REDUCE_PERCENT / 100;
        #[cfg(test)]
        let target = if super::observe::DELETE_ALL_UNPROTECTED.with(|flag| flag.get()) {
            candidates.len()
        } else {
            target
        };
        for &(_, c) in &candidates[..target] {
            #[cfg(test)]
            super::observe::reduction_deletion(
                "learned",
                self.arena.artifact(c),
                self.arena.lits(c),
            );
            self.delete_clause(c);
        }
        self.reduce_buf = candidates;
        let arena = &self.arena;
        self.learnts.retain(|&c| !arena.is_deleted(c));

        for i in 0..self.explanations.len() {
            let c = self.explanations[i];
            if !self.is_locked(c) {
                #[cfg(test)]
                super::observe::reduction_deletion(
                    "explanation",
                    self.arena.artifact(c),
                    self.arena.lits(c),
                );
                self.delete_stored_clause(c);
            }
        }
        let arena = &self.arena;
        self.explanations.retain(|&c| !arena.is_deleted(c));

        if self.arena.garbage_fraction() > GARBAGE_FRACTION {
            self.collect_garbage();
        } else {
            self.flush_dirty_watches();
        }
        let gap = if self.focused_vmtf {
            REDUCED_INTERVAL_SCALE as f64 * (self.stats.conflicts as f64).sqrt()
        } else {
            REDUCE_INT as f64 * (self.stats.reductions as f64).sqrt()
        } as u64;
        self.next_reduce = self.stats.conflicts + gap.max(1);
    }

    /// A clause is locked while it is the reason of its first literal.
    pub(super) fn is_locked(&self, c: CRef) -> bool {
        let lit = self.arena.lits(c)[0];
        self.values[lit.index()] == LBool::True
            && matches!(
                self.reasons[lit.var().index()].kind(),
                ReasonKind::Clause(reason) if reason == c
            )
    }

    /// Keeps the derived unit artifact when releasing root reason references.
    fn forget_root_reasons(&mut self) {
        let end = self.trail_lim.first().copied().unwrap_or(self.trail.len());
        if C::CAPTURE_ROOTS && end > 0 {
            self.certificate.record_storage_mutation();
        }
        for &lit in &self.trail[..end] {
            let artifact = self.reasons[lit.var().index()].artifact();
            self.reasons[lit.var().index()] = Reason::unit(artifact);
        }
    }

    fn remove_root_satisfied(&mut self) {
        let units = self.trail_lim.first().copied().unwrap_or(self.trail.len());
        if units == self.simplified_units {
            return;
        }
        self.simplified_units = units;
        for list in 0..2 {
            let clauses = std::mem::take(if list == 0 {
                &mut self.originals
            } else {
                &mut self.learnts
            });
            for &c in &clauses {
                if self.arena.is_deleted(c) {
                    continue;
                }
                let satisfied = self.arena.lits(c).iter().any(|&l| {
                    self.values[l.index()] == LBool::True && self.levels[l.var().index()] == 0
                });
                if satisfied
                    && !self
                        .arena
                        .lits(c)
                        .iter()
                        .any(|lit| self.is_frozen(lit.var()))
                {
                    #[cfg(test)]
                    super::observe::reduction_deletion(
                        "root-satisfied",
                        self.arena.artifact(c),
                        self.arena.lits(c),
                    );
                    self.delete_clause(c);
                }
            }
            let arena = &self.arena;
            let kept = clauses
                .into_iter()
                .filter(|&c| !arena.is_deleted(c))
                .collect();
            if list == 0 {
                self.originals = kept;
            } else {
                self.learnts = kept;
            }
        }
    }

    fn signal_transient_deletion(&mut self, c: CRef) {
        if C::CAPTURE_ROOTS {
            let mut body = self.arena.lits(c).to_vec();
            body.sort_unstable();
            let artifact = self.arena.artifact(c);
            if self.arena.is_learnt(c)
                || self.arena.is_explanation(c)
                || self.certificate.has_transient_store(&body, artifact)
            {
                self.certificate.transient_clause_deleted(&body, artifact);
            }
        }
    }
    pub(super) fn delete_clause(&mut self, c: CRef) {
        let lits = self.arena.lits(c);
        let (a, b) = (lits[0], lits[1]);
        self.delete_stored_clause(c);
        self.mark_dirty(a);
        self.mark_dirty(b);
    }

    fn mark_dirty(&mut self, lit: Lit) {
        if !self.is_dirty[lit.index()] {
            self.is_dirty[lit.index()] = true;
            self.dirty.push(lit);
        }
    }

    #[inline(always)]
    pub(super) fn delete_stored_clause(&mut self, c: CRef) {
        self.signal_transient_deletion(c);
        if C::CAPTURE_ROOTS {
            self.certificate.record_storage_mutation();
        }
        self.proof_clauses.delete_stored(c);
        self.arena.delete(c);
    }

    pub(super) fn flush_dirty_watches(&mut self) {
        for &lit in &self.dirty {
            let arena = &self.arena;
            self.watches[lit.index()].retain(|w| !arena.is_deleted(w.cref));
            self.is_dirty[lit.index()] = false;
        }
        self.dirty.clear();
    }

    /// Compacts the arena, then re-points reasons and rebuilds every long-clause watch list.
    pub(super) fn collect_garbage(&mut self) {
        #[cfg(any(test, feature = "certify"))]
        self.invalidate_occurrence_baseline(super::retained::OccurrenceFallback::Remap);
        if C::CAPTURE_ROOTS {
            self.certificate.record_storage_mutation();
        }
        let old = self.arena.compact([
            &mut self.originals,
            &mut self.learnts,
            &mut self.explanations,
        ]);
        self.proof_clauses.compact(&old);
        for &lit in &self.trail {
            let reason = &mut self.reasons[lit.var().index()];
            if let ReasonKind::Clause(c) = reason.kind() {
                *reason = reason.with_clause(old.forwarded(c));
            }
        }
        for &lit in &self.dirty {
            self.is_dirty[lit.index()] = false;
        }
        self.dirty.clear();
        for list in &mut self.watches {
            list.clear();
        }
        for list in [&self.originals, &self.learnts] {
            for &c in list {
                let lits = self.arena.lits(c);
                self.watches[lits[0].index()].push(Watcher {
                    blocker: lits[1],
                    cref: c,
                });
                self.watches[lits[1].index()].push(Watcher {
                    blocker: lits[0],
                    cref: c,
                });
            }
        }
    }
}
