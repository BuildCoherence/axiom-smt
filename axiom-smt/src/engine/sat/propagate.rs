use super::certificate::{bind_clause, check_root_propagation, ConsumptionSink};
use super::clause::{CRef, HEADER};
use super::lrat::ClauseIds;
use super::{Reason, Solver};
use crate::engine::artifact::{ArtifactError, ArtifactId, ArtifactLedger};
use crate::engine::lit::{LBool, Lit};
use crate::engine::theory::Theory;

#[derive(Clone, Copy, Debug)]
pub(super) struct Watcher {
    /// Some literal of the clause other than the watched one; true means the clause is satisfied.
    pub(super) blocker: Lit,
    pub(super) cref: CRef,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct BinaryEdge {
    pub(super) other: Lit,
    pub(super) artifact: ArtifactId,
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(super) struct BinaryEdges {
    data: Vec<BinaryEdge>,
}

impl BinaryEdges {
    pub(super) fn len(&self) -> usize {
        self.data.len()
    }

    pub(super) fn push(&mut self, edge: BinaryEdge) {
        self.data.push(edge);
    }

    pub(super) fn iter(&self) -> impl Iterator<Item = BinaryEdge> + '_ {
        self.data.iter().copied()
    }
}

/// A clause whose literals are all false.
#[derive(Clone, Copy, Debug)]
pub(super) enum Conflict {
    Clause(CRef, ArtifactId),
    Binary(Lit, Lit, ArtifactId),
    /// The literals in `Solver::conflict_lits`.
    Lits(ArtifactId),
}

impl Conflict {
    /// The stored clause as the reason of its first literal.
    pub(super) fn reason(self) -> Reason {
        match self {
            Conflict::Clause(c, artifact) => Reason::clause(c, artifact),
            Conflict::Binary(_, other, artifact) => Reason::binary(other, artifact),
            Conflict::Lits(_) => unreachable!("scratch conflicts are not stored"),
        }
    }

    pub(super) fn artifact(self) -> ArtifactId {
        match self {
            Conflict::Clause(_, artifact)
            | Conflict::Binary(_, _, artifact)
            | Conflict::Lits(artifact) => artifact,
        }
    }
}

/// Assigns the known literal `lit` (see [`value`]) true at `level`.
#[inline(always)]
pub(super) fn assign(
    values: &mut [LBool],
    levels: &mut [u32],
    reasons: &mut [Reason],
    trail: &mut Vec<Lit>,
    lit: Lit,
    level: u32,
    reason: Reason,
) {
    #[cfg(test)]
    super::observe::record(|| {
        super::observe::Event::Assigned(
            lit,
            reason.artifact(),
            match reason.kind() {
                super::ReasonKind::Clause(c) => Some(c),
                _ => None,
            },
        )
    });
    debug_assert!(values[lit.index()].is_undef());
    // SAFETY: `values` holds two entries and `levels` and `reasons` one per variable.
    unsafe {
        *values.get_unchecked_mut(lit.index()) = LBool::True;
        *values.get_unchecked_mut((!lit).index()) = LBool::False;
        *levels.get_unchecked_mut(lit.var().index()) = level;
        *reasons.get_unchecked_mut(lit.var().index()) = reason;
    }
    trail.push(lit);
}

/// Reads a literal's value without a bounds check.
///
/// Every literal stored in clauses, watches and the trail passed `Solver::check_lit` or was
/// built from such literals, and `values` holds two entries per variable.
#[inline(always)]
fn value(values: &[LBool], lit: Lit) -> LBool {
    debug_assert!(lit.index() < values.len());
    // SAFETY: see above; `lit.index() < values.len()`.
    unsafe { *values.get_unchecked(lit.index()) }
}

/// Hints the processor to cache the line at `ptr`; it never faults and changes no state.
#[inline(always)]
fn prefetch<T>(ptr: *const T) {
    #[cfg(target_arch = "x86_64")]
    // SAFETY: `_mm_prefetch` accepts any address.
    unsafe {
        std::arch::x86_64::_mm_prefetch::<{ std::arch::x86_64::_MM_HINT_T0 }>(ptr.cast());
    }
    #[cfg(not(target_arch = "x86_64"))]
    let _ = ptr;
}

/// Position of the first literal from the third on that is not false, or `size` if none.
///
/// The caller guarantees `size` known literals at `lits`.
#[inline(always)]
pub(super) unsafe fn first_non_false(values: &[LBool], lits: *const Lit, size: usize) -> usize {
    let mut k = 2;
    while k < size && value(values, *lits.add(k)) == LBool::False {
        k += 1;
    }
    k
}

/// Starts loading the watchers visited once the just assigned `lit` is propagated (CaDiCaL).
#[inline(always)]
fn prefetch_watches(watches: &[Vec<Watcher>], lit: Lit) {
    debug_assert!((!lit).index() < watches.len());
    // SAFETY: `lit` is a known literal, and `watches` holds one list per literal.
    prefetch(unsafe { watches.get_unchecked((!lit).index()) }.as_ptr());
}

struct Assignments<'a> {
    values: &'a mut [LBool],
    levels: &'a mut [u32],
    reasons: &'a mut [Reason],
    trail: &'a mut Vec<Lit>,
}

/// Propagation state outside the borrowed solver fields.
struct Propagation {
    level: u32,
    qhead: usize,
    /// Watch-list cache lines plus clause visits.
    ticks: u64,
}

#[cfg(any(test, feature = "certify", feature = "proofs"))]
type RootArtifacts = (ArtifactId, ArtifactId);
#[cfg(not(any(test, feature = "certify", feature = "proofs")))]
type RootArtifacts = ArtifactId;

impl Propagation {
    #[inline(never)]
    fn run_retained<E: From<ArtifactError>>(
        &mut self,
        assignments: Assignments<'_>,
        watches: &mut [Vec<Watcher>],
        bins: &[BinaryEdges],
        data: &mut [Lit],
        artifacts: &mut ArtifactLedger,
        check_root: &mut impl FnMut(Lit, &[Lit], usize, RootArtifacts, &ArtifactLedger) -> Result<(), E>,
    ) -> Result<Option<Conflict>, E> {
        self.run::<true, true, E>(assignments, watches, bins, data, artifacts, check_root)
    }

    /// Propagates the trail from `qhead` to fixpoint or the first conflict.
    fn run<const ROOT: bool, const CHECK: bool, E: From<crate::engine::artifact::ArtifactError>>(
        &mut self,
        assignments: Assignments<'_>,
        watches: &mut [Vec<Watcher>],
        bins: &[BinaryEdges],
        data: &mut [Lit],
        artifacts: &mut ArtifactLedger,
        check_root: &mut impl FnMut(Lit, &[Lit], usize, RootArtifacts, &ArtifactLedger) -> Result<(), E>,
    ) -> Result<Option<Conflict>, E> {
        let Assignments {
            values,
            levels,
            reasons,
            trail,
        } = assignments;
        while self.qhead < trail.len() {
            let false_lit = !trail[self.qhead];
            self.qhead += 1;
            debug_assert!(false_lit.index() < bins.len() && false_lit.index() < watches.len());
            // SAFETY: `false_lit` is a known literal, and both lists hold one entry per literal.
            let edges = unsafe { bins.get_unchecked(false_lit.index()) };
            for &edge in edges.data.iter() {
                let other = edge.other;
                let other_value = value(values, other);
                if other_value == LBool::True {
                    continue;
                }
                let artifact = edge.artifact;
                if other_value == LBool::False {
                    return Ok(Some(Conflict::Binary(false_lit, other, artifact)));
                }
                let reason = if ROOT {
                    Reason::unit(
                        artifacts.compose(artifact, reasons[false_lit.var().index()].artifact())?,
                    )
                } else {
                    Reason::binary(false_lit, artifact)
                };
                if ROOT && CHECK {
                    #[cfg(any(test, feature = "certify", feature = "proofs"))]
                    let root_artifacts = (reason.artifact(), artifact);
                    #[cfg(not(any(test, feature = "certify", feature = "proofs")))]
                    let root_artifacts = reason.artifact();
                    check_root(
                        other,
                        &[other, false_lit],
                        levels.len(),
                        root_artifacts,
                        artifacts,
                    )?;
                }
                assign(values, levels, reasons, trail, other, self.level, reason);
                prefetch_watches(watches, other);
            }
            let conflict = self.visit_watches::<ROOT, CHECK, E>(
                false_lit,
                Assignments {
                    values: &mut *values,
                    levels: &mut *levels,
                    reasons: &mut *reasons,
                    trail: &mut *trail,
                },
                watches,
                data,
                artifacts,
                check_root,
            )?;
            if conflict.is_some() {
                return Ok(conflict);
            }
        }
        Ok(None)
    }

    /// Visits the long clauses watching `false_lit`. A clause's two watched literals are its
    /// first two in either order; each visit that finds the clause unit or false leaves the
    /// other watched literal first and `false_lit` second.
    fn visit_watches<
        const ROOT: bool,
        const CHECK: bool,
        E: From<crate::engine::artifact::ArtifactError>,
    >(
        &mut self,
        false_lit: Lit,
        assignments: Assignments<'_>,
        watches: &mut [Vec<Watcher>],
        data: &mut [Lit],
        artifacts: &mut ArtifactLedger,
        check_root: &mut impl FnMut(Lit, &[Lit], usize, RootArtifacts, &ArtifactLedger) -> Result<(), E>,
    ) -> Result<Option<Conflict>, E> {
        let Assignments {
            values,
            levels,
            reasons,
            trail,
        } = assignments;
        // SAFETY: `false_lit` is a known literal.
        let list = unsafe { watches.get_unchecked_mut(false_lit.index()) };
        let n = list.len();
        self.ticks += 1 + (n as u64 >> 3);
        // Replacement watches go to lists of non-false literals, never to this one, so the
        // buffer stays in place while other lists grow.
        let ws = list.as_mut_ptr();
        let arena = data.as_mut_ptr();
        let (mut i, mut j) = (0, 0);
        let mut conflict = None;
        // SAFETY: `j <= i < n`, the length of the buffer behind `ws`; watchers only reference
        // live clauses, whose header and at least three literals lie inside the arena.
        unsafe {
            while i < n {
                let w = *ws.add(i);
                i += 1;
                if i < n {
                    // The next clause's header, in case its blocker is not true.
                    prefetch(arena.wrapping_add((*ws.add(i)).cref as usize));
                }
                if value(values, w.blocker) == LBool::True {
                    *ws.add(j) = w;
                    j += 1;
                    continue;
                }
                self.ticks += 1;
                let base = w.cref as usize + HEADER;
                let size = (*arena.add(w.cref as usize)).0 as usize;
                debug_assert!(size >= 3 && base + size <= data.len());
                let lits = arena.add(base);
                let other = Lit((*lits).0 ^ (*lits.add(1)).0 ^ false_lit.0);
                debug_assert!(*lits == false_lit || *lits.add(1) == false_lit);
                let kept = Watcher {
                    blocker: other,
                    cref: w.cref,
                };
                let other_value = value(values, other);
                if other_value == LBool::True {
                    *ws.add(j) = kept;
                    j += 1;
                    continue;
                }
                let k = first_non_false(values, lits, size);
                *lits = other;
                if k < size {
                    let replacement = *lits.add(k);
                    *lits.add(1) = replacement;
                    *lits.add(k) = false_lit;
                    debug_assert!(replacement != false_lit);
                    watches.get_unchecked_mut(replacement.index()).push(kept);
                    continue;
                }
                *lits.add(1) = false_lit;
                *ws.add(j) = kept;
                j += 1;
                if other_value == LBool::False {
                    let artifact = ArtifactId::from_raw((*arena.add(w.cref as usize + 2)).0);
                    conflict = Some(Conflict::Clause(w.cref, artifact));
                    while i < n {
                        *ws.add(j) = *ws.add(i);
                        i += 1;
                        j += 1;
                    }
                } else {
                    let artifact = ArtifactId::from_raw((*arena.add(w.cref as usize + 2)).0);
                    let reason = if ROOT {
                        let mut unit = artifact;
                        for k in 1..size {
                            unit = artifacts
                                .compose(unit, reasons[(*lits.add(k)).var().index()].artifact())?;
                        }
                        Reason::unit(unit)
                    } else {
                        Reason::clause(w.cref, artifact)
                    };
                    if ROOT && CHECK {
                        #[cfg(any(test, feature = "certify", feature = "proofs"))]
                        let root_artifacts = (reason.artifact(), artifact);
                        #[cfg(not(any(test, feature = "certify", feature = "proofs")))]
                        let root_artifacts = reason.artifact();
                        check_root(
                            other,
                            std::slice::from_raw_parts(lits, size),
                            levels.len(),
                            root_artifacts,
                            artifacts,
                        )?;
                    }
                    assign(values, levels, reasons, trail, other, self.level, reason);
                    prefetch_watches(watches, other);
                }
            }
            watches.get_unchecked_mut(false_lit.index()).set_len(j);
        }
        Ok(conflict)
    }
}

#[allow(private_bounds)]
impl<T: Theory, C: ConsumptionSink> Solver<T, C> {
    /// Boolean constraint propagation to fixpoint or the first conflict, placed by `hot-text.ld` (see below).
    #[inline(always)]
    pub(super) fn propagate(&mut self) -> Option<Conflict> {
        if C::CAPTURE_ROOTS && self.qhead < self.trail.len() {
            self.certificate.record_storage_mutation();
        }
        let start = self.qhead;
        let mut propagation = Propagation {
            level: self.decision_level(),
            qhead: self.qhead,
            ticks: 0,
        };
        let assignments = Assignments {
            values: &mut self.values,
            levels: &mut self.levels,
            reasons: &mut self.reasons,
            trail: &mut self.trail,
        };
        let conflict = if C::ProofClauses::ENABLED && C::CHECK_TRANSIENT && propagation.level == 0 {
            let result = propagation.run::<true, true, C::Error>(
                assignments,
                &mut self.watches,
                &self.bins,
                &mut self.arena.data,
                &mut self.artifacts,
                &mut |lit, source, variables, artifact, registry| {
                    #[cfg(any(test, feature = "certify", feature = "proofs"))]
                    let (artifact, source_artifact) = artifact;
                    if let Some(context) = self.retained.as_mut() {
                        context.record_root(lit, artifact, source, registry);
                        #[cfg(any(test, feature = "certify", feature = "proofs"))]
                        if C::CAPTURE_ROOTS {
                            self.certificate
                                .root_source_recorded(lit, source, source_artifact);
                        }
                    }
                    check_root_propagation(
                        &mut self.certificate,
                        &mut self.proof_clauses,
                        lit,
                        || source.to_vec(),
                        variables,
                    )
                },
            );
            match result {
                Ok(conflict) => conflict,
                Err(error) => {
                    self.unknown = Some(self.abort_consumption(error));
                    self.certificate_pending = match self.unknown {
                        Some(super::SolveUnknown::Certificate(error)) => Some(error),
                        _ => None,
                    };
                    None
                }
            }
        } else {
            let result = if propagation.level == 0 && self.retained.is_some() {
                propagation.run_retained::<ArtifactError>(
                    assignments,
                    &mut self.watches,
                    &self.bins,
                    &mut self.arena.data,
                    &mut self.artifacts,
                    &mut |lit, source, _, artifact, registry| {
                        #[cfg(any(test, feature = "certify", feature = "proofs"))]
                        let (artifact, source_artifact) = artifact;
                        self.retained
                            .as_mut()
                            .unwrap()
                            .record_root(lit, artifact, source, registry);
                        #[cfg(any(test, feature = "certify", feature = "proofs"))]
                        if C::CAPTURE_ROOTS {
                            self.certificate
                                .root_source_recorded(lit, source, source_artifact);
                        }
                        Ok(())
                    },
                )
            } else if propagation.level == 0 && !C::DEFERS_ARTIFACT_JOINS {
                propagation.run::<true, false, ArtifactError>(
                    assignments,
                    &mut self.watches,
                    &self.bins,
                    &mut self.arena.data,
                    &mut self.artifacts,
                    &mut |_, _, _, _, _| Ok(()),
                )
            } else {
                propagation.run::<false, false, ArtifactError>(
                    assignments,
                    &mut self.watches,
                    &self.bins,
                    &mut self.arena.data,
                    &mut self.artifacts,
                    &mut |_, _, _, _, _| Ok(()),
                )
            };
            match result {
                Ok(conflict) => conflict,
                Err(error) => {
                    if C::ProofClauses::ENABLED && C::CHECK_TRANSIENT {
                        self.unknown = Some(self.abort_consumption(C::Error::from(error)));
                        self.certificate_pending = None;
                    } else {
                        self.artifacts.quarantine(error);
                    }
                    None
                }
            }
        };
        if C::ProofClauses::ENABLED && C::CHECK_TRANSIENT && propagation.level == 0 {
            for &lit in &self.trail[start..] {
                let id = self
                    .proof_clauses
                    .root(|| (lit, self.reasons[lit.var().index()].artifact()));
                bind_clause(&self.certificate, &mut self.proof_clauses, id, || vec![lit]);
            }
        }
        self.qhead = propagation.qhead;
        self.stats.propagations += (self.qhead - start) as u64;
        self.ticks += propagation.ticks;
        conflict
    }

    // `hot-text.ld` places the section `.text.hot.propagate`, and the loop's speed depends on its offset within a
    // page and a cache line. Only the primary solver's `PLACED_PROPAGATION` policy selects that section.

    /// [`Self::propagate`], from the placed entry for the placed search and from ordinary text otherwise.
    #[inline(always)]
    pub(super) fn propagate_by_placement(&mut self) -> Option<Conflict> {
        if C::PLACED_PROPAGATION {
            PlacedPropagation::propagate(self)
        } else {
            self.propagate_unplaced()
        }
    }

    /// [`Self::propagate`] outside the placed section.
    #[inline(never)]
    fn propagate_unplaced(&mut self) -> Option<Conflict> {
        self.propagate()
    }
}

/// The primary search's placed entry; a trait method keeps the name `propagate`.
trait PlacedPropagation {
    fn propagate(&mut self) -> Option<Conflict>;
}

#[allow(private_bounds)]
impl<T: Theory, C: ConsumptionSink> PlacedPropagation for Solver<T, C> {
    #[cfg_attr(target_os = "linux", link_section = ".text.hot.propagate")]
    fn propagate(&mut self) -> Option<Conflict> {
        Solver::propagate(self)
    }
}
