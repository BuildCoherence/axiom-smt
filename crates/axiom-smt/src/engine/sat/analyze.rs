use super::certificate::ConsumptionSink;
use super::certificate::{bind_clause, check_theory, check_transient, ConsumptionError};
use super::clause::{CRef, Kind, HEADER, MAX_USED};
use super::propagate::Conflict;
use super::{Reason, ReasonKind, Solver, SCORE_DECAY};
use crate::certify::{TransientPayload, TransientSite};
use crate::engine::artifact::{ArtifactError, ArtifactId};
use crate::engine::lit::{Lit, Var};
use crate::engine::theory::Theory;

/// `seen` marks: literal of the learned clause (or resolved), removable, not removable.
const SOURCE: u8 = 1;
const REMOVABLE: u8 = 2;
const POISON: u8 = 3;

/// Longest explanation or theory conflict kept as a learned clause (Yices `tclause_size`).
pub(super) const CACHE_THEORY_CLAUSE: usize = 12;
/// Explaining theory propagations only to shorten learned clauses is off, as in Yices and
/// OpenSMT; already explained literals are always expandable.
const MINIMIZE_THEORY: bool = false;

/// Reason-side bumping, one reason deep in both modes (Kissat `bumpreasons`), applies below this
/// many decisions per conflict (CaDiCaL `bumpreasonrate`) and gives up beyond this many times the
/// analyzed variables (`bumpreasonlimit`).
const REASON_BUMP_RATE: f64 = 100.0;
const REASON_BUMP_LIMIT: usize = 10;

/// Learned clauses up to this glue survive while used within the last `MAX_USED` reductions;
/// up to `TIER2_GLUE`, within the last two (Kissat `tier1`, `tier2`).
pub(super) const TIER1_GLUE: u32 = 2;
pub(super) const TIER2_GLUE: u32 = 6;

#[inline]
fn abstract_level(level: u32) -> u32 {
    1 << (level & 31)
}

/// One accumulation of antecedent artifacts: opened by `Solver::open_accumulation` and consumed by
/// `close_accumulation`, `merge_accumulation` or `discard_accumulation` on every path that is not an error.
#[must_use]
pub(super) struct ArtifactAccumulator {
    /// The join composed so far on a pair ledger. For a solver that defers joins: how many of its noted
    /// antecedents, counted back from the newest, this accumulation holds, as a raw count.
    root: ArtifactId,
    last: ArtifactId,
    #[cfg(test)]
    shadow: crate::engine::artifact::ShadowJoin,
}

#[cfg(test)]
impl ArtifactAccumulator {
    /// An accumulation of a solver that defers joins, seeded with `seed`, as `noted` antecedents leave it.
    pub(super) fn holding_for_test(seed: ArtifactId, noted: u32) -> Self {
        Self {
            root: ArtifactId::from_raw(noted),
            last: seed,
            shadow: crate::engine::artifact::ShadowJoin::NONE,
        }
    }
}

#[allow(private_bounds)]
impl<T: Theory, C: ConsumptionSink> Solver<T, C> {
    pub(super) fn consume_choice_conflict(
        &mut self,
        conflict: super::extension::ChoiceConflict,
    ) -> Result<(), ConsumptionError<C::Failure, crate::engine::theory::CallbackError>> {
        check_transient(
            &mut self.certificate,
            TransientSite::ChoiceConflict,
            conflict.antecedents.iter().map(|&lit| !lit),
            || TransientPayload::ExactChoice(None),
        )
        .map_err(Into::into)?;
        let extension = self
            .extensions
            .as_ref()
            .ok_or(crate::engine::theory::CallbackError::ExtensionDisabled)?;
        let jump = extension.stack.validate_conflict(
            &conflict,
            self.decision_level(),
            super::extension::BooleanState {
                values: &self.values,
                levels: &self.levels,
                reasons: &self.reasons,
                artifacts: &self.artifacts,
            },
        )?;
        self.backtrack(jump);
        let extension = self.extensions.as_mut().unwrap();
        extension.conflicts += 1;
        extension.backjumps += 1;
        Ok(())
    }

    /// Opens an accumulation seeded with `seed`, the artifact it closes into when it records nothing.
    #[inline(always)]
    pub(super) fn open_accumulation(&mut self, seed: ArtifactId) -> ArtifactAccumulator {
        ArtifactAccumulator {
            root: if C::DEFERS_ARTIFACT_JOINS {
                ArtifactId::from_raw(0)
            } else {
                seed
            },
            last: seed,
            #[cfg(test)]
            shadow: self.artifacts.shadow_open(seed),
        }
    }

    #[inline]
    pub(super) fn record_artifact(
        &mut self,
        current: &mut ArtifactAccumulator,
        artifact: ArtifactId,
    ) -> Result<(), ArtifactError> {
        #[cfg(test)]
        super::observe::record(|| super::observe::Event::Consumed(artifact));
        #[cfg(test)]
        self.artifacts
            .shadow_record(&mut current.shadow, artifact, self.local_artifact);
        if current.last == artifact || artifact.is_local() || artifact == self.local_artifact {
            return Ok(());
        }
        if C::DEFERS_ARTIFACT_JOINS {
            self.noted.push(artifact);
            // A count that wraps leaves antecedents on the stack, which fails the next conclusion.
            current.root = ArtifactId::from_raw(current.root.raw().wrapping_add(1));
        } else if current.root.is_local() || current.root == self.local_artifact {
            current.root = artifact;
        } else if current.root != artifact {
            current.root = self.artifacts.compose(current.root, artifact)?;
        }
        current.last = artifact;
        Ok(())
    }

    /// The artifact of `seed` and everything `current`, opened with `seed`, recorded.
    #[inline(always)]
    pub(super) fn close_accumulation(
        &mut self,
        current: ArtifactAccumulator,
        seed: ArtifactId,
    ) -> Result<ArtifactId, ArtifactError> {
        if !C::DEFERS_ARTIFACT_JOINS {
            return Ok(current.root);
        }
        let artifact = match current.root.raw() {
            0 => seed,
            noted => self.join_noted(noted, seed)?,
        };
        #[cfg(test)]
        self.artifacts.shadow_bind(artifact, current.shadow);
        Ok(artifact)
    }

    /// The join of `seed` and the newest `noted` antecedents, which leave the stack.
    #[inline(never)]
    fn join_noted(&mut self, noted: u32, seed: ArtifactId) -> Result<ArtifactId, ArtifactError> {
        let Some(start) = self.noted.len().checked_sub(noted as usize) else {
            return Err(self.artifacts.quarantine(ArtifactError::SuspectLedger));
        };
        if !(seed.is_local() || seed == self.local_artifact) {
            self.noted.push(seed);
        }
        let joined = self.artifacts.join_antecedents(&self.noted[start..]);
        self.noted.truncate(start);
        joined
    }

    /// Drops what `current` recorded.
    #[inline(always)]
    pub(super) fn discard_accumulation(&mut self, current: ArtifactAccumulator) {
        if C::DEFERS_ARTIFACT_JOINS && current.root.raw() != 0 {
            let kept = self.noted.len().saturating_sub(current.root.raw() as usize);
            self.noted.truncate(kept);
        }
    }

    /// Adds what `attempt`, opened inside `outer` with the local artifact, recorded to `outer`.
    #[inline(always)]
    fn merge_accumulation(
        &mut self,
        outer: &mut ArtifactAccumulator,
        attempt: ArtifactAccumulator,
    ) -> Result<(), ArtifactError> {
        if !C::DEFERS_ARTIFACT_JOINS {
            return self.record_artifact(outer, attempt.root);
        }
        if attempt.root.raw() != 0 {
            outer.root = ArtifactId::from_raw(outer.root.raw().wrapping_add(attempt.root.raw()));
            outer.last = attempt.last;
        }
        #[cfg(test)]
        self.artifacts
            .shadow_merge(&mut outer.shadow, attempt.shadow, self.local_artifact);
        Ok(())
    }

    /// The join `current` has composed so far. Only a pair ledger has one before the accumulation closes.
    #[inline]
    pub(super) fn composed_artifact(&self, current: &ArtifactAccumulator) -> ArtifactId {
        debug_assert!(!C::DEFERS_ARTIFACT_JOINS);
        current.root
    }

    /// First-UIP learning into `self.learnt` from a conflict at the current level. Returns the
    /// backjump level and the glue; `learnt[0]` is the asserting literal and `learnt[1]` has the
    /// backjump level.
    pub(super) fn analyze(
        &mut self,
        conflict: Conflict,
    ) -> Result<(u32, u32, ArtifactId), C::Error> {
        let analyzed = self.analyze_marked(conflict);
        if analyzed.is_err() {
            // A refused explanation or artifact ends the analysis early; a later one on this solver, as a resumed
            // search runs, must not find these marks and leave its conflict's literals uncounted.
            self.clear_analysis_marks();
        }
        analyzed
    }

    /// Unmarks the variables an analysis marked.
    fn clear_analysis_marks(&mut self) {
        for &v in self.analyzed.iter().chain(&self.minimized) {
            self.seen[v as usize] = 0;
        }
        self.analyzed.clear();
        self.minimized.clear();
    }

    fn analyze_marked(&mut self, conflict: Conflict) -> Result<(u32, u32, ArtifactId), C::Error> {
        #[cfg(test)]
        super::observe::record(|| {
            let lits = match conflict {
                Conflict::Clause(c, _) => self.arena.lits(c).to_vec(),
                Conflict::Binary(a, b, _) => vec![a, b],
                Conflict::Lits(_) => self.conflict_lits.clone(),
            };
            super::observe::Event::AnalysisStarted(conflict.artifact(), lits)
        });
        let level = self.decision_level();
        let mut artifact = self.open_accumulation(self.local_artifact);
        self.record_artifact(&mut artifact, conflict.artifact())?;
        self.learnt.clear();
        self.learnt.push(Lit(0));
        let mut open = 0u32;
        match conflict {
            Conflict::Clause(c, _) => {
                self.bump_clause_quality(c);
                for k in 0..self.arena.size(c) {
                    let lit = self.arena.data[c as usize + HEADER + k];
                    self.mark(lit, level, &mut open, &mut artifact)?;
                }
            }
            Conflict::Binary(a, b, _) => {
                self.mark(a, level, &mut open, &mut artifact)?;
                self.mark(b, level, &mut open, &mut artifact)?;
            }
            Conflict::Lits(_) => {
                for k in 0..self.conflict_lits.len() {
                    let lit = self.conflict_lits[k];
                    self.mark(lit, level, &mut open, &mut artifact)?;
                }
            }
        }
        debug_assert!(open > 0, "conflict without a literal at the current level");
        let mut index = self.trail.len();
        let uip = loop {
            let lit = loop {
                index -= 1;
                let lit = self.trail[index];
                if self.seen[lit.var().index()] != 0 {
                    break lit;
                }
            };
            open -= 1;
            if open == 0 {
                break lit;
            }
            let v = lit.var();
            if self.reasons[v.index()].is_theory() {
                self.explain_var(v, true)?;
            }
            let reason = self.reasons[v.index()];
            #[cfg(test)]
            super::observe::record(|| {
                super::observe::Event::ReasonConsumed(
                    lit,
                    super::observe::physical_reason(self, lit, reason),
                )
            });
            self.record_artifact(&mut artifact, reason.artifact())?;
            match reason.kind() {
                ReasonKind::Clause(c) => {
                    self.mark_reason(c, level, &mut open, &mut artifact)?;
                }
                ReasonKind::Binary(other) => {
                    self.mark(other, level, &mut open, &mut artifact)?;
                }
                ReasonKind::Theory | ReasonKind::Decision | ReasonKind::Unit => {
                    unreachable!("unexplained literal resolved before the first UIP")
                }
            }
        };
        self.learnt[0] = !uip;
        self.minimize(&mut artifact)?;
        let artifact = self.close_accumulation(artifact, self.local_artifact)?;
        if self.retained.is_some() {
            let mut learnt = std::mem::take(&mut self.learnt);
            let guarded = self.preserve_guards(&mut learnt, artifact);
            self.learnt = learnt;
            guarded?;
        }

        let jump = if self.learnt.len() == 1 {
            0
        } else {
            let mut best = 1;
            for i in 2..self.learnt.len() {
                if self.level(self.learnt[i]) > self.level(self.learnt[best]) {
                    best = i;
                }
            }
            self.learnt.swap(1, best);
            self.level(self.learnt[1])
        };
        let glue = self.glue_of_learnt();
        self.bump_analyzed();
        self.clear_analysis_marks();
        #[cfg(test)]
        super::observe::record(|| {
            super::observe::Event::AnalysisFinished(artifact, self.learnt.clone())
        });
        Ok((jump, glue, artifact))
    }

    #[inline(always)]
    fn mark(
        &mut self,
        lit: Lit,
        level: u32,
        open: &mut u32,
        artifact: &mut ArtifactAccumulator,
    ) -> Result<(), ArtifactError> {
        let v = lit.var().index();
        if self.seen[v] != 0 {
            return Ok(());
        }
        let lit_level = self.levels[v];
        if lit_level == 0 {
            self.record_artifact(artifact, self.reasons[v].artifact())?;
            return Ok(());
        }
        self.seen[v] = SOURCE;
        self.analyzed.push(v as u32);
        if lit_level >= level {
            *open += 1;
        } else {
            self.learnt.push(lit);
        }
        Ok(())
    }

    fn mark_reason(
        &mut self,
        c: CRef,
        level: u32,
        open: &mut u32,
        artifact: &mut ArtifactAccumulator,
    ) -> Result<(), ArtifactError> {
        self.bump_clause_quality(c);
        for k in 1..self.arena.size(c) {
            let lit = self.arena.data[c as usize + HEADER + k];
            self.mark(lit, level, open, artifact)?;
        }
        Ok(())
    }

    /// Replaces the lazy theory reason of `v` by the clause `lit | !antecedents`. With `cache`,
    /// a short clause with a second literal on `v`'s level becomes a watched learned clause, so
    /// it propagates again after the backjump (Yices `cache_tclauses`); otherwise it is an
    /// unwatched explanation that lives while it is a reason.
    pub(super) fn explain_var(&mut self, v: Var, cache: bool) -> Result<(), C::Error> {
        #[cfg(test)]
        let cache = super::observe::explanation_cache(cache);
        let lit = if self.values[v.pos().index()].is_true() {
            v.pos()
        } else {
            v.neg()
        };
        debug_assert!(self.reasons[v.index()].is_theory());
        self.stats.explanations += 1;
        #[cfg(test)]
        super::observe::explained_var();
        let mut clause = std::mem::take(&mut self.explain_buf);
        clause.clear();
        self.theory.explain(lit, &mut clause);
        let site = if cache {
            TransientSite::CachedExplanation
        } else {
            TransientSite::UncachedExplanation
        };
        if let Err(error) = check_theory(
            &mut self.certificate,
            || {
                self.retained
                    .as_deref()
                    .and_then(super::retained::RetainedContext::consuming_issuer::<C>)
            },
            &self.theory,
            site,
            std::iter::once(lit).chain(clause.iter().map(|&antecedent| !antecedent)),
        ) {
            self.explain_buf = clause;
            return Err(error);
        }
        #[cfg(debug_assertions)]
        self.check_theory_reason_order(lit, &clause);
        let seed = self.reasons[v.index()].artifact();
        let mut artifact = self.open_accumulation(seed);
        let level = self.level(lit);
        let mut partner = None;
        for (i, slot) in clause.iter_mut().enumerate() {
            let antecedent = *slot;
            self.check_lit(antecedent);
            debug_assert!(
                self.value(antecedent).is_true(),
                "explanation literal {antecedent:?} is not true"
            );
            debug_assert!(self.level(antecedent) <= level);
            self.record_artifact(
                &mut artifact,
                self.reasons[antecedent.var().index()].artifact(),
            )?;
            if partner.is_none() && self.level(antecedent) == level {
                partner = Some(i);
            }
            *slot = !antecedent;
        }
        clause.push(lit);
        let last = clause.len() - 1;
        clause.swap(0, last);
        let artifact = self.close_accumulation(artifact, seed)?;
        let checked = clause.len();
        self.preserve_guards(&mut clause, artifact)?;
        // The checked literals, reordered, plus any guards, which are only appended.
        let guarded = clause.len() != checked;
        let reason = match partner {
            Some(i) if cache && clause.len() <= CACHE_THEORY_CLAUSE => {
                #[cfg(test)]
                super::observe::theory_branch(|branches| &mut branches.cached_explanations);
                // The swap above moved the antecedent at index 0 to the end.
                let at = if i == 0 { last } else { i };
                clause.swap(1, at);
                self.recheck_theory_clause(site, &clause, guarded)?;
                let glue = self.clause_quality_glue(&clause);
                if C::CAPTURE_ROOTS {
                    self.capture_stored_transient(&clause, self.storage_artifact(artifact))?;
                }
                self.add_learnt_clause(&clause, glue, artifact).reason()
            }
            _ => {
                #[cfg(test)]
                super::observe::theory_branch(|branches| &mut branches.uncached_explanations);
                self.recheck_theory_clause(site, &clause, guarded)?;
                let stored_artifact = self.storage_artifact(artifact);
                if C::CAPTURE_ROOTS {
                    self.certificate.record_storage_mutation();
                }
                let c = self
                    .arena
                    .alloc(&clause, Kind::Explanation, 0, stored_artifact);
                if <C::ProofClauses as super::lrat::ClauseIds>::ENABLED {
                    use super::lrat::ClauseIds;
                    let id = self
                        .proof_clauses
                        .insert(|| (clause.clone(), Kind::Explanation, artifact));
                    self.proof_clauses.store(c, id);
                    bind_clause(&self.certificate, &mut self.proof_clauses, id, || {
                        clause.clone()
                    });
                }
                self.explanations.push(c);
                if C::CAPTURE_ROOTS {
                    self.capture_stored_transient(&clause, stored_artifact)?;
                }
                Reason::clause(c, artifact)
            }
        };
        #[cfg(test)]
        super::observe::record(|| {
            super::observe::Event::Explained(
                lit,
                artifact,
                clause.clone(),
                match reason.kind() {
                    ReasonKind::Binary(_) => true,
                    ReasonKind::Clause(c) => self.learnts.contains(&c),
                    _ => unreachable!(),
                },
            )
        });
        self.reasons[v.index()] = reason;
        if C::CAPTURE_ROOTS {
            self.certificate.record_storage_mutation();
        }
        #[cfg(test)]
        super::observe::record(|| {
            super::observe::Event::ExplanationStored(
                lit,
                super::observe::physical_reason(self, lit, self.reasons[v.index()]),
            )
        });
        self.explain_buf = clause;
        Ok(())
    }

    /// Recursive minimization (MiniSat 2.2 with poison marks): drops literals implied by the rest.
    fn minimize(&mut self, artifact: &mut ArtifactAccumulator) -> Result<(), C::Error> {
        let mut levels = 0;
        for &lit in &self.learnt[1..] {
            levels |= abstract_level(self.level(lit));
        }
        let mut j = 1;
        for i in 1..self.learnt.len() {
            let lit = self.learnt[i];
            let mut attempt_artifact = self.open_accumulation(self.local_artifact);
            let removable = self.expandable(lit.var().index())
                && self.redundant(lit, levels, &mut attempt_artifact)?;
            if removable {
                self.merge_accumulation(artifact, attempt_artifact)?;
            } else {
                self.discard_accumulation(attempt_artifact);
                self.learnt[j] = lit;
                j += 1;
            }
        }
        self.stats.minimized_literals += (self.learnt.len() - j) as u64;
        self.learnt.truncate(j);
        Ok(())
    }

    /// Whether minimization may resolve on `v`: not a decision, and not an unexplained theory
    /// propagation unless `MINIMIZE_THEORY` allows explaining it.
    #[inline]
    fn expandable(&self, v: usize) -> bool {
        match self.reasons[v].kind() {
            ReasonKind::Decision | ReasonKind::Unit => false,
            ReasonKind::Theory => MINIMIZE_THEORY,
            ReasonKind::Clause(_) | ReasonKind::Binary(_) => true,
        }
    }

    /// The `i`-th antecedent of assigned variable `v` (from 1), materializing theory reasons.
    #[inline]
    fn antecedent(&mut self, v: u32, i: u32) -> Result<Option<Lit>, C::Error> {
        if self.reasons[v as usize].is_theory() {
            self.explain_var(Var(v), false)?;
        }
        let c = match self.reasons[v as usize].kind() {
            ReasonKind::Clause(c) => c,
            ReasonKind::Binary(other) => return Ok((i == 1).then_some(other)),
            ReasonKind::Theory | ReasonKind::Decision | ReasonKind::Unit => return Ok(None),
        };
        let i = i as usize;
        Ok((i < self.arena.size(c)).then(|| self.arena.data[c as usize + HEADER + i]))
    }

    fn redundant(
        &mut self,
        lit: Lit,
        levels: u32,
        artifact: &mut ArtifactAccumulator,
    ) -> Result<bool, C::Error> {
        self.minimize_stack.clear();
        let mut v = lit.var().index() as u32;
        let mut i = 1;
        loop {
            match self.antecedent(v, i)? {
                Some(q) => {
                    if i == 1 {
                        self.record_artifact(artifact, self.reasons[v as usize].artifact())?;
                    }
                    i += 1;
                    let u = q.var().index();
                    let q_level = self.levels[u];
                    let mark = self.seen[u];
                    if q_level == 0 {
                        self.record_artifact(artifact, self.reasons[u].artifact())?;
                        continue;
                    }
                    if mark == SOURCE || mark == REMOVABLE {
                        continue;
                    }
                    if mark == POISON
                        || !self.expandable(u)
                        || abstract_level(q_level) & levels == 0
                    {
                        self.poison(v);
                        for k in 0..self.minimize_stack.len() {
                            let (w, _) = self.minimize_stack[k];
                            self.poison(w);
                        }
                        return Ok(false);
                    }
                    self.minimize_stack.push((v, i));
                    v = u as u32;
                    i = 1;
                }
                None => {
                    if self.seen[v as usize] == 0 {
                        self.seen[v as usize] = REMOVABLE;
                        self.minimized.push(v);
                    }
                    match self.minimize_stack.pop() {
                        Some((parent, next)) => {
                            v = parent;
                            i = next;
                        }
                        None => return Ok(true),
                    }
                }
            }
        }
    }

    #[inline]
    fn poison(&mut self, v: u32) {
        if self.seen[v as usize] == 0 {
            self.seen[v as usize] = POISON;
            self.minimized.push(v);
        }
    }

    /// EVSIDS scores follow every conflict, also while VMTF decides, so an EVSIDS phase starts
    /// from current activity (COMiniSatPS bumps and decays both of its score sets together).
    fn bump_analyzed(&mut self) {
        self.bump_reasons();
        for &v in &self.analyzed {
            self.scores.bump(v);
        }
        self.scores.decay(SCORE_DECAY);
        if !self.use_scores() {
            let vmtf = &self.vmtf;
            self.analyzed.sort_unstable_by_key(|&v| vmtf.stamp(v));
            for &v in &self.analyzed {
                self.vmtf.bump(v, false);
            }
        }
    }

    /// Adds the variables in the reasons of the learned clause's literals to `analyzed` (Kissat
    /// `bumpreasons`, CaDiCaL `bumpreason`), backing off while that would bump too many.
    fn bump_reasons(&mut self) {
        if self.reason_bump_delay > 0 {
            self.reason_bump_delay -= 1;
            return;
        }
        if self.decision_rate.value() > REASON_BUMP_RATE {
            return;
        }
        let before = self.analyzed.len();
        let limit = REASON_BUMP_LIMIT * before;
        for i in 0..self.learnt.len() {
            let lit = !self.learnt[i];
            self.bump_reason_lits(lit);
            if self.analyzed.len() > limit {
                break;
            }
        }
        if self.analyzed.len() > limit {
            for &v in &self.analyzed[before..] {
                self.seen[v as usize] = 0;
            }
            self.analyzed.truncate(before);
            self.reason_bump_interval += 1;
            self.reason_bump_delay = self.reason_bump_interval;
        } else {
            self.reason_bump_interval /= 2;
        }
    }

    /// Marks the antecedents of the true literal `lit`.
    fn bump_reason_lits(&mut self, lit: Lit) {
        match self.reasons[lit.var().index()].kind() {
            ReasonKind::Binary(other) => self.bump_reason_lit(other),
            ReasonKind::Clause(c) => {
                for k in 1..self.arena.size(c) {
                    let other = self.arena.data[c as usize + HEADER + k];
                    self.bump_reason_lit(other);
                }
            }
            ReasonKind::Theory | ReasonKind::Decision | ReasonKind::Unit => {}
        }
    }

    fn bump_reason_lit(&mut self, other: Lit) {
        let u = other.var().index();
        if self.levels[u] == 0 || self.is_retained_base_variable(other.var()) {
            return;
        }
        if self.seen[u] == 0 {
            self.seen[u] = SOURCE;
            self.analyzed.push(u as u32);
        }
    }

    /// Marks a learned clause as used and lowers its glue when the current assignment shows a
    /// smaller one.
    fn bump_clause(&mut self, c: CRef) {
        if !self.arena.is_learnt(c) {
            return;
        }
        let mut glue = self.arena.glue(c);
        if glue > TIER1_GLUE {
            let stamp = self.next_stamp();
            let mut levels = 0;
            for k in 0..self.arena.size(c) {
                let lit = self.arena.data[c as usize + HEADER + k];
                let level = self.levels[lit.var().index()] as usize;
                if self.level_stamp[level] != stamp {
                    self.level_stamp[level] = stamp;
                    levels += 1;
                }
            }
            let current = levels - 1;
            if current < glue {
                glue = current;
                self.arena.set_glue(c, glue);
            }
        }
        self.arena.set_used(c, MAX_USED);
    }

    fn glue_of_learnt(&mut self) -> u32 {
        let learnt = std::mem::take(&mut self.learnt);
        let glue = self.clause_quality_glue(&learnt);
        self.learnt = learnt;
        glue
    }

    /// Distinct decision levels among the literals, less one (CaDiCaL's glue, Glucose LBD - 1);
    /// each unassigned literal counts as a level of its own.
    pub(super) fn clause_glue(&mut self, clause: &[Lit]) -> u32 {
        let stamp = self.next_stamp();
        let mut glue = 0u32;
        for &lit in clause {
            if self.value(lit).is_undef() {
                glue += 1;
                continue;
            }
            let level = self.levels[lit.var().index()] as usize;
            if self.level_stamp[level] != stamp {
                self.level_stamp[level] = stamp;
                glue += 1;
            }
        }
        glue.saturating_sub(1)
    }

    pub(super) fn next_stamp(&mut self) -> u32 {
        self.stamp = self.stamp.wrapping_add(1);
        if self.stamp == 0 {
            self.level_stamp.fill(0);
            self.stamp = 1;
        }
        self.stamp
    }

    /// Collects into `failed` the assumptions that imply the negation of the false `assumption`.
    #[inline(never)]
    pub(super) fn analyze_final(&mut self, assumption: Lit) -> Result<(), C::Error> {
        if let Err(error) = self.analyze_final_core(assumption) {
            // The walk unmarks each variable it passes; an early end leaves the rest of the trail marked.
            if let Some(&start) = self.trail_lim.first() {
                for i in start..self.trail.len() {
                    self.seen[self.trail[i].var().index()] = 0;
                }
            }
            return Err(error);
        }
        if C::CHECK_TRANSIENT && self.certificate.has_clause_projection() {
            if self
                .failed
                .iter()
                .any(|lit| !self.assumptions.contains(lit))
            {
                self.failed.clear();
                return Err(C::proof_error(
                    crate::certify::CertificateError::InvalidDefinition,
                ));
            }
            let result = check_transient(
                &mut self.certificate,
                TransientSite::AssumptionAnalysis,
                self.failed.iter().map(|lit| !*lit),
                || TransientPayload::TrustedLearnedClause,
            );
            if result.is_err() {
                self.failed.clear();
            }
            result?;
        }
        Ok(())
    }

    fn analyze_final_core(&mut self, assumption: Lit) -> Result<(), C::Error> {
        if C::CHECK_TRANSIENT && self.reasons[assumption.var().index()].is_theory() {
            let mut antecedents = Vec::new();
            self.theory.explain(!assumption, &mut antecedents);
            check_theory(
                &mut self.certificate,
                || {
                    self.retained
                        .as_deref()
                        .and_then(super::retained::RetainedContext::consuming_issuer::<C>)
                },
                &self.theory,
                TransientSite::AssumptionAnalysis,
                std::iter::once(!assumption).chain(antecedents.iter().map(|&lit| !lit)),
            )?;
        } else if !self.certificate.wants_rup() && !self.certificate.has_clause_projection() {
            check_transient(
                &mut self.certificate,
                TransientSite::AssumptionAnalysis,
                [assumption],
                || TransientPayload::TrustedLearnedClause,
            )?;
        }
        self.failed.clear();
        self.failed.push(assumption);
        let v0 = assumption.var().index();
        if self.levels[v0] == 0 {
            return Ok(());
        }
        self.seen[v0] = SOURCE;
        for i in (self.trail_lim[0]..self.trail.len()).rev() {
            let lit = self.trail[i];
            let v = lit.var();
            if self.seen[v.index()] == 0 {
                continue;
            }
            if self.reasons[v.index()].is_theory() {
                self.explain_var(v, false)?;
            }
            match self.reasons[v.index()].kind() {
                ReasonKind::Decision => self.failed.push(lit),
                ReasonKind::Unit => {}
                ReasonKind::Binary(other) => self.mark_final(other),
                ReasonKind::Clause(c) => self.mark_final_reason(c),
                ReasonKind::Theory => unreachable!("theory reason explained above"),
            }
            self.seen[v.index()] = 0;
        }
        Ok(())
    }

    fn mark_final_reason(&mut self, c: CRef) {
        for k in 1..self.arena.size(c) {
            let lit = self.arena.data[c as usize + HEADER + k];
            self.mark_final(lit);
        }
    }

    #[inline]
    fn mark_final(&mut self, lit: Lit) {
        if self.level(lit) > 0 {
            self.seen[lit.var().index()] = SOURCE;
        }
    }
}

#[allow(private_bounds)]
impl<T: Theory, C: ConsumptionSink> Solver<T, C> {
    // Guarded base facts retain their physical reasons, but do not contribute
    // optional reason-side activity as fresh root facts would not contribute it.
    #[inline(always)]
    fn is_retained_base_variable(&self, var: Var) -> bool {
        C::CAPTURE_ROOTS
            && self.retained.as_ref().is_some_and(|context| {
                context.is_quality_selector(var)
                    || self.levels[var.index()]
                        .checked_sub(1)
                        .and_then(|level| self.assumptions.get(level as usize))
                        .is_some_and(|assumption| context.is_quality_selector(assumption.var()))
            })
    }

    #[inline(always)]
    pub(super) fn clause_quality_glue(&mut self, clause: &[Lit]) -> u32 {
        if C::CAPTURE_ROOTS && self.retained.is_some() {
            let stamp = self.next_stamp();
            let levels: u32 = clause
                .iter()
                .map(|&lit| self.retained_quality_level(lit, stamp))
                .sum();
            levels.saturating_sub(1)
        } else if C::ACTIVATION_ASSUMPTIONS {
            let stamp = self.next_stamp();
            let levels: u32 = clause
                .iter()
                .map(|&lit| self.activation_quality_level(lit, stamp))
                .sum();
            levels.saturating_sub(1)
        } else {
            self.clause_glue(clause)
        }
    }

    // Every assumption level holds one activation decision and its consequences, base facts for
    // quality as in the retained solver.
    fn activation_quality_level(&mut self, lit: Lit, stamp: u32) -> u32 {
        if self.value(lit).is_undef() {
            return 1;
        }
        let level = self.level(lit) as usize;
        if (1..=self.assumptions.len()).contains(&level) || self.level_stamp[level] == stamp {
            return 0;
        }
        self.level_stamp[level] = stamp;
        1
    }

    // Activation decisions establish the current formula. Their consequences
    // count as base facts for quality, while semantic assumptions keep their levels.
    fn retained_quality_level(&mut self, lit: Lit, stamp: u32) -> u32 {
        let context = self.retained.as_ref().unwrap();
        if context.is_quality_selector(lit.var()) {
            return 0;
        }
        if self.value(lit).is_undef() {
            return 1;
        }
        let level = self.level(lit) as usize;
        if level > 0
            && self
                .assumptions
                .get(level - 1)
                .is_some_and(|assumption| context.is_quality_selector(assumption.var()))
        {
            return 0;
        }
        if self.level_stamp[level] == stamp {
            return 0;
        }
        self.level_stamp[level] = stamp;
        1
    }

    #[inline(always)]
    fn bump_clause_quality(&mut self, c: CRef) {
        if C::CAPTURE_ROOTS && self.retained.is_some() {
            if !self.arena.is_learnt(c) {
                return;
            }
            let glue = self.arena.glue(c);
            if glue > TIER1_GLUE {
                let stamp = self.next_stamp();
                let mut levels: u32 = 0;
                for k in 0..self.arena.size(c) {
                    let lit = self.arena.data[c as usize + HEADER + k];
                    levels += self.retained_quality_level(lit, stamp);
                }
                let current = levels.saturating_sub(1);
                if current < glue {
                    self.arena.set_glue(c, current);
                }
            }
            self.arena.set_used(c, MAX_USED);
        } else {
            self.bump_clause(c);
        }
    }
}

#[cfg(test)]
mod retained_quality_tests {
    include!("retained_quality_tests.rs");

    mod activity_tests {
        include!("retained_activity_tests.rs");
    }
}
