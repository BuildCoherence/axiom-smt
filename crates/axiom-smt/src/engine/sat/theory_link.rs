use super::analyze::CACHE_THEORY_CLAUSE;
use super::certificate::ConsumptionSink;
use super::certificate::{check_theory, check_transient};
use super::clause::Kind;
use super::lrat::ClauseIds;
use super::propagate::Conflict;
use super::{FinalStep, Reason, Solver, Step};
use crate::certify::{TransientPayload, TransientSite};
use crate::engine::artifact::{ArtifactError, ArtifactId};
use crate::engine::lit::{LBool, Lit};
use crate::engine::search_trace;
use crate::engine::theory::{FinalCheck, LemmaKind, Theory, TheoryCtx, TheoryRequests};

#[cfg(any(test, feature = "certify", feature = "proofs"))]
struct TheoryEventGuard<'a, T: Theory, C: ConsumptionSink> {
    solver: &'a mut Solver<T, C>,
}

#[cfg(any(test, feature = "certify", feature = "proofs"))]
impl<T: Theory, C: ConsumptionSink> Drop for TheoryEventGuard<'_, T, C> {
    fn drop(&mut self) {
        self.solver.certificate.end_theory_event();
    }
}

#[allow(private_bounds)]
impl<T: Theory, C: ConsumptionSink> Solver<T, C> {
    pub(super) fn theory_pending(&self) -> bool {
        (self.has_theory_vars && self.theory_head < self.trail.len())
            || !self.pending_theory.is_empty()
    }

    /// Forwards the theory literals assigned since the last call, then applies the requests.
    pub(super) fn theory_assert(&mut self) -> Step<C::Failure> {
        let level = self.decision_level();
        self.theory_lits.clear();
        if level == 0 {
            self.theory_lits.append(&mut self.pending_theory);
        }
        for &lit in &self.trail[self.theory_head..] {
            if self.is_theory[lit.var().index()] {
                self.theory_lits.push(lit);
            }
        }
        self.theory_head = self.trail.len();
        if self.theory_lits.is_empty() {
            return Step::Idle;
        }
        self.requests.clear();
        let mut ctx = TheoryCtx::for_search(
            &self.values,
            level,
            &mut self.requests,
            &self.assumptions,
            super::MAX_VARS,
        );
        let boolean = super::extension::BooleanState {
            values: &self.values,
            levels: &self.levels,
            reasons: &self.reasons,
            artifacts: &self.artifacts,
        };
        if T::HAS_EXTENSIONS {
            if let Some(extension) = self.extensions.as_mut() {
                ctx.with_extensions(extension.context(level).with_boolean_state(&boolean));
            }
        }
        self.theory.assert_lits(&self.theory_lits, &mut ctx);
        self.apply_requests()
    }

    /// Runs the theory's final check on a complete assignment.
    pub(super) fn final_check(&mut self) -> FinalStep<T::IncompleteReason, C::Failure> {
        self.requests.clear();
        let level = self.decision_level();
        let mut ctx = TheoryCtx::for_final_check(
            &self.values,
            level,
            &mut self.requests,
            &self.assumptions,
            super::MAX_VARS,
        );
        let boolean = super::extension::BooleanState {
            values: &self.values,
            levels: &self.levels,
            reasons: &self.reasons,
            artifacts: &self.artifacts,
        };
        if T::HAS_EXTENSIONS {
            if let Some(extension) = self.extensions.as_mut() {
                ctx.with_extensions(extension.context(level).with_boolean_state(&boolean));
            }
        }
        let result = self.theory.final_check(&mut ctx);
        let step = self.apply_requests();
        match (step, result) {
            (Step::Unsat, _) => FinalStep::Unsat,
            (Step::Artifact, _) => FinalStep::Artifact,
            (Step::Certificate(error), _) => FinalStep::Certificate(error),
            (Step::Progress, _) => FinalStep::Progress,
            (Step::Idle, FinalCheck::Done) => FinalStep::Done,
            (Step::Idle, FinalCheck::Progress) => FinalStep::NoProgress,
            (Step::Idle, FinalCheck::Incomplete(reason)) => FinalStep::Incomplete(reason),
        }
    }

    fn apply_requests(&mut self) -> Step<C::Failure> {
        let mut extension_progress = false;
        if T::HAS_EXTENSIONS {
            let level = self.decision_level();
            let conflict = self
                .extensions
                .as_mut()
                .and_then(|extension| extension.conflict.take());
            if let Some(conflict) = conflict {
                let result = self.consume_choice_conflict(conflict);
                self.requests.clear();
                return match result {
                    Ok(()) => Step::Progress,
                    Err(error) => self.abort_step(error),
                };
            }
            if let Some(extension) = self.extensions.as_mut() {
                match extension.apply(level) {
                    Ok(progress) => extension_progress = progress,
                    Err(error) => {
                        extension.rejected = Some(error);
                        self.requests.clear();
                        return Step::Artifact;
                    }
                }
            }
        }
        let mut requests = std::mem::take(&mut self.requests);
        let step = self.apply(&requests);
        let clear_consumed = self.retained.is_some();
        #[cfg(test)]
        let clear_consumed = clear_consumed || super::observe::is_attached();
        if clear_consumed {
            requests.clear();
        }
        self.requests = requests;
        if self.artifacts.failure().is_some() {
            Step::Artifact
        } else {
            if extension_progress && step == Step::Idle {
                Step::Progress
            } else {
                step
            }
        }
    }

    /// A conflict wins over propagations from the same callback; lemmas are always kept.
    fn apply(&mut self, requests: &TheoryRequests) -> Step<C::Failure> {
        match self.apply_checked(requests) {
            Ok(step) => step,
            Err(error) => self.abort_step(error),
        }
    }

    // Unchecked builds preserve the original control flow and machine code.
    #[cfg(not(any(test, feature = "certify", feature = "proofs")))]
    fn apply_checked(&mut self, requests: &TheoryRequests) -> Result<Step<C::Failure>, C::Error> {
        let mut step = if requests.fresh_atoms() > 0 {
            Step::Progress
        } else {
            Step::Idle
        };
        for _ in 0..requests.fresh_atoms() {
            let var = self.new_var();
            self.set_theory_var(var);
        }
        if let Some(lit) = requests.phase_hint() {
            self.theory_phase_hint = Some(lit);
        }
        if let Some(lit) = requests.decision_hint() {
            self.theory_decision_hint = Some(lit);
        }
        if requests.has_conflict {
            check_theory(
                &mut self.certificate,
                || {
                    self.retained
                        .as_deref()
                        .and_then(super::retained::RetainedContext::consuming_issuer::<C>)
                },
                &self.theory,
                TransientSite::RequestConflict,
                requests.conflict.iter().map(|&lit| !lit),
            )?;
            self.conflict_lits.clear();
            for &lit in &requests.conflict {
                self.check_lit(lit);
                debug_assert!(
                    self.value(lit).is_true(),
                    "conflict literal {lit:?} is not true"
                );
                self.conflict_lits.push(!lit);
            }
            if !self.theory_conflict()? {
                return Ok(Step::Unsat);
            }
            step = Step::Progress;
        } else {
            for &lit in &requests.propagations {
                self.check_lit(lit);
                match self.value(lit) {
                    LBool::True => {}
                    LBool::Undef => {
                        self.assign(lit, Reason::theory(self.local_artifact));
                        self.artifacts.require(self.local_artifact)?;
                        self.pending_certificate_abort()?;
                        self.stats.theory_propagations += 1;
                        step = Step::Progress;
                    }
                    LBool::False => {
                        self.explain_buf.clear();
                        self.theory.explain(lit, &mut self.explain_buf);
                        check_theory(
                            &mut self.certificate,
                            || {
                                self.retained.as_deref().and_then(
                                    super::retained::RetainedContext::consuming_issuer::<C>,
                                )
                            },
                            &self.theory,
                            TransientSite::FalsePropagation,
                            std::iter::once(lit)
                                .chain(self.explain_buf.iter().map(|&antecedent| !antecedent)),
                        )?;
                        self.conflict_lits.clear();
                        self.conflict_lits.push(lit);
                        for i in 0..self.explain_buf.len() {
                            let antecedent = self.explain_buf[i];
                            self.check_lit(antecedent);
                            self.conflict_lits.push(!antecedent);
                        }
                        if !self.theory_conflict()? {
                            return Ok(Step::Unsat);
                        }
                        step = Step::Progress;
                        break;
                    }
                }
            }
        }
        for (lemma, kind) in requests.lemmas().zip(requests.lemma_kinds()) {
            check_theory(
                &mut self.certificate,
                || {
                    self.retained
                        .as_deref()
                        .and_then(super::retained::RetainedContext::consuming_issuer::<C>)
                },
                &self.theory,
                TransientSite::CallbackLemma,
                lemma.iter().copied(),
            )?;
            self.stats.theory_lemmas += 1;
            let artifact = match kind {
                LemmaKind::Learned | LemmaKind::Global => self.local_artifact,
                LemmaKind::Assumption => self.assumption_artifact,
            };
            match self.add_lemma(lemma, kind != LemmaKind::Learned, artifact)? {
                Step::Unsat => return Ok(Step::Unsat),
                Step::Artifact | Step::Certificate(_) => {
                    unreachable!("consumption errors return from add_lemma")
                }
                Step::Progress => step = Step::Progress,
                Step::Idle => {}
            }
        }
        Ok(step)
    }

    #[cfg(any(test, feature = "certify", feature = "proofs"))]
    fn apply_checked(&mut self, requests: &TheoryRequests) -> Result<Step<C::Failure>, C::Error> {
        let mut step = if requests.fresh_atoms() > 0 {
            Step::Progress
        } else {
            Step::Idle
        };
        for _ in 0..requests.fresh_atoms() {
            let var = self.new_var();
            self.set_theory_var(var);
        }
        if let Some(lit) = requests.phase_hint() {
            self.theory_phase_hint = Some(lit);
        }
        if let Some(lit) = requests.decision_hint() {
            self.theory_decision_hint = Some(lit);
        }
        if requests.has_conflict {
            let progress = self.with_theory_event(|solver| {
                check_theory(
                    &mut solver.certificate,
                    || {
                        solver
                            .retained
                            .as_deref()
                            .and_then(super::retained::RetainedContext::consuming_issuer::<C>)
                    },
                    &solver.theory,
                    TransientSite::RequestConflict,
                    requests.conflict.iter().map(|&lit| !lit),
                )?;
                solver.conflict_lits.clear();
                for &lit in &requests.conflict {
                    solver.check_lit(lit);
                    debug_assert!(
                        solver.value(lit).is_true(),
                        "conflict literal {lit:?} is not true"
                    );
                    solver.conflict_lits.push(!lit);
                }
                solver.theory_conflict()
            })?;
            if !progress {
                return Ok(Step::Unsat);
            }
            step = Step::Progress;
        } else {
            for &lit in &requests.propagations {
                self.check_lit(lit);
                match self.value(lit) {
                    LBool::True => {}
                    LBool::Undef => {
                        self.assign(lit, Reason::theory(self.local_artifact));
                        self.artifacts.require(self.local_artifact)?;
                        self.pending_certificate_abort()?;
                        self.stats.theory_propagations += 1;
                        step = Step::Progress;
                    }
                    LBool::False => {
                        self.explain_buf.clear();
                        self.theory.explain(lit, &mut self.explain_buf);
                        let progress = self.with_theory_event(|solver| {
                            check_theory(
                                &mut solver.certificate,
                                || {
                                    solver.retained.as_deref().and_then(
                                        super::retained::RetainedContext::consuming_issuer::<C>,
                                    )
                                },
                                &solver.theory,
                                TransientSite::FalsePropagation,
                                std::iter::once(lit).chain(
                                    solver.explain_buf.iter().map(|&antecedent| !antecedent),
                                ),
                            )?;
                            solver.conflict_lits.clear();
                            solver.conflict_lits.push(lit);
                            for i in 0..solver.explain_buf.len() {
                                let antecedent = solver.explain_buf[i];
                                solver.check_lit(antecedent);
                                solver.conflict_lits.push(!antecedent);
                            }
                            solver.theory_conflict()
                        })?;
                        if !progress {
                            return Ok(Step::Unsat);
                        }
                        step = Step::Progress;
                        break;
                    }
                }
            }
        }
        for (lemma, kind) in requests.lemmas().zip(requests.lemma_kinds()) {
            check_theory(
                &mut self.certificate,
                || {
                    self.retained
                        .as_deref()
                        .and_then(super::retained::RetainedContext::consuming_issuer::<C>)
                },
                &self.theory,
                TransientSite::CallbackLemma,
                lemma.iter().copied(),
            )?;
            self.stats.theory_lemmas += 1;
            let artifact = match kind {
                LemmaKind::Learned | LemmaKind::Global => self.local_artifact,
                LemmaKind::Assumption => self.assumption_artifact,
            };
            match self.add_lemma(lemma, kind != LemmaKind::Learned, artifact)? {
                Step::Unsat => return Ok(Step::Unsat),
                Step::Artifact | Step::Certificate(_) => {
                    unreachable!("consumption errors return from add_lemma")
                }
                Step::Progress => step = Step::Progress,
                Step::Idle => {}
            }
        }
        Ok(step)
    }

    #[cfg(any(test, feature = "certify", feature = "proofs"))]
    fn with_theory_event<V>(
        &mut self,
        consume: impl FnOnce(&mut Self) -> Result<V, C::Error>,
    ) -> Result<V, C::Error> {
        self.certificate.begin_theory_event();
        let event = TheoryEventGuard { solver: self };
        consume(&mut *event.solver)
    }

    fn false_clause_artifact(&mut self) -> Result<ArtifactId, ArtifactError> {
        let mut artifact = self.open_accumulation(self.local_artifact);
        for i in 0..self.conflict_lits.len() {
            let false_lit = self.conflict_lits[i];
            debug_assert!(self.value(false_lit).is_false());
            self.record_artifact(
                &mut artifact,
                self.reasons[false_lit.var().index()].artifact(),
            )?;
        }
        self.close_accumulation(artifact, self.local_artifact)
    }

    /// Learns from the false clause in `conflict_lits`, keeping it as a learned clause when it is
    /// short and two of its literals are on the conflict level (Yices `cache_tclauses`).
    ///
    /// The caller has checked `conflict_lits`, in this order and with no theory change since, so
    /// the clause is checked again only once its literals change: when selector guards are added
    /// or duplicates removed.
    fn theory_conflict(&mut self) -> Result<bool, C::Error> {
        #[cfg(test)]
        super::observe::repeated_theory_check_skipped::<C>(&self.conflict_lits, false);
        self.stats.theory_conflicts += 1;
        let artifact = self.false_clause_artifact()?;
        let checked = self.conflict_lits.len();
        if self.retained.is_some() {
            let mut guarded = std::mem::take(&mut self.conflict_lits);
            let result = self.preserve_guards(&mut guarded, artifact);
            self.conflict_lits = guarded;
            result?;
        }
        // Guards are only appended, so an unchanged length means none was added.
        let guarded = self.conflict_lits.len() != checked;
        let level = self
            .conflict_lits
            .iter()
            .map(|&l| self.level(l))
            .max()
            .unwrap_or(0);
        if level == 0 || self.conflict_lits.len() > CACHE_THEORY_CLAUSE {
            #[cfg(test)]
            super::observe::theory_branch(|branches| &mut branches.long_conflicts);
            let clause = std::mem::take(&mut self.conflict_lits);
            let result =
                self.recheck_theory_clause(TransientSite::TheoryConflict, &clause, guarded);
            self.conflict_lits = clause;
            result?;
            #[cfg(any(test, feature = "certify", feature = "proofs"))]
            if level != 0 {
                self.certificate.end_theory_event();
            }
            return self.on_conflict(Conflict::Lits(artifact), level);
        }
        let mut clause = std::mem::take(&mut self.conflict_lits);
        let before = clause.len();
        clause.sort_unstable();
        clause.dedup();
        // Each length is compared on its own, so a removed duplicate cannot hide an added guard.
        let changed = guarded || clause.len() != before;
        let mut top = clause
            .iter()
            .enumerate()
            .filter(|&(_, &l)| self.level(l) == level)
            .map(|(i, _)| i);
        let conflict = match (top.next(), top.next()) {
            (Some(a), Some(b)) => {
                #[cfg(test)]
                super::observe::theory_branch(|branches| &mut branches.swapped_conflicts);
                clause.swap(0, a);
                clause.swap(1, b);
                self.recheck_theory_clause(TransientSite::TheoryConflict, &clause, changed)?;
                let glue = self.clause_quality_glue(&clause);
                if C::CAPTURE_ROOTS {
                    self.capture_stored_transient(&clause, self.storage_artifact(artifact))?;
                }
                self.add_learnt_clause(&clause, glue, artifact)
            }
            _ => {
                #[cfg(test)]
                super::observe::theory_branch(|branches| &mut branches.other_conflicts);
                self.recheck_theory_clause(TransientSite::TheoryConflict, &clause, changed)?;
                Conflict::Lits(artifact)
            }
        };
        self.conflict_lits = clause;
        #[cfg(any(test, feature = "certify", feature = "proofs"))]
        self.certificate.end_theory_event();
        self.on_conflict(conflict, level)
    }

    /// Checks a theory clause again at `site` when its literals `changed` since the caller's
    /// check. An unchanged clause has the same literals at the same search point, which that check
    /// accepted, so a second submission would only repeat it.
    pub(super) fn recheck_theory_clause(
        &mut self,
        site: TransientSite,
        clause: &[Lit],
        changed: bool,
    ) -> Result<(), C::Error> {
        #[cfg(test)]
        let changed = changed || super::observe::keeps_repeated_checks();
        if !changed {
            #[cfg(test)]
            super::observe::repeated_theory_check_skipped::<C>(clause, true);
            return Ok(());
        }
        #[cfg(test)]
        super::observe::repeated_theory_check_kept();
        check_theory(
            &mut self.certificate,
            || {
                self.retained
                    .as_deref()
                    .and_then(super::retained::RetainedContext::consuming_issuer::<C>)
            },
            &self.theory,
            site,
            clause.iter().copied(),
        )
    }

    /// Adds a theory-valid clause and acts on it when it is unit or false under the assignment.
    fn add_lemma(
        &mut self,
        lemma: &[Lit],
        original: bool,
        artifact: ArtifactId,
    ) -> Result<Step<C::Failure>, C::Error> {
        if search_trace::recording() {
            search_trace::lemma(lemma, original);
        }
        let mut clause = std::mem::take(&mut self.lemma_buf);
        clause.clear();
        clause.extend_from_slice(lemma);
        let step = self.add_lemma_clause(&mut clause, original, artifact);
        self.lemma_buf = clause;
        step
    }

    fn add_lemma_clause(
        &mut self,
        clause: &mut Vec<Lit>,
        original: bool,
        artifact: ArtifactId,
    ) -> Result<Step<C::Failure>, C::Error> {
        let Some(artifact) =
            (if C::ProofClauses::ENABLED && C::CHECK_TRANSIENT && self.certificate.wants_rup() {
                let source = clause.clone();
                let normalized = self.normalize_root(clause, artifact)?;
                if normalized.is_some() {
                    self.check_rup(clause, TransientSite::CallbackLemma, |_| source)?;
                }
                normalized
            } else {
                self.normalize_root(clause, artifact)?
            })
        else {
            return Ok(Step::Idle);
        };
        if !C::ProofClauses::ENABLED || !self.certificate.wants_rup() {
            check_transient(
                &mut self.certificate,
                TransientSite::CallbackLemma,
                clause.iter().copied(),
                || TransientPayload::TrustedLearnedClause,
            )?;
        }
        match clause.len() {
            0 => {
                self.check_rup(&[], TransientSite::TerminalConflict, |_| clause.clone())?;
                self.ok = false;
                return Ok(Step::Unsat);
            }
            1 => {
                self.backtrack(0);
                let kind = if original {
                    Kind::Original
                } else {
                    Kind::Learnt
                };
                self.record_unit(clause[0], kind, artifact, Default::default());
                self.assign(clause[0], Reason::unit(artifact));
                if C::CAPTURE_ROOTS {
                    self.capture_stored_transient(&[clause[0]], artifact)?;
                }
                return Ok(Step::Progress);
            }
            _ => {}
        }
        // Watch non-false literals first, then false ones from the highest level down.
        clause.sort_by_key(|&l| match self.value(l) {
            LBool::False => u64::from(u32::MAX - self.level(l)) + 1,
            _ => 0,
        });
        if !self.certificate.wants_rup() {
            check_transient(
                &mut self.certificate,
                TransientSite::CallbackLemma,
                clause.iter().copied(),
                || TransientPayload::TrustedLearnedClause,
            )?;
        }
        let (first, second) = (clause[0], clause[1]);
        let conflict = if original {
            self.store_clause(clause, Kind::Original, 0, artifact, Default::default())
        } else {
            let glue = self.clause_quality_glue(clause);
            self.add_learnt_clause(clause, glue, artifact)
        };
        if C::CAPTURE_ROOTS {
            self.capture_stored_transient(clause, self.storage_artifact(artifact))?;
        }
        let reason = conflict.reason();
        match (self.value(first), self.value(second)) {
            (LBool::False, _) => {
                let top = self.level(first);
                let below = self.level(second);
                if top > below {
                    self.backtrack(below);
                    self.assign(first, reason);
                    Ok(Step::Progress)
                } else if self.on_conflict(conflict, top)? {
                    Ok(Step::Progress)
                } else {
                    Ok(Step::Unsat)
                }
            }
            (LBool::Undef, LBool::False) => {
                self.backtrack(self.level(second));
                self.assign(first, reason);
                Ok(Step::Progress)
            }
            _ => Ok(Step::Idle),
        }
    }
}

#[cfg(test)]
#[allow(private_bounds)]
impl<T: Theory, C: ConsumptionSink> Solver<T, C> {
    pub(crate) fn transient_theory_decisions_for_test(
        &mut self,
        activation: &[Lit],
        decisions: &[Lit],
    ) -> (Vec<Lit>, ArtifactId) {
        self.transient_assign_decisions_for_test(activation, decisions);
        let learned = self.learnt.clone();
        let artifact = self.reasons[learned[0].var().index()].artifact();
        self.backtrack(0);
        (learned, artifact)
    }

    fn transient_assign_decisions_for_test(&mut self, activation: &[Lit], decisions: &[Lit]) {
        self.backtrack(0);
        self.assumptions = activation.to_vec();
        for &lit in activation.iter().chain(decisions) {
            self.new_level();
            if self.value(lit).is_undef() {
                self.assign(lit, Reason::DECISION);
            }
            assert!(self.propagate().is_none());
            if self.theory_pending() {
                assert!(matches!(self.theory_assert(), Step::Idle | Step::Progress));
            }
        }
    }

    pub(crate) fn transient_explanation_for_test(
        &mut self,
        activation: &[Lit],
        decision: Lit,
        target: Lit,
        cache: bool,
    ) -> ArtifactId {
        self.transient_assign_decisions_for_test(activation, &[decision]);
        let reason = self.reasons[target.var().index()];
        assert!(self.value(target).is_true() && reason.is_theory());
        assert!(self.explain_var(target.var(), cache).is_ok());
        reason.artifact()
    }

    pub(crate) fn transient_backtrack_for_test(&mut self) {
        self.backtrack(0);
    }

    pub(crate) fn transient_unit_artifact_for_test(&self, lit: Lit) -> Option<ArtifactId> {
        let reason = self.reasons[lit.var().index()];
        (self.value(lit).is_true() && matches!(reason.kind(), super::ReasonKind::Unit))
            .then_some(reason.artifact())
    }

    pub(crate) fn transient_clause_artifact_for_test(&self, body: &[Lit]) -> Option<ArtifactId> {
        if let [a, b] = *body {
            if let Some(edge) = self.bins[a.index()].iter().find(|edge| edge.other == b) {
                return Some(edge.artifact);
            }
        }
        [&self.originals, &self.learnts, &self.explanations]
            .into_iter()
            .flatten()
            .find_map(|&reference| {
                let stored = self.arena.lits(reference);
                (!self.arena.is_deleted(reference)
                    && stored.len() == body.len()
                    && body.iter().all(|lit| stored.contains(lit)))
                .then(|| self.arena.artifact(reference))
            })
    }
}

#[cfg(test)]
mod event_tests {
    use super::*;
    use crate::certify::{
        TransientCertificateFailure, TransientCertificateSink, TransientEvidence,
    };
    use crate::engine::theory::NoTheory;

    #[derive(Default)]
    struct EventProbe(bool);

    impl super::super::certificate::ProofPolicy for EventProbe {
        type ProofClauses = super::super::lrat::NoLrat;
    }

    impl TransientCertificateSink for EventProbe {
        type Failure = TransientCertificateFailure;
        const CHECK_TRANSIENT: bool = true;
        fn begin_theory_event(&mut self) {
            self.0 = true;
        }
        fn end_theory_event(&mut self) {
            self.0 = false;
        }
        fn check_transient(&mut self, _: TransientEvidence) -> Result<(), Self::Failure> {
            Ok(())
        }
    }

    #[test]
    fn theory_event_theory_event_unwind_closes_the_sink() {
        let mut solver = Solver::new_with_certificate(NoTheory, EventProbe::default());
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let _: Result<(), _> = solver.with_theory_event(|solver| {
                assert!(solver.certificate.0);
                panic!("event unwinding");
            });
        }));
        assert!(result.is_err());
        assert!(!solver.certificate.0);
    }
}
