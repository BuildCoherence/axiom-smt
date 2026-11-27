use super::lit::{LBool, Lit, Var};
use std::convert::Infallible;
use std::fmt::Debug;
use std::sync::atomic::{AtomicU64, Ordering};

#[allow(
    dead_code,
    reason = "The combined-theory routes have no product caller yet; every combined logic stays refused at set-logic."
)]
pub(crate) mod causal;
mod hub;
#[allow(
    dead_code,
    reason = "Combined-theory plugin contracts also compile without production plugins."
)]
mod plugin;
#[cfg(test)]
mod tests;

pub(crate) use hub::{TheoryHub, UfOnly};
pub(crate) use plugin::{
    DisequalityEvent, ENodeRole, EufEvent, MergeEvent, MergeReason, PluginId, TheoryValue,
    TheoryValueKind,
};

static NEXT_CALLBACK_ID: AtomicU64 = AtomicU64::new(1);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum GuardKind {
    Global,
    Assumption(Lit),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum LemmaKind {
    Learned,
    Global,
    Assumption,
}

/// A clause-validity claim usable only in the callback that created it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct ClauseGuard {
    callback: u64,
    kind: GuardKind,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum CallbackError {
    OutsideSearch,
    MissingGuard,
    StaleGuard,
    InactiveAssumption,
    UnknownVariable,
    AssignedVariable,
    HintLimit,
    NoCandidate,
    NonBlockingClause,
    VariableLimit,
    ExtensionDisabled,
    ExtensionOwner,
    ExtensionEpoch,
    ExtensionGeneration,
    ExtensionVariable,
    ExtensionSort,
    ExtensionReason,
    ExtensionScope,
    ExtensionLevel,
    ExtensionAssigned,
    ExtensionLimit,
    ExtensionAntecedent,
}

#[derive(Clone, Copy)]
struct CallbackScope<'a> {
    id: u64,
    assumptions: &'a [Lit],
    vars: u32,
    limit: u32,
    candidate: bool,
}

/// Outcome of checking one complete candidate.
#[must_use]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FinalCheck<R> {
    Done,
    Progress,
    Incomplete(R),
}

/// A theory solver owned and driven by the CDCL core (DPLL(T), lazy explanations).
///
/// The core forwards assignments of variables marked by `Solver::set_theory_var`,
/// including literals the theory propagated itself. Literals a theory reports as
/// antecedents must be currently true, and an explanation may only use literals
/// assigned before the literal it explains.
pub trait Theory {
    type IncompleteReason: Copy + Eq + Debug;

    /// Enables the crate-private exact assignment channel.
    const HAS_EXTENSIONS: bool = false;

    /// Prefers a selected variable's phase without asserting a fact.
    fn preferred_phase(&self, _variable: Var) -> Option<bool> {
        None
    }

    /// The core opened a new decision level.
    fn push_level(&mut self);

    /// The core undid the `levels` most recent decision levels; restore the state
    /// from before they opened, including which literals were asserted.
    fn pop_levels(&mut self, levels: u32);

    /// Newly assigned theory literals in trail order, delivered after Boolean
    /// propagation reaches a fixpoint.
    fn assert_lits(&mut self, lits: &[Lit], ctx: &mut TheoryCtx<'_>);

    /// Reports whether a complete candidate is accepted, changed, or incomplete.
    fn final_check(&mut self, ctx: &mut TheoryCtx<'_>) -> FinalCheck<Self::IncompleteReason>;

    /// Appends true literals whose conjunction implies `lit`. Called for literals
    /// this theory passed to `TheoryCtx::propagate`, including ones the core found
    /// already false.
    fn explain(&mut self, lit: Lit, out: &mut Vec<Lit>);

    #[allow(private_interfaces)]
    fn theory_witness_record(&self, _clause: &[Lit]) -> Option<TheoryWitnessRecord> {
        None
    }

    #[allow(
        private_interfaces,
        reason = "The doc-hidden engine trait carries crate-private certificate evidence."
    )]
    fn certificate_payload(&self, _clause: &[Lit]) -> Option<crate::certify::TheoryPayload> {
        None
    }

    #[allow(private_interfaces)]
    fn certificate_payload_bound(
        &self,
        clause: &[Lit],
        positions: &[Option<u32>],
    ) -> Option<crate::certify::TheoryPayload> {
        if clause.len() != positions.len()
            || positions
                .iter()
                .enumerate()
                .any(|(i, position)| *position != u32::try_from(i).ok())
        {
            return None;
        }
        self.certificate_payload(clause)
    }
}

/// The theory of pure propositional logic.
#[derive(Debug, Default)]
pub struct NoTheory;

impl Theory for NoTheory {
    type IncompleteReason = Infallible;

    fn push_level(&mut self) {}

    fn pop_levels(&mut self, _levels: u32) {}

    fn assert_lits(&mut self, _lits: &[Lit], _ctx: &mut TheoryCtx<'_>) {}

    fn final_check(&mut self, _ctx: &mut TheoryCtx<'_>) -> FinalCheck<Self::IncompleteReason> {
        FinalCheck::Done
    }

    fn explain(&mut self, _lit: Lit, _out: &mut Vec<Lit>) {
        unreachable!("the propositional theory never propagates")
    }
}

/// Requests a theory makes during one callback; the core applies them afterwards.
#[derive(Debug, Default)]
pub struct TheoryRequests {
    pub propagations: Vec<Lit>,
    /// Currently true literals that are jointly theory-inconsistent.
    pub conflict: Vec<Lit>,
    pub has_conflict: bool,
    lemma_lits: Vec<Lit>,
    lemma_ends: Vec<usize>,
    lemma_kinds: Vec<LemmaKind>,
    fresh_atoms: u32,
    phase_hint: Option<Lit>,
    decision_hint: Option<Lit>,
}

impl TheoryRequests {
    #[cfg(test)]
    pub(crate) fn inject_atom_retirement_request_for_test(&mut self, variable: Var, field: u8) {
        match field {
            13 => self.propagations.push(variable.pos()),
            14 => self.conflict.push(variable.pos()),
            15 => {
                self.lemma_lits.push(variable.pos());
                self.lemma_ends.push(self.lemma_lits.len());
            }
            16 => self.decision_hint = Some(variable.pos()),
            17 => self.phase_hint = Some(variable.pos()),
            _ => unreachable!(),
        }
    }

    pub fn clear(&mut self) {
        self.propagations.clear();
        self.conflict.clear();
        self.has_conflict = false;
        self.lemma_lits.clear();
        self.lemma_ends.clear();
        self.lemma_kinds.clear();
        self.fresh_atoms = 0;
        self.phase_hint = None;
        self.decision_hint = None;
    }

    pub fn is_empty(&self) -> bool {
        self.propagations.is_empty()
            && !self.has_conflict
            && self.lemma_ends.is_empty()
            && self.fresh_atoms == 0
            && self.phase_hint.is_none()
            && self.decision_hint.is_none()
    }

    /// Theory-valid clauses to add, each possibly unit or falsified.
    pub fn lemmas(&self) -> impl Iterator<Item = &[Lit]> + '_ {
        let mut start = 0;
        self.lemma_ends.iter().map(move |&end| {
            let lemma = &self.lemma_lits[start..end];
            start = end;
            lemma
        })
    }

    pub(crate) fn lemma_kinds(&self) -> impl Iterator<Item = LemmaKind> + '_ {
        self.lemma_kinds.iter().copied()
    }

    pub(crate) fn fresh_atoms(&self) -> u32 {
        self.fresh_atoms
    }

    pub(crate) fn phase_hint(&self) -> Option<Lit> {
        self.phase_hint
    }

    pub(crate) fn decision_hint(&self) -> Option<Lit> {
        self.decision_hint
    }
}

/// The core's view and request channel during one theory callback.
pub struct TheoryCtx<'a> {
    values: &'a [LBool],
    level: u32,
    requests: &'a mut TheoryRequests,
    scope: Option<CallbackScope<'a>>,
    extension: Option<super::sat::extension::ExtensionCtx<'a>>,
}

impl<'a> TheoryCtx<'a> {
    pub(crate) fn with_extensions(&mut self, extension: super::sat::extension::ExtensionCtx<'a>) {
        self.extension = Some(extension);
    }

    #[allow(
        dead_code,
        reason = "Exact Choice callbacks are exercised by opt-in theories in SAT tests."
    )]
    pub(crate) fn assign_real(
        &mut self,
        variable: super::sat::extension::ExtensionVar,
        value: crate::exact::ExactRational,
        key: u32,
    ) -> Result<super::sat::extension::AssignmentId, CallbackError> {
        self.scope.ok_or(CallbackError::OutsideSearch)?;
        self.extension
            .as_mut()
            .ok_or(CallbackError::ExtensionDisabled)?
            .assign_real(variable, value, key)
    }

    #[allow(
        dead_code,
        reason = "Exact Choice callbacks are exercised by opt-in theories in SAT tests."
    )]
    pub(crate) fn extension_entry(
        &self,
        id: super::sat::extension::AssignmentId,
    ) -> Result<&super::sat::extension::ExtensionEntry, CallbackError> {
        self.extension
            .as_ref()
            .ok_or(CallbackError::ExtensionDisabled)?
            .entry(id)
    }

    #[allow(
        dead_code,
        reason = "Exact Choice callbacks are exercised by opt-in theories in SAT tests."
    )]
    pub(crate) fn validate_assignment_reason(
        &self,
        id: super::sat::extension::AssignmentId,
        reason: &super::sat::extension::AssignmentReason,
    ) -> Result<&super::sat::extension::ExtensionEntry, CallbackError> {
        self.extension
            .as_ref()
            .ok_or(CallbackError::ExtensionDisabled)?
            .validate_reason(id, reason)
    }

    #[allow(
        dead_code,
        reason = "Exact Choice callbacks are exercised by opt-in theories in SAT tests."
    )]
    pub(crate) fn choice_conflict(
        &mut self,
        assignment: super::sat::extension::AssignmentId,
        reason: &super::sat::extension::AssignmentReason,
        antecedents: &[Lit],
    ) -> Result<(), CallbackError> {
        self.scope.ok_or(CallbackError::OutsideSearch)?;
        self.extension
            .as_mut()
            .ok_or(CallbackError::ExtensionDisabled)?
            .choice_conflict(assignment, reason, antecedents)
    }

    #[cfg(test)]
    pub(crate) fn invalidate_choice_conflict_for_test(&mut self) {
        self.extension
            .as_mut()
            .unwrap()
            .invalidate_conflict_for_test();
    }

    #[cfg(test)]
    pub(crate) fn invalidate_extension_request_for_test(&mut self) {
        self.extension
            .as_mut()
            .unwrap()
            .invalidate_request_for_test();
    }

    /// `values` is indexed by `Lit::index` and holds each literal's own value.
    pub fn new(values: &'a [LBool], level: u32, requests: &'a mut TheoryRequests) -> Self {
        Self {
            values,
            level,
            requests,
            scope: None,
            extension: None,
        }
    }

    pub(crate) fn for_search(
        values: &'a [LBool],
        level: u32,
        requests: &'a mut TheoryRequests,
        assumptions: &'a [Lit],
        limit: u32,
    ) -> Self {
        Self {
            values,
            level,
            requests,
            scope: Some(CallbackScope {
                id: NEXT_CALLBACK_ID.fetch_add(1, Ordering::Relaxed),
                assumptions,
                vars: (values.len() / 2) as u32,
                limit,
                candidate: false,
            }),
            extension: None,
        }
    }

    pub(crate) fn for_final_check(
        values: &'a [LBool],
        level: u32,
        requests: &'a mut TheoryRequests,
        assumptions: &'a [Lit],
        limit: u32,
    ) -> Self {
        let mut ctx = Self::for_search(values, level, requests, assumptions, limit);
        ctx.scope.as_mut().expect("search callback").candidate = true;
        ctx
    }

    #[inline]
    pub fn value(&self, lit: Lit) -> LBool {
        if let Some(value) = self.values.get(lit.index()) {
            return *value;
        }
        let scope = self.scope.expect("literal of an unknown variable");
        assert!(
            lit.var().0 < scope.vars + self.requests.fresh_atoms,
            "literal of an unknown variable"
        );
        LBool::Undef
    }

    #[inline]
    pub fn level(&self) -> u32 {
        self.level
    }

    /// `lit` follows from the current assignment; `Theory::explain` supplies the reason on demand.
    #[inline]
    pub fn propagate(&mut self, lit: Lit) {
        self.requests.propagations.push(lit);
    }

    /// Reports currently true literals that are jointly theory-inconsistent. Only the first
    /// conflict of a callback is kept.
    pub fn conflict(&mut self, antecedents: &[Lit]) {
        if !self.requests.has_conflict {
            self.requests.has_conflict = true;
            self.requests.conflict.clear();
            self.requests.conflict.extend_from_slice(antecedents);
        }
    }

    #[inline]
    pub fn in_conflict(&self) -> bool {
        self.requests.has_conflict
    }

    pub(crate) fn propagation_count(&self) -> usize {
        self.requests.propagations.len()
    }

    pub(crate) fn propagations_from(&self, start: usize) -> &[Lit] {
        &self.requests.propagations[start..]
    }

    /// Adds a theory-valid clause.
    pub fn add_lemma(&mut self, clause: &[Lit]) {
        assert!(
            clause.iter().all(|lit| lit.index() < self.values.len()),
            "a clause over a fresh atom needs an explicit guard"
        );
        self.requests.lemma_lits.extend_from_slice(clause);
        self.requests
            .lemma_ends
            .push(self.requests.lemma_lits.len());
        self.requests.lemma_kinds.push(LemmaKind::Learned);
    }

    /// Claims a clause is valid under every solve of this solver.
    pub(crate) fn global_guard(&self) -> Result<ClauseGuard, CallbackError> {
        let scope = self.scope.ok_or(CallbackError::OutsideSearch)?;
        Ok(ClauseGuard {
            callback: scope.id,
            kind: GuardKind::Global,
        })
    }

    /// Claims a clause is valid while a current assumption holds.
    pub(crate) fn assumption_guard(&self, lit: Lit) -> Result<ClauseGuard, CallbackError> {
        let scope = self.scope.ok_or(CallbackError::OutsideSearch)?;
        if !scope.assumptions.contains(&lit) || self.value(lit) != LBool::True {
            return Err(CallbackError::InactiveAssumption);
        }
        Ok(ClauseGuard {
            callback: scope.id,
            kind: GuardKind::Assumption(lit),
        })
    }

    fn check_guard(&self, guard: Option<ClauseGuard>) -> Result<GuardKind, CallbackError> {
        let scope = self.scope.ok_or(CallbackError::OutsideSearch)?;
        let guard = guard.ok_or(CallbackError::MissingGuard)?;
        if guard.callback != scope.id {
            return Err(CallbackError::StaleGuard);
        }
        if let GuardKind::Assumption(lit) = guard.kind {
            if !scope.assumptions.contains(&lit) || self.value(lit) != LBool::True {
                return Err(CallbackError::InactiveAssumption);
            }
        }
        Ok(guard.kind)
    }

    /// Reserves one frozen theory atom for creation after this callback returns.
    pub(crate) fn new_atom(&mut self, guard: Option<ClauseGuard>) -> Result<Var, CallbackError> {
        self.check_guard(guard)?;
        let scope = self.scope.ok_or(CallbackError::OutsideSearch)?;
        let index = scope
            .vars
            .checked_add(self.requests.fresh_atoms)
            .ok_or(CallbackError::VariableLimit)?;
        if index >= scope.limit {
            return Err(CallbackError::VariableLimit);
        }
        self.requests.fresh_atoms += 1;
        Ok(Var(index))
    }

    fn check_hint(&self, lit: Lit) -> Result<(), CallbackError> {
        let scope = self.scope.ok_or(CallbackError::OutsideSearch)?;
        if lit.var().0 >= scope.vars + self.requests.fresh_atoms {
            return Err(CallbackError::UnknownVariable);
        }
        if self.value(lit) != LBool::Undef {
            return Err(CallbackError::AssignedVariable);
        }
        Ok(())
    }

    /// Prefers this polarity if the SAT heuristic next selects the variable.
    pub(crate) fn phase_hint(&mut self, lit: Lit) -> Result<(), CallbackError> {
        self.check_hint(lit)?;
        if self.requests.phase_hint.is_some() {
            return Err(CallbackError::HintLimit);
        }
        self.requests.phase_hint = Some(lit);
        Ok(())
    }

    /// Offers one literal as the next decision after all assumptions.
    pub(crate) fn decision_hint(&mut self, lit: Lit) -> Result<(), CallbackError> {
        self.check_hint(lit)?;
        if self.requests.decision_hint.is_some() {
            return Err(CallbackError::HintLimit);
        }
        self.requests.decision_hint = Some(lit);
        Ok(())
    }

    /// Queues a clause valid globally or under the guard's current assumption.
    pub(crate) fn add_guarded_clause(
        &mut self,
        guard: Option<ClauseGuard>,
        clause: &[Lit],
    ) -> Result<(), CallbackError> {
        let kind = self.check_guard(guard)?;
        let scope = self.scope.ok_or(CallbackError::OutsideSearch)?;
        let bound = scope.vars + self.requests.fresh_atoms;
        if clause.iter().any(|lit| lit.var().0 >= bound) {
            return Err(CallbackError::UnknownVariable);
        }
        self.queue_guarded_clause(kind, clause);
        Ok(())
    }

    /// Rejects the complete candidate with a guarded clause false in that candidate.
    pub(crate) fn reject_model(
        &mut self,
        guard: Option<ClauseGuard>,
        clause: &[Lit],
    ) -> Result<(), CallbackError> {
        let scope = self.scope.ok_or(CallbackError::OutsideSearch)?;
        if !scope.candidate {
            return Err(CallbackError::NoCandidate);
        }
        let kind = self.check_guard(guard)?;
        let bound = scope.vars + self.requests.fresh_atoms;
        if clause.iter().any(|lit| lit.var().0 >= bound) {
            return Err(CallbackError::UnknownVariable);
        }
        if clause.iter().any(|&lit| self.value(lit) != LBool::False) {
            return Err(CallbackError::NonBlockingClause);
        }
        self.queue_guarded_clause(kind, clause);
        Ok(())
    }

    fn queue_guarded_clause(&mut self, kind: GuardKind, clause: &[Lit]) {
        self.requests.lemma_lits.extend_from_slice(clause);
        if let GuardKind::Assumption(lit) = kind {
            self.requests.lemma_lits.push(!lit);
        }
        self.requests
            .lemma_ends
            .push(self.requests.lemma_lits.len());
        self.requests.lemma_kinds.push(match kind {
            GuardKind::Global => LemmaKind::Global,
            GuardKind::Assumption(_) => LemmaKind::Assumption,
        });
    }
}

#[allow(
    dead_code,
    reason = "The combined-theory routes have no product caller yet; every combined logic stays refused at set-logic."
)]
pub(crate) mod lra;

#[allow(
    dead_code,
    reason = "The combined-theory routes have no product caller yet; every combined logic stays refused at set-logic."
)]
mod witness_records;

pub(crate) use witness_records::{TheoryWitnessEvidence, TheoryWitnessRecord};

#[allow(
    dead_code,
    reason = "The combined-theory routes have no product caller yet; every combined logic stays refused at set-logic."
)]
pub(crate) mod lia;

pub(crate) use hub::Combined;
pub(crate) use plugin::{
    AtomInterest, AtomView, CheckEffort, ExplanationKey, HubError, IncompleteKind, PluginBuildCtx,
    PluginCheck, PluginCtx, SharedTermView, TheoryPlugin,
};
