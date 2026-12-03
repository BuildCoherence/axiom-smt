//! CDCL core: two watched literals with blockers, dedicated binary watches, 1UIP learning with
//! recursive minimization, tiered clause database, VMTF/EVSIDS mode switching, and one theory
//! whose propagations are explained lazily, except at level zero, where they are explained eagerly.

#[cfg(test)]
use crate::certify::TransientCertificateSink;
use crate::certify::{TransientPayload, TransientSite};
use certificate::{bind_clause, check_theory, check_transient, TransientStore};

mod analyze;
pub(crate) mod bve;
pub(crate) mod certificate;
#[allow(
    dead_code,
    reason = "Retained checked attachment hooks compile without a replay driver."
)]
pub(crate) mod transport;

#[cfg(test)]
mod certify_tests;
mod clause;
mod control;
mod lrat;

use lrat::ClauseIds;
mod decide;
#[allow(dead_code)]
pub(crate) mod extension;
mod propagate;
mod reduce;
pub(super) mod retained;
mod theory_link;
mod walk;

#[cfg(test)]
pub(crate) mod observe;
#[cfg(test)]
pub(crate) mod tests;

use crate::certify::DisabledCertificateSink;
use certificate::ConsumptionSink;

use super::lit::{LBool, Lit, Var};
use super::search_trace;
use super::theory::{Theory, TheoryRequests};
use crate::engine::artifact::{
    ArtifactError, ArtifactExport, ArtifactId, ArtifactInspectionError, ArtifactMeta,
    ArtifactRegistry, CheckedArtifactLedger,
};
#[cfg(any(test, feature = "certify"))]
use crate::engine::hash::FxHashSet;
use crate::query::QuerySnapshot;
use clause::{Arena, CRef};
use control::Decision;
use decide::{Ema, Phases, Reluctant, ScoreHeap, Vmtf};
use propagate::{BinaryEdge, BinaryEdges, Conflict, Watcher};

/// Outcome of one `Solver::solve` call.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SolveResult {
    Sat,
    Unsat,
    /// Search ended without a conclusive answer.
    Unknown,
}

/// Search counters for diagnostics and tuning.
#[derive(Clone, Debug, Default)]
pub struct SolverStats {
    pub decisions: u64,
    pub propagations: u64,
    pub conflicts: u64,
    pub restarts: u64,
    pub learned_clauses: u64,
    pub theory_propagations: u64,
    pub theory_conflicts: u64,
    pub theory_lemmas: u64,
    pub reductions: u64,
    pub mode_switches: u64,
    pub rephases: u64,
    pub explanations: u64,
    pub minimized_literals: u64,
}

/// Literals are `u32` with the top bit tagging binary reasons, which caps the variable count.
const MAX_VARS: u32 = (1 << 30) - 2;

/// EVSIDS decay (MiniSat `var_decay`, CaDiCaL `scorefactor`).
const SCORE_DECAY: f64 = 0.95;
/// Smoothing of the decisions-per-conflict average that gates reason-side bumping.
const EMA_DECISIONS: f64 = 1e-3;

/// Conflicts between `stop` polls.
const POLL_CONFLICTS: u64 = 1_000;
/// Propagations between `stop` polls.
const POLL_PROPAGATIONS: u64 = 100_000;

/// Encodes why a variable is assigned: a decision, a clause, a binary clause's other literal,
/// or a theory propagation explained on demand.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Reason {
    packed: u32,
    artifact: ArtifactId,
}

const BINARY_TAG: u32 = 1 << 31;

#[derive(Clone, Copy, Debug)]
enum ReasonKind {
    Decision,
    Unit,
    Theory,
    Binary(Lit),
    Clause(CRef),
}

impl Reason {
    const DECISION_PACKED: u32 = u32::MAX;
    const THEORY_PACKED: u32 = u32::MAX - 1;
    const UNIT_PACKED: u32 = u32::MAX - 2;
    const DECISION: Reason = Reason::decision(ArtifactId::LOCAL);

    #[inline]
    const fn decision(artifact: ArtifactId) -> Reason {
        Reason {
            packed: Self::DECISION_PACKED,
            artifact,
        }
    }

    #[inline]
    const fn unit(artifact: ArtifactId) -> Reason {
        Reason {
            packed: Self::UNIT_PACKED,
            artifact,
        }
    }

    #[inline]
    const fn theory(artifact: ArtifactId) -> Reason {
        Reason {
            packed: Self::THEORY_PACKED,
            artifact,
        }
    }

    #[inline]
    fn clause(c: CRef, artifact: ArtifactId) -> Reason {
        debug_assert!(c < BINARY_TAG);
        Reason {
            packed: c,
            artifact,
        }
    }

    #[inline]
    fn binary(other: Lit, artifact: ArtifactId) -> Reason {
        Reason {
            packed: other.0 | BINARY_TAG,
            artifact,
        }
    }

    #[inline]
    fn kind(self) -> ReasonKind {
        match self.packed {
            Self::DECISION_PACKED => ReasonKind::Decision,
            Self::THEORY_PACKED => ReasonKind::Theory,
            Self::UNIT_PACKED => ReasonKind::Unit,
            r if r & BINARY_TAG != 0 => ReasonKind::Binary(Lit(r & !BINARY_TAG)),
            r => ReasonKind::Clause(r),
        }
    }

    #[inline]
    const fn artifact(self) -> ArtifactId {
        self.artifact
    }

    #[inline]
    fn is_theory(self) -> bool {
        matches!(self.kind(), ReasonKind::Theory)
    }

    #[inline]
    fn with_clause(self, c: CRef) -> Self {
        Self::clause(c, self.artifact)
    }
}

/// Outcome of applying theory requests or of one propagation round.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Step<F = std::convert::Infallible> {
    Idle,
    Progress,
    Unsat,
    Artifact,
    Certificate(F),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum SolveUnknown<R, F = std::convert::Infallible> {
    Stopped,
    Incomplete(R),
    NoProgress,
    Artifact(ArtifactError),
    Certificate(F),
}

enum SearchResult<R, F> {
    Sat,
    Unsat,
    Unknown(SolveUnknown<R, F>),
}

enum FinalStep<R, F> {
    Done,
    Progress,
    Unsat,
    Incomplete(R),
    NoProgress,
    Artifact,
    Certificate(F),
}

#[derive(Clone, Copy, Debug)]
struct UnitClause {
    lit: Lit,
    kind: clause::Kind,
    artifact: ArtifactId,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[allow(dead_code)]
enum RephasePolicy {
    Classic,
    LocalSearch,
}

const DEFAULT_REPHASE_POLICY: RephasePolicy = RephasePolicy::Classic;

/// CDCL solver owning one theory.
#[allow(private_bounds)]
pub struct Solver<T: Theory, C: ConsumptionSink = DisabledCertificateSink> {
    #[allow(dead_code)]
    proof_clauses: C::ProofClauses,
    pub(crate) certificate: C,
    certificate_pending: Option<C::Failure>,
    theory: T,
    /// Indexed by `Lit::index`; both polarities of a variable are kept in sync.
    values: Vec<LBool>,
    levels: Vec<u32>,
    reasons: Vec<Reason>,
    trail: Vec<Lit>,
    /// Trail length at the start of each decision level.
    trail_lim: Vec<usize>,
    qhead: usize,
    /// Trail prefix already forwarded to the theory.
    theory_head: usize,

    arena: Arena,
    artifacts: ArtifactRegistry,
    retained: Option<Box<retained::RetainedContext>>,
    local_artifact: ArtifactId,
    assumption_artifact: ArtifactId,
    /// `watches[l]` holds the long clauses watching `l`, visited when `l` becomes false.
    watches: Vec<Vec<Watcher>>,
    /// `bins[l]` holds the other literal of each binary clause containing `l`.
    bins: Vec<BinaryEdges>,
    units: Vec<UnitClause>,
    originals: Vec<CRef>,
    learnts: Vec<CRef>,
    explanations: Vec<CRef>,
    /// Literals whose watch lists hold watchers of deleted clauses.
    dirty: Vec<Lit>,
    is_dirty: Vec<bool>,

    scores: ScoreHeap,
    vmtf: Vmtf,
    excluded_decisions: Vec<bool>,
    phases: Phases,
    stable: bool,
    evsids: bool,
    focused_vmtf: bool,

    seen: Vec<u8>,
    analyzed: Vec<u32>,
    minimized: Vec<u32>,
    learnt: Vec<Lit>,
    /// Antecedents of the artifact accumulations in progress, innermost last, when the sink defers joins.
    noted: Vec<ArtifactId>,
    minimize_stack: Vec<(u32, u32)>,
    /// Per-decision-level stamp for distinct-level (glue) counting; `solve` sizes it for every
    /// reachable level, which can exceed the variable count through dummy assumption levels.
    level_stamp: Vec<u32>,
    stamp: u32,
    conflict_lits: Vec<Lit>,
    clause_buf: Vec<Lit>,
    lemma_buf: Vec<Lit>,
    reduce_buf: Vec<(u64, CRef)>,

    is_theory: Vec<bool>,
    #[cfg(any(test, feature = "certify"))]
    retired_variables: Vec<bool>,
    frozen: Vec<bool>,
    has_theory_vars: bool,
    theory_lits: Vec<Lit>,
    /// Theory literals fixed at level 0 before they were marked; delivered at the next level-0 round.
    pending_theory: Vec<Lit>,
    requests: TheoryRequests,
    extensions: Option<Box<extension::ExtensionState>>,
    explain_buf: Vec<Lit>,
    theory_phase_hint: Option<Lit>,
    theory_decision_hint: Option<Lit>,

    fast_glue: Ema,
    slow_glue: Ema,
    decision_rate: Ema,
    conflict_decisions: u64,
    reason_bump_delay: u64,
    reason_bump_interval: u64,
    reluctant: Reluctant,
    last_restart: u64,
    /// Propagation effort: watch-list cache lines plus clause visits.
    ticks: u64,
    mode_start_ticks: u64,
    mode_ticks: u64,
    mode_unit: u64,
    next_reduce: u64,
    next_rephase: u64,
    rephase_policy: RephasePolicy,
    walks: u64,
    walk_last_ticks: u64,
    walk_ticks: u64,
    walk_workspace: Option<Box<walk::Workspace>>,
    next_poll_conflicts: u64,
    next_poll_propagations: u64,
    /// Level-0 trail length at the last removal of satisfied clauses.
    simplified_units: usize,

    assumptions: Vec<Lit>,
    /// Restarts and mode switches keep the assumption levels (the bit-vector core hint's option).
    #[cfg(any(test, feature = "certify"))]
    assumption_floor: bool,
    failed: Vec<Lit>,
    model: Vec<LBool>,
    unknown: Option<SolveUnknown<T::IncompleteReason, C::Failure>>,
    ok: bool,
    stats: SolverStats,
}

impl<T: Theory> Solver<T> {
    pub fn new(theory: T) -> Self {
        Self::new_with_certificate(theory, DisabledCertificateSink)
    }
}

#[allow(private_bounds)]
impl<T: Theory, C: ConsumptionSink> Solver<T, C> {
    pub(crate) fn new_with_certificate(
        theory: T,
        certificate: impl certificate::CertificateSource<C>,
    ) -> Self {
        let (certificate, proof_clauses) = certificate.into_certificate();
        Self {
            certificate,
            proof_clauses,
            certificate_pending: None,
            theory,
            values: Vec::new(),
            levels: Vec::new(),
            reasons: Vec::new(),
            trail: Vec::new(),
            trail_lim: Vec::new(),
            qhead: 0,
            theory_head: 0,
            arena: Arena::default(),
            artifacts: if C::DEFERS_ARTIFACT_JOINS {
                ArtifactRegistry::with_antecedent_lists()
            } else {
                ArtifactRegistry::with_capacity(0)
            },
            retained: None,
            local_artifact: ArtifactId::LOCAL,
            assumption_artifact: ArtifactId::LOCAL,
            watches: Vec::new(),
            bins: Vec::new(),
            units: Vec::new(),
            originals: Vec::new(),
            learnts: Vec::new(),
            explanations: Vec::new(),
            dirty: Vec::new(),
            is_dirty: Vec::new(),
            scores: ScoreHeap::new(),
            vmtf: Vmtf::new(),
            excluded_decisions: Vec::new(),
            phases: Phases::default(),
            stable: true,
            evsids: true,
            focused_vmtf: false,
            seen: Vec::new(),
            analyzed: Vec::new(),
            minimized: Vec::new(),
            learnt: Vec::new(),
            noted: Vec::new(),
            minimize_stack: Vec::new(),
            level_stamp: vec![0],
            stamp: 0,
            conflict_lits: Vec::new(),
            clause_buf: Vec::new(),
            lemma_buf: Vec::new(),
            reduce_buf: Vec::new(),
            is_theory: Vec::new(),
            frozen: Vec::new(),
            #[cfg(any(test, feature = "certify"))]
            retired_variables: Vec::new(),
            has_theory_vars: false,
            theory_lits: Vec::new(),
            pending_theory: Vec::new(),
            requests: TheoryRequests::default(),
            extensions: None,
            explain_buf: Vec::new(),
            theory_phase_hint: None,
            theory_decision_hint: None,
            fast_glue: Ema::new(control::EMA_FAST),
            slow_glue: Ema::new(control::EMA_SLOW),
            decision_rate: Ema::new(EMA_DECISIONS),
            conflict_decisions: 0,
            reason_bump_delay: 0,
            reason_bump_interval: 0,
            reluctant: Reluctant::new(),
            last_restart: 0,
            ticks: 0,
            mode_start_ticks: 0,
            mode_ticks: 0,
            mode_unit: 0,
            next_reduce: reduce::REDUCE_INIT,
            next_rephase: control::REPHASE_INT,
            rephase_policy: DEFAULT_REPHASE_POLICY,
            walks: 0,
            walk_last_ticks: 0,
            walk_ticks: 0,
            walk_workspace: None,
            next_poll_conflicts: POLL_CONFLICTS,
            next_poll_propagations: POLL_PROPAGATIONS,
            simplified_units: 0,
            assumptions: Vec::new(),
            #[cfg(any(test, feature = "certify"))]
            assumption_floor: false,
            failed: Vec::new(),
            model: Vec::new(),
            unknown: None,
            ok: true,
            stats: SolverStats::default(),
        }
    }

    pub fn new_var(&mut self) -> Var {
        if C::CAPTURE_ROOTS {
            self.certificate.record_storage_mutation();
        }
        let v = self.levels.len() as u32;
        assert!(v < MAX_VARS, "too many variables");
        self.values.extend([LBool::Undef, LBool::Undef]);
        self.levels.push(0);
        self.reasons.push(Reason::decision(ArtifactId::LOCAL));
        self.watches.extend([Vec::new(), Vec::new()]);
        self.bins
            .extend([BinaryEdges::default(), BinaryEdges::default()]);
        self.is_dirty.extend([false, false]);
        self.seen.push(0);
        self.is_theory.push(false);
        #[cfg(any(test, feature = "certify"))]
        self.retired_variables.push(false);
        self.frozen.push(false);
        self.level_stamp.push(0);
        self.phases.add_var(false);
        self.scores.add_var();
        if self.use_scores() {
            self.scores.insert(v);
        }
        self.vmtf.add_var(v);
        Var(v)
    }

    pub fn num_vars(&self) -> u32 {
        self.levels.len() as u32
    }

    /// Forward this variable's assignments to the theory.
    pub fn set_theory_var(&mut self, var: Var) {
        let v = var.index();
        if self.is_theory[v] {
            return;
        }
        if C::CAPTURE_ROOTS {
            self.certificate.record_storage_mutation();
        }
        self.is_theory[v] = true;
        self.freeze_var(var);
        self.has_theory_vars = true;
        let lit = var.pos();
        if !self.values[lit.index()].is_undef()
            && self.levels[v] == 0
            && self.trail[..self.theory_head]
                .iter()
                .any(|l| l.var() == var)
        {
            let lit = if self.values[lit.index()].is_true() {
                lit
            } else {
                !lit
            };
            self.pending_theory.push(lit);
        }
    }

    #[allow(dead_code, reason = "Current readiness is fenced.")]
    pub(crate) fn current_theory_variables(&self) -> impl Iterator<Item = Var> + '_ {
        self.is_theory
            .iter()
            .enumerate()
            .filter_map(|(index, &marked)| marked.then_some(Var(index as u32)))
    }

    #[cfg(any(test, all(feature = "certify", debug_assertions)))]
    pub(crate) fn can_retire_theory_variable(&self, variable: Var) -> bool {
        let index = variable.index();
        self.is_theory.get(index) == Some(&true)
            && self.retired_variables.get(index) == Some(&false)
            && self.value(variable.pos()) == LBool::Undef
            && !self.trail.iter().any(|literal| literal.var() == variable)
            && !self
                .pending_theory
                .iter()
                .any(|literal| literal.var() == variable)
            && !self
                .theory_lits
                .iter()
                .any(|literal| literal.var() == variable)
            && self
                .theory_decision_hint
                .is_none_or(|literal| literal.var() != variable)
            && self
                .theory_phase_hint
                .is_none_or(|literal| literal.var() != variable)
            && !self
                .requests
                .propagations
                .iter()
                .any(|literal| literal.var() == variable)
            && !self
                .requests
                .conflict
                .iter()
                .any(|literal| literal.var() == variable)
            && !self
                .requests
                .lemmas()
                .flatten()
                .any(|literal| literal.var() == variable)
            && self
                .requests
                .decision_hint()
                .is_none_or(|literal| literal.var() != variable)
            && self
                .requests
                .phase_hint()
                .is_none_or(|literal| literal.var() != variable)
    }

    /// Answer `can_retire_theory_variable` for every candidate after one scan of the trail, the
    /// pending theory literals, the theory literals and the theory requests; the hint lookups stay
    /// per candidate.
    #[cfg(any(test, feature = "certify"))]
    pub(crate) fn can_retire_theory_variables(&self, variables: &[Var]) -> Vec<bool> {
        let mut named = FxHashSet::default();
        for &literal in &self.trail {
            named.insert(literal.var());
        }
        for &literal in &self.pending_theory {
            named.insert(literal.var());
        }
        for &literal in &self.theory_lits {
            named.insert(literal.var());
        }
        for &literal in &self.requests.propagations {
            named.insert(literal.var());
        }
        for &literal in &self.requests.conflict {
            named.insert(literal.var());
        }
        for literal in self.requests.lemmas().flatten() {
            named.insert(literal.var());
        }
        let answers: Vec<bool> = variables
            .iter()
            .map(|&variable| {
                let index = variable.index();
                self.is_theory.get(index) == Some(&true)
                    && self.retired_variables.get(index) == Some(&false)
                    && self.value(variable.pos()) == LBool::Undef
                    && !named.contains(&variable)
                    && self
                        .theory_decision_hint
                        .is_none_or(|literal| literal.var() != variable)
                    && self
                        .theory_phase_hint
                        .is_none_or(|literal| literal.var() != variable)
                    && self
                        .requests
                        .decision_hint()
                        .is_none_or(|literal| literal.var() != variable)
                    && self
                        .requests
                        .phase_hint()
                        .is_none_or(|literal| literal.var() != variable)
            })
            .collect();
        #[cfg(debug_assertions)]
        for (variable, &answer) in variables.iter().zip(&answers) {
            assert_eq!(
                answer,
                self.can_retire_theory_variable(*variable),
                "one-scan can_retire_theory_variables diverges from can_retire_theory_variable",
            );
        }
        answers
    }

    /// Retire every candidate that `can_retire_theory_variables` answered, all-or-nothing: if any
    /// candidate is refused, return without changing anything; otherwise retire all, recording one
    /// storage mutation per variable under CAPTURE_ROOTS and recomputing `has_theory_vars` once
    /// for the whole batch.
    #[cfg(any(test, feature = "certify"))]
    pub(crate) fn retire_theory_variables(&mut self, variables: &[Var]) -> bool {
        let answers = self.can_retire_theory_variables(variables);
        if answers.iter().any(|&retire| !retire) {
            return false;
        }
        for &variable in variables {
            if C::CAPTURE_ROOTS {
                self.certificate.record_storage_mutation();
            }
            self.is_theory[variable.index()] = false;
            self.retired_variables[variable.index()] = true;
        }
        self.has_theory_vars = self.is_theory.iter().any(|&marked| marked);
        true
    }

    #[cfg(any(test, feature = "certify"))]
    pub(crate) fn is_retired_variable(&self, variable: Var) -> bool {
        self.retired_variables.get(variable.index()) == Some(&true)
    }

    #[cfg(test)]
    pub(crate) fn inject_atom_retirement_state_for_test(&mut self, variable: Var, field: u8) {
        match field {
            4 => {
                self.values[variable.pos().index()] = LBool::True;
                self.values[variable.neg().index()] = LBool::False;
            }
            5 => self.trail.push(variable.pos()),
            6 => self.pending_theory.push(variable.pos()),
            7 => self.theory_lits.push(variable.pos()),
            8 => self.theory_decision_hint = Some(variable.pos()),
            12 => self.theory_phase_hint = Some(variable.pos()),
            13..=17 => self
                .requests
                .inject_atom_retirement_request_for_test(variable, field),
            23 => self.is_theory[variable.index()] = false,
            24 => self.retired_variables[variable.index()] = true,
            _ => unreachable!(),
        }
    }

    /// Keeps the assumption levels across stable-mode restarts and mode switches.
    #[cfg(any(test, feature = "certify"))]
    pub(crate) fn keep_assumption_levels(&mut self, keep: bool) {
        self.assumption_floor = keep;
    }

    /// Protects a variable used by theory or model reconstruction from elimination.
    pub(crate) fn freeze_var(&mut self, var: Var) {
        self.check_lit(var.pos());
        self.frozen[var.index()] = true;
    }

    pub(crate) fn is_frozen(&self, var: Var) -> bool {
        self.check_lit(var.pos());
        self.frozen[var.index()]
    }

    /// Preferred first polarity when the variable is decided.
    pub fn set_phase(&mut self, var: Var, value: bool) {
        let v = var.index();
        self.phases.initial[v] = value;
        self.phases.saved[v] = value;
        self.phases.target[v] = 0;
        self.phases.best[v] = 0;
    }

    /// Polarity of every decision on the variable that no theory phase hint overrides.
    pub fn force_phase(&mut self, var: Var, value: bool) {
        self.phases.forced[var.index()] = if value { 1 } else { -1 };
    }

    pub(crate) fn reserve_artifacts(&mut self, additional: usize) {
        self.artifacts.reserve_leaves(additional);
    }

    pub(crate) fn validate_artifact_admission(
        &mut self,
        snapshot: &QuerySnapshot,
    ) -> Result<(), ArtifactError> {
        self.artifacts
            .validate_admission(snapshot)
            .map_err(|error| self.artifacts.quarantine(error))
    }

    pub(crate) fn latch_encoding_error(&mut self, error: C::Error) {
        if self.unknown.is_some() || self.certificate_pending.is_some() {
            return;
        }
        let reason = self.abort_consumption(error);
        if let SolveUnknown::Certificate(failure) = reason {
            self.certificate_pending = Some(failure);
        }
        self.unknown = Some(reason);
    }

    pub(crate) fn admit_artifact(
        &mut self,
        snapshot: &QuerySnapshot,
        metadata: ArtifactMeta,
    ) -> Result<ArtifactId, ArtifactError> {
        if self.retained.is_some() {
            if let Err(error) = self.check_guarded_metadata(snapshot, &metadata) {
                return Err(self.artifacts.quarantine(error));
            }
        } else if !metadata.guards().is_empty() {
            return Err(self
                .artifacts
                .quarantine(ArtifactError::InvalidPhysicalGuard));
        }
        if C::DEFERS_ARTIFACT_JOINS {
            self.artifacts.admit_listed(metadata, snapshot)
        } else {
            self.artifacts.admit(metadata, snapshot)
        }
    }

    pub(crate) fn set_artifact_context(
        &mut self,
        local: ArtifactId,
        assumption: ArtifactId,
    ) -> Result<(), ArtifactError> {
        self.local_artifact = self.artifacts.require_local_context(local)?;
        self.assumption_artifact = self.artifacts.require(assumption)?;
        if C::CAPTURE_ROOTS {
            self.certificate.record_local_context(local);
        }
        Ok(())
    }

    pub(crate) fn artifact_metadata(&self, id: ArtifactId) -> Result<ArtifactMeta, ArtifactError> {
        self.artifacts.metadata(id)
    }

    pub(crate) fn artifact_discipline(
        &self,
        id: ArtifactId,
    ) -> Result<super::artifact::PassDiscipline, ArtifactError> {
        self.artifacts.discipline(id)
    }

    pub(crate) fn validate_artifacts(
        &mut self,
        snapshot: &QuerySnapshot,
    ) -> Result<(), ArtifactError> {
        if let Err(error) = self.validate_retained_guards() {
            return Err(self.artifacts.quarantine(error));
        }
        if C::DEFERS_ARTIFACT_JOINS {
            self.conclude_ledger()?;
        }
        if let Err(error) = self.artifacts.validate_for(snapshot) {
            self.artifacts.quarantine(error);
            return Err(error);
        }
        for unit in &self.units {
            self.check_lit(unit.lit);
            debug_assert!(matches!(
                unit.kind,
                clause::Kind::Original | clause::Kind::Learnt
            ));
            if !self.artifacts.contains(unit.artifact) {
                let error = ArtifactError::UnknownArtifactId(unit.artifact.raw());
                self.artifacts.quarantine(error);
                return Err(error);
            }
        }
        Ok(())
    }

    pub(crate) fn detach_artifact_storage(&mut self) -> Result<(), ArtifactError> {
        if C::CHECK_TRANSIENT || C::DEFERS_ARTIFACT_JOINS || self.extensions.is_some() {
            return Err(ArtifactError::InvalidRetainedContext);
        }
        self.artifacts.detach()
    }

    #[cfg(test)]
    pub(crate) fn artifact_join_shape(&self) -> crate::engine::artifact::JoinShape {
        self.artifacts.join_shape()
    }

    #[cfg(test)]
    pub(crate) fn export_checked_artifacts(
        &mut self,
        snapshot: &QuerySnapshot,
        roots: impl IntoIterator<Item = ArtifactId>,
    ) -> Result<ArtifactExport, ArtifactError> {
        let result = (|| {
            if self.extensions.is_some() {
                return Err(ArtifactError::InvalidRetainedContext);
            }
            self.validate_retained_guards()?;
            let mut active: Vec<_> = roots.into_iter().collect();
            let census = self
                .live_consumer_census(self.trail.len(), &mut || Ok(()))
                .map_err(|error| match error {
                    ArtifactInspectionError::Artifact(error) => error,
                    ArtifactInspectionError::Stopped(_) => unreachable!(),
                })?;
            active.extend(census.roots);
            self.artifacts.export(snapshot, active)
        })();
        result.map_err(|error| self.artifacts.quarantine(error))
    }

    pub(crate) fn export_checked_artifacts_controlled(
        &mut self,
        snapshot: &QuerySnapshot,
        roots: impl IntoIterator<Item = ArtifactId>,
        control: &crate::check_control::CheckControl,
    ) -> Result<ArtifactExport, ArtifactInspectionError> {
        let result = (|| {
            control.poll()?;
            if self.extensions.is_some() {
                return Err(ArtifactError::InvalidRetainedContext.into());
            }
            self.validate_retained_guards_controlled::<false, ArtifactInspectionError, _>(
                &mut || control.poll().map_err(ArtifactInspectionError::from),
                None,
            )?;
            let mut active = Vec::new();
            for root in roots {
                control.poll()?;
                active.push(root);
            }
            let census = self.live_consumer_census(self.trail.len(), &mut || control.poll())?;
            active.extend(census.roots);
            self.artifacts
                .export_controlled(snapshot, active, &mut || control.poll())
        })();
        result.map_err(|error| match error {
            ArtifactInspectionError::Artifact(error) => self.artifacts.quarantine(error).into(),
            stopped => stopped,
        })
    }

    pub(crate) fn into_certificate_and_disposal(
        mut self,
        replacement_theory: T,
    ) -> (certificate::RebuildCertificate<C>, impl Send + 'static)
    where
        T: Send + 'static,
    {
        self.proof_clauses.retire();
        let disposal = (
            std::mem::replace(&mut self.theory, replacement_theory),
            std::mem::take(&mut self.arena),
            std::mem::replace(&mut self.artifacts, ArtifactRegistry::with_capacity(0)),
            self.retained.take(),
            std::mem::take(&mut self.watches),
            std::mem::take(&mut self.bins),
            std::mem::take(&mut self.requests),
            self.extensions.take(),
            self.walk_workspace.take(),
        );
        {
            (
                certificate::RebuildCertificate {
                    consumer: self.certificate,
                    proof_clauses: self.proof_clauses,
                },
                disposal,
            )
        }
    }

    pub(crate) fn take_checked_artifacts(
        &mut self,
        snapshot: &QuerySnapshot,
    ) -> Result<ArtifactExport, ArtifactError> {
        self.validate_artifacts(snapshot)?;
        std::mem::take(&mut self.artifacts).into_answer(snapshot)
    }

    pub(crate) fn into_checked_artifacts(
        mut self,
        snapshot: &QuerySnapshot,
    ) -> (Result<CheckedArtifactLedger, ArtifactError>, C) {
        let artifacts = self
            .take_checked_artifacts(snapshot)
            .map(|export| export.ledger);
        self.park_check_remains(snapshot);
        (artifacts, self.certificate)
    }

    /// Parks this check's allocation-many remains, the binary watch lists included, in the session's
    /// IR arena; the next check or the arena's drop frees them, and the binary's exit never does.
    /// A bit-vector logic's capture has no IR arena, so its remains are freed with the solver.
    pub(crate) fn park_check_remains(&mut self, snapshot: &QuerySnapshot) {
        let Some(arena) = snapshot.ir_arena() else {
            assert!(
                snapshot.config().logic.is_bit_vector(),
                "engine query has an IR arena"
            );
            return;
        };
        let remains = (
            std::mem::replace(&mut self.artifacts, ArtifactRegistry::with_capacity(0)),
            self.retained.take(),
            std::mem::take(&mut self.watches),
            std::mem::take(&mut self.bins),
            std::mem::take(&mut self.requests),
            self.walk_workspace.take(),
        );
        arena
            .write()
            .expect("IR arena lock poisoned")
            .park_check_remains(remains);
    }

    /// Whether the given parked remains hold exactly the six engine fields (including the binary watch
    /// lists), pinning that the binary lists are parked with the small fields and nothing else is.
    #[cfg(test)]
    pub(crate) fn park_holds_small_fields_only(remains: &dyn std::any::Any) -> bool {
        type ParkedFields = (
            ArtifactRegistry,
            Option<Box<retained::RetainedContext>>,
            Vec<Vec<Watcher>>,
            Vec<BinaryEdges>,
            TheoryRequests,
            Option<Box<walk::Workspace>>,
        );
        type ParkedFieldsWithoutBins = (
            ArtifactRegistry,
            Option<Box<retained::RetainedContext>>,
            Vec<Vec<Watcher>>,
            TheoryRequests,
            Option<Box<walk::Workspace>>,
        );
        remains.downcast_ref::<ParkedFields>().is_some()
            && remains.downcast_ref::<ParkedFieldsWithoutBins>().is_none()
    }

    /// Adds a clause outside search. Returns false once the formula is unsatisfiable at level 0.
    pub fn add_clause(&mut self, lits: &[Lit]) -> bool {
        self.add_clause_with_artifact(lits, ArtifactId::LOCAL)
            .expect("the public SAT wrapper uses the intrinsic local artifact")
    }

    /// Internal clause-admission boundary. `artifact` must name metadata admitted to this solver.
    pub(crate) fn add_clause_with_artifact(
        &mut self,
        lits: &[Lit],
        artifact: ArtifactId,
    ) -> Result<bool, ArtifactError> {
        #[cfg(test)]
        observe::replay_mutation(false);
        self.artifacts.require(artifact)?;
        if C::ProofClauses::ENABLED && C::CHECK_TRANSIENT && self.certificate_pending.is_some() {
            return Ok(self.ok);
        }
        self.backtrack(0);
        if !self.ok {
            return Ok(false);
        }
        let mut clause = std::mem::take(&mut self.clause_buf);
        clause.clear();
        clause.extend_from_slice(lits);
        let original = if C::ProofClauses::ENABLED && C::CHECK_TRANSIENT {
            let id = self
                .proof_clauses
                .insert(|| (lits.to_vec(), clause::Kind::Original, artifact));
            bind_clause(&self.certificate, &mut self.proof_clauses, id, || {
                lits.to_vec()
            });
            id
        } else {
            Default::default()
        };
        let mut proof = Default::default();
        if let Some(artifact) = if !(C::ProofClauses::ENABLED && C::CHECK_TRANSIENT) {
            self.normalize_root(&mut clause, artifact)?
        } else {
            let normalized = self.normalize_root(&mut clause, artifact);
            if let Ok(Some(_)) = &normalized {
                if self.certificate.wants_rup() && clause != lits {
                    if let Err(error) =
                        self.check_rup(&clause, TransientSite::LearnedClause, |_| lits.to_vec())
                    {
                        self.unknown = Some(self.abort_consumption(error));
                        self.certificate_pending = match self.unknown {
                            Some(SolveUnknown::Certificate(error)) => Some(error),
                            _ => None,
                        };
                        self.clause_buf = clause;
                        return Ok(true);
                    }
                }
            }
            proof = match &normalized {
                Ok(Some(artifact)) => self
                    .proof_clauses
                    .normalize(original, || (clause.clone(), *artifact)),
                Ok(None) | Err(_) => {
                    self.proof_clauses.delete(original);
                    Default::default()
                }
            };
            bind_clause(&self.certificate, &mut self.proof_clauses, proof, || {
                clause.clone()
            });
            normalized?
        } {
            match clause.len() {
                0 => {
                    if let Err(error) =
                        self.check_rup(&[], TransientSite::TerminalConflict, |_| clause.clone())
                    {
                        self.unknown = Some(self.abort_consumption(error));
                        self.certificate_pending = match self.unknown {
                            Some(SolveUnknown::Certificate(error)) => Some(error),
                            _ => None,
                        };
                    } else {
                        self.ok = false;
                    }
                }
                1 => {
                    self.record_unit(clause[0], clause::Kind::Original, artifact, proof);
                    self.assign(clause[0], Reason::unit(artifact));
                    if !(C::ProofClauses::ENABLED && C::CHECK_TRANSIENT) {
                        self.ok = self.propagate_to_unit_reasons().is_none();
                    } else if let Some(conflict) = self.propagate_by_placement() {
                        if let Err(error) =
                            self.check_conflict(conflict, TransientSite::TerminalConflict)
                        {
                            self.unknown = Some(self.abort_consumption(error));
                            self.certificate_pending = match self.unknown {
                                Some(SolveUnknown::Certificate(error)) => Some(error),
                                _ => None,
                            };
                        } else {
                            self.ok = false;
                        }
                    }
                }
                2 => self.add_binary_with_proof(clause[0], clause[1], artifact, proof),
                _ => {
                    self.store_clause(&clause, clause::Kind::Original, 0, artifact, proof);
                }
            }
        }
        self.clause_buf = clause;
        self.artifacts.require(artifact)?;
        Ok(self.ok)
    }

    /// Solves under `assumptions`; a stop or incomplete final check returns `Unknown`.
    /// After `Sat` the satisfying assignment, and the theory state built from it, stay in place
    /// until the next `add_clause` or `solve`.
    pub fn solve(&mut self, assumptions: &[Lit], stop: &mut dyn FnMut() -> bool) -> SolveResult {
        self.backtrack(0);
        if C::CAPTURE_ROOTS {
            self.certificate.clear_transient_pending();
        }
        if T::HAS_EXTENSIONS {
            if let Some(extension) = self.extensions.as_mut() {
                extension.begin_solve(assumptions);
            }
        }
        self.model.clear();
        self.failed.clear();
        if C::ProofClauses::ENABLED && C::CHECK_TRANSIENT && self.certificate_pending.is_some() {
            return SolveResult::Unknown;
        }
        self.unknown = None;
        self.theory_phase_hint = None;
        self.theory_decision_hint = None;
        if let Some(error) = self.artifacts.failure() {
            #[cfg(test)]
            self.artifacts.assert_pairwise_agreement();
            self.unknown = Some(SolveUnknown::Artifact(error));
            return SolveResult::Unknown;
        }
        if !self.ok {
            if let Err(error) = self.check_rup(&[], TransientSite::TerminalConflict, |_| vec![]) {
                self.unknown = Some(self.abort_consumption(error));
                return SolveResult::Unknown;
            }
            if let SearchResult::Unknown(reason) = self.conclude_artifacts(SearchResult::Unsat) {
                self.unknown = Some(reason);
                return SolveResult::Unknown;
            }
            return SolveResult::Unsat;
        }
        for &a in assumptions {
            self.check_lit(a);
            if self.retained.is_some() {
                self.freeze_var(a.var());
            }
        }
        self.assumptions.clear();
        self.assumptions.extend_from_slice(assumptions);
        // An assumption that already holds opens a decision level without assigning a variable
        // (a dummy level), so the deepest level can exceed the variable count by up to the
        // assumption count. `level_stamp` is indexed by decision level, so it must cover every
        // reachable level, not just one slot per variable.
        let reachable_levels = self.levels.len() + self.assumptions.len() + 1;
        if self.level_stamp.len() < reachable_levels {
            self.level_stamp.resize(reachable_levels, 0);
        }
        self.next_poll_conflicts = self.stats.conflicts + POLL_CONFLICTS;
        self.next_poll_propagations = self.stats.propagations + POLL_PROPAGATIONS;
        let search_result = if T::HAS_EXTENSIONS && self.extensions.is_some() {
            extension::SearchCleanup::new(self).search(stop)
        } else {
            self.search(stop)
        };
        let search_result = self.conclude_artifacts(search_result);
        let result = match search_result {
            SearchResult::Sat => SolveResult::Sat,
            SearchResult::Unsat => SolveResult::Unsat,
            SearchResult::Unknown(reason) => {
                self.unknown = Some(reason);
                if C::ProofClauses::ENABLED
                    && C::CHECK_TRANSIENT
                    && matches!(reason, SolveUnknown::Certificate(_))
                {
                    self.seen.fill(0);
                    self.analyzed.clear();
                    self.minimized.clear();
                    self.learnt.clear();
                    self.certificate_pending = None;
                    self.theory_head = 0;
                    self.qhead = 0;
                }
                SolveResult::Unknown
            }
        };
        match result {
            SolveResult::Sat => self.model.extend_from_slice(&self.values),
            SolveResult::Unsat | SolveResult::Unknown => self.backtrack(0),
        }
        if C::CAPTURE_ROOTS {
            self.certificate.promote_transient();
        }
        result
    }

    /// A `Sat` or `Unsat` conclusion of a solver that defers artifact joins stands only if its ledger passes the
    /// deferred checks.
    #[inline]
    fn conclude_artifacts(
        &mut self,
        result: SearchResult<T::IncompleteReason, C::Failure>,
    ) -> SearchResult<T::IncompleteReason, C::Failure> {
        if !C::DEFERS_ARTIFACT_JOINS {
            return result;
        }
        match result {
            SearchResult::Sat | SearchResult::Unsat => match self.conclude_ledger() {
                Ok(()) => result,
                Err(error) => SearchResult::Unknown(SolveUnknown::Artifact(error)),
            },
            unknown => {
                #[cfg(test)]
                self.assert_ledger_agreement();
                unknown
            }
        }
    }

    /// The deferred checks of the ledger. An accumulation left open would hand its antecedents to the next
    /// one, so it fails them too.
    fn conclude_ledger(&mut self) -> Result<(), ArtifactError> {
        let concluded = if self.noted.is_empty() {
            self.artifacts.conclude()
        } else {
            Err(self.artifacts.quarantine(ArtifactError::SuspectLedger))
        };
        #[cfg(test)]
        self.assert_ledger_agreement();
        concluded
    }

    /// Panics unless the ledger of a solver that defers joins agrees with pair composition and, while the
    /// ledger is healthy, no accumulation is open.
    #[cfg(test)]
    fn assert_ledger_agreement(&self) {
        assert!(
            self.noted.is_empty() || self.artifacts.failure().is_some(),
            "antecedent lists differ from pair composition: an accumulation is open at a solve exit"
        );
        self.artifacts.assert_pairwise_agreement();
    }

    /// [`Self::propagate`], then unit reasons for what it propagated at the root: a solver that defers artifact
    /// joins propagates there without composing them.
    #[inline(always)]
    fn propagate_to_unit_reasons(&mut self) -> Option<Conflict> {
        if !C::DEFERS_ARTIFACT_JOINS {
            return self.propagate_by_placement();
        }
        let assigned = self.trail.len();
        let conflict = self.propagate_by_placement();
        if self.trail.len() != assigned && self.decision_level() == 0 {
            self.unite_root_reasons(assigned);
        }
        conflict
    }

    /// The literal's value in the model of the last `Sat` answer.
    pub fn model_value(&self, lit: Lit) -> LBool {
        self.model.get(lit.index()).copied().unwrap_or(LBool::Undef)
    }

    /// After `Unsat` under assumptions: assumptions that are jointly inconsistent.
    pub fn failed_assumptions(&self) -> &[Lit] {
        &self.failed
    }

    pub(crate) fn unknown_reason(&self) -> Option<SolveUnknown<T::IncompleteReason, C::Failure>> {
        self.unknown
    }

    pub fn theory(&self) -> &T {
        &self.theory
    }

    pub fn theory_mut(&mut self) -> &mut T {
        &mut self.theory
    }

    pub fn stats(&self) -> &SolverStats {
        &self.stats
    }

    fn search(
        &mut self,
        stop: &mut dyn FnMut() -> bool,
    ) -> SearchResult<T::IncompleteReason, C::Failure> {
        loop {
            let conflict = self.propagate_to_unit_reasons();
            if C::ProofClauses::ENABLED && C::CHECK_TRANSIENT {
                if let Some(error) = self.certificate_pending {
                    return SearchResult::Unknown(SolveUnknown::Certificate(error));
                }
            }
            if let Some(error) = self.artifacts.failure() {
                return SearchResult::Unknown(SolveUnknown::Artifact(error));
            }
            if let Some(conflict) = conflict {
                let level = self.decision_level();
                match self.on_conflict(conflict, level) {
                    Ok(true) => {}
                    Ok(false) => return SearchResult::Unsat,
                    Err(error) => return SearchResult::Unknown(self.abort_consumption(error)),
                }
                continue;
            }
            if self.theory_pending() {
                match self.theory_assert() {
                    Step::Unsat => return SearchResult::Unsat,
                    Step::Certificate(error) => {
                        return SearchResult::Unknown(SolveUnknown::Certificate(error))
                    }
                    Step::Artifact => {
                        if T::HAS_EXTENSIONS
                            && self
                                .extensions
                                .as_ref()
                                .is_some_and(|extension| extension.rejected.is_some())
                        {
                            return SearchResult::Unknown(SolveUnknown::NoProgress);
                        }
                        let error = self
                            .artifacts
                            .failure()
                            .unwrap_or(ArtifactError::SuspectLedger);
                        return SearchResult::Unknown(SolveUnknown::Artifact(error));
                    }
                    Step::Progress => continue,
                    Step::Idle => {}
                }
            }
            if self.stats.conflicts >= self.next_poll_conflicts
                || self.stats.propagations >= self.next_poll_propagations
            {
                self.next_poll_conflicts = self.stats.conflicts + POLL_CONFLICTS;
                self.next_poll_propagations = self.stats.propagations + POLL_PROPAGATIONS;
                if stop() {
                    return SearchResult::Unknown(SolveUnknown::Stopped);
                }
            }
            if self.restart_due() {
                self.restart();
                continue;
            }
            if self.stats.conflicts >= self.next_reduce {
                self.reduce();
            }
            if self.mode_switch_due() {
                self.switch_mode();
                continue;
            }
            if self.stable && self.stats.conflicts >= self.next_rephase && !self.rephase(stop) {
                return SearchResult::Unknown(SolveUnknown::Stopped);
            }
            match self.decide() {
                Decision::Assigned => {}
                Decision::Rejected(error) => {
                    return SearchResult::Unknown(self.abort_consumption(error))
                }
                Decision::AssumptionFailed => {
                    if let Err(error) = self.check_failed_conflict() {
                        return SearchResult::Unknown(self.abort_consumption(error));
                    }
                    if C::CAPTURE_ROOTS {
                        let source = self.reasons[self.failed[0].var().index()].artifact();
                        let raw = self.failed.iter().map(|lit| !*lit).collect();
                        self.record_search_terminal(source, raw, true);
                    }
                    if let Some(error) = self.artifacts.failure() {
                        return SearchResult::Unknown(SolveUnknown::Artifact(error));
                    }
                    return SearchResult::Unsat;
                }
                Decision::Complete => {
                    let step = self.final_check();
                    if C::ProofClauses::ENABLED && C::CHECK_TRANSIENT {
                        if let FinalStep::Certificate(error) = step {
                            if error.into().is_rejected() {
                                return SearchResult::Unknown(SolveUnknown::Certificate(error));
                            }
                        }
                    }
                    if stop() {
                        return SearchResult::Unknown(SolveUnknown::Stopped);
                    }
                    match step {
                        FinalStep::Done => return SearchResult::Sat,
                        FinalStep::Progress => {}
                        FinalStep::Unsat => return SearchResult::Unsat,
                        FinalStep::Certificate(error) => {
                            return SearchResult::Unknown(SolveUnknown::Certificate(error))
                        }
                        FinalStep::Incomplete(reason) => {
                            return SearchResult::Unknown(SolveUnknown::Incomplete(reason));
                        }
                        FinalStep::NoProgress => {
                            return SearchResult::Unknown(SolveUnknown::NoProgress);
                        }
                        FinalStep::Artifact => {
                            if T::HAS_EXTENSIONS
                                && self
                                    .extensions
                                    .as_ref()
                                    .is_some_and(|extension| extension.rejected.is_some())
                            {
                                return SearchResult::Unknown(SolveUnknown::NoProgress);
                            }
                            let error = self
                                .artifacts
                                .failure()
                                .unwrap_or(ArtifactError::SuspectLedger);
                            return SearchResult::Unknown(SolveUnknown::Artifact(error));
                        }
                    }
                }
            }
        }
    }

    fn record_search_terminal(
        &mut self,
        source: ArtifactId,
        raw: Box<[Lit]>,
        failed_assumption: bool,
    ) {
        if let Some(issuer) = self
            .retained
            .as_deref()
            .and_then(retained::RetainedContext::consuming_issuer::<C>)
        {
            self.certificate
                .record_search_terminal(certificate::SearchTerminal {
                    issuer,
                    source,
                    raw,
                    failed_assumption,
                    assumptions: self.assumptions.clone().into(),
                });
        }
    }

    /// Learns from a conflict whose literals are all false and whose highest level is `level`.
    /// Returns false when the formula is unsatisfiable.
    fn on_conflict(&mut self, conflict: Conflict, level: u32) -> Result<bool, C::Error> {
        self.stats.conflicts += 1;
        let decisions = self.stats.decisions - self.conflict_decisions;
        self.conflict_decisions = self.stats.decisions;
        self.decision_rate.update(decisions as f64);
        if level == 0 {
            if search_trace::recording() {
                search_trace::conflict(
                    0,
                    &[],
                    self.stats.propagations,
                    self.stats.theory_propagations,
                );
            }
            self.check_conflict(conflict, TransientSite::TerminalConflict)?;
            if C::CAPTURE_ROOTS {
                let source = match conflict {
                    Conflict::Clause(c, _) => self.arena.artifact(c),
                    Conflict::Binary(_, _, artifact) | Conflict::Lits(artifact) => artifact,
                };
                self.record_search_terminal(source, self.conflict_clause(conflict).into(), false);
            }
            self.ok = false;
            return Ok(false);
        }
        let prefix = self.trail_lim[level as usize - 1];
        self.phases.update(&self.trail[..prefix], self.stable);
        self.backtrack(level);
        let (jump, glue, artifact) = self.analyze(conflict)?;
        if C::ProofClauses::ENABLED && C::CHECK_TRANSIENT && self.certificate.wants_rup() {
            let learnt = self.learnt.clone();
            self.check_rup(&learnt, TransientSite::LearnedClause, |solver| {
                solver.conflict_clause(conflict)
            })?;
        } else {
            check_transient(
                &mut self.certificate,
                TransientSite::LearnedClause,
                self.learnt.iter().copied(),
                || TransientPayload::TrustedLearnedClause,
            )?;
        }
        if search_trace::recording() {
            search_trace::conflict(
                jump,
                &self.learnt,
                self.stats.propagations,
                self.stats.theory_propagations,
            );
        }
        self.backtrack(jump);
        self.assert_learnt(glue, artifact);
        if C::CAPTURE_ROOTS {
            self.link_learnt_clause(artifact)?;
        }
        if !self.stable {
            self.fast_glue.update(f64::from(glue));
            self.slow_glue.update(f64::from(glue));
        }
        Ok(true)
    }

    fn assert_learnt(&mut self, glue: u32, artifact: ArtifactId) {
        #[cfg(test)]
        observe::record(|| observe::Event::Learned(artifact, self.learnt.clone()));
        self.stats.learned_clauses += 1;
        let first = self.learnt[0];
        if self.learnt.len() == 1 {
            self.record_unit(first, clause::Kind::Learnt, artifact, Default::default());
            self.assign(first, Reason::unit(artifact));
            return;
        }
        let learnt = std::mem::take(&mut self.learnt);
        let stored = self.add_learnt_clause(&learnt, glue, artifact);
        self.learnt = learnt;
        self.assign(first, stored.reason());
    }

    #[inline]
    fn record_unit(
        &mut self,
        lit: Lit,
        kind: clause::Kind,
        artifact: ArtifactId,
        proof: <C::ProofClauses as ClauseIds>::Id,
    ) {
        if C::CAPTURE_ROOTS {
            self.certificate.record_storage_mutation();
        }
        if C::ProofClauses::ENABLED && C::CHECK_TRANSIENT {
            let id = self
                .proof_clauses
                .ensure(proof, || (vec![lit], kind, artifact));
            self.proof_clauses.unit(lit, id);
            bind_clause(&self.certificate, &mut self.proof_clauses, id, || vec![lit]);
        }
        if !artifact.is_local() || matches!(kind, clause::Kind::Learnt) {
            self.record_retained_root(lit, artifact, &[lit]);
        }
        if !artifact.is_local() {
            self.units.push(UnitClause {
                lit,
                kind,
                artifact,
            });
        }
    }

    /// Stores a redundant clause of at least two literals, watched on its first two.
    fn add_learnt_clause(&mut self, clause: &[Lit], glue: u32, artifact: ArtifactId) -> Conflict {
        #[cfg(test)]
        observe::replay_mutation(false);
        self.store_clause(
            clause,
            clause::Kind::Learnt,
            glue,
            artifact,
            Default::default(),
        )
    }

    fn store_clause(
        &mut self,
        clause: &[Lit],
        kind: clause::Kind,
        glue: u32,
        artifact: ArtifactId,
        proof: <C::ProofClauses as ClauseIds>::Id,
    ) -> Conflict {
        if let [a, b] = *clause {
            let proof = if C::ProofClauses::ENABLED && C::CHECK_TRANSIENT {
                self.proof_clauses
                    .ensure(proof, || (clause.to_vec(), kind, artifact))
            } else {
                Default::default()
            };
            self.add_binary_with_proof(a, b, artifact, proof);
            let reason_artifact = if C::CAPTURE_ROOTS && self.certificate.has_replayed_clauses() {
                self.storage_artifact(artifact)
            } else {
                artifact
            };
            return Conflict::Binary(a, b, reason_artifact);
        }
        let stored_artifact = self.storage_artifact(artifact);
        if C::CAPTURE_ROOTS {
            self.certificate.record_storage_mutation();
        }
        let c = self.arena.alloc(clause, kind, glue, stored_artifact);
        if C::ProofClauses::ENABLED && C::CHECK_TRANSIENT {
            let id = self
                .proof_clauses
                .ensure(proof, || (clause.to_vec(), kind, artifact));
            self.proof_clauses.store(c, id);
            bind_clause(&self.certificate, &mut self.proof_clauses, id, || {
                clause.to_vec()
            });
        }
        if kind == clause::Kind::Learnt {
            self.arena.set_used(c, clause::MAX_USED);
        }
        self.watch_clause(c);
        if kind == clause::Kind::Original {
            self.originals.push(c);
        } else {
            self.learnts.push(c);
        }
        Conflict::Clause(c, self.arena.artifact(c))
    }

    #[inline]
    fn decision_level(&self) -> u32 {
        self.trail_lim.len() as u32
    }

    #[inline]
    fn value(&self, lit: Lit) -> LBool {
        self.values[lit.index()]
    }

    #[inline]
    fn level(&self, lit: Lit) -> u32 {
        self.levels[lit.var().index()]
    }

    fn new_level(&mut self) {
        self.trail_lim.push(self.trail.len());
        self.theory.push_level();
    }

    /// Assigns `lit` true at the current decision level.
    #[inline]
    fn assign(&mut self, lit: Lit, reason: Reason) {
        if C::CAPTURE_ROOTS {
            self.certificate.record_storage_mutation();
        }
        let level = self.decision_level();
        let reason = if matches!(reason.kind(), ReasonKind::Decision)
            && level > 0
            && self
                .assumptions
                .get(level as usize - 1)
                .is_some_and(|&assumption| assumption == lit)
        {
            Reason::decision(
                if self
                    .retained
                    .as_ref()
                    .is_some_and(|context| context.assumptions.contains(&lit))
                {
                    self.local_artifact
                } else {
                    self.assumption_artifact
                },
            )
        } else {
            reason
        };
        let reason = if level == 0 {
            match self.root_unit_reason(lit, reason) {
                Ok(unit) => unit,
                Err(error) => {
                    self.latch_encoding_error(error);
                    return;
                }
            }
        } else {
            reason
        };
        if C::ProofClauses::ENABLED && C::CHECK_TRANSIENT && level == 0 {
            self.bind_root_unit(lit, reason);
        }
        propagate::assign(
            &mut self.values,
            &mut self.levels,
            &mut self.reasons,
            &mut self.trail,
            lit,
            level,
            reason,
        );
    }

    fn backtrack(&mut self, level: u32) {
        let current = self.decision_level();
        if current <= level {
            return;
        }
        let start = self.trail_lim[level as usize];
        if C::CAPTURE_ROOTS {
            self.certificate.record_storage_mutation();
        }
        if C::ProofClauses::ENABLED && C::CHECK_TRANSIENT {
            self.proof_clauses.backtrack(&self.trail[start..]);
        }
        for i in (start..self.trail.len()).rev() {
            let lit = self.trail[i];
            let v = lit.var().index();
            self.values[lit.index()] = LBool::Undef;
            self.values[(!lit).index()] = LBool::Undef;
            self.phases.saved[v] = !lit.is_negated();
            if self.use_scores() {
                self.scores.insert(v as u32);
            } else {
                self.vmtf.on_unassign(v as u32);
            }
        }
        self.trail.truncate(start);
        self.trail_lim.truncate(level as usize);
        self.qhead = start;
        self.theory_head = self.theory_head.min(start);
        if T::HAS_EXTENSIONS {
            if let Some(extension) = self.extensions.as_mut() {
                extension.backtrack(level);
            }
        }
        self.theory.pop_levels(current - level);
    }

    fn bind_root_unit(&mut self, lit: Lit, reason: Reason) {
        let id = self.proof_clauses.root(|| (lit, reason.artifact()));
        bind_clause(&self.certificate, &mut self.proof_clauses, id, || vec![lit]);
    }

    fn save_root_source(
        source: &mut <C::ProofClauses as ClauseIds>::Source,
        lit: Lit,
        antecedents: &[Lit],
    ) {
        C::ProofClauses::save_source(source, || {
            std::iter::once(lit)
                .chain(antecedents.iter().map(|&other| !other))
                .collect::<Vec<_>>()
        });
    }

    fn bind_root_theory_clause(&mut self, lit: Lit, reason: Reason, antecedents: &[Lit]) {
        let proof = self.proof_clauses.insert(|| {
            (
                std::iter::once(lit)
                    .chain(antecedents.iter().map(|&other| !other))
                    .collect(),
                clause::Kind::Explanation,
                reason.artifact(),
            )
        });
        bind_clause(&self.certificate, &mut self.proof_clauses, proof, || {
            std::iter::once(lit)
                .chain(antecedents.iter().map(|&other| !other))
                .collect()
        });
    }

    fn check_root_rup(
        &mut self,
        lit: Lit,
        reason: Reason,
        theory_source: <C::ProofClauses as ClauseIds>::Source,
    ) -> Result<(), C::Error> {
        let source = match reason.kind() {
            ReasonKind::Clause(cref) => self.arena.lits(cref).to_vec(),
            ReasonKind::Binary(other) => vec![lit, other],
            ReasonKind::Theory => C::ProofClauses::take_source(theory_source),
            ReasonKind::Decision => vec![lit],
            ReasonKind::Unit => unreachable!("unit returned above"),
        };
        self.check_rup(&[lit], TransientSite::RootExplanation, |_| source)
    }

    /// Gives the root literals propagated from trail position `assigned` on unit reasons that carry their
    /// antecedents' artifacts.
    #[inline(never)]
    fn unite_root_reasons(&mut self, assigned: usize) {
        if C::CAPTURE_ROOTS && assigned < self.trail.len() {
            self.certificate.record_storage_mutation();
        }
        for index in assigned..self.trail.len() {
            let lit = self.trail[index];
            let reason = self.reasons[lit.var().index()];
            let reasons = &self.reasons;
            let antecedent = |other: Lit| reasons[other.var().index()].artifact();
            let joined = match reason.kind() {
                ReasonKind::Binary(other) => self.artifacts.join(
                    reason.artifact(),
                    std::iter::once(antecedent(other)),
                    self.local_artifact,
                ),
                ReasonKind::Clause(c) => self.artifacts.join(
                    reason.artifact(),
                    self.arena
                        .lits(c)
                        .iter()
                        .filter(|&&other| other != lit)
                        .map(|&other| antecedent(other)),
                    self.local_artifact,
                ),
                ReasonKind::Unit | ReasonKind::Decision | ReasonKind::Theory => {
                    unreachable!("Boolean propagation assigns clause reasons")
                }
            };
            match joined {
                Ok(artifact) => self.reasons[lit.var().index()] = Reason::unit(artifact),
                Err(_) => return,
            }
        }
    }

    #[cfg(debug_assertions)]
    fn check_theory_reason_order(&self, target: Lit, antecedents: &[Lit]) {
        let position = self
            .trail
            .iter()
            .position(|&lit| lit == target)
            .unwrap_or(self.trail.len());
        for &antecedent in antecedents {
            assert!(
                self.trail[..position].contains(&antecedent),
                "theory antecedent must precede its target"
            );
        }
    }

    fn root_unit_reason(&mut self, lit: Lit, reason: Reason) -> Result<Reason, C::Error> {
        let seed = reason.artifact();
        let mut artifact = self.open_accumulation(seed);
        let mut theory_source = <C::ProofClauses as ClauseIds>::Source::default();
        match reason.kind() {
            ReasonKind::Unit => {
                self.discard_accumulation(artifact);
                return Ok(reason);
            }
            ReasonKind::Decision => {}
            ReasonKind::Binary(other) => {
                self.record_artifact(&mut artifact, self.reasons[other.var().index()].artifact())?;
            }
            ReasonKind::Clause(c) => {
                for k in 0..self.arena.size(c) {
                    let other = self.arena.lits(c)[k];
                    if other != lit {
                        debug_assert!(self.value(other).is_false() && self.level(other) == 0);
                        self.record_artifact(
                            &mut artifact,
                            self.reasons[other.var().index()].artifact(),
                        )?;
                    }
                }
            }
            ReasonKind::Theory => {
                self.stats.explanations += 1;
                let mut antecedents = std::mem::take(&mut self.explain_buf);
                antecedents.clear();
                self.theory.explain(lit, &mut antecedents);
                if let Err(error) = check_theory(
                    &mut self.certificate,
                    || {
                        self.retained
                            .as_deref()
                            .and_then(retained::RetainedContext::consuming_issuer::<C>)
                    },
                    &self.theory,
                    TransientSite::RootExplanation,
                    std::iter::once(lit).chain(antecedents.iter().map(|&other| !other)),
                ) {
                    self.explain_buf = antecedents;
                    return Err(error);
                }
                #[cfg(debug_assertions)]
                self.check_theory_reason_order(lit, &antecedents);
                if C::ProofClauses::ENABLED && C::CHECK_TRANSIENT && self.certificate.wants_rup() {
                    Self::save_root_source(&mut theory_source, lit, &antecedents);
                }
                if C::ProofClauses::ENABLED {
                    self.bind_root_theory_clause(lit, reason, &antecedents);
                }
                let result = antecedents.iter().try_for_each(|&other| {
                    self.check_lit(other);
                    debug_assert!(self.value(other).is_true() && self.level(other) == 0);
                    self.record_artifact(
                        &mut artifact,
                        self.reasons[other.var().index()].artifact(),
                    )
                });
                self.explain_buf = antecedents;
                result?;
            }
        }
        let artifact = self.close_accumulation(artifact, seed)?;
        if C::ProofClauses::ENABLED && C::CHECK_TRANSIENT && self.certificate.wants_rup() {
            self.check_root_rup(lit, reason, theory_source)?;
        }
        if self.retained.is_some() {
            match reason.kind() {
                ReasonKind::Binary(other) => {
                    #[cfg(any(test, feature = "certify", feature = "proofs"))]
                    self.record_retained_root_source(
                        lit,
                        artifact,
                        &[lit, other],
                        reason.artifact(),
                    );
                    #[cfg(not(any(test, feature = "certify", feature = "proofs")))]
                    self.record_retained_root(lit, artifact, &[lit, other]);
                }
                ReasonKind::Clause(cref) => {
                    let source = self.arena.lits(cref).to_vec();
                    #[cfg(any(test, feature = "certify", feature = "proofs"))]
                    self.record_retained_root_source(
                        lit,
                        artifact,
                        &source,
                        self.arena.artifact(cref),
                    );
                    #[cfg(not(any(test, feature = "certify", feature = "proofs")))]
                    self.record_retained_root(lit, artifact, &source);
                }
                _ => {}
            }
        }
        if C::CAPTURE_ROOTS && matches!(reason.kind(), ReasonKind::Theory) {
            self.link_root_theory_unit(lit, artifact)?;
        }
        Ok(Reason::unit(artifact))
    }

    #[inline(always)]
    fn add_binary_with_proof(
        &mut self,
        a: Lit,
        b: Lit,
        artifact: ArtifactId,
        proof: <C::ProofClauses as ClauseIds>::Id,
    ) {
        if C::ProofClauses::ENABLED && C::CHECK_TRANSIENT {
            let id = self
                .proof_clauses
                .ensure(proof, || (vec![a, b], clause::Kind::Learnt, artifact));
            bind_clause(&self.certificate, &mut self.proof_clauses, id, || {
                vec![a, b]
            });
            self.proof_clauses.binary(|| {
                (
                    a,
                    self.bins[a.index()].len(),
                    b,
                    self.bins[b.index()].len(),
                    id,
                )
            });
        }
        self.add_binary(a, b, artifact);
    }

    fn add_binary(&mut self, a: Lit, b: Lit, artifact: ArtifactId) {
        if C::CAPTURE_ROOTS {
            self.certificate.record_storage_mutation();
        }
        let artifact = self.storage_artifact(artifact);
        self.bins[a.index()].push(BinaryEdge { other: b, artifact });
        self.bins[b.index()].push(BinaryEdge { other: a, artifact });
    }

    #[inline]
    fn storage_artifact(&self, artifact: ArtifactId) -> ArtifactId {
        if artifact == self.local_artifact {
            ArtifactId::LOCAL
        } else {
            artifact
        }
    }

    /// Links a stored transient clause to the accepted submissions that introduced it.
    #[cold]
    #[inline(never)]
    fn capture_stored_transient(
        &mut self,
        clause: &[Lit],
        stored: ArtifactId,
    ) -> Result<(), C::Error> {
        #[cfg(test)]
        observe::replay_mutation(true);
        self.certificate
            .capture_transient_link(
                TransientStore::Clause(clause.into()),
                stored,
                &self.artifacts,
            )
            .map_err(Into::into)
    }

    /// Links the learned clause just asserted; a learned unit keeps its registry id.
    #[cold]
    #[inline(never)]
    fn link_learnt_clause(&mut self, artifact: ArtifactId) -> Result<(), C::Error> {
        let stored = if self.learnt.len() == 1 {
            artifact
        } else {
            self.storage_artifact(artifact)
        };
        let learnt = std::mem::take(&mut self.learnt);
        let result = self.capture_stored_transient(&learnt, stored);
        self.learnt = learnt;
        result
    }

    /// Links a root unit justified by a theory explanation. The explanation buffer still
    /// holds the unit's antecedents.
    #[cold]
    #[inline(never)]
    fn link_root_theory_unit(&mut self, lit: Lit, artifact: ArtifactId) -> Result<(), C::Error> {
        #[cfg(test)]
        observe::replay_mutation(true);
        let clause = std::iter::once(lit)
            .chain(self.explain_buf.iter().map(|&other| !other))
            .collect();
        self.certificate
            .capture_transient_link(
                TransientStore::RootUnit { clause, unit: lit },
                artifact,
                &self.artifacts,
            )
            .map_err(Into::into)
    }

    fn watch_clause(&mut self, c: CRef) {
        let lits = self.arena.lits(c);
        let (a, b) = (lits[0], lits[1]);
        self.watches[a.index()].push(Watcher {
            blocker: b,
            cref: c,
        });
        self.watches[b.index()].push(Watcher {
            blocker: a,
            cref: c,
        });
    }

    #[inline]
    fn check_lit(&self, lit: Lit) {
        assert!(
            lit.var().index() < self.levels.len(),
            "literal {lit:?} of an unknown variable"
        );
    }

    /// Sorts, dedups and simplifies `clause` against level-0 assignments. Returns false when the
    /// clause is a tautology or already satisfied at level 0.
    fn normalize_root(
        &mut self,
        clause: &mut Vec<Lit>,
        artifact: ArtifactId,
    ) -> Result<Option<ArtifactId>, ArtifactError> {
        let seed = artifact;
        let mut artifact = self.open_accumulation(seed);
        self.preserve_guards(clause, seed)?;
        let capture_source = if C::CAPTURE_ROOTS {
            Some((seed, clause.clone()))
        } else {
            None
        };
        let mut capture_reasons = Vec::new();
        #[cfg(test)]
        let original = (seed, clause.clone());
        for &lit in clause.iter() {
            self.check_lit(lit);
        }
        clause.sort_unstable();
        clause.dedup();
        let mut previous: Option<Lit> = None;
        let mut j = 0;
        for i in 0..clause.len() {
            let lit = clause[i];
            if previous == Some(!lit) {
                if let Some((source_artifact, source)) = capture_source {
                    self.certificate.capture_normalization(
                        certificate::RootNormalization {
                            source_artifact,
                            source: source.into_boxed_slice(),
                            output: Box::new([]),
                            outcome: certificate::RootNormalizationOutcome::Tautology,
                            reasons: capture_reasons.into_boxed_slice(),
                        },
                        &self.artifacts,
                    )?;
                }
                self.discard_accumulation(artifact);
                return Ok(None);
            }
            previous = Some(lit);
            let root = self.level(lit) == 0;
            match self.value(lit) {
                LBool::True if root => {
                    if let Some((source_artifact, source)) = capture_source {
                        capture_reasons.push((!lit, self.reasons[lit.var().index()].artifact()));
                        self.certificate.capture_normalization(
                            certificate::RootNormalization {
                                source_artifact,
                                source: source.into_boxed_slice(),
                                output: Box::new([]),
                                outcome: certificate::RootNormalizationOutcome::Satisfied(lit),
                                reasons: capture_reasons.into_boxed_slice(),
                            },
                            &self.artifacts,
                        )?;
                    }
                    self.discard_accumulation(artifact);
                    return Ok(None);
                }
                LBool::False
                    if root
                        && !(self.retained.is_some()
                            && self
                                .artifacts
                                .guards(self.composed_artifact(&artifact))?
                                .contains(&lit)) =>
                {
                    if C::CAPTURE_ROOTS {
                        capture_reasons.push((lit, self.reasons[lit.var().index()].artifact()));
                    }
                    self.record_artifact(
                        &mut artifact,
                        self.reasons[lit.var().index()].artifact(),
                    )?;
                }
                _ => {
                    clause[j] = lit;
                    j += 1;
                }
            }
        }
        clause.truncate(j);
        let artifact = self.close_accumulation(artifact, seed)?;
        self.preserve_guards(clause, artifact)?;
        if let Some((source_artifact, source)) = capture_source {
            self.certificate.capture_normalization(
                certificate::RootNormalization {
                    source_artifact,
                    source: source.into_boxed_slice(),
                    output: clause.clone().into_boxed_slice(),
                    outcome: certificate::RootNormalizationOutcome::Simplified(artifact),
                    reasons: capture_reasons.into_boxed_slice(),
                },
                &self.artifacts,
            )?;
        }
        #[cfg(test)]
        observe::record(|| {
            observe::Event::Normalized(original.0, artifact, original.1, clause.clone())
        });
        Ok(Some(artifact))
    }

    #[cfg(test)]
    pub(crate) fn proof_clause_count(&mut self) -> usize {
        self.proof_clauses
            .enabled()
            .map_or(0, |ids| ids.clauses.len())
    }
}

#[allow(private_bounds)]
impl<C: ConsumptionSink> Solver<super::theory::NoTheory, C> {
    /// Starts a fresh, exclusion-validated Boolean search in focused mode.
    pub(crate) fn focus_reduced_search(&mut self) {
        debug_assert!(!self.excluded_decisions.is_empty());
        debug_assert!(
            self.retained.is_none()
                && self.trail_lim.is_empty()
                && self.assumptions.is_empty()
                && self.model.is_empty()
                && self.stats.decisions == 0
                && self.stats.conflicts == 0
                && self.stats.mode_switches == 0
                && self.stable
                && self.evsids
        );
        self.focused_vmtf = true;
        self.stable = false;
        self.evsids = false;
        self.scores.clear();
        self.vmtf.reset_search();
    }

    /// Excludes absent pivots before one fresh solve; later clauses, assumptions, and solver reuse are forbidden.
    pub(crate) fn exclude_eliminated_variables(
        &mut self,
        variables: &[Var],
        control: &crate::check_control::CheckControl,
    ) -> Result<bool, crate::check_control::StopReason> {
        control.poll()?;
        if variables.is_empty() {
            return Ok(true);
        }
        if self.retained.is_some()
            || !self.excluded_decisions.is_empty()
            || !self.trail_lim.is_empty()
            || !self.assumptions.is_empty()
            || !self.model.is_empty()
            || self.stats.decisions != 0
            || self.stats.conflicts != 0
            || self.stats.mode_switches != 0
            || !self.stable
            || !self.evsids
        {
            return Ok(false);
        }
        let mut excluded = Vec::new();
        excluded.try_reserve_exact(self.levels.len()).map_err(|_| {
            control
                .exhaust(crate::check_control::ResourceKind::Memory)
                .expect_err("failed allocation stops the check")
        })?;
        excluded.resize(self.levels.len(), false);
        for &variable in variables {
            control.poll()?;
            let index = variable.index();
            if index >= excluded.len()
                || excluded[index]
                || self.frozen[index]
                || self.is_theory[index]
                || !self.value(variable.pos()).is_undef()
            {
                return Ok(false);
            }
            excluded[index] = true;
        }
        for literal in self
            .trail
            .iter()
            .chain(self.units.iter().map(|unit| &unit.lit))
        {
            control.poll()?;
            if excluded[literal.var().index()] {
                return Ok(false);
            }
        }
        for (index, edges) in self.bins.iter().enumerate() {
            control.poll()?;
            if excluded[index / 2] && edges.len() != 0 {
                return Ok(false);
            }
            for edge in edges.iter() {
                control.poll()?;
                if excluded[edge.other.var().index()] {
                    return Ok(false);
                }
            }
        }
        let mut offset = 0;
        while offset < self.arena.data.len() {
            control.poll()?;
            let reference = offset as CRef;
            let width = self.arena.size(reference);
            if !self.arena.is_deleted(reference) {
                for literal in self.arena.lits(reference) {
                    control.poll()?;
                    if excluded[literal.var().index()] {
                        return Ok(false);
                    }
                }
            }
            offset += clause::HEADER + width;
        }
        control.poll()?;
        for &variable in variables {
            self.vmtf.remove(variable.0);
        }
        self.vmtf.reset_search();
        let values = &self.values;
        self.scores
            .rebuild((0..self.levels.len() as u32).filter(|&variable| {
                !excluded[variable as usize] && values[Var(variable).pos().index()].is_undef()
            }));
        self.excluded_decisions = excluded;
        control.poll()?;
        Ok(true)
    }
}

#[allow(private_bounds)]
impl<T: Theory, C: ConsumptionSink> Solver<T, C> {
    #[allow(dead_code, reason = "The checked retained driver is fenced.")]
    pub(crate) fn with_artifacts_and_certificate<F, O>(&mut self, f: F) -> O
    where
        F: FnOnce(&ArtifactRegistry, &mut C) -> O,
    {
        f(&self.artifacts, &mut self.certificate)
    }

    /// The artifact of the clauses valid for the current check alone.
    #[allow(
        dead_code,
        reason = "Lemma import is exercised before parallel session dispatch."
    )]
    pub(crate) fn assumption_artifact(&self) -> ArtifactId {
        self.assumption_artifact
    }
}
