use std::ops::{Deref, DerefMut};

use crate::certify::DisabledCertificateSink;
use crate::term::{Declaration, Operator, Sort};

use super::euf::{FuncId, NodeId};
use super::hash::FxHashMap;
use super::ir::IrId;
use super::lit::Lit;
use super::sat::certificate::ConsumptionSink;
use super::sat::Solver;
use super::theory::{TheoryHub, UfOnly};
#[cfg(any(test, feature = "certify"))]
pub(super) use attachment::DetachedRetainedEngine;

#[cfg(test)]
std::thread_local! {
    pub(super) static SEAL_UNWIND_PROBE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum ReplayIncompatibility {
    MissingRecipe,
    InvalidRecipe,
    CyclicRecipe,
    AlienRecipe,
    UnsupportedPolicy,
}

#[cfg(any(test, feature = "certify"))]
#[allow(dead_code, reason = "The checked retained continuation is fenced.")]
pub(super) struct CompatibilityEvidence {
    pub(super) roots: Vec<super::artifact::ArtifactId>,
    pub(super) seed: super::sat::retained::CompatibilitySeed,
    pub(super) records: Vec<usize>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum ReuseRejection {
    CheckedReplay(ReplayIncompatibility),
    Artifact(super::artifact::ArtifactError),
    ExpiredConsumer(super::artifact::ArtifactError),
    InvalidTransaction,
    InvalidSelector,
    InvalidRoot,
    InvalidQueue,
    UnsupportedRoot,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum RetainedAbort {
    Artifact(super::artifact::ArtifactError),
    Stopped(crate::check_control::StopReason),
    FailedOwner,
    IdentityCapacity,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum RetainedPreparationError {
    Rejected(ReuseRejection),
    Aborted(RetainedAbort),
}

#[derive(Clone, Copy)]
pub(super) struct EncodedEquality<I> {
    pub(super) lit: Lit,
    pub(super) terms: (I, I),
}

pub(super) struct RetainedEngine<
    C: ConsumptionSink = DisabledCertificateSink,
    I = IrId,
    R: RetentionStorage = RetainedTables,
> {
    pub(super) solver: Solver<TheoryHub<UfOnly>, C>,
    pub(super) funcs: Vec<FuncId>,
    pub(super) next_func: u32,
    pub(super) equalities: FxHashMap<(NodeId, NodeId), EncodedEquality<I>>,
    pub(super) bool_atoms: Vec<Lit>,
    pub(super) theory_atom: Vec<bool>,
    pub(super) true_lit: Lit,
    retention: R,
}

#[derive(Default)]
pub(super) struct RetainedTables {
    pub(super) functions: FxHashMap<Declaration, FuncId>,
    pub(super) initialized: bool,
    pub(super) projections: FxHashMap<IrId, StoredProjection>,
    pub(super) gates: Vec<GateRecipe>,
    pub(super) recipes: FxHashMap<IrId, ProjectionRecipe>,
    pub(super) fixed: FxHashMap<IrId, usize>,
    pub(super) occurrences: FxHashMap<crate::session::AssertionId, AssertionCoverage>,
    pub(super) occurrence_clauses: Option<Vec<Box<[Lit]>>>,
    capture: Option<Box<super::encode::structural_transfer::CaptureCarrier>>,
    #[cfg(test)]
    pub(super) disposal_probe: Option<DisposalProbe>,
    #[cfg(test)]
    pub(super) continuation_probe: Option<PayloadDropProbe>,
    identity: Option<(u64, std::sync::Weak<std::sync::RwLock<super::ir::IrArena>>)>,
}

pub(super) trait RetentionStorage: Default {
    fn tables(&self) -> &RetainedTables;
    fn tables_mut(&mut self) -> &mut RetainedTables;
    fn structural_capture(&self) -> Option<&super::encode::structural_transfer::CaptureCarrier> {
        None
    }
}

impl RetentionStorage for RetainedTables {
    fn tables(&self) -> &RetainedTables {
        self
    }
    fn tables_mut(&mut self) -> &mut RetainedTables {
        self
    }
    fn structural_capture(&self) -> Option<&super::encode::structural_transfer::CaptureCarrier> {
        self.capture.as_deref()
    }
}

impl RetentionStorage for () {
    fn tables(&self) -> &RetainedTables {
        unreachable!("fresh owners have no retained tables")
    }
    fn tables_mut(&mut self) -> &mut RetainedTables {
        unreachable!("fresh owners have no retained tables")
    }
}

impl<C: ConsumptionSink, I, R: RetentionStorage> Deref for RetainedEngine<C, I, R> {
    type Target = RetainedTables;
    fn deref(&self) -> &Self::Target {
        self.retention.tables()
    }
}

impl<C: ConsumptionSink, I, R: RetentionStorage> DerefMut for RetainedEngine<C, I, R> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.retention.tables_mut()
    }
}

impl<I, R: RetentionStorage> RetainedEngine<DisabledCertificateSink, I, R> {
    #[allow(dead_code)]
    pub(super) fn new(certificate: DisabledCertificateSink) -> Self {
        let mut solver = Solver::new_with_certificate(TheoryHub::new_uf_only(), certificate);
        solver
            .detach_artifact_storage()
            .expect("empty disabled storage detaches");
        let true_lit = solver.new_var().pos();
        Self::from_solver(solver, true_lit)
    }
}

impl<C: ConsumptionSink, I, R: RetentionStorage> RetainedEngine<C, I, R> {
    pub(super) fn from_solver(solver: Solver<TheoryHub<UfOnly>, C>, true_lit: Lit) -> Self {
        Self {
            solver,
            funcs: Vec::new(),
            next_func: 0,
            equalities: FxHashMap::default(),
            bool_atoms: Vec::new(),
            theory_atom: Vec::new(),
            true_lit,
            retention: R::default(),
        }
    }

    #[allow(
        dead_code,
        reason = "Retained checked attachment hooks compile without a replay driver."
    )]
    pub(super) fn structural_capture(
        &self,
    ) -> Option<&super::encode::structural_transfer::CaptureCarrier> {
        self.retention.structural_capture()
    }
}

impl<C: ConsumptionSink, I, R: RetentionStorage> RetainedEngine<C, I, R> {
    #[cfg(test)]
    pub(super) fn identity_for_test(
        &mut self,
        snapshot: &crate::query::QuerySnapshot,
        wrong_owner: bool,
        arena: &crate::query::QuerySnapshot,
    ) {
        self.identity = Some((
            snapshot.owner() + u64::from(wrong_owner),
            std::sync::Arc::downgrade(arena.ir_arena().unwrap()),
        ));
    }

    pub(super) fn bind_identity(&mut self, snapshot: &crate::query::QuerySnapshot) -> bool {
        let arena = std::sync::Arc::downgrade(snapshot.ir_arena().expect("captured IR arena"));
        match &self.identity {
            Some((owner, previous)) => *owner == snapshot.owner() && previous.ptr_eq(&arena),
            None => {
                self.identity = Some((snapshot.owner(), arena));
                true
            }
        }
    }

    pub(super) fn audit_checked_recipe_graph(
        &self,
        snapshot: &crate::query::QuerySnapshot,
        control: &crate::check_control::CheckControl,
    ) -> Result<(), RetainedPreparationError> {
        #[derive(Eq, PartialEq)]
        enum Visit {
            Active,
            Complete,
        }
        let rejected =
            |reason| RetainedPreparationError::Rejected(ReuseRejection::CheckedReplay(reason));
        let poll = || {
            control
                .poll()
                .map_err(|reason| RetainedPreparationError::Aborted(RetainedAbort::Stopped(reason)))
        };
        poll()?;
        let arena = snapshot
            .ir_arena()
            .ok_or_else(|| rejected(ReplayIncompatibility::AlienRecipe))?
            .read()
            .unwrap();
        let tables = self.retention.tables();
        for (&key, recipe) in &tables.recipes {
            poll()?;
            arena
                .view(key)
                .map_err(|_| rejected(ReplayIncompatibility::AlienRecipe))?;
            if tables.projections.get(&key) != Some(&recipe.identity)
                || recipe.prerequisites != recipe.prerequisite_recipe
                || recipe.coverage != recipe.coverage_recipe
            {
                return Err(rejected(ReplayIncompatibility::InvalidRecipe));
            }
            for &(child, direction) in &recipe.prerequisites {
                poll()?;
                if !matches!(
                    direction,
                    super::encode::POS | super::encode::NEG | super::encode::BOTH
                ) {
                    return Err(rejected(ReplayIncompatibility::InvalidRecipe));
                }
                arena
                    .view(child)
                    .map_err(|_| rejected(ReplayIncompatibility::AlienRecipe))?;
                if !tables.recipes.contains_key(&child) {
                    return Err(rejected(ReplayIncompatibility::MissingRecipe));
                }
            }
        }
        for key in tables.projections.keys() {
            poll()?;
            if !tables.recipes.contains_key(key) {
                return Err(rejected(ReplayIncompatibility::MissingRecipe));
            }
        }
        let mut state = FxHashMap::default();
        let mut pending = Vec::new();
        for &root in tables.recipes.keys() {
            poll()?;
            if state.get(&root) == Some(&Visit::Complete) {
                continue;
            }
            state.insert(root, Visit::Active);
            pending.push((root, 0));
            while let Some((key, next)) = pending.last_mut() {
                poll()?;
                let prerequisites = &tables.recipes[key].prerequisites;
                if *next == prerequisites.len() {
                    state.insert(*key, Visit::Complete);
                    pending.pop();
                    continue;
                }
                let child = prerequisites[*next].0;
                *next += 1;
                match state.get(&child) {
                    Some(Visit::Active) => {
                        return Err(rejected(ReplayIncompatibility::CyclicRecipe))
                    }
                    Some(Visit::Complete) => {}
                    _ => {
                        state.insert(child, Visit::Active);
                        pending.push((child, 0));
                    }
                }
            }
        }
        for occurrence in tables.occurrences.values() {
            poll()?;
            arena
                .view(occurrence.term)
                .map_err(|_| rejected(ReplayIncompatibility::AlienRecipe))?;
            if occurrence.clauses != occurrence.recipe
                || occurrence.coverage != occurrence.coverage_recipe
            {
                return Err(rejected(ReplayIncompatibility::InvalidRecipe));
            }
            for clause in &occurrence.clauses {
                poll()?;
                for &lit in clause {
                    poll()?;
                    if lit.var().0 >= self.solver.num_vars() || !self.solver.is_frozen(lit.var()) {
                        return Err(rejected(ReplayIncompatibility::InvalidRecipe));
                    }
                }
            }
        }
        Ok(())
    }

    pub(super) fn prepare_transaction(
        &mut self,
        snapshot: &crate::query::QuerySnapshot,
        transaction: &super::sat::retained::RetainedCheckId,
        control: &crate::check_control::CheckControl,
    ) -> Result<Vec<Lit>, super::sat::transport::RetainedTransportError<C::Failure>>
    where
        C: super::sat::certificate::AttachmentSink,
    {
        #[cfg(test)]
        let _attribution = super::sat::observe::AttributionSpan::new("recipe_prepare_inclusive");
        use super::sat::transport::RetainedTransportError;
        let result = (|| {
            if C::CHECK_TRANSIENT {
                self.solver.transport_health(control)?;
                self.solver
                    .certificate
                    .preflight_replay_policy()
                    .map_err(|reason| {
                        RetainedPreparationError::Rejected(ReuseRejection::CheckedReplay(reason))
                    })?;
                self.solver
                    .certificate
                    .audit_structural_capture(snapshot, control)?;
                super::encode::validate_retained_projections(snapshot, control, self)?;
            }
            let roots = self.retention.tables().inspect_roots(control)?;
            let tables = self.retention.tables_mut();
            self.solver
                .prepare_retained_transaction_with_roots(
                    snapshot,
                    transaction,
                    control,
                    &roots,
                    |retirement| tables.retire(snapshot, retirement, control),
                )
                .map(|prepared| prepared.activation.to_vec())
                .map_err(RetainedTransportError::from)
        })();
        result.inspect_err(|_| {
            if C::CHECK_TRANSIENT {
                self.solver.latch_retained_preparation_failure();
            }
        })
    }
}

impl RetainedTables {
    fn inspect_roots(
        &self,
        control: &crate::check_control::CheckControl,
    ) -> Result<Vec<super::artifact::ArtifactId>, RetainedPreparationError> {
        #[cfg(test)]
        let _attribution = super::sat::observe::AttributionSpan::new("recipe_root_collection");
        let poll = || {
            control
                .poll()
                .map_err(|reason| RetainedPreparationError::Aborted(RetainedAbort::Stopped(reason)))
        };
        poll()?;
        let tables = self;
        let mut roots = Vec::new();
        for occurrence in tables.occurrences.values() {
            #[cfg(test)]
            super::sat::observe::attribution_visit("occurrence_roots", 1);
            poll()?;
            if occurrence.clauses != occurrence.recipe
                || occurrence.coverage != occurrence.coverage_recipe
            {
                return Err(RetainedPreparationError::Rejected(
                    ReuseRejection::InvalidRoot,
                ));
            }
            roots.extend([occurrence.artifact, occurrence.coverage]);
        }
        for gate in &tables.gates {
            #[cfg(test)]
            super::sat::observe::attribution_visit("gate_roots", 1);
            poll()?;
            roots.extend(gate.coverage.iter().flatten().copied());
        }
        for recipe in tables.recipes.values() {
            #[cfg(test)]
            super::sat::observe::attribution_visit("projection_recipe_roots", 1);
            poll()?;
            if recipe.coverage != recipe.coverage_recipe
                || recipe.prerequisites != recipe.prerequisite_recipe
            {
                return Err(RetainedPreparationError::Rejected(
                    ReuseRejection::InvalidRoot,
                ));
            }
            roots.extend(recipe.coverage);
        }
        Ok(roots)
    }

    fn surviving_recipe_roots(
        &self,
        active: &super::hash::FxHashSet<crate::session::AssertionId>,
        retirement: &super::artifact::ArtifactRetirement,
        control: &crate::check_control::CheckControl,
    ) -> Result<Vec<super::artifact::ArtifactId>, super::artifact::ArtifactInspectionError> {
        let mut roots = Vec::new();
        for (&id, occurrence) in &self.occurrences {
            control.poll()?;
            if active.contains(&id) && !retirement.expires(occurrence.artifact) {
                roots.push(occurrence.artifact);
                if !retirement.expires(occurrence.coverage) {
                    roots.push(occurrence.coverage);
                }
            }
        }
        for gate in &self.gates {
            control.poll()?;
            roots.extend(
                gate.coverage
                    .iter()
                    .flatten()
                    .copied()
                    .filter(|&id| !retirement.expires(id)),
            );
        }
        Ok(roots)
    }

    fn retire(
        &mut self,
        snapshot: &crate::query::QuerySnapshot,
        retirement: &super::artifact::ArtifactRetirement,
        control: &crate::check_control::CheckControl,
    ) -> Result<Vec<super::artifact::ArtifactId>, super::artifact::ArtifactInspectionError> {
        let mut active = super::hash::FxHashSet::default();
        for assertion in snapshot.assertions() {
            control.poll()?;
            active.insert(assertion.id);
        }
        let mut removed = Vec::new();
        for (&id, occurrence) in &self.occurrences {
            control.poll()?;
            if !active.contains(&id) || retirement.expires(occurrence.artifact) {
                removed.push(id);
            }
        }
        for id in removed {
            control.poll()?;
            self.occurrences.remove(&id);
        }
        for occurrence in self.occurrences.values_mut() {
            control.poll()?;
            if retirement.expires(occurrence.coverage) {
                occurrence.coverage = occurrence.artifact;
                occurrence.coverage_recipe = occurrence.artifact;
            }
        }
        let roots = self.surviving_recipe_roots(&active, retirement, control)?;
        for gate in &mut self.gates {
            control.poll()?;
            for root in &mut gate.coverage {
                if root.is_some_and(|id| retirement.expires(id)) {
                    *root = None;
                }
            }
        }
        for recipe in self.recipes.values_mut() {
            control.poll()?;
            recipe.coverage = None;
            recipe.coverage_recipe = None;
            recipe.current_directions = 0;
        }
        Ok(roots)
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct StoredProjection {
    pub(super) operator: Operator,
    pub(super) sort: Sort,
    pub(super) lit: Lit,
    pub(super) node: NodeId,
    pub(super) proxy: NodeId,
    pub(super) boolean_node: NodeId,
    pub(super) fresh_ite: bool,
    pub(super) directions: u8,
    pub(super) gates: (usize, usize),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum GateKind {
    And,
    Xor,
    Ite,
    Proxy,
    TermIte,
}

pub(super) type GateClauses = [Box<[Box<[Lit]>]>; 2];

pub(super) struct GateRecipe {
    pub(super) kind: GateKind,
    pub(super) output: Lit,
    pub(super) operands: Box<[Lit]>,
    pub(super) directions: u8,
    pub(super) clauses: GateClauses,
    pub(super) coverage: [Option<super::artifact::ArtifactId>; 2],
}

impl GateRecipe {
    pub(super) fn clauses(kind: GateKind, t: Lit, operands: &[Lit]) -> Option<GateClauses> {
        let (positive, negative): (Vec<Vec<Lit>>, Vec<Vec<Lit>>) = match kind {
            GateKind::And if operands.len() >= 2 => (
                operands.iter().map(|&a| vec![!t, a]).collect(),
                vec![std::iter::once(t)
                    .chain(operands.iter().map(|&a| !a))
                    .collect()],
            ),
            GateKind::Xor if operands.len() == 2 => {
                let (a, b) = (operands[0], operands[1]);
                (
                    vec![vec![!t, a, b], vec![!t, !a, !b]],
                    vec![vec![t, !a, b], vec![t, a, !b]],
                )
            }
            GateKind::Ite if operands.len() == 3 => {
                let (c, a, b) = (operands[0], operands[1], operands[2]);
                (
                    vec![vec![!t, !c, a], vec![!t, c, b]],
                    vec![vec![t, !c, !a], vec![t, c, !b]],
                )
            }
            GateKind::Proxy if operands.len() == 1 => {
                (vec![vec![!t, operands[0]]], vec![vec![t, !operands[0]]])
            }
            GateKind::TermIte if operands.len() == 3 => (
                vec![vec![!operands[0], operands[1]]],
                vec![vec![operands[0], operands[2]]],
            ),
            _ => return None,
        };
        Some(
            [positive, negative]
                .map(|clauses| clauses.into_iter().map(Vec::into_boxed_slice).collect()),
        )
    }
}

pub(super) struct ProjectionRecipe {
    pub(super) fixed_gate: Option<usize>,
    pub(super) identity: StoredProjection,
    pub(super) prerequisites: Box<[(IrId, u8)]>,
    pub(super) prerequisite_recipe: Box<[(IrId, u8)]>,
    pub(super) coverage: Option<super::artifact::ArtifactId>,
    pub(super) coverage_recipe: Option<super::artifact::ArtifactId>,
    pub(super) current_directions: u8,
}

pub(super) struct AssertionCoverage {
    pub(super) term: IrId,
    pub(super) scope: super::artifact::ScopeToken,
    pub(super) artifact: super::artifact::ArtifactId,
    pub(super) clauses: Box<[Box<[Lit]>]>,
    pub(super) recipe: Box<[Box<[Lit]>]>,
    pub(super) coverage: super::artifact::ArtifactId,
    pub(super) coverage_recipe: super::artifact::ArtifactId,
}

pub(super) trait RecipeCursor {
    fn poll(&self) -> Result<(), crate::check_control::StopReason>;
}

impl RecipeCursor for [usize; 0] {
    fn poll(&self) -> Result<(), crate::check_control::StopReason> {
        Ok(())
    }
}

#[derive(Default)]
pub(super) struct RetainedCursor<'a> {
    start: [usize; 1],
    pub(super) control: Option<&'a crate::check_control::CheckControl>,
}

impl AsRef<[usize]> for RetainedCursor<'_> {
    fn as_ref(&self) -> &[usize] {
        &self.start
    }
}

impl AsMut<[usize]> for RetainedCursor<'_> {
    fn as_mut(&mut self) -> &mut [usize] {
        &mut self.start
    }
}

impl RecipeCursor for RetainedCursor<'_> {
    fn poll(&self) -> Result<(), crate::check_control::StopReason> {
        self.control
            .map_or(Ok(()), crate::check_control::CheckControl::poll)
    }
}

pub(super) trait EngineOwner<C: ConsumptionSink>:
    DerefMut<Target = RetainedEngine<C, Self::EqualityTerm, Self::Retention>>
{
    const RETAIN: bool;
    type EqualityTerm: Copy + Ord;
    type RecipeCursor<'a>: RecipeCursor + Default + AsRef<[usize]> + AsMut<[usize]>;
    type Retention: RetentionStorage;
    fn equality_term(dag: &super::dag::Dag, id: u32) -> Self::EqualityTerm;
}

pub(super) struct OwnedEngine<C: ConsumptionSink>(pub(super) RetainedEngine<C, u32, ()>);

impl<C: ConsumptionSink> Deref for OwnedEngine<C> {
    type Target = RetainedEngine<C, u32, ()>;
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl<C: ConsumptionSink> DerefMut for OwnedEngine<C> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.0
    }
}

impl<C: ConsumptionSink> EngineOwner<C> for OwnedEngine<C> {
    const RETAIN: bool = false;
    type EqualityTerm = u32;
    type RecipeCursor<'a> = [usize; 0];
    type Retention = ();
    fn equality_term(_dag: &super::dag::Dag, id: u32) -> u32 {
        id
    }
}

impl EngineOwner<DisabledCertificateSink> for &mut RetainedEngine {
    const RETAIN: bool = true;
    type EqualityTerm = IrId;
    type RecipeCursor<'a> = RetainedCursor<'a>;
    type Retention = RetainedTables;
    fn equality_term(dag: &super::dag::Dag, id: u32) -> IrId {
        dag.ir_id(id)
    }
}

#[derive(Clone)]
pub(super) struct RetainedCounters {
    sat: super::sat::SolverStats,
    euf: super::euf::EufStats,
}

impl RetainedCounters {
    pub(super) fn capture(owner: &RetainedEngine) -> Self {
        Self {
            sat: owner.solver.stats().clone(),
            euf: owner.solver.theory().stats().clone(),
        }
    }

    pub(super) fn record(
        &self,
        owner: &RetainedEngine,
        stats: &mut super::encode::EngineStats,
    ) -> Option<()> {
        let sat = owner.solver.stats();
        let euf = owner.solver.theory().stats();
        let current_sat = super::sat::SolverStats {
            decisions: sat.decisions.checked_sub(self.sat.decisions)?,
            propagations: sat.propagations.checked_sub(self.sat.propagations)?,
            conflicts: sat.conflicts.checked_sub(self.sat.conflicts)?,
            restarts: sat.restarts.checked_sub(self.sat.restarts)?,
            learned_clauses: sat.learned_clauses.checked_sub(self.sat.learned_clauses)?,
            theory_propagations: sat
                .theory_propagations
                .checked_sub(self.sat.theory_propagations)?,
            theory_conflicts: sat
                .theory_conflicts
                .checked_sub(self.sat.theory_conflicts)?,
            theory_lemmas: sat.theory_lemmas.checked_sub(self.sat.theory_lemmas)?,
            reductions: sat.reductions.checked_sub(self.sat.reductions)?,
            mode_switches: sat.mode_switches.checked_sub(self.sat.mode_switches)?,
            rephases: sat.rephases.checked_sub(self.sat.rephases)?,
            explanations: sat.explanations.checked_sub(self.sat.explanations)?,
            minimized_literals: sat
                .minimized_literals
                .checked_sub(self.sat.minimized_literals)?,
        };
        let current_euf = super::euf::EufStats {
            merges: euf.merges.checked_sub(self.euf.merges)?,
            congruences: euf.congruences.checked_sub(self.euf.congruences)?,
            propagations: euf.propagations.checked_sub(self.euf.propagations)?,
            conflicts: euf.conflicts.checked_sub(self.euf.conflicts)?,
            explanations: euf.explanations.checked_sub(self.euf.explanations)?,
        };
        stats.vars = u64::from(owner.solver.num_vars());
        stats.sat = current_sat;
        stats.euf = current_euf;
        Some(())
    }
}

#[cfg(test)]
pub(super) struct DisposalProbe(pub(super) std::sync::Arc<std::sync::atomic::AtomicUsize>);

#[cfg(test)]
impl Drop for DisposalProbe {
    fn drop(&mut self) {
        self.0.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
    }
}

#[cfg(test)]
#[derive(Debug)]
pub(super) struct PayloadDrop {
    pub(super) label: &'static str,
    pub(super) thread: std::thread::ThreadId,
    pub(super) failed: Option<bool>,
    pub(super) steps: usize,
    pub(super) introductions: usize,
    pub(super) cause: Option<String>,
    pub(super) capture_failure: Option<ReplayIncompatibility>,
    pub(super) mapped_atoms: usize,
    pub(super) checked_atoms: usize,
    pub(super) stopped: Option<bool>,
}
#[cfg(test)]
pub(super) struct PayloadDropProbe {
    pub(super) events: std::sync::Arc<std::sync::Mutex<Vec<PayloadDrop>>>,
    pub(super) label: &'static str,
    pub(super) failed: Option<bool>,
    pub(super) steps: usize,
    pub(super) introductions: usize,
    pub(super) cause: Option<String>,
    pub(super) capture_failure: Option<ReplayIncompatibility>,
    pub(super) mapped_atoms: usize,
    pub(super) checked_atoms: usize,
    stop_state: Option<std::sync::Arc<std::sync::atomic::AtomicBool>>,
}
#[cfg(test)]
impl PayloadDropProbe {
    pub(super) fn new(
        events: std::sync::Arc<std::sync::Mutex<Vec<PayloadDrop>>>,
        label: &'static str,
    ) -> Self {
        Self {
            events,
            label,
            failed: None,
            steps: 0,
            introductions: 0,
            cause: None,
            capture_failure: None,
            mapped_atoms: 0,
            checked_atoms: 0,
            stop_state: None,
        }
    }
    pub(super) fn with_stop_state(
        mut self,
        state: std::sync::Arc<std::sync::atomic::AtomicBool>,
    ) -> Self {
        self.stop_state = Some(state);
        self
    }
}
#[cfg(test)]
impl Drop for PayloadDropProbe {
    fn drop(&mut self) {
        self.events.lock().unwrap().push(PayloadDrop {
            label: self.label,
            thread: std::thread::current().id(),
            failed: self.failed,
            steps: self.steps,
            introductions: self.introductions,
            cause: self.cause.take(),
            capture_failure: self.capture_failure,
            mapped_atoms: self.mapped_atoms,
            checked_atoms: self.checked_atoms,
            stopped: self
                .stop_state
                .as_ref()
                .map(|state| state.load(std::sync::atomic::Ordering::SeqCst)),
        });
    }
}

#[cfg(test)]
std::thread_local! {
    pub(super) static COUNTER_FAULT: std::cell::Cell<Option<usize>> = const { std::cell::Cell::new(None) };
}

#[cfg(test)]
impl RetainedCounters {
    pub(super) fn inject_fault(&mut self) {
        COUNTER_FAULT.with(|fault| match fault.get() {
            Some(0) => self.sat.decisions = u64::MAX,
            Some(1) => self.sat.propagations = u64::MAX,
            Some(2) => self.sat.conflicts = u64::MAX,
            Some(3) => self.sat.restarts = u64::MAX,
            Some(4) => self.sat.learned_clauses = u64::MAX,
            Some(5) => self.sat.theory_propagations = u64::MAX,
            Some(6) => self.sat.theory_conflicts = u64::MAX,
            Some(7) => self.sat.theory_lemmas = u64::MAX,
            Some(8) => self.sat.reductions = u64::MAX,
            Some(9) => self.sat.mode_switches = u64::MAX,
            Some(10) => self.sat.rephases = u64::MAX,
            Some(11) => self.sat.explanations = u64::MAX,
            Some(12) => self.sat.minimized_literals = u64::MAX,
            Some(13) => self.euf.merges = u64::MAX,
            Some(14) => self.euf.congruences = u64::MAX,
            Some(15) => self.euf.propagations = u64::MAX,
            Some(16) => self.euf.conflicts = u64::MAX,
            Some(17) => self.euf.explanations = u64::MAX,
            None => {}
            _ => unreachable!(),
        });
    }
}

#[allow(
    dead_code,
    reason = "Retained checked attachment hooks compile without a replay driver."
)]
mod attachment {
    use super::super::sat::certificate::{AttachmentSink, AttachmentTheory};
    use super::super::sat::transport::{
        AttachedRetainedSolver, DetachedRetainedSolver, PurgedRetainedSolver,
        RetainedTransportError,
    };
    use super::*;
    use crate::check_control::CheckControl;
    use crate::query::QuerySnapshot;

    impl AttachmentTheory for TheoryHub<UfOnly> {
        fn reset_certificate_bindings(&mut self) {
            self.clear_certificate_nodes();
        }
    }

    type DetachedForSink<'check, C> = DetachedRetainedEngine<
        'check,
        <C as crate::certify::TransientCertificateSink>::Failure,
        <C as ConsumptionSink>::ProofClauses,
        <C as ConsumptionSink>::Error,
    >;
    type DetachedCheckResult<'check, C> = Result<
        (DetachedForSink<'check, C>, C),
        RetainedTransportError<<C as crate::certify::TransientCertificateSink>::Failure>,
    >;
    type RetiredCheckResult<C> = Result<
        (RetainedEngine<C>, Vec<Lit>),
        RetainedTransportError<<C as crate::certify::TransientCertificateSink>::Failure>,
    >;
    #[cfg(any(test, feature = "certify"))]
    type CheckedRetiredEngineResult<C> = Result<
        (RetainedEngine<C>, Vec<Lit>),
        super::super::sat::transport::CheckedExecutionError<
            <C as crate::certify::TransientCertificateSink>::Failure,
        >,
    >;

    struct EncodingStorage {
        funcs: Vec<FuncId>,
        next_func: u32,
        equalities: FxHashMap<(NodeId, NodeId), EncodedEquality<IrId>>,
        bool_atoms: Vec<Lit>,
        theory_atom: Vec<bool>,
        true_lit: Lit,
        retention: RetainedTables,
    }

    pub(in super::super) struct DetachedRetainedEngine<'check, F, P, E> {
        solver: DetachedRetainedSolver<'check, TheoryHub<UfOnly>, F, P, E>,
        encoding: EncodingStorage,
    }

    pub(in super::super) struct AttachedRetainedEngine<'check, C: ConsumptionSink> {
        solver: AttachedRetainedSolver<'check, TheoryHub<UfOnly>, C>,
        encoding: EncodingStorage,
    }

    pub(in super::super) struct PurgedRetainedEngine<'check, C: ConsumptionSink> {
        solver: PurgedRetainedSolver<'check, TheoryHub<UfOnly>, C>,
        encoding: EncodingStorage,
    }

    impl<C: AttachmentSink> RetainedEngine<C> {
        #[cfg(any(test, feature = "certify"))]
        pub(in super::super) fn preview_compatibility<N: AttachmentSink<Failure = C::Failure>>(
            &self,
            sink: &N,
            snapshot: &QuerySnapshot,
            control: &CheckControl,
        ) -> Result<CompatibilityEvidence, RetainedTransportError<C::Failure>> {
            self.solver.transport_health(control)?;
            self.solver
                .certificate
                .preflight_replay_policy()
                .map_err(|reason| {
                    RetainedPreparationError::Rejected(ReuseRejection::CheckedReplay(reason))
                })?;
            sink.preflight_replay_policy().map_err(|reason| {
                RetainedPreparationError::Rejected(ReuseRejection::CheckedReplay(reason))
            })?;
            if let Some(error) = sink.attachment_failure() {
                return Err(RetainedTransportError::Certificate(error));
            }
            if let Some(reason) = sink.attachment_stop() {
                return Err(
                    RetainedPreparationError::Aborted(RetainedAbort::Stopped(reason)).into(),
                );
            }
            if !sink.attachment_matches(snapshot, control)
                || !sink.compatibility_sink_unused()
                || self
                    .retention
                    .identity
                    .as_ref()
                    .is_some_and(|(owner, arena)| {
                        *owner != snapshot.owner()
                            || snapshot.ir_arena().is_none_or(|current| {
                                !arena.ptr_eq(&std::sync::Arc::downgrade(current))
                            })
                    })
            {
                return Err(
                    RetainedPreparationError::Rejected(ReuseRejection::InvalidTransaction).into(),
                );
            }
            super::super::encode::validate_retained_projections(snapshot, control, self)?;
            let roots = self.retention.inspect_roots(control)?;
            let seed = self
                .solver
                .preview_compatibility_seed(snapshot, control, &roots)?;
            self.solver
                .certificate
                .audit_structural_capture(snapshot, control)?;
            let graph = self.solver.certificate.replay_capture().ok_or(
                RetainedPreparationError::Rejected(ReuseRejection::CheckedReplay(
                    ReplayIncompatibility::MissingRecipe,
                )),
            )?;
            if !graph
                .capture_binding()
                .is_some_and(|binding| self.solver.preview_capture_matches(binding))
            {
                return Err(
                    RetainedPreparationError::Rejected(ReuseRejection::CheckedReplay(
                        ReplayIncompatibility::AlienRecipe,
                    ))
                    .into(),
                );
            }
            let mut active = super::super::hash::FxHashSet::default();
            for assertion in snapshot.assertions() {
                control.poll().map_err(|reason| {
                    RetainedPreparationError::Aborted(RetainedAbort::Stopped(reason))
                })?;
                active.insert(assertion.id);
            }
            let mut retained_roots = self
                .retention
                .surviving_recipe_roots(&active, &seed.retirement, control)
                .map_err(RetainedPreparationError::from)?;
            retained_roots.extend(
                seed.survivors
                    .iter()
                    .map(|(_, emission, _)| emission.artifact()),
            );
            let pruned =
                self.solver
                    .predict_pruned_artifacts(snapshot, control, &retained_roots)?;
            let plan = super::super::encode::replay_plan::ReplayPlan::from_survivors(
                graph,
                snapshot,
                control,
                &seed.projection,
                seed.survivors
                    .iter()
                    .map(|(source, emission, administrative)| (*source, emission, *administrative)),
                |artifact| pruned.retains(artifact),
            )?;
            Ok(CompatibilityEvidence {
                roots,
                seed,
                records: plan.records,
            })
        }

        pub(in super::super) fn detach_for_check<'check>(
            self,
            snapshot: &QuerySnapshot,
            control: &'check CheckControl,
        ) -> DetachedCheckResult<'check, C> {
            self.detach_using(
                (snapshot, None),
                control,
                |payload, _, _| drop(payload),
                |payload, _, _| drop(payload),
                |payload, _, _| drop(payload),
                |payload, _, _| drop(payload),
            )
        }

        #[cfg(any(test, feature = "certify"))]
        pub(in crate::engine) fn detach_checked<'check>(
            self,
            snapshot: &QuerySnapshot,
            control: &'check CheckControl,
        ) -> DetachedCheckResult<'check, C>
        where
            C::ProofClauses: Send + 'static,
            C::Failure: Send + 'static,
        {
            self.detach_using(
                (snapshot, None),
                control,
                Self::dispose_checked,
                Solver::dispose_checked_storage,
                super::super::sat::transport::dispose_owned,
                |(detached, mut certificate), control, cause| {
                    certificate.revoke_retained_authority();
                    certificate.select_retained_disposal(control.poll().is_err());
                    detached.solver.dispose_checked_storage(control, cause);
                    super::super::sat::transport::dispose_owned(detached.encoding, control, cause);
                },
            )
        }

        #[cfg(any(test, feature = "certify"))]
        pub(in crate::engine) fn detach_checked_previewed<'check>(
            self,
            snapshot: &QuerySnapshot,
            control: &'check CheckControl,
            preparation: super::super::sat::transport::DetachPreparation,
        ) -> DetachedCheckResult<'check, C>
        where
            C::ProofClauses: Send + 'static,
            C::Failure: Send + 'static,
        {
            self.detach_using(
                (snapshot, Some(preparation)),
                control,
                Self::dispose_checked,
                Solver::dispose_checked_storage,
                super::super::sat::transport::dispose_owned,
                |(detached, mut certificate), control, cause| {
                    certificate.revoke_retained_authority();
                    certificate.select_retained_disposal(control.poll().is_err());
                    detached.solver.dispose_checked_storage(control, cause);
                    super::super::sat::transport::dispose_owned(detached.encoding, control, cause);
                },
            )
        }

        fn detach_using<'check>(
            self,
            (snapshot, preparation): (
                &QuerySnapshot,
                Option<super::super::sat::transport::DetachPreparation>,
            ),
            control: &'check CheckControl,
            owner_dispose: impl FnOnce(Self, &CheckControl, Option<RetainedTransportError<C::Failure>>),
            solver_dispose: impl FnOnce(
                Solver<TheoryHub<UfOnly>, C>,
                &CheckControl,
                Option<RetainedTransportError<C::Failure>>,
            ),
            encoding_dispose: impl FnOnce(
                EncodingStorage,
                &CheckControl,
                Option<RetainedTransportError<C::Failure>>,
            ),
            seal_dispose: impl FnOnce(
                (DetachedForSink<'check, C>, C),
                &CheckControl,
                Option<RetainedTransportError<C::Failure>>,
            ),
        ) -> DetachedCheckResult<'check, C> {
            let mut owner =
                super::super::sat::transport::MoveGuard::new(self, control, owner_dispose);
            let result = (|| {
                owner.solver.transport_health(control)?;
                if C::CHECK_TRANSIENT {
                    owner
                        .solver
                        .certificate
                        .preflight_replay_policy()
                        .map_err(|reason| {
                            RetainedPreparationError::Rejected(ReuseRejection::CheckedReplay(
                                reason,
                            ))
                        })?;
                    owner
                        .solver
                        .certificate
                        .audit_structural_capture(snapshot, control)?;
                }
                if owner
                    .retention
                    .identity
                    .as_ref()
                    .is_some_and(|(owner, arena)| {
                        *owner != snapshot.owner()
                            || snapshot.ir_arena().is_none_or(|current| {
                                !arena.ptr_eq(&std::sync::Arc::downgrade(current))
                            })
                    })
                {
                    return Err(RetainedPreparationError::Rejected(
                        ReuseRejection::InvalidTransaction,
                    )
                    .into());
                }
                if preparation.is_some() {
                    control.poll().map_err(|reason| {
                        RetainedPreparationError::Aborted(RetainedAbort::Stopped(reason))
                    })?;
                    Ok(Vec::new())
                } else {
                    #[cfg(test)]
                    super::GENERIC_DETACH_INSPECTIONS.with(|count| count.set(count.get() + 1));
                    super::super::encode::validate_retained_projections(snapshot, control, &owner)?;
                    let roots = owner.retention.inspect_roots(control)?;
                    Ok(roots)
                }
            })();
            let roots = owner.record(result)?;
            let owner = owner.take();
            let RetainedEngine {
                solver,
                funcs,
                next_func,
                equalities,
                bool_atoms,
                theory_atom,
                true_lit,
                retention,
            } = owner;
            let mut encoding = super::super::sat::transport::MoveGuard::new(
                EncodingStorage {
                    funcs,
                    next_func,
                    equalities,
                    bool_atoms,
                    theory_atom,
                    true_lit,
                    retention,
                },
                control,
                encoding_dispose,
            );
            #[cfg(not(any(test, feature = "certify")))]
            let result = solver.detach_with_disposal(snapshot, control, &roots, solver_dispose);
            #[cfg(any(test, feature = "certify"))]
            let result = if let Some(preparation) = preparation {
                solver.detach_previewed_with_disposal(
                    snapshot,
                    control,
                    preparation,
                    solver_dispose,
                )
            } else {
                solver.detach_with_disposal(snapshot, control, &roots, solver_dispose)
            };
            let (solver, certificate) = encoding.record(result)?;
            let mut pair = super::super::sat::transport::MoveGuard::new(
                (
                    DetachedRetainedEngine {
                        solver,
                        encoding: encoding.take(),
                    },
                    certificate,
                ),
                control,
                seal_dispose,
            );
            if pair.0.encoding.retention.identity.is_none() {
                pair.0.encoding.retention.identity = Some((
                    snapshot.owner(),
                    std::sync::Arc::downgrade(snapshot.ir_arena().unwrap()),
                ));
            }
            let transaction = pair.0.solver.preflight_transaction().clone();
            #[cfg(test)]
            if super::SEAL_UNWIND_PROBE.with(std::cell::Cell::get) {
                let _ = control.exhaust(crate::check_control::ResourceKind::Steps);
                panic!("capture seal unwind probe");
            }
            pair.0.encoding.retention.capture =
                pair.1.seal_structural_capture(transaction).map(Box::new);
            Ok(pair.take())
        }
    }

    impl<'check, F: Copy, P, E> DetachedRetainedEngine<'check, F, P, E> {
        pub(in crate::engine) fn issued_transaction(
            &self,
        ) -> &super::super::sat::retained::RetainedCheckId {
            self.solver.preflight_transaction()
        }
        #[cfg(test)]
        pub(in super::super) fn preflight_transaction_for_test(
            &self,
        ) -> &super::super::sat::retained::RetainedCheckId {
            self.issued_transaction()
        }

        pub(in super::super) fn attach<C>(
            self,
            certificate: C,
            snapshot: &QuerySnapshot,
            control: &CheckControl,
        ) -> Result<AttachedRetainedEngine<'check, C>, RetainedTransportError<F>>
        where
            C: AttachmentSink<Failure = F, ProofClauses = P, Error = E>,
        {
            let solver = self.solver.attach(certificate, snapshot, control)?;
            validate_carrier(&self.encoding, solver.preflight_transaction())?;
            Ok(AttachedRetainedEngine {
                solver,
                encoding: self.encoding,
            })
        }

        pub(in super::super) fn structural_capture(
            &self,
        ) -> Option<&super::super::encode::structural_transfer::CaptureCarrier> {
            self.encoding.retention.structural_capture()
        }

        #[cfg(test)]
        pub(in super::super) fn take_structural_capture_for_test(
            &mut self,
        ) -> Option<super::super::encode::structural_transfer::CaptureCarrier> {
            self.encoding
                .retention
                .capture
                .take()
                .map(|carrier| *carrier)
        }

        #[cfg(test)]
        pub(in super::super) fn seal_structural_capture_for_test<S: AttachmentSink>(
            &mut self,
            certificate: &mut S,
        ) {
            self.encoding.retention.capture = certificate
                .seal_structural_capture(self.solver.preflight_transaction().clone())
                .map(Box::new);
        }

        #[cfg(test)]
        pub(in super::super) fn plant_structural_capture_for_test(
            &mut self,
            carrier: super::super::encode::structural_transfer::CaptureCarrier,
        ) {
            self.encoding.retention.capture = Some(Box::new(carrier));
        }
    }

    impl<'check, C: AttachmentSink> AttachedRetainedEngine<'check, C> {
        pub(in super::super) fn purge(
            mut self,
            snapshot: &QuerySnapshot,
            control: &CheckControl,
        ) -> Result<PurgedRetainedEngine<'check, C>, RetainedTransportError<C::Failure>> {
            let solver = self.solver.purge(snapshot, control, |retirement| {
                self.encoding
                    .retention
                    .retire(snapshot, retirement, control)
            })?;
            Ok(PurgedRetainedEngine {
                solver,
                encoding: self.encoding,
            })
        }

        pub(in super::super) fn structural_capture(
            &self,
        ) -> Option<&super::super::encode::structural_transfer::CaptureCarrier> {
            self.encoding.retention.structural_capture()
        }
    }

    #[cfg(test)]
    impl<'check, C: AttachmentSink> AttachedRetainedEngine<'check, C> {
        pub(in super::super) fn solver_for_test<'s>(
            &'s mut self,
        ) -> &'s mut super::super::sat::transport::AttachedRetainedSolver<
            'check,
            TheoryHub<UfOnly>,
            C,
        > {
            &mut self.solver
        }
    }

    impl<'check, C: AttachmentSink> PurgedRetainedEngine<'check, C> {
        pub(in super::super) fn finish_disabled(
            self,
            snapshot: &QuerySnapshot,
            control: &CheckControl,
        ) -> RetiredCheckResult<C> {
            let (solver, activation) = self.solver.finish_disabled(snapshot, control)?;
            let EncodingStorage {
                funcs,
                next_func,
                equalities,
                bool_atoms,
                theory_atom,
                true_lit,
                retention,
            } = self.encoding;
            Ok((
                RetainedEngine {
                    solver,
                    funcs,
                    next_func,
                    equalities,
                    bool_atoms,
                    theory_atom,
                    true_lit,
                    retention,
                },
                activation,
            ))
        }

        pub(in super::super) fn structural_capture(
            &self,
        ) -> Option<&super::super::encode::structural_transfer::CaptureCarrier> {
            self.encoding.retention.structural_capture()
        }
    }

    fn validate_carrier(
        encoding: &EncodingStorage,
        transaction: &super::super::sat::retained::RetainedCheckId,
    ) -> Result<(), RetainedPreparationError> {
        if let Some(carrier) = &encoding.retention.capture {
            carrier.validate(transaction).map_err(|reason| {
                RetainedPreparationError::Rejected(ReuseRejection::CheckedReplay(reason))
            })?;
        }
        Ok(())
    }

    #[cfg(any(test, feature = "certify"))]
    impl<C: AttachmentSink> RetainedEngine<C>
    where
        C::ProofClauses: Send + 'static,
        C::Failure: Send + 'static,
    {
        pub(in crate::engine) fn dispose_checked(
            self,
            control: &CheckControl,
            cause: Option<RetainedTransportError<C::Failure>>,
        ) {
            let RetainedEngine {
                solver,
                funcs,
                next_func,
                equalities,
                bool_atoms,
                theory_atom,
                true_lit,
                retention,
            } = self;
            let encoding = EncodingStorage {
                funcs,
                next_func,
                equalities,
                bool_atoms,
                theory_atom,
                true_lit,
                retention,
            };
            solver.dispose_checked_storage(control, cause);
            super::super::sat::transport::dispose_owned(encoding, control, cause);
        }
    }

    #[cfg(any(test, feature = "certify"))]
    impl<'check, F: Copy + Send + 'static, P: Send + 'static, E>
        DetachedRetainedEngine<'check, F, P, E>
    {
        pub(in crate::engine) fn dispose_checked(
            self,
            control: &CheckControl,
            cause: Option<RetainedTransportError<F>>,
        ) {
            self.solver.dispose_checked_storage(control, cause);
            super::super::sat::transport::dispose_owned(self.encoding, control, cause);
        }
        pub(in crate::engine) fn attach_checked<C>(
            self,
            certificate: C,
            snapshot: &QuerySnapshot,
            control: &CheckControl,
        ) -> Result<AttachedRetainedEngine<'check, C>, RetainedTransportError<F>>
        where
            C: AttachmentSink<Failure = F, ProofClauses = P, Error = E>,
        {
            use super::super::sat::transport::{dispose_owned, MoveGuard};
            let mut encoding = MoveGuard::new(self.encoding, control, dispose_owned);
            let result = self.solver.attach_with_disposal(
                certificate,
                snapshot,
                control,
                |(detached, mut certificate), control, cause| {
                    certificate.revoke_retained_authority();
                    certificate.select_retained_disposal(control.poll().is_err());
                    detached.dispose_checked_storage(control, cause);
                },
                Solver::dispose_checked_storage,
            );
            let solver = encoding.record(result)?;
            let mut solver = MoveGuard::new(solver, control, |payload, control, cause| {
                payload.dispose_checked_storage(control, cause)
            });
            let result = validate_carrier(&encoding, solver.preflight_transaction())
                .map_err(RetainedTransportError::<F>::from);
            solver.record(result)?;
            Ok(AttachedRetainedEngine {
                solver: solver.take(),
                encoding: encoding.take(),
            })
        }
    }

    #[cfg(any(test, feature = "certify"))]
    impl<'check, C: AttachmentSink> AttachedRetainedEngine<'check, C>
    where
        C::ProofClauses: Send + 'static,
        C::Failure: Send + 'static,
    {
        #[cfg(test)]
        pub(in crate::engine) fn damage_purge_census_for_test(&mut self) {
            self.solver.corrupt_survivor_census_for_test();
        }

        pub(in crate::engine) fn purge_checked(
            self,
            snapshot: &QuerySnapshot,
            control: &CheckControl,
        ) -> Result<PurgedRetainedEngine<'check, C>, RetainedTransportError<C::Failure>> {
            let mut encoding = super::super::sat::transport::MoveGuard::new(
                self.encoding,
                control,
                super::super::sat::transport::dispose_owned,
            );
            let result = self.solver.purge_with_disposal(
                snapshot,
                control,
                |retirement| encoding.retention.retire(snapshot, retirement, control),
                Solver::dispose_checked_storage,
            );
            let solver = encoding.record(result)?;
            Ok(PurgedRetainedEngine {
                solver,
                encoding: encoding.take(),
            })
        }
    }

    #[cfg(any(test, feature = "certify"))]
    impl<'check, C: AttachmentSink> PurgedRetainedEngine<'check, C>
    where
        C::ProofClauses: Send + 'static,
        C::Failure: Send + 'static,
    {
        pub(in crate::engine) fn replay_solver(
            &mut self,
        ) -> &mut PurgedRetainedSolver<'check, TheoryHub<UfOnly>, C> {
            &mut self.solver
        }
        pub(in crate::engine) fn take_first_capture(
            &mut self,
        ) -> Option<Box<super::super::encode::structural_transfer::CaptureCarrier>> {
            self.encoding.retention.capture.take()
        }
        pub(in crate::engine) fn dispose_checked(
            self,
            control: &CheckControl,
            cause: Option<RetainedTransportError<C::Failure>>,
        ) {
            self.solver.dispose_checked_storage(control, cause);
            super::super::sat::transport::dispose_owned(self.encoding, control, cause);
        }
        pub(in crate::engine) fn retire_checked(
            self,
            snapshot: &QuerySnapshot,
            control: &CheckControl,
            completion: super::super::sat::retained::RetirementCompletion,
        ) -> CheckedRetiredEngineResult<C> {
            let mut encoding = super::super::sat::transport::MoveGuard::new(
                self.encoding,
                control,
                super::super::sat::transport::dispose_owned,
            );
            let result = self.solver.retire_with_disposal(
                snapshot,
                control,
                completion,
                Solver::dispose_checked_storage,
            );
            let (solver, activation) = encoding.record(result)?;
            let EncodingStorage {
                funcs,
                next_func,
                equalities,
                bool_atoms,
                theory_atom,
                true_lit,
                retention,
            } = encoding.take();
            Ok((
                RetainedEngine {
                    solver,
                    funcs,
                    next_func,
                    equalities,
                    bool_atoms,
                    theory_atom,
                    true_lit,
                    retention,
                },
                activation,
            ))
        }
    }
    #[cfg(test)]
    impl<'check, C: AttachmentSink> PurgedRetainedEngine<'check, C> {
        pub(in super::super) fn take_structural_capture_for_test(
            &mut self,
        ) -> Option<super::super::encode::structural_transfer::CaptureCarrier> {
            self.encoding
                .retention
                .capture
                .take()
                .map(|carrier| *carrier)
        }

        pub(in super::super) fn into_solver_for_test(
            self,
        ) -> super::super::sat::transport::PurgedRetainedSolver<'check, TheoryHub<UfOnly>, C>
        {
            self.solver
        }
    }
}

#[cfg(test)]
thread_local! {
    static GENERIC_DETACH_INSPECTIONS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
pub(in crate::engine) fn generic_detach_inspections_for_test() -> usize {
    GENERIC_DETACH_INSPECTIONS.with(std::cell::Cell::get)
}

#[cfg(test)]
impl RetainedTables {
    /// Test-only: install one occurrence-coverage entry, as the encode pass's
    /// bookkeeping would, bypassing the check itself.
    pub(super) fn insert_occurrence_for_test(
        &mut self,
        id: crate::session::AssertionId,
        term: IrId,
        scope: super::artifact::ScopeToken,
        artifact: super::artifact::ArtifactId,
    ) {
        self.occurrences.insert(
            id,
            AssertionCoverage {
                term,
                scope,
                artifact,
                clauses: Box::new([]),
                recipe: Box::new([]),
                coverage: artifact,
                coverage_recipe: artifact,
            },
        );
    }
}
