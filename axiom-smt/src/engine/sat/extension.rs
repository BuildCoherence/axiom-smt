use super::certificate::ConsumptionSink;
use std::sync::atomic::{AtomicU64, Ordering};

use super::{SearchResult, Solver};
use crate::engine::artifact::{ArtifactId, ArtifactLedger, ArtifactMeta, PassDiscipline};
use crate::engine::lit::{LBool, Lit};
use crate::engine::theory::{CallbackError, Theory, TheoryValue, TheoryValueKind};
use crate::exact::ExactRational;
use crate::query::QuerySnapshot;
use crate::term::Sort;

static NEXT_OWNER: AtomicU64 = AtomicU64::new(1);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct ExtensionVar {
    owner: u64,
    local: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct AssignmentId {
    owner: u64,
    epoch: u64,
    slot: usize,
    generation: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct AssignmentReason {
    assignment: AssignmentId,
    variable: ExtensionVar,
    key: u32,
    metadata: ArtifactMeta,
}

#[derive(Clone, Debug)]
pub(crate) struct ExtensionEntry {
    pub(crate) id: AssignmentId,
    pub(crate) variable: ExtensionVar,
    pub(crate) value: TheoryValue,
    pub(crate) level: u32,
    pub(crate) reason: AssignmentReason,
}

struct RealVariable {
    sort: Sort,
    reasons: Vec<(u32, ArtifactMeta)>,
}

pub(crate) struct ExtensionStack {
    owner: u64,
    epoch: u64,
    generation: u64,
    snapshot: QuerySnapshot,
    assumptions: Vec<Lit>,
    scope_matches: bool,
    variables: Vec<RealVariable>,
    entries: Vec<ExtensionEntry>,
}

pub(super) struct ChoiceConflict {
    assignment: AssignmentId,
    reason: AssignmentReason,
    pub(super) antecedents: Vec<Lit>,
}

#[derive(Clone, Copy)]
pub(super) struct BooleanState<'a> {
    pub(super) values: &'a [LBool],
    pub(super) levels: &'a [u32],
    pub(super) reasons: &'a [super::Reason],
    pub(super) artifacts: &'a ArtifactLedger,
}

pub(crate) struct ExtensionState {
    pub(crate) stack: ExtensionStack,
    requests: Vec<ExtensionEntry>,
    pub(super) conflict: Option<ChoiceConflict>,
    pub(super) rejected: Option<CallbackError>,
    pub(super) conflicts: u64,
    pub(super) backjumps: u64,
}

pub(crate) struct ExtensionCtx<'a> {
    state: &'a mut ExtensionState,
    boolean: Option<&'a BooleanState<'a>>,
    level: u32,
}

pub(super) struct SearchCleanup<'a, T: Theory, C: ConsumptionSink> {
    solver: &'a mut Solver<T, C>,
    armed: bool,
}

impl<'a, T: Theory, C: ConsumptionSink> SearchCleanup<'a, T, C> {
    pub(super) fn new(solver: &'a mut Solver<T, C>) -> Self {
        Self {
            solver,
            armed: true,
        }
    }

    pub(super) fn search(
        mut self,
        stop: &mut dyn FnMut() -> bool,
    ) -> SearchResult<T::IncompleteReason, C::Failure> {
        let result = self.solver.search(stop);
        if matches!(result, SearchResult::Sat) {
            self.armed = false;
        }
        result
    }
}

impl<T: Theory, C: ConsumptionSink> Drop for SearchCleanup<'_, T, C> {
    fn drop(&mut self) {
        if self.armed {
            self.solver.backtrack(0);
        }
    }
}

impl ExtensionStack {
    fn variable(&self, variable: ExtensionVar) -> Result<&RealVariable, CallbackError> {
        if variable.owner != self.owner {
            return Err(CallbackError::ExtensionOwner);
        }
        self.variables
            .get(variable.local)
            .ok_or(CallbackError::ExtensionVariable)
    }

    fn check_scope(&self, metadata: &ArtifactMeta) -> Result<(), CallbackError> {
        if !self.scope_matches
            || !self.snapshot.scope().is_live()
            || metadata.validate_for(&self.snapshot).is_err()
        {
            return Err(CallbackError::ExtensionScope);
        }
        if !self.assumptions.is_empty() && metadata.single_query_key().is_none() {
            return Err(CallbackError::ExtensionScope);
        }
        Ok(())
    }

    pub(crate) fn entry(&self, id: AssignmentId) -> Result<&ExtensionEntry, CallbackError> {
        if id.owner != self.owner {
            return Err(CallbackError::ExtensionOwner);
        }
        if id.epoch != self.epoch {
            return Err(CallbackError::ExtensionEpoch);
        }
        let entry = self
            .entries
            .get(id.slot)
            .ok_or(CallbackError::ExtensionGeneration)?;
        if entry.id != id {
            return Err(CallbackError::ExtensionGeneration);
        }
        self.check_scope(&entry.reason.metadata)?;
        Ok(entry)
    }

    pub(crate) fn validate_reason(
        &self,
        id: AssignmentId,
        reason: &AssignmentReason,
    ) -> Result<&ExtensionEntry, CallbackError> {
        let entry = self.entry(id)?;
        if reason.assignment.owner != self.owner || reason.variable.owner != self.owner {
            return Err(CallbackError::ExtensionOwner);
        }
        if reason.assignment.epoch != self.epoch {
            return Err(CallbackError::ExtensionEpoch);
        }
        if &entry.reason != reason {
            return Err(CallbackError::ExtensionReason);
        }
        self.check_scope(&reason.metadata)?;
        Ok(entry)
    }

    pub(super) fn validate_conflict(
        &self,
        conflict: &ChoiceConflict,
        level: u32,
        boolean: BooleanState<'_>,
    ) -> Result<u32, CallbackError> {
        let entry = self.validate_reason(conflict.assignment, &conflict.reason)?;
        if entry.level as usize <= self.assumptions.len() || entry.level > level {
            return Err(CallbackError::ExtensionLevel);
        }
        for &lit in &conflict.antecedents {
            let value = boolean
                .values
                .get(lit.index())
                .ok_or(CallbackError::UnknownVariable)?;
            if !value.is_true() || boolean.levels[lit.var().index()] > level {
                return Err(CallbackError::ExtensionAntecedent);
            }
            let artifact = boolean.reasons[lit.var().index()].artifact();
            if !artifact.is_local() {
                let metadata = boolean
                    .artifacts
                    .metadata(artifact)
                    .map_err(|_| CallbackError::ExtensionReason)?;
                if conflict
                    .reason
                    .metadata
                    .compose(&metadata)
                    .map_err(|_| CallbackError::ExtensionScope)?
                    != conflict.reason.metadata
                {
                    return Err(CallbackError::ExtensionReason);
                }
            }
        }
        Ok(entry.level - 1)
    }

    pub(crate) fn first_level(&self) -> Option<u32> {
        self.entries.first().map(|entry| entry.level)
    }

    pub(crate) fn len(&self) -> usize {
        self.entries.len()
    }
}

impl ExtensionState {
    fn new(snapshot: &QuerySnapshot, assumptions: &[Lit]) -> Self {
        let owner = NEXT_OWNER
            .fetch_update(Ordering::Relaxed, Ordering::Relaxed, |id| id.checked_add(1))
            .expect("extension owner overflow");
        Self {
            stack: ExtensionStack {
                owner,
                epoch: 0,
                generation: 0,
                snapshot: snapshot.clone(),
                assumptions: assumptions.to_vec(),
                scope_matches: true,
                variables: Vec::new(),
                entries: Vec::new(),
            },
            requests: Vec::new(),
            conflict: None,
            rejected: None,
            conflicts: 0,
            backjumps: 0,
        }
    }

    pub(crate) fn begin_solve(&mut self, assumptions: &[Lit]) {
        self.rejected = None;
        while self.stack.entries.pop().is_some() {}
        self.discard_requests();
        self.stack.epoch = self
            .stack
            .epoch
            .checked_add(1)
            .expect("extension epoch overflow");
        self.stack.scope_matches = self.stack.assumptions == assumptions;
    }

    pub(crate) fn backtrack(&mut self, level: u32) {
        while self
            .stack
            .entries
            .last()
            .is_some_and(|entry| entry.level > level)
        {
            self.stack.entries.pop();
        }
        self.discard_requests();
    }

    fn discard_requests(&mut self) {
        self.stack.generation = self
            .stack
            .generation
            .checked_add(self.requests.len() as u64)
            .expect("extension generation overflow");
        self.requests.clear();
        self.conflict = None;
    }

    pub(crate) fn context(&mut self, level: u32) -> ExtensionCtx<'_> {
        self.discard_requests();
        ExtensionCtx {
            state: self,
            boolean: None,
            level,
        }
    }

    pub(crate) fn apply(&mut self, level: u32) -> Result<bool, CallbackError> {
        let mut pending = std::mem::take(&mut self.requests);
        let result = pending.iter().enumerate().try_for_each(|(offset, entry)| {
            let generation = self
                .stack
                .generation
                .checked_add(offset as u64 + 1)
                .ok_or(CallbackError::ExtensionLimit)?;
            if entry.id.owner != self.stack.owner || entry.variable.owner != self.stack.owner {
                return Err(CallbackError::ExtensionOwner);
            }
            if entry.id.epoch != self.stack.epoch {
                return Err(CallbackError::ExtensionEpoch);
            }
            if entry.id.slot != self.stack.entries.len() + offset
                || entry.id.generation != generation
            {
                return Err(CallbackError::ExtensionGeneration);
            }
            if entry.level != level || level as usize <= self.stack.assumptions.len() {
                return Err(CallbackError::ExtensionLevel);
            }
            let variable = self.stack.variable(entry.variable)?;
            if entry.value.sort != variable.sort
                || !matches!(entry.value.kind, TheoryValueKind::Real(_))
            {
                return Err(CallbackError::ExtensionSort);
            }
            let metadata = variable
                .reasons
                .iter()
                .find(|(key, _)| *key == entry.reason.key)
                .map(|(_, metadata)| metadata)
                .ok_or(CallbackError::ExtensionReason)?;
            if entry.reason.assignment != entry.id
                || entry.reason.variable != entry.variable
                || &entry.reason.metadata != metadata
            {
                return Err(CallbackError::ExtensionReason);
            }
            self.stack.check_scope(metadata)?;
            if self
                .stack
                .entries
                .iter()
                .chain(pending[..offset].iter())
                .any(|other| other.variable == entry.variable)
            {
                return Err(CallbackError::ExtensionAssigned);
            }
            Ok(())
        });
        if let Err(error) = result {
            while self.stack.entries.pop().is_some() {}
            self.requests = pending;
            self.discard_requests();
            return Err(error);
        }
        let progress = !pending.is_empty();
        for entry in pending.drain(..) {
            self.stack.generation = entry.id.generation;
            self.stack.entries.push(entry);
        }
        self.requests = pending;
        Ok(progress)
    }
}

impl<'a> ExtensionCtx<'a> {
    pub(super) fn with_boolean_state(mut self, boolean: &'a BooleanState<'a>) -> Self {
        self.boolean = Some(boolean);
        self
    }

    pub(crate) fn choice_conflict(
        &mut self,
        assignment: AssignmentId,
        reason: &AssignmentReason,
        antecedents: &[Lit],
    ) -> Result<(), CallbackError> {
        let conflict = ChoiceConflict {
            assignment,
            reason: reason.clone(),
            antecedents: antecedents.to_vec(),
        };
        self.state.stack.validate_conflict(
            &conflict,
            self.level,
            *self.boolean.ok_or(CallbackError::OutsideSearch)?,
        )?;
        if self.state.conflict.is_some() {
            return Err(CallbackError::ExtensionLimit);
        }
        self.state.conflict = Some(conflict);
        Ok(())
    }

    #[cfg(test)]
    pub(crate) fn invalidate_conflict_for_test(&mut self) {
        self.state.conflict.as_mut().unwrap().reason.key += 1;
    }

    #[cfg(test)]
    pub(crate) fn invalidate_request_for_test(&mut self) {
        self.state.requests.last_mut().unwrap().reason.key += 1;
    }
    pub(crate) fn assign_real(
        &mut self,
        variable: ExtensionVar,
        value: ExactRational,
        key: u32,
    ) -> Result<AssignmentId, CallbackError> {
        let registered = self.state.stack.variable(variable)?;
        if self.level as usize <= self.state.stack.assumptions.len() {
            return Err(CallbackError::ExtensionLevel);
        }
        let metadata = registered
            .reasons
            .iter()
            .find(|(reason, _)| *reason == key)
            .map(|(_, metadata)| metadata)
            .ok_or(CallbackError::ExtensionReason)?;
        self.state.stack.check_scope(metadata)?;
        if self
            .state
            .stack
            .entries
            .iter()
            .chain(self.state.requests.iter())
            .any(|entry| entry.variable == variable)
        {
            return Err(CallbackError::ExtensionAssigned);
        }
        let generation = self
            .state
            .stack
            .generation
            .checked_add(self.state.requests.len() as u64 + 1)
            .ok_or(CallbackError::ExtensionLimit)?;
        let id = AssignmentId {
            owner: self.state.stack.owner,
            epoch: self.state.stack.epoch,
            slot: self.state.stack.entries.len() + self.state.requests.len(),
            generation,
        };
        self.state.requests.push(ExtensionEntry {
            id,
            variable,
            value: TheoryValue {
                sort: registered.sort,
                kind: TheoryValueKind::Real(value),
            },
            level: self.level,
            reason: AssignmentReason {
                assignment: id,
                variable,
                key,
                metadata: metadata.clone(),
            },
        });
        Ok(id)
    }

    pub(crate) fn entry(&self, id: AssignmentId) -> Result<&ExtensionEntry, CallbackError> {
        self.state.stack.entry(id)
    }

    pub(crate) fn validate_reason(
        &self,
        id: AssignmentId,
        reason: &AssignmentReason,
    ) -> Result<&ExtensionEntry, CallbackError> {
        self.state.stack.validate_reason(id, reason)
    }
}

#[allow(private_bounds)]
impl<T: Theory, C: ConsumptionSink> Solver<T, C> {
    pub(crate) fn set_extension_scope(
        &mut self,
        snapshot: &QuerySnapshot,
        assumptions: &[Lit],
    ) -> Result<(), CallbackError> {
        if !T::HAS_EXTENSIONS {
            return Err(CallbackError::ExtensionDisabled);
        }
        if snapshot.assumptions().len() != assumptions.len()
            || assumptions.iter().any(|lit| lit.var().0 >= self.num_vars())
        {
            return Err(CallbackError::ExtensionScope);
        }
        self.backtrack(0);
        match self.extensions.as_mut() {
            Some(extension) => {
                extension.begin_solve(assumptions);
                extension.stack.snapshot = snapshot.clone();
                extension.stack.assumptions = assumptions.to_vec();
                extension.stack.scope_matches = true;
                for variable in &mut extension.stack.variables {
                    variable.reasons.clear();
                }
            }
            None => self.extensions = Some(Box::new(ExtensionState::new(snapshot, assumptions))),
        }
        Ok(())
    }

    pub(crate) fn register_real_extension(
        &mut self,
        sort: Sort,
    ) -> Result<ExtensionVar, CallbackError> {
        let extension = self
            .extensions
            .as_mut()
            .ok_or(CallbackError::ExtensionDisabled)?;
        if extension.stack.snapshot.sort(sort).is_none()
            || sort == extension.stack.snapshot.bool_sort()
        {
            return Err(CallbackError::ExtensionSort);
        }
        let variable = ExtensionVar {
            owner: extension.stack.owner,
            local: extension.stack.variables.len(),
        };
        extension.stack.variables.push(RealVariable {
            sort,
            reasons: Vec::new(),
        });
        Ok(variable)
    }

    pub(crate) fn register_extension_reason(
        &mut self,
        variable: ExtensionVar,
        key: u32,
        artifact: ArtifactId,
    ) -> Result<(), CallbackError> {
        let extension = self
            .extensions
            .as_mut()
            .ok_or(CallbackError::ExtensionDisabled)?;
        let registered = extension.stack.variable(variable)?;
        if registered.reasons.iter().any(|(old, _)| *old == key) {
            return Err(CallbackError::ExtensionReason);
        }
        if self
            .artifacts
            .discipline(artifact)
            .map_err(|_| CallbackError::ExtensionScope)?
            == PassDiscipline::Local
        {
            return Err(CallbackError::ExtensionScope);
        }
        let metadata = self
            .artifacts
            .metadata(artifact)
            .map_err(|_| CallbackError::ExtensionScope)?;
        extension.stack.check_scope(&metadata)?;
        extension.stack.variables[variable.local]
            .reasons
            .push((key, metadata));
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::engine::artifact::{ProvenanceSet, ScopeToken, SingleQueryKey, ValidityContext};
    use crate::engine::lit::Var;
    use crate::engine::sat::{Reason, SolveResult, SolveUnknown};
    use crate::engine::theory::{FinalCheck, TheoryCtx};
    use crate::query::CheckLimits;
    use crate::session::Session;
    use crate::term::Operator;
    use std::cell::Cell;
    use std::rc::Rc;

    #[derive(Default)]
    struct RealMock {
        variable: Option<ExtensionVar>,
        assignment: Option<AssignmentId>,
        captured_reason: Option<AssignmentReason>,
        pops: u32,
        incomplete: bool,
        unsat: bool,
        stopped: Option<Rc<Cell<bool>>>,
        corrupt: bool,
        assigned_at_entry: Vec<bool>,
    }

    impl Theory for RealMock {
        type IncompleteReason = bool;
        const HAS_EXTENSIONS: bool = true;

        fn push_level(&mut self) {}
        fn pop_levels(&mut self, levels: u32) {
            self.pops += levels;
        }
        fn assert_lits(&mut self, _: &[Lit], ctx: &mut TheoryCtx<'_>) {
            let live = self
                .assignment
                .is_some_and(|id| ctx.extension_entry(id).is_ok());
            self.assigned_at_entry.push(live);
            if !live && ctx.level() > 0 {
                self.assignment = Some(
                    ctx.assign_real(
                        self.variable.unwrap(),
                        ExactRational::parse("1/2").unwrap(),
                        17,
                    )
                    .unwrap(),
                );
                if self.corrupt {
                    ctx.invalidate_extension_request_for_test();
                    ctx.add_lemma(&[]);
                }
            }
        }
        fn final_check(&mut self, ctx: &mut TheoryCtx<'_>) -> FinalCheck<bool> {
            if let Some(id) = self.assignment {
                if let Ok(entry) = ctx.extension_entry(id) {
                    self.captured_reason = Some(entry.reason.clone());
                    ctx.validate_assignment_reason(id, &entry.reason).unwrap();
                }
            }
            if let Some(stopped) = &self.stopped {
                stopped.set(true);
            }
            if self.unsat {
                ctx.conflict(&[]);
            }
            if self.incomplete {
                FinalCheck::Incomplete(true)
            } else {
                FinalCheck::Done
            }
        }
        fn explain(&mut self, _: Lit, _: &mut Vec<Lit>) {
            unreachable!()
        }
    }

    fn fixture(assumed: bool) -> (Solver<RealMock>, QuerySnapshot, ArtifactId, Var) {
        let (_, solver, snapshot, artifact, boolean) = fixture_with_session(assumed, false);
        (solver, snapshot, artifact, boolean)
    }

    fn fixture_with_session(
        assumed: bool,
        nested: bool,
    ) -> (Session, Solver<RealMock>, QuerySnapshot, ArtifactId, Var) {
        let fixture = fixture_with_theory(assumed, nested, RealMock::default());
        let (session, mut solver, snapshot, artifact, boolean) = fixture;
        solver.theory.variable = Some(ExtensionVar {
            owner: solver.extensions.as_ref().unwrap().stack.owner,
            local: 0,
        });
        (session, solver, snapshot, artifact, boolean)
    }

    fn fixture_with_theory<T: Theory>(
        assumed: bool,
        nested: bool,
        theory: T,
    ) -> (Session, Solver<T>, QuerySnapshot, ArtifactId, Var) {
        let mut session = Session::new();
        let real = session.declare_sort("bounded-real").unwrap();
        let declaration = session.declare("p", &[], session.bool_sort()).unwrap();
        let p = session
            .construct(Operator::Apply(declaration), &[])
            .unwrap();
        let assertion = session.assert(p, None).unwrap();
        if nested {
            session.push(1).unwrap();
        }
        let source_assumptions = if assumed { vec![p] } else { vec![] };
        let snapshot = session
            .prepare_query(&source_assumptions, CheckLimits::default())
            .unwrap();
        let mut solver = Solver::new(theory);
        let boolean = solver.new_var();
        solver.set_theory_var(boolean);
        let assumption = if assumed {
            vec![solver.new_var().pos()]
        } else {
            vec![]
        };
        solver.set_extension_scope(&snapshot, &assumption).unwrap();
        let variable = solver.register_real_extension(real).unwrap();

        let validity = if assumed {
            ValidityContext::SingleQuery(SingleQueryKey::for_snapshot(&snapshot).unwrap())
        } else {
            ValidityContext::Scoped(ScopeToken::for_snapshot(&snapshot))
        };
        let discipline = if assumed {
            PassDiscipline::SingleQuery
        } else {
            PassDiscipline::Scoped
        };
        let artifact = solver
            .admit_artifact(
                &snapshot,
                ArtifactMeta::new(
                    discipline,
                    ProvenanceSet::for_snapshot([assertion], &snapshot).unwrap(),
                    validity,
                )
                .unwrap(),
            )
            .unwrap();
        solver
            .register_extension_reason(variable, 17, artifact)
            .unwrap();
        (session, solver, snapshot, artifact, boolean)
    }

    fn stack(solver: &Solver<RealMock>) -> &ExtensionStack {
        &solver.extensions.as_ref().unwrap().stack
    }

    #[test]
    fn extension_push_retains_exact_value_and_scope() {
        let (mut solver, snapshot, artifact, _) = fixture(false);
        let clauses = (
            solver.originals.len(),
            solver.learnts.len(),
            solver.explanations.len(),
        );
        assert_eq!(solver.solve(&[], &mut || false), SolveResult::Sat);
        let id = solver.theory.assignment.unwrap();
        let entry = stack(&solver).entry(id).unwrap();
        assert_eq!(
            entry.value.kind,
            TheoryValueKind::Real(ExactRational::parse("1/2").unwrap())
        );
        assert_eq!(entry.level, 1);
        assert_eq!(
            entry.reason.metadata,
            solver.artifact_metadata(artifact).unwrap()
        );
        entry.reason.metadata.validate_for(&snapshot).unwrap();
        assert_eq!(stack(&solver).len(), 1);
        assert_eq!(
            clauses,
            (
                solver.originals.len(),
                solver.learnts.len(),
                solver.explanations.len()
            )
        );
        assert_eq!(solver.stats.learned_clauses, 0);
        assert_eq!(solver.stats.theory_lemmas, 0);
        assert!(solver.ok);
    }

    #[test]
    fn extension_stop_panic_retracts_choices_and_invalidates_reasons() {
        let (mut solver, _, _, _) = fixture(false);
        let caught = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            solver.solve(&[], &mut || panic!("injected stop panic"))
        }));
        assert!(caught.is_err());
        let id = solver.theory.assignment.unwrap();
        let reason = solver.theory.captured_reason.clone().unwrap();
        assert_eq!(stack(&solver).len(), 0);
        assert_eq!(solver.decision_level(), 0);
        assert_eq!(solver.theory.pops, 1);
        assert_eq!(
            stack(&solver).validate_reason(id, &reason).unwrap_err(),
            CallbackError::ExtensionGeneration
        );
        assert_eq!(solver.solve(&[], &mut || false), SolveResult::Sat);
        assert_eq!(
            stack(&solver).validate_reason(id, &reason).unwrap_err(),
            CallbackError::ExtensionEpoch
        );
    }

    #[test]
    fn extension_backjump_add_clause_restart_and_solve_entry_retract() {
        for event in 0..5 {
            let (mut solver, _, _, _) = fixture(false);
            assert_eq!(solver.solve(&[], &mut || false), SolveResult::Sat);
            let old = solver.theory.assignment.unwrap();
            match event {
                0 => solver.backtrack(0),
                1 => solver.restart(),
                2 => {
                    solver.stable = false;
                    solver.restart();
                }
                3 => {
                    assert_eq!(solver.solve(&[], &mut || false), SolveResult::Sat);
                    assert_eq!(
                        stack(&solver).entry(old).unwrap_err(),
                        CallbackError::ExtensionEpoch
                    );
                    assert_eq!(solver.theory.assigned_at_entry, vec![false, false]);
                    continue;
                }
                _ => {
                    solver.add_clause(&[]);
                }
            }
            assert_eq!(stack(&solver).len(), 0);
            assert_eq!(
                stack(&solver).entry(old).unwrap_err(),
                CallbackError::ExtensionGeneration
            );
            assert_eq!(solver.theory.pops, 1);
        }
    }

    #[test]
    fn stable_restart_retracts_choices_inside_a_reusable_prefix() {
        let (mut solver, _, _, boolean) = fixture(false);
        let _spare = solver.new_var();
        solver.scores.bump(boolean.0);
        solver.new_level();
        solver.assign(boolean.pos(), Reason::DECISION);
        assert_eq!(solver.theory_assert(), crate::engine::sat::Step::Progress);
        let old = solver.theory.assignment.unwrap();
        assert_eq!(stack(&solver).first_level(), Some(1));
        solver.restart();
        assert_eq!(solver.decision_level(), 0);
        assert_eq!(stack(&solver).len(), 0);
        assert_eq!(
            stack(&solver).entry(old).unwrap_err(),
            CallbackError::ExtensionGeneration
        );
        assert_eq!(solver.theory.pops, 1);
    }

    #[test]
    fn extension_backjump_preserves_lower_choices_and_invalidates_reused_slot() {
        let (mut solver, _, artifact, boolean) = fixture(false);
        solver.new_level();
        solver.assign(boolean.pos(), Reason::DECISION);
        assert_eq!(solver.theory_assert(), crate::engine::sat::Step::Progress);
        let lower = solver.theory.assignment.unwrap();
        let other = solver
            .register_real_extension(stack(&solver).entry(lower).unwrap().value.sort)
            .unwrap();
        solver
            .register_extension_reason(other, 17, artifact)
            .unwrap();
        solver.new_level();
        let state = solver.extensions.as_mut().unwrap();
        let upper = state
            .context(2)
            .assign_real(other, ExactRational::parse("1/4").unwrap(), 17)
            .unwrap();
        state.apply(2).unwrap();
        solver.backtrack(1);
        assert!(stack(&solver).entry(lower).is_ok());
        assert_eq!(
            stack(&solver).entry(upper).unwrap_err(),
            CallbackError::ExtensionGeneration
        );
        solver.new_level();
        let state = solver.extensions.as_mut().unwrap();
        let replacement = state
            .context(2)
            .assign_real(other, ExactRational::parse("1/4").unwrap(), 17)
            .unwrap();
        state.apply(2).unwrap();
        assert_eq!(replacement.slot, upper.slot);
        assert_ne!(replacement.generation, upper.generation);
        assert_eq!(
            stack(&solver).entry(upper).unwrap_err(),
            CallbackError::ExtensionGeneration
        );
        solver.backtrack(0);
        assert_eq!(stack(&solver).len(), 0);
    }

    #[test]
    fn extension_reason_rejects_malformed_stale_and_alien_before_learning() {
        let (mut solver, _, _, _) = fixture(false);
        let (mut alien, _, _, _) = fixture(false);
        assert_eq!(solver.solve(&[], &mut || false), SolveResult::Sat);
        assert_eq!(alien.solve(&[], &mut || false), SolveResult::Sat);
        let id = solver.theory.assignment.unwrap();
        let reason = stack(&solver).entry(id).unwrap().reason.clone();
        let foreign_id = alien.theory.assignment.unwrap();
        assert_eq!(
            stack(&solver).entry(foreign_id).unwrap_err(),
            CallbackError::ExtensionOwner
        );
        assert_eq!(
            stack(&solver)
                .validate_reason(id, &stack(&alien).entry(foreign_id).unwrap().reason)
                .unwrap_err(),
            CallbackError::ExtensionOwner
        );
        for mutation in 0..3 {
            let mut invalid = reason.clone();
            match mutation {
                0 => invalid.key += 1,
                1 => invalid.variable.local += 1,
                _ => invalid.assignment.generation += 1,
            }
            assert_eq!(
                stack(&solver).validate_reason(id, &invalid).unwrap_err(),
                CallbackError::ExtensionReason
            );
        }
        let variable = solver.theory.variable.unwrap();
        let state = solver.extensions.as_mut().unwrap();
        let mut ctx = state.context(1);
        assert_eq!(
            ctx.assign_real(variable, ExactRational::parse("1/4").unwrap(), 999),
            Err(CallbackError::ExtensionReason)
        );
        assert!(state.requests.is_empty());
        solver.backtrack(0);
        assert_eq!(
            stack(&solver).validate_reason(id, &reason).unwrap_err(),
            CallbackError::ExtensionGeneration
        );
        assert_eq!(solver.solve(&[], &mut || false), SolveResult::Sat);
        assert_eq!(
            stack(&solver).validate_reason(id, &reason).unwrap_err(),
            CallbackError::ExtensionEpoch
        );
        assert_eq!(solver.stats.learned_clauses, 0);
        assert_eq!(solver.stats.theory_lemmas, 0);
        assert_eq!(solver.stats.conflicts, 0);
        assert!(solver.ok);
    }

    #[test]
    fn extension_rejects_root_assumption_levels_and_invalid_scope() {
        let (mut solver, snapshot, _, _) = fixture(true);
        let variable = solver.theory.variable.unwrap();
        assert_eq!(
            solver.register_extension_reason(variable, 99, ArtifactId::LOCAL),
            Err(CallbackError::ExtensionScope)
        );
        for level in 0..=1 {
            assert_eq!(
                solver
                    .extensions
                    .as_mut()
                    .unwrap()
                    .context(level)
                    .assign_real(variable, ExactRational::parse("1/2").unwrap(), 17),
                Err(CallbackError::ExtensionLevel)
            );
        }
        let assumption = solver
            .extensions
            .as_ref()
            .unwrap()
            .stack
            .assumptions
            .clone();
        assert_eq!(solver.solve(&assumption, &mut || false), SolveResult::Sat);
        let entry = stack(&solver)
            .entry(solver.theory.assignment.unwrap())
            .unwrap();
        assert!(entry.reason.metadata.single_query_key().is_some());
        assert!(entry.level > assumption.len() as u32);
        solver.backtrack(0);
        solver
            .extensions
            .as_mut()
            .unwrap()
            .begin_solve(&[!assumption[0]]);
        assert_eq!(
            solver.extensions.as_mut().unwrap().context(2).assign_real(
                variable,
                ExactRational::parse("1/2").unwrap(),
                17
            ),
            Err(CallbackError::ExtensionScope)
        );
        solver.set_extension_scope(&snapshot, &assumption).unwrap();
        assert_eq!(
            solver.extensions.as_mut().unwrap().context(2).assign_real(
                variable,
                ExactRational::parse("1/2").unwrap(),
                17
            ),
            Err(CallbackError::ExtensionReason)
        );
        assert_eq!(stack(&solver).len(), 0);
        assert!(solver.ok);
    }

    #[test]
    fn extension_cleanup_retracts_on_stop_incomplete_unsat_and_internal_failure() {
        for event in 0..4 {
            let (mut solver, _, _, _) = fixture(false);
            let stopped = Rc::new(Cell::new(false));
            match event {
                0 => solver.theory.stopped = Some(Rc::clone(&stopped)),
                1 => solver.theory.incomplete = true,
                2 => solver.theory.unsat = true,
                _ => solver.theory.corrupt = true,
            }
            let result = solver.solve(&[], &mut || stopped.get());
            assert_eq!(
                result,
                if event == 2 {
                    SolveResult::Unsat
                } else {
                    SolveResult::Unknown
                }
            );
            assert_eq!(stack(&solver).len(), 0);
            assert!(solver.extensions.as_ref().unwrap().requests.is_empty());
            assert_eq!(solver.theory.pops, 1);
            if event == 3 {
                assert_eq!(solver.unknown_reason(), Some(SolveUnknown::NoProgress));
                assert!(solver.ok);
                assert_eq!(solver.stats.learned_clauses, 0);
                assert_eq!(solver.stats.theory_lemmas, 0);
                solver.theory.corrupt = false;
                assert_eq!(solver.solve(&[], &mut || false), SolveResult::Sat);
            } else if event < 2 {
                assert!(solver.ok);
                solver.theory.stopped = None;
                solver.theory.incomplete = false;
                assert_eq!(solver.solve(&[], &mut || false), SolveResult::Sat);
            }
        }
    }

    #[test]
    fn extension_second_validation_rejects_wrong_sort_target_epoch_and_generation() {
        for mutation in 0..6 {
            let (mut solver, _, _, boolean) = fixture(false);
            solver.new_level();
            solver.assign(boolean.pos(), Reason::DECISION);
            assert_eq!(solver.theory_assert(), crate::engine::sat::Step::Progress);
            let lower = solver.theory.assignment.unwrap();
            let other = solver
                .register_real_extension(stack(&solver).entry(lower).unwrap().value.sort)
                .unwrap();
            let metadata = stack(&solver).entry(lower).unwrap().reason.metadata.clone();
            solver.extensions.as_mut().unwrap().stack.variables[other.local]
                .reasons
                .push((17, metadata));
            solver.new_level();
            let state = solver.extensions.as_mut().unwrap();
            state
                .context(2)
                .assign_real(other, ExactRational::parse("1/4").unwrap(), 17)
                .unwrap();
            let request = &mut state.requests[0];
            let expected = match mutation {
                0 => {
                    request.value.kind = TheoryValueKind::Bool(true);
                    CallbackError::ExtensionSort
                }
                1 => {
                    request.reason.variable = solver.theory.variable.unwrap();
                    CallbackError::ExtensionReason
                }
                2 => {
                    request.id.epoch += 1;
                    CallbackError::ExtensionEpoch
                }
                3 => {
                    request.id.generation += 1;
                    CallbackError::ExtensionGeneration
                }
                4 => {
                    request.id.owner += 1;
                    CallbackError::ExtensionOwner
                }
                _ => {
                    request.level = 1;
                    CallbackError::ExtensionLevel
                }
            };
            assert_eq!(state.apply(2), Err(expected));
            assert_eq!(state.stack.len(), 0);
            assert!(state.requests.is_empty());
            assert_eq!(solver.stats.learned_clauses, 0);
            assert_eq!(solver.stats.theory_lemmas, 0);
            assert_eq!(solver.stats.conflicts, 0);
            assert!(solver.ok);
        }
    }

    #[test]
    fn extension_canceled_request_handle_cannot_name_a_later_assignment() {
        let (mut solver, _, _, _) = fixture(false);
        let variable = solver.theory.variable.unwrap();
        solver.new_level();
        let state = solver.extensions.as_mut().unwrap();
        let canceled = state
            .context(1)
            .assign_real(variable, ExactRational::parse("1/2").unwrap(), 17)
            .unwrap();
        let next = state
            .context(1)
            .assign_real(variable, ExactRational::parse("1/2").unwrap(), 17)
            .unwrap();
        state.apply(1).unwrap();
        assert_eq!(canceled.slot, next.slot);
        assert_ne!(canceled.generation, next.generation);
        assert_eq!(
            state.stack.entry(canceled).unwrap_err(),
            CallbackError::ExtensionGeneration
        );
        assert!(state.stack.entry(next).is_ok());
    }

    #[test]
    fn extension_scope_change_retracts_choices_and_requires_new_reasons() {
        for transition in 0..4 {
            let (mut session, mut solver, snapshot, artifact, _) =
                fixture_with_session(false, true);
            assert_eq!(
                solver.register_real_extension(snapshot.bool_sort()),
                Err(CallbackError::ExtensionSort)
            );
            assert_eq!(solver.solve(&[], &mut || false), SolveResult::Sat);
            let old = solver.theory.assignment.unwrap();
            let reason = solver.theory.captured_reason.clone().unwrap();
            let variable = solver.theory.variable.unwrap();
            match transition {
                0 => session.pop(1).unwrap(),
                1 => {
                    session.pop(1).unwrap();
                    session.push(1).unwrap();
                }
                2 => session.reset_assertions().unwrap(),
                _ => session.reset().unwrap(),
            }
            let changed = session.prepare_query(&[], CheckLimits::default()).unwrap();
            assert_ne!(snapshot.scope().id, changed.scope().id);
            if transition == 1 {
                assert_eq!(snapshot.scope().depth, changed.scope().depth);
            }
            reason.metadata.validate_for(&snapshot).unwrap();
            assert_eq!(
                stack(&solver).validate_reason(old, &reason).unwrap_err(),
                CallbackError::ExtensionScope
            );
            assert_eq!(
                solver.extensions.as_mut().unwrap().context(1).assign_real(
                    variable,
                    ExactRational::parse("1/2").unwrap(),
                    17,
                ),
                Err(CallbackError::ExtensionScope)
            );
            assert_eq!(
                solver.register_extension_reason(variable, 18, artifact),
                Err(CallbackError::ExtensionScope)
            );
            solver.set_extension_scope(&changed, &[]).unwrap();
            assert_eq!(stack(&solver).len(), 0);
            assert_eq!(
                stack(&solver).entry(old).unwrap_err(),
                CallbackError::ExtensionEpoch
            );
            assert_eq!(solver.theory.pops, 1);
            assert_eq!(
                solver.register_extension_reason(variable, 17, artifact),
                Err(CallbackError::ExtensionScope)
            );
            assert_eq!(solver.stats.learned_clauses, 0);
            assert!(solver.ok);
        }
    }

    #[test]
    fn extension_pending_choice_rejects_scope_retired_before_apply() {
        for assumed in [false, true] {
            let (mut session, mut solver, snapshot, _, _) = fixture_with_session(assumed, true);
            let level = if assumed { 2 } else { 1 };
            let variable = solver.theory.variable.unwrap();
            let state = solver.extensions.as_mut().unwrap();
            state
                .context(level)
                .assign_real(variable, ExactRational::parse("1/2").unwrap(), 17)
                .unwrap();
            session.pop(1).unwrap();
            state.requests[0]
                .reason
                .metadata
                .validate_for(&snapshot)
                .unwrap();
            assert_eq!(state.apply(level), Err(CallbackError::ExtensionScope));
            assert_eq!(state.stack.len(), 0);
            assert!(state.requests.is_empty());
            assert_eq!(solver.stats.learned_clauses, 0);
            assert_eq!(solver.stats.theory_lemmas, 0);
            assert!(solver.ok);
        }
    }

    #[test]
    fn extension_live_ancestor_reason_can_register_in_descendant_scope() {
        let (mut session, mut solver, snapshot, artifact, _) = fixture_with_session(false, false);
        session.push(1).unwrap();
        let descendant = session.prepare_query(&[], CheckLimits::default()).unwrap();
        assert!(ScopeToken::for_snapshot(&snapshot).is_valid_for(&descendant));
        solver.set_extension_scope(&descendant, &[]).unwrap();
        solver
            .register_extension_reason(solver.theory.variable.unwrap(), 17, artifact)
            .unwrap();
        assert_eq!(solver.solve(&[], &mut || false), SolveResult::Sat);
        assert!(stack(&solver)
            .entry(solver.theory.assignment.unwrap())
            .is_ok());
    }

    #[test]
    fn extension_mutation_epoch_change_preserves_live_scope_reasons() {
        let (mut solver, snapshot, artifact, _) = fixture(false);
        assert_eq!(solver.solve(&[], &mut || false), SolveResult::Sat);
        let old = solver.theory.assignment.unwrap();
        let changed = snapshot
            .clone()
            .with_mutation_epoch(snapshot.mutation_epoch() + 1);
        assert_eq!(
            ScopeToken::for_snapshot(&snapshot),
            ScopeToken::for_snapshot(&changed)
        );
        solver.set_extension_scope(&changed, &[]).unwrap();
        assert_eq!(stack(&solver).len(), 0);
        assert_eq!(
            stack(&solver).entry(old).unwrap_err(),
            CallbackError::ExtensionEpoch
        );
        assert_eq!(solver.theory.pops, 1);
        solver
            .register_extension_reason(solver.theory.variable.unwrap(), 17, artifact)
            .unwrap();
        assert_eq!(solver.solve(&[], &mut || false), SolveResult::Sat);
        assert!(stack(&solver)
            .entry(solver.theory.assignment.unwrap())
            .is_ok());
        assert_eq!(solver.stats.learned_clauses, 0);
        assert!(solver.ok);
    }
    #[derive(Default)]
    struct BoundedRealMock {
        variable: Option<ExtensionVar>,
        assignment: Option<AssignmentId>,
        reason: Option<AssignmentReason>,
        rejected: Option<AssignmentId>,
        upper: Option<ExactRational>,
        retry: bool,
        pops: u32,
        stale_after_jump: bool,
        antecedents: Vec<Lit>,
        corrupt: bool,
    }

    impl Theory for BoundedRealMock {
        type IncompleteReason = bool;
        const HAS_EXTENSIONS: bool = true;

        fn push_level(&mut self) {}
        fn pop_levels(&mut self, levels: u32) {
            self.pops += levels;
            self.antecedents.clear();
        }
        fn assert_lits(&mut self, lits: &[Lit], ctx: &mut TheoryCtx<'_>) {
            self.antecedents.extend_from_slice(lits);
            if ctx.level() == 0 {
                return;
            }
            if let Some(id) = self.assignment {
                match ctx.extension_entry(id) {
                    Ok(_) => return,
                    Err(CallbackError::ExtensionEpoch) => self.retry = false,
                    Err(CallbackError::ExtensionGeneration) => {
                        self.stale_after_jump = true;
                    }
                    Err(error) => panic!("unexpected assignment error: {error:?}"),
                }
            }
            let value = ExactRational::parse(if self.retry { "1/4" } else { "1/2" }).unwrap();
            self.assignment = Some(ctx.assign_real(self.variable.unwrap(), value, 17).unwrap());
        }
        fn final_check(&mut self, ctx: &mut TheoryCtx<'_>) -> FinalCheck<bool> {
            let id = self.assignment.unwrap();
            let entry = ctx.extension_entry(id).unwrap();
            let TheoryValueKind::Real(value) = &entry.value.kind else {
                unreachable!()
            };
            assert!(value > &ExactRational::parse("0").unwrap());
            assert!(value < &ExactRational::parse("1").unwrap());
            let reason = entry.reason.clone();
            self.reason = Some(reason.clone());
            if self.upper.as_ref().is_some_and(|upper| value >= upper) {
                self.retry = true;
                self.rejected = Some(id);
                ctx.choice_conflict(id, &reason, &self.antecedents).unwrap();
                if self.corrupt {
                    ctx.invalidate_choice_conflict_for_test();
                    ctx.add_lemma(&[]);
                }
                FinalCheck::Progress
            } else {
                FinalCheck::Done
            }
        }
        fn explain(&mut self, _: Lit, _: &mut Vec<Lit>) {
            unreachable!()
        }
    }

    fn bounded_fixture(
        assumed: bool,
        nested: bool,
    ) -> (
        Session,
        Solver<BoundedRealMock>,
        QuerySnapshot,
        ArtifactId,
        Var,
    ) {
        let (session, mut solver, snapshot, artifact, boolean) = fixture_with_theory(
            assumed,
            nested,
            BoundedRealMock {
                upper: Some(ExactRational::parse("1/3").unwrap()),
                ..BoundedRealMock::default()
            },
        );
        solver.theory.variable = Some(ExtensionVar {
            owner: solver.extensions.as_ref().unwrap().stack.owner,
            local: 0,
        });
        (session, solver, snapshot, artifact, boolean)
    }

    fn choice_value(solver: &Solver<BoundedRealMock>) -> ExactRational {
        let entry = solver
            .extensions
            .as_ref()
            .unwrap()
            .stack
            .entry(solver.theory.assignment.unwrap())
            .unwrap();
        let TheoryValueKind::Real(value) = &entry.value.kind else {
            unreachable!()
        };
        value.clone()
    }

    fn clause_measures<T: Theory>(
        solver: &Solver<T>,
    ) -> (usize, usize, usize, usize, usize, usize, u64, u64, u64, u64) {
        (
            solver.originals.len(),
            solver.learnts.len(),
            solver.explanations.len(),
            solver.arena.data.len(),
            solver.units.len(),
            solver.bins.iter().map(|edges| edges.iter().count()).sum(),
            solver.stats.learned_clauses,
            solver.stats.theory_lemmas,
            solver.stats.conflicts,
            solver.stats.theory_conflicts,
        )
    }

    #[test]
    fn bounded_real_choice_conflict_backjumps_and_retracts() {
        let (_, mut solver, _, _, _) = bounded_fixture(false, false);
        let later_bound = solver.new_var();
        solver.set_theory_var(later_bound);
        let before = clause_measures(&solver);
        assert_eq!(solver.solve(&[], &mut || false), SolveResult::Sat);
        assert_eq!(choice_value(&solver), ExactRational::parse("1/4").unwrap());
        let state = solver.extensions.as_ref().unwrap();
        assert_eq!((state.conflicts, state.backjumps), (1, 1));
        assert_eq!(
            state
                .stack
                .entry(solver.theory.rejected.unwrap())
                .unwrap_err(),
            CallbackError::ExtensionGeneration
        );
        assert!(solver.theory.stale_after_jump);
        assert_eq!(solver.theory.pops, 2);
        assert_eq!(solver.decision_level(), 2);
        assert_eq!(
            state
                .stack
                .entry(solver.theory.assignment.unwrap())
                .unwrap()
                .level,
            1
        );
        assert_eq!(before, clause_measures(&solver));
        assert!(solver.ok);
    }

    fn refreshed_reason(
        solver: &mut Solver<BoundedRealMock>,
        snapshot: &QuerySnapshot,
    ) -> ArtifactId {
        let (discipline, validity) = if snapshot.assumptions().is_empty() {
            (
                PassDiscipline::Scoped,
                ValidityContext::Scoped(ScopeToken::for_snapshot(snapshot)),
            )
        } else {
            (
                PassDiscipline::SingleQuery,
                ValidityContext::SingleQuery(SingleQueryKey::for_snapshot(snapshot).unwrap()),
            )
        };
        let metadata = ArtifactMeta::new(
            discipline,
            ProvenanceSet::for_snapshot(snapshot.assertions().iter().map(|a| a.id), snapshot)
                .unwrap(),
            validity,
        )
        .unwrap();
        metadata.validate_for(snapshot).unwrap();
        let artifact = solver.artifacts.insert(metadata);
        solver
            .register_extension_reason(solver.theory.variable.unwrap(), 17, artifact)
            .unwrap();
        artifact
    }

    fn fresh_bounded_solver(
        previous: &Solver<BoundedRealMock>,
        snapshot: &QuerySnapshot,
        assumptions: &[Lit],
        upper: Option<ExactRational>,
    ) -> Solver<BoundedRealMock> {
        let mut solver = Solver::new(BoundedRealMock {
            upper,
            ..BoundedRealMock::default()
        });
        for i in 0..previous.num_vars() {
            let var = solver.new_var();
            if previous.is_theory[i as usize] {
                solver.set_theory_var(var);
            }
        }
        solver.set_extension_scope(snapshot, assumptions).unwrap();
        let sort = previous.extensions.as_ref().unwrap().stack.variables
            [previous.theory.variable.unwrap().local]
            .sort;
        solver.theory.variable = Some(solver.register_real_extension(sort).unwrap());
        refreshed_reason(&mut solver, snapshot);
        solver
    }

    #[test]
    fn changed_scope_after_pop_matches_fresh_solver() {
        let (mut session, mut solver, snapshot, _, _) = bounded_fixture(false, true);
        let p = snapshot.assertions()[0].term;
        session.assert(p, None).unwrap();
        let tightened = session.prepare_query(&[], CheckLimits::default()).unwrap();
        solver.set_extension_scope(&tightened, &[]).unwrap();
        let variable = solver.theory.variable.unwrap();
        let artifact = refreshed_reason(&mut solver, &tightened);
        assert_eq!(solver.solve(&[], &mut || false), SolveResult::Sat);
        assert_eq!(choice_value(&solver), ExactRational::parse("1/4").unwrap());
        let old = solver.theory.assignment.unwrap();
        let reason = solver.theory.reason.clone().unwrap();
        session.pop(1).unwrap();
        let changed = session.prepare_query(&[], CheckLimits::default()).unwrap();
        assert_eq!(
            solver
                .extensions
                .as_ref()
                .unwrap()
                .stack
                .validate_reason(old, &reason)
                .unwrap_err(),
            CallbackError::ExtensionScope
        );
        solver.set_extension_scope(&changed, &[]).unwrap();
        assert_eq!(solver.extensions.as_ref().unwrap().stack.len(), 0);
        assert_eq!(solver.theory.pops, 2);
        assert_eq!(
            solver.register_extension_reason(variable, 17, artifact),
            Err(CallbackError::ExtensionScope)
        );
        let mut fresh = fresh_bounded_solver(&solver, &changed, &[], None);
        let result = fresh.solve(&[], &mut || false);
        let expected = choice_value(&fresh);
        solver.theory.upper = None;
        refreshed_reason(&mut solver, &changed);
        assert_eq!(solver.solve(&[], &mut || false), result);
        assert_eq!(choice_value(&solver), expected);
        assert_eq!(expected, ExactRational::parse("1/2").unwrap());
        session.assert(p, None).unwrap();
        let added = session.prepare_query(&[], CheckLimits::default()).unwrap();
        solver.set_extension_scope(&added, &[]).unwrap();
        refreshed_reason(&mut solver, &added);
        solver.theory.upper = Some(ExactRational::parse("1/3").unwrap());
        let mut fresh = fresh_bounded_solver(&solver, &added, &[], solver.theory.upper.clone());
        assert_eq!(
            solver.solve(&[], &mut || false),
            fresh.solve(&[], &mut || false)
        );
        assert_eq!(choice_value(&solver), choice_value(&fresh));
        assert_eq!(solver.stats.learned_clauses, 0);
        assert!(solver.ok);
    }

    #[test]
    fn changed_assumptions_match_fresh_exact_choice_solving() {
        let (mut session, mut solver, snapshot, _, _) = bounded_fixture(true, false);
        let assumption = solver.extensions.as_ref().unwrap().stack.assumptions[0];
        assert_eq!(solver.solve(&[assumption], &mut || false), SolveResult::Sat);
        assert_eq!(choice_value(&solver), ExactRational::parse("1/4").unwrap());
        assert_eq!(solver.theory.pops, 1);
        let old = solver.theory.assignment.unwrap();
        let reason = solver.theory.reason.clone().unwrap();
        let p = snapshot.assumptions()[0].term;
        let not_p = session.construct(Operator::Not, &[p]).unwrap();
        let changed = session
            .prepare_query(&[not_p], CheckLimits::default())
            .unwrap();
        solver
            .set_extension_scope(&changed, &[!assumption])
            .unwrap();
        let old_artifact = solver.artifacts.insert(reason.metadata);
        assert_eq!(
            solver.register_extension_reason(solver.theory.variable.unwrap(), 17, old_artifact),
            Err(CallbackError::ExtensionScope)
        );
        refreshed_reason(&mut solver, &changed);
        solver.theory.upper = None;
        let mut fresh = fresh_bounded_solver(&solver, &changed, &[!assumption], None);
        assert_eq!(
            solver.solve(&[!assumption], &mut || false),
            fresh.solve(&[!assumption], &mut || false)
        );
        assert_eq!(choice_value(&solver), choice_value(&fresh));
        assert_eq!(
            solver
                .extensions
                .as_ref()
                .unwrap()
                .stack
                .entry(old)
                .unwrap_err(),
            CallbackError::ExtensionEpoch
        );
        assert_eq!(solver.stats.learned_clauses, 0);
        assert!(solver.ok);
    }
    fn queue_choice<T: Theory>(
        solver: &mut Solver<T>,
        id: AssignmentId,
        reason: &AssignmentReason,
        antecedents: &[Lit],
    ) -> Result<(), CallbackError> {
        let level = solver.decision_level();
        let boolean = BooleanState {
            values: &solver.values,
            levels: &solver.levels,
            reasons: &solver.reasons,
            artifacts: &solver.artifacts,
        };
        solver
            .extensions
            .as_mut()
            .unwrap()
            .context(level)
            .with_boolean_state(&boolean)
            .choice_conflict(id, reason, antecedents)
    }

    #[test]
    fn choice_conflict_rejects_invalid_reasons_and_antecedents_before_learning() {
        let (_, mut solver, snapshot, artifact, boolean) = bounded_fixture(false, false);
        solver.theory.upper = None;
        assert_eq!(solver.solve(&[], &mut || false), SolveResult::Sat);
        let before = clause_measures(&solver);
        let id = solver.theory.assignment.unwrap();
        let reason = solver.theory.reason.clone().unwrap();
        let true_lit = if solver.value(boolean.pos()).is_true() {
            boolean.pos()
        } else {
            boolean.neg()
        };
        let mut invalid = reason.clone();
        invalid.key += 1;
        assert_eq!(
            queue_choice(&mut solver, id, &invalid, &[true_lit]),
            Err(CallbackError::ExtensionReason)
        );
        assert_eq!(
            queue_choice(&mut solver, id, &reason, &[!true_lit]),
            Err(CallbackError::ExtensionAntecedent)
        );
        let unknown = Var(solver.num_vars()).pos();
        assert_eq!(
            queue_choice(&mut solver, id, &reason, &[unknown]),
            Err(CallbackError::UnknownVariable)
        );
        let (_, mut alien, _, _, _) = bounded_fixture(false, false);
        assert_eq!(alien.solve(&[], &mut || false), SolveResult::Sat);
        assert_eq!(
            queue_choice(&mut solver, alien.theory.assignment.unwrap(), &reason, &[]),
            Err(CallbackError::ExtensionOwner)
        );
        assert!(solver.extensions.as_ref().unwrap().conflict.is_none());
        let stronger = ArtifactMeta::new(
            PassDiscipline::SingleQuery,
            reason.metadata.provenance().clone(),
            ValidityContext::SingleQuery(SingleQueryKey::for_snapshot(&snapshot).unwrap()),
        )
        .unwrap();
        let stronger = solver.admit_artifact(&snapshot, stronger).unwrap();
        solver.reasons[boolean.index()] = Reason::unit(stronger);
        assert_eq!(
            queue_choice(&mut solver, id, &reason, &[true_lit]),
            Err(CallbackError::ExtensionReason)
        );
        solver.reasons[boolean.index()] = Reason::unit(artifact);
        assert_eq!(before, clause_measures(&solver));
        assert_eq!(queue_choice(&mut solver, id, &reason, &[true_lit]), Ok(()));
        let conflict = solver.extensions.as_mut().unwrap().conflict.take().unwrap();
        solver.consume_choice_conflict(conflict).unwrap();
        assert_eq!(solver.decision_level(), 0);
        assert_eq!(
            queue_choice(&mut solver, id, &reason, &[]),
            Err(CallbackError::ExtensionGeneration)
        );
        assert_eq!(solver.solve(&[], &mut || false), SolveResult::Sat);
        assert_eq!(
            queue_choice(&mut solver, id, &reason, &[]),
            Err(CallbackError::ExtensionEpoch)
        );
        assert_eq!(before, clause_measures(&solver));
        assert!(solver.ok);
    }

    #[test]
    fn choice_conflict_revalidates_scope_and_boolean_state_at_consumption() {
        for retire_scope in [false, true] {
            let (mut session, mut solver, _, _, boolean) = bounded_fixture(false, true);
            solver.theory.upper = None;
            assert_eq!(solver.solve(&[], &mut || false), SolveResult::Sat);
            let before = clause_measures(&solver);
            let id = solver.theory.assignment.unwrap();
            let reason = solver.theory.reason.clone().unwrap();
            let lit = if solver.value(boolean.pos()).is_true() {
                boolean.pos()
            } else {
                boolean.neg()
            };
            queue_choice(&mut solver, id, &reason, &[lit]).unwrap();
            let conflict = solver.extensions.as_mut().unwrap().conflict.take().unwrap();
            if retire_scope {
                session.pop(1).unwrap();
            } else {
                solver.values[lit.index()] = LBool::False;
                solver.values[(!lit).index()] = LBool::True;
            }
            assert_eq!(
                solver.consume_choice_conflict(conflict),
                Err(super::super::certificate::ConsumptionError::Callback(
                    if retire_scope {
                        CallbackError::ExtensionScope
                    } else {
                        CallbackError::ExtensionAntecedent
                    }
                ))
            );
            assert_eq!(before, clause_measures(&solver));
            assert_eq!(solver.extensions.as_ref().unwrap().conflicts, 0);
            assert!(solver.ok);
            solver.backtrack(0);
            assert_eq!(solver.extensions.as_ref().unwrap().stack.len(), 0);
        }
    }

    #[test]
    fn rejected_choice_conflict_returns_incomplete_unknown_and_recovers() {
        let (_, mut solver, _, _, _) = bounded_fixture(false, false);
        solver.theory.corrupt = true;
        let before = clause_measures(&solver);
        assert_eq!(solver.solve(&[], &mut || false), SolveResult::Unknown);
        assert_eq!(solver.unknown_reason(), Some(SolveUnknown::NoProgress));
        assert_eq!(solver.artifacts.failure(), None);
        let state = solver.extensions.as_ref().unwrap();
        assert_eq!(state.stack.len(), 0);
        assert!(state.requests.is_empty());
        assert!(state.conflict.is_none());
        assert_eq!((state.conflicts, state.backjumps), (0, 0));
        assert_eq!(before, clause_measures(&solver));
        assert!(solver.ok);
        solver.theory.corrupt = false;
        assert_eq!(solver.solve(&[], &mut || false), SolveResult::Sat);
        assert_eq!(choice_value(&solver), ExactRational::parse("1/4").unwrap());
        assert_eq!(before, clause_measures(&solver));
    }
}
