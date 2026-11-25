use super::certificate::ConsumptionSink;
use super::decide::Reluctant;
use super::{walk, Reason, RephasePolicy, Solver};
use crate::engine::lit::{LBool, Lit, Var};
use crate::engine::search_trace;
use crate::engine::theory::Theory;

/// Glucose restarts in focused mode (CaDiCaL `emagluefast`, `emaglueslow`, `restartmargin`,
/// `restartint`).
pub(super) const EMA_FAST: f64 = 1.0 / 33.0;
pub(super) const EMA_SLOW: f64 = 1e-5;
const RESTART_MARGIN: f64 = 1.1;
const RESTART_MIN_CONFLICTS: u64 = 2;
/// Reluctant doubling in stable mode (CaDiCaL `reluctant`, `reluctantmax`) on the Luby unit of
/// MiniSat and of Z3's QF_UF configuration; CaDiCaL's unit of 1,024 conflicts restarts too
/// rarely for QF_UF.
const RELUCTANT_BASE: u64 = 100;
const RELUCTANT_MAX: u64 = 1 << 20;
/// Conflicts of the first phase. Ordinary QF_UF search starts stable under EVSIDS; reduced
/// Boolean search can start focused. Its propagation ticks are the unit of later phases, which
/// alternate focused and stable for 1, 4, 4, 9, 9, ... units (CaDiCaL `stabilize*`).
const MODE_INIT: u64 = 1_000;
/// Conflicts between stable-mode rephasings grow linearly (CaDiCaL `rephaseint`).
pub(super) const REPHASE_INT: u64 = 1_000;
const WALK_EFFORT_PER_MILLE: u64 = 80;

pub(super) enum Decision<E> {
    Assigned,
    AssumptionFailed,
    Complete,
    Rejected(E),
}

#[allow(private_bounds)]
impl<T: Theory, C: ConsumptionSink> Solver<T, C> {
    /// Assigns the next assumption or a branching literal at a new level.
    pub(super) fn decide(&mut self) -> Decision<C::Error> {
        while (self.decision_level() as usize) < self.assumptions.len() {
            let a = self.assumptions[self.decision_level() as usize];
            match self.value(a) {
                LBool::True => self.new_level(),
                LBool::False => {
                    return match self.analyze_final(a) {
                        Ok(()) => Decision::AssumptionFailed,
                        Err(error) => Decision::Rejected(error),
                    };
                }
                LBool::Undef => {
                    self.new_level();
                    self.assign(a, Reason::DECISION);
                    return Decision::Assigned;
                }
            }
        }
        if let Some(lit) = self.theory_decision_hint.take() {
            #[cfg(any(test, feature = "certify"))]
            let eligible = !self.is_retired_variable(lit.var());
            #[cfg(not(any(test, feature = "certify")))]
            let eligible = true;
            if eligible && self.value(lit) == LBool::Undef {
                self.stats.decisions += 1;
                if search_trace::recording() {
                    search_trace::decision(lit);
                }
                self.new_level();
                self.assign(lit, Reason::DECISION);
                return Decision::Assigned;
            }
        }
        if self
            .theory_phase_hint
            .is_some_and(|lit| self.value(lit) != LBool::Undef)
        {
            self.theory_phase_hint = None;
        }
        let Some(v) = self.next_decision_var() else {
            return Decision::Complete;
        };
        self.stats.decisions += 1;
        let target = self.phases.target[v as usize];
        let forced = self.phases.forced[v as usize];
        let phase = if self
            .theory_phase_hint
            .is_some_and(|lit| lit.var() == Var(v))
        {
            !self
                .theory_phase_hint
                .take()
                .expect("matching phase hint")
                .is_negated()
        } else if forced != 0 {
            forced > 0
        } else if self.stable && target != 0 {
            target > 0
        } else if let Some(phase) = self.theory.preferred_phase(Var(v)) {
            phase
        } else {
            self.phases.saved[v as usize]
        };
        let lit = Var(v).lit(!phase);
        if search_trace::recording() {
            search_trace::decision(lit);
        }
        self.new_level();
        self.assign(lit, Reason::DECISION);
        Decision::Assigned
    }

    /// Whether decisions come from EVSIDS scores rather than the VMTF queue.
    #[inline]
    pub(super) fn use_scores(&self) -> bool {
        self.evsids
    }

    fn next_decision_var(&mut self) -> Option<u32> {
        if self.use_scores() {
            while let Some(v) = self.scores.pop() {
                #[cfg(any(test, feature = "certify"))]
                if self.is_retired_variable(Var(v)) {
                    continue;
                }
                if self.values[Var(v).pos().index()].is_undef() {
                    return Some(v);
                }
            }
            None
        } else {
            #[cfg(any(test, feature = "certify"))]
            {
                self.vmtf
                    .next_unassigned_live(&self.values, &self.retired_variables)
            }
            #[cfg(not(any(test, feature = "certify")))]
            self.vmtf.next_unassigned(&self.values)
        }
    }

    #[cfg(test)]
    pub(crate) fn atom_retirement_branch_for_test(
        &mut self,
        variable: Var,
        selection: u8,
    ) -> Option<Var> {
        self.backtrack(0);
        self.assumptions.clear();
        match selection {
            0 | 1 => {
                self.evsids = true;
                self.scores.rebuild(std::iter::once(variable.0));
                if selection == 0 {
                    self.next_decision_var().map(Var)
                } else {
                    self.peek_decision_var().map(Var)
                }
            }
            2 | 3 => {
                self.evsids = false;
                self.vmtf.bump(variable.0, true);
                self.vmtf.reset_search();
                if selection == 2 {
                    self.next_decision_var().map(Var)
                } else {
                    self.peek_decision_var().map(Var)
                }
            }
            4 => {
                self.evsids = true;
                self.scores.clear();
                self.theory_decision_hint = Some(variable.pos());
                match self.decide() {
                    Decision::Assigned => self.trail.last().map(|literal| literal.var()),
                    Decision::Complete => None,
                    _ => panic!("retired hint must neither reject nor fail an assumption"),
                }
            }
            _ => unreachable!(),
        }
    }
    pub(super) fn restart_due(&self) -> bool {
        if self.decision_level() as usize <= self.assumptions.len() {
            return false;
        }
        let since = self.stats.conflicts - self.last_restart;
        if self.stable {
            since >= self.reluctant.current() * RELUCTANT_BASE
        } else {
            since >= RESTART_MIN_CONFLICTS
                && self.fast_glue.value() > RESTART_MARGIN * self.slow_glue.value()
        }
    }

    pub(super) fn restart(&mut self) {
        self.stats.restarts += 1;
        if search_trace::recording() {
            search_trace::restart();
        }
        self.last_restart = self.stats.conflicts;
        let mut keep = if self.stable {
            self.floor_level()
        } else {
            self.reusable_levels()
        };
        if T::HAS_EXTENSIONS {
            if let Some(extension) = self.extensions.as_ref() {
                if let Some(level) = extension.stack.first_level() {
                    keep = keep.min(level - 1);
                }
            }
        }
        self.backtrack(keep);
        if self.stable {
            self.reluctant.advance();
            if self.reluctant.current() * RELUCTANT_BASE > RELUCTANT_MAX {
                self.reluctant = Reluctant::new();
            }
        }
    }

    /// Trail reuse (van der Tak, Ramos, Heule 2011): levels whose decisions rank above the
    /// variable a restart would decide first would be rebuilt unchanged, so they are kept.
    fn reusable_levels(&mut self) -> u32 {
        let level = self.decision_level();
        let mut keep = (self.assumptions.len() as u32).min(level);
        let Some(next) = self.peek_decision_var() else {
            return keep;
        };
        while keep < level {
            let decision = self.trail[self.trail_lim[keep as usize]].var().0;
            let ranks_above = if self.use_scores() {
                self.scores.score(decision) > self.scores.score(next)
            } else {
                self.vmtf.stamp(decision) > self.vmtf.stamp(next)
            };
            if !ranks_above {
                break;
            }
            keep += 1;
        }
        keep
    }

    /// The variable the next decision would pick, without deciding it.
    fn peek_decision_var(&mut self) -> Option<u32> {
        if self.use_scores() {
            loop {
                let v = self.scores.top()?;
                #[cfg(any(test, feature = "certify"))]
                if self.is_retired_variable(Var(v)) {
                    self.scores.pop();
                    continue;
                }
                if self.values[Var(v).pos().index()].is_undef() {
                    return Some(v);
                }
                self.scores.pop();
            }
        } else {
            #[cfg(any(test, feature = "certify"))]
            {
                self.vmtf
                    .next_unassigned_live(&self.values, &self.retired_variables)
            }
            #[cfg(not(any(test, feature = "certify")))]
            self.vmtf.next_unassigned(&self.values)
        }
    }

    pub(super) fn mode_switch_due(&self) -> bool {
        if self.stats.mode_switches == 0 {
            self.stats.conflicts >= MODE_INIT
        } else {
            self.ticks - self.mode_start_ticks >= self.mode_ticks
        }
    }

    /// The lowest level a restart or mode switch backtracks to: the assumption levels when the
    /// solver keeps them, else the root.
    pub(super) fn floor_level(&self) -> u32 {
        #[cfg(any(test, feature = "certify"))]
        if self.assumption_floor {
            return u32::try_from(self.assumptions.len())
                .unwrap_or(u32::MAX)
                .min(self.decision_level());
        }
        0
    }

    pub(super) fn switch_mode(&mut self) {
        let spent = self.ticks - self.mode_start_ticks;
        if self.stats.mode_switches == 0 {
            self.mode_unit = spent.max(1);
        }
        self.stats.mode_switches += 1;
        let k = self.stats.mode_switches / 2 + 1;
        self.mode_ticks = self.mode_unit.saturating_mul(k * k);
        self.mode_start_ticks = self.ticks;
        self.last_restart = self.stats.conflicts;
        self.backtrack(self.floor_level());
        self.stable = !self.stable;
        let focused_phase = self.stats.mode_switches.div_ceil(2);
        self.evsids = self.stable || (!self.focused_vmtf && focused_phase.is_multiple_of(2));
        if self.evsids {
            let values = &self.values;
            if self.excluded_decisions.is_empty() {
                self.scores.rebuild(
                    (0..self.levels.len() as u32)
                        .filter(|&v| values[Var(v).pos().index()].is_undef()),
                );
            } else {
                let excluded = &self.excluded_decisions;
                self.scores.rebuild(
                    (0..self.levels.len() as u32).filter(|&v| {
                        !excluded[v as usize] && values[Var(v).pos().index()].is_undef()
                    }),
                );
            }
        } else {
            // Scores keep being bumped while VMTF decides; an empty heap spares those bumps sifting.
            self.scores.clear();
            self.vmtf.reset_search();
        }
        if self.stable {
            self.reluctant = Reluctant::new();
            self.phases.target_assigned = 0;
        }
    }

    pub(super) fn rephase(&mut self, stop: &mut dyn FnMut() -> bool) -> bool {
        self.stats.rephases += 1;
        let operation = match self.rephase_policy {
            RephasePolicy::Classic => match self.stats.rephases % 4 {
                1 | 3 => RephaseOperation::Best,
                2 => RephaseOperation::Inverted,
                _ => RephaseOperation::Original,
            },
            RephasePolicy::LocalSearch => match (self.stats.rephases - 1) % 6 {
                0 | 3 => RephaseOperation::Best,
                1 | 4 => RephaseOperation::Walk,
                2 => RephaseOperation::Inverted,
                _ => RephaseOperation::Original,
            },
        };
        let completed = match operation {
            RephaseOperation::Best => {
                let phases = &mut self.phases;
                for (saved, &best) in phases.saved.iter_mut().zip(&phases.best) {
                    if best != 0 {
                        *saved = best > 0;
                    }
                }
                phases.best_assigned = 0;
                true
            }
            RephaseOperation::Walk => self.walk_rephase(stop),
            RephaseOperation::Inverted => {
                for (saved, &initial) in self.phases.saved.iter_mut().zip(&self.phases.initial) {
                    *saved = !initial;
                }
                true
            }
            RephaseOperation::Original => {
                self.phases.saved.copy_from_slice(&self.phases.initial);
                true
            }
        };
        self.next_rephase = self.stats.conflicts + REPHASE_INT * (self.stats.rephases + 1);
        if !completed {
            return false;
        }
        let phases = &mut self.phases;
        for (target, &saved) in phases.target.iter_mut().zip(&phases.saved) {
            *target = if saved { 1 } else { -1 };
        }
        phases.target_assigned = 0;
        true
    }

    fn walk_rephase(&mut self, stop: &mut dyn FnMut() -> bool) -> bool {
        self.walks += 1;
        let tick_delta = self.ticks.saturating_sub(self.walk_last_ticks);
        self.walk_last_ticks = self.ticks;
        let mut workspace = self.walk_workspace.take().unwrap_or_default();
        workspace.clear();
        let mut result = match self.prepare_walk(&mut workspace, stop) {
            Ok(Some(literal_count)) => {
                let budget = walk_budget(literal_count, tick_delta);
                let random_seed =
                    walk::seed(self.walks, self.levels.len(), workspace.clauses.len());
                walk::search(&mut workspace, &self.arena, budget, random_seed, stop)
            }
            result => walk::WalkResult {
                improved: false,
                ticks: 0,
                stopped: result.is_err(),
            },
        };
        self.walk_ticks = self.walk_ticks.saturating_add(result.ticks);
        if !workspace.clear_search(stop) {
            result.stopped = true;
        }
        if result.improved && !result.stopped {
            self.phases.saved.copy_from_slice(workspace.best());
        }
        workspace.clear();
        self.walk_workspace = Some(workspace);
        !result.stopped
    }

    pub(super) fn prepare_walk(
        &self,
        workspace: &mut walk::Workspace,
        stop: &mut dyn FnMut() -> bool,
    ) -> Result<Option<u64>, ()> {
        let mut poll = walk::SetupPoll::new();
        for (index, others) in self.bins.iter().enumerate() {
            if !poll.inspect(stop) {
                return Err(());
            }
            let first = Lit(index as u32);
            for edge in others.iter() {
                if !poll.inspect(stop) {
                    return Err(());
                }
                if first < edge.other {
                    workspace.binaries.push((first, edge.other));
                }
            }
        }
        if !workspace.sort_binaries(&mut poll, stop) {
            return Err(());
        }
        let mut literal_count = 0u64;
        for &(first, second) in &workspace.binaries {
            if !poll.inspect(stop) {
                return Err(());
            }
            workspace
                .clauses
                .push(walk::Clause::Binary([first, second]));
            literal_count = literal_count.saturating_add(2);
        }
        for &cref in self.originals.iter().chain(&self.learnts) {
            if !poll.inspect(stop) {
                return Err(());
            }
            if !self.arena.is_deleted(cref) {
                workspace.clauses.push(walk::Clause::Long(cref));
                literal_count = literal_count.saturating_add(self.arena.size(cref) as u64);
            }
        }
        for (variable, (&target, &saved)) in self
            .phases
            .target
            .iter()
            .zip(&self.phases.saved)
            .enumerate()
        {
            if !poll.inspect(stop) {
                return Err(());
            }
            let value = self.values[Var(variable as u32).pos().index()];
            let fixed = self.levels[variable] == 0 && !value.is_undef();
            workspace.phases.push(if fixed {
                value.is_true()
            } else if target == 0 {
                saved
            } else {
                target > 0
            });
            workspace.fixed.push(fixed);
        }
        for &assumption in &self.assumptions {
            if !poll.inspect(stop) {
                return Err(());
            }
            let variable = assumption.var().index();
            let value = !assumption.is_negated();
            if workspace.fixed[variable] && workspace.phases[variable] != value {
                return Ok(None);
            }
            workspace.phases[variable] = value;
            workspace.fixed[variable] = true;
        }
        Ok(Some(literal_count))
    }
}

enum RephaseOperation {
    Best,
    Walk,
    Inverted,
    Original,
}

pub(super) fn walk_budget(literals: u64, tick_delta: u64) -> u64 {
    literals.max(tick_delta.saturating_mul(WALK_EFFORT_PER_MILLE) / 1_000)
}
