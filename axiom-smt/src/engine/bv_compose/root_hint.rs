//! An unchecked core of a bit-vector problem's roots. The compiled CNF is solved again with
//! each soft root's unit guarded by a selector of its own; the selectors the refutation used,
//! trimmed by incremental deletion under assumptions on the cone of those roots, name the roots of
//! a core. A reversed selector order can propose a smaller core from the full root set.
//! Nothing here is certified: the caller re-solves the reduced source through the checked
//! route before it releases a core.

use super::{compile_bv_with_limits, ComposeLimits};
use crate::certify::bitblast::{BitBlast, BitRoot, BitWire};
use crate::check_control::CheckControl;
use crate::engine::aig::AigBudget;
use crate::engine::hash::{FxHashMap, FxHashSet};
use crate::engine::ir::BvProblem;
use crate::engine::sat::{SolveResult, Solver};
use crate::engine::theory::NoTheory;
use crate::engine::{Lit, Var};
use std::time::{Duration, Instant};

/// The roots of a proposed core, by ordinal.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(crate) struct RootHint {
    /// Soft root ordinals whose units, with the hard roots, the hint solver refuted, ascending.
    pub(crate) core: Vec<u32>,
    /// Every root left in `core` was found necessary by a sat answer without it.
    pub(crate) minimal: bool,
}

/// When the hint's solves stop.
#[derive(Clone, Copy, Debug)]
pub(crate) struct HintLimits {
    /// Each seed solve, under every selector, stops here.
    pub(crate) first: Option<Instant>,
    /// Trimming stops here.
    pub(crate) trim: Option<Instant>,
    /// Each trimming probe stops after this long.
    pub(crate) probe: Duration,
}

/// The hint solvers' sink: no certificate, and propagation outside the section `hot-text.ld` places, which belongs to
/// the primary search alone.
#[derive(Default)]
struct HintSink;

impl crate::certify::TransientCertificateSink for HintSink {
    type Failure = std::convert::Infallible;
    const CHECK_TRANSIENT: bool = false;
    const PLACED_PROPAGATION: bool = false;
    fn check_transient(
        &mut self,
        _evidence: crate::certify::TransientEvidence,
    ) -> Result<(), Self::Failure> {
        Ok(())
    }
}

impl crate::engine::sat::certificate::ProofPolicy for HintSink {
    type ProofClauses = crate::engine::sat::certificate::NoLrat;
}

/// The first core of `problem`'s soft roots (`soft(ordinal)`), or `None` when the problem does
/// not compile or the hint solver does not refute the guarded CNF before `limits.first`.
pub(crate) fn root_hint(
    problem: &BvProblem,
    budget: &AigBudget,
    compose: &ComposeLimits,
    control: &CheckControl,
    soft: &dyn Fn(u32) -> bool,
    limits: HintLimits,
) -> Option<RootHint> {
    let compiled = compile_bv_with_limits(problem, budget, compose, control).ok()?;
    let payload = &compiled.payload;
    let mut hard = Vec::new();
    let mut guarded = Vec::new();
    for (root, &(ordinal, ..)) in payload.roots.iter().zip(&compiled.manifest.roots) {
        match root {
            BitRoot::True => {}
            BitRoot::False if soft(ordinal) => {
                return Some(RootHint {
                    core: vec![ordinal],
                    minimal: true,
                })
            }
            BitRoot::False => {
                return Some(RootHint {
                    core: Vec::new(),
                    minimal: true,
                })
            }
            BitRoot::Wire(wire) => {
                let lit = Var(payload.var_of[wire.wire as usize]).lit(wire.negated);
                if soft(ordinal) {
                    guarded.push((ordinal, lit));
                } else {
                    hard.push(lit);
                }
            }
        }
    }
    control.poll().ok()?;
    let first = first_core(payload, &hard, &guarded, control, limits.first)?;
    let hint = trim_core(payload, &hard, &guarded, first, control, limits);
    #[allow(clippy::disallowed_methods, reason = "R B115")]
    if hint.core.len() <= 1
        || (hint.minimal && hint.core.len() == guarded.len())
        || control.poll().is_err()
        || limits.trim.is_some_and(|at| Instant::now() >= at)
    {
        return Some(hint);
    }
    // A minimal subset of the first failed assumptions need not be the smallest core.
    // Reversing the full selector set can expose a different refutation without discarding it.
    guarded.reverse();
    let alternative = first_core(payload, &hard, &guarded, control, limits.first)
        .map(|first| trim_core(payload, &hard, &guarded, first, control, limits));
    Some(smaller_hint(hint, alternative))
}

fn smaller_hint(current: RootHint, proposed: Option<RootHint>) -> RootHint {
    match proposed {
        Some(proposed) if proposed.core.len() < current.core.len() => proposed,
        _ => current,
    }
}

fn trim_core(
    payload: &BitBlast<u32>,
    hard: &[Lit],
    guarded: &[(u32, Lit)],
    first: Vec<usize>,
    control: &CheckControl,
    limits: HintLimits,
) -> RootHint {
    let retained = || {
        let mut core: Vec<_> = first.iter().map(|&index| guarded[index].0).collect();
        core.sort_unstable();
        RootHint {
            core,
            minimal: first.is_empty(),
        }
    };
    #[allow(clippy::disallowed_methods, reason = "R B115")]
    if limits.trim.is_some_and(|at| Instant::now() >= at) {
        return retained();
    }
    let guards: Vec<Vec<Lit>> = first.iter().map(|&index| vec![guarded[index].1]).collect();
    let Some((mut solver, selectors)) = cone_solver(payload, hard, &guards, || {
        hint_stopped(control, limits.trim)
    }) else {
        return retained();
    };
    let index_of: FxHashMap<Lit, usize> = selectors
        .iter()
        .zip(&first)
        .map(|(&selector, &index)| (selector, index))
        .collect();
    #[allow(clippy::disallowed_methods, reason = "R B116")]
    let past = |at: Option<Instant>| at.is_some_and(|at| Instant::now() >= at);
    let (core, minimal) = trim(
        selectors.clone(),
        |solver: &mut Solver<NoTheory, HintSink>, assumptions| {
            #[cfg(test)]
            super::census::update(|counters| counters.root_hint_probes += 1);
            #[allow(clippy::disallowed_methods, reason = "R B117")]
            let cap = Instant::now().checked_add(limits.probe);
            let deadline = match (limits.trim, cap) {
                (Some(trim), Some(cap)) => Some(trim.min(cap)),
                (trim, cap) => trim.or(cap),
            };
            solve(solver, assumptions, control, deadline)
        },
        |solver, necessary| {
            solver.add_clause(&[necessary]);
        },
        || past(limits.trim) || control.poll().is_err(),
        &mut solver,
    );
    let mut core: Vec<u32> = core
        .iter()
        .map(|selector| guarded[index_of[selector]].0)
        .collect();
    core.sort_unstable();
    RootHint { core, minimal }
}

/// The indices into `guarded` of the first solve's failed assumptions: each root guarded by a
/// selector of its own on the cone of `hard` and `guarded`; `None` unless refuted before
/// `deadline`.
fn first_core(
    payload: &BitBlast<u32>,
    hard: &[Lit],
    guarded: &[(u32, Lit)],
    control: &CheckControl,
    deadline: Option<Instant>,
) -> Option<Vec<usize>> {
    #[cfg(test)]
    super::census::update(|counters| counters.root_hint_seeds += 1);
    let guards: Vec<Vec<Lit>> = guarded.iter().map(|&(_, lit)| vec![lit]).collect();
    let (mut solver, selectors) =
        cone_solver(payload, hard, &guards, || hint_stopped(control, deadline))?;
    let failed: FxHashSet<Lit> = match solve(&mut solver, &selectors, control, deadline) {
        Probe::Unsat(failed) => failed.into_iter().collect(),
        Probe::Sat | Probe::Undecided => return None,
    };
    Some(
        selectors
            .iter()
            .enumerate()
            .filter(|(_, selector)| failed.contains(selector))
            .map(|(index, _)| index)
            .collect(),
    )
}

/// Deletion under assumptions over the selectors of `first`, last first: an unsat probe keeps
/// only the failed assumptions still untested (clause-set refinement), a sat probe makes the
/// selector necessary (`settle` asserts it), and an undecided probe keeps it untested. Returns the
/// kept selectors and whether each was found necessary; `out_of_time` keeps every untested one.
fn trim<S>(
    first: Vec<Lit>,
    mut probe: impl FnMut(&mut S, &[Lit]) -> Probe,
    mut settle: impl FnMut(&mut S, Lit),
    mut out_of_time: impl FnMut() -> bool,
    solver: &mut S,
) -> (Vec<Lit>, bool) {
    let mut necessary: Vec<Lit> = Vec::new();
    let mut unknown = first;
    let mut minimal = true;
    while let Some(trial) = unknown.pop() {
        if out_of_time() {
            necessary.push(trial);
            necessary.append(&mut unknown);
            minimal = false;
            break;
        }
        let assumptions: Vec<Lit> = necessary.iter().chain(&unknown).copied().collect();
        match probe(solver, &assumptions) {
            Probe::Unsat(failed) => {
                let failed: FxHashSet<Lit> = failed.into_iter().collect();
                unknown.retain(|lit| failed.contains(lit));
            }
            Probe::Sat => {
                settle(solver, trial);
                necessary.push(trial);
            }
            Probe::Undecided => {
                necessary.push(trial);
                minimal = false;
            }
        }
    }
    (necessary, minimal)
}

/// A solver over the gate definitions in the cone of `hard` (asserted) and of each root of each
/// group of `guards`, with variables renumbered densely, each group guarded by a frozen selector
/// of its own; returns it and the selectors, in the order of `guards`. The gates are rebuilt from
/// the payload's wires, the gate set the bit-blast check accepts.
fn cone_solver(
    payload: &BitBlast<u32>,
    hard: &[Lit],
    guards: &[Vec<Lit>],
    mut stopped: impl FnMut() -> bool,
) -> Option<(Solver<NoTheory, HintSink>, Vec<Lit>)> {
    if stopped() {
        return None;
    }
    let mut wire_of_var = Vec::new();
    wire_of_var
        .try_reserve_exact(payload.num_vars as usize)
        .ok()?;
    wire_of_var.resize(payload.num_vars as usize, u32::MAX);
    for (wire, &var) in payload.var_of.iter().enumerate() {
        if stopped() {
            return None;
        }
        wire_of_var[var as usize] = u32::try_from(wire).unwrap();
    }
    let mut solver = Solver::new_with_certificate(NoTheory, HintSink);
    // Every solve here assumes one selector per guard: a restart that dropped those levels would
    // replay them all (a 65,248-root first solve took 384 s so, and 65 s keeping them).
    solver.keep_assumption_levels(true);
    let mut new_of: FxHashMap<u32, Var> = FxHashMap::default();
    let mut stack = Vec::new();
    for lit in hard.iter().chain(guards.iter().flatten()) {
        if stopped() {
            return None;
        }
        stack.try_reserve(1).ok()?;
        stack.push(lit.var().0);
    }
    let mut gates = Vec::new();
    while let Some(var) = stack.pop() {
        if stopped() {
            return None;
        }
        if new_of.contains_key(&var) {
            continue;
        }
        new_of.try_reserve(1).ok()?;
        new_of.insert(var, solver.new_var());
        if let Some(BitWire::And(left, right)) =
            payload.wires.get(wire_of_var[var as usize] as usize)
        {
            gates.try_reserve(1).ok()?;
            stack.try_reserve(2).ok()?;
            gates.push((var, *left, *right));
            stack.push(payload.var_of[left.wire as usize]);
            stack.push(payload.var_of[right.wire as usize]);
        }
    }
    let map = |lit: Lit| new_of[&lit.var().0].lit(lit.is_negated());
    let wire_lit = |wire: crate::certify::bitblast::WireLit| {
        new_of[&payload.var_of[wire.wire as usize]].lit(wire.negated)
    };
    for (z, left, right) in gates {
        if stopped() {
            return None;
        }
        let z = new_of[&z].pos();
        let (a, b) = (wire_lit(left), wire_lit(right));
        solver.add_clause(&[!z, a]);
        solver.add_clause(&[!z, b]);
        solver.add_clause(&[z, !a, !b]);
    }
    for &lit in hard {
        if stopped() {
            return None;
        }
        solver.add_clause(&[map(lit)]);
    }
    let mut selectors = Vec::new();
    selectors.try_reserve_exact(guards.len()).ok()?;
    for group in guards {
        if stopped() {
            return None;
        }
        let selector = solver.new_var();
        solver.freeze_var(selector);
        for &root in group {
            if stopped() {
                return None;
            }
            solver.add_clause(&[selector.neg(), map(root)]);
        }
        selectors.push(selector.pos());
    }
    Some((solver, selectors))
}

#[allow(clippy::disallowed_methods, reason = "R B118")]
fn hint_stopped(control: &CheckControl, deadline: Option<Instant>) -> bool {
    control.poll().is_err() || deadline.is_some_and(|at| Instant::now() >= at)
}

/// One hint solve's answer: the failed assumptions after unsat.
#[derive(Clone, Debug, Eq, PartialEq)]
enum Probe {
    Unsat(Vec<Lit>),
    Sat,
    Undecided,
}

fn solve(
    solver: &mut Solver<NoTheory, HintSink>,
    assumptions: &[Lit],
    control: &CheckControl,
    deadline: Option<Instant>,
) -> Probe {
    #[allow(clippy::disallowed_methods, reason = "R B118")]
    let mut stop = || control.poll().is_err() || deadline.is_some_and(|at| Instant::now() >= at);
    match solver.solve(assumptions, &mut stop) {
        SolveResult::Unsat => Probe::Unsat(solver.failed_assumptions().to_vec()),
        SolveResult::Sat => Probe::Sat,
        SolveResult::Unknown => Probe::Undecided,
    }
}

/// Whether the cone solver of `problem`'s hard roots and of `soft` roots `guarded` refutes them
/// all: the cone keeps every gate and hard unit the refutation needs.
#[cfg(test)]
pub(crate) fn cone_refutes(
    problem: &BvProblem,
    control: &CheckControl,
    soft: &dyn Fn(u32) -> bool,
    guarded: &[u32],
) -> bool {
    let budget = AigBudget::CONTROLLED;
    let compiled = compile_bv_with_limits(
        problem,
        &budget,
        &ComposeLimits::for_budget(&budget),
        control,
    )
    .unwrap();
    let payload = &compiled.payload;
    let mut hard = Vec::new();
    let mut guards = Vec::new();
    for (root, &(ordinal, ..)) in payload.roots.iter().zip(&compiled.manifest.roots) {
        if let BitRoot::Wire(wire) = root {
            let lit = Var(payload.var_of[wire.wire as usize]).lit(wire.negated);
            if !soft(ordinal) {
                hard.push(lit);
            } else if guarded.contains(&ordinal) {
                guards.push(vec![lit]);
            }
        }
    }
    let (mut solver, selectors) =
        cone_solver(payload, &hard, &guards, || hint_stopped(control, None)).unwrap();
    matches!(
        solve(&mut solver, &selectors, control, None),
        Probe::Unsat(_)
    )
}

#[cfg(test)]
#[path = "root_hint_tests.rs"]
mod tests;
