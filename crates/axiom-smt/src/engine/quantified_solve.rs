//! The quantified solve: lowering, ground search and lemma rounds under one
//! check control, and a refutation checked before it is an UNSAT.
//!
//! The ground problem is searched as a query of its own, the ground view: a
//! private session that holds a copy of each sort and declaration of the
//! user's query the problem uses, one Boolean constant per quantified atom and
//! one constant per Skolem witness. Nothing is declared in the user's session,
//! so no internal symbol reaches its symbol table, a model or a value.
//!
//! Round zero searches the lowered assertions alone. Later rounds prefer hinted
//! constructor triggers, then conflicting saved-model instances (joined by E-matched
//! ones after the opening passes), then unit-propagating and E-matched ones together,
//! then fall back to trigger matching and enumeration, and search again. A satisfiable ground problem decides nothing: the solve
//! goes on while its round and lemma budgets last, and otherwise answers unknown
//! with the budget it spent. A refuted ground problem is checked by the independent
//! quantified checker before it is an UNSAT: the lowering's lemmas are the
//! checker's steps, and the ground query of every accepted fact must be
//! certified UNSAT at the Full evidence level. A refused or unfinished check is
//! an unknown naming its verdict, never an UNSAT.

use std::collections::HashMap;

use super::conflict::Guidance;
use super::{Formula, Incomplete, Lowering, GROUND_QUERY_NODES, MAX_DEPTH};
use crate::certify::quantified::{
    InstanceBudget, QuantifiedChecker, QuantifiedRefutation, QuantifiedStep, StreamOutcome, Verdict,
};
use crate::check_control::{CheckControl, StopReason};
use crate::engine::encode::{self, EngineAnswer, EngineStats};
use crate::query::{CheckLimits, QuerySnapshot};
use crate::session::Session;
use crate::term::{Declaration, Operator, Sort, Term};

/// The instances the first lemma round may add; each later round may add
/// twice as many in all.
const FIRST_ROUND_INSTANCES: usize = 1000;

/// The rounds of a solve unless its caller bounds them: twelve doublings take
/// the instance bound past four million.
const DEFAULT_ROUNDS: usize = 12;

/// Bound guided and ordinary searches together, reserving one ordinary pass
/// in each group so productive guidance cannot starve matching.
const PASSES_PER_ROUND: usize = 8;

/// The passes in which false instances stand alone; later passes that find one also E-match.
const OPENING_PASSES: usize = 3;

/// A pass that finds false instances E-matches up to this fraction of its allowance.
const CONFLICT_EMATCH_SHARE: usize = 4;

/// The bounds of one quantified solve.
#[derive(Clone, Copy, Debug)]
pub(crate) struct LoopBudget {
    /// The lemma rounds after round zero.
    pub(crate) rounds: usize,
    /// The lemmas, Skolem and instance, added in all.
    pub(crate) lemmas: usize,
}

impl Default for LoopBudget {
    fn default() -> Self {
        Self {
            rounds: DEFAULT_ROUNDS,
            lemmas: round_instances(DEFAULT_ROUNDS),
        }
    }
}

/// The answer of a quantified solve. There is no SAT: a satisfiable ground
/// problem says nothing about the query.
#[derive(Debug)]
pub(crate) enum LoopOutcome {
    /// Refuted, and the refutation checked: the checker's artifact.
    Unsat(QuantifiedRefutation),
    Unknown(LoopUnknown),
    Stopped(StopReason),
}

/// Why a quantified solve has no UNSAT.
#[derive(Debug, PartialEq)]
pub(crate) enum LoopUnknown {
    /// The ground problem is satisfiable and the last round added no lemma:
    /// the method has nothing more to try.
    IncompleteReasoning,
    /// The ground problem is satisfiable after the last round the budget
    /// allows.
    RoundBudget,
    /// The ground problem is satisfiable with every lemma the budget allows.
    LemmaBudget,
    /// The query cannot be lowered, or its ground problem not searched.
    Lowering(Incomplete),
    /// The ground search gave neither answer.
    Search,
    /// The checker did not accept step `at`; the ground refutation is the
    /// step after the last lemma.
    Unchecked { at: usize, verdict: Verdict },
    /// The checker's stream ended without an artifact.
    Outcome(StreamOutcome),
}

/// One quantified solve of a captured query.
pub(crate) struct QuantifiedSolve<'s> {
    snapshot: &'s QuerySnapshot,
    lowering: Lowering,
    view: GroundView<'s>,
    budget: LoopBudget,
    /// The next fallback allowance; zero searches the lowered assertions alone.
    round: usize,
    conflict_passes: usize,
    search_passes: usize,
    constructor_heads: Vec<Declaration>,
    #[cfg(test)]
    searched_rounds: usize,
}

impl<'s> QuantifiedSolve<'s> {
    #[cfg(test)]
    pub(crate) fn new(
        snapshot: &'s QuerySnapshot,
        budget: LoopBudget,
    ) -> Result<Self, LoopUnknown> {
        Self::new_controlled(
            snapshot,
            budget,
            &CheckControl::new(&CheckLimits::default()),
        )
    }

    pub(crate) fn new_controlled(
        snapshot: &'s QuerySnapshot,
        budget: LoopBudget,
        control: &CheckControl,
    ) -> Result<Self, LoopUnknown> {
        let mut lowering =
            Lowering::of_query_controlled(snapshot, control).map_err(LoopUnknown::Lowering)?;
        lowering.limit_lemmas(budget.lemmas);
        Ok(Self {
            snapshot,
            lowering,
            view: GroundView::new(snapshot),
            budget,
            round: 0,
            conflict_passes: 0,
            search_passes: 0,
            constructor_heads: Vec::new(),
            #[cfg(test)]
            searched_rounds: 0,
        })
    }

    pub(crate) fn prefer_constructor_triggers(&mut self, heads: Vec<Declaration>) {
        self.constructor_heads = heads;
    }

    #[cfg(any(test, feature = "certify"))]
    pub(crate) fn prefer_observed_candidates(&mut self) {
        self.lowering.observed_candidates = true;
    }

    /// Search, then check the refutation.
    #[cfg(test)]
    pub(crate) fn run(&mut self, control: &CheckControl) -> LoopOutcome {
        if let Err(outcome) = self.search(control) {
            return outcome;
        }
        match self.steps_with(control) {
            Ok(steps) => check_refutation(self.snapshot, steps, control),
            Err(outcome) => outcome,
        }
    }

    /// Round after round until the ground problem is refuted, or the answer
    /// that ends the solve without a refutation.
    pub(crate) fn search(&mut self, control: &CheckControl) -> Result<(), LoopOutcome> {
        while !self.round(control)? {}
        Ok(())
    }

    /// One round; whether it refuted the ground problem. Its work polls the
    /// control: the lowering through formula copies and lemma walks, the engine in its search.
    pub(crate) fn round(&mut self, control: &CheckControl) -> Result<bool, LoopOutcome> {
        let round = self.round;
        self.round += 1;
        let mut spent = None;
        let mut added = 0;
        if round > 0 {
            self.search_passes += 1;
            let before = self.lowering.lemmas().len();
            match self.add_lemmas(round, control) {
                Ok(true) => {
                    self.round -= 1;
                    self.conflict_passes += 1;
                }
                Ok(false) => self.conflict_passes = 0,
                Err(Incomplete::Lemmas) => spent = Some(LoopUnknown::LemmaBudget),
                Err(Incomplete::Stopped(reason)) => return Err(LoopOutcome::Stopped(reason)),
                Err(incomplete) => return Err(unknown(LoopUnknown::Lowering(incomplete))),
            }
            added = self.lowering.lemmas().len() - before;
        }
        #[cfg(test)]
        {
            self.searched_rounds += 1;
        }
        match self.view.search(&self.lowering, control) {
            Ok(EngineAnswer::Unsat(_)) => Ok(true),
            Ok(EngineAnswer::Sat(_)) => {
                let reason = if let Some(spent) = spent {
                    spent
                } else if round > 0 && added == 0 {
                    LoopUnknown::IncompleteReasoning
                } else if self.round > self.budget.rounds
                    || self.search_passes >= self.budget.rounds.saturating_mul(PASSES_PER_ROUND)
                {
                    LoopUnknown::RoundBudget
                } else {
                    return Ok(false);
                };
                Err(unknown(reason))
            }
            Ok(EngineAnswer::Stopped(reason)) => Err(LoopOutcome::Stopped(reason)),
            Ok(_) => Err(unknown(LoopUnknown::Search)),
            Err(Incomplete::Stopped(reason)) => Err(LoopOutcome::Stopped(reason)),
            Err(incomplete) => Err(unknown(LoopUnknown::Lowering(incomplete))),
        }
    }

    /// Prefer constructor-trigger and model-guided instances; otherwise preserve trigger matching
    /// and enumeration. Every phase uses the same cumulative instance counter.
    fn add_lemmas(&mut self, round: usize, control: &CheckControl) -> Result<bool, Incomplete> {
        let mut instances = round_instances(round);
        if !self.constructor_heads.is_empty() && self.conflict_passes < PASSES_PER_ROUND - 1 {
            let before = self.lowering.instances;
            match self.lowering.match_constructor_triggers(
                &self.constructor_heads,
                instances,
                control,
            ) {
                Ok(_) | Err(Incomplete::Budget) => {}
                Err(incomplete) => return Err(incomplete),
            }
            if self.lowering.instances > before {
                return Ok(true);
            }
        }
        if let Some(model) = &self.view.model {
            if self.conflict_passes < PASSES_PER_ROUND - 1 {
                // A false instance refutes the model outright; otherwise unit-propagating and
                // E-matched instances, each up to the pass allowance, join one search, so neither
                // kind starves the other. Past the opening passes, E-matched instances join false
                // ones as well, up to a share of the allowance: false instances alone can keep
                // refuting each new model without ever covering the terms a refutation needs.
                if self.lowering.guided_instances(
                    model,
                    Guidance::Falsifying,
                    self.budget.lemmas,
                    instances,
                    control,
                )? > 0
                {
                    if self.search_passes > OPENING_PASSES {
                        self.lowering.ematch_instances(
                            model,
                            self.budget.lemmas,
                            (instances / CONFLICT_EMATCH_SHARE).max(1),
                            control,
                        )?;
                    }
                    return Ok(true);
                }
                let propagated = self.lowering.guided_instances(
                    model,
                    Guidance::Propagating,
                    self.budget.lemmas,
                    instances,
                    control,
                )?;
                let matched = self.lowering.ematch_instances(
                    model,
                    self.budget.lemmas,
                    instances,
                    control,
                )?;
                if propagated + matched > 0 {
                    return Ok(true);
                }
            }
        }
        while instances <= self.lowering.instances && self.round <= self.budget.rounds {
            control.poll().map_err(Incomplete::Stopped)?;
            instances = round_instances(self.round);
            self.round += 1;
        }
        match self.lowering.match_triggers(instances, control) {
            Ok(_) | Err(Incomplete::Budget) => {}
            Err(incomplete) => return Err(incomplete),
        }
        match self.lowering.saturate(1, instances, control) {
            Ok(()) | Err(Incomplete::Budget) => Ok(false),
            Err(incomplete) => Err(incomplete),
        }
    }

    /// The lowering's certificate: its original assertions, then its lemmas.
    #[cfg(test)]
    pub(crate) fn steps(&self) -> Result<Vec<QuantifiedStep>, LoopOutcome> {
        self.steps_with(&CheckControl::new(&CheckLimits::default()))
    }

    pub(crate) fn steps_with(
        &self,
        control: &CheckControl,
    ) -> Result<Vec<QuantifiedStep>, LoopOutcome> {
        self.lowering
            .certificate_with(self.snapshot, GROUND_QUERY_NODES, control)
            .map_err(|incomplete| match incomplete {
                Incomplete::Stopped(reason) => LoopOutcome::Stopped(reason),
                incomplete => unknown(LoopUnknown::Lowering(incomplete)),
            })
    }

    /// The rounds searched so far.
    #[cfg(test)]
    pub(crate) fn rounds(&self) -> usize {
        self.searched_rounds
    }

    #[cfg(test)]
    pub(crate) fn lowering(&self) -> &Lowering {
        &self.lowering
    }

    #[cfg(test)]
    pub(crate) fn view(&self) -> &GroundView<'s> {
        &self.view
    }
}

/// Check a refutation of `snapshot` with the independent quantified checker:
/// each step, then the ground query of every accepted fact, decided at the
/// Full evidence level and accepted only on the certificate of that decision.
pub(crate) fn check_refutation(
    snapshot: &QuerySnapshot,
    steps: Vec<QuantifiedStep>,
    control: &CheckControl,
) -> LoopOutcome {
    check_refutation_with_support(snapshot, steps, control, false).0
}

/// Checks the same refutation, optionally retaining original assertions used by its ground proof as a hint.
pub(crate) fn check_refutation_with_support(
    snapshot: &QuerySnapshot,
    steps: Vec<QuantifiedStep>,
    control: &CheckControl,
    support: bool,
) -> (LoopOutcome, Option<Vec<crate::session::AssertionId>>) {
    let mut hint = None;
    let outcome = check_refutation_inner(snapshot, steps, control, support, &mut hint);
    (outcome, hint)
}

fn check_refutation_inner(
    snapshot: &QuerySnapshot,
    steps: Vec<QuantifiedStep>,
    control: &CheckControl,
    support: bool,
    hint: &mut Option<Vec<crate::session::AssertionId>>,
) -> LoopOutcome {
    let mut checker = QuantifiedChecker::new(snapshot);
    let budget = InstanceBudget::default();
    let mut facts = Vec::new();
    let count = steps.len();
    for (at, step) in steps.into_iter().enumerate() {
        match checker.step(step, &budget, control) {
            Ok(fact) => facts.extend(fact),
            Err(verdict) => return unchecked(at, verdict),
        }
    }
    let whole = InstanceBudget {
        nodes: GROUND_QUERY_NODES,
    };
    let ground = match checker.ground_query(&facts, &whole, control) {
        Ok(ground) => ground,
        Err(verdict) => return unchecked(count, verdict),
    };
    let mut stats = EngineStats::default();
    let (_, certificate, used) = if support {
        encode::solve_fully_checked_with_support(ground.snapshot(), control, &mut stats, true)
    } else {
        let (answer, certificate) =
            encode::solve_fully_checked(ground.snapshot(), control, &mut stats);
        (answer, certificate, None)
    };
    if let Err(verdict) = checker.ground_refuted(&ground, &certificate) {
        return unchecked(count, verdict);
    }
    match checker.finalize() {
        Ok(refutation) => {
            *hint = used.map(|used| {
                let used: crate::engine::hash::FxHashSet<_> = used.into_iter().collect();
                snapshot
                    .assertions()
                    .iter()
                    .zip(ground.snapshot().assertions())
                    .filter(|(_, ground)| used.contains(&ground.id))
                    .map(|(original, _)| original.id)
                    .collect()
            });
            LoopOutcome::Unsat(refutation)
        }
        Err(outcome) => unknown(LoopUnknown::Outcome(outcome)),
    }
}

fn unknown(reason: LoopUnknown) -> LoopOutcome {
    LoopOutcome::Unknown(reason)
}

/// A step the checker did not accept: a stop is a stop, anything else an
/// unknown naming the verdict.
fn unchecked(at: usize, verdict: Verdict) -> LoopOutcome {
    match verdict {
        Verdict::Stopped(reason) => LoopOutcome::Stopped(reason),
        verdict => unknown(LoopUnknown::Unchecked { at, verdict }),
    }
}

/// The instances rounds one to `round` may add in all.
fn round_instances(round: usize) -> usize {
    u32::try_from(round)
        .ok()
        .and_then(|round| 1usize.checked_shl(round))
        .map_or(usize::MAX, |factor| {
            FIRST_ROUND_INSTANCES.saturating_mul(factor)
        })
}

/// The ground problem of a quantified solve as a private query. Lemmas only
/// grow, so each search asserts what is new.
pub(crate) struct GroundView<'s> {
    snapshot: &'s QuerySnapshot,
    session: Session,
    sorts: HashMap<Sort, Sort>,
    declarations: HashMap<Declaration, Declaration>,
    witnesses: Vec<Term>,
    atoms: Vec<Term>,
    /// The names of the view's own declarations, in order.
    names: Vec<String>,
    asserted: usize,
    model: Option<super::conflict::Model>,
}

impl<'s> GroundView<'s> {
    #[cfg(test)]
    pub(super) fn take_model(&mut self) -> super::conflict::Model {
        self.model
            .take()
            .expect("satisfying ground view has a model")
    }

    pub(crate) fn new(snapshot: &'s QuerySnapshot) -> Self {
        Self {
            snapshot,
            session: Session::new(),
            sorts: HashMap::new(),
            declarations: HashMap::new(),
            witnesses: Vec::new(),
            atoms: Vec::new(),
            names: Vec::new(),
            asserted: 0,
            model: None,
        }
    }

    /// Assert what the lowering added since the last search, and decide the
    /// ground problem with the owned engine.
    pub(crate) fn search(
        &mut self,
        lowering: &Lowering,
        control: &CheckControl,
    ) -> Result<EngineAnswer, Incomplete> {
        while self.witnesses.len() < lowering.witness_sorts().len() {
            let sort = lowering.witness_sorts()[self.witnesses.len()];
            let name = format!("k{}", self.witnesses.len());
            let witness = self.constant(name, sort)?;
            self.witnesses.push(witness);
        }
        while self.atoms.len() < lowering.atom_count() {
            let name = format!("q{}", self.atoms.len());
            let atom = self.constant(name, self.snapshot.bool_sort())?;
            self.atoms.push(atom);
        }
        let added: Vec<&Formula> = lowering
            .roots()
            .iter()
            .chain(lowering.lemmas())
            .skip(self.asserted)
            .collect();
        for formula in added {
            let term = self.term(formula, 0)?;
            self.session
                .assert(term, None)
                .map_err(|_| Incomplete::Originals)?;
            self.asserted += 1;
        }
        let snapshot = self
            .session
            .prepare_query(&[], CheckLimits::default())
            .map_err(|_| Incomplete::Originals)?;
        self.model = None;
        let mut answer =
            encode::solve_for_quantified_ground(&snapshot, control, &mut EngineStats::default());
        if let EngineAnswer::Sat(candidate) = &mut answer {
            let export = candidate.ground_export.take();
            if candidate.reconstruct(&snapshot).is_ok() {
                if let Some(export) = export {
                    let [export] = *export;
                    self.model = Some(super::conflict::Model::from_ground(
                        &snapshot,
                        candidate.values_for_conflict(),
                        export,
                        &self.declarations,
                        &self.witnesses,
                        &self.atoms,
                        control,
                    )?);
                }
            }
        }
        Ok(answer)
    }

    /// The names the view declared in its own session.
    #[cfg(test)]
    pub(crate) fn names(&self) -> &[String] {
        &self.names
    }

    fn sort(&mut self, sort: Sort) -> Result<Sort, Incomplete> {
        if sort == self.snapshot.bool_sort() {
            return Ok(self.session.bool_sort());
        }
        if let Some(&mapped) = self.sorts.get(&sort) {
            return Ok(mapped);
        }
        let name = format!("s{}", self.sorts.len());
        let mapped = self
            .session
            .declare_sort(&name)
            .map_err(|_| Incomplete::Originals)?;
        self.names.push(name);
        self.sorts.insert(sort, mapped);
        Ok(mapped)
    }

    fn declare(
        &mut self,
        name: String,
        arguments: &[Sort],
        result: Sort,
    ) -> Result<Declaration, Incomplete> {
        let arguments = arguments
            .iter()
            .map(|&sort| self.sort(sort))
            .collect::<Result<Vec<_>, _>>()?;
        let result = self.sort(result)?;
        let declaration = self
            .session
            .declare(&name, &arguments, result)
            .map_err(|_| Incomplete::Originals)?;
        self.names.push(name);
        Ok(declaration)
    }

    fn constant(&mut self, name: String, sort: Sort) -> Result<Term, Incomplete> {
        let declaration = self.declare(name, &[], sort)?;
        self.session
            .apply(declaration, &[])
            .map_err(|_| Incomplete::Originals)
    }

    fn declaration(&mut self, declaration: Declaration) -> Result<Declaration, Incomplete> {
        if let Some(&mapped) = self.declarations.get(&declaration) {
            return Ok(mapped);
        }
        let view = self
            .snapshot
            .declaration(declaration)
            .ok_or(Incomplete::Originals)?;
        let (arguments, result) = (view.arguments.to_vec(), view.result);
        let name = format!("f{}", self.declarations.len());
        let mapped = self.declare(name, &arguments, result)?;
        self.declarations.insert(declaration, mapped);
        Ok(mapped)
    }

    /// A lowered formula as a term of the view's session.
    fn term(&mut self, formula: &Formula, depth: usize) -> Result<Term, Incomplete> {
        if depth > MAX_DEPTH {
            return Err(Incomplete::Depth);
        }
        match formula {
            Formula::Ground {
                operator,
                arguments,
                ..
            } => {
                let arguments = arguments
                    .iter()
                    .map(|argument| self.term(argument, depth + 1))
                    .collect::<Result<Vec<_>, _>>()?;
                match operator {
                    Operator::Apply(declaration) => {
                        let mapped = self.declaration(*declaration)?;
                        self.session.apply(mapped, &arguments)
                    }
                    operator => self.session.construct(*operator, &arguments),
                }
                .map_err(|_| Incomplete::Originals)
            }
            Formula::Witness { symbol, .. } => usize::try_from(*symbol)
                .ok()
                .and_then(|symbol| self.witnesses.get(symbol))
                .copied()
                .ok_or(Incomplete::Originals),
            Formula::Atom(atom) => usize::try_from(atom.0)
                .ok()
                .and_then(|atom| self.atoms.get(atom))
                .copied()
                .ok_or(Incomplete::Originals),
            // A lowered formula holds no binder outside an atom.
            Formula::Bound { .. } | Formula::Forall { .. } => Err(Incomplete::Originals),
        }
    }
}
