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

use std::collections::{HashMap, HashSet};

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

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Selection {
    Negated,
    Rare,
    Local,
    RareConstants,
    Conjecture,
}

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
        let lowering =
            Lowering::of_query_controlled(snapshot, control).map_err(LoopUnknown::Lowering)?;
        Ok(Self::from_lowering(snapshot, budget, lowering))
    }

    fn from_lowering(
        snapshot: &'s QuerySnapshot,
        budget: LoopBudget,
        mut lowering: Lowering,
    ) -> Self {
        lowering.limit_lemmas(budget.lemmas);
        Self {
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
        }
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
        if !self.lowering.observed_candidates
            && self.lowering.roots().len() >= 64
            && self.snapshot.config().logic == crate::query::Logic::Uf
        {
            let probe = control.within_work(1 << 25);
            let narrowed = self.witness_search(&probe);
            control
                .propagate_stop(&probe)
                .map_err(LoopOutcome::Stopped)?;
            if let Some(solve) = narrowed {
                *self = solve;
                return Ok(());
            }
        }
        while !self.round(control)? {
            let count = self.lowering.roots().len();
            let opening = self.search_passes == OPENING_PASSES;
            let conjecture = self.search_passes == OPENING_PASSES + 1 && count >= 256;
            let goal = self.search_passes == OPENING_PASSES + 2 && count >= 64;
            let local = self.search_passes == 2 * OPENING_PASSES
                && count >= 128
                && self.constructor_heads.is_empty();
            if (opening || local || conjecture || goal)
                && !self.lowering.observed_candidates
                && self.snapshot.config().logic == crate::query::Logic::Uf
            {
                let probe = control.within_work(if conjecture { 1 << 27 } else { 1 << 25 });
                let narrowed = if goal {
                    self.goal_search(&probe)
                } else if conjecture {
                    self.relevant_search(&probe, Selection::Conjecture)
                } else if opening && count < 64 {
                    self.constant_search(&probe)
                } else if opening && count < 256 {
                    self.relevant_search(&probe, Selection::RareConstants)
                } else if opening {
                    // A positive fact unrelated to the conjecture can make
                    // common library axioms look relevant. Spend at most
                    // half the same allowance on a negated-only seed.
                    let focused = probe.within_work(1 << 24);
                    let found = self.relevant_search(&focused, Selection::Negated);
                    probe
                        .propagate_stop(&focused)
                        .map_err(LoopOutcome::Stopped)?;
                    found.or_else(|| self.relevant_search(&probe, Selection::Rare))
                } else {
                    self.relevant_search(&probe, Selection::Local)
                };
                control
                    .propagate_stop(&probe)
                    .map_err(LoopOutcome::Stopped)?;
                if let Some(solve) = narrowed {
                    *self = solve;
                    break;
                }
            }
        }
        Ok(())
    }

    // Match over the ground facts before introducing Cartesian products.
    // Open constant definitions on demand to reach patterns spanning
    // several applications. Replay keeps all original facts and checks
    // the resulting instances independently of the matches.
    pub(crate) fn definition_search(
        snapshot: &'s QuerySnapshot,
        control: &CheckControl,
    ) -> Option<Self> {
        let view = snapshot.original_view().ok()?;
        if view.assertions().len() >= 64
            || super::preflight_query(snapshot, control).ok()?.may_help()
        {
            return None;
        }
        let budget = LoopBudget::default();
        let mut solve = Self::new_controlled(snapshot, budget, control).ok()?;
        if !solve.lowering.atoms.iter().any(|a| a.binders.len() >= 3) {
            return None;
        }
        let mut definitions = Vec::new();
        for root in solve.lowering.roots() {
            control.poll().ok()?;
            let Formula::Ground {
                operator: Operator::Equal,
                arguments,
                ..
            } = root
            else {
                continue;
            };
            let [a, b] = arguments.as_ref() else { continue };
            for (lhs, rhs) in [(a, b), (b, a)] {
                let Formula::Ground {
                    operator: Operator::Apply(name),
                    arguments,
                    ..
                } = lhs
                else {
                    continue;
                };
                if arguments.is_empty()
                    && matches!(rhs, Formula::Ground {operator: Operator::Apply(_),arguments,..} if !arguments.is_empty())
                {
                    super::reserve(&mut definitions, 1, control).ok()?;
                    definitions.push((*name, rhs.copy_with(control).ok()?));
                }
            }
        }
        if definitions.is_empty() {
            return None;
        }
        let mut first = solve.lowering.atoms.len();
        for _ in 0..budget.rounds.min(4) {
            let result = solve.lowering.match_closed_triggers_filtered(
                FIRST_ROUND_INSTANCES.min(budget.lemmas),
                None,
                &definitions,
                control,
            );
            let end = solve.lowering.atoms.len();
            for atom in first..end {
                solve
                    .lowering
                    .skolemize_with(super::AtomId(atom as u32), control)
                    .ok()?;
            }
            first = end;
            match result {
                Ok(0) | Err(Incomplete::Budget) => break,
                Ok(_) => {}
                Err(_) => return None,
            }
        }
        if solve.lowering.instances == 0 || !solve.round(control).ok()? {
            return None;
        }
        Some(solve)
    }

    // Try one round using only source constants. No coverage assumption:
    // a satisfiable or unfinished search leaves the ordinary rounds intact.
    pub(super) fn constant_search(&self, control: &CheckControl) -> Option<Self> {
        const MAX_INSTANCES: usize = 8192;
        let lowering = Lowering::of_query_controlled(self.snapshot, control).ok()?;
        let mut solve = Self::from_lowering(self.snapshot, self.budget, lowering);
        let mut terms = solve.lowering.ground_terms_with(control).ok()?;
        let constant = |value: &Formula| {
            matches!(value,
            Formula::Ground { arguments, .. } if arguments.is_empty())
        };
        for values in terms.values_mut() {
            control.poll().ok()?;
            values.retain(constant);
        }
        // Remove a redundant choice only while the other side of its
        // asserted equality is still available in this sort's inventory.
        for root in solve.lowering.roots() {
            control.poll().ok()?;
            let Formula::Ground {
                operator: Operator::Equal,
                arguments,
                ..
            } = root
            else {
                continue;
            };
            let [a @ Formula::Ground { sort, .. }, b] = arguments.as_ref() else {
                continue;
            };
            if !constant(a) || !constant(b) || a == b {
                continue;
            }
            if let Some(values) = terms.get_mut(sort) {
                if values.contains(b) {
                    values.retain(|term| term != a);
                }
            }
        }
        // Avoid building a large partial Cartesian product just to reject it.
        let mut left = MAX_INSTANCES.min(self.budget.lemmas);
        for atom in &solve.lowering.atoms {
            let mut count = 1usize;
            for sort in &atom.binders {
                control.poll().ok()?;
                count = count.saturating_mul(terms.get(sort).map_or(0, Vec::len));
            }
            left = left.checked_sub(count)?;
        }
        solve
            .lowering
            .instantiate_terms(&terms, MAX_INSTANCES, control)
            .ok()?;
        if solve.lowering.instances == 0 || !solve.round(control).ok()? {
            return None;
        }
        Some(solve)
    }

    // A denied existential may follow directly from rules producing
    // witnesses. Search those rules with the non-universal facts first.
    pub(super) fn witness_search(&self, control: &CheckControl) -> Option<Self> {
        use crate::term::quantified::{OriginalFormulaRef, OriginalKind};
        let view = self.snapshot.original_view().ok()?;
        if view.assumptions().len() != 0 {
            return None;
        }
        let mut selected = Vec::new();
        super::reserve(&mut selected, self.lowering.roots().len(), control).ok()?;
        let mut goal = false;
        let mut rule = false;
        for assertion in view.assertions() {
            control.poll().ok()?;
            let mut keep = true;
            if let OriginalFormulaRef::Syntax(id) = assertion.root {
                let node = view.node(id).ok()?;
                match (node.kind, node.arguments) {
                    (OriginalKind::Forall, &[body]) => {
                        let body = view.node(body).ok()?;
                        keep = matches!((body.kind, body.arguments),
                            (OriginalKind::Ground(Operator::Implies), &[_, rhs])
                            if view.node(rhs).ok()?.kind == OriginalKind::Exists);
                        rule |= keep;
                    }
                    (OriginalKind::Ground(Operator::Not), &[child]) => {
                        goal |= view.node(child).ok()?.kind == OriginalKind::Exists;
                    }
                    _ => {}
                }
            }
            selected.push(keep);
        }
        if !goal || !rule || selected.iter().all(|&keep| keep) {
            return None;
        }
        self.selected_search(control, &selected)
    }

    // Keep all ground facts, but limit the axiom vocabulary to the
    // negated ground goals and facts sharing at least two goal symbols.
    // A single common predicate can otherwise pull in the whole theory.
    pub(super) fn goal_search(&self, control: &CheckControl) -> Option<Self> {
        const MAX_ROOTS: usize = 64;
        const MAX_SYMBOLS: usize = 16;
        if self.snapshot.original_view().ok()?.assumptions().len() != 0 {
            return None;
        }
        let roots = self.lowering.roots();
        let mut selected = Vec::new();
        super::reserve(&mut selected, roots.len(), control).ok()?;
        let mut stack = Vec::new();
        let mut used = HashSet::new();
        let mut goal = HashSet::new();
        let mut facts = 0;
        for root in roots {
            used.clear();
            let ground = self
                .collect_symbols(root, &mut stack, &mut used, control)
                .ok()?;
            selected.push(ground);
            if ground {
                facts += 1;
                if facts >= MAX_ROOTS {
                    return None;
                }
                if matches!(
                    root,
                    Formula::Ground {
                        operator: Operator::Not,
                        ..
                    }
                ) {
                    goal.try_reserve(used.len()).ok()?;
                    goal.extend(used.iter().copied());
                    if goal.len() > MAX_SYMBOLS {
                        return None;
                    }
                }
            }
        }
        if goal.is_empty() {
            return None;
        }
        // Expand once, independently of assertion order.
        let mut active = HashSet::new();
        active.try_reserve(goal.len()).ok()?;
        active.extend(goal.iter().copied());
        for (&ground, root) in selected.iter().zip(roots) {
            if ground {
                used.clear();
                self.collect_symbols(root, &mut stack, &mut used, control)
                    .ok()?;
                if used.intersection(&goal).nth(1).is_some() {
                    active.try_reserve(used.len()).ok()?;
                    active.extend(used.iter().copied());
                    if active.len() > MAX_SYMBOLS {
                        return None;
                    }
                }
            }
        }
        let mut kept = facts;
        for (keep, root) in selected.iter_mut().zip(roots) {
            if !*keep {
                used.clear();
                self.collect_symbols(root, &mut stack, &mut used, control)
                    .ok()?;
                if used.is_subset(&active) {
                    *keep = true;
                    kept += 1;
                    if kept > MAX_ROOTS {
                        return None;
                    }
                }
            }
        }
        if kept == facts || kept == roots.len() {
            return None;
        }
        self.selected_search(control, &selected)
    }

    // Large axiom sets can bury the applications needed for the goal.
    // Try a fresh search over the vocabulary of the ground facts and
    // negated roots. Only the instance proposals change: certificate_with
    // still supplies every original assertion in its original position.
    pub(super) fn relevant_search(
        &self,
        control: &CheckControl,
        selection: Selection,
    ) -> Option<Self> {
        use crate::term::quantified::{OriginalFormulaRef, OriginalKind};
        let rare = selection != Selection::Local;
        let max_roots = match selection {
            Selection::Negated | Selection::RareConstants => 48,
            Selection::Conjecture => 24,
            Selection::Rare => 96,
            Selection::Local => 64,
        };
        let view = self.snapshot.original_view().ok()?;
        if view.assumptions().len() != 0 {
            return None;
        }
        let roots = self.lowering.roots();
        let mut selected = Vec::new();
        super::reserve(&mut selected, roots.len(), control).ok()?;
        let mut symbols = HashSet::new();
        let mut stack = Vec::new();
        let mut used = HashSet::new();
        let mut frequency = HashMap::<Declaration, usize>::new();
        let mut existential = false;
        let mut negated_universal = false;
        for (assertion, root) in view.assertions().zip(roots) {
            control.poll().ok()?;
            let mut seed = match assertion.root {
                OriginalFormulaRef::Ground(_) => true,
                OriginalFormulaRef::Syntax(id) => {
                    let node = view.node(id).ok()?;
                    existential |= node.kind == OriginalKind::Exists;
                    if selection == Selection::Conjecture
                        && node.kind == OriginalKind::Ground(Operator::Not)
                    {
                        let child = *node.arguments.first()?;
                        negated_universal |= view.node(child).ok()?.kind == OriginalKind::Forall;
                    }
                    node.ground_term.is_some()
                        || node.kind == OriginalKind::Ground(Operator::Not)
                        || (selection == Selection::RareConstants
                            && node.kind == OriginalKind::Exists)
                }
            };
            if rare {
                used.clear();
                // A syntax root can be quantifier-free without a mapped
                // ground term. Detect those facts during the frequency walk.
                let ground = self
                    .collect_symbols(root, &mut stack, &mut used, control)
                    .ok()?;
                if matches!(selection, Selection::Negated | Selection::Conjecture) {
                    // Lowering encodes an existential as a negated universal.
                    // Separate those hypotheses from source conjectures.
                    let negated = matches!(
                        root,
                        Formula::Ground {
                            operator: Operator::Not,
                            ..
                        }
                    );
                    seed = negated && (selection == Selection::Negated || seed);
                } else {
                    seed |= ground;
                }
                frequency.try_reserve(used.len()).ok()?;
                for &symbol in &used {
                    control.poll().ok()?;
                    *frequency.entry(symbol).or_default() += 1;
                }
                if seed {
                    symbols.try_reserve(used.len()).ok()?;
                    symbols.extend(used.iter().copied());
                }
            } else if seed {
                self.collect_symbols(root, &mut stack, &mut symbols, control)
                    .ok()?;
            }
            selected.push(seed);
        }
        let seeds = selected.iter().filter(|&&s| s).count();
        if (selection == Selection::Conjecture && !(existential && negated_universal))
            || (selection == Selection::RareConstants && !existential)
        {
            return None;
        }
        if seeds == 0 || seeds >= max_roots {
            return None;
        }
        let mut added = 0;
        for (keep, root) in selected.iter_mut().zip(roots) {
            if !*keep {
                used.clear();
                self.collect_symbols(root, &mut stack, &mut used, control)
                    .ok()?;
                // One SInE step allows new symbols if a goal symbol is
                // among the least frequent in this axiom. The later
                // local search stays entirely inside the goal vocabulary.
                let constant = |symbol| {
                    self.snapshot
                        .declaration(symbol)
                        .is_some_and(|sig| sig.arguments.is_empty())
                };
                let relevant = if selection == Selection::RareConstants {
                    used.iter()
                        .any(|&s| symbols.contains(&s) && frequency[&s] <= 4 && constant(s))
                } else if rare {
                    // New functions can connect goal predicates without
                    // introducing unrelated constants into tuple search.
                    if selection == Selection::Conjecture
                        && used.iter().any(|&s| !symbols.contains(&s) && constant(s))
                    {
                        continue;
                    }
                    let minimum = used.iter().map(|s| frequency[s]).min();
                    used.iter()
                        .any(|s| symbols.contains(s) && Some(frequency[s]) == minimum)
                } else {
                    used.is_subset(&symbols) && used.iter().copied().any(constant)
                };
                if relevant {
                    *keep = true;
                    added += 1;
                    if seeds + added > max_roots {
                        return None;
                    }
                }
            }
        }
        if added == 0 {
            return None;
        }
        self.selected_search(control, &selected)
    }

    fn selected_search(&self, control: &CheckControl, selected: &[bool]) -> Option<Self> {
        let lowering =
            Lowering::of_selected_query(self.snapshot, super::MAX_OWNED_NODES, control, |i| {
                selected[i]
            })
            .ok()?;
        let mut solve = Self::from_lowering(self.snapshot, self.budget, lowering);
        while !solve.round(control).ok()? {}
        Some(solve)
    }

    /// Return whether this root is quantifier-free.
    fn collect_symbols<'a>(
        &'a self,
        root: &'a Formula,
        stack: &mut Vec<&'a Formula>,
        symbols: &mut HashSet<Declaration>,
        control: &CheckControl,
    ) -> Result<bool, Incomplete> {
        let mut ground = true;
        super::reserve(stack, 1, control)?;
        stack.push(root);
        while let Some(term) = stack.pop() {
            control.poll().map_err(Incomplete::Stopped)?;
            match term {
                Formula::Ground {
                    operator,
                    arguments,
                    ..
                } => {
                    if let Operator::Apply(decl) = operator {
                        symbols
                            .try_reserve(1)
                            .map_err(|_| super::memory_stop(control))?;
                        symbols.insert(*decl);
                    }
                    super::reserve(stack, arguments.len(), control)?;
                    stack.extend(arguments);
                }
                Formula::Atom(id) => {
                    ground = false;
                    stack.push(&self.lowering.atoms()[super::index(*id)].body);
                }
                Formula::Forall { body, .. } => {
                    ground = false;
                    stack.push(body);
                }
                Formula::Bound { .. } | Formula::Witness { .. } => ground = false,
            }
        }
        Ok(ground)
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

    // A nested conclusion may need an outer term absent from the ground
    // inventory. Try shallow binary applications to constants and their
    // unary images. Keep the sort transitions acyclic and the batch small.
    fn seed_nested(&mut self, limit: usize, control: &CheckControl) -> Result<bool, Incomplete> {
        let snapshot = self.snapshot;
        if self.lowering.observed_candidates
            || !self.constructor_heads.is_empty()
            || snapshot.config().logic != crate::query::Logic::Uf
            || self.lowering.roots().len() >= 64
            || snapshot.live_declarations().len() > 64
        {
            return Ok(false);
        }
        let before = self.lowering.instances;
        for i in 0..self.lowering.roots().len() {
            let Formula::Atom(id) = self.lowering.roots()[i] else {
                continue;
            };
            let entry = &self.lowering.atoms[super::index(id)];
            let [target] = *entry.binders else { continue };
            let Formula::Ground {
                operator: Operator::Implies,
                arguments,
                ..
            } = &entry.body
            else {
                continue;
            };
            if !matches!(arguments.last(), Some(Formula::Forall { .. })) {
                continue;
            }
            for (head, sig) in snapshot.live_declarations() {
                control.poll().map_err(Incomplete::Stopped)?;
                let [left, right] = sig.arguments[..] else {
                    continue;
                };
                if sig.result != target
                    || left != right
                    || left == target
                    || left == snapshot.bool_sort()
                {
                    continue;
                }
                let mut terms = Vec::new();
                super::reserve(&mut terms, 8, control)?;
                for (constant, source) in snapshot.live_declarations() {
                    if !source.arguments.is_empty() {
                        continue;
                    }
                    let value = Formula::Ground {
                        operator: Operator::Apply(constant),
                        sort: source.result,
                        arguments: Box::default(),
                    };
                    if source.result == left {
                        terms.push(value);
                    } else if source.result != target {
                        for (map, unary) in snapshot.live_declarations() {
                            if unary.arguments == [source.result] && unary.result == left {
                                terms.push(Formula::Ground {
                                    operator: Operator::Apply(map),
                                    sort: left,
                                    arguments: super::formula_arguments(
                                        std::slice::from_ref(&value),
                                        control,
                                        |v| v.copy_with(control),
                                    )?,
                                });
                                if terms.len() == 8 {
                                    break;
                                }
                            }
                        }
                    }
                    if terms.len() == 8 {
                        break;
                    }
                }
                for a in &terms {
                    for b in &terms {
                        let term = Formula::Ground {
                            operator: Operator::Apply(head),
                            sort: target,
                            arguments: super::formula_arguments(&[a, b], control, |v| {
                                v.copy_with(control)
                            })?,
                        };
                        self.lowering
                            .instantiate_with(id, &[term], limit, control)?;
                        if self.lowering.instances - before == 8 {
                            return Ok(true);
                        }
                    }
                }
            }
        }
        Ok(self.lowering.instances > before)
    }

    /// Prefer constructor-trigger and model-guided instances; otherwise preserve trigger matching
    /// and enumeration. Every phase uses the same cumulative instance counter.
    fn add_lemmas(&mut self, round: usize, control: &CheckControl) -> Result<bool, Incomplete> {
        let mut instances = round_instances(round);
        if self.search_passes == 1 && self.seed_nested(instances, control)? {
            self.lowering.skolemize_all(control)?;
            return Ok(true);
        }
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
