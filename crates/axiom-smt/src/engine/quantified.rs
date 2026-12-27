//! Quantified formulas as atoms of the ground search.
//!
//! A captured query's assertions are lowered to a ground problem in which
//! every maximal quantified subformula is a Boolean atom. An existential is
//! first written as a negated universal (`exists x. F` as `not forall x. not
//! F`, with double negations removed), so a formula and its dual share one
//! atom and the ground search sees them as complementary literals. Because a
//! maximal quantified subformula of a closed formula is itself closed, every
//! atom is closed.
//!
//! Each atom `q = forall xs. F` contributes lemmas, both independent of the
//! polarity in which `q` occurs:
//! - one Skolem lemma `q or not F[ks]`, with a fresh constant per variable,
//!   which preserves satisfiability (if `q` is false, some values falsify
//!   `F`, and the constants may be them);
//! - one instance lemma `not q or F[ts]` per ground tuple `ts`, which is
//!   valid.
//!
//! A lemma's body is lowered in turn, so quantifiers nested inside an atom
//! become atoms of their own once their enclosing variables are substituted.
//! The ground problem is the lowered assertions with the lemmas: if it is
//! unsatisfiable, so is the query. If it is satisfiable, nothing follows, and
//! the method is incomplete.
//!
//! Instance tuples come from two selections, round by round, each up to a
//! stated instance budget; a spent budget leaves the lemmas added so far, all
//! sound.
//! - Trigger matching: each atom's triggers, inferred from its body, are
//!   matched against the closed applications of the roots and lemmas. The
//!   match is syntactic (no equality reasoning), and a variable that occurs
//!   twice binds one term.
//! - Enumeration: every tuple of the problem's ground terms, sort by sort (the
//!   Skolem constants included; a Boolean variable takes both constants).
//!   Tuples of older terms come first: level `n` holds the tuples whose
//!   youngest term is the `n`-th of its sort, across all atoms.

use std::collections::{HashMap, HashSet};
pub(crate) mod conflict;
#[cfg(any(test, feature = "certify"))]
pub(crate) mod finite_model;

use crate::check_control::{CheckControl, StopReason};
use crate::query::QuerySnapshot;
use crate::term::quantified::{OriginalFormulaRef, OriginalKind, OriginalNodeId};
use crate::term::{Operator, Sort, Term};

/// The deepest formula the lowering walks; deeper input is incomplete.
pub(crate) const MAX_DEPTH: usize = 512;

/// Owned expansion counts each occurrence of a shared source node.
const MAX_OWNED_NODES: usize = 8 << 20;

/// The aggregate ground view has the allowance of all accepted facts.
const GROUND_QUERY_NODES: u64 = 1 << 34;

/// A formula of the ground problem, before or after abstraction.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(crate) enum Formula {
    Ground {
        operator: Operator,
        sort: Sort,
        arguments: Box<[Formula]>,
    },
    /// A de Bruijn index into the enclosing binders; index zero is the
    /// innermost variable.
    Bound { index: u32, sort: Sort },
    /// A universal quantifier over `binders`, outermost first.
    Forall {
        binders: Box<[Sort]>,
        body: Box<Formula>,
    },
    /// A fresh Skolem constant.
    Witness { symbol: u32, sort: Sort },
    /// A quantified atom of the ground search.
    Atom(AtomId),
}

/// The enumeration level of a partial tuple: the youngest term position its
/// tuples may use, and whether that position is used yet.
#[derive(Clone, Copy)]
struct Level {
    level: usize,
    reached: bool,
}

/// What a lemma is: the Skolem lemma of an atom over its witnesses, or an
/// instance of it, the tuple outermost variable first.
#[derive(Debug)]
struct LemmaSource {
    atom: AtomId,
    tuple: Box<[Formula]>,
    skolem: bool,
}

/// The identity of a quantified atom.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) struct AtomId(pub(crate) u32);

/// Why the lowering stopped without a complete ground problem.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Incomplete {
    /// The query's original syntax cannot be read, or holds an open atom.
    Originals,
    /// A formula is deeper than the lowering walks.
    Depth,
    /// The instance budget is spent.
    Budget,
    /// The lemma budget is spent.
    Lemmas,
    Stopped(StopReason),
}

#[derive(Debug)]
pub(crate) struct AtomEntry {
    pub(crate) binders: Box<[Sort]>,
    pub(crate) body: Formula,
    skolemized: bool,
    instances: HashSet<Box<[Formula]>>,
    /// The trigger groups, once inferred: alternatives, each a set of
    /// patterns that together mention every variable of the block.
    #[cfg_attr(not(any(test, feature = "certify")), allow(dead_code))]
    triggers: Option<Vec<Vec<Formula>>>,
}

/// A partial match: the term bound to each variable of a block, by de Bruijn
/// index.
#[cfg_attr(not(any(test, feature = "certify")), allow(dead_code))]
type Binding = Vec<Option<Formula>>;

/// The ground problem of one captured query.
#[derive(Debug)]
pub(crate) struct Lowering {
    bool_sort: Sort,
    atoms: Vec<AtomEntry>,
    index: HashMap<(Box<[Sort]>, Formula), AtomId>,
    /// The sort of each Skolem constant, by symbol.
    witnesses: Vec<Sort>,
    /// The lowered assertions.
    roots: Vec<Formula>,
    /// The Skolem and instance lemmas, lowered.
    lemmas: Vec<Formula>,
    /// What each lemma is, in the lemmas' order.
    sources: Vec<LemmaSource>,
    instances: usize,
    observed_candidates: bool,
    /// The most lemmas, Skolem and instance, the lowering adds in all.
    lemma_budget: usize,
}

impl Lowering {
    #[cfg(test)]
    #[allow(dead_code)]
    pub(crate) fn ground_terms(&self) -> HashMap<Sort, Vec<Formula>> {
        self.ground_terms_with(&CheckControl::new(&crate::query::CheckLimits::default()))
            .expect("ground term storage available")
    }

    #[cfg(test)]
    #[allow(dead_code)]
    fn abstracted(&mut self, formula: Formula, depth: usize) -> Result<Formula, Incomplete> {
        self.abstracted_with(
            formula,
            depth,
            &CheckControl::new(&crate::query::CheckLimits::default()),
        )
    }
    /// Lower every assertion of `snapshot`'s original syntax, then every
    /// assumption of its check.
    #[cfg(test)]
    pub(crate) fn of_query(snapshot: &QuerySnapshot) -> Result<Self, Incomplete> {
        Self::of_query_controlled(
            snapshot,
            &CheckControl::new(&crate::query::CheckLimits::default()),
        )
    }

    pub(crate) fn of_query_controlled(
        snapshot: &QuerySnapshot,
        control: &CheckControl,
    ) -> Result<Self, Incomplete> {
        Self::of_query_with_budget(snapshot, MAX_OWNED_NODES, control)
    }

    fn of_query_with_budget(
        snapshot: &QuerySnapshot,
        nodes: usize,
        control: &CheckControl,
    ) -> Result<Self, Incomplete> {
        Self::of_selected_query(snapshot, nodes, control, |_| true)
    }

    fn of_selected_query(
        snapshot: &QuerySnapshot,
        nodes: usize,
        control: &CheckControl,
        selected: impl Fn(usize) -> bool,
    ) -> Result<Self, Incomplete> {
        control.poll().map_err(Incomplete::Stopped)?;
        let view = snapshot
            .original_view()
            .map_err(|_| Incomplete::Originals)?;
        let mut budget = ExpansionBudget::new(nodes);
        let mut lowering = Self {
            bool_sort: snapshot.bool_sort(),
            atoms: Vec::new(),
            index: HashMap::new(),
            witnesses: Vec::new(),
            roots: Vec::new(),
            lemmas: Vec::new(),
            sources: Vec::new(),
            instances: 0,
            observed_candidates: false,
            lemma_budget: usize::MAX,
        };
        for (position, assertion) in view.assertions().enumerate() {
            if !selected(position) {
                continue;
            }
            let formula = match assertion.root {
                OriginalFormulaRef::Syntax(node) => {
                    lowering.original(&view, node, 0, control, &mut budget)?
                }
                OriginalFormulaRef::Ground(term) => {
                    lowering.ground(snapshot, term, 0, control, &mut budget)?
                }
            };
            let root = lowering.abstracted_with(formula, 0, control)?;
            reserve(&mut lowering.roots, 1, control)?;
            lowering.roots.push(root);
        }
        for assumption in view.assumptions() {
            let formula = match assumption.root {
                OriginalFormulaRef::Syntax(node) => {
                    lowering.original(&view, node, 0, control, &mut budget)?
                }
                OriginalFormulaRef::Ground(term) => {
                    lowering.ground(snapshot, term, 0, control, &mut budget)?
                }
            };
            let root = lowering.abstracted_with(formula, 0, control)?;
            reserve(&mut lowering.roots, 1, control)?;
            lowering.roots.push(root);
        }
        Ok(lowering)
    }

    pub(crate) fn roots(&self) -> &[Formula] {
        &self.roots
    }

    pub(crate) fn lemmas(&self) -> &[Formula] {
        &self.lemmas
    }

    /// The lemmas produced by Skolemization (existential witnesses), in
    /// insertion order. Instance lemmas are excluded: matching against
    /// them can re-derive tuples that are already instantiated.
    pub(crate) fn skolem_lemmas(&self) -> impl Iterator<Item = &Formula> {
        self.lemmas
            .iter()
            .zip(&self.sources)
            .filter(|(_, source)| source.skolem)
            .map(|(lemma, _)| lemma)
    }

    /// Whether `tuple` was already instantiated for `atom`.
    pub(crate) fn has_instance(&self, atom: AtomId, tuple: &[Formula]) -> bool {
        self.atoms[index(atom)].instances.contains(tuple)
    }

    pub(crate) fn atom_count(&self) -> usize {
        self.atoms.len()
    }

    pub(crate) fn witness_sorts(&self) -> &[Sort] {
        &self.witnesses
    }

    pub(crate) fn atoms(&self) -> &[AtomEntry] {
        &self.atoms
    }

    /// Add at most `lemmas` lemmas in all; each is charged before it is
    /// added.
    pub(crate) fn limit_lemmas(&mut self, lemmas: usize) {
        self.lemma_budget = lemmas;
    }

    fn charge_lemma(&self) -> Result<(), Incomplete> {
        if self.lemmas.len() >= self.lemma_budget {
            return Err(Incomplete::Lemmas);
        }
        Ok(())
    }

    /// Skolemize every atom not yet Skolemized.
    pub(crate) fn skolemize_all(&mut self, control: &CheckControl) -> Result<(), Incomplete> {
        for atom in 0..self.atoms.len() {
            if !self.atoms[atom].skolemized {
                control.poll().map_err(Incomplete::Stopped)?;
                self.skolemize_with(AtomId(described(atom)), control)?;
            }
        }
        Ok(())
    }

    /// One round of trigger matching: Skolemize every atom not yet
    /// Skolemized, then instantiate each atom at every match of its triggers
    /// against the closed applications present at the start of the round.
    /// Returns the number of new instances.
    #[cfg_attr(not(any(test, feature = "certify")), allow(dead_code))]
    pub(crate) fn match_triggers(
        &mut self,
        budget: usize,
        control: &CheckControl,
    ) -> Result<usize, Incomplete> {
        self.skolemize_all(control)?;
        self.match_closed_triggers(budget, control)
    }

    /// Match existing closed applications without introducing Skolem witnesses.
    /// The caller can propose these instances before obtaining a ground model.
    pub(crate) fn match_closed_triggers(
        &mut self,
        budget: usize,
        control: &CheckControl,
    ) -> Result<usize, Incomplete> {
        self.match_closed_triggers_filtered(budget, None, &[], control)
    }

    #[cfg(any(test, feature = "certify"))]
    pub(crate) fn match_constructor_triggers(
        &mut self,
        heads: &[crate::term::Declaration],
        budget: usize,
        control: &CheckControl,
    ) -> Result<usize, Incomplete> {
        control.poll().map_err(Incomplete::Stopped)?;
        if heads.is_empty() || self.instances >= budget {
            return Ok(0);
        }
        self.skolemize_all(control)?;
        self.match_closed_triggers_filtered(budget, Some(heads), &[], control)
    }

    fn match_closed_triggers_filtered(
        &mut self,
        budget: usize,
        heads: Option<&[crate::term::Declaration]>,
        definitions: &[(crate::term::Declaration, Formula)],
        control: &CheckControl,
    ) -> Result<usize, Incomplete> {
        let before = self.instances;
        let applications = self.applications_with(control)?;
        for atom in 0..self.atoms.len() {
            let entry = &mut self.atoms[atom];
            if let Some(heads) = heads {
                if !mentions_application(&entry.body, heads, control)? {
                    continue;
                }
            }
            let width = entry.binders.len();
            if entry.triggers.is_none() {
                entry.triggers = Some(triggers(width, &entry.body, control)?);
            }
            let mut groups = Vec::new();
            let inferred = entry.triggers.as_ref().expect("inferred triggers");
            reserve(&mut groups, inferred.len(), control)?;
            for group in inferred {
                if let Some(heads) = heads {
                    let mut selected = false;
                    for pattern in group {
                        if mentions_application(pattern, heads, control)? {
                            selected = true;
                            break;
                        }
                    }
                    if !selected {
                        continue;
                    }
                }
                groups.push(formula_arguments(group, control, |term| {
                    term.copy_with(control)
                })?);
            }
            for group in groups {
                let mut binding = Vec::new();
                reserve(&mut binding, width, control)?;
                binding.resize_with(width, || None);
                let mut bindings = Vec::new();
                reserve(&mut bindings, 1, control)?;
                bindings.push(binding);
                for pattern in group.iter() {
                    let Formula::Ground {
                        operator: Operator::Apply(head),
                        ..
                    } = pattern
                    else {
                        continue;
                    };
                    let candidates = applications.get(head).map_or(&[][..], |c| &c[..]);
                    let mut joined = Vec::new();
                    for binding in &bindings {
                        for candidate in candidates {
                            control.poll().map_err(Incomplete::Stopped)?;
                            if let Some(extended) =
                                matched(pattern, candidate, binding, definitions, control)?
                            {
                                // A join wider than the instance budget is
                                // a spent budget.
                                if joined.len() >= budget {
                                    return Err(Incomplete::Budget);
                                }
                                reserve(&mut joined, 1, control)?;
                                joined.push(extended);
                            }
                        }
                    }
                    bindings = joined;
                }
                for binding in bindings {
                    // Outermost variable first: de Bruijn index `i` is
                    // position `width - 1 - i`.
                    let mut tuple = Vec::new();
                    reserve(&mut tuple, width, control)?;
                    for term in binding.into_iter().rev() {
                        let Some(term) = term else { break };
                        tuple.push(term);
                    }
                    if tuple.len() == width {
                        self.instantiate_with(AtomId(described(atom)), &tuple, budget, control)?;
                    }
                }
            }
        }
        Ok(self.instances - before)
    }

    /// The closed applications of the roots and lemmas, by declaration, in
    /// order of first occurrence.
    #[cfg_attr(not(any(test, feature = "certify")), allow(dead_code))]
    fn applications_with(
        &self,
        control: &CheckControl,
    ) -> Result<HashMap<crate::term::Declaration, Vec<Formula>>, Incomplete> {
        let mut seen = HashSet::new();
        let mut applications: HashMap<_, Vec<Formula>> = HashMap::new();
        let mut stack = Vec::new();
        for formula in self.roots.iter().chain(self.lemmas.iter()).rev() {
            reserve(&mut stack, 1, control)?;
            stack.push(formula);
        }
        while let Some(formula) = stack.pop() {
            control.poll().map_err(Incomplete::Stopped)?;
            if let Formula::Ground {
                operator,
                arguments,
                ..
            } = formula
            {
                if let Operator::Apply(declaration) = operator {
                    if !arguments.is_empty() && !seen.contains(formula) {
                        seen.try_reserve(1).map_err(|_| memory_stop(control))?;
                        seen.insert(formula);
                        append_formula(&mut applications, *declaration, formula, control)?;
                    }
                }
                reserve(&mut stack, arguments.len(), control)?;
                stack.extend(arguments.iter().rev());
            }
        }
        Ok(applications)
    }

    /// Run `rounds` rounds: Skolemize every atom not yet Skolemized, then
    /// instantiate every atom with every tuple of the ground terms present at
    /// the start of the round. Stops early when a round adds nothing.
    pub(crate) fn saturate(
        &mut self,
        rounds: usize,
        budget: usize,
        control: &CheckControl,
    ) -> Result<(), Incomplete> {
        for _ in 0..rounds {
            let before = self.lemmas.len();
            self.skolemize_all(control)?;
            let terms = self.ground_terms_with(control)?;
            self.instantiate_terms(&terms, budget, control)?;
            if self.lemmas.len() == before {
                break;
            }
        }
        Ok(())
    }

    /// Instantiate atoms over a caller-selected inventory, with the shared instance ceiling.
    pub(crate) fn instantiate_terms(
        &mut self,
        terms: &HashMap<Sort, Vec<Formula>>,
        budget: usize,
        control: &CheckControl,
    ) -> Result<(), Incomplete> {
        let levels = terms.values().map(Vec::len).max().unwrap_or(0);
        for level in 0..levels {
            for atom in 0..self.atoms.len() {
                let sorts = copied_values(&self.atoms[atom].binders, control)?;
                let mut tuple = Vec::new();
                reserve(&mut tuple, sorts.len(), control)?;
                let atom = AtomId(described(atom));
                let level = Level {
                    level,
                    reached: false,
                };
                self.instantiate_level(atom, &sorts, terms, &mut tuple, level, budget, control)?;
            }
        }
        Ok(())
    }

    /// Instantiate `atom` with every tuple that extends `tuple` over the first
    /// `level + 1` terms of each sort and uses term `level` of its sort at
    /// least once, so older terms are combined before younger ones.
    #[allow(clippy::too_many_arguments)]
    fn instantiate_level(
        &mut self,
        atom: AtomId,
        sorts: &[Sort],
        terms: &HashMap<Sort, Vec<Formula>>,
        tuple: &mut Vec<Formula>,
        level: Level,
        budget: usize,
        control: &CheckControl,
    ) -> Result<(), Incomplete> {
        let Some(&sort) = sorts.get(tuple.len()) else {
            if !level.reached {
                return Ok(());
            }
            control.poll().map_err(Incomplete::Stopped)?;
            return self.instantiate_with(atom, tuple, budget, control);
        };
        let candidates = terms.get(&sort).map_or(&[][..], |terms| &terms[..]);
        for (position, term) in candidates.iter().enumerate().take(level.level + 1) {
            reserve(tuple, 1, control)?;
            tuple.push(term.copy_with(control)?);
            let reached = Level {
                level: level.level,
                reached: level.reached || position == level.level,
            };
            let result =
                self.instantiate_level(atom, sorts, terms, tuple, reached, budget, control);
            tuple.pop();
            result?;
        }
        Ok(())
    }

    /// Add the Skolem lemma of `atom`: `atom or not body[ks]`, fresh `ks`.
    #[cfg(test)]
    #[allow(dead_code)]
    pub(crate) fn skolemize(&mut self, atom: AtomId) -> Result<(), Incomplete> {
        self.skolemize_with(
            atom,
            &CheckControl::new(&crate::query::CheckLimits::default()),
        )
    }

    fn skolemize_with(&mut self, atom: AtomId, control: &CheckControl) -> Result<(), Incomplete> {
        control.poll().map_err(Incomplete::Stopped)?;
        self.charge_lemma()?;
        let entry = &self.atoms[index(atom)];
        let mut witnesses = Vec::new();
        reserve(&mut witnesses, entry.binders.len(), control)?;
        for (offset, &sort) in entry.binders.iter().enumerate() {
            control.poll().map_err(Incomplete::Stopped)?;
            let symbol = described(self.witnesses.len() + offset);
            witnesses.push(Formula::Witness { symbol, sort });
        }
        let instance = substitute_with(&entry.body, &witnesses, 0, 0, control)?;
        reserve(&mut self.witnesses, witnesses.len(), control)?;
        reserve(&mut self.lemmas, 1, control)?;
        reserve(&mut self.sources, 1, control)?;
        let lemma = self.or(Formula::Atom(atom), self.not(instance));
        let lemma = self.abstracted_with(lemma, 0, control)?;
        for witness in &witnesses {
            let Formula::Witness { sort, .. } = witness else {
                unreachable!("Skolem witnesses are constants");
            };
            self.witnesses.push(*sort);
        }
        self.atoms[index(atom)].skolemized = true;
        self.lemmas.push(lemma);
        self.sources.push(LemmaSource {
            atom,
            tuple: witnesses.into(),
            skolem: true,
        });
        Ok(())
    }

    /// Add the instance lemma `not atom or body[ts]`, once per tuple; the
    /// tuple is given outermost variable first.
    #[cfg(test)]
    pub(crate) fn instantiate(
        &mut self,
        atom: AtomId,
        tuple: &[Formula],
        budget: usize,
    ) -> Result<(), Incomplete> {
        self.instantiate_with(
            atom,
            tuple,
            budget,
            &CheckControl::new(&crate::query::CheckLimits::default()),
        )
    }

    pub(crate) fn instantiate_with(
        &mut self,
        atom: AtomId,
        tuple: &[Formula],
        budget: usize,
        control: &CheckControl,
    ) -> Result<(), Incomplete> {
        control.poll().map_err(Incomplete::Stopped)?;
        let entry = &self.atoms[index(atom)];
        if entry.binders.len() != tuple.len() || entry.instances.contains(tuple) {
            return Ok(());
        }
        if self.instances >= budget {
            return Err(Incomplete::Budget);
        }
        self.charge_lemma()?;
        let instance = substitute_with(&entry.body, tuple, 0, 0, control)?;
        let stored_tuple = formula_arguments(tuple, control, |term| term.copy_with(control))?;
        let source_tuple = formula_arguments(tuple, control, |term| term.copy_with(control))?;
        self.atoms[index(atom)]
            .instances
            .try_reserve(1)
            .map_err(|_| memory_stop(control))?;
        reserve(&mut self.lemmas, 1, control)?;
        reserve(&mut self.sources, 1, control)?;
        let lemma = self.or(self.not(Formula::Atom(atom)), instance);
        let lemma = self.abstracted_with(lemma, 0, control)?;
        self.atoms[index(atom)].instances.insert(stored_tuple);
        self.instances += 1;
        self.lemmas.push(lemma);
        self.sources.push(LemmaSource {
            atom,
            tuple: source_tuple,
            skolem: false,
        });
        Ok(())
    }

    /// The requested sort inventories, bounded in first-occurrence order.
    fn ground_term_prefixes_with(
        &self,
        sorts: &[Sort],
        limit: usize,
        control: &CheckControl,
    ) -> Result<HashMap<Sort, Vec<Formula>>, Incomplete> {
        self.collect_ground_terms_with(Some(sorts), limit, control)
    }

    /// The two Boolean constants, and the closed terms of each uninterpreted
    /// sort in the problem (inside atom bodies too) in order of first
    /// occurrence.
    pub(crate) fn ground_terms_with(
        &self,
        control: &CheckControl,
    ) -> Result<HashMap<Sort, Vec<Formula>>, Incomplete> {
        self.collect_ground_terms_with(None, usize::MAX, control)
    }

    fn collect_ground_terms_with(
        &self,
        sorts: Option<&[Sort]>,
        limit: usize,
        control: &CheckControl,
    ) -> Result<HashMap<Sort, Vec<Formula>>, Incomplete> {
        control.poll().map_err(Incomplete::Stopped)?;
        let mut seen = HashSet::new();
        let mut terms: HashMap<Sort, Vec<Formula>> = HashMap::new();
        if limit == 0 || sorts.is_some_and(<[Sort]>::is_empty) {
            return Ok(terms);
        }
        let requested = |sort| sorts.is_none_or(|sorts| sorts.contains(&sort));
        let complete = |terms: &HashMap<Sort, Vec<Formula>>| {
            sorts.is_some_and(|sorts| {
                sorts
                    .iter()
                    .all(|sort| terms.get(sort).is_some_and(|terms| terms.len() >= limit))
            })
        };
        let constant = |value| Formula::Ground {
            operator: Operator::BoolConst(value),
            sort: self.bool_sort,
            arguments: Box::new([]),
        };
        if requested(self.bool_sort) {
            terms.try_reserve(1).map_err(|_| memory_stop(control))?;
            let mut booleans = Vec::new();
            reserve(&mut booleans, limit.min(2), control)?;
            booleans.extend([constant(true), constant(false)].into_iter().take(limit));
            terms.insert(self.bool_sort, booleans);
        }
        if complete(&terms) {
            return Ok(terms);
        }
        let mut stack = Vec::new();
        for formula in self
            .roots
            .iter()
            .chain(self.lemmas.iter())
            .chain(self.atoms.iter().map(|atom| &atom.body))
            .rev()
        {
            reserve(&mut stack, 1, control)?;
            stack.push(formula);
        }
        while let Some(formula) = stack.pop() {
            control.poll().map_err(Incomplete::Stopped)?;
            match formula {
                Formula::Ground {
                    sort, arguments, ..
                } => {
                    if *sort != self.bool_sort
                        && requested(*sort)
                        && terms.get(sort).map_or(0, Vec::len) < limit
                        && closed_with(formula, control)?
                        && !seen.contains(formula)
                    {
                        seen.try_reserve(1).map_err(|_| memory_stop(control))?;
                        seen.insert(formula);
                        append_formula(&mut terms, *sort, formula, control)?;
                        if complete(&terms) {
                            return Ok(terms);
                        }
                    }
                    reserve(&mut stack, arguments.len(), control)?;
                    stack.extend(arguments.iter().rev());
                }
                Formula::Witness { sort, .. } => {
                    if requested(*sort)
                        && terms.get(sort).map_or(0, Vec::len) < limit
                        && !seen.contains(formula)
                    {
                        seen.try_reserve(1).map_err(|_| memory_stop(control))?;
                        seen.insert(formula);
                        append_formula(&mut terms, *sort, formula, control)?;
                        if complete(&terms) {
                            return Ok(terms);
                        }
                    }
                }
                Formula::Forall { body, .. } => {
                    reserve(&mut stack, 1, control)?;
                    stack.push(body);
                }
                Formula::Bound { .. } | Formula::Atom(_) => {}
            }
        }
        for (symbol, &sort) in self.witnesses.iter().enumerate() {
            control.poll().map_err(Incomplete::Stopped)?;
            if requested(sort) && terms.get(&sort).is_none_or(Vec::is_empty) {
                let witness = Formula::Witness {
                    symbol: described(symbol),
                    sort,
                };
                append_formula(&mut terms, sort, &witness, control)?;
                if complete(&terms) {
                    break;
                }
            }
        }
        Ok(terms)
    }

    /// Replace each maximal quantifier of a closed formula by its atom.
    fn abstracted_with(
        &mut self,
        formula: Formula,
        depth: usize,
        control: &CheckControl,
    ) -> Result<Formula, Incomplete> {
        control.poll().map_err(Incomplete::Stopped)?;
        if depth > MAX_DEPTH {
            return Err(Incomplete::Depth);
        }
        Ok(match formula {
            Formula::Forall { binders, body } => {
                let key = (binders, *body);
                if let Some(&atom) = self.index.get(&key) {
                    return Ok(Formula::Atom(atom));
                }
                let atom = AtomId(described(self.atoms.len()));
                let binders = copied_values(&key.0, control)?;
                let body = copy_formula(
                    &key.1,
                    depth + 1,
                    control,
                    &mut ExpansionBudget::new(MAX_OWNED_NODES),
                )?;
                reserve(&mut self.atoms, 1, control)?;
                self.index
                    .try_reserve(1)
                    .map_err(|_| memory_stop(control))?;
                self.atoms.push(AtomEntry {
                    binders,
                    body,
                    skolemized: false,
                    instances: HashSet::new(),
                    triggers: None,
                });
                self.index.insert(key, atom);
                Formula::Atom(atom)
            }
            Formula::Ground {
                operator,
                sort,
                arguments,
            } => Formula::Ground {
                operator,
                sort,
                arguments: {
                    let mut lowered = Vec::new();
                    reserve(&mut lowered, arguments.len(), control)?;
                    for argument in arguments.into_vec() {
                        lowered.push(self.abstracted_with(argument, depth + 1, control)?);
                    }
                    lowered.into_boxed_slice()
                },
            },
            other => other,
        })
    }

    /// The original node as a formula, an existential written as a negated
    /// universal.
    fn original(
        &self,
        view: &crate::query::quantified::OriginalQueryView<'_>,
        node: OriginalNodeId,
        depth: usize,
        control: &CheckControl,
        budget: &mut ExpansionBudget,
    ) -> Result<Formula, Incomplete> {
        budget.node(control)?;
        if depth > MAX_DEPTH {
            return Err(Incomplete::Depth);
        }
        let node = view.node(node).map_err(|_| Incomplete::Originals)?;
        Ok(match node.kind {
            OriginalKind::Ground(operator) => {
                budget.children(node.arguments.len(), control)?;
                Formula::Ground {
                    operator,
                    sort: node.sort,
                    arguments: formula_arguments(node.arguments, control, |argument| {
                        self.original(view, *argument, depth + 1, control, budget)
                    })?,
                }
            }
            OriginalKind::Bound(index) => Formula::Bound {
                index,
                sort: node.sort,
            },
            OriginalKind::Forall | OriginalKind::Exists => {
                if node.kind == OriginalKind::Exists {
                    budget.node(control)?;
                    budget.node(control)?;
                }
                budget.children(1, control)?;
                let body = self.original(view, node.arguments[0], depth + 1, control, budget)?;
                let binders = copied_values(node.binders, control)?;
                let forall = |body| Formula::Forall {
                    binders,
                    body: Box::new(body),
                };
                if node.kind == OriginalKind::Forall {
                    forall(body)
                } else {
                    self.not(forall(self.not(body)))
                }
            }
        })
    }

    /// A captured ground term as a formula.
    fn ground(
        &self,
        snapshot: &QuerySnapshot,
        term: Term,
        depth: usize,
        control: &CheckControl,
        budget: &mut ExpansionBudget,
    ) -> Result<Formula, Incomplete> {
        budget.node(control)?;
        if depth > MAX_DEPTH {
            return Err(Incomplete::Depth);
        }
        let table = snapshot.term_table();
        let id = table.find(term).ok_or(Incomplete::Originals)?;
        let node = table.node(id);
        budget.children(table.args(id).len(), control)?;
        Ok(Formula::Ground {
            operator: node.operator,
            sort: node.sort,
            arguments: formula_arguments(table.args(id), control, |argument| {
                self.ground(
                    snapshot,
                    table.node(*argument).term,
                    depth + 1,
                    control,
                    budget,
                )
            })?,
        })
    }

    /// The negation of `formula`, a double negation removed.
    pub(crate) fn not(&self, formula: Formula) -> Formula {
        match formula {
            Formula::Ground {
                operator: Operator::Not,
                arguments,
                ..
            } if arguments.len() == 1 => arguments.into_vec().remove(0),
            formula => Formula::Ground {
                operator: Operator::Not,
                sort: self.bool_sort,
                arguments: Box::new([formula]),
            },
        }
    }

    fn or(&self, left: Formula, right: Formula) -> Formula {
        Formula::Ground {
            operator: Operator::Or,
            sort: self.bool_sort,
            arguments: Box::new([left, right]),
        }
    }
}

fn memory_stop(control: &CheckControl) -> Incomplete {
    Incomplete::Stopped(
        control
            .exhaust(crate::check_control::ResourceKind::Memory)
            .expect_err("allocation failure stops the check"),
    )
}

fn reserve<T>(
    values: &mut Vec<T>,
    additional: usize,
    control: &CheckControl,
) -> Result<(), Incomplete> {
    control.poll().map_err(Incomplete::Stopped)?;
    values
        .try_reserve_exact(additional)
        .map_err(|_| memory_stop(control))
}

fn copied_values<T: Copy>(values: &[T], control: &CheckControl) -> Result<Box<[T]>, Incomplete> {
    let mut copied = Vec::new();
    reserve(&mut copied, values.len(), control)?;
    for &value in values {
        control.poll().map_err(Incomplete::Stopped)?;
        copied.push(value);
    }
    Ok(copied.into_boxed_slice())
}

enum ExpansionRefusal {
    Memory,
    Originals,
}

struct ExpansionBudget {
    remaining: usize,
    refusal: ExpansionRefusal,
}

impl ExpansionBudget {
    fn new(nodes: usize) -> Self {
        Self {
            remaining: nodes,
            refusal: ExpansionRefusal::Memory,
        }
    }

    fn exhausted(&self, control: &CheckControl) -> Incomplete {
        match self.refusal {
            ExpansionRefusal::Memory => memory_stop(control),
            ExpansionRefusal::Originals => Incomplete::Originals,
        }
    }

    fn node(&mut self, control: &CheckControl) -> Result<(), Incomplete> {
        control.poll().map_err(Incomplete::Stopped)?;
        if self.remaining == 0 {
            return Err(self.exhausted(control));
        }
        self.remaining -= 1;
        Ok(())
    }

    fn children(&self, count: usize, control: &CheckControl) -> Result<(), Incomplete> {
        if count > self.remaining {
            return Err(self.exhausted(control));
        }
        Ok(())
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct Preflight {
    pub(crate) cost: usize,
    pub(crate) height: usize,
}

impl Preflight {
    #[cfg(test)]
    pub(crate) fn fits(&self) -> bool {
        self.cost <= MAX_OWNED_NODES
    }

    pub(crate) fn may_help(&self) -> bool {
        self.cost > MAX_OWNED_NODES
    }
}

#[cfg(test)]
pub(crate) fn preflight(
    snapshot: &QuerySnapshot,
    root: OriginalFormulaRef,
    control: &CheckControl,
) -> Result<Preflight, Incomplete> {
    control.poll().map_err(Incomplete::Stopped)?;
    let view = snapshot
        .original_view()
        .map_err(|_| Incomplete::Originals)?;
    let mut memo = HashMap::new();
    let mut visiting = HashSet::new();
    let (cost, height) =
        preflight_step(snapshot, &view, root, 0, control, &mut memo, &mut visiting)?;
    Ok(Preflight { cost, height })
}

fn preflight_query(
    snapshot: &QuerySnapshot,
    control: &CheckControl,
) -> Result<Preflight, Incomplete> {
    let view = snapshot
        .original_view()
        .map_err(|_| Incomplete::Originals)?;
    let mut memo = HashMap::new();
    let mut visiting = HashSet::new();
    let mut result = Preflight { cost: 0, height: 0 };
    for root in view
        .assertions()
        .map(|fact| fact.root)
        .chain(view.assumptions().map(|fact| fact.root))
    {
        let (cost, height) =
            preflight_step(snapshot, &view, root, 0, control, &mut memo, &mut visiting)?;
        result.cost = saturated_cost(result.cost, cost);
        result.height = result.height.max(height);
    }
    Ok(result)
}

fn preflight_step(
    snapshot: &QuerySnapshot,
    view: &crate::query::quantified::OriginalQueryView<'_>,
    reference: OriginalFormulaRef,
    depth: usize,
    control: &CheckControl,
    memo: &mut HashMap<OriginalFormulaRef, (usize, usize)>,
    visiting: &mut HashSet<OriginalFormulaRef>,
) -> Result<(usize, usize), Incomplete> {
    if depth > MAX_DEPTH {
        return Err(Incomplete::Depth);
    }
    control.poll().map_err(Incomplete::Stopped)?;
    if let Some(&entry) = memo.get(&reference) {
        if depth + entry.1 - 1 > MAX_DEPTH {
            return Err(Incomplete::Depth);
        }
        return Ok(entry);
    }
    visiting.try_reserve(1).map_err(|_| memory_stop(control))?;
    if !visiting.insert(reference) {
        // A captured node that references itself cannot be expanded.
        return Err(Incomplete::Originals);
    }
    let result = preflight_expand(snapshot, view, reference, depth, control, memo, visiting);
    visiting.remove(&reference);
    let (cost, height) = result?;
    memo.try_reserve(1).map_err(|_| memory_stop(control))?;
    memo.insert(reference, (cost, height));
    Ok((cost, height))
}

fn preflight_expand(
    snapshot: &QuerySnapshot,
    view: &crate::query::quantified::OriginalQueryView<'_>,
    reference: OriginalFormulaRef,
    depth: usize,
    control: &CheckControl,
    memo: &mut HashMap<OriginalFormulaRef, (usize, usize)>,
    visiting: &mut HashSet<OriginalFormulaRef>,
) -> Result<(usize, usize), Incomplete> {
    match reference {
        OriginalFormulaRef::Syntax(id) => {
            let node = view.node(id).map_err(|_| Incomplete::Originals)?;
            match node.kind {
                OriginalKind::Bound(_) => Ok((1, 1)),
                OriginalKind::Forall | OriginalKind::Exists => {
                    let weight = if node.kind == OriginalKind::Exists {
                        3
                    } else {
                        1
                    };
                    let body = node.arguments.first().ok_or(Incomplete::Originals)?;
                    let (body_cost, body_height) = preflight_step(
                        snapshot,
                        view,
                        OriginalFormulaRef::Syntax(*body),
                        depth + 1,
                        control,
                        memo,
                        visiting,
                    )?;
                    Ok((saturated_cost(weight, body_cost), 1 + body_height))
                }
                OriginalKind::Ground(_) => {
                    let mut cost = 1usize;
                    let mut height = 1usize;
                    for &argument in node.arguments {
                        let (child_cost, child_height) = preflight_step(
                            snapshot,
                            view,
                            OriginalFormulaRef::Syntax(argument),
                            depth + 1,
                            control,
                            memo,
                            visiting,
                        )?;
                        cost = saturated_cost(cost, child_cost);
                        height = height.max(1 + child_height);
                    }
                    Ok((cost, height))
                }
            }
        }
        OriginalFormulaRef::Ground(term) => {
            let node = snapshot.term(term).ok_or(Incomplete::Originals)?;
            let mut cost = 1usize;
            let mut height = 1usize;
            for argument_term in node.arguments.iter().copied() {
                let (child_cost, child_height) = preflight_step(
                    snapshot,
                    view,
                    OriginalFormulaRef::Ground(argument_term),
                    depth + 1,
                    control,
                    memo,
                    visiting,
                )?;
                cost = saturated_cost(cost, child_cost);
                height = height.max(1 + child_height);
            }
            Ok((cost, height))
        }
    }
}

fn saturated_cost(cost: usize, child: usize) -> usize {
    cost.saturating_add(child).min(MAX_OWNED_NODES + 1)
}

impl Formula {
    pub(crate) fn copy_with(&self, control: &CheckControl) -> Result<Self, Incomplete> {
        self.copy_with_budget(MAX_OWNED_NODES, control)
    }

    pub(crate) fn replace_witness_with(
        &self,
        symbol: u32,
        replacement: &Formula,
        control: &CheckControl,
    ) -> Result<Self, Incomplete> {
        self.replace_witness_with_budget(symbol, replacement, MAX_OWNED_NODES, control)
    }

    fn replace_witness_with_budget(
        &self,
        symbol: u32,
        replacement: &Formula,
        nodes: usize,
        control: &CheckControl,
    ) -> Result<Self, Incomplete> {
        copy_formula_with(
            self,
            0,
            control,
            &mut ExpansionBudget::new(nodes),
            Some((symbol, replacement)),
        )
    }

    fn copy_with_budget(&self, nodes: usize, control: &CheckControl) -> Result<Self, Incomplete> {
        copy_formula(self, 0, control, &mut ExpansionBudget::new(nodes))
    }
}

fn copy_formula(
    formula: &Formula,
    depth: usize,
    control: &CheckControl,
    budget: &mut ExpansionBudget,
) -> Result<Formula, Incomplete> {
    copy_formula_with(formula, depth, control, budget, None)
}

fn copy_formula_with(
    formula: &Formula,
    depth: usize,
    control: &CheckControl,
    budget: &mut ExpansionBudget,
    replacement: Option<(u32, &Formula)>,
) -> Result<Formula, Incomplete> {
    if let (Formula::Witness { symbol, .. }, Some((selected, value))) = (formula, replacement) {
        if *symbol == selected {
            return copy_formula(value, depth, control, budget);
        }
    }
    budget.node(control)?;
    if depth > MAX_DEPTH {
        return Err(Incomplete::Depth);
    }
    Ok(match formula {
        Formula::Ground {
            operator,
            sort,
            arguments,
        } => {
            budget.children(arguments.len(), control)?;
            Formula::Ground {
                operator: *operator,
                sort: *sort,
                arguments: formula_arguments(arguments, control, |child| {
                    copy_formula_with(child, depth + 1, control, budget, replacement)
                })?,
            }
        }
        Formula::Forall { binders, body } => Formula::Forall {
            binders: copied_values(binders, control)?,
            body: Box::new(copy_formula_with(
                body,
                depth + 1,
                control,
                budget,
                replacement,
            )?),
        },
        Formula::Bound { index, sort } => Formula::Bound {
            index: *index,
            sort: *sort,
        },
        Formula::Witness { symbol, sort } => Formula::Witness {
            symbol: *symbol,
            sort: *sort,
        },
        Formula::Atom(atom) => Formula::Atom(*atom),
    })
}

fn append_formula<K: Eq + std::hash::Hash>(
    inventory: &mut HashMap<K, Vec<Formula>>,
    key: K,
    formula: &Formula,
    control: &CheckControl,
) -> Result<(), Incomplete> {
    if !inventory.contains_key(&key) {
        inventory.try_reserve(1).map_err(|_| memory_stop(control))?;
    }
    let terms = inventory.entry(key).or_default();
    reserve(terms, 1, control)?;
    terms.push(formula.copy_with(control)?);
    Ok(())
}

fn formula_arguments<T>(
    arguments: &[T],
    control: &CheckControl,
    mut lower: impl FnMut(&T) -> Result<Formula, Incomplete>,
) -> Result<Box<[Formula]>, Incomplete> {
    let mut lowered = Vec::new();
    reserve(&mut lowered, arguments.len(), control)?;
    for argument in arguments {
        lowered.push(lower(argument)?);
    }
    Ok(lowered.into_boxed_slice())
}

/// `body` with the block's variables replaced by `tuple` (outermost variable
/// first), under `inner` binders inside the body. The tuple is closed, so an
/// inner variable keeps its index. An atom is closed, so a variable outside
/// its block cannot occur; one is refused, never shifted.
#[cfg(test)]
#[allow(dead_code)]
pub(crate) fn substitute(
    body: &Formula,
    tuple: &[Formula],
    inner: u32,
    depth: usize,
) -> Result<Formula, Incomplete> {
    substitute_with(
        body,
        tuple,
        inner,
        depth,
        &CheckControl::new(&crate::query::CheckLimits::default()),
    )
}

pub(crate) fn substitute_with(
    body: &Formula,
    tuple: &[Formula],
    inner: u32,
    depth: usize,
    control: &CheckControl,
) -> Result<Formula, Incomplete> {
    control.poll().map_err(Incomplete::Stopped)?;
    if depth > MAX_DEPTH {
        return Err(Incomplete::Depth);
    }
    Ok(match body {
        Formula::Bound { index, .. } => {
            if *index < inner {
                body.clone()
            } else {
                let outside = usize::try_from(index - inner).map_err(|_| Incomplete::Depth)?;
                tuple
                    .len()
                    .checked_sub(outside + 1)
                    .and_then(|position| tuple.get(position))
                    .ok_or(Incomplete::Originals)?
                    .copy_with(control)?
            }
        }
        Formula::Forall { binders, body } => Formula::Forall {
            binders: copied_values(binders, control)?,
            body: Box::new(substitute_with(
                body,
                tuple,
                inner
                    .checked_add(described(binders.len()))
                    .ok_or(Incomplete::Depth)?,
                depth + 1,
                control,
            )?),
        },
        Formula::Ground {
            operator,
            sort,
            arguments,
        } => Formula::Ground {
            operator: *operator,
            sort: *sort,
            arguments: formula_arguments(arguments, control, |argument| {
                substitute_with(argument, tuple, inner, depth + 1, control)
            })?,
        },
        Formula::Witness { .. } | Formula::Atom(_) => body.clone(),
    })
}

/// The trigger groups of a block of `width` variables with body `body`. A
/// candidate is an application outside every inner quantifier that mentions
/// a variable of the block. The candidates that mention every variable, less
/// those holding another such candidate, are alternative single triggers;
/// without one, the candidates mentioning most variables are taken greedily
/// into one group until every variable is mentioned. A block with no such
/// cover has no trigger.
#[cfg_attr(not(any(test, feature = "certify")), allow(dead_code))]
fn triggers(
    width: usize,
    body: &Formula,
    control: &CheckControl,
) -> Result<Vec<Vec<Formula>>, Incomplete> {
    let mut candidates: Vec<(&Formula, Vec<bool>, usize)> = Vec::new();
    let mut stack = Vec::new();
    reserve(&mut stack, 1, control)?;
    stack.push(body);
    while let Some(formula) = stack.pop() {
        control.poll().map_err(Incomplete::Stopped)?;
        let Formula::Ground {
            operator,
            arguments,
            ..
        } = formula
        else {
            continue;
        };
        reserve(&mut stack, arguments.len(), control)?;
        stack.extend(arguments.iter().rev());
        if !matches!(operator, Operator::Apply(_)) || arguments.is_empty() {
            continue;
        }
        let mentioned = variables(width, formula, control)?;
        if mentioned.iter().any(|&m| m) && !candidates.iter().any(|(c, _, _)| *c == formula) {
            reserve(&mut candidates, 1, control)?;
            candidates.push((formula, mentioned, candidates.len()));
        }
    }
    let mut covering = Vec::new();
    for (candidate, mentioned, _) in &candidates {
        control.poll().map_err(Incomplete::Stopped)?;
        if mentioned.iter().all(|&m| m) {
            reserve(&mut covering, 1, control)?;
            covering.push(*candidate);
        }
    }
    let mut minimal = Vec::new();
    for &outer in &covering {
        let mut contains_inner = false;
        for &inner in &covering {
            control.poll().map_err(Incomplete::Stopped)?;
            if inner != outer && contains(outer, inner, control)? {
                contains_inner = true;
                break;
            }
        }
        if !contains_inner {
            let mut group = Vec::new();
            reserve(&mut group, 1, control)?;
            group.push(outer.copy_with(control)?);
            reserve(&mut minimal, 1, control)?;
            minimal.push(group);
        }
    }
    if !minimal.is_empty() {
        return Ok(minimal);
    }
    candidates.sort_unstable_by_key(|(_, mentioned, position)| {
        (
            std::cmp::Reverse(mentioned.iter().filter(|&&m| m).count()),
            *position,
        )
    });
    let mut covered = Vec::new();
    reserve(&mut covered, width, control)?;
    covered.resize(width, false);
    let mut group = Vec::new();
    for (candidate, mentioned, _) in candidates {
        control.poll().map_err(Incomplete::Stopped)?;
        if mentioned.iter().zip(&covered).any(|(&m, &c)| m && !c) {
            for (c, m) in covered.iter_mut().zip(mentioned) {
                *c |= m;
            }
            reserve(&mut group, 1, control)?;
            group.push(candidate.copy_with(control)?);
        }
    }
    if covered.iter().all(|&c| c) {
        reserve(&mut minimal, 1, control)?;
        minimal.push(group);
        Ok(minimal)
    } else {
        Ok(Vec::new())
    }
}

fn mentions_application(
    formula: &Formula,
    heads: &[crate::term::Declaration],
    control: &CheckControl,
) -> Result<bool, Incomplete> {
    let mut stack = Vec::new();
    reserve(&mut stack, 1, control)?;
    stack.push(formula);
    while let Some(formula) = stack.pop() {
        control.poll().map_err(Incomplete::Stopped)?;
        if let Formula::Ground {
            operator,
            arguments,
            ..
        } = formula
        {
            if matches!(operator, Operator::Apply(head) if heads.contains(head)) {
                return Ok(true);
            }
            reserve(&mut stack, arguments.len(), control)?;
            stack.extend(arguments.iter());
        }
    }
    Ok(false)
}

/// Which variables of a block of `width` a term outside every inner
/// quantifier mentions, by de Bruijn index.
#[cfg_attr(not(any(test, feature = "certify")), allow(dead_code))]
fn variables(
    width: usize,
    term: &Formula,
    control: &CheckControl,
) -> Result<Vec<bool>, Incomplete> {
    let mut mentioned = Vec::new();
    reserve(&mut mentioned, width, control)?;
    mentioned.resize(width, false);
    let mut stack = Vec::new();
    reserve(&mut stack, 1, control)?;
    stack.push(term);
    while let Some(term) = stack.pop() {
        control.poll().map_err(Incomplete::Stopped)?;
        match term {
            Formula::Bound { index, .. } => {
                if let Some(m) = usize::try_from(*index)
                    .ok()
                    .and_then(|i| mentioned.get_mut(i))
                {
                    *m = true;
                }
            }
            Formula::Ground { arguments, .. } => {
                reserve(&mut stack, arguments.len(), control)?;
                stack.extend(arguments.iter());
            }
            Formula::Forall { .. } | Formula::Witness { .. } | Formula::Atom(_) => {}
        }
    }
    Ok(mentioned)
}

/// Whether `inner` is a subterm of `outer`.
#[cfg_attr(not(any(test, feature = "certify")), allow(dead_code))]
fn contains(outer: &Formula, inner: &Formula, control: &CheckControl) -> Result<bool, Incomplete> {
    let mut stack = Vec::new();
    reserve(&mut stack, 1, control)?;
    stack.push(outer);
    while let Some(term) = stack.pop() {
        control.poll().map_err(Incomplete::Stopped)?;
        if term == inner {
            return Ok(true);
        }
        if let Formula::Ground { arguments, .. } = term {
            reserve(&mut stack, arguments.len(), control)?;
            stack.extend(arguments.iter());
        }
    }
    Ok(false)
}

/// `binding` extended so that `pattern` under it is exactly `ground`, or
/// nothing. A variable already bound must be bound to the same term.
#[cfg_attr(not(any(test, feature = "certify")), allow(dead_code))]
fn matched(
    pattern: &Formula,
    ground: &Formula,
    binding: &Binding,
    definitions: &[(crate::term::Declaration, Formula)],
    control: &CheckControl,
) -> Result<Option<Binding>, Incomplete> {
    let mut copied = Vec::new();
    reserve(&mut copied, binding.len(), control)?;
    for term in binding {
        copied.push(
            term.as_ref()
                .map(|term| term.copy_with(control))
                .transpose()?,
        );
    }
    let mut binding = copied;
    let mut stack = Vec::new();
    reserve(&mut stack, 1, control)?;
    stack.push((pattern, ground));
    while let Some((pattern, ground)) = stack.pop() {
        control.poll().map_err(Incomplete::Stopped)?;
        // Open a constant only where the pattern demands an application.
        // Each expansion consumes a pattern level even for cyclic definitions.
        let ground = match (pattern, ground) {
            (
                Formula::Ground { arguments, .. },
                Formula::Ground {
                    operator: Operator::Apply(d),
                    arguments: args,
                    ..
                },
            ) if !arguments.is_empty() && args.is_empty() => definitions
                .iter()
                .find(|(name, _)| name == d)
                .map_or(ground, |(_, term)| term),
            _ => ground,
        };
        match (pattern, ground) {
            (Formula::Bound { index, .. }, _) => {
                let Some(slot) = usize::try_from(*index)
                    .ok()
                    .and_then(|index| binding.get_mut(index))
                else {
                    return Ok(None);
                };
                match slot {
                    Some(bound) if bound != ground => return Ok(None),
                    Some(_) => {}
                    None => *slot = Some(ground.copy_with(control)?),
                }
            }
            (
                Formula::Ground {
                    operator,
                    sort,
                    arguments,
                },
                Formula::Ground {
                    operator: other,
                    sort: other_sort,
                    arguments: other_arguments,
                },
            ) => {
                if operator != other
                    || sort != other_sort
                    || arguments.len() != other_arguments.len()
                {
                    return Ok(None);
                }
                reserve(&mut stack, arguments.len(), control)?;
                stack.extend(arguments.iter().zip(other_arguments.iter()));
            }
            (pattern, ground) => {
                if pattern != ground {
                    return Ok(None);
                }
            }
        }
    }
    Ok(Some(binding))
}

/// Whether `formula` has no bound variable at all (a term under a binder that
/// does not mention it is closed too).
fn closed_with(formula: &Formula, control: &CheckControl) -> Result<bool, Incomplete> {
    let mut stack = Vec::new();
    reserve(&mut stack, 1, control)?;
    stack.push(formula);
    while let Some(formula) = stack.pop() {
        control.poll().map_err(Incomplete::Stopped)?;
        match formula {
            Formula::Bound { .. } => return Ok(false),
            Formula::Ground { arguments, .. } => {
                reserve(&mut stack, arguments.len(), control)?;
                stack.extend(arguments.iter());
            }
            Formula::Forall { body, .. } => {
                reserve(&mut stack, 1, control)?;
                stack.push(body);
            }
            Formula::Witness { .. } | Formula::Atom(_) => {}
        }
    }
    Ok(true)
}

fn index(atom: AtomId) -> usize {
    usize::try_from(atom.0).unwrap_or(usize::MAX)
}

/// A count as an identity, saturated at the identity's width.
fn described(count: usize) -> u32 {
    u32::try_from(count).unwrap_or(u32::MAX)
}

#[path = "quantified_certificate.rs"]
mod certificate;

#[path = "quantified_solve.rs"]
#[cfg(any(test, feature = "certify"))]
mod solve;

#[cfg(any(test, feature = "certify"))]
pub(crate) use solve::{
    check_refutation, check_refutation_with_support, LoopBudget, LoopOutcome, LoopUnknown,
    QuantifiedSolve,
};

pub(crate) mod bit_vector;

#[cfg(test)]
#[path = "quantified_tests.rs"]
mod tests;
