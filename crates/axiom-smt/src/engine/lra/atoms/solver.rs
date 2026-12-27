use std::collections::{BTreeMap, BTreeSet};

#[path = "graph_solver.rs"]
mod graph_solver;

use crate::check_control::{CheckControl, StopReason};
use crate::exact::ExactRational;

use super::super::delta::rational;
use super::super::tableau::{self, BoundResult, CheckResult, Conflict, Mark};
use super::table::{Recipe, TableError};
use super::{AtomTable, Expression, Literal, Relation};

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Error {
    Table(TableError),
    Kernel(tableau::Error),
    PopBeyondRoot { requested: u32, available: usize },
    ModelUnavailable,
    UnknownExplanation(u32),
    UnknownProblemVariable(u32),
    Capacity,
}

impl From<TableError> for Error {
    fn from(error: TableError) -> Self {
        Self::Table(error)
    }
}
impl From<tableau::Error> for Error {
    fn from(error: tableau::Error) -> Self {
        Self::Kernel(error)
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Explanation {
    pub(crate) conflict: Conflict,
    pub(crate) clause: Vec<Literal>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum DifferenceIncomplete {
    UnsupportedBound,
    WorkBudget,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Check {
    Feasible,
    Conflict { key: u32, explanation: Explanation },
    SplitNeeded { clause: Vec<Literal> },
    Stopped(StopReason),
    Incomplete { pivot_budget: usize },
    DifferenceIncomplete(DifferenceIncomplete),
}

/// How a feasible check treats the asserted disequalities.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum DisequalityTest {
    /// Every asserted disequality is split, and one already split must not hold its value in the model.
    Model,
    /// Only a newly asserted disequality is split; one already split is left to its split's strict branches.
    SplitOnly,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Model {
    pub(crate) values: Vec<ExactRational>,
}

impl Model {
    pub(crate) fn evaluate(&self, expression: &Expression) -> Result<ExactRational, Error> {
        let mut value = expression.constant.clone();
        for (variable, coefficient) in &expression.terms {
            let index =
                usize::try_from(*variable).map_err(|_| Error::UnknownProblemVariable(*variable))?;
            let assigned = self
                .values
                .get(index)
                .ok_or(Error::UnknownProblemVariable(*variable))?;
            value = value.add(&coefficient.mul(assigned));
        }
        Ok(value)
    }
}

#[derive(Clone, Copy, Debug)]
struct Level {
    mark: Mark,
    trail_length: usize,
}

/// The table assigns dense literal IDs. Both signs can be asserted at once, so each
/// gets its own slot. Only grow after the recipe check has validated the ID.
#[derive(Clone, Debug, Default)]
pub(crate) struct Assertions {
    present: Vec<bool>,
    order: Vec<Literal>,
}

impl Assertions {
    pub(crate) fn contains(&self, literal: &Literal) -> bool {
        self.present
            .get(usize::try_from(literal.0).unwrap())
            .copied()
            .unwrap_or(false)
    }

    pub(crate) fn len(&self) -> usize {
        self.order.len()
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.order.is_empty()
    }

    pub(super) fn insert(&mut self, literal: Literal) {
        debug_assert!(!self.contains(&literal));
        let slot = usize::try_from(literal.0).unwrap();
        if slot >= self.present.len() {
            self.present.resize(slot + 1, false);
        }
        self.present[slot] = true;
        self.order.push(literal);
    }

    pub(super) fn drain_from(&mut self, start: usize) -> std::vec::Drain<'_, Literal> {
        for literal in &self.order[start..] {
            self.present[usize::try_from(literal.0).unwrap()] = false;
        }
        self.order.drain(start..)
    }

    #[cfg(test)]
    pub(super) fn iter(&self) -> std::slice::Iter<'_, Literal> {
        self.order.iter()
    }
}

#[cfg(test)]
impl FromIterator<Literal> for Assertions {
    fn from_iter<I: IntoIterator<Item = Literal>>(iter: I) -> Self {
        let mut asserted = Self::default();
        for literal in iter {
            asserted.insert(literal);
        }
        asserted
    }
}

/// Dense IDs from validated atom recipes. Iteration preserves the ascending
/// literal order used to choose the first outstanding model split.
#[derive(Clone, Debug, Default)]
struct LiteralSet(Vec<u64>);

impl LiteralSet {
    fn slot(literal: Literal) -> (usize, u64) {
        (
            usize::try_from(literal.0 / u64::BITS).unwrap(),
            1 << (literal.0 % u64::BITS),
        )
    }

    fn contains(&self, literal: Literal) -> bool {
        let (slot, bit) = Self::slot(literal);
        self.0.get(slot).is_some_and(|word| word & bit != 0)
    }

    fn insert(&mut self, literal: Literal) -> bool {
        let (slot, bit) = Self::slot(literal);
        if slot >= self.0.len() {
            self.0.resize(slot + 1, 0);
        }
        let absent = self.0[slot] & bit == 0;
        self.0[slot] |= bit;
        absent
    }

    fn remove(&mut self, literal: Literal) {
        let (slot, bit) = Self::slot(literal);
        if let Some(word) = self.0.get_mut(slot) {
            *word &= !bit;
        }
    }

    fn iter(&self) -> impl Iterator<Item = Literal> + '_ {
        self.0
            .iter()
            .copied()
            .enumerate()
            .flat_map(|(slot, mut bits)| {
                std::iter::from_fn(move || {
                    if bits == 0 {
                        return None;
                    }
                    let id = u32::try_from(slot).unwrap() * u64::BITS + bits.trailing_zeros();
                    bits &= bits - 1;
                    Some(Literal(id))
                })
            })
    }
}

#[derive(Clone, Debug)]
pub(crate) struct AtomSolver {
    table: AtomTable,
    asserted: Assertions,
    levels: Vec<Level>,
    splits: LiteralSet,
    /// The asserted literals whose recipe is a disequality.
    disequalities: LiteralSet,
    /// The asserted literals whose recipe is a false constant, with the tag of its contradiction.
    contradictions: BTreeMap<Literal, u32>,
    /// Asserted disequalities that may still lack a split, newest last.
    unsplit: Vec<Literal>,
    /// Whether a disequality is split only once the model takes its excluded value, rather than once asserted.
    lazy_disequalities: bool,
    explanations: Vec<Explanation>,
    feasible: bool,
    last_pivots: usize,
    difference: Option<Box<graph_solver::DifferenceState>>,
}

impl AtomSolver {
    fn conflict_key(index: usize) -> Result<u32, Error> {
        let key = u32::try_from(index).map_err(|_| Error::Capacity)?;
        // Keys stay below the plugin's cut and propagation reason tags.
        if key >= 1 << 29 {
            return Err(Error::Capacity);
        }
        Ok(key)
    }

    /// Splits each disequality only once a feasible final check's model takes its excluded value, as Z3 and Yices
    /// do, rather than once it is asserted: searches for models then branch on no strict side of a disequality the
    /// model already satisfies, while refutations get their case splits later.
    pub(crate) fn split_disequalities_lazily(&mut self) {
        self.lazy_disequalities = true;
        self.unsplit.clear();
    }

    pub(crate) fn new(mut table: AtomTable) -> Self {
        table.seal_rows();
        Self {
            table,
            asserted: Assertions::default(),
            levels: Vec::new(),
            splits: LiteralSet::default(),
            disequalities: LiteralSet::default(),
            contradictions: BTreeMap::new(),
            unsplit: Vec::new(),
            lazy_disequalities: false,
            explanations: Vec::new(),
            feasible: false,
            last_pivots: 0,
            difference: None,
        }
    }

    pub(crate) fn use_blands_rule(&mut self) {
        self.table.kernel.use_blands_rule();
    }

    /// Lets this solver, a private copy, add rows over the problem variables.
    pub(crate) fn unseal_rows(&mut self) {
        self.table.unseal_rows();
    }

    pub(crate) fn table(&self) -> &AtomTable {
        &self.table
    }

    pub(crate) fn integer_patch(
        &self,
        integer: &[bool],
        control: &CheckControl,
    ) -> Result<Option<Vec<ExactRational>>, StopReason> {
        if !self.feasible
            || self.difference.is_some()
            || integer.len() != usize::try_from(self.table.problem_variables()).unwrap()
        {
            return Ok(None);
        }
        self.table.kernel.integer_patch(integer, control)
    }
    pub(crate) fn asserted(&self) -> &Assertions {
        &self.asserted
    }
    pub(crate) fn assertion_order(&self) -> &[Literal] {
        &self.asserted.order
    }
    pub(crate) fn pivots(&self) -> usize {
        self.last_pivots
    }
    pub(crate) fn levels(&self) -> usize {
        self.levels.len()
    }

    /// New atoms may reuse prepared rows; a new linear form is refused after sealing.
    pub(crate) fn intern(
        &mut self,
        left: &Expression,
        relation: Relation,
        right: &Expression,
    ) -> Result<Literal, Error> {
        Ok(self.table.intern(left, relation, right)?)
    }

    pub(crate) fn intern_root(
        &mut self,
        left: &Expression,
        relation: Relation,
        right: &Expression,
    ) -> Result<Literal, Error> {
        assert_eq!(self.levels(), 0);
        self.table.unseal_rows();
        let result = self.table.intern(left, relation, right);
        self.table.seal_rows();
        Ok(result?)
    }

    pub(crate) fn assert(&mut self, literal: Literal) -> Result<(), Error> {
        if self.asserted.contains(&literal) {
            return Ok(());
        }
        let (bound_count, disequality, contradiction) = match self.table.recipe_for(literal)? {
            Recipe::Bounds(tags) => (tags.len(), false, None),
            Recipe::Disequality(_) => (0, true, None),
            Recipe::Constant {
                truth: false,
                contradiction,
            } => (0, false, *contradiction),
            Recipe::Constant { .. } => (0, false, None),
        };
        self.feasible = false;
        self.invalidate_difference_model();
        if disequality {
            self.disequalities.insert(literal);
            if !self.lazy_disequalities && !self.splits.contains(literal) {
                self.unsplit.push(literal);
            }
        }
        if let Some(tag) = contradiction {
            self.contradictions.insert(literal, tag);
        }
        for position in 0..bound_count {
            let Recipe::Bounds(tags) = self.table.recipe_for(literal)? else {
                unreachable!("bound assertion retains its recipe");
            };
            let tag = tags[position];
            if self.assert_difference_bound(tag) {
                continue;
            }
            let bound = self
                .table
                .bound(tag)
                .expect("recipe bound belongs to the table");
            let result = self.table.kernel.assert_bound(
                bound.variable.expect("nonconstant bound"),
                bound.side,
                bound.value.clone(),
                bound.strict,
                tag,
            )?;
            match result {
                BoundResult::Unchanged | BoundResult::Tightened | BoundResult::Infeasible(_) => {}
            }
        }
        self.asserted.insert(literal);
        Ok(())
    }

    /// The feasible end of a check at final effort: every asserted disequality is split, and one already split must
    /// not hold its value in the model. Under lazy disequalities an unsplit one the model satisfies stays unsplit.
    fn test_disequalities(&mut self) -> Result<Check, Error> {
        // One epsilon serves every split disequality of this check: the
        // table does not change until the check returns.
        let mut epsilon = None;
        for literal in self.disequalities.iter() {
            if !self.splits.contains(literal) {
                let Recipe::Disequality(normalized) = self.table.recipe_for(literal)?.clone()
                else {
                    unreachable!("a disequality literal has a disequality recipe");
                };
                if self.lazy_disequalities
                    && !self.model_takes_value(
                        &normalized.terms,
                        &normalized.value,
                        &mut epsilon,
                    )?
                {
                    continue;
                }
                self.splits.insert(literal);
                let clause = self.table.split(&normalized)?;
                return Ok(Check::SplitNeeded { clause });
            }
            // The split must be asserted through a strict branch before a model is complete.
            let normalized = self.table.atom_normalized(literal)?;
            if self.model_takes_value(&normalized.terms, &normalized.value, &mut epsilon)? {
                let normalized = normalized.clone();
                let clause = self.table.split(&normalized)?;
                return Ok(Check::SplitNeeded { clause });
            }
        }
        self.feasible = true;
        Ok(Check::Feasible)
    }

    /// The feasible end of a check below final effort: the newest asserted disequality without a split is split;
    /// otherwise the check is feasible. Nothing is evaluated.
    fn split_new_disequality(&mut self) -> Result<Check, Error> {
        while let Some(literal) = self.unsplit.pop() {
            if !self.asserted.contains(&literal) || !self.splits.insert(literal) {
                continue;
            }
            let Recipe::Disequality(normalized) = self.table.recipe_for(literal)?.clone() else {
                unreachable!("only disequalities wait for a split");
            };
            let clause = self.table.split(&normalized)?;
            return Ok(Check::SplitNeeded { clause });
        }
        self.feasible = true;
        Ok(Check::Feasible)
    }

    fn conflict(&mut self, conflict: Conflict) -> Result<Check, Error> {
        let clause = conflict
            .premises
            .iter()
            .map(|(tag, _)| {
                self.table
                    .bound(*tag)
                    .expect("kernel premise belongs to the table")
                    .literal
                    .complement()
            })
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        let explanation = Explanation { conflict, clause };
        let key = Self::conflict_key(self.explanations.len())?;
        self.explanations.push(explanation.clone());
        Ok(Check::Conflict { key, explanation })
    }

    pub(crate) fn check(
        &mut self,
        control: &CheckControl,
        pivot_budget: usize,
    ) -> Result<Check, Error> {
        self.check_with(control, pivot_budget, DisequalityTest::Model)
    }

    pub(crate) fn check_with(
        &mut self,
        control: &CheckControl,
        pivot_budget: usize,
        test: DisequalityTest,
    ) -> Result<Check, Error> {
        self.feasible = false;
        self.last_pivots = 0;
        if let Err(reason) = control.poll() {
            return Ok(Check::Stopped(reason));
        }
        if pivot_budget == 0 {
            return Ok(Check::Incomplete { pivot_budget });
        }
        let contradiction = self.contradictions.first_key_value().map(|(_, &tag)| tag);
        #[cfg(test)]
        assert_eq!(
            contradiction,
            self.contradiction_by_walk()?,
            "recorded false constant"
        );
        if let Some(tag) = contradiction {
            return self.conflict(Conflict {
                premises: vec![(tag, rational(1))],
            });
        }
        if let Some(result) = self.check_difference(control, test) {
            return result;
        }
        let result = self.table.kernel.check(control, pivot_budget);
        self.last_pivots = self.table.kernel.pivots();
        match result {
            CheckResult::Infeasible(conflict) => self.conflict(conflict),
            CheckResult::Stopped(reason) => Ok(Check::Stopped(reason)),
            CheckResult::Incomplete { pivot_budget } => Ok(Check::Incomplete { pivot_budget }),
            CheckResult::Feasible => match test {
                DisequalityTest::Model => self.test_disequalities(),
                DisequalityTest::SplitOnly => self.split_new_disequality(),
            },
        }
    }

    /// The contradiction a check found before the record: the first asserted literal whose recipe is a false
    /// constant.
    #[cfg(test)]
    fn contradiction_by_walk(&self) -> Result<Option<u32>, Error> {
        let mut asserted = self.asserted.order.clone();
        asserted.sort_unstable();
        for literal in asserted {
            if let Recipe::Constant {
                truth: false,
                contradiction: Some(tag),
            } = self.table.recipe_for(literal)?
            {
                return Ok(Some(*tag));
            }
        }
        Ok(None)
    }

    pub(crate) fn explain(&self, key: u32) -> Result<&Explanation, Error> {
        self.explanations
            .get(usize::try_from(key).map_err(|_| Error::UnknownExplanation(key))?)
            .ok_or(Error::UnknownExplanation(key))
    }

    pub(crate) fn push(&mut self) {
        self.push_difference();
        self.levels.push(Level {
            mark: self.table.kernel.mark(),
            trail_length: self.asserted.len(),
        });
    }

    pub(crate) fn pop(&mut self, levels: u32) -> Result<(), Error> {
        let count = usize::try_from(levels).map_err(|_| Error::PopBeyondRoot {
            requested: levels,
            available: self.levels.len(),
        })?;
        if count > self.levels.len() {
            return Err(Error::PopBeyondRoot {
                requested: levels,
                available: self.levels.len(),
            });
        }
        if count == 0 {
            return Ok(());
        }
        let keep = self.levels.len() - count;
        let level = self.levels[keep];
        self.table.kernel.backtrack_to(level.mark)?;
        self.restore_difference(keep);
        for literal in self.asserted.drain_from(level.trail_length) {
            self.disequalities.remove(literal);
            self.contradictions.remove(&literal);
        }
        self.levels.truncate(keep);
        self.feasible = false;
        Ok(())
    }

    /// The current symbolic assignment's preference for one arithmetic literal.
    pub(crate) fn preferred_phase(&self, literal: Literal) -> Option<bool> {
        if !self.feasible || self.uses_difference() {
            return None;
        }
        let (tags, negate) = match self.table.recipe_for(literal).ok()? {
            Recipe::Bounds(tags) => (tags, false),
            Recipe::Disequality(_) => {
                let Recipe::Bounds(tags) = self.table.recipe_for(literal.complement()).ok()? else {
                    return None;
                };
                (tags, true)
            }
            Recipe::Constant { .. } => return None,
        };
        let mut holds = true;
        for tag in tags {
            let bound = self.table.bound(*tag)?;
            holds &= self.table.kernel.bound_holds(
                bound.variable?,
                bound.side,
                &bound.value,
                bound.strict,
            )?;
        }
        Some(holds != negate)
    }

    pub(crate) fn model(&self) -> Result<Model, Error> {
        if !self.feasible {
            return Err(Error::ModelUnavailable);
        }
        if let Some(model) = self.difference_model() {
            return model;
        }
        let mut values = self.table.kernel.model()?;
        values.truncate(
            usize::try_from(self.table.problem_variables()).map_err(|_| Error::Capacity)?,
        );
        Ok(Model { values })
    }
}
