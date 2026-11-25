//! Independent matcher for the array-axiom instances an eager `QF_AX` to
//! `QF_UF` reduction adds. Given the original assertion terms (and the
//! temporary-assumption terms) and the final assertion list, accept exactly
//! when every original survives unchanged and every other final assertion is
//! one instance of the three array axioms built over a single role, with a
//! fresh witness where the axiom is only equisatisfiable.
//!
//! The matcher reads only the two term lists and the role table; it trusts no
//! producer manifest and no class tag. It is the whole-problem check that
//! turns the reduction's `unsat` into something the `QF_UF` certificate
//! already covers.
//!
//! WITNESS ARGUMENT. Take any model of the originals in the theory of arrays.
//! Every read-over-write instance (same index, other index) holds in it no
//! matter what its terms denote, so those two shapes need no freshness. No
//! extensionality instance's arrays mention a witness (rule c below), so each
//! instance's two array values are fixed by the model of the originals alone.
//! Give each witness, independently, an index where its two arrays differ if
//! they differ and any index otherwise: then every extensionality instance
//! holds. Hence the final assertions have a model whenever the originals do,
//! so an `unsat` of the final set is an `unsat` of the originals. Nothing
//! about the originals' shape enters this direction, so no original term is
//! refused; the originals are checked only for the presence of a witness.
//!
//! A witness is a constant of the role's index sort that (a) occurs in no
//! original assertion or assumption, (b) is the bare witness of exactly one
//! extensionality instance, and (c) occurs in the array terms of no
//! extensionality instance. It may occur anywhere inside a read-over-write
//! instance: those are valid for every term, so the extra constraint cannot
//! break the lifting argument.

use crate::check_control::{CheckControl, StopReason};
use crate::term::{Context, Declaration, Operator, Sort, Term, TermView};

use super::hash::{IdHashMap as HashMap, IdHashSet as HashSet};

/// How many term reads elapse between two stop polls; mirrors the checked
/// evaluator's cadence.
const POLL_INTERVAL: usize = 1024;

/// One array role: the declared array sort and the select and store symbols
/// over it. Declarations are fresh by identity, so the symbols, not display
/// names, key every lookup.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ArrayRole {
    pub array_sort: Sort,
    pub index_sort: Sort,
    pub element_sort: Sort,
    pub select: Declaration,
    pub store: Declaration,
}

/// The roles an instance may be built over. Every select symbol, store symbol,
/// and array sort keys exactly one role.
#[derive(Clone, Debug)]
pub struct RoleTable {
    roles: Vec<ArrayRole>,
    select_of: HashMap<Declaration, usize>,
    store_of: HashMap<Declaration, usize>,
    array_of: HashMap<Sort, usize>,
}

impl RoleTable {
    pub fn new(roles: Vec<ArrayRole>) -> Self {
        let mut select_of = HashMap::default();
        let mut store_of = HashMap::default();
        let mut array_of = HashMap::default();
        for (index, role) in roles.iter().enumerate() {
            select_of.insert(role.select, index);
            store_of.insert(role.store, index);
            array_of.insert(role.array_sort, index);
        }
        Self {
            roles,
            select_of,
            store_of,
            array_of,
        }
    }

    pub fn roles(&self) -> &[ArrayRole] {
        &self.roles
    }
}

/// The node budget the matcher spends across every phase. Each node read and
/// each node of a witness traversal charges one; exhausting it is an exact
/// incompleteness, never an acceptance.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct InstanceBudget {
    pub nodes: u64,
}

impl InstanceBudget {
    pub const fn unbounded() -> Self {
        Self { nodes: u64::MAX }
    }
}

/// The budget bound that stopped the run.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum InstanceBound {
    Nodes,
}

/// The phase running when a bound stopped the run.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum InstanceOperation {
    RoleValidation,
    OriginalMatch,
    ShapeMatch,
    WitnessAudit,
}

/// The three instance classes, counted on acceptance.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct AcceptedCounts {
    pub same_index: usize,
    pub other_index: usize,
    pub extensionality: usize,
}

/// The typed reason a final assertion (or the role table) was refused.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RefusalKind {
    /// The added assertion is none of the three shapes.
    NotAnInstance,
    /// The role table does not fit the declarations.
    RoleTableMismatch,
    /// A shape's selects, store, or witness are not the role's symbols or sorts.
    IllSortedAgainstRole,
    /// The extensionality witness position holds a term that is not a constant.
    WitnessNotConstant,
    /// A witness occurs in an original assertion or assumption.
    WitnessInOriginal,
    /// A witness is the bare witness of zero or of more than one instance.
    WitnessShared,
    /// A witness occurs inside an extensionality instance's array terms.
    WitnessInArrayTerm,
    /// An original is missing from, or changed inside, the final list.
    OriginalMissing,
    /// A term handle that is stale or belongs to another context.
    InvalidHandle,
}

/// A single refusal, naming the offending final assertion where one exists.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Refusal {
    pub final_index: Option<usize>,
    pub kind: RefusalKind,
}

/// The four outcomes: accepted with counts, refused with reasons, unfinished
/// against a bound, or stopped by the check control.
#[derive(Clone, Debug)]
pub enum Verdict {
    Accepted(AcceptedCounts),
    Refused(Refused),
    Incomplete {
        bound: InstanceBound,
        operation: InstanceOperation,
    },
    Stopped(StopReason),
}

/// A collection of refusals, one per offending final assertion.
#[derive(Clone, Debug)]
pub struct Refused {
    refusals: Vec<Refusal>,
}

impl Refused {
    fn one(kind: RefusalKind, final_index: Option<usize>) -> Self {
        Self {
            refusals: vec![Refusal { final_index, kind }],
        }
    }

    pub fn refusals(&self) -> &[Refusal] {
        &self.refusals
    }

    fn push(&mut self, kind: RefusalKind, final_index: Option<usize>) {
        self.refusals.push(Refusal { final_index, kind });
    }

    fn push_if(&mut self, condition: bool, kind: RefusalKind, final_index: Option<usize>) {
        if condition {
            self.push(kind, final_index);
        }
    }
}

struct StopPoller<'a> {
    control: &'a CheckControl,
    remaining: usize,
}

impl<'a> StopPoller<'a> {
    fn new(control: &'a CheckControl) -> Self {
        // Start at zero so the first poll observes the control immediately.
        Self {
            control,
            remaining: 0,
        }
    }

    fn poll(&mut self) -> Result<(), Verdict> {
        if self.remaining == 0 {
            self.control.poll().map_err(Verdict::Stopped)?;
            self.remaining = POLL_INTERVAL;
        }
        self.remaining -= 1;
        Ok(())
    }
}

/// The structural decomposition of `select(store(a, i, e), j)`.
struct ParsedSelSto {
    sel_role: usize,
    store_role: usize,
    array: Term,
    store_index: Term,
    element: Term,
    read_index: Term,
}

struct SelectInfo {
    role: usize,
    array: Term,
    index: Term,
}

struct StoreInfo {
    role: usize,
    array: Term,
    index: Term,
    element: Term,
}

/// How the extensionality instance's two select terms resolve.
enum TwoSelects {
    Witness {
        declaration: Declaration,
        term: Term,
    },
    NotConstant,
    RoleMix,
    NoMatch,
}

enum AddedShape {
    SameIndex,
    OtherIndex,
    Extensionality {
        array: Term,
        other: Term,
        witness: Declaration,
    },
    IllSorted,
    WitnessNotConstant,
    NotAnInstance,
}

struct Matcher<'a> {
    ctx: &'a Context,
    roles: &'a RoleTable,
    remaining: u64,
    poller: StopPoller<'a>,
}

impl<'a> Matcher<'a> {
    fn new(
        ctx: &'a Context,
        roles: &'a RoleTable,
        budget: InstanceBudget,
        control: &'a CheckControl,
    ) -> Self {
        Self {
            ctx,
            roles,
            remaining: budget.nodes,
            poller: StopPoller::new(control),
        }
    }

    fn charge(&mut self, operation: InstanceOperation) -> Result<(), Verdict> {
        if self.remaining == 0 {
            return Err(Verdict::Incomplete {
                bound: InstanceBound::Nodes,
                operation,
            });
        }
        self.remaining -= 1;
        Ok(())
    }

    fn poll(&mut self) -> Result<(), Verdict> {
        self.poller.poll()
    }

    fn node(&mut self, term: Term, operation: InstanceOperation) -> Result<TermView<'a>, Verdict> {
        self.charge(operation)?;
        self.ctx.term(term).map_err(|_| invalid_handle())
    }

    fn sort(&mut self, term: Term, operation: InstanceOperation) -> Result<Sort, Verdict> {
        self.charge(operation)?;
        self.ctx.term_sort(term).map_err(|_| invalid_handle())
    }

    /// The role table's select and store symbols must carry the signatures the
    /// role claims; a symbol with the wrong arity or sorts does not fit.
    fn validate_roles(&self, roles: &RoleTable) -> Result<(), Refused> {
        for role in roles.roles() {
            let select = self
                .ctx
                .declaration(role.select)
                .map_err(|_| Refused::one(RefusalKind::RoleTableMismatch, None))?;
            let select_fits = select.arguments.len() == 2
                && select.arguments[0] == role.array_sort
                && select.arguments[1] == role.index_sort
                && select.result == role.element_sort;
            let store = self
                .ctx
                .declaration(role.store)
                .map_err(|_| Refused::one(RefusalKind::RoleTableMismatch, None))?;
            let store_fits = store.arguments.len() == 3
                && store.arguments[0] == role.array_sort
                && store.arguments[1] == role.index_sort
                && store.arguments[2] == role.element_sort
                && store.result == role.array_sort;
            if !select_fits || !store_fits {
                return Err(Refused::one(RefusalKind::RoleTableMismatch, None));
            }
        }
        Ok(())
    }

    /// Exact multiset identity: every original, however many times it occurs,
    /// must be present unchanged; whatever remains is the added set, kept in
    /// final-assertion order with each entry's final position.
    fn match_originals(
        &mut self,
        originals: &[Term],
        finals: &[Term],
    ) -> Result<Vec<(usize, Term)>, Verdict> {
        let mut counts: HashMap<Term, u32> = HashMap::default();
        for &final_term in finals {
            self.charge(InstanceOperation::OriginalMatch)?;
            self.poll()?;
            *counts.entry(final_term).or_insert(0) += 1;
        }
        for &original in originals {
            self.charge(InstanceOperation::OriginalMatch)?;
            self.poll()?;
            let count = counts
                .get_mut(&original)
                .ok_or(Verdict::Refused(Refused::one(
                    RefusalKind::OriginalMissing,
                    None,
                )))?;
            if *count == 0 {
                return Err(Verdict::Refused(Refused::one(
                    RefusalKind::OriginalMissing,
                    None,
                )));
            }
            *count -= 1;
        }
        let mut added = Vec::new();
        for (index, &final_term) in finals.iter().enumerate() {
            self.poll()?;
            if *counts.get(&final_term).expect("final term counted") > 0 {
                added.push((index, final_term));
                *counts.get_mut(&final_term).expect("final term counted") -= 1;
            }
        }
        Ok(added)
    }

    fn classify_added(&mut self, term: Term) -> Result<AddedShape, Verdict> {
        let view = self.node(term, InstanceOperation::ShapeMatch)?;
        let matched = match view.operator {
            Operator::Equal => self.try_same_index(view.argument(0), view.argument(1))?,
            Operator::Or if view.argument_indices().len() == 2 => {
                self.classify_or(view.argument(0), view.argument(1))?
            }
            _ => None,
        };
        Ok(matched.unwrap_or(AddedShape::NotAnInstance))
    }

    fn classify_or(&mut self, first: Term, second: Term) -> Result<Option<AddedShape>, Verdict> {
        for (lead, trail) in [(first, second), (second, first)] {
            if let Some(shape) = self.try_other_index(lead, trail)? {
                return Ok(Some(shape));
            }
            if let Some(shape) = self.try_extensionality(lead, trail)? {
                return Ok(Some(shape));
            }
        }
        Ok(None)
    }

    fn try_same_index(&mut self, left: Term, right: Term) -> Result<Option<AddedShape>, Verdict> {
        for (sel_side, elem_side) in [(left, right), (right, left)] {
            let Some(parsed) = self.parse_sel_sto(sel_side)? else {
                continue;
            };
            if parsed.sel_role != parsed.store_role {
                return Ok(Some(AddedShape::IllSorted));
            }
            if elem_side == parsed.element && parsed.read_index == parsed.store_index {
                let sorts_fit = self.sorts_match_role(
                    parsed.sel_role,
                    parsed.array,
                    &mut [parsed.store_index],
                    parsed.element,
                )?;
                return Ok(Some(if sorts_fit {
                    AddedShape::SameIndex
                } else {
                    AddedShape::IllSorted
                }));
            }
        }
        Ok(None)
    }

    fn parse_sel_sto(&mut self, term: Term) -> Result<Option<ParsedSelSto>, Verdict> {
        let view = self.node(term, InstanceOperation::ShapeMatch)?;
        if let Operator::Apply(select) = view.operator {
            if view.argument_indices().len() == 2 {
                if let Some(&sel_role) = self.roles.select_of.get(&select) {
                    let store_term = view.argument(0);
                    let read_index = view.argument(1);
                    let store_view = self.node(store_term, InstanceOperation::ShapeMatch)?;
                    if let Operator::Apply(store) = store_view.operator {
                        if store_view.argument_indices().len() == 3 {
                            if let Some(&store_role) = self.roles.store_of.get(&store) {
                                return Ok(Some(ParsedSelSto {
                                    sel_role,
                                    store_role,
                                    array: store_view.argument(0),
                                    store_index: store_view.argument(1),
                                    element: store_view.argument(2),
                                    read_index,
                                }));
                            }
                        }
                    }
                }
            }
        }
        Ok(None)
    }

    fn parse_select(&mut self, term: Term) -> Result<Option<SelectInfo>, Verdict> {
        let view = self.node(term, InstanceOperation::ShapeMatch)?;
        if let Operator::Apply(select) = view.operator {
            if view.argument_indices().len() == 2 {
                if let Some(&role) = self.roles.select_of.get(&select) {
                    return Ok(Some(SelectInfo {
                        role,
                        array: view.argument(0),
                        index: view.argument(1),
                    }));
                }
            }
        }
        Ok(None)
    }

    fn parse_store(&mut self, term: Term) -> Result<Option<StoreInfo>, Verdict> {
        let view = self.node(term, InstanceOperation::ShapeMatch)?;
        if let Operator::Apply(store) = view.operator {
            if view.argument_indices().len() == 3 {
                if let Some(&role) = self.roles.store_of.get(&store) {
                    return Ok(Some(StoreInfo {
                        role,
                        array: view.argument(0),
                        index: view.argument(1),
                        element: view.argument(2),
                    }));
                }
            }
        }
        Ok(None)
    }

    fn try_other_index(
        &mut self,
        index_eq: Term,
        select_eq: Term,
    ) -> Result<Option<AddedShape>, Verdict> {
        let index_view = self.node(index_eq, InstanceOperation::ShapeMatch)?;
        if index_view.operator != Operator::Equal || index_view.argument_indices().len() != 2 {
            return Ok(None);
        }
        let index_a = index_view.argument(0);
        let index_b = index_view.argument(1);
        let select_view = self.node(select_eq, InstanceOperation::ShapeMatch)?;
        if select_view.operator != Operator::Equal || select_view.argument_indices().len() != 2 {
            return Ok(None);
        }
        let side_a = select_view.argument(0);
        let side_b = select_view.argument(1);
        let (select_a, select_b) = match (self.parse_select(side_a)?, self.parse_select(side_b)?) {
            (Some(a), Some(b)) if a.role == b.role => (a, b),
            _ => return Ok(None),
        };
        if let Some(store) = self.parse_store(select_a.array)? {
            if store.role == select_a.role
                && select_b.array == store.array
                && select_a.index == select_b.index
            {
                return self.finish_other_index(store, select_a.index, index_a, index_b);
            }
        }
        if let Some(store) = self.parse_store(select_b.array)? {
            if store.role == select_b.role
                && select_a.array == store.array
                && select_a.index == select_b.index
            {
                return self.finish_other_index(store, select_b.index, index_a, index_b);
            }
        }
        Ok(None)
    }

    fn finish_other_index(
        &mut self,
        store: StoreInfo,
        read_index: Term,
        index_a: Term,
        index_b: Term,
    ) -> Result<Option<AddedShape>, Verdict> {
        if !(index_a == store.index && index_b == read_index
            || index_a == read_index && index_b == store.index)
        {
            return Ok(None);
        }
        let mut index_terms = [store.index, read_index];
        let sorts_fit =
            self.sorts_match_role(store.role, store.array, &mut index_terms, store.element)?;
        Ok(Some(if sorts_fit {
            AddedShape::OtherIndex
        } else {
            AddedShape::IllSorted
        }))
    }

    fn try_extensionality(
        &mut self,
        array_eq: Term,
        negated: Term,
    ) -> Result<Option<AddedShape>, Verdict> {
        let array_view = self.node(array_eq, InstanceOperation::ShapeMatch)?;
        if array_view.operator != Operator::Equal || array_view.argument_indices().len() != 2 {
            return Ok(None);
        }
        let array_a = array_view.argument(0);
        let array_b = array_view.argument(1);
        let sort_a = self.sort(array_a, InstanceOperation::ShapeMatch)?;
        if self.sort(array_b, InstanceOperation::ShapeMatch)? != sort_a {
            return Ok(None);
        }
        let Some(&role) = self.roles.array_of.get(&sort_a) else {
            return Ok(None);
        };
        match self.parse_negated_select_eq(negated, role, array_a, array_b)? {
            TwoSelects::Witness { declaration, term } => {
                let witness_fits = self.sort(term, InstanceOperation::ShapeMatch)?
                    == self.roles.roles[role].index_sort;
                Ok(Some(if witness_fits {
                    AddedShape::Extensionality {
                        array: array_a,
                        other: array_b,
                        witness: declaration,
                    }
                } else {
                    AddedShape::IllSorted
                }))
            }
            TwoSelects::NotConstant => Ok(Some(AddedShape::WitnessNotConstant)),
            TwoSelects::RoleMix => Ok(Some(AddedShape::IllSorted)),
            TwoSelects::NoMatch => Ok(None),
        }
    }

    fn parse_negated_select_eq(
        &mut self,
        negated: Term,
        role: usize,
        array_a: Term,
        array_b: Term,
    ) -> Result<TwoSelects, Verdict> {
        let view = self.node(negated, InstanceOperation::ShapeMatch)?;
        match view.operator {
            Operator::Not if view.argument_indices().len() == 1 => {
                self.parse_sel_eq(view.argument(0), role, array_a, array_b)
            }
            Operator::Distinct if view.argument_indices().len() == 2 => {
                self.parse_two_selects(view.argument(0), view.argument(1), role, array_a, array_b)
            }
            _ => Ok(TwoSelects::NoMatch),
        }
    }

    fn parse_sel_eq(
        &mut self,
        inner: Term,
        role: usize,
        array_a: Term,
        array_b: Term,
    ) -> Result<TwoSelects, Verdict> {
        let view = self.node(inner, InstanceOperation::ShapeMatch)?;
        if view.operator != Operator::Equal || view.argument_indices().len() != 2 {
            return Ok(TwoSelects::NoMatch);
        }
        self.parse_two_selects(view.argument(0), view.argument(1), role, array_a, array_b)
    }

    fn parse_two_selects(
        &mut self,
        left: Term,
        right: Term,
        role: usize,
        array_a: Term,
        array_b: Term,
    ) -> Result<TwoSelects, Verdict> {
        let (side_a, side_b) = match (self.parse_select(left)?, self.parse_select(right)?) {
            (Some(a), Some(b)) if a.role == b.role => (a, b),
            (Some(_), Some(_)) => return Ok(TwoSelects::RoleMix),
            _ => return Ok(TwoSelects::NoMatch),
        };
        if side_a.role != role {
            return Ok(TwoSelects::NoMatch);
        }
        let arrays_match = (side_a.array == array_a && side_b.array == array_b)
            || (side_a.array == array_b && side_b.array == array_a);
        if !arrays_match || side_a.index != side_b.index {
            return Ok(TwoSelects::NoMatch);
        }
        let witness_view = self.node(side_a.index, InstanceOperation::ShapeMatch)?;
        match witness_view.operator {
            Operator::Apply(declaration) if witness_view.argument_indices().is_empty() => {
                Ok(TwoSelects::Witness {
                    declaration,
                    term: side_a.index,
                })
            }
            _ => Ok(TwoSelects::NotConstant),
        }
    }

    fn sorts_match_role(
        &mut self,
        role: usize,
        array: Term,
        index_terms: &mut [Term],
        element: Term,
    ) -> Result<bool, Verdict> {
        let role = &self.roles.roles[role];
        if self.sort(array, InstanceOperation::ShapeMatch)? != role.array_sort {
            return Ok(false);
        }
        for index in index_terms {
            if self.sort(*index, InstanceOperation::ShapeMatch)? != role.index_sort {
                return Ok(false);
            }
        }
        Ok(self.sort(element, InstanceOperation::ShapeMatch)? == role.element_sort)
    }

    /// Walks the subterm dag of `roots` iteratively and records every witness
    /// constant it reaches; the visited set is what keeps the walk linear in
    /// the shared size rather than in each path through it.
    fn collect_witnesses(
        &mut self,
        roots: &[Term],
        witnesses: &HashSet<Declaration>,
        found: &mut HashSet<Declaration>,
    ) -> Result<(), Verdict> {
        let mut visited: HashSet<Term> = HashSet::default();
        let mut stack = Vec::new();
        for &root in roots {
            stack.push(root);
        }
        while let Some(term) = stack.pop() {
            if !visited.insert(term) {
                continue;
            }
            self.charge(InstanceOperation::WitnessAudit)?;
            if visited.len().is_multiple_of(POLL_INTERVAL) {
                self.poll()?;
            }
            let view = self.ctx.term(term).map_err(|_| invalid_handle())?;
            if let Operator::Apply(declaration) = view.operator {
                if view.argument_indices().is_empty() && witnesses.contains(&declaration) {
                    found.insert(declaration);
                }
            }
            for position in 0..view.argument_indices().len() {
                stack.push(view.argument(position));
            }
        }
        Ok(())
    }
}

fn invalid_handle() -> Verdict {
    Verdict::Refused(Refused::one(RefusalKind::InvalidHandle, None))
}

/// The public entry point: the original assertions, the temporary-assumption
/// terms, the final assertion list, and the role table.
pub fn match_array_instances(
    ctx: &Context,
    original_assertions: &[Term],
    temporary_assumptions: &[Term],
    final_assertions: &[Term],
    roles: &RoleTable,
    budget: InstanceBudget,
    control: &CheckControl,
) -> Verdict {
    let mut matcher = Matcher::new(ctx, roles, budget, control);
    if let Err(verdict) = matcher.poll() {
        return verdict;
    }
    if let Err(refused) = matcher.validate_roles(roles) {
        return Verdict::Refused(refused);
    }
    let added = match matcher.match_originals(original_assertions, final_assertions) {
        Ok(added) => added,
        Err(verdict) => return verdict,
    };

    let mut refused = Refused {
        refusals: Vec::new(),
    };
    let mut counts = AcceptedCounts {
        same_index: 0,
        other_index: 0,
        extensionality: 0,
    };
    let mut extensionality_arrays: Vec<Term> = Vec::new();
    let mut witness_count: HashMap<Declaration, usize> = HashMap::default();
    let mut witness_index: HashMap<Declaration, usize> = HashMap::default();

    for &(index, term) in added.iter() {
        if let Err(verdict) = matcher.poll() {
            return verdict;
        }
        match matcher.classify_added(term) {
            Err(verdict) => return verdict,
            Ok(AddedShape::SameIndex) => counts.same_index += 1,
            Ok(AddedShape::OtherIndex) => counts.other_index += 1,
            Ok(AddedShape::Extensionality {
                array,
                other,
                witness,
            }) => {
                counts.extensionality += 1;
                extensionality_arrays.push(array);
                extensionality_arrays.push(other);
                *witness_count.entry(witness).or_insert(0) += 1;
                witness_index.entry(witness).or_insert(index);
            }
            Ok(AddedShape::IllSorted) => {
                refused.push(RefusalKind::IllSortedAgainstRole, Some(index));
            }
            Ok(AddedShape::WitnessNotConstant) => {
                refused.push(RefusalKind::WitnessNotConstant, Some(index));
            }
            Ok(AddedShape::NotAnInstance) => {
                refused.push(RefusalKind::NotAnInstance, Some(index));
            }
        }
    }

    if !witness_count.is_empty() {
        let witnesses: HashSet<Declaration> = witness_count.keys().copied().collect();
        let mut in_originals: HashSet<Declaration> = HashSet::default();
        if let Err(verdict) =
            matcher.collect_witnesses(original_assertions, &witnesses, &mut in_originals)
        {
            return verdict;
        }
        if let Err(verdict) =
            matcher.collect_witnesses(temporary_assumptions, &witnesses, &mut in_originals)
        {
            return verdict;
        }
        let mut in_extensionality_arrays: HashSet<Declaration> = HashSet::default();
        if let Err(verdict) = matcher.collect_witnesses(
            &extensionality_arrays,
            &witnesses,
            &mut in_extensionality_arrays,
        ) {
            return verdict;
        }
        for &witness in &witnesses {
            let index = witness_index[&witness];
            refused.push_if(
                in_originals.contains(&witness),
                RefusalKind::WitnessInOriginal,
                Some(index),
            );
            refused.push_if(
                witness_count[&witness] != 1,
                RefusalKind::WitnessShared,
                Some(index),
            );
            refused.push_if(
                in_extensionality_arrays.contains(&witness),
                RefusalKind::WitnessInArrayTerm,
                Some(index),
            );
        }
    }

    if refused.refusals.is_empty() {
        Verdict::Accepted(counts)
    } else {
        Verdict::Refused(refused)
    }
}

#[cfg(test)]
pub(crate) mod harness {
    use super::{match_array_instances, ArrayRole, InstanceBudget, RoleTable, Verdict};
    use crate::check_control::CheckControl;
    use crate::query::CheckLimits;
    use crate::term::{Context, Declaration, Sort, Term};

    /// A single-array-role context plus the term builders the tests share.
    pub(crate) struct Env {
        pub(crate) ctx: Context,
        pub(crate) index: Sort,
        pub(crate) element: Sort,
        pub(crate) array: Sort,
        pub(crate) select: Declaration,
        pub(crate) store: Declaration,
    }

    impl Env {
        pub(crate) fn new() -> Self {
            let mut ctx = Context::new();
            let index = ctx.fresh_sort("index").unwrap();
            let element = ctx.fresh_sort("element").unwrap();
            let array = ctx.fresh_sort("array").unwrap();
            let select = ctx.declare("select", &[array, index], element).unwrap();
            let store = ctx
                .declare("store", &[array, index, element], array)
                .unwrap();
            Self {
                ctx,
                index,
                element,
                array,
                select,
                store,
            }
        }

        pub(crate) fn table(&self) -> RoleTable {
            RoleTable::new(vec![ArrayRole {
                array_sort: self.array,
                index_sort: self.index,
                element_sort: self.element,
                select: self.select,
                store: self.store,
            }])
        }

        pub(crate) fn constant(&mut self, name: &str, sort: Sort) -> Term {
            let declaration = self.ctx.declare(name, &[], sort).unwrap();
            self.ctx.apply(declaration, &[]).unwrap()
        }

        pub(crate) fn select_term(&mut self, array: Term, index: Term) -> Term {
            self.ctx.apply(self.select, &[array, index]).unwrap()
        }

        pub(crate) fn store_term(&mut self, array: Term, index: Term, element: Term) -> Term {
            self.ctx
                .apply(self.store, &[array, index, element])
                .unwrap()
        }

        pub(crate) fn equal(&mut self, left: Term, right: Term) -> Term {
            self.ctx.equal(left, right).unwrap()
        }

        pub(crate) fn or(&mut self, left: Term, right: Term) -> Term {
            self.ctx.or(&[left, right]).unwrap()
        }

        pub(crate) fn not(&mut self, argument: Term) -> Term {
            self.ctx.not(argument).unwrap()
        }

        pub(crate) fn distinct(&mut self, left: Term, right: Term) -> Term {
            self.ctx.distinct(&[left, right]).unwrap()
        }

        pub(crate) fn false_term(&mut self) -> Term {
            self.ctx.bool_const(false).unwrap()
        }
    }

    pub(crate) fn run(
        env: &Env,
        originals: &[Term],
        assumptions: &[Term],
        finals: &[Term],
        table: &RoleTable,
        budget: InstanceBudget,
    ) -> Verdict {
        let control = CheckControl::new(&CheckLimits::default());
        match_array_instances(
            &env.ctx,
            originals,
            assumptions,
            finals,
            table,
            budget,
            &control,
        )
    }

    pub(crate) fn run_with_control(
        env: &Env,
        originals: &[Term],
        assumptions: &[Term],
        finals: &[Term],
        table: &RoleTable,
        budget: InstanceBudget,
        control: &CheckControl,
    ) -> Verdict {
        match_array_instances(
            &env.ctx,
            originals,
            assumptions,
            finals,
            table,
            budget,
            control,
        )
    }
}

#[cfg(test)]
#[path = "array_instances_tests.rs"]
mod tests;

#[cfg(test)]
#[path = "array_instances_deep_tests.rs"]
mod deep_tests;
