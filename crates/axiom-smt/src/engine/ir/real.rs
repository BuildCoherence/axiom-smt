use std::cmp::Ordering;
use std::sync::Arc;

use crate::exact::{ExactInteger, ExactRational};
use crate::term::{Arity, Context, Declaration, Operator, Sort, SortDescriptor, TermError};

use super::{AtomId, AtomKind, FxHashMap, FxHashSet, IrArena, IrError, IrId, IrKind};

/// The comparisons of two real terms; each is a Boolean atom.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum RealComparison {
    Le,
    Lt,
    Ge,
    Gt,
}

/// The index in the value table of an exact real constant or a scale factor.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) struct RealValueId(u32);

/// The kinds of the engine's linear real nodes.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum RealKind {
    Constant(RealValueId),
    Add,
    Subtract,
    Negate,
    Scale(RealValueId),
    Compare(RealComparison),
}

#[derive(Default)]
pub(super) struct RealStore {
    sort: Option<Sort>,
    values: Vec<Arc<ExactRational>>,
    value_ids: FxHashMap<ExactRational, RealValueId>,
}

/// A typed refusal from the real constructors and the real source check.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum RealError {
    Ir(IrError),
    Term(TermError),
    NotReal(Sort),
    ResultNotReal(Sort),
    ResultNotBoolean(Sort),
    NonLinear,
    DivisionByZero,
    MissingValue,
    UnsupportedNode(IrId),
}

impl From<IrError> for RealError {
    fn from(error: IrError) -> Self {
        Self::Ir(error)
    }
}

impl From<TermError> for RealError {
    fn from(error: TermError) -> Self {
        Self::Term(error)
    }
}

/// A frozen real node: its parts, and its exact constant or scale factor if it carries one.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct RealSourceNode {
    pub(crate) id: IrId,
    pub(crate) kind: IrKind,
    pub(crate) sort: Sort,
    pub(crate) arguments: Box<[IrId]>,
    pub(crate) constant: Option<ExactRational>,
    pub(crate) factor: Option<ExactRational>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct RealRootOccurrence {
    pub(crate) ordinal: u32,
    pub(crate) node: IrId,
}

/// The closure of the real roots, with its Boolean atoms, frozen from one arena.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct RealProblem {
    epoch: u64,
    nodes: Box<[RealSourceNode]>,
    roots: Box<[RealRootOccurrence]>,
    atoms: Box<[(AtomId, AtomKind)]>,
}

impl RealProblem {
    pub(crate) fn epoch(&self) -> u64 {
        self.epoch
    }
    pub(crate) fn nodes(&self) -> &[RealSourceNode] {
        &self.nodes
    }
    pub(crate) fn roots(&self) -> &[RealRootOccurrence] {
        &self.roots
    }
    pub(crate) fn atoms(&self) -> &[(AtomId, AtomKind)] {
        &self.atoms
    }

    pub(crate) fn check_arena(&self, arena: &IrArena) -> Result<(), RealError> {
        if self.epoch != arena.epoch() {
            return Err(IrError::ForeignEpoch.into());
        }
        Ok(())
    }
}

fn real_zero(value: &ExactRational) -> bool {
    value.numerator().cmp(&ExactInteger::from(0)) == Ordering::Equal
}

impl IrArena {
    pub(crate) fn register_real_sort(
        &mut self,
        context: &Context,
        sort: Sort,
    ) -> Result<(), RealError> {
        let SortDescriptor::Real = context.sort_descriptor(sort)? else {
            return Err(RealError::NotReal(sort));
        };
        self.reals.sort = Some(sort);
        Ok(())
    }

    pub(crate) fn intern_real_sort(&mut self, context: &mut Context) -> Result<Sort, RealError> {
        let plan = context.plan_real_sort()?;
        context.reserve_real_sort(plan)?;
        let sort = context.commit_real_sort(plan);
        self.register_real_sort(context, sort)?;
        Ok(sort)
    }

    /// The arena's registered real sort, if any.
    pub(crate) fn real_sort(&self) -> Option<Sort> {
        self.reals.sort
    }

    fn check_real_sort(&self, sort: Sort) -> Result<(), RealError> {
        match self.reals.sort {
            Some(real) if real == sort => Ok(()),
            _ => Err(RealError::NotReal(sort)),
        }
    }

    fn check_result_real(&self, sort: Sort) -> Result<(), RealError> {
        match self.reals.sort {
            Some(real) if real == sort => Ok(()),
            _ => Err(RealError::ResultNotReal(sort)),
        }
    }

    fn check_result_boolean(&self, sort: Sort) -> Result<(), RealError> {
        if sort == self.boolean {
            Ok(())
        } else {
            Err(RealError::ResultNotBoolean(sort))
        }
    }

    fn check_real(&self, node: IrId) -> Result<(), RealError> {
        self.check_real_sort(self.view(node)?.sort)
    }

    fn check_real_args(&self, arguments: &[IrId]) -> Result<(), RealError> {
        for &argument in arguments {
            self.check_real(argument)?;
        }
        Ok(())
    }

    /// A node whose sort is the Boolean or the real sort; `check_ground` has already made
    /// the arguments homogeneous, so the sort names one class only.
    fn check_boolean_or_real(&self, node: IrId) -> Result<(), RealError> {
        let sort = self.view(node)?.sort;
        if sort == self.boolean || self.reals.sort == Some(sort) {
            Ok(())
        } else {
            Err(RealError::NotReal(sort))
        }
    }

    fn check_boolean_or_real_args(&self, arguments: &[IrId]) -> Result<(), RealError> {
        for &argument in arguments {
            self.check_boolean_or_real(argument)?;
        }
        Ok(())
    }

    fn value_at(&self, value_id: RealValueId) -> Result<ExactRational, RealError> {
        self.reals
            .values
            .get(value_id.0 as usize)
            .map(|value| value.as_ref().clone())
            .ok_or(RealError::MissingValue)
    }

    pub(crate) fn real_scale_factor(&self, node: IrId) -> Result<ExactRational, RealError> {
        let view = self.view(node)?;
        let IrKind::Real(RealKind::Scale(value_id)) = view.kind else {
            return Err(RealError::UnsupportedNode(node));
        };
        self.check_real_sort(view.sort)?;
        self.value_at(value_id)
    }

    /// A real constant node's value, or a real term; a non-real node is refused.
    fn real_class(&self, node: IrId) -> Result<Option<ExactRational>, RealError> {
        let view = self.view(node)?;
        self.check_real_sort(view.sort)?;
        match view.kind {
            IrKind::Real(RealKind::Constant(value_id)) => Ok(Some(self.value_at(value_id)?)),
            _ => Ok(None),
        }
    }

    fn intern_real_value(&mut self, value: ExactRational) -> Result<RealValueId, RealError> {
        if let Some(&value_id) = self.reals.value_ids.get(&value) {
            return Ok(value_id);
        }
        let value_id =
            RealValueId(u32::try_from(self.reals.values.len()).map_err(|_| IrError::IdExhausted)?);
        self.reals
            .values
            .try_reserve(1)
            .map_err(|_| IrError::IdExhausted)?;
        self.reals
            .value_ids
            .try_reserve(1)
            .map_err(|_| IrError::IdExhausted)?;
        self.reals.values.push(Arc::new(value.clone()));
        self.reals.value_ids.insert(value, value_id);
        Ok(value_id)
    }

    pub(crate) fn intern_real_constant(
        &mut self,
        sort: Sort,
        value: ExactRational,
    ) -> Result<IrId, RealError> {
        self.check_real_sort(sort)?;
        let value_id = self.intern_real_value(value)?;
        self.intern(IrKind::Real(RealKind::Constant(value_id)), sort, &[], &[])
            .map_err(Into::into)
    }

    pub(crate) fn real_constant(&self, node: IrId) -> Result<ExactRational, RealError> {
        let view = self.view(node)?;
        let IrKind::Real(RealKind::Constant(value_id)) = view.kind else {
            return Err(RealError::UnsupportedNode(node));
        };
        self.check_real_sort(view.sort)?;
        self.value_at(value_id)
    }

    pub(crate) fn intern_real_variable(
        &mut self,
        context: &Context,
        declaration: Declaration,
    ) -> Result<IrId, RealError> {
        let view = context.declaration(declaration)?;
        self.check_arity(Arity::Exact(0), view.arguments.len())?;
        self.check_real_sort(view.result)?;
        Ok(self.intern_application(declaration, view.arguments, view.result, &[])?)
    }

    pub(crate) fn intern_real_add(&mut self, arguments: &[IrId]) -> Result<IrId, RealError> {
        self.check_arity(Arity::AtLeast(2), arguments.len())?;
        self.check_real_args(arguments)?;
        let sort = self.view(arguments[0])?.sort;
        Ok(self.intern(IrKind::Real(RealKind::Add), sort, arguments, &[])?)
    }

    pub(crate) fn intern_real_subtract(
        &mut self,
        left: IrId,
        right: IrId,
    ) -> Result<IrId, RealError> {
        let arguments = [left, right];
        self.check_real_args(&arguments)?;
        let sort = self.view(left)?.sort;
        Ok(self.intern(IrKind::Real(RealKind::Subtract), sort, &arguments, &[])?)
    }

    pub(crate) fn intern_real_negate(&mut self, operand: IrId) -> Result<IrId, RealError> {
        self.check_real(operand)?;
        let sort = self.view(operand)?.sort;
        Ok(self.intern(IrKind::Real(RealKind::Negate), sort, &[operand], &[])?)
    }

    pub(crate) fn intern_real_scale(
        &mut self,
        operand: IrId,
        factor: ExactRational,
    ) -> Result<IrId, RealError> {
        self.check_real(operand)?;
        let factor_id = self.intern_real_value(factor)?;
        let sort = self.view(operand)?.sort;
        Ok(self.intern(
            IrKind::Real(RealKind::Scale(factor_id)),
            sort,
            &[operand],
            &[],
        )?)
    }

    /// The product of two real terms: the constant's product when both are constants, a scale
    /// when exactly one is, and a refusal when neither is.
    pub(crate) fn intern_real_mul(&mut self, left: IrId, right: IrId) -> Result<IrId, RealError> {
        let left_value = self.real_class(left)?;
        let right_value = self.real_class(right)?;
        match (left_value, right_value) {
            (Some(l), Some(r)) => {
                let sort = self.view(left)?.sort;
                self.intern_real_constant(sort, l.mul(&r))
            }
            (Some(factor), None) => self.intern_real_scale(right, factor),
            (None, Some(factor)) => self.intern_real_scale(left, factor),
            (None, None) => Err(RealError::NonLinear),
        }
    }

    /// A real quotient: scale by the reciprocal when the divisor is a nonzero constant, else a
    /// typed refusal for a zero divisor or a term divisor.
    pub(crate) fn intern_real_div(
        &mut self,
        numerator: IrId,
        denominator: IrId,
    ) -> Result<IrId, RealError> {
        let Some(denominator) = self.real_class(denominator)? else {
            return Err(RealError::NonLinear);
        };
        if real_zero(&denominator) {
            return Err(RealError::DivisionByZero);
        }
        let one = ExactRational::from_integer(ExactInteger::from(1));
        let factor = one
            .div(&denominator)
            .map_err(|_| RealError::DivisionByZero)?;
        self.intern_real_scale(numerator, factor)
    }

    pub(crate) fn intern_real_compare(
        &mut self,
        comparison: RealComparison,
        left: IrId,
        right: IrId,
    ) -> Result<IrId, RealError> {
        let arguments = [left, right];
        self.check_real_args(&arguments)?;
        let node = self.intern(
            IrKind::Real(RealKind::Compare(comparison)),
            self.boolean,
            &arguments,
            &[],
        )?;
        self.intern_boolean_atom(node)?;
        Ok(node)
    }

    pub(crate) fn intern_real_equal(&mut self, left: IrId, right: IrId) -> Result<IrId, RealError> {
        self.check_real(left)?;
        self.check_real(right)?;
        let node = self.intern_ground(Operator::Equal, self.boolean, &[left, right])?;
        self.intern_equality_atom(left, right)?;
        Ok(node)
    }

    pub(crate) fn intern_real_distinct(&mut self, arguments: &[IrId]) -> Result<IrId, RealError> {
        self.check_arity(Arity::AtLeast(2), arguments.len())?;
        self.check_real_args(arguments)?;
        let node = self.intern_ground(Operator::Distinct, self.boolean, arguments)?;
        self.intern_boolean_atom(node)?;
        Ok(node)
    }

    pub(crate) fn intern_real_ite(
        &mut self,
        condition: IrId,
        then_branch: IrId,
        otherwise_branch: IrId,
    ) -> Result<IrId, RealError> {
        self.check_sort(condition, self.boolean)?;
        self.check_real(then_branch)?;
        self.check_real(otherwise_branch)?;
        let arguments = [condition, then_branch, otherwise_branch];
        let sort = self.view(then_branch)?.sort;
        Ok(self.intern_ground(Operator::Ite, sort, &arguments)?)
    }

    fn check_real_root(&self, node: IrId) -> Result<(), RealError> {
        let sort = self.view(node)?.sort;
        if sort == self.boolean || self.reals.sort == Some(sort) {
            Ok(())
        } else {
            Err(RealError::NotReal(sort))
        }
    }

    /// One node of a real problem by parts: arity, operand sorts, result sort, and the factor or
    /// constant's presence are checked, with a typed refusal for a malformed node.
    fn check_real_source(&self, id: IrId) -> Result<RealSourceNode, RealError> {
        let view = self.view(id)?;
        let arguments: Vec<_> = view.arguments().collect();
        let sort = view.sort;
        let (constant, factor) = match view.kind {
            IrKind::Real(RealKind::Constant(value_id)) => {
                self.check_arity(Arity::Exact(0), arguments.len())?;
                self.check_real_sort(sort)?;
                let constant = self.value_at(value_id)?;
                (Some(constant), None)
            }
            IrKind::Real(RealKind::Add | RealKind::Subtract) => {
                let arity = match view.kind {
                    IrKind::Real(RealKind::Add) => Arity::AtLeast(2),
                    _ => Arity::Exact(2),
                };
                self.check_arity(arity, arguments.len())?;
                self.check_real_args(&arguments)?;
                self.check_result_real(sort)?;
                (None, None)
            }
            IrKind::Real(RealKind::Negate) => {
                self.check_arity(Arity::Exact(1), arguments.len())?;
                self.check_real_args(&arguments)?;
                self.check_result_real(sort)?;
                (None, None)
            }
            IrKind::Real(RealKind::Scale(factor_id)) => {
                self.check_arity(Arity::Exact(1), arguments.len())?;
                self.check_real_args(&arguments)?;
                self.check_result_real(sort)?;
                let factor = self.value_at(factor_id)?;
                (None, Some(factor))
            }
            IrKind::Real(RealKind::Compare(_)) => {
                self.check_arity(Arity::Exact(2), arguments.len())?;
                self.check_real_args(&arguments)?;
                self.check_result_boolean(sort)?;
                (None, None)
            }
            IrKind::Ground(Operator::Apply(declaration)) => {
                self.check_arity(Arity::Exact(0), arguments.len())?;
                if sort != self.boolean {
                    self.check_real_sort(sort)?;
                }
                let signature = self
                    .signatures
                    .get(&declaration)
                    .ok_or(RealError::UnsupportedNode(id))?;
                if !signature.0.is_empty() || signature.1 != sort {
                    return Err(RealError::UnsupportedNode(id));
                }
                (None, None)
            }
            IrKind::Ground(operator) => {
                self.check_ground(operator, sort, &arguments)?;
                match operator {
                    Operator::Equal | Operator::Distinct => {
                        self.check_boolean_or_real_args(&arguments)?
                    }
                    Operator::Ite => {
                        self.check_sort(arguments[0], self.boolean)?;
                        self.check_boolean_or_real(arguments[1])?;
                        self.check_boolean_or_real(arguments[2])?;
                    }
                    _ => {}
                }
                (None, None)
            }
            _ => return Err(RealError::UnsupportedNode(id)),
        };
        Ok(RealSourceNode {
            id,
            kind: view.kind,
            sort,
            arguments: arguments.into(),
            constant,
            factor,
        })
    }

    /// Equality over Boolean arguments is a gate, not an arithmetic atom; over Real
    /// arguments it is the arithmetic equality atom. The source check made the
    /// arguments homogeneous, so one argument names the class.
    fn is_boolean_equality(&self, node: &RealSourceNode) -> bool {
        self.view(node.arguments[0])
            .map(|view| view.sort == self.boolean)
            .unwrap_or(false)
    }
    pub(crate) fn freeze_real_problem(&mut self, roots: &[IrId]) -> Result<RealProblem, RealError> {
        let mut occurrences = Vec::new();
        for (ordinal, &node) in roots.iter().enumerate() {
            self.check_real_root(node)?;
            occurrences.push(RealRootOccurrence {
                ordinal: u32::try_from(ordinal).map_err(|_| IrError::IdExhausted)?,
                node,
            });
        }
        let mut nodes = Vec::new();
        let mut visited = FxHashSet::default();
        for &root in roots {
            let mut pending = vec![(root, false)];
            while let Some((id, emit)) = pending.pop() {
                if visited.contains(&id) {
                    continue;
                }
                let node = self.check_real_source(id)?;
                if !emit {
                    pending.push((id, true));
                    pending.extend(node.arguments.iter().rev().map(|&child| (child, false)));
                } else {
                    visited.insert(id);
                    nodes.push(node);
                }
            }
        }
        let mut atoms = Vec::new();
        let mut seen_atoms = FxHashSet::default();
        // A gate (comparison, equality, distinct or ite) is its own atom. A
        // Boolean leaf (a declared Boolean constant) is an atom only at the
        // boundary: a gate's arguments are sub-terms, so a leaf reached only
        // through a gate is not an atom unless it is also a root.
        let by_id: FxHashMap<IrId, &RealSourceNode> =
            nodes.iter().map(|node| (node.id, node)).collect();
        let is_gate = |node: &RealSourceNode| {
            matches!(
                node.kind,
                IrKind::Ground(Operator::Equal | Operator::Distinct | Operator::Ite)
                    | IrKind::Real(RealKind::Compare(_))
            )
        };
        let mut under_gate = FxHashSet::default();
        for node in &nodes {
            if !is_gate(node) {
                continue;
            }
            let mut stack = node.arguments.to_vec();
            while let Some(id) = stack.pop() {
                if under_gate.insert(id) {
                    if let Some(child) = by_id.get(&id) {
                        stack.extend_from_slice(&child.arguments);
                    }
                }
            }
        }
        let root_set: FxHashSet<IrId> = roots.iter().copied().collect();
        for node in &nodes {
            let atom = match node.kind {
                // A gate between Boolean terms: a Boolean gate atom, never an
                // arithmetic Equality atom.
                IrKind::Ground(Operator::Equal) if self.is_boolean_equality(node) => {
                    Some(self.intern_boolean_atom(node.id)?)
                }
                IrKind::Ground(Operator::Equal) => {
                    Some(self.intern_equality_atom(node.arguments[0], node.arguments[1])?)
                }
                IrKind::Ground(Operator::Distinct | Operator::Ite)
                | IrKind::Real(RealKind::Compare(_))
                    if node.sort == self.boolean =>
                {
                    Some(self.intern_boolean_atom(node.id)?)
                }
                // A declared Boolean constant: a predicate atom at the boundary.
                IrKind::Ground(Operator::Apply(_)) if node.sort == self.boolean => {
                    (root_set.contains(&node.id) || !under_gate.contains(&node.id))
                        .then(|| self.intern_boolean_atom(node.id))
                        .transpose()?
                }
                _ => None,
            };
            if let Some(atom) = atom {
                if seen_atoms.insert(atom) {
                    atoms.push((atom, self.atom(atom)?));
                }
            }
        }
        Ok(RealProblem {
            epoch: self.epoch(),
            nodes: nodes.into(),
            roots: occurrences.into(),
            atoms: atoms.into(),
        })
    }
}

#[cfg(test)]
#[path = "real_tests.rs"]
mod tests;
