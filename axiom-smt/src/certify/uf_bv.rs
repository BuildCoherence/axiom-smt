//! Independent checking of the original-to-bit-vector abstraction and congruence lemmas.

use crate::check_control::{CheckControl, StopReason};
use crate::term::{Context, Declaration, Operator, Sort, SortDescriptor, TermError};

use super::hash::{IdHashMap as HashMap, IdHashSet as HashSet};

mod arithmetic;
mod array;

pub(crate) use arithmetic::{AcceptedArithmetic, ArithmeticLemma, ArithmeticSchema};
use array::{ArrayIndex, ArrayOperation};
pub(crate) use array::{ArrayLemma, ArrayRole, Arrays, Generated, Read, Schema, Step};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum NodeKind<K> {
    Ground(Operator),
    BitVector(K),
    Unsupported,
}

pub(crate) struct NodeView<I, K> {
    pub(crate) kind: NodeKind<K>,
    pub(crate) sort: Sort,
    pub(crate) arguments: Vec<I>,
}

pub(crate) trait ReductionView {
    type Id: Copy + Eq + std::hash::Hash + Ord;
    type BvTag: Copy + Eq;
    type NodeError;
    type WidthError;

    fn node(&self, id: Self::Id) -> Result<NodeView<Self::Id, Self::BvTag>, Self::NodeError>;
    fn bv_width(&self, id: Self::Id) -> Result<std::num::NonZeroU32, Self::WidthError>;

    /// The identity epoch of the view's ids; a reduction checked under one epoch binds only that epoch.
    fn arena_epoch(&self) -> u64 {
        0
    }

    /// The operator and parameters of a bit-vector node the arithmetic schemas name, or `None`.
    fn arithmetic_shape(
        &self,
        _id: Self::Id,
    ) -> Result<Option<(super::bv_eval::BvKind, super::bv_eval::BvPayload)>, Self::WidthError> {
        Ok(None)
    }
}

use super::bv_eval::uf::POLL_INTERVAL;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Coverage {
    /// Every pair of applications of each function has exactly one checked lemma.
    Eager,
    /// A checked subset is sufficient for refinement, without a completeness claim.
    Partial,
}

/// Bounds one complete reduction check; each refinement round submits a fresh reduction.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct CheckBudget {
    pub(crate) nodes: u64,
    pub(crate) pairs: u64,
}

impl CheckBudget {
    pub(crate) const fn unbounded() -> Self {
        Self {
            nodes: u64::MAX,
            pairs: u64::MAX,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum CheckOperation {
    OriginalTraversal,
    Binding,
    Lemma,
    PairCoverage,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum CheckError<I, N, W> {
    InvalidIr(N),
    InvalidDeclaration(TermError),
    InvalidBitVector(W),
    UnsupportedSort(Sort),
    UnsupportedNode(I),
    DuplicateOriginalDeclaration(Declaration),
    MissingOriginalDeclaration(Declaration),
    DeclarationMismatch(I),
    DuplicateMapping(I),
    ExtraMapping(I),
    MissingMapping(I),
    ChangedNode(I),
    FreshResultRequired(I),
    OriginalDeclarationReused(Declaration),
    SharedResult(Declaration),
    WrongRoots,
    MalformedLemma(usize),
    DifferentFunction(usize),
    WrongPremise(usize),
    DuplicatePair(usize),
    MissingPairs {
        expected: u64,
        actual: u64,
    },
    /// The generated constant at this record position is not a fresh constant of its role.
    ArrayRecord(usize),
    /// The array lemma at this position is not its schema record's derivation.
    ArraySchema(usize),
    /// The original node's replacement is not a well-formed abstracted operation.
    ArithmeticMapping(I),
    /// The arithmetic lemma at this position is not its schema's derivation.
    ArithmeticSchema(usize),
    Incomplete(CheckOperation),
    Stopped(StopReason),
}

type ViewError<V> = CheckError<
    <V as ReductionView>::Id,
    <V as ReductionView>::NodeError,
    <V as ReductionView>::WidthError,
>;
type CheckResult<V, T> = Result<T, ViewError<V>>;
type CheckedNode<V> = (
    NodeKind<<V as ReductionView>::BvTag>,
    Sort,
    Vec<<V as ReductionView>::Id>,
);

impl<I, N, W> From<TermError> for CheckError<I, N, W> {
    fn from(value: TermError) -> Self {
        Self::InvalidDeclaration(value)
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct CheckedReduction {
    pub(crate) applications: usize,
    pub(crate) lemmas: usize,
}

struct CheckedApplication<V: ReductionView> {
    declaration: Declaration,
    arguments: Vec<V::Id>,
}

struct Originals<V: ReductionView> {
    order: Vec<V::Id>,
    applications: HashMap<V::Id, CheckedApplication<V>>,
    arrays: ArrayIndex<V>,
}

struct Bindings<V: ReductionView> {
    mapping: HashMap<V::Id, V::Id>,
    replacements: HashMap<V::Id, V::Id>,
    fresh: HashSet<Declaration>,
    arithmetic: HashMap<V::Id, arithmetic::ArithmeticDescriptor<V::Id>>,
}

struct Checker<'a, V: ReductionView> {
    context: &'a Context,
    arena: &'a V,
    control: &'a CheckControl,
    roles: &'a [ArrayRole],
    remaining: u64,
    until_poll: usize,
}

impl<V: ReductionView> Checker<'_, V> {
    fn visit(&mut self, operation: CheckOperation) -> CheckResult<V, ()> {
        if self.until_poll == 0 {
            self.control.poll().map_err(CheckError::Stopped)?;
            self.until_poll = POLL_INTERVAL;
        }
        self.until_poll -= 1;
        if self.remaining == 0 {
            return Err(CheckError::Incomplete(operation));
        }
        self.remaining -= 1;
        Ok(())
    }

    fn node(&mut self, id: V::Id, operation: CheckOperation) -> CheckResult<V, CheckedNode<V>> {
        self.visit(operation)?;
        let view = self.arena.node(id).map_err(CheckError::InvalidIr)?;
        Ok((view.kind, view.sort, view.arguments))
    }

    fn supported_sort(&self, node: V::Id, sort: Sort) -> CheckResult<V, ()> {
        if self.array_role(sort).is_some() {
            return Ok(());
        }
        match self.context.sort_descriptor(sort)? {
            SortDescriptor::Boolean => Ok(()),
            SortDescriptor::BitVector(width)
                if self
                    .arena
                    .bv_width(node)
                    .map_err(CheckError::InvalidBitVector)?
                    == *width =>
            {
                Ok(())
            }
            _ => Err(CheckError::UnsupportedSort(sort)),
        }
    }

    fn originals(
        &mut self,
        roots: &[V::Id],
        declarations: &HashSet<Declaration>,
    ) -> CheckResult<V, Originals<V>> {
        let mut seen = HashSet::default();
        let mut order = Vec::new();
        let mut applications = HashMap::default();
        let mut arrays = ArrayIndex {
            operations: HashMap::default(),
        };
        let mut pending = roots.to_vec();
        for &root in roots {
            let (_, sort, _) = self.node(root, CheckOperation::OriginalTraversal)?;
            if sort != self.context.bool_sort() {
                return Err(CheckError::WrongRoots);
            }
        }
        while let Some(id) = pending.pop() {
            self.visit(CheckOperation::OriginalTraversal)?;
            if !seen.insert(id) {
                continue;
            }
            let (kind, sort, arguments) = self.node(id, CheckOperation::OriginalTraversal)?;
            self.supported_sort(id, sort)?;
            let operation = self.array_operation(id, kind, sort, &arguments)?;
            if let Some(operation) = operation {
                arrays.operations.insert(id, (operation, arguments.clone()));
            }
            match kind {
                NodeKind::Ground(Operator::Apply(declaration)) => {
                    if !declarations.contains(&declaration) {
                        return Err(CheckError::MissingOriginalDeclaration(declaration));
                    }
                    let signature = self.context.declaration(declaration)?;
                    if signature.result != sort || signature.arguments.len() != arguments.len() {
                        return Err(CheckError::DeclarationMismatch(id));
                    }
                    for (&child, &expected) in arguments.iter().zip(signature.arguments) {
                        let (_, actual, _) = self.node(child, CheckOperation::OriginalTraversal)?;
                        if actual != expected {
                            return Err(CheckError::DeclarationMismatch(id));
                        }
                    }
                    if !arguments.is_empty() && operation.is_none() {
                        applications.insert(
                            id,
                            CheckedApplication {
                                declaration,
                                arguments: arguments.clone(),
                            },
                        );
                    }
                }
                NodeKind::Ground(_) | NodeKind::BitVector(_) => {}
                _ => return Err(CheckError::UnsupportedNode(id)),
            }
            pending.extend(arguments);
            order.push(id);
        }
        Ok(Originals {
            order,
            applications,
            arrays,
        })
    }

    fn binding(
        &mut self,
        order: &[V::Id],
        applications: &HashMap<V::Id, CheckedApplication<V>>,
        arrays: &ArrayIndex<V>,
        declarations: &HashSet<Declaration>,
        supplied: &[(V::Id, V::Id)],
    ) -> CheckResult<V, Bindings<V>> {
        // Array-valued nodes have no image; selects and array equalities map to fresh constants.
        let valued = |id: &V::Id| {
            matches!(
                arrays.operations.get(id),
                Some((
                    ArrayOperation::Store(_) | ArrayOperation::Ite(_) | ArrayOperation::Variable(_),
                    _
                ))
            )
        };
        let replaced = |id: &V::Id| {
            applications.contains_key(id)
                || matches!(
                    arrays.operations.get(id),
                    Some((ArrayOperation::Select(_) | ArrayOperation::Equal(_), _))
                )
        };
        let reachable: HashSet<_> = order.iter().copied().filter(|id| !valued(id)).collect();
        let mut mapping = HashMap::default();
        for &(original, reduced) in supplied {
            self.visit(CheckOperation::Binding)?;
            if !reachable.contains(&original) {
                return Err(CheckError::ExtraMapping(original));
            }
            if mapping.insert(original, reduced).is_some() {
                return Err(CheckError::DuplicateMapping(original));
            }
            self.arena.node(reduced).map_err(CheckError::InvalidIr)?;
        }
        for &original in order {
            if !valued(&original) && !mapping.contains_key(&original) {
                return Err(CheckError::MissingMapping(original));
            }
        }
        let mut replacements = HashMap::default();
        let mut arithmetic = HashMap::default();
        let mut fresh_declarations = HashSet::default();
        for &original in order {
            if valued(&original) {
                continue;
            }
            let reduced = mapping[&original];
            let (source_kind, source_sort, source_arguments) =
                self.node(original, CheckOperation::Binding)?;
            let (target_kind, target_sort, target_arguments) =
                self.node(reduced, CheckOperation::Binding)?;
            if source_sort != target_sort {
                return Err(CheckError::ChangedNode(original));
            }
            self.supported_sort(reduced, target_sort)?;
            let arithmetic_result = matches!(target_kind, NodeKind::Ground(Operator::Apply(_)))
                && self
                    .arena
                    .arithmetic_shape(original)
                    .map_err(CheckError::InvalidBitVector)?
                    .is_some_and(|(kind, _)| arithmetic::supported(kind));
            if replaced(&original) || arithmetic_result {
                let NodeKind::Ground(Operator::Apply(declaration)) = target_kind else {
                    return Err(CheckError::FreshResultRequired(original));
                };
                let signature = self.context.declaration(declaration)?;
                if !target_arguments.is_empty()
                    || !signature.arguments.is_empty()
                    || signature.result != source_sort
                {
                    return Err(CheckError::FreshResultRequired(original));
                }
                if declarations.contains(&declaration) {
                    return Err(CheckError::OriginalDeclarationReused(declaration));
                }
                if !fresh_declarations.insert(declaration) {
                    return Err(CheckError::SharedResult(declaration));
                }
                if arithmetic_result {
                    let descriptor = self.arithmetic_descriptor(original, reduced, &mapping)?;
                    arithmetic.insert(original, descriptor);
                } else {
                    replacements.insert(reduced, original);
                }
            } else {
                if source_kind != target_kind || source_arguments.len() != target_arguments.len() {
                    return Err(CheckError::ChangedNode(original));
                }
                for (&source, &target) in source_arguments.iter().zip(&target_arguments) {
                    self.visit(CheckOperation::Binding)?;
                    if mapping.get(&source) != Some(&target) {
                        return Err(CheckError::ChangedNode(original));
                    }
                }
            }
        }
        Ok(Bindings {
            mapping,
            replacements,
            fresh: fresh_declarations,
            arithmetic,
        })
    }

    fn equality(&mut self, id: V::Id, position: usize) -> CheckResult<V, [V::Id; 2]> {
        let (kind, sort, arguments) = self.node(id, CheckOperation::Lemma)?;
        if kind != NodeKind::Ground(Operator::Equal)
            || sort != self.context.bool_sort()
            || arguments.len() != 2
        {
            return Err(CheckError::MalformedLemma(position));
        }
        Ok([arguments[0], arguments[1]])
    }

    /// Premises retain left-to-right argument positions through the binary conjunction tree.
    fn antecedent(
        &mut self,
        root: V::Id,
        arity: usize,
        position: usize,
    ) -> CheckResult<V, Vec<V::Id>> {
        if arity == 1 {
            return Ok(vec![root]);
        }
        let mut pending = vec![root];
        let mut equalities = Vec::new();
        while let Some(id) = pending.pop() {
            let (kind, sort, arguments) = self.node(id, CheckOperation::Lemma)?;
            if sort != self.context.bool_sort() {
                return Err(CheckError::MalformedLemma(position));
            }
            match kind {
                NodeKind::Ground(Operator::And) if arguments.len() == 2 => {
                    pending.push(arguments[1]);
                    pending.push(arguments[0]);
                }
                NodeKind::Ground(Operator::Equal) => equalities.push(id),
                _ => return Err(CheckError::MalformedLemma(position)),
            }
            if equalities.len() > arity {
                return Err(CheckError::WrongPremise(position));
            }
        }
        if equalities.len() != arity {
            return Err(CheckError::WrongPremise(position));
        }
        Ok(equalities)
    }

    fn lemma(
        &mut self,
        lemma: V::Id,
        position: usize,
        applications: &HashMap<V::Id, CheckedApplication<V>>,
        mapping: &HashMap<V::Id, V::Id>,
        replacements: &HashMap<V::Id, V::Id>,
    ) -> CheckResult<V, (V::Id, V::Id)> {
        let (kind, sort, arguments) = self.node(lemma, CheckOperation::Lemma)?;
        if kind != NodeKind::Ground(Operator::Implies)
            || sort != self.context.bool_sort()
            || arguments.len() != 2
        {
            return Err(CheckError::MalformedLemma(position));
        }
        let results = self.equality(arguments[1], position)?;
        let left = *replacements
            .get(&results[0])
            .ok_or(CheckError::MalformedLemma(position))?;
        let right = *replacements
            .get(&results[1])
            .ok_or(CheckError::MalformedLemma(position))?;
        // Select congruence is an array schema; only function applications have this form.
        let first = applications
            .get(&left)
            .ok_or(CheckError::DifferentFunction(position))?;
        let second = applications
            .get(&right)
            .ok_or(CheckError::DifferentFunction(position))?;
        if left == right
            || first.declaration != second.declaration
            || first.arguments.len() != second.arguments.len()
        {
            return Err(CheckError::DifferentFunction(position));
        }
        let premises = self.antecedent(arguments[0], first.arguments.len(), position)?;
        for ((&lhs, &rhs), premise) in first.arguments.iter().zip(&second.arguments).zip(premises) {
            let actual = self.equality(premise, position)?;
            if actual != [mapping[&lhs], mapping[&rhs]] {
                return Err(CheckError::WrongPremise(position));
            }
        }
        Ok(if left < right {
            (left, right)
        } else {
            (right, left)
        })
    }
}

pub(crate) struct Reduction<'a, I> {
    pub(crate) original_declarations: &'a [Declaration],
    pub(crate) original_roots: &'a [I],
    pub(crate) supplied_mapping: &'a [(I, I)],
    pub(crate) reduced_roots: &'a [I],
    pub(crate) lemmas: &'a [I],
    pub(crate) coverage: Coverage,
}

pub(crate) fn check_uf_reduction<V: ReductionView>(
    context: &Context,
    arena: &V,
    reduction: Reduction<'_, V::Id>,
    budget: CheckBudget,
    control: &CheckControl,
) -> CheckResult<V, CheckedReduction> {
    check_array_reduction(context, arena, reduction, Arrays::none(), budget, control)
}

/// [`check_uf_reduction`] over arrays: the roles, the generated constants and the array lemmas.
pub(crate) fn check_array_reduction<V: ReductionView>(
    context: &Context,
    arena: &V,
    reduction: Reduction<'_, V::Id>,
    arrays: Arrays<'_, V::Id>,
    budget: CheckBudget,
    control: &CheckControl,
) -> CheckResult<V, CheckedReduction> {
    check_arithmetic_reduction(context, arena, reduction, arrays, &[], budget, control)
        .map(|(reduction, _)| reduction)
}

/// [`check_array_reduction`] that also accepts abstracted arithmetic results and these arithmetic lemmas.
pub(crate) fn check_arithmetic_reduction<V: ReductionView>(
    context: &Context,
    arena: &V,
    reduction: Reduction<'_, V::Id>,
    arrays: Arrays<'_, V::Id>,
    arithmetic_lemmas: &[ArithmeticLemma<V::Id>],
    budget: CheckBudget,
    control: &CheckControl,
) -> CheckResult<V, (CheckedReduction, AcceptedArithmetic<V::Id>)> {
    let Reduction {
        original_declarations,
        original_roots,
        supplied_mapping,
        reduced_roots,
        lemmas,
        coverage,
    } = reduction;
    let mut checker = Checker {
        context,
        arena,
        control,
        roles: arrays.roles,
        remaining: budget.nodes,
        until_poll: 0,
    };
    checker.check_roles()?;
    let mut declarations = HashSet::default();
    for &declaration in original_declarations {
        checker.visit(CheckOperation::OriginalTraversal)?;
        context.declaration(declaration)?;
        if !declarations.insert(declaration) {
            return Err(CheckError::DuplicateOriginalDeclaration(declaration));
        }
    }
    let Originals {
        order,
        applications,
        arrays: operations,
    } = checker.originals(original_roots, &declarations)?;
    let Bindings {
        mapping,
        replacements,
        mut fresh,
        arithmetic,
    } = checker.binding(
        &order,
        &applications,
        &operations,
        &declarations,
        supplied_mapping,
    )?;
    let generated = checker.generated(arrays.generated, &operations, &declarations, &mut fresh)?;
    if original_roots.len() != reduced_roots.len() {
        return Err(CheckError::WrongRoots);
    }
    for (&original, &reduced) in original_roots.iter().zip(reduced_roots) {
        checker.visit(CheckOperation::Binding)?;
        if mapping.get(&original) != Some(&reduced) {
            return Err(CheckError::WrongRoots);
        }
    }
    let actual = u64::try_from(lemmas.len())
        .map_err(|_| CheckError::Incomplete(CheckOperation::PairCoverage))?;
    if actual > budget.pairs {
        return Err(CheckError::Incomplete(CheckOperation::PairCoverage));
    }
    let mut pairs = HashSet::default();
    for (position, &lemma) in lemmas.iter().enumerate() {
        let pair = checker.lemma(lemma, position, &applications, &mapping, &replacements)?;
        if !pairs.insert(pair) {
            return Err(CheckError::DuplicatePair(position));
        }
    }
    let mut derived = HashSet::default();
    for (position, lemma) in arrays.lemmas.iter().enumerate() {
        checker.array_lemma(lemma, position, &operations, &generated, &mapping)?;
        if !derived.insert(lemma.node) {
            return Err(CheckError::ArraySchema(position));
        }
    }
    let binding = arithmetic::ReductionBinding::new(
        context,
        arena,
        &Reduction {
            original_declarations,
            original_roots,
            supplied_mapping,
            reduced_roots,
            lemmas,
            coverage,
        },
        &arrays,
    );
    let accepted_arithmetic = checker.arithmetic_lemmas(arithmetic_lemmas, &arithmetic, binding)?;
    if coverage == Coverage::Eager {
        let mut groups = HashMap::<Declaration, u64>::default();
        for application in applications.values() {
            checker.visit(CheckOperation::PairCoverage)?;
            let count = groups.entry(application.declaration).or_default();
            *count = count
                .checked_add(1)
                .ok_or(CheckError::Incomplete(CheckOperation::PairCoverage))?;
        }
        let mut expected = 0u64;
        for count in groups.into_values() {
            checker.visit(CheckOperation::PairCoverage)?;
            let (left, right) = if count % 2 == 0 {
                (count / 2, count - 1)
            } else {
                (count, (count - 1) / 2)
            };
            let group = left
                .checked_mul(right)
                .ok_or(CheckError::Incomplete(CheckOperation::PairCoverage))?;
            expected = expected
                .checked_add(group)
                .ok_or(CheckError::Incomplete(CheckOperation::PairCoverage))?;
            if expected > budget.pairs {
                return Err(CheckError::Incomplete(CheckOperation::PairCoverage));
            }
        }
        if actual != expected {
            return Err(CheckError::MissingPairs { expected, actual });
        }
    }
    control.poll().map_err(CheckError::Stopped)?;
    Ok((
        CheckedReduction {
            applications: applications.len(),
            lemmas: lemmas.len(),
        },
        accepted_arithmetic,
    ))
}
