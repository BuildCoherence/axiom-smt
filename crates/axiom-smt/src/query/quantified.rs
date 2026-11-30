use std::collections::{BTreeMap, HashSet};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Arc;

use super::{CapturedSort, DeclarationTable, LiveSignature, SnapshotSupport};
use super::{FxHashMap, QuerySnapshot, ScopeIdentity};
use crate::check_control::{CheckControl, ProducerFailure};
use crate::engine::ir::{BinderScope, IrArena, IrError, IrId, IrKind, Quantifier};
use crate::session::AssertionId;
use crate::term::quantified::{
    OriginalBinderLocation, OriginalFormulaRef, OriginalKind, OriginalNodeId, OriginalNodeView,
    OriginalPatternId, OriginalPatternView, OriginalRootId,
};
use crate::term::{Arity, Context, Operator, QuantifiedOperator, Sort, Term};

static NEXT_SYNTAX: AtomicU64 = AtomicU64::new(1);

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum OriginalLookupError {
    WrongCapture,
    UnknownOccurrence,
    ForeignSyntax,
    UnknownNode,
    StaleScope,
    AssumptionOrdinalOverflow,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum OriginalCaptureError {
    InvalidOccurrenceRoster,
    ForeignSource,
    UnknownSourceNode,
    UnboundIndex(u32),
    SortMismatch { expected: Sort, actual: Sort },
    InvalidArity,
    EmptyBinders,
    InvalidQuantifierBody,
    InvalidPatternLocation,
    InvalidAssumptionPolarity,
    UnsupportedSyntax,
    CapacityExhausted,
    StaleScope,
}

#[derive(Debug)]
struct OriginalNode {
    kind: OriginalKind,
    sort: Sort,
    arguments: Box<[OriginalNodeId]>,
    binders: Box<[Sort]>,
    ground_term: Option<Term>,
}

#[derive(Debug)]
struct CapturedAssertion {
    id: AssertionId,
    root: OriginalFormulaRef,
    source: OriginalRootId,
    scope: Arc<ScopeIdentity>,
}

#[derive(Debug)]
struct CapturedAssumption {
    ordinal: u32,
    root: OriginalFormulaRef,
    atom: OriginalFormulaRef,
    negated: bool,
    source: OriginalRootId,
    scope: Arc<ScopeIdentity>,
}

#[derive(Debug)]
struct OriginalPattern {
    id: OriginalPatternId,
    binder: OriginalBinderLocation,
    terms: Box<[OriginalNodeId]>,
}

impl OriginalPattern {
    fn view(&self) -> OriginalPatternView<'_> {
        OriginalPatternView {
            id: self.id,
            binder: &self.binder,
            terms: &self.terms,
        }
    }
}

#[derive(Debug)]
pub(crate) struct CapturedOriginals {
    owner: u64,
    nodes: Box<[OriginalNode]>,
    assertions: Box<[CapturedAssertion]>,
    assumptions: Box<[CapturedAssumption]>,
    patterns: Box<[OriginalPattern]>,
    pattern_indices: FxHashMap<OriginalBinderLocation, Box<[u32]>>,
}

impl CapturedOriginals {
    fn node(&self, id: OriginalNodeId) -> Result<OriginalNodeView<'_>, OriginalLookupError> {
        if id.owner() != self.owner {
            return Err(OriginalLookupError::ForeignSyntax);
        }
        let node = self
            .nodes
            .get(id.index() as usize)
            .ok_or(OriginalLookupError::UnknownNode)?;
        Ok(OriginalNodeView {
            kind: node.kind,
            sort: node.sort,
            arguments: &node.arguments,
            binders: &node.binders,
            ground_term: node.ground_term,
        })
    }

    fn root(&self, id: OriginalRootId) -> Result<OriginalFormulaRef, OriginalLookupError> {
        if id.owner() != self.owner {
            return Err(OriginalLookupError::ForeignSyntax);
        }
        let index = id.index() as usize;
        if let Some(assertion) = self.assertions.get(index) {
            return Ok(assertion.root);
        }
        self.assumptions
            .get(
                index
                    .checked_sub(self.assertions.len())
                    .ok_or(OriginalLookupError::UnknownOccurrence)?,
            )
            .map(|assumption| assumption.root)
            .ok_or(OriginalLookupError::UnknownOccurrence)
    }

    fn binder_environment(
        &self,
        location: &OriginalBinderLocation,
    ) -> Result<(OriginalNodeId, Vec<Sort>), OriginalLookupError> {
        let OriginalFormulaRef::Syntax(mut id) = self.root(location.root)? else {
            return Err(OriginalLookupError::UnknownNode);
        };
        let mut environment = Vec::new();
        for &position in &location.path {
            let node = self.node(id)?;
            if matches!(node.kind, OriginalKind::Forall | OriginalKind::Exists) {
                environment.extend_from_slice(node.binders);
            }
            id = *node
                .arguments
                .get(position as usize)
                .ok_or(OriginalLookupError::UnknownNode)?;
        }
        let node = self.node(id)?;
        if !matches!(node.kind, OriginalKind::Forall | OriginalKind::Exists) {
            return Err(OriginalLookupError::UnknownNode);
        }
        environment.extend_from_slice(node.binders);
        Ok((id, environment))
    }
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct OriginalAssertionView<'a> {
    pub(crate) id: AssertionId,
    pub(crate) root: OriginalFormulaRef,
    pub(crate) source: Option<OriginalRootId>,
    pub(crate) scope: &'a Arc<ScopeIdentity>,
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct OriginalAssumptionView<'a> {
    pub(crate) ordinal: u32,
    pub(crate) root: OriginalFormulaRef,
    pub(crate) atom: OriginalFormulaRef,
    pub(crate) negated: bool,
    pub(crate) source: Option<OriginalRootId>,
    pub(crate) scope: &'a Arc<ScopeIdentity>,
}

pub(crate) struct OriginalQueryView<'a> {
    snapshot: &'a QuerySnapshot,
}

impl QuerySnapshot {
    pub(crate) fn extend_bit_vector_literal(
        &mut self,
        sort: Sort,
        decimal: &str,
    ) -> Result<Operator, OriginalCaptureError> {
        let width = self
            .bit_vector_width(sort)
            .ok_or(OriginalCaptureError::ForeignSource)?;
        let mut context =
            Context::try_new().map_err(|_| OriginalCaptureError::CapacityExhausted)?;
        let term = context
            .bit_vector_literal(decimal, width)
            .map_err(|_| OriginalCaptureError::ForeignSource)?;
        let Operator::BitVector(operation) = context
            .term(term)
            .map_err(|_| OriginalCaptureError::ForeignSource)?
            .operator
        else {
            return Err(OriginalCaptureError::ForeignSource);
        };
        let mut descriptor = context
            .bit_vector_descriptor(operation)
            .map_err(|_| OriginalCaptureError::ForeignSource)?;
        descriptor.result = sort;
        if let Some((&existing, _)) = self
            .support
            .bit_vectors
            .iter()
            .chain(self.instance_operations.iter())
            .find(|(_, value)| **value == descriptor)
        {
            return Ok(Operator::BitVector(existing));
        }
        Arc::make_mut(&mut self.instance_operations).insert(operation, descriptor);
        Ok(Operator::BitVector(operation))
    }

    pub(crate) fn extend_bit_vector_logical_shift_right(
        &mut self,
        sort: Sort,
    ) -> Result<Operator, OriginalCaptureError> {
        self.extend_bit_vector_builtin(sort, crate::term::BitVectorOperator::Lshr)
    }

    pub(crate) fn extend_bit_vector_shift_left(
        &mut self,
        sort: Sort,
    ) -> Result<Operator, OriginalCaptureError> {
        self.extend_bit_vector_builtin(sort, crate::term::BitVectorOperator::Shl)
    }

    pub(crate) fn extend_bit_vector_negate(
        &mut self,
        sort: Sort,
    ) -> Result<Operator, OriginalCaptureError> {
        self.extend_bit_vector_builtin(sort, crate::term::BitVectorOperator::Negate)
    }

    fn extend_bit_vector_builtin(
        &mut self,
        sort: Sort,
        operator: crate::term::BitVectorOperator,
    ) -> Result<Operator, OriginalCaptureError> {
        let arity = if operator == crate::term::BitVectorOperator::Negate {
            1
        } else {
            2
        };
        let (operation, descriptor) =
            self.bit_vector_instance_descriptor(sort, sort, operator, arity)?;
        if let Some((&existing, _)) = self
            .support
            .bit_vectors
            .iter()
            .chain(self.instance_operations.iter())
            .find(|(_, value)| **value == descriptor)
        {
            return Ok(Operator::BitVector(existing));
        }
        self.insert_bit_vector_instance(operation, descriptor)
    }

    pub(crate) fn extend_bit_vector_projection(
        &mut self,
        argument: Sort,
        result: Sort,
        operator: crate::term::BitVectorOperator,
    ) -> Result<Operator, OriginalCaptureError> {
        if !matches!(
            operator,
            crate::term::BitVectorOperator::Extract(..)
                | crate::term::BitVectorOperator::ZeroExtend(_)
        ) {
            return Err(OriginalCaptureError::ForeignSource);
        }
        let (operation, descriptor) =
            self.bit_vector_instance_descriptor(argument, result, operator, 1)?;
        self.insert_bit_vector_instance(operation, descriptor)
    }

    fn bit_vector_instance_descriptor(
        &self,
        argument: Sort,
        result: Sort,
        operator: crate::term::BitVectorOperator,
        arity: usize,
    ) -> Result<
        (
            crate::term::BitVectorOperation,
            crate::term::BitVectorDescriptor,
        ),
        OriginalCaptureError,
    > {
        let width = self
            .bit_vector_width(argument)
            .ok_or(OriginalCaptureError::ForeignSource)?;
        let result_width = self
            .bit_vector_width(result)
            .ok_or(OriginalCaptureError::ForeignSource)?;
        let mut context =
            Context::try_new().map_err(|_| OriginalCaptureError::CapacityExhausted)?;
        let local = context
            .bit_vector_sort(width)
            .map_err(|_| OriginalCaptureError::ForeignSource)?;
        let arguments = [local, local];
        let operation = context
            .bit_vector_operation(operator, &arguments[..arity])
            .map_err(|_| OriginalCaptureError::ForeignSource)?;
        let mut descriptor = context
            .bit_vector_descriptor(operation)
            .map_err(|_| OriginalCaptureError::ForeignSource)?;
        if context
            .bit_vector_width(descriptor.result)
            .map_err(|_| OriginalCaptureError::ForeignSource)?
            != Some(result_width)
        {
            return Err(OriginalCaptureError::ForeignSource);
        }
        descriptor.arguments.fill(argument);
        descriptor.result = result;
        Ok((operation, descriptor))
    }

    fn insert_bit_vector_instance(
        &mut self,
        operation: crate::term::BitVectorOperation,
        descriptor: crate::term::BitVectorDescriptor,
    ) -> Result<Operator, OriginalCaptureError> {
        let operations = Arc::make_mut(&mut self.instance_operations);
        operations
            .try_reserve(1)
            .map_err(|_| OriginalCaptureError::CapacityExhausted)?;
        operations.insert(operation, descriptor);
        Ok(Operator::BitVector(operation))
    }

    /// Whether the query's assertions hold quantified syntax, whose originals
    /// the snapshot carries beside its ground capture.
    pub fn is_quantified(&self) -> bool {
        self.support.quantified_originals.is_some()
    }

    pub(crate) fn quantified_originals(&self) -> Option<&CapturedOriginals> {
        self.support.quantified_originals.as_deref()
    }

    pub(crate) fn originals_owner(&self) -> Option<u64> {
        self.quantified_originals().map(|originals| originals.owner)
    }

    pub(crate) fn original_view(&self) -> Result<OriginalQueryView<'_>, OriginalLookupError> {
        if self.assumptions.len() > u32::MAX as usize {
            return Err(OriginalLookupError::AssumptionOrdinalOverflow);
        }
        if !self.scope().is_live() {
            return Err(OriginalLookupError::StaleScope);
        }
        if let Some(originals) = self.quantified_originals() {
            if originals.assertions.iter().any(|a| !a.scope.is_live())
                || originals.assumptions.iter().any(|a| !a.scope.is_live())
            {
                return Err(OriginalLookupError::StaleScope);
            }
        }
        Ok(OriginalQueryView { snapshot: self })
    }
}

impl<'a> OriginalQueryView<'a> {
    pub(crate) fn assertions(&self) -> impl ExactSizeIterator<Item = OriginalAssertionView<'a>> {
        let snapshot = self.snapshot;
        let count = snapshot
            .quantified_originals()
            .map_or(snapshot.assertions.len(), |o| o.assertions.len());
        (0..count).map(move |index| {
            if let Some(originals) = snapshot.quantified_originals() {
                let a = &originals.assertions[index];
                OriginalAssertionView {
                    id: a.id,
                    root: a.root,
                    source: Some(a.source),
                    scope: &a.scope,
                }
            } else {
                let a = &snapshot.assertions[index];
                OriginalAssertionView {
                    id: a.id,
                    root: OriginalFormulaRef::Ground(a.term),
                    source: None,
                    scope: snapshot
                        .assertion_scope(a.id)
                        .expect("captured assertion scope"),
                }
            }
        })
    }

    pub(crate) fn assumptions(&self) -> impl ExactSizeIterator<Item = OriginalAssumptionView<'a>> {
        let snapshot = self.snapshot;
        let count = snapshot
            .quantified_originals()
            .map_or(snapshot.assumptions.len(), |o| o.assumptions.len());
        (0..count).map(move |index| {
            if let Some(originals) = snapshot.quantified_originals() {
                let a = &originals.assumptions[index];
                OriginalAssumptionView {
                    ordinal: a.ordinal,
                    root: a.root,
                    atom: a.atom,
                    negated: a.negated,
                    source: Some(a.source),
                    scope: &a.scope,
                }
            } else {
                let a = &snapshot.assumptions[index];
                OriginalAssumptionView {
                    ordinal: index as u32,
                    root: OriginalFormulaRef::Ground(a.term),
                    atom: OriginalFormulaRef::Ground(a.atom),
                    negated: a.negated,
                    source: None,
                    scope: snapshot.scope(),
                }
            }
        })
    }

    pub(crate) fn assertion(&self, id: AssertionId) -> Option<OriginalAssertionView<'a>> {
        self.assertions().find(|a| a.id == id)
    }
    pub(crate) fn assumption(&self, ordinal: u32) -> Option<OriginalAssumptionView<'a>> {
        self.assumptions()
            .nth(ordinal as usize)
            .filter(|a| a.ordinal == ordinal)
    }
    pub(crate) fn node(
        &self,
        id: OriginalNodeId,
    ) -> Result<OriginalNodeView<'a>, OriginalLookupError> {
        self.snapshot
            .quantified_originals()
            .ok_or(OriginalLookupError::UnknownNode)?
            .node(id)
    }

    pub(crate) fn binder(
        &self,
        location: &OriginalBinderLocation,
    ) -> Result<OriginalNodeView<'a>, OriginalLookupError> {
        let originals = self
            .snapshot
            .quantified_originals()
            .ok_or(OriginalLookupError::UnknownNode)?;
        let (id, _) = originals.binder_environment(location)?;
        originals.node(id)
    }

    pub(crate) fn patterns(
        &self,
        location: &OriginalBinderLocation,
    ) -> Result<impl ExactSizeIterator<Item = OriginalPatternView<'a>>, OriginalLookupError> {
        let originals = self
            .snapshot
            .quantified_originals()
            .ok_or(OriginalLookupError::UnknownNode)?;
        originals.binder_environment(location)?;
        let indices = originals
            .pattern_indices
            .get(location)
            .map_or(&[][..], |i| &i[..]);
        Ok(indices.iter().map(move |&index| {
            let p = &originals.patterns[index as usize];
            p.view()
        }))
    }
}

#[derive(Clone, Copy)]
enum InputFormula {
    Ground(Term),
    Syntax(IrId),
}
struct InputAssumption {
    ordinal: u32,
    root: InputFormula,
    atom: InputFormula,
    negated: bool,
}
struct InputPattern {
    root: u32,
    path: Box<[u32]>,
    terms: Vec<IrId>,
}
pub(crate) struct QuantifiedFixtureInputs {
    assertions: Vec<(AssertionId, InputFormula)>,
    assumptions: Vec<InputAssumption>,
    patterns: Vec<InputPattern>,
}

#[cfg(test)]
#[derive(Clone, Copy, Debug)]
pub(crate) struct FixtureNode(IrId);

#[cfg(test)]
pub(crate) mod smtlib_reader;

#[cfg(test)]
pub(crate) struct QuantifiedFixtureBuilder<'a> {
    seed: &'a QuerySnapshot,
    arena: IrArena,
    inputs: QuantifiedFixtureInputs,
}

impl QuantifiedFixtureInputs {
    /// Every assertion and assumption of `seed` as its ground term.
    fn ground(seed: &QuerySnapshot) -> Result<Self, OriginalCaptureError> {
        Ok(Self {
            assertions: seed
                .assertions
                .iter()
                .map(|a| (a.id, InputFormula::Ground(a.term)))
                .collect(),
            assumptions: seed
                .assumptions
                .iter()
                .enumerate()
                .map(|(ordinal, a)| {
                    Ok(InputAssumption {
                        ordinal: u32::try_from(ordinal)
                            .map_err(|_| OriginalCaptureError::CapacityExhausted)?,
                        root: InputFormula::Ground(a.term),
                        atom: InputFormula::Ground(a.atom),
                        negated: a.negated,
                    })
                })
                .collect::<Result<_, OriginalCaptureError>>()?,
            patterns: Vec::new(),
        })
    }
}

#[cfg(test)]
impl<'a> QuantifiedFixtureBuilder<'a> {
    pub(crate) fn new(seed: &'a QuerySnapshot) -> Result<Self, OriginalCaptureError> {
        Ok(Self {
            seed,
            arena: IrArena::try_new(seed.bool_sort()).map_err(source_error)?,
            inputs: QuantifiedFixtureInputs::ground(seed)?,
        })
    }

    pub(crate) fn ground(
        &mut self,
        operator: Operator,
        sort: Sort,
        arguments: &[FixtureNode],
    ) -> Result<FixtureNode, OriginalCaptureError> {
        let arguments: Vec<_> = arguments.iter().map(|node| node.0).collect();
        let id = if let Operator::Apply(declaration) = operator {
            let signature = self
                .seed
                .declaration(declaration)
                .ok_or(OriginalCaptureError::ForeignSource)?;
            check_sort(signature.result, sort)?;
            self.arena.intern_application(
                declaration,
                &signature.arguments,
                signature.result,
                &arguments,
            )
        } else {
            self.arena.intern_ground(operator, sort, &arguments)
        }
        .map_err(source_error)?;
        Ok(FixtureNode(id))
    }

    pub(crate) fn bound(
        &mut self,
        environment: &[Sort],
        index: u32,
    ) -> Result<FixtureNode, OriginalCaptureError> {
        let scope = self.arena.root_scope();
        let scope = if environment.is_empty() {
            scope
        } else {
            self.arena
                .enter_binders(&scope, environment)
                .map_err(source_error)?
        };
        self.arena
            .intern_bound(&scope, index)
            .map(FixtureNode)
            .map_err(source_error)
    }

    pub(crate) fn quantifier(
        &mut self,
        outer: &[Sort],
        kind: OriginalKind,
        binders: &[Sort],
        body: FixtureNode,
    ) -> Result<FixtureNode, OriginalCaptureError> {
        let kind = match kind {
            OriginalKind::Forall => crate::engine::ir::Quantifier::Forall,
            OriginalKind::Exists => crate::engine::ir::Quantifier::Exists,
            _ => return Err(OriginalCaptureError::InvalidQuantifierBody),
        };
        let scope = self.arena.root_scope();
        let scope = if outer.is_empty() {
            scope
        } else {
            self.arena
                .enter_binders(&scope, outer)
                .map_err(source_error)?
        };
        self.arena
            .intern_quantifier(&scope, kind, binders, body.0)
            .map(FixtureNode)
            .map_err(source_error)
    }

    pub(crate) fn assertion(
        &mut self,
        id: AssertionId,
        root: FixtureNode,
    ) -> Result<(), OriginalCaptureError> {
        let assertion = self
            .inputs
            .assertions
            .iter_mut()
            .find(|(source, _)| *source == id)
            .ok_or(OriginalCaptureError::InvalidOccurrenceRoster)?;
        assertion.1 = InputFormula::Syntax(root.0);
        Ok(())
    }

    pub(crate) fn assumption(
        &mut self,
        ordinal: u32,
        root: FixtureNode,
        atom: FixtureNode,
        negated: bool,
    ) -> Result<(), OriginalCaptureError> {
        let assumption = self
            .inputs
            .assumptions
            .get_mut(ordinal as usize)
            .ok_or(OriginalCaptureError::InvalidOccurrenceRoster)?;
        *assumption = InputAssumption {
            ordinal,
            root: InputFormula::Syntax(root.0),
            atom: InputFormula::Syntax(atom.0),
            negated,
        };
        Ok(())
    }

    pub(crate) fn pattern(&mut self, root: u32, path: &[u32], terms: &[FixtureNode]) {
        self.inputs.patterns.push(InputPattern {
            root,
            path: path.into(),
            terms: terms.iter().map(|node| node.0).collect(),
        });
    }

    pub(crate) fn finish(
        self,
        control: &CheckControl,
    ) -> Result<QuerySnapshot, ProducerFailure<OriginalCaptureError>> {
        QuerySnapshot::capture_quantified_fixture(self.seed, &self.arena, self.inputs, control)
    }
}

fn poll(control: &CheckControl) -> Result<(), ProducerFailure<OriginalCaptureError>> {
    control.poll().map_err(ProducerFailure::Stopped)
}
fn source_error(error: IrError) -> OriginalCaptureError {
    match error {
        IrError::ForeignEpoch => OriginalCaptureError::ForeignSource,
        _ => OriginalCaptureError::UnknownSourceNode,
    }
}

fn copy_source(
    seed: &QuerySnapshot,
    source: &IrArena,
    inputs: QuantifiedFixtureInputs,
    control: &CheckControl,
) -> Result<CapturedOriginals, ProducerFailure<OriginalCaptureError>> {
    poll(control)?;
    let owner = NEXT_SYNTAX
        .fetch_update(Ordering::Relaxed, Ordering::Relaxed, |next| {
            next.checked_add(1)
        })
        .map_err(|_| OriginalCaptureError::CapacityExhausted)?;
    let mut captured = CapturedOriginals {
        owner,
        nodes: Box::new([]),
        assertions: Box::new([]),
        assumptions: Box::new([]),
        patterns: Box::new([]),
        pattern_indices: FxHashMap::default(),
    };
    let mut nodes = Vec::new();
    let mut indices = FxHashMap::default();
    let mut ground_terms = FxHashMap::default();
    for index in 0..seed.term_table().len() as u32 {
        poll(control)?;
        let term = seed.term_table().node(index).term;
        if let Some(id) = seed.ir_id(term) {
            ground_terms.insert(id, term);
        }
    }
    let mut roots = Vec::new();
    roots.extend(inputs.assertions.iter().map(|(_, root)| *root));
    roots.extend(inputs.assumptions.iter().flat_map(|a| [a.root, a.atom]));
    roots.extend(
        inputs
            .patterns
            .iter()
            .flat_map(|p| p.terms.iter().copied().map(InputFormula::Syntax)),
    );
    for root in roots {
        let InputFormula::Syntax(root) = root else {
            continue;
        };
        let mut pending = vec![(root, false)];
        while let Some((id, emit)) = pending.pop() {
            poll(control)?;
            if indices.contains_key(&id) {
                continue;
            }
            let view = source.view(id).map_err(source_error)?;
            if !emit {
                pending.push((id, true));
                let children: Vec<_> = view.arguments().collect();
                pending.extend(children.into_iter().rev().map(|child| (child, false)));
                continue;
            }
            let kind = match view.kind {
                IrKind::Ground(op) => OriginalKind::Ground(op),
                IrKind::Bound(i) => OriginalKind::Bound(i),
                IrKind::Forall => OriginalKind::Forall,
                IrKind::Exists => OriginalKind::Exists,
                IrKind::StringRegLan(_) => {
                    return Err(OriginalCaptureError::UnsupportedSyntax.into())
                }
                IrKind::BitVector(_) => return Err(OriginalCaptureError::UnsupportedSyntax.into()),
                IrKind::Real(_) => return Err(OriginalCaptureError::UnsupportedSyntax.into()),
            };
            let index =
                u32::try_from(nodes.len()).map_err(|_| OriginalCaptureError::CapacityExhausted)?;
            let arguments = view.arguments().map(|child| indices[&child]).collect();
            nodes.push(OriginalNode {
                kind,
                sort: view.sort,
                arguments,
                binders: view.binders().into(),
                ground_term: ground_terms.get(&id).copied(),
            });
            indices.insert(id, OriginalNodeId::new(owner, index));
        }
    }
    captured.nodes = nodes.into_boxed_slice();
    let formula = |input| match input {
        InputFormula::Ground(t) => OriginalFormulaRef::Ground(t),
        InputFormula::Syntax(id) => OriginalFormulaRef::Syntax(indices[&id]),
    };
    let mut assertions = Vec::new();
    for (id, root) in inputs.assertions {
        poll(control)?;
        let scope = seed
            .assertion_scope(id)
            .ok_or(OriginalCaptureError::InvalidOccurrenceRoster)?;
        assertions.push(CapturedAssertion {
            id,
            root: formula(root),
            source: OriginalRootId::new(
                owner,
                u32::try_from(assertions.len())
                    .map_err(|_| OriginalCaptureError::CapacityExhausted)?,
            ),
            scope: Arc::clone(scope),
        });
    }
    let mut assumptions = Vec::new();
    for a in inputs.assumptions {
        poll(control)?;
        let index = assertions
            .len()
            .checked_add(assumptions.len())
            .and_then(|n| u32::try_from(n).ok())
            .ok_or(OriginalCaptureError::CapacityExhausted)?;
        assumptions.push(CapturedAssumption {
            ordinal: a.ordinal,
            root: formula(a.root),
            atom: formula(a.atom),
            negated: a.negated,
            source: OriginalRootId::new(owner, index),
            scope: Arc::clone(seed.scope()),
        });
    }
    captured.assertions = assertions.into_boxed_slice();
    captured.assumptions = assumptions.into_boxed_slice();
    let mut patterns = Vec::new();
    let mut groups: FxHashMap<OriginalBinderLocation, Vec<u32>> = FxHashMap::default();
    for p in inputs.patterns {
        poll(control)?;
        let index =
            u32::try_from(patterns.len()).map_err(|_| OriginalCaptureError::CapacityExhausted)?;
        let binder = OriginalBinderLocation {
            root: OriginalRootId::new(owner, p.root),
            path: p.path,
        };
        groups.entry(binder.clone()).or_default().push(index);
        patterns.push(OriginalPattern {
            id: OriginalPatternId::new(owner, index),
            binder,
            terms: p.terms.into_iter().map(|id| indices[&id]).collect(),
        });
    }
    captured.patterns = patterns.into_boxed_slice();
    captured.pattern_indices = groups
        .into_iter()
        .map(|(location, indices)| (location, indices.into_boxed_slice()))
        .collect();
    Ok(captured)
}

fn node_sort(
    originals: &CapturedOriginals,
    id: OriginalNodeId,
) -> Result<Sort, OriginalCaptureError> {
    originals
        .node(id)
        .map(|node| node.sort)
        .map_err(|_| OriginalCaptureError::ForeignSource)
}
fn check_sort(expected: Sort, actual: Sort) -> Result<(), OriginalCaptureError> {
    if expected == actual {
        Ok(())
    } else {
        Err(OriginalCaptureError::SortMismatch { expected, actual })
    }
}

fn validate_node(
    seed: &QuerySnapshot,
    originals: &CapturedOriginals,
    index: usize,
) -> Result<(), OriginalCaptureError> {
    let node = &originals.nodes[index];
    let boolean = seed.bool_sort();
    if seed.sort(node.sort).is_none() {
        return Err(OriginalCaptureError::ForeignSource);
    }
    for &argument in &node.arguments {
        if argument.owner() != originals.owner || argument.index() as usize >= index {
            return Err(OriginalCaptureError::ForeignSource);
        }
    }
    for &sort in &node.binders {
        if sort != boolean && !seed.live_sorts().any(|(live, _)| live == sort) {
            return Err(OriginalCaptureError::ForeignSource);
        }
    }
    if !matches!(node.kind, OriginalKind::Forall | OriginalKind::Exists) && !node.binders.is_empty()
    {
        return Err(OriginalCaptureError::InvalidQuantifierBody);
    }
    let argument_sort = |position| node_sort(originals, node.arguments[position]);
    let arity = |expected: Arity| {
        if expected.admits(node.arguments.len()) {
            Ok(())
        } else {
            Err(OriginalCaptureError::InvalidArity)
        }
    };
    match node.kind {
        OriginalKind::Bound(_) => {
            arity(Arity::Exact(0))?;
        }
        OriginalKind::Forall | OriginalKind::Exists => {
            if node.binders.is_empty() {
                return Err(OriginalCaptureError::EmptyBinders);
            }
            arity(Arity::Exact(1))?;
            if node.sort != boolean || argument_sort(0)? != boolean {
                return Err(OriginalCaptureError::InvalidQuantifierBody);
            }
        }
        OriginalKind::Ground(operator) => match operator {
            Operator::BitVector(operation) => {
                let descriptor = seed
                    .bit_vector_descriptor(operation)
                    .ok_or(OriginalCaptureError::ForeignSource)?;
                arity(Arity::Exact(descriptor.arguments.len()))?;
                check_sort(descriptor.result, node.sort)?;
                for (position, &expected) in descriptor.arguments.iter().enumerate() {
                    check_sort(expected, argument_sort(position)?)?;
                }
            }
            Operator::BoolConst(_) => {
                arity(Arity::Exact(0))?;
                check_sort(boolean, node.sort)?;
            }
            Operator::Apply(declaration) => {
                if !seed
                    .live_declarations()
                    .any(|(live, _)| live == declaration)
                {
                    return Err(OriginalCaptureError::ForeignSource);
                }
                let sig = seed
                    .declaration(declaration)
                    .ok_or(OriginalCaptureError::ForeignSource)?;
                arity(Arity::Exact(sig.arguments.len()))?;
                check_sort(sig.result, node.sort)?;
                for (position, &expected) in sig.arguments.iter().enumerate() {
                    check_sort(expected, argument_sort(position)?)?;
                }
            }
            Operator::Equal | Operator::Distinct => {
                arity(if operator == Operator::Equal {
                    Arity::Exact(2)
                } else {
                    Arity::AtLeast(2)
                })?;
                check_sort(boolean, node.sort)?;
                let expected = argument_sort(0)?;
                for position in 1..node.arguments.len() {
                    check_sort(expected, argument_sort(position)?)?;
                }
            }
            Operator::Not | Operator::And | Operator::Or | Operator::Implies | Operator::Xor => {
                arity(match operator {
                    Operator::Not => Arity::Exact(1),
                    Operator::And | Operator::Or => Arity::AtLeast(2),
                    _ => Arity::Exact(2),
                })?;
                check_sort(boolean, node.sort)?;
                for position in 0..node.arguments.len() {
                    check_sort(boolean, argument_sort(position)?)?;
                }
            }
            Operator::Ite => {
                arity(Arity::Exact(3))?;
                check_sort(boolean, argument_sort(0)?)?;
                check_sort(argument_sort(1)?, argument_sort(2)?)?;
                check_sort(argument_sort(1)?, node.sort)?;
            }
        },
    }
    if let Some(term) = node.ground_term {
        let view = seed.term(term).ok_or(OriginalCaptureError::ForeignSource)?;
        if node.kind != OriginalKind::Ground(view.operator)
            || node.sort != view.sort
            || node.arguments.len() != view.arguments.len()
            || node
                .arguments
                .iter()
                .zip(&view.arguments)
                .any(|(&argument, term)| {
                    originals.nodes[argument.index() as usize].ground_term != Some(*term)
                })
        {
            return Err(OriginalCaptureError::ForeignSource);
        }
    }
    Ok(())
}

fn validate_environment(
    originals: &CapturedOriginals,
    root: OriginalNodeId,
    mut environment: Vec<Sort>,
    control: &CheckControl,
) -> Result<(), ProducerFailure<OriginalCaptureError>> {
    enum Visit {
        Node(OriginalNodeId),
        Restore(usize),
    }
    let mut pending = vec![Visit::Node(root)];
    let mut visited = HashSet::new();
    while let Some(visit) = pending.pop() {
        poll(control)?;
        match visit {
            Visit::Restore(length) => environment.truncate(length),
            Visit::Node(id) => {
                if !visited.insert((id, environment.clone())) {
                    continue;
                }
                let node = originals
                    .node(id)
                    .map_err(|_| OriginalCaptureError::ForeignSource)?;
                match node.kind {
                    OriginalKind::Bound(index) => {
                        let position = environment
                            .len()
                            .checked_sub(1)
                            .and_then(|last| last.checked_sub(index as usize))
                            .ok_or(OriginalCaptureError::UnboundIndex(index))?;
                        check_sort(environment[position], node.sort)?;
                    }
                    OriginalKind::Forall | OriginalKind::Exists => {
                        let length = environment.len();
                        environment.extend_from_slice(node.binders);
                        pending.push(Visit::Restore(length));
                        pending.extend(node.arguments.iter().rev().copied().map(Visit::Node));
                    }
                    OriginalKind::Ground(_) => {
                        pending.extend(node.arguments.iter().rev().copied().map(Visit::Node));
                    }
                }
            }
        }
    }
    Ok(())
}

fn formula_equal(
    originals: &CapturedOriginals,
    left: OriginalFormulaRef,
    right: OriginalFormulaRef,
) -> bool {
    if left == right {
        return true;
    }
    match (left, right) {
        (OriginalFormulaRef::Ground(term), OriginalFormulaRef::Syntax(id))
        | (OriginalFormulaRef::Syntax(id), OriginalFormulaRef::Ground(term)) => originals
            .node(id)
            .is_ok_and(|node| node.ground_term == Some(term)),
        _ => false,
    }
}

fn validate(
    seed: &QuerySnapshot,
    originals: &CapturedOriginals,
    control: &CheckControl,
) -> Result<(), ProducerFailure<OriginalCaptureError>> {
    poll(control)?;
    if !seed.scope().is_live() {
        return Err(OriginalCaptureError::StaleScope.into());
    }
    let expected: HashSet<_> = seed.assertions.iter().map(|a| a.id).collect();
    let actual: HashSet<_> = originals.assertions.iter().map(|a| a.id).collect();
    if originals.assertions.len() != seed.assertions.len()
        || actual.len() != originals.assertions.len()
        || actual != expected
        || originals.assumptions.len() != seed.assumptions.len()
    {
        return Err(OriginalCaptureError::InvalidOccurrenceRoster.into());
    }
    for index in 0..originals.nodes.len() {
        poll(control)?;
        validate_node(seed, originals, index)?;
    }
    let validate_formula = |root| -> Result<(), ProducerFailure<OriginalCaptureError>> {
        poll(control)?;
        match root {
            OriginalFormulaRef::Ground(term) => {
                let node = seed.term(term).ok_or(OriginalCaptureError::ForeignSource)?;
                check_sort(seed.bool_sort(), node.sort)?;
            }
            OriginalFormulaRef::Syntax(id) => {
                check_sort(seed.bool_sort(), node_sort(originals, id)?)?;
                validate_environment(originals, id, Vec::new(), control)?;
            }
        }
        Ok(())
    };
    for (index, a) in originals.assertions.iter().enumerate() {
        poll(control)?;
        if a.id.owner() != seed.owner()
            || a.source != OriginalRootId::new(originals.owner, index as u32)
            || !Arc::ptr_eq(
                &a.scope,
                seed.assertion_scope(a.id)
                    .ok_or(OriginalCaptureError::InvalidOccurrenceRoster)?,
            )
            || !a.scope.is_live()
        {
            return Err(OriginalCaptureError::InvalidOccurrenceRoster.into());
        }
        validate_formula(a.root)?;
    }
    for (index, a) in originals.assumptions.iter().enumerate() {
        poll(control)?;
        if a.ordinal as usize != index
            || a.source
                != OriginalRootId::new(originals.owner, (originals.assertions.len() + index) as u32)
            || !Arc::ptr_eq(&a.scope, seed.scope())
            || !a.scope.is_live()
        {
            return Err(OriginalCaptureError::InvalidOccurrenceRoster.into());
        }
        validate_formula(a.root)?;
        validate_formula(a.atom)?;
        let sign_matches = if a.negated {
            match a.root {
                OriginalFormulaRef::Ground(t) => seed.term(t).is_some_and(|n| {
                    n.operator == Operator::Not
                        && n.arguments.len() == 1
                        && formula_equal(
                            originals,
                            OriginalFormulaRef::Ground(n.arguments[0]),
                            a.atom,
                        )
                }),
                OriginalFormulaRef::Syntax(id) => originals.node(id).is_ok_and(|n| {
                    n.kind == OriginalKind::Ground(Operator::Not)
                        && n.arguments.len() == 1
                        && formula_equal(
                            originals,
                            OriginalFormulaRef::Syntax(n.arguments[0]),
                            a.atom,
                        )
                }),
            }
        } else {
            formula_equal(originals, a.root, a.atom)
        };
        if !sign_matches {
            return Err(OriginalCaptureError::InvalidAssumptionPolarity.into());
        }
    }
    for (index, p) in originals.patterns.iter().enumerate() {
        poll(control)?;
        if p.id != OriginalPatternId::new(originals.owner, index as u32) || p.terms.is_empty() {
            return Err(OriginalCaptureError::InvalidPatternLocation.into());
        }
        let (_, environment) = originals
            .binder_environment(&p.binder)
            .map_err(|_| OriginalCaptureError::InvalidPatternLocation)?;
        for &term in &p.terms {
            validate_environment(originals, term, environment.clone(), control)?;
        }
    }
    Ok(())
}

fn publish(
    seed: &QuerySnapshot,
    originals: CapturedOriginals,
    control: &CheckControl,
) -> Result<QuerySnapshot, ProducerFailure<OriginalCaptureError>> {
    let support = originals_support(seed, originals, control)?;
    let mut snapshot = seed.clone();
    snapshot.support = Arc::new(support);
    Ok(snapshot)
}

/// The support of `seed` with `originals`, once they validate against it.
fn originals_support(
    seed: &QuerySnapshot,
    originals: CapturedOriginals,
    control: &CheckControl,
) -> Result<SnapshotSupport, ProducerFailure<OriginalCaptureError>> {
    validate(seed, &originals, control)?;
    let source = &seed.support;
    let support = SnapshotSupport {
        bit_vectors: source.bit_vectors.clone(),
        sorts: source
            .sorts
            .iter()
            .map(|(&sort, c)| {
                (
                    sort,
                    CapturedSort {
                        snapshot: c.snapshot.clone(),
                        descriptor: c.descriptor.clone(),
                    },
                )
            })
            .collect(),
        declarations: DeclarationTable {
            entries: source.declarations.entries.clone(),
            slots: source.declarations.slots.clone(),
        },
        terms: Arc::clone(&source.terms),
        signature: LiveSignature {
            sorts: source.signature.sorts.clone(),
            arrays: source.signature.arrays.clone(),
            #[cfg(feature = "proofs")]
            sort_aliases: source.signature.sort_aliases.clone(),
            declarations: source.signature.declarations.clone(),
            definitions: source.signature.definitions.clone(),
        },
        source_definitions: source.source_definitions.clone(),
        scope: source.scope.clone(),
        assertion_depths: source.assertion_depths.clone(),
        quantified_originals: Some(Arc::new(originals)),
    };
    poll(control)?;
    Ok(support)
}

#[cfg(test)]
impl QuerySnapshot {
    pub(crate) fn capture_quantified_fixture(
        seed: &QuerySnapshot,
        source: &IrArena,
        inputs: QuantifiedFixtureInputs,
        control: &CheckControl,
    ) -> Result<QuerySnapshot, ProducerFailure<OriginalCaptureError>> {
        let originals = copy_source(seed, source, inputs, control)?;
        publish(seed, originals, control)
    }
}

impl QuerySnapshot {
    /// Captures the originals of a query whose assertions at the slots of
    /// `quantified` hold quantified syntax, each with its term in `context`.
    /// `self` is the ground capture of the query, where each of those
    /// assertions has the root `true`; every other assertion and every
    /// assumption is ground. The trigger groups of a root quantifier become
    /// the trigger groups of its block; nested ones are dropped.
    pub(crate) fn capture_quantified(
        &mut self,
        context: &Context,
        quantified: &[(usize, Term)],
        control: &CheckControl,
    ) -> Result<(), ProducerFailure<OriginalCaptureError>> {
        let mut translator = SyntaxTranslator::new(context, self.bool_sort())?;
        let mut inputs = QuantifiedFixtureInputs::ground(self)?;
        for &(slot, term) in quantified {
            let (root, groups) = translator.formula(term, Some(control))?;
            let assertion = inputs
                .assertions
                .get_mut(slot)
                .ok_or(OriginalCaptureError::InvalidOccurrenceRoster)?;
            assertion.1 = InputFormula::Syntax(root);
            let root = u32::try_from(slot).map_err(|_| OriginalCaptureError::CapacityExhausted)?;
            for terms in groups {
                inputs.patterns.push(InputPattern {
                    root,
                    path: Box::new([]),
                    terms,
                });
            }
        }
        let mut seed = self.clone();
        let mut support = (*self.support).clone();
        for &sort in translator
            .environments
            .iter()
            .flat_map(|environment| environment.iter())
        {
            support
                .capture_sort(context, sort)
                .map_err(|_| OriginalCaptureError::ForeignSource)?;
            if sort != self.bool_sort() && !support.signature.sorts.contains(&sort) {
                support.signature.sorts.push(sort);
            }
        }
        let mut added_bit_vector_sorts = BTreeMap::new();
        for &(term, _) in translator.translated.keys() {
            poll(control)?;
            let node = context
                .term(term)
                .map_err(|_| OriginalCaptureError::ForeignSource)?;
            support
                .capture_sort(context, node.sort)
                .map_err(|_| OriginalCaptureError::ForeignSource)?;
            if node.sort != self.bool_sort() && !support.signature.sorts.contains(&node.sort) {
                let width = context
                    .bit_vector_width(node.sort)
                    .map_err(|_| OriginalCaptureError::ForeignSource)?
                    .ok_or(OriginalCaptureError::ForeignSource)?;
                added_bit_vector_sorts.insert(width, node.sort);
            }
            if let Operator::BitVector(operation) = node.operator {
                support
                    .capture_bit_vector(context, operation)
                    .map_err(|_| OriginalCaptureError::ForeignSource)?;
            }
        }
        // Replay compares signature positions across fresh contexts. Derived BV
        // sorts follow the existing signature in width order, independent of the DAG map.
        support
            .signature
            .sorts
            .extend(added_bit_vector_sorts.into_values());
        seed.support = Arc::new(support);
        let originals = copy_source(&seed, &translator.arena, inputs, control)?;
        self.support = Arc::new(originals_support(&seed, originals, control)?);
        Ok(())
    }
}

/// Translates session terms holding quantified syntax into the original
/// syntax of one IR arena. A run of directly nested quantifiers of one kind is
/// one quantifier over their variables, outermost first; a trigger group
/// means its body.
pub(crate) struct SyntaxTranslator<'c> {
    context: &'c Context,
    arena: IrArena,
    /// Each binder environment, outermost variable first, by its number.
    environments: Vec<Vec<Sort>>,
    numbers: FxHashMap<Vec<Sort>, u32>,
    translated: FxHashMap<(Term, u32), IrId>,
}

/// Work of [`SyntaxTranslator::translate`]: a term to translate in an
/// environment, or one whose children are translated.
enum Translation {
    Visit(Term, u32),
    Node(Term, u32),
    Quantifier {
        term: Term,
        environment: u32,
        kind: Quantifier,
        binders: Vec<Sort>,
        body: Term,
        inner: u32,
    },
    Alias(Term, u32, Term),
}

impl<'c> SyntaxTranslator<'c> {
    pub(crate) fn new(context: &'c Context, boolean: Sort) -> Result<Self, OriginalCaptureError> {
        let mut environments = Vec::new();
        environments
            .try_reserve(1)
            .map_err(|_| OriginalCaptureError::CapacityExhausted)?;
        environments.push(Vec::new());
        let mut numbers = FxHashMap::default();
        numbers
            .try_reserve(1)
            .map_err(|_| OriginalCaptureError::CapacityExhausted)?;
        numbers.insert(Vec::new(), 0);
        Ok(Self {
            context,
            arena: IrArena::try_new(boolean).map_err(translation_error)?,
            environments,
            numbers,
            translated: FxHashMap::default(),
        })
    }

    /// The translation of the closed formula `root`, and the trigger groups
    /// of its block when it is a quantifier.
    pub(crate) fn formula(
        &mut self,
        root: Term,
        control: Option<&CheckControl>,
    ) -> Result<(IrId, Vec<Vec<IrId>>), ProducerFailure<OriginalCaptureError>> {
        self.formula_inner(root, control).map_err(|error| {
            if matches!(
                error,
                ProducerFailure::Invalid(OriginalCaptureError::CapacityExhausted)
            ) {
                if let Some(control) = control {
                    return ProducerFailure::Stopped(
                        control
                            .exhaust(crate::check_control::ResourceKind::Memory)
                            .expect_err("memory exhaustion stops translation"),
                    );
                }
            }
            error
        })
    }

    fn formula_inner(
        &mut self,
        root: Term,
        control: Option<&CheckControl>,
    ) -> Result<(IrId, Vec<Vec<IrId>>), ProducerFailure<OriginalCaptureError>> {
        let id = self.translate(root, 0, control)?;
        let mut groups = Vec::new();
        if let Some((_, binders, mut body)) = self.block(root)? {
            let inner = self.environment(0, &binders)?;
            while let Some(view) = self.pattern(body)? {
                let terms: Vec<Term> = view.1;
                let mut group = Vec::new();
                group
                    .try_reserve(terms.len())
                    .map_err(|_| OriginalCaptureError::CapacityExhausted)?;
                for term in terms {
                    group.push(self.translate(term, inner, control)?);
                }
                groups
                    .try_reserve(1)
                    .map_err(|_| OriginalCaptureError::CapacityExhausted)?;
                groups.push(group);
                body = view.0;
            }
            groups.reverse();
        }
        Ok((id, groups))
    }

    /// The kind, the variables and the body of the block `term` begins, when
    /// it is a quantifier.
    fn block(
        &self,
        term: Term,
    ) -> Result<Option<(Quantifier, Vec<Sort>, Term)>, OriginalCaptureError> {
        let view = self.view(term)?;
        let (kind, sort) = match self.quantified(&view) {
            Some(QuantifiedOperator::Forall(sort)) => (Quantifier::Forall, sort),
            Some(QuantifiedOperator::Exists(sort)) => (Quantifier::Exists, sort),
            _ => return Ok(None),
        };
        let mut binders = Vec::new();
        binders
            .try_reserve(1)
            .map_err(|_| OriginalCaptureError::CapacityExhausted)?;
        binders.push(sort);
        let mut body = view.argument(0);
        loop {
            let view = self.view(body)?;
            match (kind, self.quantified(&view)) {
                (Quantifier::Forall, Some(QuantifiedOperator::Forall(sort)))
                | (Quantifier::Exists, Some(QuantifiedOperator::Exists(sort))) => {
                    binders
                        .try_reserve(1)
                        .map_err(|_| OriginalCaptureError::CapacityExhausted)?;
                    binders.push(sort);
                    body = view.argument(0);
                }
                _ => return Ok(Some((kind, binders, body))),
            }
        }
    }

    /// The body and the trigger terms of `term`, when it is a trigger group.
    fn pattern(&self, term: Term) -> Result<Option<(Term, Vec<Term>)>, OriginalCaptureError> {
        let view = self.view(term)?;
        if self.quantified(&view) != Some(QuantifiedOperator::Pattern) {
            return Ok(None);
        }
        let mut arguments = view.arguments();
        let body = arguments.next().ok_or(OriginalCaptureError::InvalidArity)?;
        let mut terms = Vec::new();
        terms
            .try_reserve(arguments.len())
            .map_err(|_| OriginalCaptureError::CapacityExhausted)?;
        terms.extend(arguments);
        Ok(Some((body, terms)))
    }

    /// The quantified operator `view` applies, when it applies a reserved
    /// declaration.
    fn quantified(&self, view: &crate::term::TermView<'c>) -> Option<QuantifiedOperator> {
        match view.operator {
            Operator::Apply(declaration) => self.context.quantified_operator(declaration),
            _ => None,
        }
    }

    fn view(&self, term: Term) -> Result<crate::term::TermView<'c>, OriginalCaptureError> {
        self.context
            .term(term)
            .map_err(|_| OriginalCaptureError::UnknownSourceNode)
    }

    /// The number of `outer` extended by `binders`.
    fn environment(&mut self, outer: u32, binders: &[Sort]) -> Result<u32, OriginalCaptureError> {
        let outer = &self.environments[outer as usize];
        let size = outer
            .len()
            .checked_add(binders.len())
            .ok_or(OriginalCaptureError::CapacityExhausted)?;
        let mut sorts = Vec::new();
        sorts
            .try_reserve_exact(size)
            .map_err(|_| OriginalCaptureError::CapacityExhausted)?;
        sorts.extend_from_slice(outer);
        sorts.extend_from_slice(binders);
        if let Some(&number) = self.numbers.get(&sorts) {
            return Ok(number);
        }
        let number = u32::try_from(self.environments.len())
            .map_err(|_| OriginalCaptureError::CapacityExhausted)?;
        let mut key = Vec::new();
        key.try_reserve_exact(size)
            .map_err(|_| OriginalCaptureError::CapacityExhausted)?;
        key.extend_from_slice(&sorts);
        self.environments
            .try_reserve(1)
            .map_err(|_| OriginalCaptureError::CapacityExhausted)?;
        self.numbers
            .try_reserve(1)
            .map_err(|_| OriginalCaptureError::CapacityExhausted)?;
        self.environments.push(sorts);
        self.numbers.insert(key, number);
        Ok(number)
    }

    fn remember(
        &mut self,
        term: Term,
        environment: u32,
        id: IrId,
    ) -> Result<(), OriginalCaptureError> {
        self.translated
            .try_reserve(1)
            .map_err(|_| OriginalCaptureError::CapacityExhausted)?;
        self.translated.insert((term, environment), id);
        Ok(())
    }

    fn scope(&self, environment: u32) -> Result<BinderScope, OriginalCaptureError> {
        let root = self.arena.root_scope();
        let sorts = &self.environments[environment as usize];
        if sorts.is_empty() {
            return Ok(root);
        }
        self.arena
            .enter_binders(&root, sorts)
            .map_err(translation_error)
    }

    /// The translation of `root` under the variables of `environment`.
    fn translate(
        &mut self,
        root: Term,
        environment: u32,
        control: Option<&CheckControl>,
    ) -> Result<IrId, ProducerFailure<OriginalCaptureError>> {
        let mut pending = Vec::new();
        pending
            .try_reserve(1)
            .map_err(|_| OriginalCaptureError::CapacityExhausted)?;
        pending.push(Translation::Visit(root, environment));
        while let Some(work) = pending.pop() {
            if let Some(control) = control {
                poll(control)?;
            }
            match work {
                Translation::Visit(term, environment) => {
                    if self.translated.contains_key(&(term, environment)) {
                        continue;
                    }
                    let view = self.view(term)?;
                    match self.quantified(&view) {
                        Some(QuantifiedOperator::Forall(_) | QuantifiedOperator::Exists(_)) => {
                            let (kind, binders, body) =
                                self.block(term)?.expect("a quantifier begins a block");
                            let inner = self.environment(environment, &binders)?;
                            pending
                                .try_reserve(2)
                                .map_err(|_| OriginalCaptureError::CapacityExhausted)?;
                            pending.push(Translation::Quantifier {
                                term,
                                environment,
                                kind,
                                binders,
                                body,
                                inner,
                            });
                            pending.push(Translation::Visit(body, inner));
                        }
                        Some(QuantifiedOperator::Pattern) => {
                            let body = view.argument(0);
                            pending
                                .try_reserve(2)
                                .map_err(|_| OriginalCaptureError::CapacityExhausted)?;
                            pending.push(Translation::Alias(term, environment, body));
                            pending.push(Translation::Visit(body, environment));
                        }
                        Some(QuantifiedOperator::Bound { index, sort }) => {
                            let scope = self.scope(environment)?;
                            let id = self
                                .arena
                                .intern_bound(&scope, index)
                                .map_err(translation_error)?;
                            check_sort(self.arena.view(id).map_err(translation_error)?.sort, sort)?;
                            self.remember(term, environment, id)?;
                        }
                        None => {
                            let additional = view
                                .arguments()
                                .len()
                                .checked_add(1)
                                .ok_or(OriginalCaptureError::CapacityExhausted)?;
                            pending
                                .try_reserve(additional)
                                .map_err(|_| OriginalCaptureError::CapacityExhausted)?;
                            pending.push(Translation::Node(term, environment));
                            pending.extend(
                                view.arguments()
                                    .map(|child| Translation::Visit(child, environment)),
                            );
                        }
                    }
                }
                Translation::Node(term, environment) => {
                    let view = self.view(term)?;
                    let mut arguments = Vec::new();
                    arguments
                        .try_reserve(view.arguments().len())
                        .map_err(|_| OriginalCaptureError::CapacityExhausted)?;
                    arguments.extend(
                        view.arguments()
                            .map(|child| self.translated[&(child, environment)]),
                    );
                    let id = if let Operator::BitVector(operation) = view.operator {
                        self.arena.intern_bit_vector_descriptor(
                            self.context,
                            operation,
                            view.sort,
                            &arguments,
                        )
                    } else if let Operator::Apply(declaration) = view.operator {
                        let signature = self
                            .context
                            .declaration(declaration)
                            .map_err(|_| OriginalCaptureError::UnknownSourceNode)?;
                        self.arena.intern_application(
                            declaration,
                            signature.arguments,
                            signature.result,
                            &arguments,
                        )
                    } else {
                        self.arena
                            .intern_ground(view.operator, view.sort, &arguments)
                    }
                    .map_err(translation_error)?;
                    self.remember(term, environment, id)?;
                }
                Translation::Quantifier {
                    term,
                    environment,
                    kind,
                    binders,
                    body,
                    inner,
                } => {
                    let scope = self.scope(environment)?;
                    let body = self.translated[&(body, inner)];
                    let id = self
                        .arena
                        .intern_quantifier(&scope, kind, &binders, body)
                        .map_err(translation_error)?;
                    self.remember(term, environment, id)?;
                }
                Translation::Alias(term, environment, body) => {
                    let id = self.translated[&(body, environment)];
                    self.remember(term, environment, id)?;
                }
            }
        }
        Ok(self.translated[&(root, environment)])
    }
}

fn translation_error(error: IrError) -> OriginalCaptureError {
    match error {
        IrError::UnboundVariable(index) => OriginalCaptureError::UnboundIndex(index),
        IrError::SortMismatch { expected, actual } => {
            OriginalCaptureError::SortMismatch { expected, actual }
        }
        IrError::Arity { .. } => OriginalCaptureError::InvalidArity,
        IrError::EmptyBinder => OriginalCaptureError::EmptyBinders,
        IrError::EpochExhausted | IrError::IdExhausted => OriginalCaptureError::CapacityExhausted,
        error => source_error(error),
    }
}

#[cfg(test)]
#[path = "quantified_operations_tests.rs"]
mod operation_tests;

#[cfg(test)]
mod tests {
    #[test]
    fn allocation_syntax_translation_returns_capacity_or_memory() {
        use crate::check_control::{ResourceKind, StopReason};
        let mut context = Context::new();
        let truth = context.bool_const(true).unwrap();
        let root = context
            .construct(Operator::And, &vec![truth; 4096])
            .unwrap();
        for controlled in [false, true] {
            let control = control();
            let mut translator = SyntaxTranslator::new(&context, context.bool_sort()).unwrap();
            let result = crate::engine::sat::tests::refusing_allocations_from(4096, || {
                translator.formula(root, controlled.then_some(&control))
            });
            if controlled {
                let reason = StopReason::ResourceExhausted(ResourceKind::Memory);
                assert!(
                    matches!(result, Err(ProducerFailure::Stopped(actual)) if actual == reason)
                );
                assert_eq!(control.poll(), Err(reason));
            } else {
                assert!(matches!(
                    result,
                    Err(ProducerFailure::Invalid(
                        OriginalCaptureError::CapacityExhausted
                    ))
                ));
            }
            let mut translator = SyntaxTranslator::new(&context, context.bool_sort()).unwrap();
            assert!(translator
                .formula(root, Some(&CheckControl::new(&CheckLimits::default())))
                .is_ok());
        }
    }
    use super::*;
    use crate::certify::{CertificateChecker, CertificateError, CheckBinding, UnsatEvidenceLevel};
    use crate::engine::ir::Quantifier;
    use crate::query::{CancellationToken, CheckLimits, ProofMode, QueryCaptureIdentity};
    use crate::session::Session;
    use crate::term::Declaration;
    use std::cell::Cell;
    use std::rc::Rc;
    use std::time::Duration;

    struct Fixture {
        session: Session,
        seed: QuerySnapshot,
        u: Sort,
        v: Sort,
        r: Declaration,
        f: Declaration,
        g: Declaration,
        guard: Declaration,
    }

    fn fixture() -> Fixture {
        fixture_with_scoped_assertions(true)
    }

    fn fixture_with_scoped_assertions(scoped: bool) -> Fixture {
        let mut session = Session::new();
        let u = session.declare_sort("U").unwrap();
        let v = session.declare_sort("V").unwrap();
        let boolean = session.bool_sort();
        let r = session.declare("R", &[u, v], boolean).unwrap();
        let f = session.declare("f", &[u], u).unwrap();
        let g = session.declare("g", &[u], u).unwrap();
        let guard = session.declare("guard", &[], boolean).unwrap();
        let p = session.apply(guard, &[]).unwrap();
        let not_p = session.construct(Operator::Not, &[p]).unwrap();
        let yes = session.bool_const(true).unwrap();
        if scoped {
            session.push(1).unwrap();
        }
        session.assert(yes, None).unwrap();
        session.assert(yes, None).unwrap();
        if !scoped {
            session.push(1).unwrap();
        }
        let seed = session
            .prepare_query(&[p, p, not_p], CheckLimits::default())
            .unwrap();
        Fixture {
            session,
            seed,
            u,
            v,
            r,
            f,
            g,
            guard,
        }
    }

    fn control() -> CheckControl {
        CheckControl::new(&CheckLimits::default())
    }
    fn syntax(reference: OriginalFormulaRef) -> OriginalNodeId {
        let OriginalFormulaRef::Syntax(id) = reference else {
            panic!("expected captured syntax")
        };
        id
    }

    fn mixed(f: &Fixture) -> (IrArena, IrId, IrId, IrId, IrId) {
        let mut arena = IrArena::try_new(f.seed.bool_sort()).unwrap();
        let root_scope = arena.root_scope();
        let scope = arena.enter_binders(&root_scope, &[f.u, f.v]).unwrap();
        let x = arena.intern_bound(&scope, 1).unwrap();
        let y = arena.intern_bound(&scope, 0).unwrap();
        let body = arena
            .intern_application(f.r, &[f.u, f.v], f.seed.bool_sort(), &[x, y])
            .unwrap();
        let root = arena
            .intern_quantifier(&root_scope, Quantifier::Forall, &[f.u, f.v], body)
            .unwrap();
        let fx = arena.intern_application(f.f, &[f.u], f.u, &[x]).unwrap();
        let gx = arena.intern_application(f.g, &[f.u], f.u, &[x]).unwrap();
        let no = arena
            .intern_ground(Operator::BoolConst(false), f.seed.bool_sort(), &[])
            .unwrap();
        (arena, root, no, fx, gx)
    }

    fn inputs(seed: &QuerySnapshot, root: IrId, second: IrId) -> QuantifiedFixtureInputs {
        QuantifiedFixtureInputs {
            assertions: vec![
                (seed.assertions[0].id, InputFormula::Syntax(root)),
                (seed.assertions[1].id, InputFormula::Syntax(second)),
            ],
            assumptions: seed
                .assumptions
                .iter()
                .enumerate()
                .map(|(ordinal, a)| InputAssumption {
                    ordinal: ordinal as u32,
                    root: InputFormula::Ground(a.term),
                    atom: InputFormula::Ground(a.atom),
                    negated: a.negated,
                })
                .collect(),
            patterns: Vec::new(),
        }
    }

    fn capture(f: &Fixture, arena: &IrArena, root: IrId, second: IrId) -> QuerySnapshot {
        QuerySnapshot::capture_quantified_fixture(
            &f.seed,
            arena,
            inputs(&f.seed, root, second),
            &control(),
        )
        .unwrap()
    }

    fn draft(f: &Fixture, arena: &IrArena, root: IrId, second: IrId) -> CapturedOriginals {
        copy_source(&f.seed, arena, inputs(&f.seed, root, second), &control()).unwrap()
    }

    fn invalid(
        result: Result<QuerySnapshot, ProducerFailure<OriginalCaptureError>>,
    ) -> OriginalCaptureError {
        match result {
            Err(ProducerFailure::Invalid(error)) => error,
            other => panic!("expected invalid capture, got {other:?}"),
        }
    }

    fn location(snapshot: &QuerySnapshot, index: usize, path: &[u32]) -> OriginalBinderLocation {
        OriginalBinderLocation {
            root: snapshot
                .original_view()
                .unwrap()
                .assertions()
                .nth(index)
                .unwrap()
                .source
                .unwrap(),
            path: path.into(),
        }
    }

    #[test]
    fn quantified_capture_preserves_bound_indices_and_mixed_binder_order() {
        let f = fixture();
        let (arena, root, no, _, _) = mixed(&f);
        let snapshot = capture(&f, &arena, root, no);
        let binding = CheckBinding::for_snapshot(&snapshot).unwrap();
        let view = binding.originals(&snapshot).unwrap();
        let root = view
            .node(syntax(
                view.assertion(f.seed.assertions[0].id).unwrap().root,
            ))
            .unwrap();
        assert_eq!(root.kind, OriginalKind::Forall);
        assert_eq!(root.binders, &[f.u, f.v]);
        let body = view.node(root.arguments[0]).unwrap();
        assert_eq!(body.kind, OriginalKind::Ground(Operator::Apply(f.r)));
        let x = view.node(body.arguments[0]).unwrap();
        let y = view.node(body.arguments[1]).unwrap();
        assert_eq!((x.kind, x.sort), (OriginalKind::Bound(1), f.u));
        assert_eq!((y.kind, y.sort), (OriginalKind::Bound(0), f.v));
        assert!(x.ground_term.is_none());
        assert!(snapshot
            .quantified_originals()
            .unwrap()
            .nodes
            .iter()
            .enumerate()
            .all(|(i, n)| n.arguments.iter().all(|a| (a.index() as usize) < i)));
    }

    #[test]
    fn nested_shadowing_resolves_the_innermost_binder() {
        let f = fixture();
        let mut arena = IrArena::try_new(f.seed.bool_sort()).unwrap();
        let scope = arena.root_scope();
        let outer = arena.enter_binders(&scope, &[f.u]).unwrap();
        let inner = arena.enter_binders(&outer, &[f.v]).unwrap();
        let x = arena.intern_bound(&inner, 1).unwrap();
        let shadow = arena.intern_bound(&inner, 0).unwrap();
        let body = arena
            .intern_application(f.r, &[f.u, f.v], f.seed.bool_sort(), &[x, shadow])
            .unwrap();
        let exists = arena
            .intern_quantifier(&outer, Quantifier::Exists, &[f.v], body)
            .unwrap();
        let forall = arena
            .intern_quantifier(&scope, Quantifier::Forall, &[f.u], exists)
            .unwrap();
        let snapshot = capture(&f, &arena, forall, forall);
        let view = snapshot.original_view().unwrap();
        let inner_location = location(&snapshot, 0, &[0]);
        let inner = view.binder(&inner_location).unwrap();
        assert_eq!(
            (inner.kind, inner.binders),
            (OriginalKind::Exists, &[f.v][..])
        );
        let body = view.node(inner.arguments[0]).unwrap();
        assert_eq!(
            view.node(body.arguments[0]).unwrap().kind,
            OriginalKind::Bound(1)
        );
        assert_eq!(
            view.node(body.arguments[1]).unwrap().kind,
            OriginalKind::Bound(0)
        );
        let mut bad = draft(&f, &arena, forall, forall);
        let x = bad
            .nodes
            .iter()
            .position(|n| n.kind == OriginalKind::Bound(0))
            .unwrap();
        bad.nodes[x].kind = OriginalKind::Bound(1);
        assert_eq!(
            invalid(publish(&f.seed, bad, &control())),
            OriginalCaptureError::SortMismatch {
                expected: f.u,
                actual: f.v
            }
        );
    }

    #[test]
    fn shared_open_node_is_checked_in_every_binder_environment() {
        let f = fixture();
        let mut arena = IrArena::try_new(f.seed.bool_sort()).unwrap();
        let scope = arena.root_scope();
        let bound_scope = arena.enter_binders(&scope, &[f.u]).unwrap();
        let x = arena.intern_bound(&bound_scope, 0).unwrap();
        let body = arena
            .intern_ground(Operator::Equal, f.seed.bool_sort(), &[x, x])
            .unwrap();
        let q = arena
            .intern_quantifier(&scope, Quantifier::Forall, &[f.u], body)
            .unwrap();
        let mut bad = draft(&f, &arena, q, q);
        let q_id = syntax(bad.assertions[0].root);
        let body_id = bad.nodes[q_id.index() as usize].arguments[0];
        let mut nodes = std::mem::take(&mut bad.nodes).into_vec();
        let second = OriginalNodeId::new(bad.owner, nodes.len() as u32);
        nodes.push(OriginalNode {
            kind: OriginalKind::Forall,
            sort: f.seed.bool_sort(),
            arguments: vec![body_id].into(),
            binders: vec![f.v].into(),
            ground_term: None,
        });
        let root = OriginalNodeId::new(bad.owner, nodes.len() as u32);
        nodes.push(OriginalNode {
            kind: OriginalKind::Ground(Operator::And),
            sort: f.seed.bool_sort(),
            arguments: vec![q_id, second].into(),
            binders: Box::new([]),
            ground_term: None,
        });
        bad.nodes = nodes.into_boxed_slice();
        bad.assertions[0].root = OriginalFormulaRef::Syntax(root);
        assert_eq!(
            invalid(publish(&f.seed, bad, &control())),
            OriginalCaptureError::SortMismatch {
                expected: f.v,
                actual: f.u
            }
        );
    }

    #[test]
    fn bad_bound_indices_and_sorts_reject_before_publication() {
        let f = fixture();
        let (arena, root, no, _, _) = mixed(&f);
        let mut bad = draft(&f, &arena, root, no);
        let index = bad
            .nodes
            .iter()
            .position(|n| n.kind == OriginalKind::Bound(0))
            .unwrap();
        bad.nodes[index].kind = OriginalKind::Bound(9);
        assert_eq!(
            invalid(publish(&f.seed, bad, &control())),
            OriginalCaptureError::UnboundIndex(9)
        );
        let mut bad = draft(&f, &arena, root, no);
        bad.nodes[index].sort = f.u;
        assert!(matches!(
            invalid(publish(&f.seed, bad, &control())),
            OriginalCaptureError::SortMismatch { .. }
        ));
    }

    #[test]
    fn common_ground_operators_and_application_signatures_are_exact() {
        let f = fixture();
        let (mut arena, root, no, _, _) = mixed(&f);
        let b = f.seed.bool_sort();
        let yes = arena
            .intern_ground(Operator::BoolConst(true), b, &[])
            .unwrap();
        let p = arena.intern_application(f.guard, &[], b, &[]).unwrap();
        let operators = [
            Operator::Equal,
            Operator::Distinct,
            Operator::Not,
            Operator::And,
            Operator::Or,
            Operator::Implies,
            Operator::Xor,
            Operator::Ite,
        ];
        let mut terms = vec![yes, no, p, root];
        for op in operators {
            let args = match op {
                Operator::Not => vec![no],
                Operator::Ite => vec![p, yes, no],
                _ => vec![yes, no],
            };
            terms.push(arena.intern_ground(op, b, &args).unwrap());
        }
        let all = arena.intern_ground(Operator::And, b, &terms).unwrap();
        let snapshot = capture(&f, &arena, all, no);
        for op in operators {
            assert!(snapshot
                .quantified_originals()
                .unwrap()
                .nodes
                .iter()
                .any(|n| n.kind == OriginalKind::Ground(op)));
        }
        let mut bad = draft(&f, &arena, root, no);
        let index = bad
            .nodes
            .iter()
            .position(|n| n.kind == OriginalKind::Ground(Operator::Apply(f.r)))
            .unwrap();
        bad.nodes[index].arguments = Box::new([]);
        assert_eq!(
            invalid(publish(&f.seed, bad, &control())),
            OriginalCaptureError::InvalidArity
        );
        let mut other = Session::new();
        let foreign = other.declare("R", &[], other.bool_sort()).unwrap();
        let mut bad = draft(&f, &arena, root, no);
        bad.nodes[index].kind = OriginalKind::Ground(Operator::Apply(foreign));
        assert_eq!(
            invalid(publish(&f.seed, bad, &control())),
            OriginalCaptureError::ForeignSource
        );
    }

    #[test]
    fn quantifier_shapes_require_nonempty_binders_and_boolean_body() {
        let f = fixture();
        let (arena, root, no, _, _) = mixed(&f);
        let mut bad = draft(&f, &arena, root, no);
        let index = syntax(bad.assertions[0].root).index() as usize;
        bad.nodes[index].binders = Box::new([]);
        assert_eq!(
            invalid(publish(&f.seed, bad, &control())),
            OriginalCaptureError::EmptyBinders
        );
        let mut bad = draft(&f, &arena, root, no);
        bad.nodes[index].arguments = Box::new([]);
        assert_eq!(
            invalid(publish(&f.seed, bad, &control())),
            OriginalCaptureError::InvalidArity
        );
        let mut bad = draft(&f, &arena, root, no);
        bad.nodes[index].sort = f.u;
        assert_eq!(
            invalid(publish(&f.seed, bad, &control())),
            OriginalCaptureError::InvalidQuantifierBody
        );
        let mut bad = draft(&f, &arena, root, no);
        let child = bad.nodes[index].arguments[0].index() as usize;
        bad.nodes[child].sort = f.u;
        assert_eq!(
            validate_node(&f.seed, &bad, index),
            Err(OriginalCaptureError::InvalidQuantifierBody)
        );
    }

    #[test]
    fn duplicate_original_assertions_retain_distinct_occurrences() {
        let f = fixture();
        let (arena, root, _, _, _) = mixed(&f);
        let snapshot = capture(&f, &arena, root, root);
        let view = snapshot.original_view().unwrap();
        let first = view.assertion(f.seed.assertions[0].id).unwrap();
        let second = view.assertion(f.seed.assertions[1].id).unwrap();
        assert_ne!(first.id, second.id);
        assert_ne!(first.source, second.source);
        assert_eq!(first.root, second.root);
        assert!(Arc::ptr_eq(first.scope, second.scope));
        assert_eq!(view.assertions().len(), 2);
    }

    #[test]
    fn repeated_assumptions_preserve_ordinal_atom_and_polarity() {
        let f = fixture();
        let (mut arena, root, no, _, _) = mixed(&f);
        let negative = arena
            .intern_ground(Operator::Not, f.seed.bool_sort(), &[root])
            .unwrap();
        let mut input = inputs(&f.seed, root, no);
        input.assumptions = vec![
            InputAssumption {
                ordinal: 0,
                root: InputFormula::Syntax(root),
                atom: InputFormula::Syntax(root),
                negated: false,
            },
            InputAssumption {
                ordinal: 1,
                root: InputFormula::Syntax(root),
                atom: InputFormula::Syntax(root),
                negated: false,
            },
            InputAssumption {
                ordinal: 2,
                root: InputFormula::Syntax(negative),
                atom: InputFormula::Syntax(root),
                negated: true,
            },
        ];
        let snapshot =
            QuerySnapshot::capture_quantified_fixture(&f.seed, &arena, input, &control()).unwrap();
        let view = snapshot.original_view().unwrap();
        assert_eq!(view.assumptions().len(), 3);
        let a: Vec<_> = view.assumptions().collect();
        assert_eq!(
            a.iter().map(|a| a.ordinal).collect::<Vec<_>>(),
            vec![0, 1, 2]
        );
        assert_eq!(a[0].root, a[1].root);
        assert_ne!(a[0].source, a[1].source);
        assert!(a[2].negated);
        assert_ne!(a[2].root, a[2].atom);
        assert_eq!(view.assumption(2).unwrap().atom, a[0].root);
        assert!(view.assumption(3).is_none());
        assert!(Arc::ptr_eq(a[0].scope, a[2].scope));
        let mut bad = draft(&f, &arena, root, no);
        bad.assumptions[2].negated = false;
        assert_eq!(
            invalid(publish(&f.seed, bad, &control())),
            OriginalCaptureError::InvalidAssumptionPolarity
        );
    }

    #[test]
    fn original_pattern_groups_bind_occurrence_and_binder_path() {
        let f = fixture();
        let (arena, root, _, fx, gx) = mixed(&f);
        let mut input = inputs(&f.seed, root, root);
        input.patterns = vec![
            InputPattern {
                root: 0,
                path: Box::new([]),
                terms: vec![fx, gx],
            },
            InputPattern {
                root: 1,
                path: Box::new([]),
                terms: vec![gx],
            },
            InputPattern {
                root: 0,
                path: Box::new([]),
                terms: vec![gx, fx],
            },
        ];
        let snapshot =
            QuerySnapshot::capture_quantified_fixture(&f.seed, &arena, input, &control()).unwrap();
        let view = snapshot.original_view().unwrap();
        let first = location(&snapshot, 0, &[]);
        let second = location(&snapshot, 1, &[]);
        let groups: Vec<_> = view.patterns(&first).unwrap().collect();
        assert_eq!(
            groups.iter().map(|p| p.id.index()).collect::<Vec<_>>(),
            vec![0, 2]
        );
        assert_eq!(groups[0].binder, &first);
        assert_eq!(
            view.node(groups[0].terms[0]).unwrap().kind,
            OriginalKind::Ground(Operator::Apply(f.f))
        );
        assert_eq!(
            view.node(groups[0].terms[1]).unwrap().kind,
            OriginalKind::Ground(Operator::Apply(f.g))
        );
        assert_eq!(
            view.patterns(&second).unwrap().next().unwrap().id.index(),
            1
        );
        assert!(view.patterns(&location(&snapshot, 0, &[0])).is_err());
        let foreign = OriginalBinderLocation {
            root: OriginalRootId::new(first.root.owner() + 1, 0),
            path: Box::new([]),
        };
        assert!(matches!(
            view.patterns(&foreign),
            Err(OriginalLookupError::ForeignSyntax)
        ));
        let mut bad = draft(&f, &arena, root, root);
        bad.patterns = vec![OriginalPattern {
            id: OriginalPatternId::new(bad.owner, 0),
            binder: OriginalBinderLocation {
                root: OriginalRootId::new(bad.owner, 0),
                path: vec![0].into(),
            },
            terms: vec![syntax(bad.assertions[0].root)].into(),
        }]
        .into();
        assert_eq!(
            invalid(publish(&f.seed, bad, &control())),
            OriginalCaptureError::InvalidPatternLocation
        );
    }

    #[test]
    fn captured_syntax_is_independent_of_later_arena_growth() {
        let f = fixture();
        let (mut arena, root, no, _, _) = mixed(&f);
        let snapshot = capture(&f, &arena, root, no);
        let id = syntax(
            snapshot
                .original_view()
                .unwrap()
                .assertions()
                .next()
                .unwrap()
                .root,
        );
        let count = snapshot.quantified_originals().unwrap().nodes.len();
        let before = snapshot
            .quantified_originals()
            .unwrap()
            .node(id)
            .unwrap()
            .arguments
            .to_vec();
        let mut tail = no;
        for _ in 0..100 {
            tail = arena
                .intern_ground(Operator::Not, f.seed.bool_sort(), &[tail])
                .unwrap();
        }
        drop(arena);
        assert_eq!(snapshot.quantified_originals().unwrap().nodes.len(), count);
        assert_eq!(
            snapshot
                .original_view()
                .unwrap()
                .node(id)
                .unwrap()
                .arguments,
            before
        );
        assert!(snapshot
            .capture_identity()
            .same_identity(&snapshot.clone().capture_identity()));
    }

    #[test]
    fn unenrolled_producer_root_cannot_become_original() {
        let f = fixture();
        let (mut arena, root, no, _, _) = mixed(&f);
        let snapshot = capture(&f, &arena, root, no);
        let _later = arena
            .intern_ground(Operator::Not, f.seed.bool_sort(), &[no])
            .unwrap();
        let originals = snapshot.quantified_originals().unwrap();
        let view = snapshot.original_view().unwrap();
        assert!(matches!(
            view.node(OriginalNodeId::new(
                originals.owner,
                originals.nodes.len() as u32
            )),
            Err(OriginalLookupError::UnknownNode)
        ));
        let appended = OriginalBinderLocation {
            root: OriginalRootId::new(
                originals.owner,
                (originals.assertions.len() + originals.assumptions.len()) as u32,
            ),
            path: Box::new([]),
        };
        assert!(matches!(
            view.binder(&appended),
            Err(OriginalLookupError::UnknownOccurrence)
        ));
        assert_eq!(view.assertions().len(), 2);
    }

    #[test]
    fn changed_original_syntax_requires_new_capture_and_binding() {
        let f = fixture();
        let (arena, root, no, fx, _) = mixed(&f);
        let first = capture(&f, &arena, root, no);
        let view = first.original_view().unwrap();
        assert_eq!(
            view.node(syntax(
                view.assertion(f.seed.assertions[1].id).unwrap().root
            ))
            .unwrap()
            .kind,
            OriginalKind::Ground(Operator::BoolConst(false))
        );
        let binding = CheckBinding::for_snapshot(&first).unwrap();
        let mut changed_input = inputs(&f.seed, no, root);
        let changed =
            QuerySnapshot::capture_quantified_fixture(&f.seed, &arena, changed_input, &control())
                .unwrap();
        assert!(!binding.matches_original_snapshot(&changed));
        assert!(matches!(
            binding.originals(&changed),
            Err(OriginalLookupError::WrongCapture)
        ));
        assert!(!first
            .capture_identity()
            .same_identity(&changed.capture_identity()));
        changed_input = inputs(&f.seed, root, no);
        changed_input.patterns.push(InputPattern {
            root: 0,
            path: Box::new([]),
            terms: vec![fx],
        });
        let annotated =
            QuerySnapshot::capture_quantified_fixture(&f.seed, &arena, changed_input, &control())
                .unwrap();
        assert!(!binding.matches_original_snapshot(&annotated));
        let same_syntax = capture(&f, &arena, root, no);
        assert!(!binding.same_check(&CheckBinding::for_snapshot(&same_syntax).unwrap()));
        let old_id = syntax(view.assertions().next().unwrap().root);
        assert!(matches!(
            same_syntax.original_view().unwrap().node(old_id),
            Err(OriginalLookupError::ForeignSyntax)
        ));
    }

    #[test]
    fn foreign_syntax_and_epoch_handles_reject() {
        let f = fixture();
        let (arena, root, no, _, _) = mixed(&f);
        let foreign = IrArena::try_new(f.seed.bool_sort()).unwrap();
        assert_eq!(
            invalid(QuerySnapshot::capture_quantified_fixture(
                &f.seed,
                &foreign,
                inputs(&f.seed, root, no),
                &control()
            )),
            OriginalCaptureError::ForeignSource
        );
        let snapshot = capture(&f, &arena, root, no);
        let originals = snapshot.quantified_originals().unwrap();
        assert!(matches!(
            snapshot
                .original_view()
                .unwrap()
                .node(OriginalNodeId::new(originals.owner + 1, 0)),
            Err(OriginalLookupError::ForeignSyntax)
        ));
        assert!(matches!(
            snapshot
                .original_view()
                .unwrap()
                .node(OriginalNodeId::new(originals.owner, u32::MAX)),
            Err(OriginalLookupError::UnknownNode)
        ));
    }

    #[test]
    fn retired_scope_and_reset_cannot_resolve_bound_originals() {
        for reset in [false, true] {
            let mut f = fixture();
            let (arena, root, no, _, _) = mixed(&f);
            let snapshot = capture(&f, &arena, root, no);
            let id = syntax(
                snapshot
                    .original_view()
                    .unwrap()
                    .assertions()
                    .next()
                    .unwrap()
                    .root,
            );
            let binding = CheckBinding::for_snapshot(&snapshot).unwrap();
            if reset {
                f.session.reset().unwrap();
            } else {
                f.session.pop(1).unwrap();
            }
            assert!(snapshot.quantified_originals().unwrap().node(id).is_ok());
            assert!(matches!(
                binding.originals(&snapshot),
                Err(OriginalLookupError::StaleScope)
            ));
            assert_eq!(
                invalid(QuerySnapshot::capture_quantified_fixture(
                    &f.seed,
                    &arena,
                    inputs(&f.seed, root, no),
                    &control()
                )),
                OriginalCaptureError::StaleScope
            );
        }
        let mut f = fixture_with_scoped_assertions(false);
        f.seed = f
            .session
            .prepare_query(&[], CheckLimits::default())
            .unwrap();
        let (arena, root, no, _, _) = mixed(&f);
        let snapshot = capture(&f, &arena, root, no);
        f.session.pop(1).unwrap();
        assert!(snapshot
            .quantified_originals()
            .unwrap()
            .assertions
            .iter()
            .all(|a| a.scope.is_live()));
        assert!(matches!(
            snapshot.original_view(),
            Err(OriginalLookupError::StaleScope)
        ));

        let mut f = fixture_with_scoped_assertions(false);
        f.seed = f
            .session
            .prepare_query(&[], CheckLimits::default())
            .unwrap();
        let (arena, root, no, _, _) = mixed(&f);
        let snapshot = capture(&f, &arena, root, no);
        snapshot.quantified_originals().unwrap().assertions[0]
            .scope
            .retire();
        assert!(snapshot.scope().is_live());
        assert!(matches!(
            snapshot.original_view(),
            Err(OriginalLookupError::StaleScope)
        ));
    }

    #[test]
    fn ground_validators_refuse_quantified_fixture_snapshot() {
        use crate::certify::candidate::{CandidateBuilder, ExactValue};
        use crate::certify::qf_uf::{check_qf_uf, CandidateError, Certification, CertifierFailure};
        let mut f = fixture();
        f.seed = f
            .session
            .prepare_query(&[], CheckLimits::default())
            .unwrap();
        let (arena, root, no, _, _) = mixed(&f);
        let snapshot = capture(&f, &arena, root, no);
        let candidate = |snapshot: &QuerySnapshot| {
            let mut builder = CandidateBuilder::new(snapshot).unwrap();
            let yes = builder.value(ExactValue::Bool(true));
            let u = builder.value(ExactValue::Uninterpreted {
                sort: f.u,
                ordinal: 0,
            });
            let v = builder.value(ExactValue::Uninterpreted {
                sort: f.v,
                ordinal: 0,
            });
            builder.domain(f.u, vec![u]);
            builder.domain(f.v, vec![v]);
            for (declaration, signature) in snapshot.live_declarations() {
                builder.interpretation(
                    declaration,
                    Some(if signature.result == f.u { u } else { yes }),
                    vec![],
                );
            }
            for index in 0..snapshot.term_table().query_len() as u32 {
                builder.reconstructed_term(index, yes);
            }
            builder.finish()
        };
        assert!(matches!(
            check_qf_uf(&f.seed, candidate(&f.seed), &control()),
            Ok(Certification::Certified(_))
        ));
        assert!(matches!(
            check_qf_uf(&snapshot, candidate(&snapshot), &control()),
            Err(CertifierFailure::Rejected(CandidateError::WrongCapture))
        ));
        assert!(matches!(
            CertificateChecker::new(
                &snapshot,
                CheckBinding::for_snapshot(&snapshot).unwrap(),
                UnsatEvidenceLevel::Lemma
            ),
            Err(CertificateError::BindingMismatch)
        ));
        assert!(CheckBinding::for_snapshot(&snapshot)
            .unwrap()
            .originals(&snapshot)
            .is_ok());
    }

    #[test]
    fn qf_uf_capture_and_binding_remain_legacy_exact() {
        let mut f = fixture();
        let snapshot = &f.seed;
        assert!(snapshot.quantified_originals().is_none());
        let legacy_identity = QueryCaptureIdentity {
            session: snapshot.session,
            generation: snapshot.generation,
            mutation_epoch: snapshot.mutation_epoch,
            proof_mode: snapshot.config.proof_mode,
            support: Arc::clone(&snapshot.support),
        };
        assert!(snapshot.capture_identity().same_identity(&legacy_identity));
        let binding = CheckBinding::for_snapshot(snapshot).unwrap();
        assert_eq!(
            binding.assertion_ids().collect::<Vec<_>>(),
            snapshot.assertions.iter().map(|a| a.id).collect::<Vec<_>>()
        );
        for (ordinal, (bound, input)) in binding
            .assumptions()
            .iter()
            .zip(&snapshot.assumptions)
            .enumerate()
        {
            assert_eq!(
                (
                    bound.ordinal as usize,
                    bound.term,
                    bound.atom,
                    bound.negated
                ),
                (ordinal, input.term, input.atom, input.negated)
            );
        }
        let recaptured = f
            .session
            .prepare_query(&[], CheckLimits::default())
            .unwrap();
        let other = fixture();
        let mut variants = vec![snapshot.clone(), recaptured, other.seed];
        let mut changed = snapshot.clone();
        changed.mutation_epoch += 1;
        variants.push(changed);
        let mut changed = snapshot.clone();
        changed.generation += 1;
        variants.push(changed);
        let mut changed = snapshot.clone();
        changed.config.proof_mode = ProofMode::Enabled;
        variants.push(changed);
        let mut changed = snapshot.clone();
        changed.assumptions.swap(1, 2);
        variants.push(changed);
        let mut changed = snapshot.clone();
        changed.assumptions[0].negated = true;
        variants.push(changed);
        let mut changed = snapshot.clone();
        changed.assertions.swap(0, 1);
        variants.push(changed);
        for target in variants {
            let legacy = legacy_identity.same_identity(&target.capture_identity())
                && snapshot
                    .assertions
                    .iter()
                    .map(|a| (a.id, a.term))
                    .eq(target.assertions.iter().map(|a| (a.id, a.term)))
                && snapshot.assumptions == target.assumptions;
            assert_eq!(binding.matches_snapshot(&target), legacy);
            assert_eq!(binding.matches_original_snapshot(&target), legacy);
        }
    }

    #[test]
    fn malformed_rosters_reject_duplicates_omissions_and_foreign_ids() {
        let f = fixture();
        let (arena, root, no, _, _) = mixed(&f);
        for fault in 0..5 {
            let mut input = inputs(&f.seed, root, no);
            let mut other = Session::new();
            let yes = other.bool_const(true).unwrap();
            match fault {
                0 => {
                    input.assertions.pop();
                }
                1 => {
                    input.assertions[1].0 = input.assertions[0].0;
                }
                2 => {
                    input.assertions[0].0 = other.assert(yes, None).unwrap();
                }
                3 => {
                    input.assumptions.pop();
                }
                _ => {
                    input.assumptions[1].ordinal = 0;
                }
            }
            assert_eq!(
                invalid(QuerySnapshot::capture_quantified_fixture(
                    &f.seed,
                    &arena,
                    input,
                    &control()
                )),
                OriginalCaptureError::InvalidOccurrenceRoster
            );
        }
        let mut builder = QuantifiedFixtureBuilder::new(&f.seed).unwrap();
        let x = builder.bound(&[f.u, f.v], 1).unwrap();
        let y = builder.bound(&[f.u, f.v], 0).unwrap();
        let body = builder
            .ground(Operator::Apply(f.r), f.seed.bool_sort(), &[x, y])
            .unwrap();
        let q = builder
            .quantifier(&[], OriginalKind::Forall, &[f.u, f.v], body)
            .unwrap();
        let negative = builder
            .ground(Operator::Not, f.seed.bool_sort(), &[q])
            .unwrap();
        let fx = builder.ground(Operator::Apply(f.f), f.u, &[x]).unwrap();
        builder.assertion(f.seed.assertions[0].id, q).unwrap();
        builder.assumption(0, q, q, false).unwrap();
        builder.assumption(2, negative, q, true).unwrap();
        builder.pattern(0, &[], &[fx]);
        assert_eq!(
            builder.assumption(u32::MAX, q, q, false),
            Err(OriginalCaptureError::InvalidOccurrenceRoster)
        );
        let other = fixture();
        assert_eq!(
            builder.assertion(other.seed.assertions[0].id, q),
            Err(OriginalCaptureError::InvalidOccurrenceRoster)
        );
        assert_eq!(
            builder
                .quantifier(&[], OriginalKind::Bound(0), &[f.u], body)
                .unwrap_err(),
            OriginalCaptureError::InvalidQuantifierBody
        );
        let snapshot = builder.finish(&control()).unwrap();
        assert_eq!(
            snapshot
                .original_view()
                .unwrap()
                .binder(&location(&snapshot, 0, &[]))
                .unwrap()
                .binders,
            &[f.u, f.v]
        );
    }

    #[test]
    fn capture_stop_publishes_no_partial_view_and_retry_is_clean() {
        let f = fixture();
        let (arena, root, no, _, _) = mixed(&f);
        let calls = Rc::new(Cell::new(0));
        let limits = CheckLimits {
            timeout: Some(Duration::from_nanos(1)),
            ..CheckLimits::default()
        };
        let counting = CheckControl::with_test_clock(&limits, {
            let calls = Rc::clone(&calls);
            move || {
                calls.set(calls.get() + 1);
                Duration::ZERO
            }
        });
        QuerySnapshot::capture_quantified_fixture(
            &f.seed,
            &arena,
            inputs(&f.seed, root, no),
            &counting,
        )
        .unwrap();
        let total = calls.get();
        assert!(total > 10);
        for stop in [1, total / 2, total - 1] {
            let calls = Cell::new(0);
            let stopped = CheckControl::with_test_clock(&limits, move || {
                calls.set(calls.get() + 1);
                if calls.get() >= stop {
                    Duration::from_nanos(1)
                } else {
                    Duration::ZERO
                }
            });
            assert!(matches!(
                QuerySnapshot::capture_quantified_fixture(
                    &f.seed,
                    &arena,
                    inputs(&f.seed, root, no),
                    &stopped
                ),
                Err(ProducerFailure::Stopped(
                    crate::check_control::StopReason::TimedOut
                ))
            ));
            assert!(f.seed.quantified_originals().is_none());
        }
        let token = CancellationToken::new();
        token.cancel();
        let cancelled = CheckControl::new(&CheckLimits {
            cancellation: Some(token),
            ..CheckLimits::default()
        });
        assert!(matches!(
            QuerySnapshot::capture_quantified_fixture(
                &f.seed,
                &arena,
                inputs(&f.seed, root, no),
                &cancelled
            ),
            Err(ProducerFailure::Stopped(
                crate::check_control::StopReason::Cancelled
            ))
        ));
        assert!(CheckBinding::for_snapshot(&capture(&f, &arena, root, no)).is_ok());
    }

    #[test]
    fn deep_capture_traversal_and_drop_use_bounded_stack() {
        std::thread::Builder::new()
            .stack_size(128 * 1024)
            .spawn(|| {
                let f = fixture();
                let (mut arena, _, no, _, _) = mixed(&f);
                let mut root = no;
                for _ in 0..4096 {
                    root = arena
                        .intern_ground(Operator::Not, f.seed.bool_sort(), &[root])
                        .unwrap();
                }
                let snapshot = capture(&f, &arena, root, no);
                assert!(snapshot.quantified_originals().unwrap().nodes.len() > 4096);
                assert!(snapshot
                    .original_view()
                    .unwrap()
                    .assertions()
                    .next()
                    .is_some());
                drop(snapshot);
                drop(arena);
            })
            .unwrap()
            .join()
            .unwrap();
    }

    #[test]
    fn quantified_capture_refuses_bit_vector_source_nodes() {
        let f = fixture();
        let mut context = crate::term::Context::new();
        let mut arena = IrArena::try_new(f.seed.bool_sort()).unwrap();
        let sort = arena.intern_bv_sort(&mut context, 1).unwrap();
        let word = arena.intern_bv_constant(sort, &[true]).unwrap();
        let root = arena
            .intern_bv_compare(crate::engine::ir::BvComparison::Ult, word, word)
            .unwrap();
        let no = arena
            .intern_ground(Operator::BoolConst(false), f.seed.bool_sort(), &[])
            .unwrap();
        assert_eq!(
            invalid(QuerySnapshot::capture_quantified_fixture(
                &f.seed,
                &arena,
                inputs(&f.seed, root, no),
                &control()
            )),
            OriginalCaptureError::UnsupportedSyntax
        );
    }
}
