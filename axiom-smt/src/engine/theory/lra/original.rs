use crate::certify::real_eval::{
    self, RealEvalValue, RealEvaluation, RealLimits, RealModel, RealNode, RealNodeKind,
    RealRational, RealRoot, RealRoots, RealSort, RealSymbol,
};
use crate::check_control::{CheckControl, StopReason};
use crate::engine::hash::{FxHashMap, FxHashSet};
use crate::engine::ir::{IrArena, IrId, IrKind, RealComparison, RealKind};
use crate::exact::ExactRational;
use crate::term::{Operator, Sort};

#[derive(Clone, Debug)]
pub(crate) struct DeclaredConstant {
    pub(crate) name: String,
    pub(crate) node: IrId,
    pub(crate) sort: Sort,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum OriginalError {
    UnknownNode(IrId),
    UnsupportedNode(IrId),
    UnsupportedFunction(IrId),
    UndeclaredConstant(IrId),
    DuplicateDeclaration(IrId),
    DuplicateName(String),
    UnsupportedSort(Sort),
    DeclarationSort(IrId),
    NonBooleanRoot(IrId),
    MissingRational(IrId),
    MissingModelValue(IrId),
    DuplicateModelVariable(IrId),
    UnexpectedBooleanValue(IrId),
    ModelEntryCount { variables: usize, values: usize },
    Capacity,
    Stopped(StopReason),
}

impl From<StopReason> for OriginalError {
    fn from(reason: StopReason) -> Self {
        Self::Stopped(reason)
    }
}

pub(crate) struct OriginalRoots<'a> {
    pub(crate) assertions: &'a [IrId],
    pub(crate) assumptions: &'a [IrId],
    pub(crate) sources: &'a [IrId],
    /// Theory lemmas a route re-derived and bound beside the assertions:
    /// captured with them, never one of them.
    pub(crate) lemmas: &'a [IrId],
}

pub(crate) struct OriginalProblem {
    nodes: Box<[RealNode]>,
    roots: RealRoots,
    lemmas: Box<[RealRoot]>,
    /// The node indices only lemma roots reach, when there are lemma roots.
    lemma_only: FxHashSet<u32>,
    constants: Box<[DeclaredConstant]>,
    symbols: Box<[RealSymbol]>,
    indices: FxHashMap<IrId, u32>,
    symbol_indices: FxHashMap<IrId, u32>,
}

impl OriginalProblem {
    pub(crate) fn capture(
        arena: &IrArena,
        constants: &[DeclaredConstant],
        assertions: &[IrId],
        assumptions: &[IrId],
        real: Sort,
        boolean: Sort,
        control: &CheckControl,
    ) -> Result<Self, OriginalError> {
        Self::capture_with_sources(
            arena,
            constants,
            OriginalRoots {
                assertions,
                assumptions,
                sources: &[],
                lemmas: &[],
            },
            real,
            boolean,
            control,
        )
    }

    pub(crate) fn capture_with_sources(
        arena: &IrArena,
        constants: &[DeclaredConstant],
        roots: OriginalRoots<'_>,
        real: Sort,
        boolean: Sort,
        control: &CheckControl,
    ) -> Result<Self, OriginalError> {
        let OriginalRoots {
            assertions,
            assumptions,
            sources,
            lemmas,
        } = roots;
        control.poll()?;
        let mut symbols = Vec::new();
        let mut symbol_indices = FxHashMap::default();
        let mut names = FxHashSet::default();
        for constant in constants {
            control.poll()?;
            let view = arena
                .view(constant.node)
                .map_err(|_| OriginalError::UnknownNode(constant.node))?;
            if view.sort != constant.sort {
                return Err(OriginalError::DeclarationSort(constant.node));
            }
            if !matches!(view.kind, IrKind::Ground(Operator::Apply(_)))
                || view.arguments().len() != 0
            {
                return Err(OriginalError::UnsupportedFunction(constant.node));
            }
            let sort = source_sort(constant.sort, real, boolean)?;
            let symbol = checked_index(symbols.len())?;
            if symbol_indices.insert(constant.node, symbol).is_some() {
                return Err(OriginalError::DuplicateDeclaration(constant.node));
            }
            if !names.insert(constant.name.clone()) {
                return Err(OriginalError::DuplicateName(constant.name.clone()));
            }
            symbols.push(RealSymbol {
                name: constant.name.clone(),
                result_sort: sort,
                argument_sorts: Box::new([]),
            });
        }
        for &root in assertions.iter().chain(assumptions).chain(lemmas) {
            if arena
                .view(root)
                .map_err(|_| OriginalError::UnknownNode(root))?
                .sort
                != boolean
            {
                return Err(OriginalError::NonBooleanRoot(root));
            }
        }
        let mut nodes = Vec::new();
        let mut indices = FxHashMap::default();
        for root in constants
            .iter()
            .map(|constant| constant.node)
            .chain(assertions.iter().copied())
            .chain(assumptions.iter().copied())
            .chain(sources.iter().copied())
            .chain(lemmas.iter().copied())
        {
            let mut pending = vec![(root, false)];
            while let Some((node, emit)) = pending.pop() {
                control.poll()?;
                if indices.contains_key(&node) {
                    continue;
                }
                let view = arena
                    .view(node)
                    .map_err(|_| OriginalError::UnknownNode(node))?;
                let arguments: Vec<_> = view.arguments().collect();
                if !emit {
                    pending.push((node, true));
                    pending.extend(arguments.iter().rev().map(|&child| (child, false)));
                    continue;
                }
                let sort = source_sort(view.sort, real, boolean)?;
                let mut args = arguments
                    .iter()
                    .map(|argument| {
                        indices
                            .get(argument)
                            .copied()
                            .ok_or(OriginalError::UnknownNode(*argument))
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                let mut constant = None;
                let kind = match view.kind {
                    IrKind::Real(RealKind::Constant(_)) => {
                        constant = Some(export_rational(
                            &arena
                                .real_constant(node)
                                .map_err(|_| OriginalError::MissingRational(node))?,
                        )?);
                        RealNodeKind::RealNumeral
                    }
                    IrKind::Real(RealKind::Add) => RealNodeKind::Add,
                    IrKind::Real(RealKind::Subtract) => RealNodeKind::Sub,
                    IrKind::Real(RealKind::Negate) => RealNodeKind::UnaryMinus,
                    IrKind::Real(RealKind::Scale(_)) => {
                        let factor = arena
                            .real_scale_factor(node)
                            .map_err(|_| OriginalError::MissingRational(node))?;
                        let factor_index = checked_index(nodes.len())?;
                        nodes.push(RealNode {
                            kind: RealNodeKind::RealNumeral,
                            sort: RealSort::Real,
                            args: Box::new([]),
                            constant: Some(export_rational(&factor)?),
                        });
                        args.insert(0, factor_index);
                        RealNodeKind::Mul
                    }
                    IrKind::Real(RealKind::Compare(comparison)) => match comparison {
                        RealComparison::Le => RealNodeKind::LessEqual,
                        RealComparison::Lt => RealNodeKind::LessThan,
                        RealComparison::Ge => RealNodeKind::GreaterEqual,
                        RealComparison::Gt => RealNodeKind::GreaterThan,
                    },
                    IrKind::Ground(Operator::Apply(_)) if arguments.is_empty() => {
                        RealNodeKind::Variable(
                            symbol_indices
                                .get(&node)
                                .copied()
                                .ok_or(OriginalError::UndeclaredConstant(node))?,
                        )
                    }
                    IrKind::Ground(Operator::Apply(_)) => {
                        return Err(OriginalError::UnsupportedFunction(node));
                    }
                    IrKind::Ground(operator) => match operator {
                        Operator::BitVector(_) => return Err(OriginalError::UnsupportedNode(node)),
                        Operator::BoolConst(value) => RealNodeKind::BoolLiteral(value),
                        Operator::Equal => RealNodeKind::Equal,
                        Operator::Distinct => RealNodeKind::Distinct,
                        Operator::Not => RealNodeKind::Not,
                        Operator::And => RealNodeKind::And,
                        Operator::Or => RealNodeKind::Or,
                        Operator::Implies => RealNodeKind::Implies,
                        Operator::Xor => RealNodeKind::Xor,
                        Operator::Ite => RealNodeKind::Itte,
                        Operator::Apply(_) => unreachable!(),
                    },
                    _ => return Err(OriginalError::UnsupportedNode(node)),
                };
                let index = checked_index(nodes.len())?;
                nodes.push(RealNode {
                    kind,
                    sort,
                    args: args.into_boxed_slice(),
                    constant,
                });
                indices.insert(node, index);
            }
        }
        let roots = |source: &[IrId]| {
            source
                .iter()
                .enumerate()
                .map(|(position, node)| {
                    Ok(RealRoot {
                        node: *indices.get(node).ok_or(OriginalError::UnknownNode(*node))?,
                        position,
                    })
                })
                .collect::<Result<Box<[_]>, OriginalError>>()
        };
        let lemma_roots = roots(lemmas)?;
        let mut lemma_only = FxHashSet::default();
        if !lemma_roots.is_empty() {
            // Every node the original roots and sources reach keeps original
            // authority; the rest of the table is reached by lemmas alone.
            let mut original = vec![false; nodes.len()];
            let mut pending: Vec<u32> = assertions
                .iter()
                .chain(assumptions)
                .chain(sources)
                .map(|node| indices[node])
                .collect();
            while let Some(at) = pending.pop() {
                control.poll()?;
                let at = usize::try_from(at).map_err(|_| OriginalError::Capacity)?;
                if !std::mem::replace(&mut original[at], true) {
                    pending.extend_from_slice(&nodes[at].args);
                }
            }
            for (at, reached) in original.iter().enumerate() {
                if !reached {
                    lemma_only.insert(checked_index(at)?);
                }
            }
        }
        Ok(Self {
            roots: RealRoots {
                assertions: roots(assertions)?,
                assumptions: roots(assumptions)?,
            },
            lemmas: lemma_roots,
            lemma_only,
            nodes: nodes.into_boxed_slice(),
            constants: constants.into(),
            symbols: symbols.into_boxed_slice(),
            indices,
            symbol_indices,
        })
    }

    pub(crate) fn nodes(&self) -> &[RealNode] {
        &self.nodes
    }

    pub(crate) fn roots(&self) -> &RealRoots {
        &self.roots
    }

    pub(crate) fn lemmas(&self) -> &[RealRoot] {
        &self.lemmas
    }

    /// Whether only lemma roots reach the node at `index`: its atom binds
    /// with a lemma source, never an original one.
    pub(crate) fn lemma_only(&self, index: u32) -> bool {
        self.lemma_only.contains(&index)
    }

    pub(crate) fn constants(&self) -> &[DeclaredConstant] {
        &self.constants
    }

    pub(crate) fn node_index(&self, node: IrId) -> Option<u32> {
        self.indices.get(&node).copied()
    }

    pub(crate) fn symbol_index(&self, node: IrId) -> Option<u32> {
        self.symbol_indices.get(&node).copied()
    }

    pub(crate) fn model(
        &self,
        variables: &[IrId],
        values: &[ExactRational],
        booleans: &[(IrId, bool)],
        control: &CheckControl,
    ) -> Result<RealModel, OriginalError> {
        control.poll()?;
        if variables.len() != values.len() {
            return Err(OriginalError::ModelEntryCount {
                variables: variables.len(),
                values: values.len(),
            });
        }
        let mut assigned = FxHashMap::default();
        for (&node, value) in variables.iter().zip(values) {
            control.poll()?;
            if assigned
                .insert(node, RealEvalValue::Real(export_rational(value)?))
                .is_some()
            {
                return Err(OriginalError::DuplicateModelVariable(node));
            }
        }
        for &(node, value) in booleans {
            control.poll()?;
            let symbol = self
                .symbol_index(node)
                .ok_or(OriginalError::UnexpectedBooleanValue(node))?;
            if self.symbols[usize::try_from(symbol).map_err(|_| OriginalError::Capacity)?]
                .result_sort
                != RealSort::Boolean
            {
                return Err(OriginalError::UnexpectedBooleanValue(node));
            }
            if assigned
                .insert(node, RealEvalValue::Boolean(value))
                .is_some()
            {
                return Err(OriginalError::DuplicateModelVariable(node));
            }
        }
        let mut model_values = Vec::new();
        let mut symbol_values = Vec::new();
        for constant in &self.constants {
            control.poll()?;
            let value = assigned
                .remove(&constant.node)
                .ok_or(OriginalError::MissingModelValue(constant.node))?;
            symbol_values.push(Some(checked_index(model_values.len())?));
            model_values.push(value);
        }
        Ok(RealModel {
            symbols: self.symbols.clone(),
            values: model_values.into_boxed_slice(),
            symbol_values: symbol_values.into_boxed_slice(),
            interpretations: vec![None; self.constants.len()].into_boxed_slice(),
            exceptional: Box::new([]),
        })
    }

    pub(crate) fn evaluate(
        &self,
        model: &RealModel,
        limits: &RealLimits,
        control: &CheckControl,
    ) -> RealEvaluation {
        #[cfg(feature = "test-panic-injection")]
        if crate::panic_injection::arithmetic_model_fault() {
            let raised = model.raised();
            return real_eval::evaluate_originals(
                &self.nodes,
                &self.roots,
                &raised,
                limits,
                control,
            );
        }
        real_eval::evaluate_originals(&self.nodes, &self.roots, model, limits, control)
    }
}

fn checked_index(index: usize) -> Result<u32, OriginalError> {
    u32::try_from(index).map_err(|_| OriginalError::Capacity)
}

fn source_sort(sort: Sort, real: Sort, boolean: Sort) -> Result<RealSort, OriginalError> {
    if sort == real {
        Ok(RealSort::Real)
    } else if sort == boolean {
        Ok(RealSort::Boolean)
    } else {
        Err(OriginalError::UnsupportedSort(sort))
    }
}

fn export_rational(value: &ExactRational) -> Result<RealRational, OriginalError> {
    RealRational::parse(&value.to_string()).ok_or(OriginalError::Capacity)
}

#[cfg(test)]
#[path = "original_tests.rs"]
mod tests;
