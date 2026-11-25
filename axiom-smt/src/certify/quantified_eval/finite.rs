use std::collections::HashMap;
#[cfg(test)]
use std::sync::Arc;

use crate::check_control::{CheckControl, ResourceKind, StopReason};
use crate::query::quantified::{OriginalLookupError, OriginalQueryView};
use crate::query::QuerySnapshot;
use crate::term::quantified::{OriginalFormulaRef, OriginalKind, OriginalNodeId, OriginalRootId};
use crate::term::{Operator, Sort};

use super::super::candidate::{CandidateEnvelope, CompletedCandidate, ValueRef};
use super::super::qf_uf::{self, CheckedCandidate, Poller};
use super::{
    CandidateError, CandidateStructure, CertifierFailure, CertifierIncomplete, InputOccurrence,
};

const DEFAULT_ASSIGNMENTS: usize = 1 << 18;
const DEFAULT_NODES: usize = 1 << 22;
pub(crate) const FINITE_MEMORY_BYTES: usize = 1 << 25;

#[derive(Clone, Copy, Debug)]
pub(crate) struct EvaluationBudget {
    pub(crate) assignments: usize,
    pub(crate) nodes: usize,
}

impl Default for EvaluationBudget {
    fn default() -> Self {
        Self {
            assignments: DEFAULT_ASSIGNMENTS,
            nodes: DEFAULT_NODES,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum EvaluationRefusal {
    UnsupportedOperator,
    ProductOverflow,
    EmptyBinders(OriginalNodeId),
    UnboundIndex(u32),
    MissingUniverse(Sort),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum EvaluationFailure {
    Rejected(CandidateError),
    Lookup(OriginalLookupError),
    Refused(EvaluationRefusal),
    Stopped(StopReason),
}

impl From<CertifierFailure> for EvaluationFailure {
    fn from(error: CertifierFailure) -> Self {
        match error {
            CertifierFailure::Rejected(error) => Self::Rejected(error),
            CertifierFailure::Stopped(reason) => Self::Stopped(reason),
        }
    }
}

impl From<qf_uf::CandidateError> for EvaluationFailure {
    fn from(error: qf_uf::CandidateError) -> Self {
        Self::Rejected(error.into())
    }
}

impl From<qf_uf::CertifierFailure> for EvaluationFailure {
    fn from(error: qf_uf::CertifierFailure) -> Self {
        Self::from(CertifierFailure::from(error))
    }
}

impl From<OriginalLookupError> for EvaluationFailure {
    fn from(error: OriginalLookupError) -> Self {
        Self::Lookup(error)
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct WitnessId(usize);

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum WitnessKind {
    FalseUniversal,
    TrueExistential,
    ExhaustedExistential {
        assignments: usize,
        counterexample: Option<WitnessId>,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct QuantifierWitness {
    pub(crate) node: OriginalNodeId,
    pub(crate) kind: WitnessKind,
    pub(crate) environment: Box<[ValueRef]>,
    pub(crate) assignment: Box<[ValueRef]>,
    pub(crate) body: Option<WitnessId>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct RootEvaluation {
    pub(crate) occurrence: InputOccurrence,
    pub(crate) root: OriginalFormulaRef,
    pub(crate) source: Option<OriginalRootId>,
    pub(crate) value: bool,
    pub(crate) witness: Option<WitnessId>,
}

#[derive(Debug, Eq, PartialEq)]
pub(crate) struct FiniteEvaluation {
    pub(crate) roots: Vec<RootEvaluation>,
    pub(crate) witnesses: Vec<QuantifierWitness>,
    pub(crate) visited_assignments: usize,
    pub(crate) visited_nodes: usize,
}

impl FiniteEvaluation {
    pub(crate) fn witness(&self, id: WitnessId) -> &QuantifierWitness {
        &self.witnesses[id.0]
    }
}

#[derive(Debug, Eq, PartialEq)]
pub(crate) enum EvaluationOutcome {
    Satisfied(FiniteEvaluation),
    False {
        obligation: RootEvaluation,
        evaluation: FiniteEvaluation,
    },
    Unresolved(CertifierIncomplete),
}

fn checked_product_size(
    lengths: impl IntoIterator<Item = usize>,
) -> Result<usize, EvaluationFailure> {
    lengths.into_iter().try_fold(1usize, |size, length| {
        size.checked_mul(length).ok_or(EvaluationFailure::Refused(
            EvaluationRefusal::ProductOverflow,
        ))
    })
}

#[derive(Clone)]
enum Axis<'a> {
    Members(&'a [ValueRef]),
    Boolean([ValueRef; 2]),
    #[cfg(test)]
    Owned(Arc<[ValueRef]>),
}

impl Axis<'_> {
    fn values(&self) -> &[ValueRef] {
        match self {
            Self::Members(values) => values,
            Self::Boolean(values) => values,
            #[cfg(test)]
            Self::Owned(values) => values,
        }
    }
}

struct CartesianProduct<'a> {
    axes: Vec<Axis<'a>>,
    positions: Vec<usize>,
    remaining: usize,
}

impl<'a> CartesianProduct<'a> {
    #[cfg(test)]
    fn new(axes: Vec<Arc<[ValueRef]>>) -> Result<Self, EvaluationFailure> {
        let control = CheckControl::new(&crate::query::CheckLimits::default());
        let mut storage = Poller::new(&control);
        Self::controlled(axes.into_iter().map(Axis::Owned).collect(), &mut storage)
    }

    fn controlled(
        axes: Vec<Axis<'a>>,
        storage: &mut Poller<'_>,
    ) -> Result<Self, EvaluationFailure> {
        let remaining = checked_product_size(axes.iter().map(|axis| axis.values().len()))?;
        let mut positions = Vec::new();
        storage.reserve(&mut positions, axes.len())?;
        positions.resize(axes.len(), 0);
        Ok(Self {
            positions,
            axes,
            remaining,
        })
    }

    #[cfg(test)]
    fn next(&mut self) -> Option<Vec<ValueRef>> {
        let control = CheckControl::new(&crate::query::CheckLimits::default());
        let mut tuple = Vec::new();
        self.next_into(&mut tuple, &mut Poller::new(&control))
            .unwrap()
            .then_some(tuple)
    }

    fn next_into(
        &mut self,
        tuple: &mut Vec<ValueRef>,
        storage: &mut Poller<'_>,
    ) -> Result<bool, EvaluationFailure> {
        if self.remaining == 0 {
            return Ok(false);
        }
        self.remaining -= 1;
        tuple.clear();
        storage.reserve_exact(tuple, self.axes.len())?;
        for (axis, &position) in self.axes.iter().zip(&self.positions) {
            storage.visit()?;
            tuple.push(axis.values()[position]);
        }
        for (axis, position) in self.axes.iter().zip(&mut self.positions).rev() {
            *position += 1;
            if *position < axis.values().len() {
                break;
            }
            *position = 0;
        }
        Ok(true)
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
struct EnvironmentId(usize);

struct EnvironmentEntry {
    parent: EnvironmentId,
    value: ValueRef,
}

#[derive(Default)]
struct Environments {
    entries: Vec<EnvironmentEntry>,
    indices: HashMap<(EnvironmentId, ValueRef), EnvironmentId>,
}

impl Environments {
    #[cfg(test)]
    fn extend(&mut self, environment: EnvironmentId, tuple: &[ValueRef]) -> EnvironmentId {
        let control = CheckControl::new(&crate::query::CheckLimits::default());
        self.extend_controlled(environment, tuple, &mut Poller::new(&control))
            .unwrap()
    }

    fn extend_controlled(
        &mut self,
        mut environment: EnvironmentId,
        tuple: &[ValueRef],
        storage: &mut Poller<'_>,
    ) -> Result<EnvironmentId, EvaluationFailure> {
        for &value in tuple {
            storage.visit()?;
            let key = (environment, value);
            if let Some(&existing) = self.indices.get(&key) {
                environment = existing;
            } else {
                storage.reserve(&mut self.entries, 1)?;
                storage.reserve_map(&mut self.indices, 1)?;
                self.entries.push(EnvironmentEntry {
                    parent: environment,
                    value,
                });
                environment = EnvironmentId(self.entries.len());
                self.indices.insert(key, environment);
            }
        }
        Ok(environment)
    }

    fn bound(
        &self,
        mut environment: EnvironmentId,
        index: u32,
    ) -> Result<ValueRef, EvaluationFailure> {
        for _ in 0..index {
            environment = self
                .entries
                .get(environment.0.wrapping_sub(1))
                .ok_or(EvaluationFailure::Refused(EvaluationRefusal::UnboundIndex(
                    index,
                )))?
                .parent;
        }
        self.entries
            .get(environment.0.wrapping_sub(1))
            .map(|entry| entry.value)
            .ok_or(EvaluationFailure::Refused(EvaluationRefusal::UnboundIndex(
                index,
            )))
    }

    #[cfg(test)]
    fn values(&self, environment: EnvironmentId) -> Box<[ValueRef]> {
        let control = CheckControl::new(&crate::query::CheckLimits::default());
        self.values_controlled(environment, &mut Poller::new(&control))
            .unwrap()
    }

    fn values_controlled(
        &self,
        mut environment: EnvironmentId,
        storage: &mut Poller<'_>,
    ) -> Result<Box<[ValueRef]>, EvaluationFailure> {
        let mut values = Vec::new();
        while environment.0 != 0 {
            storage.visit()?;
            let entry = self
                .entries
                .get(environment.0 - 1)
                .ok_or(EvaluationFailure::Refused(EvaluationRefusal::UnboundIndex(
                    0,
                )))?;
            storage.reserve(&mut values, 1)?;
            values.push(entry.value);
            environment = entry.parent;
        }
        values.reverse();
        let mut exact = Vec::new();
        storage.reserve_exact(&mut exact, values.len())?;
        exact.extend(values);
        Ok(exact.into_boxed_slice())
    }

    fn rollback(&mut self, checkpoint: usize) {
        while self.entries.len() > checkpoint {
            let entry = self.entries.pop().unwrap();
            self.indices.remove(&(entry.parent, entry.value));
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
enum Node {
    Ground(u32),
    Syntax(OriginalNodeId),
}

#[derive(Clone, Copy)]
struct EvaluatedValue {
    value: u32,
    witness: Option<WitnessId>,
}

struct QuantifierFrame<'a> {
    node: OriginalNodeId,
    environment: EnvironmentId,
    body: Node,
    universal: bool,
    product: CartesianProduct<'a>,
    tuple: Vec<ValueRef>,
    assignments: usize,
    counterexample: Option<WitnessId>,
    environment_checkpoint: usize,
    cache_checkpoint: usize,
}

enum Task<'a> {
    Enter(Node, EnvironmentId),
    Apply {
        node: Node,
        environment: EnvironmentId,
        operator: Operator,
        arguments: usize,
    },
    Quantifier(QuantifierFrame<'a>),
}

struct Evaluator<'a, 'b> {
    snapshot: &'a QuerySnapshot,
    candidate: &'a CompletedCandidate,
    checked: &'b CheckedCandidate<'a>,
    originals: OriginalQueryView<'a>,
    control: &'b CheckControl,
    budget: EvaluationBudget,
    universes: HashMap<Sort, Axis<'a>>,
    environments: Environments,
    cache: HashMap<(Node, EnvironmentId), EvaluatedValue>,
    cache_log: Vec<(Node, EnvironmentId)>,
    storage: Poller<'b>,
    argument_values: Vec<ValueRef>,
    distinct_marks: Vec<u32>,
    distinct_epoch: u32,
    witnesses: Vec<QuantifierWitness>,
    visited_assignments: usize,
    visited_nodes: usize,
}

impl<'a, 'b> Evaluator<'a, 'b> {
    fn poll(&self) -> Result<(), EvaluationFailure> {
        self.control.poll().map_err(EvaluationFailure::Stopped)
    }

    fn spend(visited: &mut usize, limit: usize) -> Result<(), EvaluationFailure> {
        if *visited >= limit {
            return Err(EvaluationFailure::Stopped(StopReason::ResourceExhausted(
                ResourceKind::Steps,
            )));
        }
        *visited += 1;
        Ok(())
    }

    fn node(&self, root: OriginalFormulaRef) -> Result<Node, EvaluationFailure> {
        match root {
            OriginalFormulaRef::Ground(term) => self
                .snapshot
                .term_table()
                .find(term)
                .map(Node::Ground)
                .ok_or_else(|| qf_uf::CandidateError::MissingTermValue(term).into()),
            OriginalFormulaRef::Syntax(node) => Ok(Node::Syntax(node)),
        }
    }

    fn record(
        &mut self,
        node: Node,
        environment: EnvironmentId,
        value: EvaluatedValue,
    ) -> Result<(), EvaluationFailure> {
        let ground = match node {
            Node::Ground(id) => Some(self.snapshot.term_table().node(id).term),
            Node::Syntax(id) => self.originals.node(id)?.ground_term,
        };
        if let Some(term) = ground {
            if let Some(index) = self.snapshot.term_table().find(term) {
                if self
                    .checked
                    .reconstructed
                    .get(index as usize)
                    .is_some_and(|&expected| expected != value.value)
                {
                    return Err(qf_uf::CandidateError::InconsistentTermValue(term).into());
                }
            }
        }
        let key = (node, environment);
        if !self.cache.contains_key(&key) {
            self.storage.reserve_map(&mut self.cache, 1)?;
            self.storage.reserve(&mut self.cache_log, 1)?;
            self.cache_log.push(key);
        }
        self.cache.insert(key, value);
        Ok(())
    }

    fn witness(&mut self, witness: QuantifierWitness) -> Result<WitnessId, EvaluationFailure> {
        let id = WitnessId(self.witnesses.len());
        self.storage.reserve(&mut self.witnesses, 1)?;
        self.witnesses.push(witness);
        Ok(id)
    }

    fn next_assignment(
        &mut self,
        mut frame: QuantifierFrame<'a>,
        tasks: &mut Vec<Task<'a>>,
        values: &mut Vec<EvaluatedValue>,
    ) -> Result<(), EvaluationFailure> {
        self.poll()?;
        if frame
            .product
            .next_into(&mut frame.tuple, &mut self.storage)?
        {
            Self::spend(&mut self.visited_assignments, self.budget.assignments).map_err(|_| {
                EvaluationFailure::Stopped(self.control.exhaust(ResourceKind::Steps).unwrap_err())
            })?;
            frame.assignments += 1;
            frame.environment_checkpoint = self.environments.entries.len();
            frame.cache_checkpoint = self.cache_log.len();
            let environment = self.environments.extend_controlled(
                frame.environment,
                &frame.tuple,
                &mut self.storage,
            )?;
            let body = frame.body;
            self.storage.reserve(tasks, 2)?;
            tasks.push(Task::Quantifier(frame));
            tasks.push(Task::Enter(body, environment));
        } else {
            let witness = if frame.universal {
                None
            } else {
                let environment = self
                    .environments
                    .values_controlled(frame.environment, &mut self.storage)?;
                Some(self.witness(QuantifierWitness {
                    node: frame.node,
                    kind: WitnessKind::ExhaustedExistential {
                        assignments: frame.assignments,
                        counterexample: frame.counterexample,
                    },
                    environment,
                    assignment: frame.tuple.into_boxed_slice(),
                    body: None,
                })?)
            };
            let result = EvaluatedValue {
                value: qf_uf::boolean_value(self.checked, frame.universal)?,
                witness,
            };
            self.record(Node::Syntax(frame.node), frame.environment, result)?;
            self.storage.reserve(values, 1)?;
            values.push(result);
        }
        Ok(())
    }

    fn evaluate(&mut self, root: Node) -> Result<EvaluatedValue, EvaluationFailure> {
        let mut tasks = Vec::new();
        self.storage.reserve(&mut tasks, 1)?;
        tasks.push(Task::Enter(root, EnvironmentId(0)));
        let mut values = Vec::new();
        while let Some(task) = tasks.pop() {
            self.poll()?;
            match task {
                Task::Enter(node, environment) => {
                    if let Some(&value) = self.cache.get(&(node, environment)) {
                        self.storage.reserve(&mut values, 1)?;
                        values.push(value);
                        continue;
                    }
                    Self::spend(&mut self.visited_nodes, self.budget.nodes).map_err(|_| {
                        EvaluationFailure::Stopped(
                            self.control.exhaust(ResourceKind::Steps).unwrap_err(),
                        )
                    })?;
                    let (kind, children, binders) = match node {
                        Node::Ground(id) => (
                            OriginalKind::Ground(self.snapshot.term_table().node(id).operator),
                            {
                                let mut children = Vec::new();
                                let args = self.snapshot.term_table().args(id);
                                self.storage.reserve(&mut children, args.len())?;
                                children.extend(args.iter().copied().map(Node::Ground));
                                children
                            },
                            &[][..],
                        ),
                        Node::Syntax(id) => {
                            let view = self.originals.node(id)?;
                            (
                                view.kind,
                                {
                                    let mut children = Vec::new();
                                    self.storage.reserve(&mut children, view.arguments.len())?;
                                    children
                                        .extend(view.arguments.iter().copied().map(Node::Syntax));
                                    children
                                },
                                view.binders,
                            )
                        }
                    };
                    match kind {
                        OriginalKind::Bound(index) => {
                            let value = EvaluatedValue {
                                value: self.environments.bound(environment, index)?.table_index(),
                                witness: None,
                            };
                            self.record(node, environment, value)?;
                            self.storage.reserve(&mut values, 1)?;
                            values.push(value);
                        }
                        OriginalKind::Ground(operator) => {
                            self.storage.reserve(&mut tasks, children.len() + 1)?;
                            tasks.push(Task::Apply {
                                node,
                                environment,
                                operator,
                                arguments: children.len(),
                            });
                            tasks.extend(
                                children
                                    .into_iter()
                                    .rev()
                                    .map(|child| Task::Enter(child, environment)),
                            );
                        }
                        OriginalKind::Forall | OriginalKind::Exists => {
                            let Node::Syntax(id) = node else {
                                unreachable!("ground nodes have ground operators")
                            };
                            if binders.is_empty() {
                                return Err(EvaluationFailure::Refused(
                                    EvaluationRefusal::EmptyBinders(id),
                                ));
                            }
                            let mut axes = Vec::new();
                            self.storage.reserve(&mut axes, binders.len())?;
                            for &sort in binders {
                                self.poll()?;
                                axes.push(self.universes.get(&sort).cloned().ok_or(
                                    EvaluationFailure::Refused(EvaluationRefusal::MissingUniverse(
                                        sort,
                                    )),
                                )?);
                            }
                            let frame = QuantifierFrame {
                                node: id,
                                environment,
                                body: children[0],
                                universal: kind == OriginalKind::Forall,
                                product: CartesianProduct::controlled(axes, &mut self.storage)?,
                                tuple: Vec::new(),
                                assignments: 0,
                                counterexample: None,
                                environment_checkpoint: 0,
                                cache_checkpoint: 0,
                            };
                            self.next_assignment(frame, &mut tasks, &mut values)?;
                        }
                    }
                }
                Task::Apply {
                    node,
                    environment,
                    operator,
                    arguments,
                } => {
                    let start = values.len() - arguments;
                    let result = self.apply(operator, &values[start..])?;
                    values.truncate(start);
                    self.record(node, environment, result)?;
                    self.storage.reserve(&mut values, 1)?;
                    values.push(result);
                }
                Task::Quantifier(mut frame) => {
                    let body = values.pop().expect("the quantifier body was evaluated");
                    let truth = qf_uf::expect_bool(self.snapshot, self.candidate, body.value)?;
                    while self.cache_log.len() > frame.cache_checkpoint {
                        let key = self.cache_log.pop().unwrap();
                        self.cache.remove(&key);
                    }
                    self.environments.rollback(frame.environment_checkpoint);
                    if truth != frame.universal {
                        let environment = self
                            .environments
                            .values_controlled(frame.environment, &mut self.storage)?;
                        let witness = self.witness(QuantifierWitness {
                            node: frame.node,
                            kind: if frame.universal {
                                WitnessKind::FalseUniversal
                            } else {
                                WitnessKind::TrueExistential
                            },
                            environment,
                            assignment: frame.tuple.into_boxed_slice(),
                            body: body.witness,
                        })?;
                        let result = EvaluatedValue {
                            value: body.value,
                            witness: Some(witness),
                        };
                        self.record(Node::Syntax(frame.node), frame.environment, result)?;
                        self.storage.reserve(&mut values, 1)?;
                        values.push(result);
                    } else {
                        if !frame.universal {
                            frame.counterexample = body.witness;
                        }
                        self.next_assignment(frame, &mut tasks, &mut values)?;
                    }
                }
            }
        }
        Ok(values.pop().expect("the root was evaluated"))
    }

    fn apply(
        &mut self,
        operator: Operator,
        arguments: &[EvaluatedValue],
    ) -> Result<EvaluatedValue, EvaluationFailure> {
        let snapshot = self.snapshot;
        let candidate = self.candidate;
        let checked = self.checked;
        let argument = |index: usize| arguments[index].value;
        let boolean = |index| qf_uf::expect_bool(snapshot, candidate, argument(index));
        let bool_value = |value| qf_uf::boolean_value(checked, value);
        let value = match operator {
            Operator::BitVector(_) => {
                return Err(EvaluationFailure::Refused(
                    EvaluationRefusal::UnsupportedOperator,
                ))
            }
            Operator::BoolConst(value) => bool_value(value)?,
            Operator::Apply(declaration) => {
                self.argument_values.clear();
                self.storage
                    .reserve(&mut self.argument_values, arguments.len())?;
                self.argument_values.extend(
                    arguments
                        .iter()
                        .map(|argument| ValueRef::at(candidate, argument.value as usize)),
                );
                let (index, _) = self
                    .snapshot
                    .declaration_entry(declaration)
                    .ok_or(qf_uf::CandidateError::MissingDeclarationValue(declaration))?;
                let interpretation = self.checked.interpretations[index as usize]
                    .as_ref()
                    .ok_or(qf_uf::CandidateError::MissingDeclarationValue(declaration))?;
                interpretation
                    .rows
                    .get(self.argument_values.as_slice())
                    .copied()
                    .unwrap_or(interpretation.default)
            }
            Operator::Equal => bool_value(argument(0) == argument(1))?,
            Operator::Distinct => {
                self.distinct_epoch = self.distinct_epoch.wrapping_add(1);
                if self.distinct_epoch == 0 {
                    self.distinct_marks.fill(0);
                    self.distinct_epoch = 1;
                }
                let mut distinct = true;
                for argument in arguments {
                    self.poll()?;
                    let mark = &mut self.distinct_marks[argument.value as usize];
                    distinct &= *mark != self.distinct_epoch;
                    *mark = self.distinct_epoch;
                }
                bool_value(distinct)?
            }
            Operator::Not => bool_value(!boolean(0)?)?,
            Operator::And | Operator::Or => {
                let conjunction = operator == Operator::And;
                let mut result = conjunction;
                for (index, _) in arguments.iter().enumerate() {
                    self.poll()?;
                    let value = boolean(index)?;
                    result = if conjunction {
                        result && value
                    } else {
                        result || value
                    };
                }
                bool_value(result)?
            }
            Operator::Implies => bool_value(!boolean(0)? || boolean(1)?)?,
            Operator::Xor => bool_value(boolean(0)? ^ boolean(1)?)?,
            Operator::Ite => argument(if boolean(0)? { 1 } else { 2 }),
        };
        let witness = match operator {
            Operator::Ite => arguments[if boolean(0)? { 1 } else { 2 }].witness,
            Operator::And | Operator::Or => {
                let truth = qf_uf::expect_bool(self.snapshot, self.candidate, value)?;
                let mut witness = None;
                for argument in arguments {
                    if qf_uf::expect_bool(self.snapshot, self.candidate, argument.value)? == truth
                        && argument.witness.is_some()
                    {
                        witness = argument.witness;
                        break;
                    }
                }
                witness
            }
            Operator::Implies => arguments[usize::from(boolean(0)?)].witness,
            _ => arguments.iter().find_map(|argument| argument.witness),
        };
        Ok(EvaluatedValue { value, witness })
    }
}

pub(crate) fn evaluate_finite(
    snapshot: &QuerySnapshot,
    envelope: &CandidateEnvelope,
    control: &CheckControl,
    budget: EvaluationBudget,
) -> Result<EvaluationOutcome, EvaluationFailure> {
    control.poll().map_err(EvaluationFailure::Stopped)?;
    let candidate = envelope.candidate();
    let originals = candidate.binding().originals(snapshot)?;
    let mut poller = Poller::bounded(control, FINITE_MEMORY_BYTES);
    let checked = match super::validate_coverage(snapshot, envelope, &mut poller)? {
        CandidateStructure::Complete(checked) => checked,
        CandidateStructure::Partial(reason) => return Ok(EvaluationOutcome::Unresolved(reason)),
    };
    let mut universes = HashMap::new();
    poller.reserve_map(&mut universes, candidate.domains().len() + 1)?;
    for domain in candidate.domains() {
        poller.visit()?;
        universes.insert(domain.sort, Axis::Members(&domain.members));
    }
    universes.insert(
        snapshot.bool_sort(),
        Axis::Boolean([
            ValueRef::at(candidate, qf_uf::boolean_value(&checked, false)? as usize),
            ValueRef::at(candidate, qf_uf::boolean_value(&checked, true)? as usize),
        ]),
    );
    let mut distinct_marks = Vec::new();
    poller.reserve(&mut distinct_marks, candidate.values().len())?;
    distinct_marks.resize(candidate.values().len(), 0);
    let mut evaluator = Evaluator {
        snapshot,
        candidate,
        checked: &checked,
        originals,
        control,
        budget,
        universes,
        environments: Environments::default(),
        cache: HashMap::new(),
        cache_log: Vec::new(),
        storage: poller,
        argument_values: Vec::new(),
        distinct_marks,
        distinct_epoch: 0,
        witnesses: Vec::new(),
        visited_assignments: 0,
        visited_nodes: 0,
    };
    for id in 0..snapshot.term_table().query_len() as u32 {
        evaluator.evaluate(Node::Ground(id))?;
    }
    let count = snapshot
        .assertions()
        .len()
        .checked_add(snapshot.assumptions().len())
        .ok_or_else(|| evaluator.storage.memory_stop())?;
    let mut obligations = Vec::new();
    evaluator.storage.reserve(&mut obligations, count)?;
    obligations.extend(
        evaluator
            .originals
            .assertions()
            .map(|assertion| {
                (
                    InputOccurrence::Assertion(assertion.id),
                    assertion.root,
                    assertion.source,
                )
            })
            .chain(evaluator.originals.assumptions().map(|assumption| {
                (
                    InputOccurrence::Assumption(assumption.ordinal),
                    assumption.root,
                    assumption.source,
                )
            })),
    );
    let mut roots = Vec::new();
    evaluator.storage.reserve(&mut roots, obligations.len())?;
    let mut failed = None;
    for (occurrence, root, source) in obligations {
        evaluator.poll()?;
        let node = evaluator.node(root)?;
        let evaluated = evaluator.evaluate(node)?;
        let obligation = RootEvaluation {
            occurrence,
            root,
            source,
            value: qf_uf::expect_bool(snapshot, candidate, evaluated.value)?,
            witness: evaluated.witness,
        };
        roots.push(obligation);
        if !obligation.value {
            failed = Some(obligation);
            break;
        }
    }
    evaluator.poll()?;
    let evaluation = FiniteEvaluation {
        roots,
        witnesses: evaluator.witnesses,
        visited_assignments: evaluator.visited_assignments,
        visited_nodes: evaluator.visited_nodes,
    };
    Ok(match failed {
        Some(obligation) => EvaluationOutcome::False {
            obligation,
            evaluation,
        },
        None => EvaluationOutcome::Satisfied(evaluation),
    })
}

#[cfg(test)]
#[path = "finite_tests.rs"]
mod tests;
