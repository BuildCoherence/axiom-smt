use std::collections::{HashMap, HashSet};
use std::time::Instant;

use crate::certify::bv_eval::uf::{self, UfInterpretation, UfModel, UfNode, UfRow};
use crate::certify::bv_eval::{Value, Word};
#[cfg(test)]
use crate::certify::uf_bv::check_uf_reduction;
use crate::certify::uf_bv::{
    check_arithmetic_reduction, AcceptedArithmetic, ArrayRole, Arrays, CheckBudget, CheckError,
    Coverage, Reduction,
};
use crate::check_control::{CheckControl, StopReason};
use crate::term::{Context, Declaration, Operator, TermError};

use super::aig::{AigBudget, AigError, CircuitStyle};
use super::bv_compose::{
    decide_bv_certified_with_limits, AcceptedBvUnsat, Candidate, CertifiedBvOutcome, ComposeError,
    ComposeLimits, ExtendingBv, Searched,
};
#[cfg(test)]
use super::bv_compose::{decide_bv_with_limits, BvOutcome};
use super::bv_preprocess::decide_preprocessed_certified_with_limits;
use super::encode::bv_terminal::Elimination;
use super::ir::{BvError, BvKind, IrArena, IrError, IrId, IrKind};

mod arithmetic;
mod array;
mod model;
mod query;
mod refinement;

use refinement::Refinement;

#[cfg(test)]
pub(crate) use array::{plant, Plant};
#[cfg(test)]
pub(crate) use model::serialize_model;
pub(crate) use query::Source;

/// Caps eager congruence materialization; larger forecasts use candidate-driven refinement.
pub(crate) const EAGER_PAIR_LIMIT: u64 = 4096;
/// The public route's eager forecast. Each pair's lemma compares whole argument tuples, so a few
/// thousand pairs of 256-bit applications build millions of gates before the first search, while
/// candidate-driven refinement installs only the pairs a candidate violates.
const PUBLIC_SEED_PAIRS: u64 = 1000;

#[derive(Clone, Debug)]
pub(crate) struct Limits {
    pub(crate) nodes: usize,
    pub(crate) rounds: usize,
    pub(crate) lemmas: usize,
    pub(crate) seed_pairs: u64,
    pub(crate) aig: AigBudget,
    /// Whether rounds after the first search one appended payload with a kept SAT search before
    /// any fresh certified round.
    pub(crate) reuse: bool,
    /// Preserve the checked search pipeline of FP-generated array queries.
    pub(crate) fp_arrays: bool,
}

impl Limits {
    fn circuit_style(&self) -> CircuitStyle {
        if self.fp_arrays {
            CircuitStyle::Expanded
        } else {
            CircuitStyle::Compact
        }
    }

    /// The public route's bounds: no fixed node, round, lemma or circuit cap; the check's control
    /// stops it. Congruence is seeded eagerly only up to [`PUBLIC_SEED_PAIRS`].
    pub(crate) fn public() -> Self {
        Self {
            nodes: usize::MAX,
            rounds: usize::MAX,
            lemmas: usize::MAX,
            seed_pairs: PUBLIC_SEED_PAIRS,
            aig: AigBudget::CONTROLLED,
            ..Self::default()
        }
    }
}

impl Default for Limits {
    fn default() -> Self {
        Self {
            nodes: 250_000,
            rounds: 128,
            lemmas: 100_000,
            seed_pairs: EAGER_PAIR_LIMIT,
            reuse: true,
            fp_arrays: false,
            aig: AigBudget {
                max_vars: 100_000,
                max_clauses: 400_000,
                max_work: 1_000_000,
            },
        }
    }
}

#[derive(Clone, Debug, Default)]
pub(crate) struct Stats {
    pub(crate) mode: &'static str,
    pub(crate) pairs: u64,
    pub(crate) applications: usize,
    pub(crate) rounds: usize,
    pub(crate) lemmas: usize,
    pub(crate) compile_ns: u128,
    pub(crate) compare_ns: u128,
    pub(crate) search_ns: u128,
    pub(crate) model_ns: u128,
    pub(crate) round_ns: u128,
    /// Gates of the last composed round.
    pub(crate) gates: usize,
    /// Rounds searched on the appended payload.
    pub(crate) reused_rounds: usize,
    /// Fresh certified rounds.
    pub(crate) fresh_rounds: usize,
}

impl Stats {
    #[cfg(test)]
    pub(crate) fn json(&self) -> String {
        format!(
            "{{\"mode\":\"{}\",\"pairs\":{},\"applications\":{},\"rounds\":{},\"lemmas\":{},\"compile_ns\":{},\"compare_ns\":{},\"search_ns\":{},\"model_ns\":{},\"round_ns\":{}}}",
            self.mode,self.pairs,self.applications,self.rounds,self.lemmas,self.compile_ns,
            self.compare_ns,self.search_ns,self.model_ns,self.round_ns
        )
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Bound {
    Nodes(usize),
    Rounds(usize),
    Lemmas(usize),
}

#[derive(Debug)]
pub(crate) enum Error {
    Ir(IrError),
    Bv(BvError),
    Declaration(TermError),
    Check(CheckError<IrId, IrError, BvError>),
    Compose(ComposeError),
    Model(uf::UfError),
    Incomplete(Bound),
    Stopped(StopReason),
    Certificate(super::encode::bv_terminal::Reason),
    IdentitySpace,
    UnsupportedSort(crate::term::Sort),
    DuplicateFunction(Declaration),
    MissingFunction(Declaration),
    InvalidModel(Declaration),
    #[cfg(test)]
    InvalidModelShape,
    #[cfg(test)]
    ModelValuesDiffer,
    #[cfg(test)]
    InvalidModelSymbol(Declaration),
    InvalidModelValue(crate::certify::bv_eval::BvSort),
    MissingNode(IrId),
    InvalidOriginal(IrId),
    InvalidCandidate(IrId),
    ConflictingTable(u32),
    NoProgress,
}

impl std::fmt::Display for Error {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Certificate(reason) => write!(formatter, "Certificate({reason:?})"),
            Self::Ir(value) => write!(formatter, "Ir({value:?})"),
            Self::Bv(value) => write!(formatter, "Bv({value:?})"),
            Self::Declaration(value) => write!(formatter, "Declaration({value:?})"),
            Self::Check(value) => write!(formatter, "Check({value:?})"),
            Self::Compose(value) => write!(formatter, "Compose({value:?})"),
            Self::Model(value) => write!(formatter, "Model({value:?})"),
            Self::Incomplete(value) => write!(formatter, "Incomplete({value:?})"),
            Self::Stopped(value) => write!(formatter, "Stopped({value:?})"),
            Self::IdentitySpace => formatter.write_str("IdentitySpace"),
            Self::MissingNode(value) => write!(formatter, "MissingNode({value:?})"),
            Self::InvalidOriginal(value) => write!(formatter, "InvalidOriginal({value:?})"),
            Self::InvalidCandidate(value) => write!(formatter, "InvalidCandidate({value:?})"),
            Self::ConflictingTable(value) => write!(formatter, "ConflictingTable({value})"),
            Self::NoProgress => formatter.write_str("NoProgress"),
            Self::UnsupportedSort(value) => write!(formatter, "UnsupportedSort({value:?})"),
            Self::DuplicateFunction(value) => write!(formatter, "DuplicateFunction({value:?})"),
            Self::MissingFunction(value) => write!(formatter, "MissingFunction({value:?})"),
            #[cfg(test)]
            Self::InvalidModelShape => formatter.write_str("InvalidModelShape"),
            #[cfg(test)]
            Self::ModelValuesDiffer => formatter.write_str("ModelValuesDiffer"),
            Self::InvalidModel(value) => write!(formatter, "InvalidModel({value:?})"),
            #[cfg(test)]
            Self::InvalidModelSymbol(value) => write!(formatter, "InvalidModelSymbol({value:?})"),
            Self::InvalidModelValue(value) => write!(formatter, "InvalidModelValue({value:?})"),
        }
    }
}

impl std::error::Error for Error {}

impl From<IrError> for Error {
    fn from(value: IrError) -> Self {
        Self::Ir(value)
    }
}
impl From<BvError> for Error {
    fn from(value: BvError) -> Self {
        Self::Bv(value)
    }
}
impl From<TermError> for Error {
    fn from(value: TermError) -> Self {
        Self::Declaration(value)
    }
}
impl From<CheckError<IrId, IrError, BvError>> for Error {
    fn from(value: CheckError<IrId, IrError, BvError>) -> Self {
        match value {
            CheckError::Stopped(reason) => Self::Stopped(reason),
            other => Self::Check(other),
        }
    }
}
impl From<ComposeError> for Error {
    fn from(value: ComposeError) -> Self {
        match value {
            ComposeError::Stopped(reason) | ComposeError::Lower(AigError::Stopped(reason)) => {
                Self::Stopped(reason)
            }
            other => Self::Compose(other),
        }
    }
}
impl From<uf::UfError> for Error {
    fn from(value: uf::UfError) -> Self {
        match value {
            uf::UfError::Stopped(reason) => Self::Stopped(reason),
            other => Self::Model(other),
        }
    }
}

#[derive(Debug)]
#[cfg(test)]
pub(crate) enum Outcome {
    Sat { source: Box<Source>, model: UfModel },
    Unsat,
}

/// A refuting round's accepted receipt, bound to the original roots, declarations and arena epoch.
#[derive(Debug)]
pub(crate) struct AcceptedUfUnsat {
    terminal: Box<AcceptedBvUnsat>,
    roots: Vec<IrId>,
    declarations: Vec<Declaration>,
    epoch: u64,
}

impl AcceptedUfUnsat {
    #[cfg(feature = "certify")]
    pub(crate) fn refuting_problem(&self) -> &super::ir::BvProblem {
        self.terminal.refuting_problem()
    }

    /// Whether the receipt validates and was produced for exactly these originals.
    pub(crate) fn matches(&self, roots: &[IrId], declarations: &[Declaration], epoch: u64) -> bool {
        self.validates()
            && self.roots == roots
            && self.declarations == declarations
            && self.epoch == epoch
    }

    pub(crate) fn validates(&self) -> bool {
        self.terminal.validates()
    }
}

/// The route's answer: a lifted model, or a refutation carrying its accepted receipt.
pub(crate) enum CertifiedOutcome {
    Sat { source: Box<Source>, model: UfModel },
    Unsat(Box<AcceptedUfUnsat>),
}

#[cfg(test)]
impl From<CertifiedOutcome> for Outcome {
    fn from(outcome: CertifiedOutcome) -> Self {
        match outcome {
            CertifiedOutcome::Sat { source, model } => Self::Sat { source, model },
            CertifiedOutcome::Unsat(_) => Self::Unsat,
        }
    }
}

#[derive(Clone)]
struct AbstractApplication {
    source: IrId,
    declaration: Declaration,
    arguments: Vec<IrId>,
    result: IrId,
}

struct Reduced {
    mapping: Vec<(IrId, IrId)>,
    map: HashMap<IrId, IrId>,
    roots: Vec<IrId>,
    applications: Vec<AbstractApplication>,
    arrays: array::Abstraction,
    arithmetic: Vec<arithmetic::Application>,
}

#[cfg(test)]
fn abstract_query(
    context: &mut Context,
    arena: &mut IrArena,
    source: &Source,
    roots: &[IrId],
    control: &CheckControl,
    limits: &Limits,
) -> Result<Reduced, Error> {
    abstract_arrays(context, arena, source, roots, &[], control, limits)
}

fn abstract_arrays(
    context: &mut Context,
    arena: &mut IrArena,
    source: &Source,
    roots: &[IrId],
    roles: &[ArrayRole],
    control: &CheckControl,
    limits: &Limits,
) -> Result<Reduced, Error> {
    let mut map = HashMap::new();
    let mut mapping = Vec::new();
    let mut applications = Vec::new();
    let mut arithmetic = Vec::new();
    let mut arrays = array::Abstraction {
        roles: roles.to_vec(),
        ..array::Abstraction::default()
    };
    for &original in &source.originals {
        control.poll().map_err(Error::Stopped)?;
        if mapping.len() >= limits.nodes {
            return Err(Error::Incomplete(Bound::Nodes(limits.nodes)));
        }
        let view = arena.view(original)?;
        let sort = view.sort;
        let args: Vec<_> = view.arguments().collect();
        let position = *source
            .positions
            .get(&original)
            .ok_or(Error::MissingNode(original))? as usize;
        if let UfNode::Array(node) = &source.query.nodes[position] {
            if let Some(image) =
                arrays.abstract_node(context, arena, original, node, &args, &map)?
            {
                map.insert(original, image);
                mapping.push((original, image));
            }
            continue;
        }
        let width = arena.bv_width(original).map_or(0, |width| width.get());
        // Keep cheap strides visible to array congruence. Abstracting a
        // shift as an arbitrary word also hides all its fixed low bits.
        let stride = !roles.is_empty()
            && !limits.fp_arrays
            && view.kind == IrKind::BitVector(BvKind::Multiply)
            && width <= 128
            && args.iter().any(|&arg| {
                arena
                    .bv_constant_bits(arg)
                    .is_ok_and(|bits| bits.iter().filter(|&&bit| bit).count() == 1)
            });
        let rewritten = if !stride && arithmetic::selected(view.kind, width) {
            let IrKind::BitVector(kind) = view.kind else {
                return Err(Error::InvalidOriginal(original));
            };
            let arguments: [IrId; 2] = args
                .try_into()
                .map_err(|_| Error::InvalidOriginal(original))?;
            let fresh = context.declare("arithmetic-result", &[], sort)?;
            let result = arena.intern_application(fresh, &[], sort, &[])?;
            arithmetic.push(arithmetic::Application {
                source: original,
                kind,
                width,
                arguments,
                result,
            });
            result
        } else if let IrKind::Ground(Operator::Apply(declaration)) = view.kind {
            if args.is_empty() {
                original
            } else {
                let fresh = context.declare("uf-result", &[], sort)?;
                let result = arena.intern_application(fresh, &[], sort, &[])?;
                applications.push(AbstractApplication {
                    source: original,
                    declaration,
                    arguments: args,
                    result,
                });
                result
            }
        } else {
            let arguments: Vec<_> = args
                .iter()
                .map(|id| map.get(id).copied().ok_or(Error::MissingNode(*id)))
                .collect::<Result<_, _>>()?;
            arena.rewrite_bv_node(original, &arguments)?
        };
        map.insert(original, rewritten);
        mapping.push((original, rewritten));
    }
    let reduced_roots = roots
        .iter()
        .map(|id| map.get(id).copied().ok_or(Error::MissingNode(*id)))
        .collect::<Result<_, _>>()?;
    arrays.generate(context, arena, &map, control)?;
    Ok(Reduced {
        mapping,
        map,
        roots: reduced_roots,
        applications,
        arrays,
        arithmetic,
    })
}

fn equality(
    arena: &mut IrArena,
    boolean: crate::term::Sort,
    left: IrId,
    right: IrId,
) -> Result<IrId, Error> {
    if arena.bv_width(left).is_ok() {
        Ok(arena.intern_bv_equal(left, right)?)
    } else {
        Ok(arena.intern_ground(Operator::Equal, boolean, &[left, right])?)
    }
}

fn congruence(
    context: &Context,
    arena: &mut IrArena,
    reduced: &Reduced,
    left: usize,
    right: usize,
    control: &CheckControl,
) -> Result<IrId, Error> {
    let a = &reduced.applications[left];
    let b = &reduced.applications[right];
    if a.declaration != b.declaration
        || a.arguments.len() != b.arguments.len()
        || a.arguments.is_empty()
    {
        return Err(Error::InvalidOriginal(a.source));
    }
    let boolean = context.bool_sort();
    let mut antecedent = None;
    for (index, (&x, &y)) in a.arguments.iter().zip(&b.arguments).enumerate() {
        refinement::poll_count(control, index)?;
        let term = equality(arena, boolean, reduced.map[&x], reduced.map[&y])?;
        antecedent = Some(match antecedent {
            None => term,
            Some(previous) => arena.intern_ground(Operator::And, boolean, &[previous, term])?,
        });
    }
    let consequent = equality(arena, boolean, a.result, b.result)?;
    Ok(arena.intern_ground(
        Operator::Implies,
        boolean,
        &[
            antecedent.ok_or(Error::InvalidOriginal(a.source))?,
            consequent,
        ],
    )?)
}

fn decoded(candidate: &Candidate, control: &CheckControl) -> Result<HashMap<IrId, Value>, Error> {
    let mut values = HashMap::new();
    for node in &candidate.nodes {
        control.poll().map_err(Error::Stopped)?;
        let value = match node.width {
            None if node.bits.len() == 1 => Value::Bool(node.bits[0]),
            Some(width) if usize::try_from(width).ok() == Some(node.bits.len()) => {
                let mut integer = rug::Integer::new();
                for (bit, &set) in node.bits.iter().enumerate() {
                    refinement::poll_count(control, bit)?;
                    integer.set_bit(u32::try_from(bit).map_err(|_| Error::IdentitySpace)?, set);
                }
                Value::Word(
                    Word::try_from_int(width, integer)
                        .map_err(|_| Error::InvalidCandidate(node.source))?,
                )
            }
            _ => return Err(Error::InvalidCandidate(node.source)),
        };
        if values.insert(node.source, value).is_some() {
            return Err(Error::InvalidCandidate(node.source));
        }
    }
    Ok(values)
}

fn abstract_values(
    source: &Source,
    reduced: &Reduced,
    values: &HashMap<IrId, Value>,
    control: &CheckControl,
    limit: usize,
) -> Result<Vec<Value>, Error> {
    let mut overrides = vec![None; source.query.nodes.len()];
    for (count, (&original, &position)) in source.positions.iter().enumerate() {
        refinement::poll_count(control, count)?;
        let index = usize::try_from(position).map_err(|_| Error::IdentitySpace)?;
        let read = matches!(&source.query.nodes[index], UfNode::Array(node) if !node.is_array());
        if matches!(&source.query.nodes[index], UfNode::Apply { .. })
            || read
            || source.variables.contains(&original)
        {
            let translated = reduced.map[&original];
            overrides[index] = Some(match values.get(&translated) {
                Some(value) => value.clone(),
                None => model::zero(source.query.nodes[index].sort())?,
            });
        }
    }
    Ok(uf::abstract_values(
        &source.query,
        &overrides,
        control,
        limit,
    )?)
}

fn conflicts(
    source: &Source,
    reduced: &Reduced,
    values: &[Value],
    control: &CheckControl,
) -> Result<Vec<(usize, usize)>, Error> {
    let mut buckets: HashMap<(Declaration, Vec<Value>), (usize, Value)> = HashMap::new();
    let mut pairs = Vec::new();
    for (index, application) in reduced.applications.iter().enumerate() {
        control.poll().map_err(Error::Stopped)?;
        let arguments = application
            .arguments
            .iter()
            .map(|argument| {
                let position = usize::try_from(source.positions[argument])
                    .map_err(|_| Error::IdentitySpace)?;
                Ok(values[position].clone())
            })
            .collect::<Result<Vec<_>, Error>>()?;
        let position = usize::try_from(source.positions[&application.source])
            .map_err(|_| Error::IdentitySpace)?;
        let result = values[position].clone();
        let key = (application.declaration, arguments);
        if let Some((other, old)) = buckets.get(&key) {
            if old != &result {
                pairs.push((*other, index));
            }
        } else {
            buckets.insert(key, (index, result));
        }
    }
    Ok(pairs)
}

/// Omits rows equal to the typed default, which table lookup returns for every omitted tuple.
fn lift(source: &Source, values: &[Value], control: &CheckControl) -> Result<UfModel, Error> {
    let mut model_values = vec![None; source.query.nodes.len()];
    let mut tables: Vec<HashMap<Vec<Value>, Value>> =
        vec![HashMap::new(); source.query.signatures.len()];
    let mut ordered_rows = vec![Vec::new(); source.query.signatures.len()];
    for (index, node) in source.query.nodes.iter().enumerate() {
        control.poll().map_err(Error::Stopped)?;
        match node {
            UfNode::Apply { function, args, .. } => {
                let function_index =
                    usize::try_from(*function).map_err(|_| Error::IdentitySpace)?;
                let mut tuple = Vec::new();
                for (count, &argument) in args.iter().enumerate() {
                    refinement::poll_count(control, count)?;
                    let position = usize::try_from(argument).map_err(|_| Error::IdentitySpace)?;
                    tuple.push(values[position].clone());
                }
                if let Some(previous) = tables[function_index].get(&tuple) {
                    if previous != &values[index] {
                        return Err(Error::ConflictingTable(*function));
                    }
                } else {
                    tables[function_index].insert(tuple.clone(), values[index].clone());
                    ordered_rows[function_index].push(UfRow {
                        arguments: tuple,
                        result: values[index].clone(),
                    });
                }
            }
            UfNode::Bv(_) if source.variable_positions.contains(&index) => {
                model_values[index] = Some(values[index].clone())
            }
            _ => {}
        }
    }
    let mut functions = Vec::new();
    for (count, (signature, table)) in source.query.signatures.iter().zip(ordered_rows).enumerate()
    {
        refinement::poll_count(control, count)?;
        let default = model::zero(signature.result)?;
        let mut rows = Vec::new();
        for (count, row) in table.into_iter().enumerate() {
            refinement::poll_count(control, count)?;
            if row.result != default {
                rows.push(row);
            }
        }
        functions.push(UfInterpretation { rows, default });
    }
    Ok(UfModel {
        values: model_values,
        functions,
    })
}

pub(crate) struct Original<'a> {
    pub(crate) roots: &'a [IrId],
    pub(crate) functions: &'a [Declaration],
    pub(crate) declarations: &'a [Declaration],
}

fn checker_budget(limits: &Limits) -> Result<CheckBudget, Error> {
    // Each round independently checks its complete reduction; Limits::rounds bounds repetition.
    Ok(CheckBudget {
        nodes: u64::try_from(limits.nodes)
            .map_err(|_| Error::IdentitySpace)?
            .saturating_mul(16),
        pairs: u64::try_from(limits.lemmas).map_err(|_| Error::IdentitySpace)?,
    })
}

#[cfg(test)]
fn check_round(
    context: &Context,
    arena: &IrArena,
    original: &Original<'_>,
    refinement: &Refinement<'_>,
    control: &CheckControl,
    limits: &Limits,
) -> Result<(), Error> {
    let roles = refinement.reduced.arrays.roles.clone();
    check_arrays_round(
        context, arena, original, &roles, refinement, control, limits,
    )
    .map(|_| ())
}

/// Checks one round's reduction; the roles are the caller's translation, never the abstraction's copy.
fn check_arrays_round(
    context: &Context,
    arena: &IrArena,
    original: &Original<'_>,
    roles: &[ArrayRole],
    refinement: &Refinement<'_>,
    control: &CheckControl,
    limits: &Limits,
) -> Result<AcceptedArithmetic<IrId>, Error> {
    let (_, accepted) = check_arithmetic_reduction(
        context,
        arena,
        Reduction {
            original_declarations: original.declarations,
            original_roots: original.roots,
            supplied_mapping: &refinement.reduced.mapping,
            reduced_roots: &refinement.reduced.roots,
            lemmas: &refinement.lemmas,
            coverage: if refinement.eager {
                Coverage::Eager
            } else {
                Coverage::Partial
            },
        },
        Arrays {
            roles,
            generated: &refinement.reduced.arrays.generated,
            lemmas: &refinement.array_lemmas,
        },
        &refinement.arithmetic.lemmas,
        checker_budget(limits)?,
        control,
    )?;
    Ok(accepted)
}

fn round_roots(refinement: &Refinement<'_>) -> Vec<IrId> {
    let mut roots = refinement.reduced.roots.clone();
    roots.extend_from_slice(&refinement.lemmas);
    roots.extend(refinement.array_lemmas.iter().map(|lemma| lemma.node));
    roots.extend(refinement.arithmetic.lemmas.iter().map(|lemma| lemma.node));
    roots
}

/// Refuses a round whose arithmetic lemma roots differ from the ones the reduction checker accepted for
/// exactly this original query, mapping and lemma list.
fn authorize_arithmetic(
    context: &Context,
    arena: &IrArena,
    original: &Original<'_>,
    roles: &[ArrayRole],
    refinement: &Refinement<'_>,
    accepted: &AcceptedArithmetic<IrId>,
) -> Result<(), Error> {
    let roots: Vec<_> = refinement
        .arithmetic
        .lemmas
        .iter()
        .map(|lemma| lemma.node)
        .collect();
    let authorized = accepted.authorizes(
        context,
        arena,
        &Reduction {
            original_declarations: original.declarations,
            original_roots: original.roots,
            supplied_mapping: &refinement.reduced.mapping,
            reduced_roots: &refinement.reduced.roots,
            lemmas: &refinement.lemmas,
            coverage: if refinement.eager {
                Coverage::Eager
            } else {
                Coverage::Partial
            },
        },
        &Arrays {
            roles,
            generated: &refinement.reduced.arrays.generated,
            lemmas: &refinement.array_lemmas,
        },
        &roots,
    );
    if authorized {
        Ok(())
    } else {
        Err(Error::Check(CheckError::ArithmeticSchema(0)))
    }
}

#[cfg(test)]
fn compose_round(
    arena: &mut IrArena,
    refinement: &Refinement<'_>,
    control: &CheckControl,
    limits: &Limits,
    stats: &mut Stats,
) -> Result<BvOutcome, Error> {
    compose_certified_round(arena, refinement, control, limits, stats).map(Into::into)
}

/// The round's candidate from the appended payload, or `None` when the round must run fresh and
/// certified: the appended search refuted it (only a certified round publishes UNSAT), or appending
/// failed and the query stops reusing.
#[allow(clippy::disallowed_methods, reason = "R B253")]
fn reused_round(
    arena: &mut IrArena,
    refinement: &Refinement<'_>,
    reuse: &mut Option<ExtendingBv<'_>>,
    control: &CheckControl,
    stats: &mut Stats,
) -> Result<Option<Candidate>, Error> {
    // Taken by value: a refused append or search drops the state, and the query stops reusing.
    let Some(mut extending) = reuse.take() else {
        return Ok(None);
    };
    let roots = round_roots(refinement);
    let mut work = 0usize;
    let problem = arena.freeze_bv_problem_controlled(&roots, || {
        refinement::poll_count(control, work)?;
        work = work.wrapping_add(1);
        Ok::<_, Error>(())
    })?;
    #[allow(clippy::disallowed_methods, reason = "R B252")]
    let start = Instant::now();
    let searched = extending
        .append(&problem, control)
        .map(|_| ())
        .and_then(|()| extending.search(control));
    stats.round_ns += start.elapsed().as_nanos();
    match searched {
        Ok(Searched::Satisfiable(candidate)) => {
            stats.reused_rounds += 1;
            stats.gates = extending.gates();
            *reuse = Some(extending);
            Ok(Some(candidate))
        }
        // Refuted at level 0, the kept search answers nothing later; the certified round decides.
        Ok(Searched::Unsatisfiable) => {
            stats.reused_rounds += 1;
            Ok(None)
        }
        Err(ComposeError::Stopped(reason)) => Err(Error::Stopped(reason)),
        Err(_) => Ok(None),
    }
}

#[allow(clippy::disallowed_methods, reason = "R B255")]
fn compose_certified_round(
    arena: &mut IrArena,
    refinement: &Refinement<'_>,
    control: &CheckControl,
    limits: &Limits,
    stats: &mut Stats,
) -> Result<CertifiedBvOutcome, Error> {
    let roots = round_roots(refinement);
    let mut work = 0usize;
    let problem = arena.freeze_bv_problem_controlled(&roots, || {
        refinement::poll_count(control, work)?;
        work = work.wrapping_add(1);
        Ok::<_, Error>(())
    })?;
    #[allow(clippy::disallowed_methods, reason = "R B254")]
    let start = Instant::now();
    stats.fresh_rounds += 1;
    let mut compose = ComposeLimits {
        circuit_style: limits.circuit_style(),
        ..ComposeLimits::for_budget(&limits.aig)
    };
    let result = if limits.fp_arrays {
        // Keep the FP projection's established model/refinement trajectory. This terminal
        // independently checks the original round; word preprocessing remains on ordinary UF.
        decide_bv_certified_with_limits(&problem, &limits.aig, &compose, control)
    } else {
        compose.elimination = if !refinement.reduced.applications.is_empty() {
            Elimination::Skip
        } else {
            Elimination::Run
        };
        decide_preprocessed_certified_with_limits(&problem, &limits.aig, &compose, control)
    };
    stats.round_ns += start.elapsed().as_nanos();
    let (outcome, metrics) = result?;
    if let CertifiedBvOutcome::Unsatisfiable(receipt) = &outcome {
        if !receipt.matches(&problem) {
            return Err(Error::Compose(ComposeError::SourceChanged));
        }
    }
    stats.compile_ns += metrics.compile_ns + metrics.root_check_ns;
    stats.compare_ns += metrics.compare_ns;
    stats.search_ns += metrics.search_ns;
    stats.model_ns += metrics.model_ns;
    stats.gates = metrics.gates;
    match outcome {
        CertifiedBvOutcome::Unknown(reason) => Err(Error::Stopped(reason)),
        other => Ok(other),
    }
}

fn check_model(
    source: &Source,
    model: &UfModel,
    control: &CheckControl,
    limits: &Limits,
) -> Result<(), Error> {
    uf::evaluate_original_with_arrays(
        &source.query,
        model,
        &source.arrays,
        control,
        limits.nodes.saturating_mul(64),
    )?;
    Ok(())
}

/// Candidate values of the generated array constants; one the candidate leaves unconstrained
/// takes its sort's zero.
fn generated_values(
    context: &Context,
    arena: &IrArena,
    reduced: &Reduced,
    assignment: &HashMap<IrId, Value>,
    control: &CheckControl,
) -> Result<HashMap<IrId, Value>, Error> {
    let mut values = HashMap::new();
    for (count, &(_, node)) in reduced.arrays.generated.iter().enumerate() {
        refinement::poll_count(control, count)?;
        let value = match assignment.get(&node) {
            Some(value) => value.clone(),
            None => model::zero(query::scalar_sort(context, arena.view(node)?.sort)?)?,
        };
        values.insert(node, value);
    }
    Ok(values)
}

#[cfg(test)]
pub(crate) fn solve(
    context: &mut Context,
    arena: &mut IrArena,
    original: &Original<'_>,
    control: &CheckControl,
    limits: &Limits,
    stats: &mut Stats,
) -> Result<Outcome, Error> {
    solve_with_arrays(context, arena, original, &[], control, limits, stats)
}

/// [`solve`] for a query whose array sorts have these roles.
#[cfg(test)]
pub(crate) fn solve_with_arrays(
    context: &mut Context,
    arena: &mut IrArena,
    original: &Original<'_>,
    roles: &[ArrayRole],
    control: &CheckControl,
    limits: &Limits,
    stats: &mut Stats,
) -> Result<Outcome, Error> {
    solve_certified_with_arrays(context, arena, original, roles, control, limits, stats)
        .map(Into::into)
}

/// [`solve_with_arrays`] whose UNSAT carries the accepted terminal receipt of its refuting round.
pub(crate) fn solve_certified_with_arrays(
    context: &mut Context,
    arena: &mut IrArena,
    original: &Original<'_>,
    roles: &[ArrayRole],
    control: &CheckControl,
    limits: &Limits,
    stats: &mut Stats,
) -> Result<CertifiedOutcome, Error> {
    solve_rounds(
        context, arena, original, roles, control, limits, stats, None,
    )
}

/// Returns the checked refuting round's roots, retaining original occurrences before hard lemmas.
#[cfg(feature = "certify")]
pub(crate) fn refuting_roots(
    context: &mut Context,
    arena: &mut IrArena,
    original: &Original<'_>,
    roles: &[ArrayRole],
    control: &CheckControl,
    limits: &Limits,
    stats: &mut Stats,
) -> Result<Option<Vec<IrId>>, Error> {
    let mut roots = Vec::new();
    match solve_rounds(
        context,
        arena,
        original,
        roles,
        control,
        limits,
        stats,
        Some(&mut roots),
    )? {
        CertifiedOutcome::Unsat(_) => Ok(Some(roots)),
        CertifiedOutcome::Sat { .. } => Ok(None),
    }
}

#[allow(
    clippy::too_many_arguments,
    reason = "The checked and hint entries share one bounded round loop."
)]
fn solve_rounds(
    context: &mut Context,
    arena: &mut IrArena,
    original: &Original<'_>,
    roles: &[ArrayRole],
    control: &CheckControl,
    limits: &Limits,
    stats: &mut Stats,
    refuted: Option<&mut Vec<IrId>>,
) -> Result<CertifiedOutcome, Error> {
    let mut source = Source::with_arrays(
        context,
        arena,
        original.roots,
        original.functions,
        roles,
        control,
        limits.nodes,
    )?;
    let reduced = abstract_arrays(
        context,
        arena,
        &source,
        original.roots,
        roles,
        control,
        limits,
    )?;
    let mut refinement = Refinement::new(context, arena, &reduced, control, limits, stats)?;
    if roles.is_empty() && !limits.fp_arrays {
        refinement.arithmetic.seed_splits(
            context,
            arena,
            &reduced,
            control,
            limits.lemmas.saturating_sub(refinement.lemmas.len()),
        )?;
    }
    let mut reuse = limits.reuse.then(|| {
        ExtendingBv::new(
            ComposeLimits {
                circuit_style: limits.circuit_style(),
                ..ComposeLimits::for_budget(&limits.aig)
            },
            control,
        )
    });
    for round in 0..limits.rounds {
        control.poll().map_err(Error::Stopped)?;
        stats.rounds = round + 1;
        stats.lemmas = refinement.lemmas.len();
        let accepted = check_arrays_round(
            context,
            arena,
            original,
            roles,
            &refinement,
            control,
            limits,
        )?;
        authorize_arithmetic(context, arena, original, roles, &refinement, &accepted)?;
        // Round 0 runs fresh and certified as without reuse, so a query it decides pays nothing more.
        let reused = if round == 0 {
            None
        } else {
            reused_round(arena, &refinement, &mut reuse, control, stats)?
        };
        let outcome = match reused {
            Some(candidate) => CertifiedBvOutcome::Satisfiable(candidate),
            None => compose_certified_round(arena, &refinement, control, limits, stats)?,
        };
        refinement
            .arithmetic
            .accept(&reduced.arithmetic, stats.gates);
        #[allow(clippy::disallowed_methods, reason = "R B258")]
        match outcome {
            CertifiedBvOutcome::Unsatisfiable(terminal) => {
                if let Some(refuted) = refuted {
                    *refuted = round_roots(&refinement);
                }
                return Ok(CertifiedOutcome::Unsat(Box::new(AcceptedUfUnsat {
                    terminal,
                    roots: original.roots.to_vec(),
                    declarations: original.declarations.to_vec(),
                    epoch: arena.epoch(),
                })));
            }
            CertifiedBvOutcome::Unknown(reason) => return Err(Error::Stopped(reason)),
            CertifiedBvOutcome::CertificateUnknown(reason) => {
                return Err(Error::Certificate(reason))
            }
            CertifiedBvOutcome::Satisfiable(candidate) => {
                #[allow(clippy::disallowed_methods, reason = "R B256")]
                let start = Instant::now();
                let assignment = decoded(&candidate, control)?;
                let values = abstract_values(
                    &source,
                    &reduced,
                    &assignment,
                    control,
                    limits.nodes.saturating_mul(64),
                )?;
                let required = conflicts(&source, &reduced, &values, control)?;
                let arithmetic_required =
                    arithmetic::violations(&source, &reduced, &values, &assignment, control)?;
                let generated = generated_values(context, arena, &reduced, &assignment, control)?;
                let mut checked = array::check(
                    &reduced.arrays,
                    &array::Values {
                        source: &source,
                        originals: &values,
                        generated: &generated,
                    },
                    control,
                )?;
                #[allow(clippy::disallowed_methods, reason = "R B257")]
                if required.is_empty()
                    && checked.violations.is_empty()
                    && arithmetic_required.is_empty()
                {
                    let model = lift(&source, &values, control)?;
                    source.arrays = array::lift(&source, checked.rows)?;
                    check_model(&source, &model, control, limits)?;
                    stats.model_ns += start.elapsed().as_nanos();
                    return Ok(CertifiedOutcome::Sat {
                        source: Box::new(source),
                        model,
                    });
                }
                if round == 3 && limits.lemmas == usize::MAX {
                    reduced
                        .arrays
                        .batch_cells(arena, &mut checked.violations, control)?;
                }
                let mut added = refinement.install(context, arena, &required, control, limits)?
                    + refinement.install_arrays(
                        context,
                        arena,
                        checked.violations,
                        control,
                        limits,
                    )?;
                let used = refinement
                    .lemmas
                    .len()
                    .saturating_add(refinement.array_lemmas.len())
                    .saturating_add(refinement.arithmetic.lemmas.len());
                added += refinement.arithmetic.propose(
                    context,
                    arena,
                    &reduced,
                    &arithmetic_required,
                    control,
                    limits.lemmas.saturating_sub(used),
                )?;
                stats.model_ns += start.elapsed().as_nanos();
                if added == 0 {
                    return Err(Error::NoProgress);
                }
            }
        }
    }
    Err(Error::Incomplete(Bound::Rounds(limits.rounds)))
}

#[cfg(test)]
mod checker_fault_tests;
#[cfg(test)]
mod checker_tests;
#[cfg(test)]
pub(crate) mod poll_tests;
#[cfg(test)]
mod resource_tests;
#[cfg(test)]
mod tests;
