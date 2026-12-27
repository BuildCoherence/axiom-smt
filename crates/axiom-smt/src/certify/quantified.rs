//! Independent reconstruction of a universal instantiation from the original
//! assertion and a substitution vector, checked by exact structural identity.
//!
//! A claim names the original assertion, a universal binder block, one closed
//! term per bound variable of the block in de Bruijn index order (index zero is
//! the innermost variable of the block), and the claimed instance. The kernel
//! reconstructs the block's body under the substitution and accepts the claim
//! only when the reconstruction is exactly the claimed term.
//!
//! The instance and the substitution are given as [`ClaimNode`] trees, plain
//! structural data the producer assembles independently of the original. Their
//! sort labels are claims too: every node of a vector term must carry the sort
//! its operator is declared to return in the query's context over its
//! arguments' sorts, and the term's sort must be its variable's sort. The
//! claimed instance needs no sort walk of its own: away from the substituted
//! positions it is compared with the original's captured sorts, and at them
//! with a vector term already checked.
//!
//! The reconstruction walks the original's captured nodes with an explicit work
//! stack rather than a call on the term's depth. At a position under `d` inner
//! binders, a bound index below `d` is an inner variable and is kept, an index
//! in `d..d+k` (with `k` the block's size) is a block variable and is replaced
//! by vector entry `i - d`, and an index at or above `d + k` names a variable
//! outside the block, which a whole-root claim cannot contain, so it is
//! refused. Because the claim is whole-root, the last case is impossible for a
//! well-formed body; it is still refused rather than silently shifted. Binder
//! depths are added with a check, and a depth past the index width is refused.
//!
//! Substituted terms are closed, so a kept inner variable keeps its index
//! unchanged and no shift is needed; closedness is enforced in the vector
//! validation, where every vector term is checked to carry no free bound index.
//!
//! Every walk (the vector validation, the body reconstruction, and each
//! comparison of a substituted term with the claim) is charged against one node
//! budget, and the control is polled on the first charge and then once every
//! [`POLL_INTERVAL`] units, so a control that is already stopped yields
//! `Stopped` before the budget is ever consulted. The position a refusal
//! reports is kept in one trail of argument positions, and a pending frame owns
//! no heap memory, so the walk holds memory linear in the term's depth.
//!
//! A Skolem step extends the signature: for an existential block in positive
//! position, or a universal block in negative position, it introduces one
//! fresh symbol per variable of the block, applied to every enclosing
//! universal variable, and accepts the assertion with the block replaced by
//! its body over those applications. That is a conservative extension for
//! refutation: the step preserves satisfiability, not equivalence, so a fresh
//! symbol never enters a check as a lemma the original signature entails. The
//! step is checked by the same reconstruction walk; the path to the block
//! fixes its polarity and its enclosing universal variables, and a stream's
//! [`FreshRegistry`] keeps each symbol's signature, its source and its scope,
//! so an identity is never given to a second obligation.
//!
//! A pattern instance is a universal instance with the trigger evidence that
//! scheduled it: one of the block's declared trigger groups, which must cover
//! every variable of the block, and one ground match per pattern term. Each
//! pattern term, instantiated by the vector, must be its match, where a
//! subterm may differ only through a cited equality that is a live fact of
//! the stream. The evidence is checked on top of the instance kernel; it adds
//! no soundness, and a valid instance without it is still an instance.
//!
//! An original step admits a premise of the query itself as a fact: the
//! root of one of its assertions, or of one of its check's assumptions, named
//! by its root identity, which carries the capture and the index. The claimed
//! formula must be exactly the captured root. A root of another capture (an
//! earlier check, or another query) is refused, so a stream's facts all
//! follow from one query's originals.
//!
//! A lemma step checks a clause about a closed universal claim: an instance
//! lemma by universal elimination, a Skolem lemma with new fresh constants. A
//! ground refutation builds a private ground query of the stream's cited
//! facts, each quantified subformula an atom the checker binds by the claim's
//! structure, and accepts it refuted only on the certificate checker of a
//! decision at the Full evidence level. See [`lemma`].
//!
//! A stream exposes an UNSAT artifact only through
//! [`QuantifiedChecker::finalize`], and only when every step was accepted, a
//! contradiction was reached, and the query's original syntax is still live.

use crate::certify::bv_eval::Value;
use crate::check_control::{CheckControl, ResourceKind, StopReason};
use crate::query::quantified::OriginalAssertionView;
use crate::query::quantified::OriginalQueryView;
use crate::query::Logic;
use crate::query::QueryCaptureIdentity;
use crate::query::QuerySnapshot;
use crate::term::quantified::{
    OriginalBinderLocation, OriginalFormulaRef, OriginalKind, OriginalNodeId, OriginalNodeView,
    OriginalPatternId, OriginalRootId,
};
use crate::term::Term;
use crate::term::{Operator, Sort, SortDescriptor};
use std::collections::HashSet;

#[path = "quantified_lemma.rs"]
mod lemma;
use lemma::Lemma;
pub use lemma::LemmaClaim;
pub(crate) use lemma::{GroundIdentity, GroundQuery};

/// The number of charged units between two polls of the control.
const POLL_INTERVAL: u64 = 64;

/// A node of an instance or substitution, as plain structural data.
#[derive(Clone, Debug)]
pub enum ClaimNode {
    /// A ground term: an operator applied to closed arguments.
    Ground {
        operator: Operator,
        sort: Sort,
        arguments: Box<[ClaimNode]>,
    },
    /// A bound variable, a de Bruijn index into the enclosing binders.
    Bound { index: u32, sort: Sort },
    /// A universal quantifier over `binders` (outer to inner).
    Forall {
        binders: Box<[Sort]>,
        body: Box<ClaimNode>,
    },
    /// An existential quantifier over `binders` (outer to inner).
    Exists {
        binders: Box<[Sort]>,
        body: Box<ClaimNode>,
    },
    /// An application of a fresh symbol a Skolem step introduced.
    Fresh {
        symbol: FreshSymbol,
        sort: Sort,
        arguments: Box<[ClaimNode]>,
    },
}

/// A universal-instance claim: which original assertion, which binder block in
/// it, the substitution vector, and the claimed instance.
#[derive(Debug)]
pub struct UniversalInstanceClaim {
    /// The original assertion this instance is of.
    pub assertion_id: crate::session::AssertionId,
    /// The universal binder block inside the assertion.
    pub block: OriginalBinderLocation,
    /// One closed term per bound variable of the block, index zero being the
    /// innermost variable.
    pub vector: Box<[ClaimNode]>,
    /// The claimed instance.
    pub claimed: ClaimNode,
}

/// A sampled universal instance: which original assertion, which root universal
/// binder block in it, and one closed value per binder of the block, outermost
/// binder first (bound index zero is the innermost variable). The values are
/// closed by construction: a Boolean binder takes a Boolean, a bit-vector
/// binder takes a word of its declared width.
#[derive(Debug)]
pub(crate) struct SampledInstanceClaim {
    /// The original assertion this instance is of.
    pub(crate) assertion_id: crate::session::AssertionId,
    /// The root universal binder block inside the assertion.
    pub(crate) block: OriginalBinderLocation,
    /// One closed value per binder of the block, outermost binder first: entry
    /// `i` is the value of binder `i`, and bound index `j` is binder `k - 1 - j`.
    pub(crate) vector: Box<[Value]>,
}

/// Node budget for the reconstruction and comparison.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct InstanceBudget {
    pub nodes: u64,
}

impl InstanceBudget {
    pub(crate) const DEFAULT_NODES: u64 = 1_048_576;
}

impl Default for InstanceBudget {
    fn default() -> Self {
        Self {
            nodes: Self::DEFAULT_NODES,
        }
    }
}

/// Which bound is exhausted in an incomplete verdict.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InstanceBound {
    Nodes,
}

/// Which operation was in progress when the bound was exhausted. Reconstructing
/// the body includes validating the terms it substitutes and comparing them
/// with the claim.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InstanceOperation {
    ReconstructBody,
}

/// The typed verdict of a universal-instance check.
#[derive(Debug, PartialEq)]
pub enum Verdict {
    Accepted,
    Refused(Refusal),
    Incomplete {
        bound: InstanceBound,
        operation: InstanceOperation,
    },
    Stopped(StopReason),
}

/// A typed refusal reason.
#[derive(Debug, PartialEq)]
pub enum Refusal {
    WrongLength {
        expected: u32,
        found: u32,
    },
    SortMismatch {
        position: u32,
    },
    OpenSubstitution {
        position: u32,
    },
    NotARootUniversalBlock,
    ConclusionDiffers {
        at: Box<[u32]>,
    },
    UnknownAssertion,
    /// The assertion has no captured source root the block could belong to.
    NoSourceRoot,
    /// A binder depth does not fit the width of a bound index.
    DepthOverflow,
    /// The query's original syntax cannot be read, because its scope is retired.
    OriginalsUnavailable,
    /// A bound index names no binder of the original.
    UnboundIndex,
    /// The block is a universal in positive or an existential in negative
    /// position: a Skolem step would change its meaning.
    PolarityMismatch,
    /// The path to the block crosses a connective that gives it no polarity.
    NoPolarity,
    /// The path to the block crosses an existential context, which must be
    /// Skolemized first.
    OuterExistential,
    /// A witness is not applied to exactly the enclosing universal variables.
    WrongDependencies {
        position: u32,
    },
    /// A witness's identity skips the next fresh identity.
    SymbolOutOfOrder {
        position: u32,
    },
    /// A witness's identity belongs to a retired symbol.
    SymbolRetired {
        position: u32,
    },
    /// A witness's identity belongs to another obligation or signature.
    SourceCollision {
        position: u32,
    },
    /// The step's family has no checked rule here.
    UnsupportedRule(LaterFamily),
    /// An earlier step was refused, so the stream accepts nothing more.
    Poisoned,
    /// A step names a fact that is not live in the stream.
    UnknownFact,
    /// The two facts are not a formula and its negation.
    NotComplementary,
    /// A scope is closed that was never opened.
    ScopeUnderflow,
    /// The trigger is not a pattern group declared on the block.
    UnknownTrigger,
    /// A variable of the block occurs in no term of the trigger group, so a
    /// match of the group does not bind it.
    UncoveredVariable {
        position: u32,
    },
    /// The matches are not one per term of the trigger group.
    MatchCount {
        expected: u32,
        found: u32,
    },
    /// A cited equality premise is not an equation.
    NotAnEquality {
        position: u32,
    },
    /// A pattern term of the group, instantiated by the vector, is not its
    /// match, not even through the cited equalities.
    MatchDiffers {
        term: u32,
    },
    /// The root belongs to another capture: another query, or an earlier
    /// check of the same session.
    ForeignCapture,
    /// The capture has no assertion at this root index.
    NoSuchAssertion {
        index: u32,
    },
    /// The capture has no assumption at this root index.
    NoSuchAssumption {
        index: u32,
    },
    /// A lemma's claim is not a closed universal with declared labels.
    OpenClaim,
    /// A lemma's clause is not `not Q or I` (instance) or `Q or I` (Skolem)
    /// for exactly the lemma's claim `Q`.
    LemmaPolarity,
    /// A Skolem lemma's witness is not the next new nullary fresh symbol.
    NotFresh {
        position: u32,
    },
    /// A cited fact has a form the ground query cannot hold.
    IllFormedFact,
    /// The ground query of the cited facts is not refuted at the Full
    /// evidence level.
    GroundNotRefuted,
}

/// Reconstruct the block's body under the substitution and compare it, by
/// exact structural identity, against the claimed term. The original syntax
/// and the declared sorts are both read from `snapshot`.
pub fn check_universal_instance(
    snapshot: &QuerySnapshot,
    claim: &UniversalInstanceClaim,
    budget: &InstanceBudget,
    control: &CheckControl,
) -> Verdict {
    let mut meter = Meter::new(budget, control);
    match instance(snapshot, &FreshRegistry::default(), claim, &mut meter) {
        Ok(()) => Verdict::Accepted,
        Err(verdict) => verdict,
    }
}

/// The universal-instance check, with the fresh symbols a vector term may
/// apply.
fn instance(
    snapshot: &QuerySnapshot,
    fresh: &FreshRegistry,
    claim: &UniversalInstanceClaim,
    meter: &mut Meter<'_>,
) -> Result<(), Verdict> {
    let view = original_view(snapshot)?;
    let (_, block) = authenticated_block(&view, claim.assertion_id, &claim.block)?;
    if !claim.block.path.is_empty() {
        return Err(Verdict::Refused(Refusal::NotARootUniversalBlock));
    }
    if block.kind != OriginalKind::Forall {
        return Err(Verdict::Refused(Refusal::NotARootUniversalBlock));
    }
    if block.arguments.is_empty() {
        return Err(Verdict::Refused(Refusal::NotARootUniversalBlock));
    }
    validate_vector(snapshot, fresh, &block, &claim.vector, meter)?;
    compare_body(
        &view,
        block.arguments[0],
        &claim.claimed,
        &Substitution::Instance(&claim.vector),
        meter,
    )
}

/// The sampled-instance check: the claim must name the query's own root universal
/// block in a bit-vector logic, its values must be closed scalars of their
/// binders' sorts, and the block's body must hold no nested quantifiers or
/// source operations the ground query cannot hold. The values are closed by
/// construction, so no walk of their shape is needed.
fn sampled_instance(
    snapshot: &QuerySnapshot,
    claim: &SampledInstanceClaim,
    meter: &mut Meter<'_>,
) -> Result<(), Verdict> {
    let view = original_view(snapshot)?;
    let (_, block) = authenticated_block(&view, claim.assertion_id, &claim.block)?;
    if !claim.block.path.is_empty() {
        return Err(Verdict::Refused(Refusal::NotARootUniversalBlock));
    }
    if block.kind != OriginalKind::Forall {
        return Err(Verdict::Refused(Refusal::NotARootUniversalBlock));
    }
    if block.sort != snapshot.bool_sort() {
        return Err(Verdict::Refused(Refusal::NotARootUniversalBlock));
    }
    if block.binders.is_empty() {
        return Err(Verdict::Refused(Refusal::NotARootUniversalBlock));
    }
    if block.arguments.len() != 1 {
        return Err(Verdict::Refused(Refusal::NotARootUniversalBlock));
    }
    match snapshot.config().logic {
        Logic::Bv | Logic::QfBv => {}
        _ => return Err(Verdict::Refused(Refusal::IllFormedFact)),
    }
    let binders = block.binders;
    if claim.vector.len() != binders.len() {
        return Err(Verdict::Refused(Refusal::WrongLength {
            expected: described(binders.len()),
            found: described(claim.vector.len()),
        }));
    }
    for (position, (&binder, value)) in binders.iter().zip(claim.vector.iter()).enumerate() {
        meter.charge(1)?;
        let position = described(position);
        let scalar = match snapshot.sort_descriptor(binder) {
            Some(SortDescriptor::Boolean) => matches!(value, Value::Bool(_)),
            Some(SortDescriptor::BitVector(width)) => match value {
                Value::Word(word) => word.width() == width.get(),
                Value::Bool(_) => false,
            },
            _ => false,
        };
        if !scalar {
            return Err(Verdict::Refused(Refusal::SortMismatch { position }));
        }
    }
    check_sampled_body(&view, &block, snapshot, meter)?;
    Ok(())
}

/// The nodes of the block's body, which must carry no nested quantifiers and no
/// source operator the ground query cannot hold. The values are closed by
/// construction, so no shape walk of them is needed.
fn check_sampled_body(
    view: &OriginalQueryView<'_>,
    block: &OriginalNodeView<'_>,
    snapshot: &QuerySnapshot,
    meter: &mut Meter<'_>,
) -> Result<(), Verdict> {
    fn memory(meter: &Meter<'_>) -> Verdict {
        Verdict::Stopped(meter.control.exhaust(ResourceKind::Memory).unwrap_err())
    }
    let mut stack = Vec::new();
    stack.try_reserve(1).map_err(|_| memory(meter))?;
    stack.push(block.arguments[0]);
    let mut visited = HashSet::new();
    visited.try_reserve(1).map_err(|_| memory(meter))?;
    while let Some(node_id) = stack.pop() {
        meter.charge(1)?;
        if visited.contains(&node_id) {
            continue;
        }
        visited.try_reserve(1).map_err(|_| memory(meter))?;
        visited.insert(node_id);
        let node = view
            .node(node_id)
            .map_err(|_| Verdict::Refused(Refusal::IllFormedFact))?;
        match snapshot.sort_descriptor(node.sort) {
            Some(SortDescriptor::Boolean | SortDescriptor::BitVector(_)) => {}
            _ => return Err(Verdict::Refused(Refusal::IllFormedFact)),
        }
        match node.kind {
            OriginalKind::Bound(index) => {
                let index = usize::try_from(index).unwrap_or(usize::MAX);
                if index >= block.binders.len() {
                    return Err(Verdict::Refused(Refusal::IllFormedFact));
                }
                if node.sort != block.binders[block.binders.len() - 1 - index] {
                    return Err(Verdict::Refused(Refusal::IllFormedFact));
                }
                if !node.arguments.is_empty() || !node.binders.is_empty() {
                    return Err(Verdict::Refused(Refusal::IllFormedFact));
                }
            }
            OriginalKind::Ground(operator) => {
                if !node.binders.is_empty() {
                    return Err(Verdict::Refused(Refusal::IllFormedFact));
                }
                if let Operator::Apply(declaration) = operator {
                    let signature = snapshot
                        .declaration(declaration)
                        .ok_or(Verdict::Refused(Refusal::IllFormedFact))?;
                    if !signature.arguments.is_empty()
                        || !node.arguments.is_empty()
                        || signature.result != node.sort
                    {
                        return Err(Verdict::Refused(Refusal::IllFormedFact));
                    }
                }
                stack
                    .try_reserve(node.arguments.len())
                    .map_err(|_| memory(meter))?;
                stack.extend(node.arguments.iter().copied());
            }
            OriginalKind::Forall | OriginalKind::Exists => {
                return Err(Verdict::Refused(Refusal::IllFormedFact));
            }
        }
    }
    Ok(())
}

fn original_view(snapshot: &QuerySnapshot) -> Result<OriginalQueryView<'_>, Verdict> {
    snapshot
        .original_view()
        .map_err(|_| Verdict::Refused(Refusal::OriginalsUnavailable))
}

/// The assertion and the block a claim names, when the block lies in that
/// assertion's captured source root.
fn authenticated_block<'v>(
    view: &OriginalQueryView<'v>,
    assertion_id: crate::session::AssertionId,
    location: &OriginalBinderLocation,
) -> Result<(OriginalAssertionView<'v>, OriginalNodeView<'v>), Verdict> {
    let assertion = view
        .assertion(assertion_id)
        .ok_or(Verdict::Refused(Refusal::UnknownAssertion))?;
    match assertion.source {
        Some(root) if root == location.root => {}
        Some(_) => return Err(Verdict::Refused(Refusal::UnknownAssertion)),
        None => return Err(Verdict::Refused(Refusal::NoSourceRoot)),
    }
    let block = view
        .binder(location)
        .map_err(|_| Verdict::Refused(Refusal::UnknownAssertion))?;
    Ok((assertion, block))
}

/// The node budget and the control, shared by every walk of one check.
struct Meter<'c> {
    budget: u64,
    spent: u64,
    next_poll: u64,
    control: &'c CheckControl,
}

impl<'c> Meter<'c> {
    fn new(budget: &InstanceBudget, control: &'c CheckControl) -> Self {
        Self {
            budget: budget.nodes,
            spent: 0,
            next_poll: 0,
            control,
        }
    }

    /// Charge `units` of work, polling the control first when a poll is due.
    fn charge(&mut self, units: usize) -> Result<(), Verdict> {
        if self.spent >= self.next_poll {
            self.control.poll().map_err(Verdict::Stopped)?;
            self.next_poll = self.spent.saturating_add(POLL_INTERVAL);
        }
        let units = u64::try_from(units).unwrap_or(u64::MAX);
        if self.budget.saturating_sub(self.spent) < units {
            return Err(Verdict::Incomplete {
                bound: InstanceBound::Nodes,
                operation: InstanceOperation::ReconstructBody,
            });
        }
        self.spent += units;
        Ok(())
    }
}

/// The depth under `binders` more binders, or `None` past the index width.
fn deeper(depth: u32, binders: usize) -> Option<u32> {
    depth.checked_add(u32::try_from(binders).ok()?)
}

/// A count as a refusal field, saturated at the field's width.
fn described(count: usize) -> u32 {
    u32::try_from(count).unwrap_or(u32::MAX)
}

/// Validate the substitution vector against the block: the right length, each
/// term closed (no free bound index), every node's sort the one its operator
/// is declared to return, and each term's sort its variable's sort.
fn validate_vector(
    snapshot: &QuerySnapshot,
    fresh: &FreshRegistry,
    block: &OriginalNodeView<'_>,
    vector: &[ClaimNode],
    meter: &mut Meter<'_>,
) -> Result<(), Verdict> {
    let k = block.binders.len();
    if vector.len() != k {
        return Err(Verdict::Refused(Refusal::WrongLength {
            expected: described(k),
            found: described(vector.len()),
        }));
    }
    for (position, term) in vector.iter().enumerate() {
        let expected = block.binders[k - 1 - position];
        let position = described(position);
        let sorted = match walk_vector_term(snapshot, fresh, term, meter)? {
            VectorTerm::Open => {
                return Err(Verdict::Refused(Refusal::OpenSubstitution { position }));
            }
            VectorTerm::Closed { sorted } => sorted,
        };
        match term {
            ClaimNode::Ground { sort, .. } | ClaimNode::Fresh { sort, .. }
                if sorted && *sort == expected => {}
            // A quantifier or a bare bound variable is not a closed term of the
            // block variable's sort.
            _ => return Err(Verdict::Refused(Refusal::SortMismatch { position })),
        }
    }
    Ok(())
}

/// What the walk of one vector term found.
enum VectorTerm {
    /// A bound index with no binder inside the term.
    Open,
    /// No free bound index; `sorted` when every label is the declared one.
    Closed { sorted: bool },
}

/// A step of the vector-term walk: visit a node, or leave a quantifier's
/// binders.
enum SortTask<'a> {
    Visit(&'a ClaimNode),
    Leave(usize),
}

/// Walk a vector term with an explicit work stack: whether it is closed and,
/// if so, whether each node's label is the sort its operator is declared to
/// return over its arguments' labels and each bound variable's label is its
/// binder's sort. Openness is reported over a wrong label found earlier.
fn walk_vector_term(
    snapshot: &QuerySnapshot,
    fresh: &FreshRegistry,
    term: &ClaimNode,
    meter: &mut Meter<'_>,
) -> Result<VectorTerm, Verdict> {
    let bool_sort = snapshot.bool_sort();
    let mut sorted = true;
    let mut binders_in_scope: Vec<Sort> = Vec::new();
    let mut stack = vec![SortTask::Visit(term)];
    while let Some(task) = stack.pop() {
        let node = match task {
            SortTask::Visit(node) => node,
            SortTask::Leave(count) => {
                binders_in_scope.truncate(binders_in_scope.len() - count);
                continue;
            }
        };
        meter.charge(1)?;
        match node {
            ClaimNode::Ground {
                operator,
                sort,
                arguments,
            } => {
                sorted &= declared_shape(snapshot, *operator, *sort, arguments);
                stack.extend(arguments.iter().map(SortTask::Visit));
            }
            ClaimNode::Fresh {
                symbol,
                sort,
                arguments,
            } => {
                sorted &= fresh.declared_shape(*symbol, *sort, arguments, bool_sort);
                stack.extend(arguments.iter().map(SortTask::Visit));
            }
            ClaimNode::Bound { index, sort } => {
                let binder = usize::try_from(*index)
                    .ok()
                    .and_then(|index| binders_in_scope.len().checked_sub(index)?.checked_sub(1));
                match binder {
                    Some(binder) => sorted &= binders_in_scope[binder] == *sort,
                    None => return Ok(VectorTerm::Open),
                }
            }
            ClaimNode::Forall { binders, body } | ClaimNode::Exists { binders, body } => {
                meter.charge(binders.len())?;
                sorted &= label(body, bool_sort) == bool_sort;
                binders_in_scope.extend_from_slice(binders);
                stack.push(SortTask::Leave(binders.len()));
                stack.push(SortTask::Visit(body));
            }
        }
    }
    Ok(VectorTerm::Closed { sorted })
}

/// The sort a node claims: its label, or Boolean for a quantifier.
fn label(node: &ClaimNode, bool_sort: Sort) -> Sort {
    match node {
        ClaimNode::Ground { sort, .. }
        | ClaimNode::Bound { sort, .. }
        | ClaimNode::Fresh { sort, .. } => *sort,
        ClaimNode::Forall { .. } | ClaimNode::Exists { .. } => bool_sort,
    }
}

/// Whether `sort` is what `operator` is declared to return in the query's
/// context over the arguments' labels: the shape rules the certificate checker
/// applies to a fresh term.
fn declared_shape(
    snapshot: &QuerySnapshot,
    operator: Operator,
    sort: Sort,
    arguments: &[ClaimNode],
) -> bool {
    let bool_sort = snapshot.bool_sort();
    let argument = |position: usize| label(&arguments[position], bool_sort);
    let all_bool = || {
        arguments
            .iter()
            .all(|argument| label(argument, bool_sort) == bool_sort)
    };
    match operator {
        Operator::BitVector(operation) => {
            snapshot
                .bit_vector_descriptor(operation)
                .is_some_and(|descriptor| {
                    descriptor.result == sort
                        && descriptor.arguments.len() == arguments.len()
                        && descriptor
                            .arguments
                            .iter()
                            .enumerate()
                            .all(|(position, expected)| *expected == argument(position))
                })
        }
        Operator::BoolConst(_) => arguments.is_empty() && sort == bool_sort,
        Operator::Apply(declaration) => snapshot.declaration(declaration).is_some_and(|view| {
            view.result == sort
                && view.arguments.len() == arguments.len()
                && view
                    .arguments
                    .iter()
                    .enumerate()
                    .all(|(position, declared)| *declared == argument(position))
        }),
        Operator::Equal => arguments.len() == 2 && argument(0) == argument(1) && sort == bool_sort,
        Operator::Distinct => {
            arguments.len() >= 2
                && (1..arguments.len()).all(|position| argument(position) == argument(0))
                && sort == bool_sort
        }
        Operator::Not => arguments.len() == 1 && all_bool() && sort == bool_sort,
        Operator::And | Operator::Or => arguments.len() >= 2 && all_bool() && sort == bool_sort,
        Operator::Implies | Operator::Xor => {
            arguments.len() == 2 && all_bool() && sort == bool_sort
        }
        Operator::Ite => {
            arguments.len() == 3
                && argument(0) == bool_sort
                && argument(1) == argument(2)
                && sort == argument(1)
        }
    }
}

/// A pending pair of the body walk: the original node, the claimed node, the
/// number of inner binders above it, the trail length of its parent, and the
/// argument position it adds to the trail (none for a quantifier's body, which
/// keeps the quantifier's place). It owns no heap memory.
type Frame<'a> = (OriginalNodeId, &'a ClaimNode, u32, usize, Option<u32>);

/// What a bound index naming a variable outside the walked term becomes in the
/// claim. With `i` the index less the inner binders above it:
enum Substitution<'a> {
    /// A universal instance: block variable `i` is vector entry `i`.
    Instance(&'a [ClaimNode]),
    /// A term beside a Skolemized block: an enclosing variable keeps its index.
    Kept { enclosing: usize },
    /// A Skolemized block's body: block variable `i` is witness `i` applied to
    /// its dependencies, and an enclosing variable's index drops by the
    /// block's size. `enclosing` lists the enclosing binders, outermost first.
    Witnesses {
        witnesses: &'a [Witness],
        enclosing: &'a [Sort],
    },
}

impl Substitution<'_> {
    /// Whether `claimed` reconstructs the original variable `index`, of sort
    /// `sort`, under `d` inner binders, where `index - d` is `outside`.
    fn matches(
        &self,
        index: u32,
        d: u32,
        sort: Sort,
        claimed: &ClaimNode,
        meter: &mut Meter<'_>,
    ) -> Result<bool, Verdict> {
        let outside =
            usize::try_from(index - d).map_err(|_| Verdict::Refused(Refusal::DepthOverflow))?;
        match self {
            Substitution::Instance(vector) => match vector.get(outside) {
                Some(entry) => compare_claim_nodes(entry, claimed, meter),
                None => Err(Verdict::Refused(Refusal::NotARootUniversalBlock)),
            },
            Substitution::Kept { enclosing } => {
                if outside >= *enclosing {
                    return Err(Verdict::Refused(Refusal::UnboundIndex));
                }
                Ok(
                    matches!(claimed, ClaimNode::Bound { index: claimed_index, sort: claimed_sort }
                    if *claimed_index == index && *claimed_sort == sort),
                )
            }
            Substitution::Witnesses {
                witnesses,
                enclosing,
            } => {
                if let Some(witness) = witnesses.get(outside) {
                    return witness_application(witness, d, sort, enclosing, claimed);
                }
                if outside - witnesses.len() >= enclosing.len() {
                    return Err(Verdict::Refused(Refusal::UnboundIndex));
                }
                let block = u32::try_from(witnesses.len())
                    .map_err(|_| Verdict::Refused(Refusal::DepthOverflow))?;
                Ok(
                    matches!(claimed, ClaimNode::Bound { index: claimed_index, sort: claimed_sort }
                    if *claimed_index == index - block && *claimed_sort == sort),
                )
            }
        }
    }
}

/// Whether `claimed` is `witness` applied to its dependencies, each the
/// enclosing variable it names, seen under `d` inner binders.
fn witness_application(
    witness: &Witness,
    d: u32,
    sort: Sort,
    enclosing: &[Sort],
    claimed: &ClaimNode,
) -> Result<bool, Verdict> {
    let ClaimNode::Fresh {
        symbol,
        sort: claimed_sort,
        arguments,
    } = claimed
    else {
        return Ok(false);
    };
    if *symbol != witness.symbol
        || *claimed_sort != sort
        || sort != witness.result
        || arguments.len() != witness.dependencies.len()
    {
        return Ok(false);
    }
    for (argument, &dependency) in arguments.iter().zip(witness.dependencies.iter()) {
        let index = d
            .checked_add(dependency)
            .ok_or(Verdict::Refused(Refusal::DepthOverflow))?;
        let binder = usize::try_from(dependency)
            .ok()
            .and_then(|dependency| enclosing.len().checked_sub(dependency)?.checked_sub(1))
            .ok_or(Verdict::Refused(Refusal::UnboundIndex))?;
        if !matches!(argument, ClaimNode::Bound { index: claimed_index, sort: argument_sort }
            if *claimed_index == index && *argument_sort == enclosing[binder])
        {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Walk the body with an explicit work stack, comparing the reconstruction
/// against `claimed`. `d` is the number of inner binders at the position; it
/// starts at zero (the block's binders are outside the body, so they do not
/// count as inner binders) and grows by each inner quantifier's binders. An
/// index at or above `d` names a variable outside the walked term and is
/// reconstructed by `substitution`.
///
/// The trail holds the argument positions from the body to the node in hand.
/// Frames are popped depth first, so when a frame is popped its parent's
/// positions are still the trail's first entries.
fn compare_body<'a>(
    view: &OriginalQueryView<'_>,
    body: OriginalNodeId,
    claimed: &'a ClaimNode,
    substitution: &Substitution<'_>,
    meter: &mut Meter<'_>,
) -> Result<(), Verdict> {
    let differs = |trail: &[u32]| {
        Verdict::Refused(Refusal::ConclusionDiffers {
            at: trail.to_vec().into_boxed_slice(),
        })
    };
    let mut trail: Vec<u32> = Vec::new();
    let mut stack: Vec<Frame<'a>> = Vec::with_capacity(4);
    stack.push((body, claimed, 0, 0, None));
    while let Some((node_id, claimed, d, parent, position)) = stack.pop() {
        trail.truncate(parent);
        trail.extend(position);
        meter.charge(1)?;
        let node = view.node(node_id).map_err(|_| differs(&trail))?;
        match node.kind {
            OriginalKind::Bound(index) => {
                if index < d {
                    match claimed {
                        ClaimNode::Bound {
                            index: claimed_index,
                            sort,
                        } if *claimed_index == index && *sort == node.sort => {}
                        _ => return Err(differs(&trail)),
                    }
                } else if !substitution.matches(index, d, node.sort, claimed, meter)? {
                    return Err(differs(&trail));
                }
            }
            OriginalKind::Ground(operator) => match claimed {
                ClaimNode::Ground {
                    operator: claimed_operator,
                    sort,
                    arguments,
                } => {
                    if operator != *claimed_operator
                        || node.sort != *sort
                        || node.arguments.len() != arguments.len()
                    {
                        return Err(differs(&trail));
                    }
                    let level = trail.len();
                    for (position, (node_argument, claimed_argument)) in
                        node.arguments.iter().zip(arguments.iter()).enumerate()
                    {
                        stack.push((
                            *node_argument,
                            claimed_argument,
                            d,
                            level,
                            Some(described(position)),
                        ));
                    }
                }
                _ => return Err(differs(&trail)),
            },
            OriginalKind::Forall | OriginalKind::Exists => {
                let body = match (node.kind, claimed) {
                    (OriginalKind::Forall, ClaimNode::Forall { binders, body })
                    | (OriginalKind::Exists, ClaimNode::Exists { binders, body }) => {
                        meter.charge(node.binders.len())?;
                        if node.binders != &binders[..] {
                            return Err(differs(&trail));
                        }
                        body
                    }
                    _ => return Err(differs(&trail)),
                };
                let inner = deeper(d, node.binders.len())
                    .ok_or(Verdict::Refused(Refusal::DepthOverflow))?;
                stack.push((node.arguments[0], body, inner, trail.len(), None));
            }
        }
    }
    Ok(())
}

/// Structural identity of two `ClaimNode` trees, walked with an explicit work
/// stack so the comparison does not recurse on term depth. Every pair visited
/// is charged.
fn compare_claim_nodes(
    left: &ClaimNode,
    right: &ClaimNode,
    meter: &mut Meter<'_>,
) -> Result<bool, Verdict> {
    let mut stack: Vec<(&ClaimNode, &ClaimNode)> = Vec::with_capacity(4);
    stack.push((left, right));
    while let Some((left, right)) = stack.pop() {
        meter.charge(1)?;
        match (left, right) {
            (
                ClaimNode::Ground {
                    operator: left_operator,
                    sort: left_sort,
                    arguments: left_arguments,
                },
                ClaimNode::Ground {
                    operator: right_operator,
                    sort: right_sort,
                    arguments: right_arguments,
                },
            ) => {
                if left_operator != right_operator
                    || left_sort != right_sort
                    || left_arguments.len() != right_arguments.len()
                {
                    return Ok(false);
                }
                stack.extend(left_arguments.iter().zip(right_arguments.iter()));
            }
            (
                ClaimNode::Fresh {
                    symbol: left_symbol,
                    sort: left_sort,
                    arguments: left_arguments,
                },
                ClaimNode::Fresh {
                    symbol: right_symbol,
                    sort: right_sort,
                    arguments: right_arguments,
                },
            ) => {
                if left_symbol != right_symbol
                    || left_sort != right_sort
                    || left_arguments.len() != right_arguments.len()
                {
                    return Ok(false);
                }
                stack.extend(left_arguments.iter().zip(right_arguments.iter()));
            }
            (
                ClaimNode::Bound {
                    index: left_index,
                    sort: left_sort,
                },
                ClaimNode::Bound {
                    index: right_index,
                    sort: right_sort,
                },
            ) => {
                if left_index != right_index || left_sort != right_sort {
                    return Ok(false);
                }
            }
            (
                ClaimNode::Forall {
                    binders: left_binders,
                    body: left_body,
                },
                ClaimNode::Forall {
                    binders: right_binders,
                    body: right_body,
                },
            )
            | (
                ClaimNode::Exists {
                    binders: left_binders,
                    body: left_body,
                },
                ClaimNode::Exists {
                    binders: right_binders,
                    body: right_body,
                },
            ) => {
                meter.charge(left_binders.len())?;
                if left_binders != right_binders {
                    return Ok(false);
                }
                stack.push((left_body, right_body));
            }
            _ => return Ok(false),
        }
    }
    Ok(true)
}

/// A fresh symbol of one certificate stream. Symbols are introduced in order
/// from zero, and an identity, once given, is never given to another
/// obligation, even after its scope is retired.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct FreshSymbol(pub u32);

/// The witness a Skolem step introduces for one variable of the block: a fresh
/// symbol of the variable's sort, applied to every enclosing universal
/// variable.
#[derive(Clone, Debug)]
pub struct Witness {
    pub symbol: FreshSymbol,
    /// The enclosing variables the witness is applied to, outermost first, as
    /// de Bruijn indices at the block (zero is the innermost enclosing
    /// variable).
    pub dependencies: Box<[u32]>,
    /// The witness's argument sorts, one per dependency.
    pub arguments: Box<[Sort]>,
    /// The witness's result sort.
    pub result: Sort,
}

/// A Skolem claim: which original assertion, which binder block in it, one
/// witness per variable of the block in de Bruijn index order, and the claimed
/// assertion with the block replaced by its body over the witnesses.
#[derive(Debug)]
pub struct SkolemClaim {
    pub assertion_id: crate::session::AssertionId,
    pub block: OriginalBinderLocation,
    pub witnesses: Box<[Witness]>,
    pub claimed: ClaimNode,
}

/// The obligation a fresh symbol witnesses: one variable of one block of an
/// original, or of the claim of one Skolem lemma.
#[derive(Clone, Debug, PartialEq, Eq)]
enum FreshSource {
    Block {
        assertion_id: crate::session::AssertionId,
        block: OriginalBinderLocation,
        variable: usize,
    },
    Lemma {
        fact: u32,
        variable: usize,
    },
}

#[derive(Debug)]
struct FreshEntry {
    source: FreshSource,
    arguments: Box<[Sort]>,
    result: Sort,
    scope: u32,
    live: bool,
}

/// The fresh symbols of one stream, indexed by identity. A retired entry stays,
/// so its identity cannot be introduced again.
#[derive(Debug, Default)]
pub struct FreshRegistry {
    entries: Vec<FreshEntry>,
}

impl FreshRegistry {
    fn entry(&self, symbol: FreshSymbol) -> Option<&FreshEntry> {
        usize::try_from(symbol.0)
            .ok()
            .and_then(|index| self.entries.get(index))
    }

    /// Whether `symbol` is live and declared to return `sort` over the
    /// arguments' labels.
    fn declared_shape(
        &self,
        symbol: FreshSymbol,
        sort: Sort,
        arguments: &[ClaimNode],
        bool_sort: Sort,
    ) -> bool {
        self.entry(symbol).is_some_and(|entry| {
            entry.live
                && entry.result == sort
                && entry.arguments.len() == arguments.len()
                && entry
                    .arguments
                    .iter()
                    .zip(arguments)
                    .all(|(declared, argument)| *declared == label(argument, bool_sort))
        })
    }
}

/// A rule family that later units own. The set is closed: there is no open
/// family and no trusted payload. A step of one of these families is refused,
/// whatever schema version it claims, until a checked rule for that family and
/// version exists.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LaterFamily {
    ConflictInstance,
    Enumerative,
    ModelFinite,
    Projection,
    Abstraction,
}

/// An accepted fact of the stream.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FactId(u32);

/// One step of a quantified certificate stream.
#[derive(Debug)]
pub enum QuantifiedStep {
    UniversalInstance(UniversalInstanceClaim),
    SkolemWitness(SkolemClaim),
    /// The stream is refuted by a live fact and a live fact that is exactly
    /// its negation.
    Contradiction {
        fact: FactId,
        negation: FactId,
    },
    /// A universal instance a trigger match scheduled, with its trigger
    /// evidence.
    PatternInstance(PatternInstanceClaim),
    /// An assertion of the query, admitted as a fact.
    Original(OriginalClaim),
    /// An assumption of the query's check, admitted as a fact.
    Assumption(OriginalClaim),
    /// The clause `not Q or F[ts]` for a closed universal claim `Q`.
    InstanceLemma(LemmaClaim),
    /// The clause `Q or not F[ks]` for a closed universal claim `Q` and new
    /// fresh constants `ks`.
    SkolemLemma(LemmaClaim),
    /// A step of a family with no checked rule here, whatever it claims.
    Later {
        family: LaterFamily,
        /// The version of the family's schema the step was produced for.
        version: u32,
        claimed: ClaimNode,
    },
}

/// An original premise: the root identity of an assertion or an assumption of
/// the stream's own capture (the capture and the index), and the claimed
/// formula, which must be exactly that root.
#[derive(Debug)]
pub struct OriginalClaim {
    pub root: OriginalRootId,
    pub claimed: ClaimNode,
}

/// Which kind of original a premise step names.
#[derive(Clone, Copy)]
enum Premise {
    Assertion,
    Assumption,
}

/// A pattern-instance claim: a universal instance, one of the block's declared
/// trigger groups, one ground match term per term of the group in the group's
/// order, and the earlier live equality facts a match may use.
///
/// The universal instance is checked by the same kernel as an unlabelled one;
/// that is its soundness. The trigger evidence is checked on top of it: the
/// group covers every variable of the block, and each pattern term,
/// instantiated by the vector, is its match up to the cited equalities.
#[derive(Debug)]
pub struct PatternInstanceClaim {
    pub instance: UniversalInstanceClaim,
    pub trigger: OriginalPatternId,
    pub matches: Box<[ClaimNode]>,
    pub equalities: Box<[FactId]>,
}

/// The result of a whole stream.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StreamOutcome {
    /// Every step was accepted and a contradiction was reached.
    Unsat,
    /// Every step was accepted, but no contradiction was reached.
    Open,
    /// A step was refused or stopped; nothing the stream derived counts.
    Rejected,
    /// The query's original syntax was retired, by a pop or a reset, before
    /// the stream finished; nothing the stream derived counts.
    Stale,
}

/// The UNSAT artifact of a quantified stream. Only
/// [`QuantifiedChecker::finalize`] builds one, and only for a stream whose
/// every step was accepted, that reached a contradiction, and whose query is
/// still live.
#[derive(Debug)]
pub struct QuantifiedRefutation {
    capture: QueryCaptureIdentity,
    facts: u32,
    bv: Option<Box<lemma::BvRefutation>>,
}

impl QuantifiedRefutation {
    pub(crate) fn has_bv_receipt(&self) -> bool {
        self.bv.is_some()
    }
    /// Whether the refutation is of exactly this captured query.
    pub(crate) fn refutes(&self, snapshot: &QuerySnapshot) -> bool {
        self.capture.same_capture(snapshot)
            && snapshot.original_view().is_ok()
            && self.bv.as_ref().is_none_or(|evidence| evidence.validates())
    }

    /// The number of facts the stream accepted.
    pub fn facts(&self) -> u32 {
        self.facts
    }
}

/// The formula of one accepted fact of a stream.
#[derive(Debug)]
enum FactFormula {
    /// The claimed tree of a checked step (universal instance, Skolem witness,
    /// pattern instance, original premise, lemma).
    Owned(ClaimNode),
    /// A sampled universal instance: the values are closed by construction, so
    /// no claimed tree carries them.
    Sampled(SampledInstanceClaim),
    /// A captured AUFBV assertion with each maximal universal abstracted by
    /// a private Boolean guarded by its all-zero instance.
    ZeroAssertion(OriginalFormulaRef),
}

#[derive(Debug)]
struct Fact {
    formula: FactFormula,
    scope: u32,
    live: bool,
}

/// A forward checker of one quantified certificate stream over one query's
/// original syntax. Facts are accepted only from checked steps; the first
/// step not accepted poisons the stream.
pub struct QuantifiedChecker<'s> {
    snapshot: &'s QuerySnapshot,
    fresh: FreshRegistry,
    facts: Vec<Fact>,
    scope: u32,
    poisoned: bool,
    refuted: bool,
    /// The captures of the ground queries this stream built.
    ground: Vec<QueryCaptureIdentity>,
    bv: Option<Box<lemma::BvRefutation>>,
}

impl<'s> QuantifiedChecker<'s> {
    pub fn new(snapshot: &'s QuerySnapshot) -> Self {
        Self {
            snapshot,
            fresh: FreshRegistry::default(),
            facts: Vec::new(),
            scope: 0,
            poisoned: false,
            refuted: false,
            ground: Vec::new(),
            bv: None,
        }
    }

    /// Open a scope: what later steps introduce is retired by its `pop`.
    pub fn push(&mut self) {
        self.scope += 1;
    }

    /// Close the innermost scope, retiring the facts and fresh symbols
    /// introduced in it.
    pub fn pop(&mut self) -> Result<(), Verdict> {
        if self.poisoned {
            return Err(Verdict::Refused(Refusal::Poisoned));
        }
        let Some(scope) = self.scope.checked_sub(1) else {
            return self.poison(Verdict::Refused(Refusal::ScopeUnderflow));
        };
        self.scope = scope;
        for fact in self.facts.iter_mut().filter(|fact| fact.scope > scope) {
            fact.live = false;
        }
        for entry in self
            .fresh
            .entries
            .iter_mut()
            .filter(|entry| entry.scope > scope)
        {
            entry.live = false;
        }
        Ok(())
    }

    /// Check one step; an accepted instance or Skolem step yields its fact.
    pub fn step(
        &mut self,
        step: QuantifiedStep,
        budget: &InstanceBudget,
        control: &CheckControl,
    ) -> Result<Option<FactId>, Verdict> {
        if self.poisoned {
            return Err(Verdict::Refused(Refusal::Poisoned));
        }
        let mut meter = Meter::new(budget, control);
        match step {
            QuantifiedStep::UniversalInstance(claim) => {
                match instance(self.snapshot, &self.fresh, &claim, &mut meter) {
                    Ok(()) => Ok(Some(self.accept(claim.claimed))),
                    Err(verdict) => self.poison(verdict),
                }
            }
            QuantifiedStep::SkolemWitness(claim) => {
                if self.snapshot.config().logic.is_bit_vector()
                    && claim
                        .witnesses
                        .iter()
                        .any(|witness| !witness.arguments.is_empty())
                {
                    return self.poison(Verdict::Refused(Refusal::IllFormedFact));
                }
                match skolemize(self.snapshot, &self.fresh, &claim, &mut meter) {
                    Ok(introduced) => {
                        for (variable, witness) in introduced {
                            self.fresh.entries.push(FreshEntry {
                                source: FreshSource::Block {
                                    assertion_id: claim.assertion_id,
                                    block: claim.block.clone(),
                                    variable,
                                },
                                arguments: witness.arguments.clone(),
                                result: witness.result,
                                scope: self.scope,
                                live: true,
                            });
                        }
                        Ok(Some(self.accept(claim.claimed)))
                    }
                    Err(verdict) => self.poison(verdict),
                }
            }
            QuantifiedStep::Original(claim) => self.admit(claim, Premise::Assertion, &mut meter),
            QuantifiedStep::Assumption(claim) => self.admit(claim, Premise::Assumption, &mut meter),
            QuantifiedStep::Contradiction { fact, negation } => {
                match self.contradiction(fact, negation, &mut meter) {
                    Ok(()) => {
                        self.refuted = true;
                        Ok(None)
                    }
                    Err(verdict) => self.poison(verdict),
                }
            }
            QuantifiedStep::PatternInstance(claim) => {
                match self.pattern_instance(&claim, &mut meter) {
                    Ok(()) => Ok(Some(self.accept(claim.instance.claimed))),
                    Err(verdict) => self.poison(verdict),
                }
            }
            QuantifiedStep::InstanceLemma(claim) => self.lemma(Lemma::Instance, claim, &mut meter),
            QuantifiedStep::SkolemLemma(claim) => self.lemma(Lemma::Skolem, claim, &mut meter),
            QuantifiedStep::Later { family, .. } => {
                self.poison(Verdict::Refused(Refusal::UnsupportedRule(family)))
            }
        }
    }

    /// The stream's result: a contradiction counts only when no step was
    /// refused and the query's original syntax is still live.
    pub fn finish(&self) -> StreamOutcome {
        if self.poisoned {
            StreamOutcome::Rejected
        } else if self.snapshot.original_view().is_err() {
            StreamOutcome::Stale
        } else if self.refuted {
            StreamOutcome::Unsat
        } else {
            StreamOutcome::Open
        }
    }

    /// End the stream: its UNSAT artifact when [`Self::finish`] is `Unsat`,
    /// and otherwise the outcome, with no artifact.
    pub fn finalize(self) -> Result<QuantifiedRefutation, StreamOutcome> {
        match self.finish() {
            StreamOutcome::Unsat => Ok(QuantifiedRefutation {
                capture: self.snapshot.capture_identity(),
                facts: described(self.facts.len()),
                bv: self.bv,
            }),
            outcome => Err(outcome),
        }
    }

    /// Check an original premise and accept its formula as a fact.
    fn admit(
        &mut self,
        claim: OriginalClaim,
        premise: Premise,
        meter: &mut Meter<'_>,
    ) -> Result<Option<FactId>, Verdict> {
        match original_premise(self.snapshot, &claim, premise, meter) {
            Ok(()) => Ok(Some(self.accept(claim.claimed))),
            Err(verdict) => self.poison(verdict),
        }
    }

    /// Check a sampled instance claim and accept it as a fact. A bad claim
    /// poisons the stream, as any other refused step does.
    pub(crate) fn admit_sampled_instance(
        &mut self,
        claim: SampledInstanceClaim,
        budget: &InstanceBudget,
        control: &CheckControl,
    ) -> Result<FactId, Verdict> {
        if self.poisoned {
            return Err(Verdict::Refused(Refusal::Poisoned));
        }
        let mut meter = Meter::new(budget, control);
        match sampled_instance(self.snapshot, &claim, &mut meter) {
            Ok(()) => match self.facts.try_reserve(1) {
                Ok(()) => Ok(self.accept_formula(FactFormula::Sampled(claim))),
                Err(_) => self.poison(Verdict::Stopped(
                    meter.control.exhaust(ResourceKind::Memory).unwrap_err(),
                )),
            },
            Err(verdict) => self.poison(verdict),
        }
    }

    fn poison<T>(&mut self, verdict: Verdict) -> Result<T, Verdict> {
        self.poisoned = true;
        Err(verdict)
    }

    fn accept(&mut self, formula: ClaimNode) -> FactId {
        self.accept_formula(FactFormula::Owned(formula))
    }

    fn accept_formula(&mut self, formula: FactFormula) -> FactId {
        let id = FactId(described(self.facts.len()));
        self.facts.push(Fact {
            formula,
            scope: self.scope,
            live: true,
        });
        id
    }

    /// The formula of a live fact; a sampled instance is answered honestly,
    /// without a claimed tree, for the callers that only see trees.
    fn live_fact(&self, id: FactId) -> Result<&ClaimNode, Verdict> {
        match self.live_formula(id)? {
            FactFormula::Owned(formula) => Ok(formula),
            FactFormula::Sampled(_) | FactFormula::ZeroAssertion(_) => {
                Err(Verdict::Refused(Refusal::IllFormedFact))
            }
        }
    }

    fn live_formula(&self, id: FactId) -> Result<&FactFormula, Verdict> {
        usize::try_from(id.0)
            .ok()
            .and_then(|index| self.facts.get(index))
            .filter(|fact| fact.live)
            .map(|fact| &fact.formula)
            .ok_or(Verdict::Refused(Refusal::UnknownFact))
    }

    /// Check a pattern instance: the trigger is a group of the block that
    /// covers every block variable, the cited facts are live equalities, the
    /// universal instance holds, and each pattern term matches.
    fn pattern_instance(
        &self,
        claim: &PatternInstanceClaim,
        meter: &mut Meter<'_>,
    ) -> Result<(), Verdict> {
        let view = original_view(self.snapshot)?;
        let instance_claim = &claim.instance;
        let (_, block) =
            authenticated_block(&view, instance_claim.assertion_id, &instance_claim.block)?;
        let terms = view
            .patterns(&instance_claim.block)
            .map_err(|_| Verdict::Refused(Refusal::UnknownTrigger))?
            .find(|group| group.id == claim.trigger)
            .ok_or(Verdict::Refused(Refusal::UnknownTrigger))?
            .terms;
        covers_block(&view, terms, block.binders.len(), meter)?;
        if claim.matches.len() != terms.len() {
            return Err(Verdict::Refused(Refusal::MatchCount {
                expected: described(terms.len()),
                found: described(claim.matches.len()),
            }));
        }
        let mut equalities = Vec::with_capacity(claim.equalities.len());
        for (position, &fact) in claim.equalities.iter().enumerate() {
            match self.live_fact(fact)? {
                ClaimNode::Ground {
                    operator: Operator::Equal,
                    arguments,
                    ..
                } if arguments.len() == 2 => equalities.push((&arguments[0], &arguments[1])),
                _ => {
                    return Err(Verdict::Refused(Refusal::NotAnEquality {
                        position: described(position),
                    }))
                }
            }
        }
        instance(self.snapshot, &self.fresh, instance_claim, meter)?;
        let substitution = Substitution::Instance(&instance_claim.vector);
        for (term, (&pattern, matched)) in terms.iter().zip(claim.matches.iter()).enumerate() {
            if !matches_pattern(&view, pattern, matched, &substitution, &equalities, meter)? {
                return Err(Verdict::Refused(Refusal::MatchDiffers {
                    term: described(term),
                }));
            }
        }
        Ok(())
    }

    fn contradiction(
        &self,
        fact: FactId,
        negation: FactId,
        meter: &mut Meter<'_>,
    ) -> Result<(), Verdict> {
        let formula = self.live_fact(fact)?;
        let negated = match self.live_fact(negation)? {
            ClaimNode::Ground {
                operator: Operator::Not,
                arguments,
                ..
            } if arguments.len() == 1 => &arguments[0],
            _ => return Err(Verdict::Refused(Refusal::NotComplementary)),
        };
        if compare_claim_nodes(formula, negated, meter)? {
            Ok(())
        } else {
            Err(Verdict::Refused(Refusal::NotComplementary))
        }
    }
}

/// Check a Skolem claim against the original syntax and the registry; returns
/// the witnesses that introduce new symbols, with their variable positions.
///
/// The path from the assertion's root to the block may cross negation,
/// conjunction, disjunction and implication, which give the block its
/// polarity, and universal context: a universal quantifier in positive
/// position or an existential in negative position, whose variables the
/// witnesses take as arguments. Any other connective has no polarity, and an
/// existential context must be Skolemized first; both are refused. The block
/// itself must be an existential in positive position or a universal in
/// negative position.
fn skolemize<'c>(
    snapshot: &QuerySnapshot,
    fresh: &FreshRegistry,
    claim: &'c SkolemClaim,
    meter: &mut Meter<'_>,
) -> Result<Vec<(usize, &'c Witness)>, Verdict> {
    let view = original_view(snapshot)?;
    let (assertion, block) = authenticated_block(&view, claim.assertion_id, &claim.block)?;
    let OriginalFormulaRef::Syntax(mut node_id) = assertion.root else {
        return Err(Verdict::Refused(Refusal::UnknownAssertion));
    };
    let mut claimed = &claim.claimed;
    let mut positive = true;
    let mut enclosing: Vec<Sort> = Vec::new();
    let mut prefix: Vec<u32> = Vec::new();
    for &position in claim.block.path.iter() {
        meter.charge(1)?;
        let node = view
            .node(node_id)
            .map_err(|_| Verdict::Refused(Refusal::UnknownAssertion))?;
        let step = usize::try_from(position)
            .ok()
            .filter(|step| *step < node.arguments.len());
        let Some(step) = step else {
            return Err(Verdict::Refused(Refusal::UnknownAssertion));
        };
        match node.kind {
            OriginalKind::Ground(operator) => {
                let ClaimNode::Ground {
                    operator: claimed_operator,
                    sort,
                    arguments,
                } = claimed
                else {
                    return Err(differs_at(&prefix, &[]));
                };
                if operator != *claimed_operator
                    || node.sort != *sort
                    || node.arguments.len() != arguments.len()
                {
                    return Err(differs_at(&prefix, &[]));
                }
                positive ^= match operator {
                    Operator::Not => true,
                    Operator::Implies => step == 0,
                    Operator::And | Operator::Or => false,
                    _ => return Err(Verdict::Refused(Refusal::NoPolarity)),
                };
                // The other arguments lie beside the block and are kept.
                for (other, (argument, claimed_argument)) in
                    node.arguments.iter().zip(arguments.iter()).enumerate()
                {
                    if other != step {
                        let kept = Substitution::Kept {
                            enclosing: enclosing.len(),
                        };
                        compare_body(&view, *argument, claimed_argument, &kept, meter).map_err(
                            |verdict| prefixed(verdict, &prefix, Some(described(other))),
                        )?;
                    }
                }
                claimed = &arguments[step];
            }
            OriginalKind::Forall | OriginalKind::Exists => {
                claimed = match (node.kind, claimed) {
                    (OriginalKind::Forall, ClaimNode::Forall { binders, body })
                    | (OriginalKind::Exists, ClaimNode::Exists { binders, body })
                        if node.binders == &binders[..] =>
                    {
                        body
                    }
                    _ => return Err(differs_at(&prefix, &[])),
                };
                if (node.kind == OriginalKind::Forall) != positive {
                    return Err(Verdict::Refused(Refusal::OuterExistential));
                }
                meter.charge(node.binders.len())?;
                enclosing.extend_from_slice(node.binders);
            }
            OriginalKind::Bound(_) => return Err(Verdict::Refused(Refusal::UnknownAssertion)),
        }
        prefix.push(position);
        node_id = node.arguments[step];
    }
    let directed = match block.kind {
        OriginalKind::Exists => positive,
        OriginalKind::Forall => !positive,
        _ => false,
    };
    if !directed || block.arguments.is_empty() {
        return Err(Verdict::Refused(Refusal::PolarityMismatch));
    }
    let introduced = check_witnesses(fresh, claim, &block, &enclosing)?;
    let witnesses = Substitution::Witnesses {
        witnesses: &claim.witnesses,
        enclosing: &enclosing,
    };
    compare_body(&view, block.arguments[0], claimed, &witnesses, meter)
        .map_err(|verdict| prefixed(verdict, &prefix, None))?;
    Ok(introduced)
}

/// Check each witness's signature, dependencies and identity: its result is
/// its variable's sort, it is applied to every enclosing variable, outermost
/// first, and its identity is either the next one, or one already given to
/// this very obligation and still live.
fn check_witnesses<'c>(
    fresh: &FreshRegistry,
    claim: &'c SkolemClaim,
    block: &OriginalNodeView<'_>,
    enclosing: &[Sort],
) -> Result<Vec<(usize, &'c Witness)>, Verdict> {
    let k = block.binders.len();
    if claim.witnesses.len() != k {
        return Err(Verdict::Refused(Refusal::WrongLength {
            expected: described(k),
            found: described(claim.witnesses.len()),
        }));
    }
    let mut introduced: Vec<(usize, &Witness)> = Vec::new();
    for (variable, witness) in claim.witnesses.iter().enumerate() {
        let position = described(variable);
        if witness.result != block.binders[k - 1 - variable] {
            return Err(Verdict::Refused(Refusal::SortMismatch { position }));
        }
        let dependencies_ok = witness.dependencies.len() == enclosing.len()
            && witness.arguments.len() == enclosing.len()
            && (0..enclosing.len()).all(|outermost_first| {
                let expected = enclosing.len() - 1 - outermost_first;
                usize::try_from(witness.dependencies[outermost_first]).ok() == Some(expected)
                    && witness.arguments[outermost_first] == enclosing[outermost_first]
            });
        if !dependencies_ok {
            return Err(Verdict::Refused(Refusal::WrongDependencies { position }));
        }
        let source = FreshSource::Block {
            assertion_id: claim.assertion_id,
            block: claim.block.clone(),
            variable,
        };
        let next = fresh.entries.len() + introduced.len();
        let Ok(symbol) = usize::try_from(witness.symbol.0) else {
            return Err(Verdict::Refused(Refusal::SymbolOutOfOrder { position }));
        };
        if symbol == next {
            introduced.push((variable, witness));
        } else if let Some(entry) = fresh.entries.get(symbol) {
            if !entry.live {
                return Err(Verdict::Refused(Refusal::SymbolRetired { position }));
            }
            if entry.source != source
                || entry.result != witness.result
                || entry.arguments != witness.arguments
            {
                return Err(Verdict::Refused(Refusal::SourceCollision { position }));
            }
        } else if symbol < next {
            // Introduced by an earlier witness of this same step.
            return Err(Verdict::Refused(Refusal::SourceCollision { position }));
        } else {
            return Err(Verdict::Refused(Refusal::SymbolOutOfOrder { position }));
        }
    }
    Ok(introduced)
}

/// Check that every variable of a block of `k` variables occurs in some term
/// of a trigger group. The terms lie under the block's binders, so a bound
/// index `i` under `d` inner binders names block variable `i - d`.
fn covers_block(
    view: &OriginalQueryView<'_>,
    terms: &[OriginalNodeId],
    k: usize,
    meter: &mut Meter<'_>,
) -> Result<(), Verdict> {
    let mut covered = vec![false; k];
    let mut stack: Vec<(OriginalNodeId, u32)> = terms.iter().map(|&term| (term, 0)).collect();
    while let Some((node_id, d)) = stack.pop() {
        meter.charge(1)?;
        let node = view
            .node(node_id)
            .map_err(|_| Verdict::Refused(Refusal::UnknownTrigger))?;
        match node.kind {
            OriginalKind::Bound(index) => {
                if let Some(variable) = index
                    .checked_sub(d)
                    .and_then(|outside| usize::try_from(outside).ok())
                    .and_then(|outside| covered.get_mut(outside))
                {
                    *variable = true;
                }
            }
            OriginalKind::Ground(_) => {
                stack.extend(node.arguments.iter().map(|&argument| (argument, d)));
            }
            OriginalKind::Forall | OriginalKind::Exists => {
                let inner = deeper(d, node.binders.len())
                    .ok_or(Verdict::Refused(Refusal::DepthOverflow))?;
                stack.extend(node.arguments.iter().map(|&argument| (argument, inner)));
            }
        }
    }
    match covered.iter().position(|variable| !variable) {
        Some(variable) => Err(Verdict::Refused(Refusal::UncoveredVariable {
            position: described(variable),
        })),
        None => Ok(()),
    }
}

/// Whether the pattern term, instantiated by `substitution`, is `matched`. The
/// walk descends through equal applications; at any pair it also accepts a
/// cited equality whose one side is the instantiated subterm and whose other
/// side is the matched subterm, in either orientation. A bound variable or a
/// quantifier is compared exactly.
fn matches_pattern(
    view: &OriginalQueryView<'_>,
    pattern: OriginalNodeId,
    matched: &ClaimNode,
    substitution: &Substitution<'_>,
    equalities: &[(&ClaimNode, &ClaimNode)],
    meter: &mut Meter<'_>,
) -> Result<bool, Verdict> {
    let mut stack = vec![(pattern, matched)];
    while let Some((node_id, matched)) = stack.pop() {
        meter.charge(1)?;
        if equated(view, node_id, matched, substitution, equalities, meter)? {
            continue;
        }
        let Ok(node) = view.node(node_id) else {
            return Ok(false);
        };
        match (node.kind, matched) {
            (
                OriginalKind::Ground(operator),
                ClaimNode::Ground {
                    operator: matched_operator,
                    sort,
                    arguments,
                },
            ) => {
                if operator != *matched_operator
                    || node.sort != *sort
                    || node.arguments.len() != arguments.len()
                {
                    return Ok(false);
                }
                stack.extend(node.arguments.iter().copied().zip(arguments.iter()));
            }
            (OriginalKind::Ground(_), _) => return Ok(false),
            _ => {
                if !reconstructs(view, node_id, matched, substitution, meter)? {
                    return Ok(false);
                }
            }
        }
    }
    Ok(true)
}

/// Whether a cited equality joins the instantiated original node and `matched`.
fn equated(
    view: &OriginalQueryView<'_>,
    node_id: OriginalNodeId,
    matched: &ClaimNode,
    substitution: &Substitution<'_>,
    equalities: &[(&ClaimNode, &ClaimNode)],
    meter: &mut Meter<'_>,
) -> Result<bool, Verdict> {
    for &(left, right) in equalities {
        for (side, other) in [(left, right), (right, left)] {
            if compare_claim_nodes(other, matched, meter)?
                && reconstructs(view, node_id, side, substitution, meter)?
            {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

/// Whether the original node, reconstructed under `substitution`, is exactly
/// `claimed`; a stop or an exhausted budget is passed on.
fn reconstructs(
    view: &OriginalQueryView<'_>,
    node_id: OriginalNodeId,
    claimed: &ClaimNode,
    substitution: &Substitution<'_>,
    meter: &mut Meter<'_>,
) -> Result<bool, Verdict> {
    match compare_body(view, node_id, claimed, substitution, meter) {
        Ok(()) => Ok(true),
        Err(Verdict::Refused(Refusal::ConclusionDiffers { .. })) => Ok(false),
        Err(verdict) => Err(verdict),
    }
}

/// Check that `claim` names a root of the query's own capture of the premise's
/// kind, and that the claimed formula is exactly that root.
fn original_premise(
    snapshot: &QuerySnapshot,
    claim: &OriginalClaim,
    premise: Premise,
    meter: &mut Meter<'_>,
) -> Result<(), Verdict> {
    let view = original_view(snapshot)?;
    let index = claim.root.index();
    let mut sources = view
        .assertions()
        .map(|assertion| (assertion.source, assertion.root, Premise::Assertion))
        .chain(
            view.assumptions()
                .map(|assumption| (assumption.source, assumption.root, Premise::Assumption)),
        );
    let Some((_, root, kind)) = sources.find(|(source, ..)| *source == Some(claim.root)) else {
        let owner = view
            .assertions()
            .find_map(|assertion| assertion.source)
            .map(|source| source.owner());
        return Err(Verdict::Refused(match owner {
            None => Refusal::NoSourceRoot,
            Some(owner) if owner != claim.root.owner() => Refusal::ForeignCapture,
            Some(_) => match premise {
                Premise::Assertion => Refusal::NoSuchAssertion { index },
                Premise::Assumption => Refusal::NoSuchAssumption { index },
            },
        }));
    };
    match (premise, kind) {
        (Premise::Assertion, Premise::Assertion) | (Premise::Assumption, Premise::Assumption) => {}
        (Premise::Assertion, Premise::Assumption) => {
            return Err(Verdict::Refused(Refusal::NoSuchAssertion { index }))
        }
        (Premise::Assumption, Premise::Assertion) => {
            return Err(Verdict::Refused(Refusal::NoSuchAssumption { index }))
        }
    }
    match root {
        OriginalFormulaRef::Syntax(node) => compare_body(
            &view,
            node,
            &claim.claimed,
            &Substitution::Kept { enclosing: 0 },
            meter,
        ),
        OriginalFormulaRef::Ground(term) => compare_ground(snapshot, term, &claim.claimed, meter),
    }
}

/// Walk a captured ground term with an explicit work stack, comparing it with
/// `claimed` by operator, sort and arguments; a difference is reported at its
/// argument positions, kept in one trail as in [`compare_body`].
fn compare_ground(
    snapshot: &QuerySnapshot,
    term: Term,
    claimed: &ClaimNode,
    meter: &mut Meter<'_>,
) -> Result<(), Verdict> {
    let differs = |trail: &[u32]| {
        Verdict::Refused(Refusal::ConclusionDiffers {
            at: trail.to_vec().into_boxed_slice(),
        })
    };
    let mut trail: Vec<u32> = Vec::new();
    let mut stack: Vec<(Term, &ClaimNode, usize, Option<u32>)> = vec![(term, claimed, 0, None)];
    while let Some((term, claimed, parent, position)) = stack.pop() {
        trail.truncate(parent);
        trail.extend(position);
        meter.charge(1)?;
        let node = snapshot.term(term).ok_or_else(|| differs(&trail))?;
        let ClaimNode::Ground {
            operator,
            sort,
            arguments,
        } = claimed
        else {
            return Err(differs(&trail));
        };
        if node.operator != *operator
            || node.sort != *sort
            || node.arguments.len() != arguments.len()
        {
            return Err(differs(&trail));
        }
        let level = trail.len();
        for (position, (&argument, claimed_argument)) in
            node.arguments.iter().zip(arguments.iter()).enumerate()
        {
            stack.push((argument, claimed_argument, level, Some(described(position))));
        }
    }
    Ok(())
}

fn differs_at(prefix: &[u32], rest: &[u32]) -> Verdict {
    let mut at = prefix.to_vec();
    at.extend_from_slice(rest);
    Verdict::Refused(Refusal::ConclusionDiffers {
        at: at.into_boxed_slice(),
    })
}

/// A refusal from a walk below `prefix` (and below argument `step`, when the
/// walk started at an argument), reported from the assertion's root.
fn prefixed(verdict: Verdict, prefix: &[u32], step: Option<u32>) -> Verdict {
    match verdict {
        Verdict::Refused(Refusal::ConclusionDiffers { at }) => {
            let mut whole = prefix.to_vec();
            whole.extend(step);
            whole.extend_from_slice(&at);
            Verdict::Refused(Refusal::ConclusionDiffers {
                at: whole.into_boxed_slice(),
            })
        }
        verdict => verdict,
    }
}

#[cfg(test)]
#[path = "quantified_skolem_tests.rs"]
mod skolem_tests;

#[cfg(test)]
#[path = "quantified_pattern_tests.rs"]
mod pattern_tests;

#[cfg(test)]
#[path = "quantified_premise_tests.rs"]
mod premise_tests;

#[cfg(test)]
#[path = "quantified_lemma_tests.rs"]
mod lemma_tests;

#[cfg(test)]
mod tests {
    use super::{deeper, Frame};

    #[test]
    fn depth_arithmetic_refuses_past_the_index_width() {
        assert_eq!(deeper(2, 3), Some(5));
        assert_eq!(deeper(u32::MAX - 1, 1), Some(u32::MAX));
        assert_eq!(deeper(u32::MAX, 1), None);
        assert_eq!(deeper(1, usize::try_from(u32::MAX).unwrap()), None);
        assert_eq!(deeper(0, usize::try_from(u32::MAX).unwrap() + 1), None);
    }

    #[test]
    fn a_pending_frame_owns_no_heap_memory() {
        // A frame that carried its own copy of the path would make the pending
        // frames hold memory in depth times nodes.
        assert!(!std::mem::needs_drop::<Frame<'static>>());
    }
}

#[cfg(test)]
#[path = "quantified_sampled_tests.rs"]
mod sampled_tests;
