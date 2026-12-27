//! Bounded list transition systems decided by a slot reduction to propositional logic.
//!
//! A script is admitted when its lists are moved between places by guarded steps that conserve
//! their elements, so that no place of any model holds more than the bound `N`, the element total
//! of the ground initial state (`shape`). The reduction gives each list `N` occupancy Booleans and
//! `N` cells, and each enumeration element the Booleans of its constructor index in binary
//! (`reduce`). Its UNSAT
//! stands only when the checking certificate accepted the reduced query's refutation and the
//! validator, re-deriving the shape and re-translating every original assertion, finds that query
//! to be exactly the reduction of the original (`bind`); its SAT stands only when the independent
//! evaluator finds every original assertion true on the decoded model (`lift`).

use std::rc::Rc;

use crate::certify::UnsatEvidenceLevel;
use crate::check_control::{CheckControl, StopReason};
#[cfg(not(feature = "certify"))]
use crate::engine::encode::solve_checked;
use crate::engine::encode::{EngineAnswer, EngineStats};
use crate::engine::hash::FxHashSet;
use crate::term::{Context, Declaration, Term, TermError};

use super::bridge;
use super::check::Receipt;
use super::encode::Accepted;
use super::Run;

mod bind;
mod lift;
mod reduce;
mod shape;
#[cfg(test)]
mod tests;

pub(crate) use shape::{admit, Admitted, Refusal};

type Stacks = [Vec<Declaration>; 3];
/// Each entry excludes reaching the goal in at most the recorded number of moves.
type TransferCut = crate::engine::hash::FxHashMap<Stacks, usize>;
const MAX_CUT_STATES: usize = 12_288;

pub(crate) enum TransferSearch {
    Open,
    Cut(TransferCut),
    /// Suggested heights for the intermediate records, in execution order.
    Plan(Vec<[usize; 3]>),
}

/// The bound and step count of a slot reduction, as the receipt of its UNSAT names them.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct SlotBound {
    pub(crate) bound: usize,
    pub(crate) steps: usize,
    /// The evidence the checking certificate accepted for the reduced query's refutation.
    pub(crate) level: UnsatEvidenceLevel,
}

/// What a datatype sort of the signature is in an admitted script.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum SortShape {
    /// Only nullary constructors.
    Enumeration,
    /// `cons(head: element, tail: list) | nil`, by constructor and field index.
    List {
        cons: usize,
        nil: usize,
        head: usize,
        tail: usize,
        element: usize,
    },
    /// One constructor whose fields are Booleans, enumerations and lists.
    Record,
}

/// The outcome of a slot run.
#[allow(
    clippy::large_enum_variant,
    reason = "One outcome per check is moved once into the driver."
)]
pub(crate) enum Slotted {
    /// The run decided the script, or was stopped; a SAT carries its evaluated model.
    Decided(Run, Option<Accepted>),
    /// The script goes to the datatype engine: refused, undecided, or a SAT the evaluator did not
    /// confirm. The input is returned unless a SAT consumed it.
    Fallback(Option<Box<bridge::Input>>, String),
}

/// The evidence a slot UNSAT's reduced query must carry: the certify build checks every learned
/// clause, the default build the theory lemmas, as the array reduction does.
#[cfg(feature = "certify")]
pub(crate) const SLOT_UNSAT_EVIDENCE: UnsatEvidenceLevel = UnsatEvidenceLevel::Full;
#[cfg(not(feature = "certify"))]
pub(crate) const SLOT_UNSAT_EVIDENCE: UnsatEvidenceLevel = UnsatEvidenceLevel::Lemma;

fn solve_reduced(
    snapshot: &crate::query::QuerySnapshot,
    control: &CheckControl,
    stats: &mut EngineStats,
) -> (
    EngineAnswer<crate::certify::TransientCertificateFailure>,
    Option<UnsatEvidenceLevel>,
) {
    #[cfg(feature = "certify")]
    return crate::engine::encode::solve_checked_full(snapshot, control, stats);
    #[cfg(not(feature = "certify"))]
    return solve_checked(snapshot, control, stats);
}

/// Decides an admitted script by its slot reduction; any other script falls back unchanged.
pub(crate) fn solve(source: bridge::Input, control: Rc<CheckControl>) -> Result<Slotted, String> {
    source.source.check(
        &source.context,
        &source.signature,
        &source.assertions,
        &control,
        usize::MAX,
    )?;
    let admitted = match admit(
        &source.context,
        &source.signature,
        &source.assertions,
        &control,
    ) {
        Ok(admitted) => admitted,
        Err(refused) => return refused.fallback(source),
    };
    let mut reduction = match reduce::reduce(&source, &admitted, &control) {
        Ok(reduction) => reduction,
        Err(refused) => return refused.fallback(source),
    };
    let mut stats = EngineStats::default();
    // The abstract plan ignores guards and side constraints. A failed
    // attempt cannot refute the original query. A model must still pass
    // both the reduced check and evaluation of every original assertion.
    let mut guided = None;
    if let Some(snapshot) = reduction.guided.take() {
        let probe = control.within_work(1 << 26);
        let (answer, _) = solve_reduced(&snapshot, &probe, &mut stats);
        if let Err(reason) = control.propagate_stop(&probe) {
            return Ok(Slotted::Decided(stopped(reason), None));
        }
        if let EngineAnswer::Sat(candidate) = answer {
            reduction.snapshot = snapshot;
            guided = Some((EngineAnswer::Sat(candidate), None));
        }
    }
    let (answer, evidence) =
        guided.unwrap_or_else(|| solve_reduced(&reduction.snapshot, &control, &mut stats));
    match answer {
        EngineAnswer::Unsat(artifacts) => {
            artifacts
                .validate_for(&reduction.snapshot)
                .map_err(|e| format!("slot artifacts: {e:?}"))?;
            let Some(level) = evidence.filter(|level| level.satisfies(SLOT_UNSAT_EVIDENCE)) else {
                return Ok(Slotted::Fallback(
                    Some(Box::new(source)),
                    "slot UNSAT without its checked terminal".into(),
                ));
            };
            if let Err(refused) = bind::check(
                &source,
                &admitted,
                &reduction.snapshot,
                reduction.cut.as_ref(),
                &control,
            ) {
                return refused.fallback(source);
            }
            Ok(Slotted::Decided(
                unsat(SlotBound {
                    bound: admitted.bound,
                    steps: admitted.steps,
                    level,
                }),
                None,
            ))
        }
        EngineAnswer::Sat(candidate) => {
            match lift::lift(source, &admitted, &reduction, candidate, &control) {
                Ok(lift::Lifted::Sat(accepted)) => Ok(Slotted::Decided(sat(), Some(accepted))),
                Ok(lift::Lifted::Unconfirmed(reason)) => Ok(Slotted::Fallback(None, reason)),
                Err(Refused::Stopped(reason)) => Ok(Slotted::Decided(stopped(reason), None)),
                Err(Refused::Internal(reason)) => Err(reason),
                Err(Refused::Shape(refusal)) => Ok(Slotted::Fallback(None, refusal.label())),
            }
        }
        EngineAnswer::Stopped(reason) => Ok(Slotted::Decided(stopped(reason), None)),
        EngineAnswer::Incomplete
        | EngineAnswer::CertificateFailure(_)
        | EngineAnswer::Rejected(_) => Ok(Slotted::Fallback(
            Some(Box::new(source)),
            "slot query undecided".into(),
        )),
    }
}

/// Why a script was not decided by its reduction.
pub(crate) enum Refused {
    /// The script is outside the admitted shape.
    Shape(Refusal),
    Stopped(StopReason),
    /// A defect of the reduction or its binding, which leaves the script to the datatype engine.
    Internal(String),
}

impl Refused {
    fn fallback(self, source: bridge::Input) -> Result<Slotted, String> {
        match self {
            Refused::Shape(refusal) => {
                Ok(Slotted::Fallback(Some(Box::new(source)), refusal.label()))
            }
            Refused::Internal(reason) => Ok(Slotted::Fallback(Some(Box::new(source)), reason)),
            Refused::Stopped(reason) => Ok(Slotted::Decided(stopped(reason), None)),
        }
    }
}

/// A slot value: a Boolean, an enumeration element, a list's occupancies and cells, or a
/// record's field values.
#[derive(Clone, Debug)]
pub(crate) enum Value {
    Bool(Term),
    /// The Booleans of an element's constructor index, least significant first.
    Element(Vec<Term>),
    List {
        occupied: Vec<Term>,
        cells: Vec<Vec<Term>>,
    },
    Record(Vec<Value>),
}

/// The Booleans that spell a constructor index of an enumeration with `constructors`
/// constructors: none for one constructor.
pub(super) fn code_width(constructors: usize) -> usize {
    (usize::BITS - constructors.saturating_sub(1).leading_zeros()) as usize
}

fn unsat(bound: SlotBound) -> Run {
    Run {
        status: "unsat",
        model_evaluated: false,
        checked_steps: 0,
        proof: Receipt {
            terminal: true,
            slots: Some(bound),
            ..Receipt::default()
        },
        reason: None,
        conflicts: 0,
    }
}

fn sat() -> Run {
    Run {
        status: "sat",
        model_evaluated: true,
        checked_steps: 0,
        proof: Receipt::default(),
        reason: None,
        conflicts: 0,
    }
}

fn stopped(reason: StopReason) -> Run {
    Run {
        status: "unknown",
        model_evaluated: false,
        checked_steps: 0,
        proof: Receipt::default(),
        reason: Some(format!("{reason:?}")),
        conflicts: 0,
    }
}

/// The nodes between two polls of a walk.
const POLL_INTERVAL: usize = 1 << 12;

/// The distinct subterms of `roots`, every argument before its parents.
pub(super) fn post_order(
    context: &Context,
    roots: &[Term],
    control: &CheckControl,
) -> Result<Vec<Term>, Refused> {
    let mut seen = FxHashSet::default();
    let mut order = Vec::new();
    let mut pending: Vec<(Term, bool)> = roots.iter().rev().map(|&root| (root, false)).collect();
    while let Some((term, expanded)) = pending.pop() {
        if expanded {
            order.push(term);
            continue;
        }
        if !seen.insert(term) {
            continue;
        }
        if seen.len().is_multiple_of(POLL_INTERVAL) {
            control.poll().map_err(Refused::Stopped)?;
        }
        pending.push((term, true));
        let view = context
            .term(term)
            .map_err(|_| Refused::Shape(Refusal::FOREIGN))?;
        let arguments: Vec<Term> = view.arguments().collect();
        pending.extend(
            arguments
                .into_iter()
                .rev()
                .map(|argument| (argument, false)),
        );
    }
    Ok(order)
}

/// The spelling of the reduction's symbols, shared by the reduction and the validator so that the
/// validator can match the solved query's declarations to its own.
pub(super) mod names {
    /// Bit `bit` of the element whose symbols `name` spells.
    pub(crate) fn bit(name: &str, bit: usize) -> String {
        format!("{name}_b{bit}")
    }

    /// One part of an original symbol's value: `field` of a record, slot `cell` of a list, its
    /// occupancy or its element.
    #[derive(Clone, Copy, Debug, Eq, PartialEq)]
    pub(crate) enum Part {
        Whole,
        Occupied(usize),
        Cell(usize),
    }

    fn part(part: Part) -> String {
        match part {
            Part::Whole => String::new(),
            Part::Occupied(slot) => format!("_o{slot}"),
            Part::Cell(slot) => format!("_c{slot}"),
        }
    }

    /// A part of the value of the original symbol `symbol` (its declaration index), or of its
    /// record field `field`.
    pub(crate) fn symbol(symbol: u32, field: Option<usize>, slot: Part) -> String {
        let field = field.map_or_else(String::new, |field| format!("_f{field}"));
        format!("slot_v{symbol}{field}{}", part(slot))
    }

    /// The value of the head selector on the empty list of list sort `sort`.
    pub(crate) fn empty_head(sort: usize) -> String {
        format!("slot_hd{sort}")
    }

    /// A part of the value of the tail selector on the empty list of list sort `sort`.
    pub(crate) fn empty_tail(sort: usize, slot: Part) -> String {
        format!("slot_tl{sort}{}", part(slot))
    }
}

/// The declaration index the reduction's names use for an original symbol.
pub(super) fn symbol_index(declaration: Declaration) -> u32 {
    declaration.identity_key().2
}

pub(super) fn term_error(error: TermError) -> String {
    format!("slot term: {error:?}")
}
