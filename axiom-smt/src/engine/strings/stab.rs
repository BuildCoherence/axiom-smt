//! Dormant word-equation stabilization with caller bounds and original-witness validation.
//! Incompleteness and stops remain separate from branches closed by named contradictions.
use crate::check_control::CheckControl;
use crate::engine::nfa::{latched, NfaBudget, NfaError};
use crate::regular_language::CodePoint;

use super::RegExpr;

use crate::engine::strings::stab_graph::{inclusion_nodes, is_chain_free, topo_order};
use crate::engine::strings::stab_pre::{preprocess, resolve_witness};
use crate::engine::strings::stab_solve::{
    branch_search, build_independent_witness, recheck_witness,
};

/// Converts a variable or NFA state index to `u32`.
/// Both index spaces are checked against `u32` counts before conversion.
pub(crate) fn idx_u32(x: usize) -> u32 {
    u32::try_from(x).expect("a live index is below nvars, which is a u32")
}

/// A `u32` variable index as a `usize` array index: every `u32` fits a
/// `usize` on the supported targets (a 32-bit `usize` spans the whole `u32`
/// range, a 64-bit one more), so the conversion is lossless and never fails.
pub(crate) fn idx_usize(v: u32) -> usize {
    usize::try_from(v).expect("a u32 fits every supported usize")
}

/// A witness: a word for each original variable.
pub(crate) type Witness = Vec<(u32, Vec<CodePoint>)>;

/// One piece of a word-equation side: a string variable, or a literal word.
/// An empty literal is never present (it is dropped while the sides are
/// flattened).
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Piece {
    /// A string variable, by its compact index.
    Var(u32),
    /// A literal word.
    Lit(Vec<CodePoint>),
}

/// One word equation `lhs = rhs`, each side a concatenation of pieces. The
/// assert index is the file index of the assertion that produced it.
#[derive(Clone, Debug)]
pub(crate) struct Equation {
    pub(crate) idx: u32,
    pub(crate) lhs: Vec<Piece>,
    pub(crate) rhs: Vec<Piece>,
}

/// One membership on a single variable.
#[derive(Clone, Debug)]
pub(crate) struct Membership {
    pub(crate) idx: u32,
    pub(crate) var: u32,
    pub(crate) expr: RegExpr,
    pub(crate) positive: bool,
}

/// A system of word equations and memberships over `nvars` variables,
/// compact (indices `0..nvars` all live).
#[derive(Clone, Debug)]
pub(crate) struct System {
    pub(crate) nvars: u32,
    pub(crate) equations: Vec<Equation>,
    pub(crate) memberships: Vec<Membership>,
}

/// How the ORIGINAL index of a string variable resolves after the E0
/// preprocessing: to a pinned word, to another variable's word, or to a
/// live variable of the reduced system.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum VarResolve {
    /// The variable is pinned to this word.
    Pinned(Vec<CodePoint>),
    /// The variable's word is that of another original variable.
    AliasedTo(u32),
    /// The variable is live, by its compact index.
    Live(u32),
}

/// The E0 output: the reduced system, the resolution of every original
/// variable, the recorded steps, the pins (for reporting), and an UNSAT core
/// if a pin contradicted a membership.
pub(crate) struct Reduced {
    pub(crate) system: System,
    pub(crate) resolve: Vec<VarResolve>,
    pub(crate) steps: Vec<String>,
    pub(crate) pins: Vec<(u32, Vec<CodePoint>)>,
    pub(crate) unsat_core: Option<Vec<u32>>,
}

/// The typed incompleteness reasons.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum IncompleteReason {
    /// The inclusion graph has a cycle: the system is not chain-free.
    NotChainFree,
    /// A budget bound stopped a product, an intersection, or the branch
    /// search.
    Budget,
    WitnessRecheck,
    UnclosedBranch,
    CertificateRecheck(super::stab_cert::Failure),
    /// Every branch closed, but on a closure of this kind, which no checked
    /// certificate covers.
    UncheckedClosure(ClosureKind),
    /// The letter-chain rewrite of an empty inverse was refused.
    LetterRewrite(super::stab_letter_cert::LetterFailure),
}

/// The kind of a branch closure, without its record.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ClosureKind {
    PinMembership,
    EmptyVariable,
    EmptyProduct,
    EmptyNoodleVariable,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum BranchClosure {
    PinMembership {
        assertions: Vec<u32>,
    },
    EmptyVariable {
        variable: u32,
    },
    EmptyProduct {
        assertion: u32,
        direction: u8,
    },
    EmptyNoodleVariable {
        assertion: u32,
        direction: u8,
        noodle: usize,
        variable: u32,
    },
}

impl BranchClosure {
    pub(crate) fn kind(&self) -> ClosureKind {
        match self {
            Self::PinMembership { .. } => ClosureKind::PinMembership,
            Self::EmptyVariable { .. } => ClosureKind::EmptyVariable,
            Self::EmptyProduct { .. } => ClosureKind::EmptyProduct,
            Self::EmptyNoodleVariable { .. } => ClosureKind::EmptyNoodleVariable,
        }
    }
}

/// The decision for one word-equation system.
#[derive(Clone, Debug)]
pub(crate) enum Answer {
    /// Satisfiable: a word per ORIGINAL variable.
    Sat { witness: Vec<(u32, Vec<CodePoint>)> },
    /// Unsatisfiable: the branch tree had this many dead branches.
    Unsat {
        dead_branches: u64,
        branch_tree: u64,
        closures: Vec<BranchClosure>,
        membership_certificate: Option<super::stab_cert::Checked>,
    },
    /// Not answered: the reason names why.
    Incomplete(IncompleteReason),
    /// The caller's control was stopped.
    Stopped,
}

/// Maps a kernel error to its verdict: a stop is the stopped answer, latched
/// on the control when a builder met it; a budget bound is the budget
/// incomplete; a malformed build is a real error that propagates.
macro_rules! map_kernel {
    ($control:expr, $res:expr) => {
        match $res {
            Ok(value) => value,
            Err(error @ NfaError::Stopped(_)) => {
                let _ = latched(error, $control);
                return Ok(Answer::Stopped);
            }
            Err(NfaError::Incomplete { .. }) => {
                return Ok(Answer::Incomplete(IncompleteReason::Budget))
            }
            Err(other) => return Err(other),
        }
    };
}

/// The decision for one system: E0 preprocessing, then the chain-free
/// stabilization branch search. A budget or a non-chain-free system is an
/// Incomplete; a stop is a Stopped. Every SAT carries a witness re-checked
/// against the ORIGINAL system; an UNSAT without a checked certificate is an
/// Incomplete.
pub(crate) fn decide_system(
    orig: &System,
    budget: NfaBudget,
    control: &CheckControl,
) -> Result<Answer, NfaError> {
    decide_system_using(orig, budget, control, build_independent_witness)
}

/// The unpublished search behind [`decide_system`]: an UNSAT keeps every
/// closure record, certified or not.
pub(super) fn search_system(
    orig: &System,
    budget: NfaBudget,
    control: &CheckControl,
) -> Result<Answer, NfaError> {
    search_system_using(orig, budget, control, build_independent_witness)
}

pub(super) fn decide_system_using(
    orig: &System,
    budget: NfaBudget,
    control: &CheckControl,
    membership: impl FnOnce(&System, NfaBudget, &CheckControl) -> super::stab_solve::IndependentResult,
) -> Result<Answer, NfaError> {
    search_system_using(orig, budget, control, membership).map(certified_only)
}

/// Publishes a search result as the kernel's answer. An UNSAT stands only when
/// a checked certificate covers its closures: today a membership emptiness
/// with its finite-closure certificate. Any other UNSAT becomes an Incomplete
/// naming its first closure; the search result keeps every closure record.
pub(super) fn certified_only(answer: Answer) -> Answer {
    match answer {
        Answer::Unsat {
            membership_certificate: None,
            closures,
            ..
        } => Answer::Incomplete(unchecked(&closures)),
        other => other,
    }
}

/// The Incomplete an UNSAT without a checked certificate is published as:
/// its first closure's kind, or an unclosed branch when it records none.
fn unchecked(closures: &[BranchClosure]) -> IncompleteReason {
    closures
        .first()
        .map_or(IncompleteReason::UnclosedBranch, |closure| {
            IncompleteReason::UncheckedClosure(closure.kind())
        })
}

/// The search behind [`decide_system_using`], before publication: an UNSAT
/// carries every closure record, certified or not.
fn search_system_using(
    orig: &System,
    budget: NfaBudget,
    control: &CheckControl,
    membership: impl FnOnce(&System, NfaBudget, &CheckControl) -> super::stab_solve::IndependentResult,
) -> Result<Answer, NfaError> {
    map_kernel!(control, control.poll().map_err(NfaError::Stopped));
    let reduced = map_kernel!(control, preprocess(orig, budget, control));
    map_kernel!(control, control.poll().map_err(NfaError::Stopped));
    if let Some(assertions) = &reduced.unsat_core {
        return Ok(Answer::Unsat {
            dead_branches: 1,
            branch_tree: 1,
            membership_certificate: None,
            closures: vec![BranchClosure::PinMembership {
                assertions: assertions.clone(),
            }],
        });
    }
    let normalized = if !map_kernel!(control, is_chain_free(&reduced.system, control)) {
        let cancelled = map_kernel!(
            control,
            super::stab_prefix::cancel_prefixes(&reduced.system, budget, control)
        );
        Some(map_kernel!(
            control,
            preprocess(&cancelled, budget, control)
        ))
    } else {
        None
    };
    if let Some(assertions) = normalized.as_ref().and_then(|r| r.unsat_core.as_ref()) {
        return Ok(Answer::Unsat {
            dead_branches: 1,
            branch_tree: 1,
            membership_certificate: None,
            closures: vec![BranchClosure::PinMembership {
                assertions: assertions.clone(),
            }],
        });
    }
    let system = normalized.as_ref().map_or(&reduced.system, |r| &r.system);
    let has_var_eq = system.equations.iter().any(|e| {
        e.lhs
            .iter()
            .chain(e.rhs.iter())
            .any(|p| matches!(p, Piece::Var(_)))
    });

    let mut membership_certificate = None;
    let (witness, closures, tree) = if has_var_eq {
        // The chain-free test and the inclusion nodes in topological order.
        if !map_kernel!(control, is_chain_free(system, control)) {
            return Ok(Answer::Incomplete(IncompleteReason::NotChainFree));
        }
        let nodes = inclusion_nodes(system);
        let Some(order) = map_kernel!(control, topo_order(system, &nodes, control)) else {
            return Ok(Answer::Incomplete(IncompleteReason::NotChainFree));
        };
        map_kernel!(
            control,
            branch_search(system, &nodes, &order, budget, control)
        )
    } else {
        // Membership-only: the independent witness from the membership kernel.
        match map_kernel!(control, membership(system, budget, control)) {
            Ok(w) => (Some(w), Vec::new(), 0),
            Err(super::stab_solve::IndependentFailure::Empty(variable, checked)) => {
                membership_certificate = Some(checked);
                (None, vec![BranchClosure::EmptyVariable { variable }], 1)
            }
            Err(super::stab_solve::IndependentFailure::Certificate(reason)) => {
                return Ok(Answer::Incomplete(IncompleteReason::CertificateRecheck(
                    reason,
                )));
            }
        }
    };

    match witness {
        Some(w) => {
            let live = match normalized.as_ref() {
                Some(inner) => resolve_witness(inner, w),
                None => w,
            };
            let full = resolve_witness(&reduced, live);
            let ok = map_kernel!(control, recheck_witness(orig, &full, budget, control));
            map_kernel!(control, control.poll().map_err(NfaError::Stopped));
            if ok {
                Ok(Answer::Sat { witness: full })
            } else {
                Ok(Answer::Incomplete(IncompleteReason::WitnessRecheck))
            }
        }
        None if closures.is_empty() => Ok(Answer::Incomplete(IncompleteReason::UnclosedBranch)),
        None => Ok(Answer::Unsat {
            dead_branches: u64::try_from(closures.len()).expect("a closure count fits a u64"),
            branch_tree: tree,
            closures,
            membership_certificate,
        }),
    }
}

#[cfg(test)]
#[path = "stab_closure_tests.rs"]
mod closure_tests;
