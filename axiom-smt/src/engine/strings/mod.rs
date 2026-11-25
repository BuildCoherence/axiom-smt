//! The string membership kernel: for one variable and a set of regular
//! constraints, decide a witness word or an empty core. It builds automata with
//! the checked NFA library under a caller-supplied budget, and re-checks every
//! candidate witness against each constraint's own automaton before returning
//! it. The independent evaluator's membership is written elsewhere; this kernel
//! depends only on the library and not on it.

use crate::engine::nfa::{NfaBound, NfaInvalid, NfaOperation};
use crate::regular_language::CodePoint;
#[allow(
    unused_imports,
    reason = "Dormant kernel API, consumed by the strings theory's first consumer."
)]
pub use build::{decide, Builder};

mod build;

/// A regular expression over the SMT-LIB RegLan operators, as a tree. Words are
/// exact code-point sequences over the theory's alphabet.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum RegExpr {
    /// re.none: the empty language.
    None,
    /// re.all: every word.
    All,
    /// re.allchar: exactly one character, any code point.
    AllChar,
    /// str.to_re of a word: exactly that word.
    ToRe { word: Vec<CodePoint> },
    /// re.range lo hi: one code point in `lo..=hi`; reversed bounds are empty.
    Range { lo: CodePoint, hi: CodePoint },
    /// re.comp E: the complement of E.
    Comp(Box<RegExpr>),
    /// re.diff A B: words in A not in B.
    Diff { e0: Box<RegExpr>, e1: Box<RegExpr> },
    /// re.union A B.
    Union { e0: Box<RegExpr>, e1: Box<RegExpr> },
    /// re.inter A B.
    Inter { e0: Box<RegExpr>, e1: Box<RegExpr> },
    /// re.++ concatenation A B (the SMT-LIB concatenation operator).
    Concat { e0: Box<RegExpr>, e1: Box<RegExpr> },
    /// re.* E (Kleene star).
    Star(Box<RegExpr>),
    /// re.+ E (one or more).
    Plus(Box<RegExpr>),
    /// re.opt E (E or the empty word).
    Opt(Box<RegExpr>),
    /// (re.^ E n): E repeated exactly n times.
    Pow { exponent: u32, base: Box<RegExpr> },
    /// (re.loop E lo hi): E repeated lo..=hi times.
    Loop {
        lower: u32,
        upper: u32,
        base: Box<RegExpr>,
    },
}

/// One constraint on the single variable, carrying its index.
#[derive(Clone, Debug)]
pub struct Constraint {
    /// The constraint's index, as given by the caller.
    pub index: u32,
    /// The constraint's kind.
    pub kind: ConstraintKind,
}

/// The four constraint kinds.
#[derive(Clone, Debug)]
pub enum ConstraintKind {
    /// The variable is in the language of `expr`.
    In { expr: Box<RegExpr> },
    /// The variable is not in the language of `expr`.
    NotIn { expr: Box<RegExpr> },
    /// The variable equals the word.
    Equal { word: Vec<CodePoint> },
    /// The variable is not equal to the word.
    NotEqual { word: Vec<CodePoint> },
}

/// How small the returned empty core is. `Minimal` would mean no proper subset
/// is empty (not cheap to prove); `Reduced` means no single constraint can be
/// dropped and stay empty; `PartlyReduced` means the reduction stopped after
/// dropping at least one constraint; `Whole` means no constraint was dropped.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CoreQuality {
    /// No proper subset is empty (only claimed when actually verified).
    Minimal,
    /// No single constraint can be dropped and stay empty.
    Reduced,
    /// The reduction was stopped by a bound or a stop after at least one
    /// constraint was dropped: the core is an empty subset, and the
    /// constraints not yet tried are not reduced.
    PartlyReduced,
    /// The whole constraint set; no reduction was performed.
    Whole,
}

/// The verdict of the membership decision for one variable.
#[derive(Clone, Debug, PartialEq)]
pub enum Verdict {
    /// A word satisfying every constraint.
    Witness(Vec<CodePoint>),
    /// No word satisfies every constraint, with a core: a subset of the
    /// constraint indices that is already empty.
    Empty {
        core: Vec<u32>,
        quality: CoreQuality,
    },
    /// A budget bound stopped the build; `bound` and `operation` name it.
    Incomplete {
        bound: NfaBound,
        operation: NfaOperation,
    },
    /// The caller's control was stopped.
    Stopped,
}

/// The kernel's typed failures. A witness that fails its re-check, or a
/// structurally invalid library result, is never returned as a verdict.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum KernelError {
    /// A candidate witness failed its re-check against a constraint's own
    /// automaton.
    WitnessRecheck,
    /// The library refused a structurally malformed result; the reason is the
    /// library's own.
    Invalid(NfaInvalid),
}

mod length;
#[cfg(test)]
mod stop_fail_tests;

#[cfg(test)]
mod replay_reader;

#[cfg(test)]
mod replay_classify;

#[cfg(test)]
mod replay_term;

#[cfg(test)]
mod replay;

#[cfg(test)]
mod tests;

#[cfg(test)]
mod table_tests;

#[cfg(test)]
mod replay_smt;

#[cfg(test)]
mod replay_run;

#[cfg(test)]
mod replay_kept;

mod stab;

mod stab_graph;

mod stab_pre;

mod stab_product;

mod stab_reader;

mod stab_cert;
mod stab_cert_format;
mod stab_cert_step;
mod stab_cert_terms;
mod stab_lazy;
mod stab_prefix;
mod stab_rx;
mod stab_solve;
mod stab_validate;

#[cfg(test)]
mod stab_tests;

#[cfg(test)]
mod stab_harness;

#[cfg(test)]
mod stab_regression_tests;

mod stab_letter_reader;

mod boolean;
mod boolean_check;
mod decide;
mod driver;
#[cfg(test)]
pub(crate) use driver::UnknownWhy;
pub(crate) use driver::{ScriptAnswer, StringScript};
mod binding;
mod form;
mod original;
mod script;
mod source;

mod stab_letter;
mod stab_letter_cert;

#[cfg(test)]
mod stab_literal_tests;

mod reglan;
mod reglan_relation;

mod regex_candidate;
