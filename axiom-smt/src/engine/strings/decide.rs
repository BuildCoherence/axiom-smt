//! The one decision entry of the string deciders. It tries the stabilization
//! kernel (word equations and memberships, or the letter-replacement class),
//! then the length kernel, and otherwise answers a reasoned unknown that
//! names why each decider declined. A SAT always carries the witness its
//! decider re-checked on the original assertions; a stabilization UNSAT is
//! published only through the kernel's certificate rule; a stop ends the
//! decision at once.

use std::rc::Rc;

use super::stab::{decide_system, Answer, BranchClosure, IncompleteReason, System, Witness};
use super::stab_cert::Checked;
use super::stab_letter::{self, LetterSystem};
use crate::check_control::CheckControl;
use crate::engine::nfa::{NfaBudget, NfaError};

/// The stabilization kernel's input: a word-equation system with
/// memberships, or a guarded letter-replacement chain.
#[derive(Clone, Copy, Debug)]
pub(crate) enum StabInput<'a> {
    Equations(&'a System),
    Letters(&'a LetterSystem),
}

/// The deciders' inputs for one problem. `None` means the problem lies
/// outside that decider's fragment.
#[derive(Clone, Copy, Debug)]
pub(crate) struct StringInputs<'a> {
    pub(crate) stab: Option<StabInput<'a>>,
    pub(crate) length: Option<&'a super::length::Script>,
}

/// The bounds of one decision, one per decider.
#[derive(Clone, Copy, Debug)]
pub(crate) struct StringBudgets {
    pub(crate) stab: NfaBudget,
    pub(crate) length: super::length::LengthBudgets,
}

/// A model, from the decider that found it, re-checked on the originals.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum StringModel {
    /// A word per original string variable.
    Stab(Witness),
    /// A word per string variable and an integer per integer variable.
    Length {
        words: Vec<Vec<crate::regular_language::CodePoint>>,
        integers: Vec<crate::exact::ExactInteger>,
    },
}

/// What an UNSAT rests on.
#[derive(Clone, Debug)]
pub(crate) enum StringUnsat {
    /// A stabilization closure covered by a checked certificate.
    Stab {
        closures: Vec<BranchClosure>,
        certificate: Checked,
    },
    /// A length basis whose check the entry accepted: today an empty
    /// language whose membership emptiness the stabilization checker
    /// accepts.
    Length(super::length::UnsatBasis),
}

/// Why the stabilization kernel gave no answer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum StabDeclined {
    /// The problem has no stabilization input.
    OutsideFragment,
    /// The kernel's typed incompleteness, the certificate rule included.
    Incomplete(IncompleteReason),
    /// The kernel answered UNSAT without a checked certificate, against its
    /// publication rule; the entry does not publish it.
    UncertifiedUnsat,
}

/// Why the length kernel gave no answer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum LengthDeclined {
    /// The problem has no length input.
    OutsideFragment,
    Incomplete(super::length::LengthIncomplete),
    Refused(super::length::LengthRefusal),
    /// The kernel answered UNSAT on a basis that carries no check, or whose
    /// check was not accepted; the entry does not publish it.
    UncheckedUnsat(super::length::UnsatBasis),
}

/// The decision for one problem.
#[derive(Clone, Debug)]
pub(crate) enum StringDecision {
    Sat(StringModel),
    Unsat(StringUnsat),
    /// No decider answered; each one's reason is named.
    Unknown {
        stab: StabDeclined,
        length: LengthDeclined,
    },
    /// The caller's control stopped the decision.
    Stopped,
}

/// Decides one problem: the stabilization kernel first, then the length
/// kernel. A malformed construction inside a kernel is an error, not an
/// answer.
pub(crate) fn decide_strings(
    inputs: &StringInputs<'_>,
    budgets: &StringBudgets,
    control: &Rc<CheckControl>,
) -> Result<StringDecision, NfaError> {
    decide_strings_with_policy(
        inputs,
        budgets,
        super::length::IntegerPolicy::LeastFill,
        control,
    )
}

pub(super) fn decide_strings_with_policy(
    inputs: &StringInputs<'_>,
    budgets: &StringBudgets,
    policy: super::length::IntegerPolicy,
    control: &Rc<CheckControl>,
) -> Result<StringDecision, NfaError> {
    let stab = match inputs.stab {
        None => StabDeclined::OutsideFragment,
        Some(input) => {
            let answer = match input {
                StabInput::Equations(system) => decide_system(system, budgets.stab, control)?,
                StabInput::Letters(system) => stab_letter::decide(system, budgets.stab, control)?,
            };
            match stab_outcome(answer) {
                Ok(decision) => return Ok(decision),
                Err(declined) => declined,
            }
        }
    };
    if control.poll().is_err() {
        return Ok(StringDecision::Stopped);
    }
    let length = decide_length(inputs, budgets, policy, control);
    Ok(match length {
        Ok(decision) => decision,
        Err(length) => StringDecision::Unknown { stab, length },
    })
}

/// The stabilization kernel's answer as the entry's decision, or why it
/// declined. An UNSAT without a checked certificate never becomes a
/// decision here, whatever produced it.
fn stab_outcome(answer: Answer) -> Result<StringDecision, StabDeclined> {
    match answer {
        Answer::Sat { witness } => Ok(StringDecision::Sat(StringModel::Stab(witness))),
        Answer::Unsat {
            closures,
            membership_certificate: Some(certificate),
            ..
        } => Ok(StringDecision::Unsat(StringUnsat::Stab {
            closures,
            certificate,
        })),
        Answer::Unsat {
            membership_certificate: None,
            ..
        } => Err(StabDeclined::UncertifiedUnsat),
        Answer::Incomplete(reason) => Err(StabDeclined::Incomplete(reason)),
        Answer::Stopped => Ok(StringDecision::Stopped),
    }
}

/// The length kernel's decision, or why it declined. A SAT is the
/// kernel's model, re-checked by the caller on the original assertions; an
/// UNSAT is published only on a checked basis.
fn decide_length(
    inputs: &StringInputs<'_>,
    budgets: &StringBudgets,
    policy: super::length::IntegerPolicy,
    control: &Rc<CheckControl>,
) -> Result<StringDecision, LengthDeclined> {
    use super::length::{solve_with_policy, LengthVerdict};
    let Some(script) = inputs.length else {
        return Err(LengthDeclined::OutsideFragment);
    };
    match solve_with_policy(script, &budgets.length, policy, control) {
        LengthVerdict::Sat { words, integers } => {
            Ok(StringDecision::Sat(StringModel::Length { words, integers }))
        }
        LengthVerdict::Unsat(basis) => checked_length_unsat(script, basis, budgets, control),
        LengthVerdict::Incomplete(_) if control.poll().is_err() => Ok(StringDecision::Stopped),
        LengthVerdict::Incomplete(reason) => Err(LengthDeclined::Incomplete(reason)),
        LengthVerdict::Refused(refusal) => Err(LengthDeclined::Refused(refusal)),
    }
}

/// A length UNSAT on its checked basis, or the basis declined. An empty
/// language stands when the stabilization checker accepts the variable's
/// membership emptiness; the integer and case-split bases carry no check, and
/// a constant-false assertion's folding is not checked, so each is declined.
fn checked_length_unsat(
    script: &super::length::Script,
    basis: super::length::UnsatBasis,
    budgets: &StringBudgets,
    control: &Rc<CheckControl>,
) -> Result<StringDecision, LengthDeclined> {
    use super::length::{checked_empty_language, UnsatBasis};
    let UnsatBasis::EmptyLanguage { var } = basis else {
        return Err(LengthDeclined::UncheckedUnsat(basis));
    };
    match checked_empty_language(script, var, budgets.stab, control) {
        Ok(true) => Ok(StringDecision::Unsat(StringUnsat::Length(basis))),
        Ok(false) => Err(LengthDeclined::UncheckedUnsat(basis)),
        Err(_) if control.poll().is_err() => Ok(StringDecision::Stopped),
        Err(_) => Err(LengthDeclined::UncheckedUnsat(basis)),
    }
}

#[cfg(test)]
#[path = "decide_tests.rs"]
mod tests;
