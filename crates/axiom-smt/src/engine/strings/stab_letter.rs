//! Exact bounded preimages of character-to-character replacement chains.
//! For the composed letter map h, a source containing n maps to t exactly when
//! every letter of t has a preimage and h(n) occurs in t. Source coordinates
//! remain shared throughout; no independent forward images are intersected.

use super::form::Form;
use super::script::Declaration;
use super::stab::{certified_only, idx_u32, Answer, BranchClosure, IncompleteReason, System};
use super::stab_lazy::{checked_membership_against, MembershipDecision};
use super::stab_letter_cert::{derive, inverse_memberships, LetterRewrite};
use crate::check_control::CheckControl;
use crate::engine::nfa::{NfaBudget, NfaBuilder, NfaError};
use crate::regular_language::{CodePoint, NfaSource, NfaStateId};

#[derive(Clone, Copy, Debug)]
pub(super) struct Step {
    pub(super) input: usize,
    pub(super) output: usize,
    pub(super) from: CodePoint,
    pub(super) to: CodePoint,
}

#[derive(Debug)]
pub(super) struct LetterSystem {
    pub(super) names: Vec<String>,
    /// The declarations as written, for the rewrite's checker.
    pub(super) declarations: Vec<Declaration>,
    pub(super) assertions: Vec<Form>,
    pub(super) source: usize,
    pub(super) chain: Vec<Step>,
    pub(super) target: Vec<CodePoint>,
    pub(super) needle: Vec<CodePoint>,
    pub(super) pins: Vec<(usize, Vec<CodePoint>)>,
    /// The original atoms the chain, the endpoint pin and the containment
    /// were read from.
    pub(super) rewrite: LetterRewrite,
}

struct Meter<'a> {
    builder: NfaBuilder,
    tick: NfaStateId,
    control: &'a CheckControl,
}

impl<'a> Meter<'a> {
    /// Uses the common work counter without materializing a Cartesian product.
    fn new(budget: NfaBudget, control: &'a CheckControl) -> Result<Self, NfaError> {
        control.poll().map_err(NfaError::Stopped)?;
        let mut builder = NfaBuilder::with_budget(budget, NfaSource::Mathematical);
        let tick = builder.add_state()?;
        Ok(Self {
            builder,
            tick,
            control,
        })
    }

    fn charge(&mut self) -> Result<(), NfaError> {
        self.control.poll().map_err(NfaError::Stopped)?;
        self.builder.set_start(self.tick)
    }
}

/// Composes substitutions in chain order, including substitutions of earlier images.
fn image(
    mut letter: CodePoint,
    system: &LetterSystem,
    meter: &mut Meter<'_>,
) -> Result<CodePoint, NfaError> {
    for step in &system.chain {
        meter.charge()?;
        if letter == step.from {
            letter = step.to;
        }
    }
    Ok(letter)
}

/// Searches bounded literal windows; the empty needle occurs at position zero.
fn occurrence(
    word: &[CodePoint],
    needle: &[CodePoint],
    meter: &mut Meter<'_>,
) -> Result<Option<usize>, NfaError> {
    meter.charge()?;
    if needle.len() > word.len() {
        return Ok(None);
    }
    for start in 0..=word.len() - needle.len() {
        meter.charge()?;
        let mut equal = true;
        for (a, b) in word[start..].iter().zip(needle) {
            meter.charge()?;
            if a != b {
                equal = false;
                break;
            }
        }
        if equal {
            return Ok(Some(start));
        }
    }
    Ok(None)
}

/// Selects one exact inverse word, reserving a contiguous window for the source needle.
/// Outside substitution keys the map is identity, so no other preimage letters exist.
fn inverse_word(
    system: &LetterSystem,
    meter: &mut Meter<'_>,
) -> Result<Option<Vec<CodePoint>>, NfaError> {
    let mut word = Vec::new();
    for &target in &system.target {
        let candidates = std::iter::once(target).chain(system.chain.iter().map(|s| s.from));
        let mut selected = None;
        for candidate in candidates {
            meter.charge()?;
            if image(candidate, system, meter)? == target {
                selected = Some(candidate);
                break;
            }
        }
        let Some(letter) = selected else {
            return Ok(None);
        };
        word.push(letter);
    }
    let mapped = system
        .needle
        .iter()
        .map(|&c| image(c, system, meter))
        .collect::<Result<Vec<_>, _>>()?;
    let Some(start) = occurrence(&system.target, &mapped, meter)? else {
        return Ok(None);
    };
    word[start..start + system.needle.len()].copy_from_slice(&system.needle);
    Ok(Some(word))
}

/// Independently evaluates the original ground string terms on a full assignment.
/// A replacement chain is walked down to its innermost operand, then its
/// replacements are applied from the inside out; nesting costs no stack.
fn term(
    form: &Form,
    system: &LetterSystem,
    words: &[Vec<CodePoint>],
    meter: &mut Meter<'_>,
) -> Result<Option<Vec<CodePoint>>, NfaError> {
    let mut replacements: Vec<(CodePoint, CodePoint)> = Vec::new();
    let mut current = form;
    let mut input = loop {
        meter.charge()?;
        if let Some(word) = current.str_chars() {
            break word.to_vec();
        }
        if let Some(name) = current.sym_text() {
            match system.names.iter().position(|n| n == name) {
                Some(v) => break words[v].clone(),
                None => return Ok(None),
            }
        }
        let Some(args) = current.args() else {
            return Ok(None);
        };
        if current.head() != Some("str.replace_all") || args.len() != 3 {
            return Ok(None);
        }
        let (Some(from), Some(to)) = (args[1].str_chars(), args[2].str_chars()) else {
            return Ok(None);
        };
        if from.len() != 1 || to.len() != 1 {
            return Ok(None);
        }
        replacements.push((from[0], to[0]));
        current = &args[0];
    };
    for &(from, to) in replacements.iter().rev() {
        for letter in &mut input {
            meter.charge()?;
            if *letter == from {
                *letter = to;
            }
        }
    }
    Ok(Some(input))
}

/// Checks every expanded original assertion; failure stays incomplete, never SAT or UNSAT.
fn recheck(
    system: &LetterSystem,
    words: &[Vec<CodePoint>],
    meter: &mut Meter<'_>,
) -> Result<bool, NfaError> {
    for atom in &system.assertions {
        meter.charge()?;
        let Some(args) = atom.args() else {
            return Ok(false);
        };
        if args.len() != 2 {
            return Ok(false);
        }
        let (Some(left), Some(right)) = (
            term(&args[0], system, words, meter)?,
            term(&args[1], system, words, meter)?,
        ) else {
            return Ok(false);
        };
        let ok = match atom.head() {
            Some("=") => left == right,
            Some("str.contains") => occurrence(&left, &right, meter)?.is_some(),
            _ => false,
        };
        if !ok {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Solves the guarded inverse language and reconstructs all declared values in chain order.
fn solve(
    system: &LetterSystem,
    budget: NfaBudget,
    control: &CheckControl,
) -> Result<Answer, NfaError> {
    let mut meter = Meter::new(budget, control)?;
    let Some(source) = inverse_word(system, &mut meter)? else {
        let steps: Vec<_> = system.chain.iter().map(|s| (s.from, s.to)).collect();
        let produced = inverse_memberships(
            idx_u32(system.source),
            &steps,
            &system.target,
            &system.needle,
        );
        return certify_empty(system, produced, budget, control);
    };
    let mut words = vec![Vec::new(); system.names.len()];
    words[system.source] = source;
    for step in &system.chain {
        let mut output = words[step.input].clone();
        for letter in &mut output {
            meter.charge()?;
            if *letter == step.from {
                *letter = step.to;
            }
        }
        words[step.output] = output;
    }
    for (variable, word) in &system.pins {
        words[*variable] = word.clone();
    }
    if !recheck(system, &words, &mut meter)? {
        return Ok(Answer::Incomplete(IncompleteReason::WitnessRecheck));
    }
    meter.charge()?;
    Ok(Answer::Sat {
        witness: words
            .into_iter()
            .enumerate()
            .map(|(v, w)| (idx_u32(v), w))
            .collect(),
    })
}

/// The empty inverse as an UNSAT: the producer's memberships give a word or a
/// closure, and a closure stands only when it refutes the memberships the
/// checker re-derives from the cited original atoms. A refused rewrite or
/// certificate is an Incomplete naming it; a producer word leaves the closure
/// without a certificate.
pub(super) fn certify_empty(
    system: &LetterSystem,
    produced: Vec<super::stab::Membership>,
    budget: NfaBudget,
    control: &CheckControl,
) -> Result<Answer, NfaError> {
    let closure = |membership_certificate| Answer::Unsat {
        dead_branches: 1,
        branch_tree: 1,
        membership_certificate,
        closures: vec![BranchClosure::EmptyVariable {
            variable: idx_u32(system.source),
        }],
    };
    let checking = match derive(&system.declarations, &system.assertions, &system.rewrite) {
        Ok(checking) => checking,
        Err(failure) => return Ok(Answer::Incomplete(IncompleteReason::LetterRewrite(failure))),
    };
    let produced = System {
        nvars: checking.nvars,
        equations: Vec::new(),
        memberships: produced,
    };
    match checked_membership_against(&produced, &checking, system.rewrite.source, budget, control)?
    {
        MembershipDecision::Empty(checked) => {
            Ok(closure(Some(checked.with_rewrite(system.rewrite.clone()))))
        }
        MembershipDecision::Word(_) => Ok(closure(None)),
        MembershipDecision::Refused(reason) => Ok(Answer::Incomplete(
            IncompleteReason::CertificateRecheck(reason),
        )),
    }
}

/// Keeps caller bounds and stops distinct from the named empty-inverse contradiction,
/// which is published through the kernel's certificate rule.
pub(super) fn decide(
    system: &LetterSystem,
    budget: NfaBudget,
    control: &CheckControl,
) -> Result<Answer, NfaError> {
    match solve(system, budget, control) {
        Err(NfaError::Stopped(_)) => Ok(Answer::Stopped),
        Err(NfaError::Incomplete { .. }) => Ok(Answer::Incomplete(IncompleteReason::Budget)),
        other => other.map(certified_only),
    }
}

#[cfg(test)]
#[path = "stab_letter_tests.rs"]
mod tests;

#[cfg(test)]
#[path = "stab_letter_term_tests.rs"]
mod term_tests;
