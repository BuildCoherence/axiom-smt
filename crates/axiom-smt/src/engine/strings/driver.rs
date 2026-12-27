//! The strings driver: a QF_S script's text in, its answer out, under the
//! caller's control. The script is lowered, read by the stabilization
//! readers, and decided by the decision entry. A SAT is published only
//! after the original assertions evaluate true exactly under its model; an
//! UNSAT only as the entry publishes it, with a checked certificate; a
//! script outside the readers is a reasoned unknown, never an error. A
//! script the stabilization readers refuse goes to the length kernel when it
//! states integers and the length reader reads it, and to the Boolean layer
//! otherwise.

use std::cell::{Cell, RefCell};
use std::rc::Rc;

use super::decide::{
    decide_strings, decide_strings_with_policy, LengthDeclined, StabDeclined, StabInput,
    StringBudgets, StringDecision, StringInputs, StringModel, StringUnsat,
};
use super::form::Form;
use super::length::lowered::{script_of, LengthScript, Slot};
use super::length::{IntegerPolicy, LengthBudgets};
use super::original::{check_values, ConstantValue, OriginalVerdict, ORIGINAL_WORK};
use super::script::{lower_commands, lower_script, read_forms, render, to_form, Declined, Lowered};
use super::stab_reader::{problem_of, Problem};
use crate::check_control::{CheckControl, StopReason};
use crate::engine::hash::FxHashMap;
use crate::engine::nfa::{NfaBudget, NfaError};
use crate::exact::ExactInteger;
use crate::reader::SExpr;
use crate::regular_language::CodePoint;

#[path = "balanced_prefix.rs"]
mod balanced_prefix;
#[path = "decimal_cover.rs"]
mod decimal_cover;
#[path = "morphism.rs"]
mod morphism;
#[path = "periodic.rs"]
mod periodic;
#[path = "driver_subset.rs"]
mod subset;

/// The stabilization kernel's automaton bound in the driver: unbounded, as
/// the library measurements ran it; the caller's control bounds time and
/// memory.
pub(crate) const STAB_BUDGET: NfaBudget = NfaBudget::unbounded();

/// The length kernel uses caller control and representable search dimensions,
/// with the evaluator's own work bound on the re-check.
pub(crate) const LENGTH_BUDGETS: LengthBudgets = LengthBudgets {
    automaton: STAB_BUDGET,
    branches: usize::MAX,
    witness_length: u64::MAX - 1,
    witness_work: u64::MAX,
    recheck: ORIGINAL_WORK,
    cases: u64::MAX,
};

/// The driver's answer for one script.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum ScriptAnswer {
    Sat,
    Unsat,
    /// No answer; the reason names why.
    Unknown(UnknownWhy),
    /// The caller's control stopped the check.
    Stopped(StopReason),
}

/// Why a script has no answer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum UnknownWhy {
    /// The lowering front or the readers do not read the script.
    Outside(String),
    /// Every decider declined.
    Declined {
        stab: StabDeclined,
        length: LengthDeclined,
    },
    /// A decider's model failed the check on the original assertions.
    Vetoed(String),
    /// The Boolean layer gave no answer; the reason names why.
    Boolean(String),
}

/// The script a route hands over one command at a time: each declaration,
/// definition or assertion as it is read, then a check of everything read
/// so far. A command the lowering front cannot decode makes every later
/// check a reasoned unknown.
#[derive(Debug, Default)]
pub(crate) struct StringScript {
    commands: Vec<Form>,
    unread: Option<String>,
}

impl StringScript {
    /// Takes one command; `source` is the text its spans point into.
    pub(crate) fn command(&mut self, expr: &SExpr, source: &str) {
        match to_form(expr, source) {
            Ok(form) => self.commands.push(form),
            Err(declined) => self.decline(declined),
        }
    }

    /// Takes one command as a reader read it from a source this script does
    /// not hold: the command is written back to text and read from there.
    pub(crate) fn command_read(&mut self, expr: &SExpr) {
        let source = render(expr);
        match read_forms(&source) {
            Ok(forms) => match &forms[..] {
                [form] => self.command(form, &source),
                _ => self.decline(Declined::Outside(
                    "a command that does not read back as one form".into(),
                )),
            },
            Err(declined) => self.decline(declined),
        }
    }

    /// Keeps the first reason a command was not taken.
    fn decline(&mut self, declined: Declined) {
        if self.unread.is_none() {
            self.unread = Some(match declined {
                Declined::Outside(reason) => reason,
                Declined::Stopped(reason) => format!("stopped: {reason:?}"),
            });
        }
    }

    /// Decides the commands taken so far.
    pub(crate) fn check(&self, control: &Rc<CheckControl>) -> Result<ScriptAnswer, NfaError> {
        if let Some(reason) = &self.unread {
            return Ok(ScriptAnswer::Unknown(UnknownWhy::Outside(reason.clone())));
        }
        match lower_commands(&self.commands, control) {
            Ok(lowered) => decide_lowered(&lowered, control),
            Err(Declined::Outside(reason)) => {
                Ok(ScriptAnswer::Unknown(UnknownWhy::Outside(reason)))
            }
            Err(Declined::Stopped(reason)) => Ok(ScriptAnswer::Stopped(reason)),
        }
    }
}

/// Decides one script text. A kernel construction error is an internal
/// error, never an answer.
pub(crate) fn decide_script(
    text: &str,
    control: &Rc<CheckControl>,
) -> Result<ScriptAnswer, NfaError> {
    match lower_script(text, control) {
        Ok(lowered) => decide_lowered(&lowered, control),
        Err(Declined::Outside(reason)) => Ok(ScriptAnswer::Unknown(UnknownWhy::Outside(reason))),
        Err(Declined::Stopped(reason)) => Ok(ScriptAnswer::Stopped(reason)),
    }
}

/// Decides one lowered script.
pub(crate) fn decide_lowered(
    lowered: &Lowered,
    control: &Rc<CheckControl>,
) -> Result<ScriptAnswer, NfaError> {
    let binding = match &lowered.originals {
        Some(originals) => originals.matches(lowered, control),
        None => Err(Declined::Outside(
            "strings input has no parsed assertions".into(),
        )),
    };
    match binding {
        Ok(()) => {}
        Err(Declined::Outside(reason)) => {
            return Ok(ScriptAnswer::Unknown(UnknownWhy::Vetoed(reason)))
        }
        Err(Declined::Stopped(reason)) => return Ok(ScriptAnswer::Stopped(reason)),
    }
    let prepared = if lowered.reglan.is_some() {
        super::reglan::verify(lowered, control).map(|()| None)
    } else {
        super::reglan::reduce(lowered, control)
    };
    let reduced = match prepared {
        Ok(reduced) => reduced,
        Err(Declined::Outside(reason)) => {
            return Ok(ScriptAnswer::Unknown(UnknownWhy::Outside(reason)))
        }
        Err(Declined::Stopped(reason)) => return Ok(ScriptAnswer::Stopped(reason)),
    };
    let lowered = reduced.as_ref().unwrap_or(lowered);
    #[allow(
        unused_mut,
        reason = "Only a planted-model build changes the candidate."
    )]
    if let Some(mut words) = super::regex_candidate::model(lowered, control) {
        #[cfg(any(test, feature = "test-panic-injection"))]
        plant(&mut words);
        let values: Vec<ConstantValue> = words.into_iter().map(ConstantValue::Word).collect();
        if publish_sat(lowered, &values, control) == ScriptAnswer::Sat {
            return Ok(ScriptAnswer::Sat);
        }
        if let Err(reason) = control.poll() {
            return Ok(ScriptAnswer::Stopped(reason));
        }
    }
    if let Some(recovery) = functional::propose(lowered, control) {
        return Ok(match recovery {
            Recovery::Sat => ScriptAnswer::Sat,
            Recovery::Stopped(reason) => ScriptAnswer::Stopped(reason),
        });
    }
    let search = LengthSearch::new(lowered, control);
    let mut answer = decide_once(lowered, control, &search)?;
    if matches!(answer, ScriptAnswer::Unknown(_)) {
        if let Some(recovery) = search.recover_deferred() {
            answer = match recovery {
                Recovery::Sat => ScriptAnswer::Sat,
                Recovery::Stopped(reason) => ScriptAnswer::Stopped(reason),
            };
        }
    }
    if matches!(answer, ScriptAnswer::Unknown(_)) {
        if let Some(recovery) = functional::recover(lowered, control) {
            answer = match recovery {
                Recovery::Sat => ScriptAnswer::Sat,
                Recovery::Stopped(reason) => ScriptAnswer::Stopped(reason),
            };
        }
    }
    if answer == ScriptAnswer::Unsat {
        match super::reglan::verify(lowered, control) {
            Ok(()) => {}
            Err(Declined::Outside(reason)) => {
                return Ok(ScriptAnswer::Unknown(UnknownWhy::Vetoed(reason)))
            }
            Err(Declined::Stopped(reason)) => return Ok(ScriptAnswer::Stopped(reason)),
        }
    }
    Ok(answer)
}

/// One alternative search may return only a checked SAT or a caller stop.
#[derive(Debug, PartialEq, Eq)]
pub(super) enum Recovery {
    Sat,
    Stopped(StopReason),
}

pub(super) struct LengthSearch<'a> {
    lowered: &'a Lowered,
    control: &'a Rc<CheckControl>,
    pub(super) policy: IntegerPolicy,
    used: Cell<bool>,
    deferred: RefCell<Option<super::boolean::Deferred>>,
}

impl<'a> LengthSearch<'a> {
    pub(super) fn new(lowered: &'a Lowered, control: &'a Rc<CheckControl>) -> Self {
        Self {
            lowered,
            control,
            policy: IntegerPolicy::LeastFill,
            used: Cell::new(false),
            deferred: RefCell::new(None),
        }
    }

    pub(super) fn recover(&self) -> Option<Recovery> {
        self.recover_with(|alternate| decide_once(self.lowered, self.control, alternate))
    }

    pub(super) fn defer(&self, candidate: super::boolean::Deferred) {
        *self.deferred.borrow_mut() = Some(candidate);
    }

    pub(super) fn diversity_variable(&self, strings: &[super::script::Declaration]) -> Option<u32> {
        if self
            .lowered
            .declarations
            .iter()
            .filter(|d| d.sort.sym_text() == Some("String"))
            .count()
            < 2
        {
            return None;
        }
        let names: FxHashMap<_, _> = strings
            .iter()
            .enumerate()
            .map(|(v, d)| (d.name.as_str(), v as u32))
            .collect();
        let mut pending: Vec<_> = self.lowered.assertions.iter().collect();
        while let Some(form) = pending.pop() {
            self.control.poll().ok()?;
            let unequal = if form.head() == Some("not") {
                form.args().and_then(|args| match args {
                    [eq] if eq.head() == Some("=") => eq.args(),
                    _ => None,
                })
            } else if form.head() == Some("distinct") {
                form.args()
            } else {
                None
            };
            if let Some([Form::Sym(a), Form::Sym(b)]) = unequal {
                if a != b && names.contains_key(b.as_str()) {
                    if let Some(&v) = names.get(a.as_str()) {
                        return Some(v);
                    }
                }
            }
            if let Form::List(parts) = form {
                pending.extend(parts);
            }
        }
        None
    }

    fn recover_deferred(&self) -> Option<Recovery> {
        let candidate = self.deferred.borrow_mut().take()?;
        candidate.recover(self.control, |values| {
            let mut named: FxHashMap<_, _> = values.into_iter().collect();
            let words = self
                .lowered
                .declarations
                .iter()
                .filter(|d| d.sort.sym_text() == Some("String"))
                .map(|d| match named.remove(&d.name) {
                    Some(ConstantValue::Word(word)) => word,
                    _ => Vec::new(),
                })
                .collect();
            let integers: Vec<_> = self
                .lowered
                .declarations
                .iter()
                .filter(|d| d.sort.sym_text() == Some("Int"))
                .map(|d| match named.remove(&d.name) {
                    Some(ConstantValue::Int(value)) => value,
                    _ => crate::exact::ExactInteger::from(0),
                })
                .collect();
            let booleans = self
                .lowered
                .declarations
                .iter()
                .enumerate()
                .filter(|(_, d)| d.sort.sym_text() == Some("Bool"))
                .map(|(position, d)| {
                    (
                        position,
                        matches!(named.remove(&d.name), Some(ConstantValue::Bool(true))),
                    )
                })
                .collect();
            super::boolean::publish(self.lowered, words, &integers, &booleans, self.control)
        })
    }

    fn recover_with(
        &self,
        run: impl FnOnce(&Self) -> Result<ScriptAnswer, NfaError>,
    ) -> Option<Recovery> {
        if self.policy != IntegerPolicy::LeastFill || self.used.replace(true) {
            return None;
        }
        let alternate = Self {
            lowered: self.lowered,
            control: self.control,
            policy: IntegerPolicy::FirstEligible,
            used: Cell::new(true),
            deferred: RefCell::new(None),
        };
        let result = run(&alternate);
        if let Err(reason) = self.control.poll() {
            return Some(Recovery::Stopped(reason));
        }
        match result {
            Ok(ScriptAnswer::Sat) => Some(Recovery::Sat),
            Ok(ScriptAnswer::Stopped(reason)) => Some(Recovery::Stopped(reason)),
            _ => None,
        }
    }
}

fn decide_once(
    lowered: &Lowered,
    control: &Rc<CheckControl>,
    search: &LengthSearch<'_>,
) -> Result<ScriptAnswer, NfaError> {
    if periodic::refute(lowered, control).is_some()
        || morphism::refute(lowered, control).is_some()
        || decimal_cover::refute(lowered, control).is_some()
        || subset::refute(lowered, control)
    {
        return Ok(ScriptAnswer::Unsat);
    }
    let problem = match problem_of(lowered) {
        Ok(problem) => problem,
        Err(reason) => {
            return match script_of(lowered) {
                Ok(length) if length.has_integers() => {
                    match decide_lengths(lowered, &length, search.policy, control)? {
                        ScriptAnswer::Unknown(why @ UnknownWhy::Declined { .. }) => {
                            super::boolean::decide(lowered, format!("{why:?}"), control, search)
                        }
                        decided => Ok(decided),
                    }
                }
                _ => super::boolean::decide(lowered, reason, control, search),
            }
        }
    };
    let decision = decide_problem(&problem, control)?;
    if matches!(
        decision,
        StringDecision::Unknown {
            stab: StabDeclined::Incomplete(super::stab::IncompleteReason::UncheckedClosure(
                super::stab::ClosureKind::PinMembership
            )),
            ..
        }
    ) {
        return super::boolean::decide(
            lowered,
            "a pinned membership without a checked clause".into(),
            control,
            search,
        );
    }
    if matches!(
        decision,
        StringDecision::Unknown {
            stab: StabDeclined::Incomplete(super::stab::IncompleteReason::NotChainFree),
            ..
        }
    ) {
        if balanced_prefix::refute(lowered, &problem, control).is_some() {
            return Ok(ScriptAnswer::Unsat);
        }
        if let Some(recovery) = super::boolean::conjunctive_candidate(lowered, control, search) {
            return Ok(match recovery {
                Recovery::Sat => ScriptAnswer::Sat,
                Recovery::Stopped(reason) => ScriptAnswer::Stopped(reason),
            });
        }
    }
    let binding = match &decision {
        StringDecision::Unsat(StringUnsat::Stab { certificate, .. }) => {
            super::binding::problem(lowered, &problem, control)
                .and_then(|()| super::binding::checked_rewrite(lowered, certificate, control))
        }
        StringDecision::Unsat(_) => Err("an unbound conjunctive refutation".into()),
        _ => Ok(()),
    };
    Ok(publish(
        lowered,
        decision,
        control,
        || binding,
        |model| {
            model_words(model, lowered.declarations.len())
                .into_iter()
                .map(ConstantValue::Word)
                .collect()
        },
    ))
}

/// Decides a script the length reader read by the length kernel alone.
fn decide_lengths(
    lowered: &Lowered,
    length: &LengthScript,
    policy: IntegerPolicy,
    control: &Rc<CheckControl>,
) -> Result<ScriptAnswer, NfaError> {
    let inputs = StringInputs {
        stab: None,
        length: Some(&length.script),
    };
    let budgets = StringBudgets {
        stab: STAB_BUDGET,
        length: LENGTH_BUDGETS,
    };
    let decision = decide_strings_with_policy(&inputs, &budgets, policy, control)?;
    if matches!(decision, StringDecision::Unsat(_)) {
        if let Some(answer) = subset_refutation(lowered, control)? {
            return Ok(answer);
        }
    }
    Ok(publish(
        lowered,
        decision,
        control,
        || Err(Declined::Outside("an unbound length refutation".into())),
        |model| model_values(model, &length.slots),
    ))
}

fn subset_refutation(
    lowered: &Lowered,
    control: &Rc<CheckControl>,
) -> Result<Option<ScriptAnswer>, NfaError> {
    let subset = match super::binding::conjunctive_subset(lowered, control) {
        Ok(subset) => subset,
        Err(Declined::Stopped(reason)) => return Ok(Some(ScriptAnswer::Stopped(reason))),
        Err(Declined::Outside(_)) => return Ok(None),
    };
    let Ok(problem) = problem_of(&subset) else {
        return Ok(None);
    };
    match super::binding::problem(&subset, &problem, control) {
        Ok(()) => {}
        Err(Declined::Stopped(reason)) => return Ok(Some(ScriptAnswer::Stopped(reason))),
        Err(Declined::Outside(_)) => return Ok(None),
    }
    match decide_problem(&problem, control)? {
        StringDecision::Unsat(StringUnsat::Stab { certificate, .. }) => Ok(
            match super::binding::checked_rewrite(&subset, &certificate, control) {
                Ok(()) => Some(ScriptAnswer::Unsat),
                Err(Declined::Stopped(reason)) => Some(ScriptAnswer::Stopped(reason)),
                Err(Declined::Outside(_)) => None,
            },
        ),
        StringDecision::Stopped => match control.poll() {
            Err(reason) => Ok(Some(ScriptAnswer::Stopped(reason))),
            Ok(()) => Ok(None),
        },
        _ => Ok(None),
    }
}

/// The answer for one decision: a SAT only when the original assertions
/// evaluate true under the model's values, one per declaration from
/// `values`.
fn publish(
    lowered: &Lowered,
    decision: StringDecision,
    control: &CheckControl,
    unsat_binding: impl FnOnce() -> Result<(), Declined>,
    values: impl FnOnce(&StringModel) -> Vec<ConstantValue>,
) -> ScriptAnswer {
    match decision {
        StringDecision::Sat(model) => {
            #[allow(unused_mut, reason = "Only a planted-model build changes the values.")]
            let mut values = values(&model);
            #[cfg(any(test, feature = "test-panic-injection"))]
            plant_values(&mut values);
            publish_sat(lowered, &values, control)
        }
        StringDecision::Unsat(_) => match unsat_binding() {
            Ok(()) => ScriptAnswer::Unsat,
            Err(Declined::Outside(reason)) => ScriptAnswer::Unknown(UnknownWhy::Vetoed(reason)),
            Err(Declined::Stopped(reason)) => ScriptAnswer::Stopped(reason),
        },
        StringDecision::Unknown { stab, length } => {
            ScriptAnswer::Unknown(UnknownWhy::Declined { stab, length })
        }
        StringDecision::Stopped => match control.poll() {
            Err(reason) => ScriptAnswer::Stopped(reason),
            Ok(()) => ScriptAnswer::Unknown(UnknownWhy::Outside("a decider stopped".into())),
        },
    }
}

/// The decision entry on one problem the readers read.
pub(super) fn decide_problem(
    problem: &Problem,
    control: &Rc<CheckControl>,
) -> Result<StringDecision, NfaError> {
    let stab = match problem {
        Problem::Equations(system) => StabInput::Equations(system),
        Problem::Letters(system) => StabInput::Letters(system),
    };
    let inputs = StringInputs {
        stab: Some(stab),
        length: None,
    };
    let budgets = StringBudgets {
        stab: STAB_BUDGET,
        length: LENGTH_BUDGETS,
    };
    decide_strings(&inputs, &budgets, control)
}

/// A SAT stands only when every original assertion evaluates true under
/// the model's words.
fn publish_sat(
    lowered: &Lowered,
    values: &[ConstantValue],
    control: &CheckControl,
) -> ScriptAnswer {
    match check_values(lowered, values, control, ORIGINAL_WORK) {
        OriginalVerdict::True => ScriptAnswer::Sat,
        OriginalVerdict::Vetoed(reason) => ScriptAnswer::Unknown(UnknownWhy::Vetoed(reason)),
        OriginalVerdict::Stopped(reason) => ScriptAnswer::Stopped(reason),
    }
}

/// One word per declaration from a model, in declaration order; a constant
/// the model does not name gets the empty word, which the original check
/// then judges.
pub(super) fn model_words(model: &StringModel, constants: usize) -> Vec<Vec<CodePoint>> {
    let mut words = vec![Vec::new(); constants];
    match model {
        StringModel::Stab(witness) => {
            for (variable, word) in witness {
                if let Some(slot) = usize::try_from(*variable)
                    .ok()
                    .and_then(|i| words.get_mut(i))
                {
                    slot.clone_from(word);
                }
            }
        }
        StringModel::Length { words: found, .. } => {
            for (slot, word) in words.iter_mut().zip(found) {
                slot.clone_from(word);
            }
        }
    }
    words
}

/// One value per declaration from a length model, by the declaration's
/// slot: its string variable's word or its integer variable's integer. A
/// slot the model does not fill gets the empty word or zero, which the
/// original check then judges.
fn model_values(model: &StringModel, slots: &[Slot]) -> Vec<ConstantValue> {
    let (words, integers) = match model {
        StringModel::Length { words, integers } => (words.as_slice(), integers.as_slice()),
        StringModel::Stab(_) => (&[][..], &[][..]),
    };
    slots
        .iter()
        .map(|slot| match *slot {
            Slot::String(i) => ConstantValue::Word(
                usize::try_from(i)
                    .ok()
                    .and_then(|i| words.get(i))
                    .cloned()
                    .unwrap_or_default(),
            ),
            Slot::Int(i) => ConstantValue::Int(
                usize::try_from(i)
                    .ok()
                    .and_then(|i| integers.get(i))
                    .cloned()
                    .unwrap_or_else(|| ExactInteger::from(0)),
            ),
        })
        .collect()
}

#[cfg(test)]
thread_local! {
    /// Set by a test of this thread to plant a false original.
    pub(super) static PLANTED: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Whether a false original is planted: in a test build by this thread's
/// switch, in the injection build by `AXIOM_SMT_TEST_STRING_MODEL`.
#[cfg(any(test, feature = "test-panic-injection"))]
fn planted() -> bool {
    #[cfg(test)]
    if PLANTED.with(std::cell::Cell::get) {
        return true;
    }
    #[cfg(feature = "test-panic-injection")]
    if std::env::var_os("AXIOM_SMT_TEST_STRING_MODEL").is_some() {
        return true;
    }
    false
}

/// When planted, appends a letter to the first String constant's word.
#[cfg(any(test, feature = "test-panic-injection"))]
fn plant_values(values: &mut [ConstantValue]) {
    if let Some(ConstantValue::Word(word)) = values
        .iter_mut()
        .find(|value| matches!(value, ConstantValue::Word(_)))
    {
        plant(std::slice::from_mut(word));
    }
}

/// When planted, appends a letter to the first constant's word before the
/// original check: a model false on the originals the deciders reported.
#[cfg(any(test, feature = "test-panic-injection"))]
pub(super) fn plant(words: &mut [Vec<CodePoint>]) {
    if planted() {
        if let (Some(first), Some(letter)) = (words.first_mut(), CodePoint::new(u32::from('z'))) {
            first.push(letter);
        }
    }
}

#[cfg(test)]
#[path = "driver_tests.rs"]
mod tests;

#[cfg(test)]
#[path = "driver_library.rs"]
mod library;

#[path = "driver_functional.rs"]
mod functional;
