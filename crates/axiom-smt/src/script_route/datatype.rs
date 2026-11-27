//! The datatype family (QF_DT, QF_UFDT): the script is read by the datatype syntax and decided by
//! the datatype engine. The engine answers SAT only after the independent evaluator finds every
//! original assertion true on the model, and UNSAT only with its checked terminal contradiction.
//! A check that serves no named cores first tries the slot reduction of a bounded list transition
//! system, and gives the datatype engine the script it does not decide.
//!
//! A run that serves named cores keeps the forms it read. The first core of an UNSAT check is the
//! set of named assertions its checked refutation rests on. Deletion probes then solve the script
//! with the core less a run of names, each on a fresh checked solver capped in solver polls: an
//! UNSAT probe's own refutation is the next core, and a SAT or undecided probe keeps the names. The core
//! is released only when its own script, re-read from the forms the driver accepted, is again a
//! checked UNSAT; otherwise the full name list, which the check itself refuted, is released.

use std::cell::Cell;
use std::rc::Rc;
use std::time::Instant;

use super::{Decision, ScriptDriver};
use crate::certify::UnsatEvidenceLevel;
use crate::check_control::CheckControl;
use crate::engine::datatype::bridge::Script;
use crate::engine::datatype::check::Receipt;
use crate::engine::datatype::print::{self, Names};
use crate::engine::datatype::slots::{self, Slotted};
use crate::engine::datatype::{solve_script, solve_script_core, Accepted, CoreRun, Run};
use crate::query::CheckLimits;
use crate::reader::{Node, SExpr, SExprKind, Syntax, TokenKind};

/// The evidence the Session requires of an optimized certified UNSAT: checked theory lemmas.
pub(super) const REQUIRED_UNSAT_EVIDENCE: UnsatEvidenceLevel = UnsatEvidenceLevel::Lemma;

/// The SAT core's conflict-polling interval (`POLL_CONFLICTS` in engine/sat/mod.rs): a probe's
/// stop closure cannot read the solver's conflict counter, so its cap counts polls.
const PROBE_POLL_INTERVAL: u64 = 1_000;

/// A probe's cap as a multiple of the check's conflicts; a probe that reaches it keeps its names.
/// The checked engine keeps the proof of every clause it checks, so a probe's memory grows with its
/// conflicts, and the cap holds every probe near the check's own peak.
const PROBE_WORK_MULTIPLE: u64 = 2;

#[derive(Default)]
pub(super) struct Driver {
    script: Script,
    /// The last check's model and the spelling of its symbols, while that check stands.
    model: Option<(Accepted, Names)>,
    /// The driven forms in order, kept only when the run serves named cores.
    forms: Option<Vec<SExpr>>,
    /// The last check, when it answered UNSAT on a run that serves named cores.
    unsat: Option<Checked>,
}

/// An UNSAT check of a run that serves named cores.
struct Checked {
    /// The forms the check read.
    forms: usize,
    conflicts: u64,
    /// The named assertions, by ordinal, that its refutation rests on; `None` when it could not
    /// be followed back to them.
    first: Option<Vec<bool>>,
}

impl Driver {
    /// A driver that keeps the forms a named core is re-read from.
    pub(super) fn with_cores() -> Self {
        Self {
            forms: Some(Vec::new()),
            ..Self::default()
        }
    }
}

/// The model a SAT decision keeps, with the spelling of its symbols.
fn kept(
    decision: &Decision,
    accepted: Option<Accepted>,
    names: Names,
) -> Result<Option<(Accepted, Names)>, String> {
    if !matches!(decision, Decision::Sat) {
        return Ok(None);
    }
    Ok(Some((
        accepted.ok_or("SAT without its evaluated model")?,
        names,
    )))
}

impl ScriptDriver for Driver {
    fn serves_models(&self) -> bool {
        true
    }

    fn command(&mut self, form: Node<'_>, control: &CheckControl) -> Result<(), String> {
        self.model = None;
        self.script.command(form, control, usize::MAX)?;
        if let Some(forms) = &mut self.forms {
            forms.push(form.to_sexpr());
        }
        Ok(())
    }

    fn check(&mut self, control: Rc<CheckControl>) -> Result<Decision, String> {
        self.model = None;
        self.unsat = None;
        let mut input = self.script.input(&control, usize::MAX)?;
        let names = std::mem::take(&mut input.names);
        let Some(forms) = &self.forms else {
            let input = match slots::solve(input, control.clone())? {
                Slotted::Decided(run, accepted) => {
                    let decision = decision(&run)?;
                    self.model = kept(&decision, accepted, names)?;
                    return Ok(decision);
                }
                Slotted::Fallback(Some(input), _) => *input,
                Slotted::Fallback(None, _) => self.script.input(&control, usize::MAX)?,
            };
            let (run, accepted) = solve_script(input, control, usize::MAX)?;
            let decision = decision(&run)?;
            self.model = kept(&decision, accepted, names)?;
            return Ok(decision);
        };
        let stop = control.clone();
        let CoreRun {
            run,
            core,
            accepted,
        } = solve_script_core(input, control, usize::MAX, &mut || stop.poll().is_err())?;
        let decision = decision(&run)?;
        self.model = kept(&decision, accepted, names)?;
        if matches!(decision, Decision::Unsat) {
            let named = named_assertions(forms);
            let all = vec![true; named.len()];
            let (_, ordinals) = selected(forms, &named, &all);
            self.unsat = Some(Checked {
                forms: forms.len(),
                conflicts: run.conflicts,
                first: core.map(|core| members(&core, &ordinals, named.len())),
            });
        }
        Ok(decision)
    }

    fn has_model(&self) -> bool {
        self.model.is_some()
    }

    fn model(&self, control: &CheckControl) -> Result<String, String> {
        let (accepted, names) = self.model.as_ref().ok_or("no current sat model")?;
        print::model(&accepted.input, names, &accepted.model, control)
    }

    fn values(&self, terms: &[Node<'_>], control: &CheckControl) -> Result<Vec<String>, String> {
        let (accepted, names) = self.model.as_ref().ok_or("no current sat model")?;
        let (input, terms) = self.script.with_terms(terms, control, usize::MAX)?;
        print::values(
            &accepted.input,
            names,
            &accepted.model,
            &input.context,
            &input.signature,
            &terms,
            control,
        )
    }

    fn core(&mut self, limits: &CheckLimits) -> Option<Result<Vec<String>, String>> {
        let forms = self.forms.as_deref()?;
        let Some(checked) = &self.unsat else {
            return Some(Err("no current unsat check".into()));
        };
        if checked.forms != forms.len() {
            return Some(Err("the assertion stack changed since the check".into()));
        }
        let named = named_assertions(forms);
        let core = checked
            .first
            .as_ref()
            .and_then(|first| released(forms, &named, first.clone(), checked.conflicts, limits));
        let core = core.unwrap_or_else(|| vec![true; named.len()]);
        Some(Ok(named
            .into_iter()
            .zip(core)
            .filter_map(|((_, name), kept)| kept.then_some(name))
            .collect()))
    }
}

/// The decision of a run: the engine's SAT stands after its independent evaluation, and its UNSAT
/// only with the evidence the Session requires.
pub(super) fn decision(run: &Run) -> Result<Decision, String> {
    match run.status {
        "sat" => Ok(Decision::Sat),
        "unsat" if unsat_evidence(&run.proof).satisfies(REQUIRED_UNSAT_EVIDENCE) => {
            Ok(Decision::Unsat)
        }
        "unsat" => Err("UNSAT without its checked terminal contradiction".into()),
        "unknown" => Ok(Decision::Unknown),
        other => Err(format!("datatype engine status {other}")),
    }
}

/// The evidence of a datatype UNSAT: with the checked terminal contradiction, every learned clause
/// was checked by reverse unit propagation and every theory lemma against its witness, which is
/// full evidence; a slot reduction's terminal carries the level the checking certificate accepted
/// for its reduced query; without a terminal, none was checked to the end.
pub(super) fn unsat_evidence(receipt: &Receipt) -> UnsatEvidenceLevel {
    match (receipt.terminal, receipt.slots) {
        (true, None) => UnsatEvidenceLevel::Full,
        (true, Some(slots)) => slots.level,
        (false, _) => UnsatEvidenceLevel::Trusted,
    }
}

/// The text of an atom.
fn atom(expr: &SExpr) -> Option<(&str, TokenKind)> {
    match &expr.kind {
        SExprKind::Atom(token) => Some((&token.text, token.kind)),
        SExprKind::List(_) => None,
    }
}

/// Whether `form` is an `assert` command.
fn is_assert(form: &SExpr) -> bool {
    matches!(&form.kind, SExprKind::List(items)
        if items.first().and_then(atom).is_some_and(|(head, _)| head == "assert"))
}

/// The name `n` of `(assert (! t ... :named n ...))` as the script spelled it; `None` for any
/// other form.
fn assertion_name(form: &SExpr) -> Option<String> {
    let SExprKind::List(items) = &form.kind else {
        return None;
    };
    let [head, body] = items.as_slice() else {
        return None;
    };
    let SExprKind::List(annotated) = &body.kind else {
        return None;
    };
    if atom(head)?.0 != "assert" || atom(annotated.first()?)?.0 != "!" {
        return None;
    }
    annotated.get(2..)?.windows(2).find_map(|pair| {
        if atom(&pair[0])? != (":named", TokenKind::Keyword) {
            return None;
        }
        match atom(&pair[1])? {
            (name, TokenKind::SimpleSymbol) => Some(name.to_owned()),
            (name, TokenKind::QuotedSymbol) => Some(format!("|{name}|")),
            _ => None,
        }
    })
}

/// The form index and name of every named assertion, in source order.
pub(super) fn named_assertions(forms: &[SExpr]) -> Vec<(usize, String)> {
    forms
        .iter()
        .enumerate()
        .filter_map(|(index, form)| assertion_name(form).map(|name| (index, name)))
        .collect()
}

/// The forms of the script that keeps the named assertions marked in `kept` (by ordinal into
/// `named`) and every other form, with the ordinal of each of its assertions (`None` for an
/// unnamed one) in order.
fn selected<'a>(
    forms: &'a [SExpr],
    named: &[(usize, String)],
    kept: &[bool],
) -> (Vec<&'a SExpr>, Vec<Option<usize>>) {
    let mut ordinal = named.iter().map(|&(index, _)| index).enumerate().peekable();
    let mut script = Vec::with_capacity(forms.len());
    let mut assertions = Vec::new();
    for (index, form) in forms.iter().enumerate() {
        if let Some((ordinal, _)) = ordinal.next_if(|&(_, at)| at == index) {
            if kept[ordinal] {
                script.push(form);
                assertions.push(Some(ordinal));
            }
            continue;
        }
        if is_assert(form) {
            assertions.push(None);
        }
        script.push(form);
    }
    (script, assertions)
}

/// The named ordinals among the assertion indices `core`, marked out of `count`.
fn members(core: &[usize], ordinals: &[Option<usize>], count: usize) -> Vec<bool> {
    let mut kept = vec![false; count];
    for ordinal in core
        .iter()
        .filter_map(|&index| ordinals.get(index).copied().flatten())
    {
        kept[ordinal] = true;
    }
    kept
}

/// A fresh script of `forms` read as the CLI read them; `None` if the datatype syntax refuses one.
fn script_of(forms: &[&SExpr], control: &CheckControl) -> Option<Script> {
    let mut script = Script::default();
    for form in forms {
        let syntax = Syntax::from_tree(form);
        script.command(syntax.root(), control, usize::MAX).ok()?;
    }
    Some(script)
}

/// One probe's outcome: the named assertions its UNSAT's refutation rests on, or why it gave none.
enum Probe {
    Unsat(Vec<bool>),
    Sat,
    Undecided,
    Stopped,
}

/// Solves the script that keeps `kept` of the named assertions on a fresh checked solver, stopped
/// after `cap` solver polls.
fn probe(
    forms: &[SExpr],
    named: &[(usize, String)],
    kept: &[bool],
    control: &Rc<CheckControl>,
    cap: u64,
) -> Probe {
    if control.poll().is_err() {
        return Probe::Stopped;
    }
    let (script, ordinals) = selected(forms, named, kept);
    let Some(input) =
        script_of(&script, control).and_then(|script| script.input(control, usize::MAX).ok())
    else {
        return Probe::Undecided;
    };
    let polls_left = Cell::new(cap);
    let result = solve_script_core(input, control.clone(), usize::MAX, &mut || {
        control.poll().is_err() || {
            let left = polls_left.get();
            polls_left.set(left.saturating_sub(1));
            left <= 1
        }
    });
    if control.poll().is_err() {
        return Probe::Stopped;
    }
    let Ok(CoreRun { run, core, .. }) = result else {
        return Probe::Undecided;
    };
    match (decision(&run), core) {
        (Ok(Decision::Unsat), Some(core)) => Probe::Unsat(members(&core, &ordinals, named.len())),
        (Ok(Decision::Sat), _) => Probe::Sat,
        (Ok(Decision::Unsat | Decision::Unknown) | Err(_), _) => Probe::Undecided,
    }
}

/// The core shrunk from `first` within half of `limits`, when its own script then re-solves to a
/// checked UNSAT within the rest; `None` releases the full name list.
pub(super) fn released(
    forms: &[SExpr],
    named: &[(usize, String)],
    first: Vec<bool>,
    conflicts: u64,
    limits: &CheckLimits,
) -> Option<Vec<bool>> {
    #[allow(clippy::disallowed_methods, reason = "R B327")]
    let started = Instant::now();
    let pass = CheckLimits {
        timeout: limits.timeout.map(|budget| budget / 2),
        ..limits.clone()
    };
    let control = Rc::new(CheckControl::new(&pass));
    let mut kept = first;
    let cap = PROBE_WORK_MULTIPLE
        .saturating_mul(conflicts)
        .max(PROBE_POLL_INTERVAL)
        / PROBE_POLL_INTERVAL
        + 1;
    let pending: Vec<usize> = (0..named.len()).filter(|&ordinal| kept[ordinal]).collect();
    let mut chunk = (pending.len() / 2).max(1);
    let mut next = 0;
    while next < pending.len() {
        // A probe drops the next `chunk` names still kept; the chunk doubles after an UNSAT and
        // halves after any other answer, and a single name is decided alone.
        let mut names = Vec::with_capacity(chunk.min(pending.len() - next));
        let mut end = next;
        while end < pending.len() && names.len() < chunk {
            if kept[pending[end]] {
                names.push(pending[end]);
            }
            end += 1;
        }
        if names.is_empty() {
            break;
        }
        for &name in &names {
            kept[name] = false;
        }
        match probe(forms, named, &kept, &control, cap) {
            Probe::Unsat(core) => {
                kept = core;
                chunk = chunk.saturating_mul(2);
            }
            answer => {
                for &name in &names {
                    kept[name] = true;
                }
                if matches!(answer, Probe::Stopped) {
                    break;
                }
                if names.len() > 1 {
                    chunk = names.len() / 2;
                    continue;
                }
            }
        }
        next = end;
    }
    if kept.iter().all(|&kept| kept) {
        return None;
    }
    #[allow(clippy::disallowed_methods, reason = "R B329")]
    let rest = CheckLimits {
        timeout: limits
            .timeout
            .map(|budget| budget.saturating_sub(started.elapsed())),
        ..limits.clone()
    };
    let control = Rc::new(CheckControl::new(&rest));
    let (script, _) = selected(forms, named, &kept);
    let input = script_of(&script, &control)?
        .input(&control, usize::MAX)
        .ok()?;
    let (run, _) = solve_script(input, control, usize::MAX).ok()?;
    #[cfg(test)]
    let run = tests::self_check_fault(run);
    matches!(decision(&run), Ok(Decision::Unsat)).then_some(kept)
}

#[cfg(test)]
#[path = "datatype_tests.rs"]
mod tests;
