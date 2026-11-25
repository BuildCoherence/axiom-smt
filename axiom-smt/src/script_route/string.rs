//! The strings route publishes only evaluated models and checked refutations.

use std::collections::HashSet;
use std::rc::Rc;
use std::time::{Duration, Instant};

use super::{named_core, Decision, ScriptDriver};
use crate::check_control::CheckControl;
use crate::engine::strings::{ScriptAnswer, StringScript};
use crate::query::CheckLimits;
use crate::reader::{Node, SExpr, SExprKind, TokenKind};

#[derive(Default)]
pub(super) struct Driver {
    script: StringScript,
    core: Option<CoreState>,
}

#[derive(Default)]
struct CoreState {
    forms: Vec<SExpr>,
    checked: Option<Checked>,
    refused: bool,
}

struct Checked {
    forms: usize,
    elapsed: Duration,
}

impl Driver {
    pub(super) fn with_cores(logic: &str) -> Option<Self> {
        (cfg!(feature = "certify") && matches!(logic, "QF_S" | "QF_SLIA" | "QF_SNIA")).then(|| {
            Self {
                core: Some(CoreState::default()),
                ..Self::default()
            }
        })
    }
}

fn atom(form: &SExpr, kind: TokenKind, text: &str) -> bool {
    matches!(&form.kind, SExprKind::Atom(token) if token.kind == kind && token.text == text)
}

fn named(form: &SExpr) -> Result<Option<(&SExpr, &SExpr, &SExpr)>, String> {
    let SExprKind::List(items) = &form.kind else {
        return Ok(None);
    };
    if !items
        .first()
        .is_some_and(|head| atom(head, TokenKind::Reserved, "assert"))
    {
        return Ok(None);
    }
    let [_, body] = items.as_slice() else {
        return Err("assert takes one term".into());
    };
    let SExprKind::List(annotation) = &body.kind else {
        return Ok(None);
    };
    if !annotation
        .first()
        .is_some_and(|head| atom(head, TokenKind::Reserved, "!"))
    {
        return Ok(None);
    }
    let [_, term, attribute, name] = annotation.as_slice() else {
        return Err("strings cores require one root :named attribute".into());
    };
    if !atom(attribute, TokenKind::Keyword, ":named")
        || !matches!(&name.kind, SExprKind::Atom(token)
            if matches!(token.kind, TokenKind::SimpleSymbol | TokenKind::QuotedSymbol))
    {
        return Err("strings cores require a root :named symbol".into());
    }
    Ok(Some((body, term, name)))
}

fn admitted(forms: &[SExpr], control: &CheckControl) -> Result<(), String> {
    let mut labels = HashSet::new();
    let mut wrappers = HashSet::new();
    let mut bindings = HashSet::new();
    for form in forms {
        control
            .poll()
            .map_err(|_| "string core admission stopped")?;
        if let Some((wrapper, _, name)) = named(form)? {
            let SExprKind::Atom(token) = &name.kind else {
                unreachable!()
            };
            if !labels.insert(token.text.as_str()) {
                return Err("duplicate string assertion name".into());
            }
            wrappers.insert(std::ptr::from_ref(wrapper));
            bindings.insert(std::ptr::from_ref(name));
        }
    }
    let mut pending: Vec<_> = forms.iter().collect();
    while let Some(form) = pending.pop() {
        control
            .poll()
            .map_err(|_| "string core admission stopped")?;
        match &form.kind {
            SExprKind::List(items) => {
                if items
                    .first()
                    .is_some_and(|head| atom(head, TokenKind::Reserved, "!"))
                    && !wrappers.contains(&std::ptr::from_ref(form))
                {
                    return Err("strings cores require annotations at assertion roots".into());
                }
                pending.extend(items);
            }
            SExprKind::Atom(token)
                if matches!(
                    token.kind,
                    TokenKind::SimpleSymbol | TokenKind::QuotedSymbol
                ) && labels.contains(token.text.as_str())
                    && !bindings.contains(&std::ptr::from_ref(form)) =>
            {
                return Err(
                    "string assertion names cannot be used as terms or declarations".into(),
                );
            }
            SExprKind::Atom(_) => {}
        }
    }
    Ok(())
}

fn peel(form: &SExpr) -> Result<SExpr, String> {
    let Some((_, term, _)) = named(form)? else {
        return Ok(form.clone());
    };
    let mut result = form.clone();
    let SExprKind::List(items) = &mut result.kind else {
        unreachable!()
    };
    items[1] = term.clone();
    round_trip(form, &result)?;
    Ok(result)
}

fn same_form(left: &SExpr, right: &SExpr) -> bool {
    let mut pending = vec![(left, right)];
    while let Some((left, right)) = pending.pop() {
        match (&left.kind, &right.kind) {
            (SExprKind::Atom(left), SExprKind::Atom(right))
                if left.kind == right.kind && left.text == right.text => {}
            (SExprKind::List(left), SExprKind::List(right)) if left.len() == right.len() => {
                pending.extend(left.iter().zip(right));
            }
            _ => return false,
        }
    }
    true
}

fn round_trip(original: &SExpr, peeled: &SExpr) -> Result<(), String> {
    let Some((wrapper, _, _)) = named(original)? else {
        return if same_form(original, peeled) {
            Ok(())
        } else {
            Err("string core peel changed a command".into())
        };
    };
    let SExprKind::List(peeled_items) = &peeled.kind else {
        return Err("string core peel lost an assertion".into());
    };
    let [head, body] = peeled_items.as_slice() else {
        return Err("string core peel changed assertion arity".into());
    };
    let mut wrapped = wrapper.clone();
    let SExprKind::List(items) = &mut wrapped.kind else {
        unreachable!()
    };
    items[1] = body.clone();
    let mut restored = original.clone();
    restored.kind = SExprKind::List(vec![head.clone(), wrapped]);
    if same_form(original, &restored) {
        Ok(())
    } else {
        Err("string core peel did not round-trip".into())
    }
}

impl ScriptDriver for Driver {
    fn invalidate_refutation(&mut self) {
        if let Some(core) = &mut self.core {
            core.checked = None;
        }
    }

    fn command(&mut self, form: Node<'_>, control: &CheckControl) -> Result<(), String> {
        self.invalidate_refutation();
        let form = form.to_sexpr();
        let Some(core) = &mut self.core else {
            self.script.command_read(&form);
            return Ok(());
        };
        core.forms.push(form);
        if let Err(error) = admitted(&core.forms, control) {
            core.refused = true;
            return Err(error);
        }
        self.script
            .command_read(&peel(core.forms.last().expect("the command was retained"))?);
        Ok(())
    }

    fn push(&mut self, _: Option<usize>) -> Option<Result<(), String>> {
        self.invalidate_refutation();
        None
    }

    fn pop(&mut self, _: Option<usize>) -> Option<Result<(), String>> {
        self.invalidate_refutation();
        None
    }

    fn check(&mut self, control: Rc<CheckControl>) -> Result<Decision, String> {
        self.invalidate_refutation();
        if self.core.as_ref().is_some_and(|core| core.refused) {
            return Ok(Decision::Unknown);
        }
        #[allow(clippy::disallowed_methods, reason = "R B348")]
        let started = Instant::now();
        let answer = decision(self.script.check(&control))?;
        if matches!(answer, Decision::Unsat) {
            #[allow(clippy::disallowed_methods, reason = "R B349")]
            if let Some(core) = &mut self.core {
                core.checked = Some(Checked {
                    forms: core.forms.len(),
                    elapsed: started.elapsed(),
                });
            }
        }
        Ok(answer)
    }

    fn core(&mut self, limits: &CheckLimits) -> Option<Result<Vec<String>, String>> {
        self.core_with_runtime(limits, None)
    }

    fn core_with_runtime(
        &mut self,
        limits: &CheckLimits,
        runtime: Option<crate::__runtime::RuntimeResources>,
    ) -> Option<Result<Vec<String>, String>> {
        Some(self.core.as_ref()?.release(limits, runtime, replay))
    }
}

impl CoreState {
    fn release(
        &self,
        limits: &CheckLimits,
        runtime: Option<crate::__runtime::RuntimeResources>,
        mut probe: impl FnMut(&[&SExpr], Rc<CheckControl>, named_core::ProbePhase) -> named_core::Probe,
    ) -> Result<Vec<String>, String> {
        let Some(checked) = &self.checked else {
            return Err("no current unsat check".into());
        };
        if self.refused || checked.forms != self.forms.len() {
            return Err("no current unsat check".into());
        }
        let names = named_core::names(&self.forms);
        if !names.shrinkable || names.protected.iter().any(|&protected| protected) {
            return Err("string assertion names cannot be replayed as aliases".into());
        }
        let limits = CheckLimits {
            timeout: Some(
                limits
                    .timeout
                    .unwrap_or_else(|| named_core::probe_budget(checked.elapsed)),
            ),
            ..limits.clone()
        };
        let replay_runtime = runtime.clone();
        let all = vec![true; names.entries.len()];
        let kept = named_core::release(
            &names,
            all.clone(),
            &limits,
            runtime,
            |kept, mut control, phase| {
                if phase != named_core::ProbePhase::Final {
                    let (mut limits, _) = control.capture_control();
                    let cap = named_core::probe_budget(checked.elapsed);
                    limits.timeout = Some(limits.timeout.map_or(cap, |budget| budget.min(cap)));
                    control = Rc::new(CheckControl::with_runtime(&limits, replay_runtime.clone()));
                }
                probe(
                    &named_core::selected(&self.forms, &names, kept),
                    control,
                    phase,
                )
            },
        )
        .unwrap_or(all);
        Ok(names
            .entries
            .into_iter()
            .zip(kept)
            .filter_map(|((_, name), keep)| keep.then_some(name))
            .collect())
    }
}

fn replay(
    forms: &[&SExpr],
    control: Rc<CheckControl>,
    _: named_core::ProbePhase,
) -> named_core::Probe {
    let mut script = StringScript::default();
    for form in forms {
        if control.poll().is_err() {
            return named_core::Probe::Inconclusive;
        }
        let Ok(form) = peel(form) else {
            return named_core::Probe::Inconclusive;
        };
        script.command_read(&form);
    }
    match script.check(&control) {
        Ok(ScriptAnswer::Unsat) => named_core::Probe::CheckedUnsat,
        Ok(ScriptAnswer::Sat) => named_core::Probe::Sat,
        _ => named_core::Probe::Inconclusive,
    }
}

pub(super) fn decision(
    answer: Result<ScriptAnswer, crate::engine::nfa::NfaError>,
) -> Result<Decision, String> {
    match answer {
        Ok(ScriptAnswer::Sat) => Ok(Decision::Sat),
        Ok(ScriptAnswer::Unsat) => Ok(Decision::Unsat),
        Ok(ScriptAnswer::Unknown(_) | ScriptAnswer::Stopped(_)) => Ok(Decision::Unknown),
        Err(error) => Err(format!("string kernel: {error:?}")),
    }
}

#[cfg(all(test, feature = "certify"))]
#[path = "string_tests.rs"]
mod tests;
