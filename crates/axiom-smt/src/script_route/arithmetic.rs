//! The arithmetic family (QF_LRA, QF_RDL, QF_LIA, QF_IDL): the arithmetic script driver keeps the
//! commands on their assertion levels, `push` and `pop` open and close levels, and each check
//! decides the live script on the build's route of its lane. SAT stands only after the exact
//! evaluation of the live original assertions; UNSAT is the certifier's checked refutation with the
//! `certify` feature and the solver's refutation without it. A model the evaluation refused, or a
//! defect of the lane, fails the check. `get-model` and `get-value` print the values the evaluation
//! judged, while no command has been read since the SAT. With cores enabled in the certify build,
//! `get-unsat-core` after a checked UNSAT names the live named assertions a checked replay of the
//! live commands still refutes.

use std::rc::Rc;
use std::time::{Duration, Instant};

use super::{named_core, Decision, ScriptDriver};
use crate::check_control::CheckControl;
pub(super) use crate::elaboration::real_syntax::script::RewriteSession;
#[cfg(any(test, feature = "certify"))]
pub(super) use crate::elaboration::real_syntax::script::{
    ProjectedRefutation, ProjectionEnvironment, ProjectionGraph, ProjectionNode,
    ProjectionOperator, ProjectionSort,
};
// The script route's one way into the arithmetic reader: the other families decide through it.
pub(super) use crate::elaboration::real_syntax::script::{
    checked_interval_refutation, NiaIntervalReceipt,
};
pub(super) use crate::elaboration::real_syntax::script::{
    ArithmeticScript, ExceptionalModel, IncrementalPreparation, IntegerSearchLimits, ScriptAnswer,
    ScriptModel,
};
use crate::query::CheckLimits;
use crate::reader::{Node, NodeKind, ReadOutcome, SExpr, SExprReader, Syntax, TokenKind};

pub(super) struct Driver {
    script: ArithmeticScript,
    /// The last check's model, while that check stands.
    model: Option<ScriptModel>,
    core: Option<CoreState>,
    #[cfg(feature = "certify")]
    probe: Option<(String, Vec<Vec<SExpr>>)>,
    uf_logic: Option<&'static str>,
    uf_model: Option<super::ufla::Driver>,
}

/// The live commands' forms for a core replay: a `pop` drops the forms read on the levels it
/// closes, so a core names only live assertions.
struct CoreState {
    logic: String,
    forms: Vec<SExpr>,
    /// The number of forms read before each open level.
    levels: Vec<usize>,
    revision: u64,
    checked: Option<Checked>,
}

impl CoreState {
    /// A command was read: the last check no longer stands for a core.
    fn read(&mut self) {
        self.checked = None;
        self.revision = self.revision.wrapping_add(1);
    }
}

struct Checked {
    revision: u64,
    seed: Option<Vec<usize>>,
    elapsed: Duration,
}

fn probe_budget(elapsed: Duration) -> Duration {
    #[cfg(test)]
    if let Some(budget) = tests::probe_budget_override() {
        return budget;
    }
    named_core::probe_budget(elapsed)
}

fn core_budget(
    logic: &str,
    elapsed: Duration,
    remaining: Option<Duration>,
    names: usize,
) -> Option<Duration> {
    if !matches!(logic, "QF_LRA" | "QF_RDL" | "QF_LIA" | "QF_IDL") {
        return remaining;
    }
    let probes = u32::try_from(names.max(1)).unwrap_or(u32::MAX);
    // The deletion walk uses half the request; the other half reserves its checked replay.
    let cap = probe_budget(elapsed)
        .saturating_mul(probes)
        .saturating_mul(2);
    Some(remaining.map_or(cap, |budget| budget.min(cap)))
}

impl Driver {
    /// The driver of `logic`, if the arithmetic family answers it.
    pub(super) fn new(logic: &str) -> Option<Self> {
        Some(Self::from_script(logic, ArithmeticScript::new(logic)?))
    }

    pub(super) fn with_rewrite(logic: &str, rewrite: Option<Rc<RewriteSession>>) -> Option<Self> {
        Some(Self::from_script(
            logic,
            ArithmeticScript::new_status(logic, rewrite)?,
        ))
    }

    fn from_script(logic: &str, mut script: ArithmeticScript) -> Self {
        script.set_bound_propagation(
            cfg!(feature = "certify") && matches!(logic, "QF_LRA" | "QF_RDL"),
        );
        Self {
            script,
            model: None,
            core: None,
            #[cfg(feature = "certify")]
            probe: matches!(logic, "UFLIA" | "UFLRA" | "UFIDL")
                .then(|| (logic.to_owned(), vec![Vec::new()])),
            uf_logic: match logic {
                "UFLIA" => Some("QF_UFLIA"),
                "UFLRA" => Some("QF_UFLRA"),
                "UFIDL" => Some("QF_UFIDL"),
                _ => None,
            },
            uf_model: None,
        }
    }

    pub(super) fn with_cores(logic: &str) -> Option<Self> {
        let mut driver = Self::new(logic)?;
        driver.script.set_bound_propagation(false);
        if cfg!(feature = "certify") {
            driver.core = Some(CoreState {
                logic: logic.to_owned(),
                forms: Vec::new(),
                levels: Vec::new(),
                revision: 0,
                checked: None,
            });
        }
        Some(driver)
    }
}

impl ScriptDriver for Driver {
    #[cfg(not(feature = "certify"))]
    fn uses_integer_join(&self) -> bool {
        true
    }

    fn set_nonlinear_continuation(&mut self, enabled: bool) {
        self.script.set_nonlinear_continuation(enabled);
    }

    fn validate_command(&self, form: Node<'_>, control: &CheckControl) -> Result<(), String> {
        self.script.validate_command(form, control)
    }

    fn global_command(&mut self, form: Node<'_>, control: &CheckControl) -> Result<(), String> {
        self.command(form, control)?;
        self.script.promote_last_declaration();
        #[cfg(feature = "certify")]
        if let Some((_, levels)) = &mut self.probe {
            let declaration = levels
                .last_mut()
                .and_then(Vec::pop)
                .ok_or("missing global declaration")?;
            levels[0].push(declaration);
        }
        if let Some(core) = &mut self.core {
            let form = core.forms.pop().expect("a command was just read");
            let index = core.levels.first().copied().unwrap_or(core.forms.len());
            core.forms.insert(index, form);
            for read in &mut core.levels {
                *read += 1;
            }
        }
        Ok(())
    }

    /// Keeps the command; the lane reads the script, and refuses what it does not admit, at the
    /// next check.
    fn command(&mut self, form: Node<'_>, _: &CheckControl) -> Result<(), String> {
        self.model = None;
        self.uf_model = None;
        if let Some(core) = &mut self.core {
            core.read();
            core.forms.push(form.to_sexpr());
        }
        #[cfg(feature = "certify")]
        if let Some((_, levels)) = &mut self.probe {
            levels
                .last_mut()
                .ok_or("missing probe level")?
                .push(form.to_sexpr());
        }
        self.script.command(form);
        Ok(())
    }

    fn push(&mut self, levels: Option<usize>) -> Option<Result<(), String>> {
        self.model = None;
        self.uf_model = None;
        if let Some(core) = &mut self.core {
            core.read();
        }
        Some(match levels {
            Some(levels) => {
                self.script.push(levels);
                #[cfg(feature = "certify")]
                if let Some((_, stack)) = &mut self.probe {
                    stack.extend((0..levels).map(|_| Vec::new()));
                }
                if let Some(core) = &mut self.core {
                    let read = core.forms.len();
                    core.levels.extend(std::iter::repeat_n(read, levels));
                }
                Ok(())
            }
            None => Err("push needs a numeral".into()),
        })
    }

    fn pop(&mut self, levels: Option<usize>) -> Option<Result<(), String>> {
        self.model = None;
        self.uf_model = None;
        if let Some(core) = &mut self.core {
            core.read();
        }
        Some(match levels {
            Some(levels) => self.script.pop(levels).inspect(|()| {
                #[cfg(feature = "certify")]
                if let Some((_, stack)) = &mut self.probe {
                    stack.truncate(stack.len() - levels);
                }
                if let Some(core) = &mut self.core {
                    let open = core.levels.len() - levels;
                    if let Some(&read) = core.levels.get(open) {
                        core.forms.truncate(read);
                    }
                    core.levels.truncate(open);
                }
            }),
            None => Err("pop needs a numeral".into()),
        })
    }

    fn check(&mut self, control: Rc<CheckControl>) -> Result<Decision, String> {
        self.model = None;
        self.uf_model = None;
        if let Some(core) = &mut self.core {
            core.checked = None;
        }
        if let Some(source) = self.script.ground_uf(&control) {
            let mut ground =
                super::ufla::Driver::new(self.uf_logic.ok_or("missing ground UF logic")?)
                    .ok_or("ground UF driver")?;
            let mut reader = SExprReader::new("ground UF check");
            reader
                .feed(source.as_bytes())
                .map_err(|e| format!("{e:?}"))?;
            reader.finish();
            loop {
                match reader.next_form().map_err(|e| format!("{e:?}"))? {
                    ReadOutcome::Item(form) => {
                        let syntax = Syntax::from_tree(&form);
                        let NodeKind::List(items) = syntax.root().kind() else {
                            return Err("ground UF command".into());
                        };
                        if items.first().is_some_and(|head| matches!(head.kind(), NodeKind::Atom(token) if matches!(token.text(), "set-logic" | "check-sat"))) {
                            continue;
                        }
                        ground.command(syntax.root(), &control)?;
                    }
                    ReadOutcome::Eof => break,
                    ReadOutcome::NeedMore => return Err("incomplete ground UF script".into()),
                }
            }
            #[allow(clippy::disallowed_methods, reason = "R B317")]
            let started = Instant::now();
            let answer = ground.check_at(
                Rc::clone(&control),
                crate::certify::UnsatEvidenceLevel::Lemma,
            )?;
            if matches!(answer, Decision::Sat) {
                self.uf_model = Some(ground);
                return Ok(answer);
            }
            if matches!(answer, Decision::Unsat) {
                #[allow(clippy::disallowed_methods, reason = "R B318")]
                if let Some(core) = &mut self.core {
                    core.checked = Some(Checked {
                        revision: core.revision,
                        seed: None,
                        elapsed: started.elapsed(),
                    });
                }
                return Ok(answer);
            }
            return Ok(answer);
        }
        #[cfg(feature = "certify")]
        if self.core.is_none()
            && self.probe.as_ref().is_some_and(|(logic, levels)| {
                self.script.has_live_quantifiers()
                    && super::equality::Driver::arithmetic_probe(logic, levels, &control)
            })
        {
            return Ok(Decision::Unsat);
        }
        let (answer, model) = if let Some(core) = &mut self.core {
            core.checked = None;
            #[allow(clippy::disallowed_methods, reason = "R B319")]
            let started = Instant::now();
            let result = self.script.check_for_core(control);
            #[allow(clippy::disallowed_methods, reason = "R B320")]
            if result.is_checked_unsat() {
                core.checked = Some(Checked {
                    revision: core.revision,
                    seed: result.seed,
                    elapsed: started.elapsed(),
                });
            }
            (result.answer, result.model)
        } else {
            #[cfg(test)]
            {
                self.script.check_model_with_integer_limits(
                    control,
                    tests::integer_limits_override().unwrap_or_else(IntegerSearchLimits::corpus),
                )
            }
            #[cfg(not(test))]
            self.script.check_model(control)
        };
        self.model = model;
        match answer {
            ScriptAnswer::Sat => Ok(Decision::Sat),
            ScriptAnswer::Unsat => Ok(Decision::Unsat),
            ScriptAnswer::Unknown(_) => Ok(Decision::Unknown),
            ScriptAnswer::Defect(reason) => Err(reason),
        }
    }

    fn serves_models(&self) -> bool {
        true
    }

    fn has_model(&self) -> bool {
        self.model.is_some() || self.uf_model.as_ref().is_some_and(ScriptDriver::has_model)
    }

    fn model(&self, control: &CheckControl) -> Result<String, String> {
        if let Some(ground) = &self.uf_model {
            return ground.model(control);
        }
        Ok(self.model.as_ref().ok_or("no current sat model")?.text())
    }

    /// The value of each term that names a constant of the model; any other term is refused.
    fn values(&self, terms: &[Node<'_>], control: &CheckControl) -> Result<Vec<String>, String> {
        if let Some(ground) = &self.uf_model {
            return ground.values(terms, control);
        }
        let model = self.model.as_ref().ok_or("no current sat model")?;
        terms
            .iter()
            .map(|term| {
                let name = match term.kind() {
                    NodeKind::Atom(token)
                        if matches!(
                            token.kind(),
                            TokenKind::SimpleSymbol | TokenKind::QuotedSymbol
                        ) =>
                    {
                        token.text()
                    }
                    _ => return Err("get-value reads constants of the model only".to_owned()),
                };
                model
                    .value(name)
                    .map(str::to_owned)
                    .ok_or_else(|| format!("{name} is not a constant of the model"))
            })
            .collect()
    }

    fn core(&mut self, limits: &CheckLimits) -> Option<Result<Vec<String>, String>> {
        self.core_with_runtime(limits, None)
    }

    fn core_with_runtime(
        &mut self,
        limits: &CheckLimits,
        runtime: Option<crate::__runtime::RuntimeResources>,
    ) -> Option<Result<Vec<String>, String>> {
        #[allow(clippy::disallowed_methods, reason = "R B321")]
        let started = Instant::now();
        let core = self.core.as_ref()?;
        let Some(checked) = &core.checked else {
            return Some(Err("no current unsat check".into()));
        };
        if core.revision != checked.revision {
            return Some(Err("the assertion stack changed since the check".into()));
        }
        let names = named_core::names(&core.forms);
        let first = named_core::seed(&core.forms, &names, checked.seed.as_deref());
        let timeout = limits.timeout;
        #[allow(clippy::disallowed_methods, reason = "R B322")]
        let remaining = limits
            .timeout
            .map(|budget| budget.saturating_sub(started.elapsed()));
        let limits = CheckLimits {
            timeout: core_budget(
                &core.logic,
                checked.elapsed,
                remaining,
                names
                    .protected
                    .iter()
                    .filter(|&&protected| !protected)
                    .count(),
            ),
            ..limits.clone()
        };
        let mut probe = |kept: &[bool], mut control: Rc<CheckControl>, phase| {
            if phase != named_core::ProbePhase::Final {
                control = Rc::new(control.within(probe_budget(checked.elapsed)));
            }
            let mut replay = ArithmeticScript::new(&core.logic).expect("captured arithmetic logic");
            for form in named_core::selected(&core.forms, &names, kept) {
                if control.poll().is_err() {
                    return named_core::Probe::Inconclusive;
                }
                let syntax = Syntax::from_tree(form);
                replay.command(syntax.root());
            }
            let answer = replay.check_replay(control);
            if answer.is_checked_unsat() {
                named_core::Probe::CheckedUnsat
            } else if matches!(answer.answer, ScriptAnswer::Sat) {
                named_core::Probe::Sat
            } else {
                named_core::Probe::Inconclusive
            }
        };
        let kept = named_core::release(&names, first, &limits, runtime.clone(), &mut probe);
        let kept = match kept {
            Some(kept) => kept,
            None => {
                let kept = vec![true; names.entries.len()];
                if self.script.has_live_quantifiers() {
                    #[allow(clippy::disallowed_methods, reason = "R B324")]
                    let control = Rc::new(CheckControl::with_runtime(
                        &CheckLimits {
                            timeout: timeout.map(|budget| budget.saturating_sub(started.elapsed())),
                            ..limits.clone()
                        },
                        runtime,
                    ));
                    if probe(&kept, control, named_core::ProbePhase::Final)
                        != named_core::Probe::CheckedUnsat
                    {
                        return Some(Err("quantified core replay was inconclusive".into()));
                    }
                }
                kept
            }
        };
        Some(Ok(names
            .entries
            .into_iter()
            .zip(kept)
            .filter_map(|((_, name), keep)| keep.then_some(name))
            .collect()))
    }
}

#[cfg(test)]
#[path = "arithmetic_tests.rs"]
mod tests;
