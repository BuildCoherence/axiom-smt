use std::rc::Rc;

use crate::check_control::CheckControl;
use crate::query::CheckLimits;
use crate::reader::{Node, NodeKind, SExpr, SExprKind, Token, TokenKind};

use super::{Decision, ScriptDriver};

mod binding;
#[cfg(any(test, feature = "certify"))]
mod bridge;
mod erase;
#[cfg(feature = "certify")]
mod finite;
#[cfg(feature = "certify")]
pub(super) mod float_model;
#[cfg(feature = "certify")]
mod functional;
#[cfg(feature = "certify")]
mod ground;
mod input;
#[cfg(any(test, feature = "certify"))]
mod native;
mod source;
#[cfg(feature = "certify")]
mod uniform;
#[cfg(feature = "certify")]
mod writeback;

#[cfg(all(test, feature = "certify"))]
pub(super) use native::{observe_test_loop, with_test_loop_budget};

type Result<T> = std::result::Result<T, String>;

#[cfg(any(test, feature = "certify"))]
const CORE_PROBE_SHARE: u32 = 4;

#[cfg(any(test, feature = "certify"))]
fn core_probe_limits(limits: &CheckLimits) -> CheckLimits {
    CheckLimits {
        timeout: limits.timeout.map(|remaining| remaining / CORE_PROBE_SHARE),
        ..limits.clone()
    }
}

#[cfg(any(test, feature = "certify"))]
fn core_shrink_limits(limits: &CheckLimits, names: usize) -> CheckLimits {
    CheckLimits {
        timeout: limits.timeout.or_else(|| {
            Some(
                super::named_core::probe_budget(std::time::Duration::ZERO).saturating_mul(
                    u32::try_from(names.max(1))
                        .unwrap_or(u32::MAX)
                        .saturating_mul(2),
                ),
            )
        }),
        ..limits.clone()
    }
}

pub(super) struct Driver {
    logic: String,
    levels: Vec<Vec<SExpr>>,
    revision: u64,
    owner: Rc<()>,
    prepared: Option<Prepared>,
    reason: Option<String>,
    query_assumptions: Vec<SExpr>,
    ground_checks: bool,
    function_model: Option<String>,
    #[cfg(any(test, feature = "certify"))]
    bridge_refutation: Option<bridge::BridgedUnsat>,
    #[cfg(any(test, feature = "certify"))]
    collect_support: bool,
    #[cfg(any(test, feature = "certify"))]
    refutation: Option<native::Refutation>,
}

struct Prepared {
    source: Rc<source::Snapshot>,
    binding: binding::Binding,
}

fn poll(control: &CheckControl) -> Result<()> {
    control.poll().map_err(|stop| format!("stopped: {stop:?}"))
}

impl Driver {
    pub(super) fn new(logic: &str) -> Option<Self> {
        if !matches!(
            logic,
            "UFLIRA"
                | "UFNRA"
                | "UFNIA"
                | "UFNIRA"
                | "AUFNIRA"
                | "AUFLIA"
                | "AUFLIRA"
                | "AUFNIA"
                | "ALIA"
                | "ANIA"
                | "UFDT"
                | "UFDTLIA"
                | "UFDTLIRA"
                | "UFDTNIA"
                | "UFDTNIRA"
                | "AUFDTLIA"
                | "AUFDTLIRA"
                | "AUFDTNIRA"
                | "ABV"
                | "UFBVDT"
                | "UFBVLIA"
                | "UFBVDTLIA"
                | "UFBVDTNIA"
                | "UFBVDTNIRA"
                | "AUFBVDTLIA"
                | "AUFBVDTNIA"
                | "AUFBVDTNIRA"
                | "UFFPDTNIRA"
                | "AUFFPDTNIRA"
                | "UFBVFPDTNIRA"
                | "AUFBVFPDTNIRA"
        ) {
            return None;
        }
        Some(Self::empty(logic))
    }

    fn empty(logic: &str) -> Self {
        Self {
            logic: logic.to_owned(),
            levels: vec![Vec::new()],
            revision: 0,
            owner: Rc::new(()),
            prepared: None,
            reason: None,
            query_assumptions: Vec::new(),
            ground_checks: false,
            function_model: None,
            #[cfg(any(test, feature = "certify"))]
            bridge_refutation: None,
            #[cfg(any(test, feature = "certify"))]
            collect_support: false,
            #[cfg(any(test, feature = "certify"))]
            refutation: None,
        }
    }

    #[cfg(any(test, feature = "certify"))]
    pub(super) fn with_cores(logic: &str) -> Option<Self> {
        let mut driver = Self::new(logic)?;
        driver.collect_support = true;
        Some(driver)
    }

    #[cfg(feature = "certify")]
    pub(super) fn arithmetic_probe(
        logic: &str,
        levels: &[Vec<SExpr>],
        control: &CheckControl,
    ) -> bool {
        let driver = Self::empty(logic);
        let bounded = control.remaining().map(|time| control.within(time / 8));
        let control = bounded.as_ref().unwrap_or(control);
        let Ok(prepared) = driver.prepare_levels(levels, control) else {
            return false;
        };
        let source = prepared.source;
        if let Ok(Some(receipt)) = native::probe(prepared.binding, control, false) {
            return receipt.current(&source, &driver.owner, driver.revision, control);
        }
        // The caller already runs quantified arithmetic on this source.
        // Bridging back here would spend another search on that same theory.
        false
    }

    fn invalidate(&mut self) -> Result<()> {
        self.function_model = None;
        self.prepared = None;
        #[cfg(any(test, feature = "certify"))]
        {
            self.bridge_refutation = None;
            self.refutation = None;
        }
        self.reason = None;
        self.query_assumptions.clear();
        self.revision = self.revision.checked_add(1).ok_or("revision exhausted")?;
        Ok(())
    }

    fn prepare(&self, control: &CheckControl) -> Result<Prepared> {
        self.prepare_levels(&self.levels, control)
    }

    fn prepare_levels(&self, levels: &[Vec<SExpr>], control: &CheckControl) -> Result<Prepared> {
        let capture = |levels: &[Vec<SExpr>]| {
            let source = Rc::new(source::capture(
                self.owner.clone(),
                self.revision,
                &self.logic,
                levels,
                control,
            )?);
            self.bind_source(source, levels, control)
        };
        match capture(levels) {
            Err(reason) if reason == "term expansion depth exceeded" => {
                let projected = super::ufla::projected_definitions(levels, control)?;
                if projected.iter().map(Vec::len).sum::<usize>()
                    >= levels.iter().map(Vec::len).sum::<usize>()
                {
                    return Err(reason);
                }
                capture(&projected)
            }
            result => result,
        }
    }

    fn bind_source(
        &self,
        source: Rc<source::Snapshot>,
        levels: &[Vec<SExpr>],
        control: &CheckControl,
    ) -> Result<Prepared> {
        input::check(&source, &self.logic, levels, control)?;
        let erased = erase::erase(&source, control)?;
        let binding = binding::bind(&source, erased, control)?;
        Ok(Prepared { source, binding })
    }
}

impl ScriptDriver for Driver {
    fn serves_models(&self) -> bool {
        self.function_model.is_some()
    }

    fn has_model(&self) -> bool {
        self.function_model.is_some()
    }

    fn model(&self, control: &CheckControl) -> Result<String> {
        poll(control)?;
        self.function_model
            .clone()
            .ok_or_else(|| "no current sat model".into())
    }

    fn set_ground_checks(&mut self, enabled: bool) {
        self.ground_checks = enabled;
    }

    fn invalidate_refutation(&mut self) {
        self.function_model = None;
        self.prepared = None;
        #[cfg(any(test, feature = "certify"))]
        {
            self.bridge_refutation = None;
            self.refutation = None;
        }
    }
    fn command(&mut self, form: Node<'_>, control: &CheckControl) -> Result<()> {
        self.invalidate()?;
        poll(control)?;
        self.levels
            .last_mut()
            .ok_or("missing assertion level")?
            .push(form.to_sexpr());
        Ok(())
    }

    fn global_command(&mut self, form: Node<'_>, control: &CheckControl) -> Result<()> {
        self.command(form, control)?;
        if self.levels.len() > 1 {
            let command = self
                .levels
                .last_mut()
                .and_then(Vec::pop)
                .ok_or("missing global declaration")?;
            self.levels[0].push(command);
        }
        Ok(())
    }

    fn push(&mut self, levels: Option<usize>) -> Option<Result<()>> {
        Some((|| {
            self.invalidate()?;
            let levels = levels.ok_or("push needs a numeral")?;
            self.levels
                .try_reserve(levels)
                .map_err(|_| "assertion level capacity")?;
            self.levels.extend((0..levels).map(|_| Vec::new()));
            Ok(())
        })())
    }

    fn pop(&mut self, levels: Option<usize>) -> Option<Result<()>> {
        Some((|| {
            self.invalidate()?;
            let levels = levels.ok_or("pop needs a numeral")?;
            if levels >= self.levels.len() {
                return Err("pop underflow".into());
            }
            self.levels.truncate(self.levels.len() - levels);
            Ok(())
        })())
    }

    fn check(&mut self, control: Rc<CheckControl>) -> Result<Decision> {
        self.invalidate()?;
        #[cfg(feature = "certify")]
        if self.ground_checks {
            match ground::check(&self.logic, &self.levels, Rc::clone(&control)) {
                Ok(Some(Decision::Unknown)) | Ok(None) => {}
                Ok(Some(decision)) => return Ok(decision),
                Err(reason) => self.reason = Some(reason),
            }
        }
        match self.prepare(&control) {
            Ok(prepared) => {
                #[cfg(feature = "certify")]
                if self.logic == "UFDT" && self.ground_checks && !self.collect_support {
                    if finite::satisfies(&self.levels, &control).is_some() {
                        self.reason = None;
                        return Ok(Decision::Sat);
                    }
                    if finite::refutes(&self.levels, &control).is_some() {
                        self.prepared = Some(prepared);
                        self.reason = None;
                        return Ok(Decision::Unsat);
                    }
                    if finite::free_sort_model(&self.levels, &prepared.binding, &control).is_some()
                    {
                        self.reason = None;
                        return Ok(Decision::Sat);
                    }
                }
                #[cfg(feature = "certify")]
                if self.logic == "ABV" && self.ground_checks && !self.collect_support {
                    if writeback::refuted(&prepared.source, &control).is_some() {
                        poll(&control)?;
                        self.prepared = Some(prepared);
                        self.reason = None;
                        return Ok(Decision::Unsat);
                    }
                    if uniform::satisfies(&prepared.source, &control).is_some() {
                        self.reason = None;
                        return Ok(Decision::Sat);
                    }
                }
                #[cfg(feature = "certify")]
                if self.logic == "UFNIRA" && !self.collect_support {
                    if let Some(model) =
                        functional::decide(&prepared.source, &self.levels, &control)
                    {
                        poll(&control)?;
                        self.function_model = model;
                        return Ok(if self.function_model.is_some() {
                            Decision::Sat
                        } else {
                            Decision::Unsat
                        });
                    }
                }
                #[cfg(feature = "certify")]
                if self.ground_checks {
                    let word_sort = |sort: &source::Sort| {
                        matches!(sort, source::Sort::Bool | source::Sort::BitVec(_))
                    };
                    let mut compatible = true;
                    let mut has_word = false;
                    for signature in &prepared.source.declarations {
                        poll(&control)?;
                        if !signature.arguments.is_empty() || !word_sort(&signature.result) {
                            compatible = false;
                            break;
                        }
                    }
                    if compatible {
                        for term in &prepared.source.terms {
                            poll(&control)?;
                            has_word |= matches!(term.sort, source::Sort::BitVec(_));
                            if !word_sort(&term.sort)
                                || matches!(&term.operator, source::Operator::Quantifier(_, binders)
                                    if binders.iter().any(|(_, sort)| !word_sort(sort)))
                            {
                                compatible = false;
                                break;
                            }
                        }
                    }
                    if compatible && has_word {
                        let commands = self.levels.iter().flatten().collect::<Vec<_>>();
                        if let Ok(Decision::Sat) =
                            super::ufla::native_ground(&commands, crate::query::Logic::Bv, &control)
                        {
                            self.prepared = Some(prepared);
                            self.reason = None;
                            return Ok(Decision::Sat);
                        }
                        poll(&control)?;
                    } else if !compatible
                        && !self.collect_support
                        && ground::refute_fragment(
                            &self.logic,
                            &prepared.source,
                            &self.levels,
                            &control,
                        )?
                    {
                        self.prepared = Some(prepared);
                        self.reason = None;
                        return Ok(Decision::Unsat);
                    }
                }
                #[cfg(feature = "certify")]
                let native_probe =
                    native::probe(prepared.binding.clone(), &control, self.collect_support)
                        .ok()
                        .flatten();
                #[cfg(feature = "certify")]
                if native_probe.is_none() {
                    if let Ok(Some(receipt)) = bridge::probe(Rc::clone(&prepared.source), &control)
                    {
                        if receipt.current(&prepared.source, &self.owner, self.revision, &control) {
                            self.prepared = Some(prepared);
                            self.bridge_refutation = Some(receipt);
                            self.reason = None;
                            return Ok(Decision::Unsat);
                        }
                    }
                }
                #[cfg(feature = "certify")]
                {
                    let refuted = if let Some(receipt) = native_probe {
                        Ok(Some(receipt))
                    } else {
                        native::refute_with_support(
                            prepared.binding.clone(),
                            &control,
                            self.collect_support,
                        )
                    };
                    match refuted {
                        Ok(Some(receipt))
                            if receipt.current(
                                &prepared.source,
                                &self.owner,
                                self.revision,
                                &control,
                            ) =>
                        {
                            self.prepared = Some(prepared);
                            self.refutation = Some(receipt);
                            self.reason = None;
                            return Ok(Decision::Unsat);
                        }
                        Ok(_) => {}
                        Err(reason) => self.reason = Some(reason),
                    }
                }
                self.prepared = Some(prepared);
                if self.reason.is_none() {
                    self.reason = Some("equality abstraction is inconclusive".into());
                }
            }
            Err(reason) => self.reason = Some(reason),
        }
        #[cfg(feature = "certify")]
        if self.ground_checks && self.logic == "ABV" && control.poll().is_ok() {
            let commands = self.levels.iter().flatten().collect::<Vec<_>>();
            if let Ok(decision @ (Decision::Sat | Decision::Unsat)) =
                super::ufla::native_ground(&commands, crate::query::Logic::Abv, &control)
            {
                self.reason = None;
                return Ok(decision);
            }
            if let Ok(Some(Decision::Sat)) = super::ufla::mixed_ground_model(&self.levels, &control)
            {
                self.reason = None;
                return Ok(Decision::Sat);
            }
        }
        Ok(Decision::Unknown)
    }

    fn check_assuming(
        &mut self,
        form: Node<'_>,
        control: Rc<CheckControl>,
    ) -> Option<Result<Decision>> {
        Some((|| {
            let NodeKind::List(fields) = form.kind() else {
                return Err("malformed assumptions".into());
            };
            if fields.len() != 2 {
                return Err("malformed assumptions".into());
            }
            let NodeKind::List(literals) = fields.get(1).kind() else {
                return Err("malformed assumption list".into());
            };
            let mut assertions = Vec::new();
            for literal in literals.iter() {
                poll(&control)?;
                let symbol = |node: Node<'_>| matches!(node.kind(), NodeKind::Atom(token) if matches!(token.kind(), TokenKind::SimpleSymbol | TokenKind::QuotedSymbol));
                let admitted = symbol(literal)
                    || matches!(literal.kind(), NodeKind::List(items) if items.len() == 2 && matches!(items.first().unwrap().kind(), NodeKind::Atom(token) if token.kind() == TokenKind::SimpleSymbol && token.text() == "not") && symbol(items.get(1)));
                if !admitted {
                    return Err("assumptions must be literals".into());
                }
                let span = literal.span();
                assertions.push(SExpr {
                    span: span.clone(),
                    kind: SExprKind::List(vec![
                        SExpr {
                            span: span.clone(),
                            kind: SExprKind::Atom(Token {
                                kind: TokenKind::SimpleSymbol,
                                text: "assert".into(),
                                span,
                            }),
                        },
                        literal.to_sexpr(),
                    ]),
                });
            }
            self.levels.push(assertions.clone());
            let decision = self.check(control);
            self.levels.pop();
            self.query_assumptions = assertions;
            decision
        })())
    }

    fn core_with_runtime(
        &mut self,
        limits: &CheckLimits,
        runtime: Option<crate::__runtime::RuntimeResources>,
    ) -> Option<Result<Vec<String>>> {
        #[cfg(all(test, not(feature = "certify")))]
        if !self.collect_support {
            return None;
        }
        #[cfg(any(test, feature = "certify"))]
        {
            use super::named_core::{self, Probe, ProbePhase};
            #[allow(clippy::disallowed_methods, reason = "R B333")]
            let started = std::time::Instant::now();
            let control = CheckControl::with_runtime(limits, runtime.clone());
            let current = self
                .refutation
                .as_ref()
                .zip(self.prepared.as_ref())
                .is_some_and(|(receipt, prepared)| {
                    receipt.current(&prepared.source, &self.owner, self.revision, &control)
                })
                || self
                    .bridge_refutation
                    .as_ref()
                    .zip(self.prepared.as_ref())
                    .is_some_and(|(receipt, prepared)| {
                        receipt.current(&prepared.source, &self.owner, self.revision, &control)
                    });
            if !current {
                return Some(Err("no current checked equality refutation".into()));
            }
            let mut forms = self.levels.iter().flatten().cloned().collect::<Vec<_>>();
            forms.extend(self.query_assumptions.iter().cloned());
            let names = named_core::names(&forms);
            let first = named_core::seed(
                &forms,
                &names,
                self.refutation
                    .as_ref()
                    .and_then(|receipt| receipt.support.as_deref()),
            );
            let candidate = |kept: &[bool]| {
                names
                    .entries
                    .iter()
                    .zip(kept)
                    .filter_map(|((_, name), &keep)| keep.then_some(name.clone()))
                    .collect::<Vec<_>>()
            };
            let kept = named_core::release(
                &names,
                first,
                &core_shrink_limits(limits, names.entries.len()),
                runtime.clone(),
                |kept, control, phase| {
                    let (probe_limits, _) = control.capture_control();
                    #[allow(clippy::disallowed_methods, reason = "R B334")]
                    let probe_limits = if phase == ProbePhase::Final {
                        CheckLimits {
                            timeout: limits
                                .timeout
                                .map(|budget| budget.saturating_sub(started.elapsed())),
                            ..limits.clone()
                        }
                    } else {
                        core_probe_limits(&probe_limits)
                    };
                    let control = CheckControl::with_runtime(&probe_limits, runtime.clone());
                    if self
                        .publish_core(&forms, &names, candidate(kept), &control)
                        .is_ok()
                    {
                        Probe::CheckedUnsat
                    } else {
                        Probe::Inconclusive
                    }
                },
            );
            if control.poll().is_err() {
                return Some(Err("original-name core replay was inconclusive".into()));
            }
            Some(match kept {
                Some(kept) => Ok(candidate(&kept)),
                None => {
                    #[allow(clippy::disallowed_methods, reason = "R B335")]
                    let remaining = CheckLimits {
                        timeout: limits
                            .timeout
                            .map(|budget| budget.saturating_sub(started.elapsed())),
                        ..limits.clone()
                    };
                    self.publish_core(
                        &forms,
                        &names,
                        candidate(&vec![true; names.entries.len()]),
                        &CheckControl::with_runtime(&remaining, runtime),
                    )
                }
            })
        }
        #[cfg(not(any(test, feature = "certify")))]
        {
            let _ = (limits, runtime);
            None
        }
    }
}

#[cfg(any(test, feature = "certify"))]
impl Driver {
    fn publish_core(
        &self,
        forms: &[SExpr],
        names: &super::named_core::Names,
        candidate: Vec<String>,
        control: &CheckControl,
    ) -> Result<Vec<String>> {
        let kept = names
            .entries
            .iter()
            .map(|(_, name)| candidate.contains(name))
            .collect::<Vec<_>>();
        if candidate.len() != kept.iter().filter(|keep| **keep).count()
            || names
                .protected
                .iter()
                .zip(&kept)
                .any(|(protected, kept)| *protected && !kept)
        {
            return Err("invalid original core names".into());
        }
        let selected = super::named_core::selected(forms, names, &kept)
            .into_iter()
            .cloned()
            .collect::<Vec<_>>();
        let levels = [selected];
        let prepared = self.prepare_levels(&levels, control)?;
        let source = Rc::clone(&prepared.source);
        let bridge_checked = self.bridge_refutation.is_some()
            && bridge::refute(Rc::clone(&source), control)
                .unwrap_or(None)
                .is_some_and(|receipt| {
                    receipt.current(&source, &self.owner, self.revision, control)
                });
        let checked = bridge_checked
            || native::refute(prepared.binding, control)?.is_some_and(|receipt| {
                receipt.current(&source, &self.owner, self.revision, control)
            });
        if checked {
            Ok(candidate)
        } else {
            Err("original-name core replay was inconclusive".into())
        }
    }
}

#[cfg(all(test, feature = "certify"))]
pub(super) use bridge::with_probe_work;

#[cfg(test)]
mod tests;

#[cfg(test)]
#[path = "equality/projection_tests.rs"]
mod projection_tests;
