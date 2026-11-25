use super::*;
use crate::script_route::named_core::{self, Probe};
use std::time::Instant;

impl Driver {
    pub(super) fn core_probe_control(
        &self,
        control: Rc<CheckControl>,
        phase: named_core::ProbePhase,
    ) -> Rc<CheckControl> {
        if self.integer_difference && phase != named_core::ProbePhase::Final {
            Rc::new(control.within(named_core::probe_budget(self.checked_elapsed)))
        } else {
            control
        }
    }

    fn replay(
        &self,
        forms: &[SExpr],
        names: &named_core::Names,
        kept: &[bool],
        control: Rc<CheckControl>,
    ) -> Probe {
        if control.poll().is_err() {
            return Probe::Inconclusive;
        }
        let selected: Vec<_> = named_core::selected(forms, names, kept)
            .into_iter()
            .cloned()
            .collect();
        let Ok(mut script) = term::ReadCache::with_boolean_arguments(self.real)
            .read(std::slice::from_ref(&selected))
        else {
            return Probe::Inconclusive;
        };
        #[cfg(test)]
        binding::tamper::apply(&mut script);
        let commands: Vec<_> = selected.iter().collect();
        if boolean_arguments::needed(&script) {
            if binding::bind(&commands, &script, self.real, &control).is_err() {
                return Probe::Inconclusive;
            }
            return match boolean_arguments::solve(
                &commands,
                &script,
                self.real,
                self.nonlinear,
                UnsatEvidenceLevel::Lemma,
                &control,
            ) {
                Ok(refine::Outcome::Unsat(level))
                    if level.satisfies(UnsatEvidenceLevel::Lemma) && control.poll().is_ok() =>
                {
                    Probe::CheckedUnsat
                }
                Ok(refine::Outcome::Sat(_)) => Probe::Sat,
                _ => Probe::Inconclusive,
            };
        }
        if self.integer_difference {
            match refine::refute_core(&script, &control) {
                Ok(Some(receipt))
                    if receipt.current(&control)
                        && binding::bind(&commands, &script, self.real, &control).is_ok() =>
                {
                    Probe::CheckedUnsat
                }
                _ => Probe::Inconclusive,
            }
        } else {
            match refine::solve(
                &mut script,
                self.real,
                self.nonlinear,
                UnsatEvidenceLevel::Lemma,
                &control,
            ) {
                refine::Outcome::Unsat(level)
                    if level.satisfies(UnsatEvidenceLevel::Lemma)
                        && binding::bind(&commands, &script, self.real, &control).is_ok() =>
                {
                    Probe::CheckedUnsat
                }
                refine::Outcome::Sat(_) => Probe::Sat,
                _ => Probe::Inconclusive,
            }
        }
    }

    pub(super) fn release_core(
        &self,
        limits: &CheckLimits,
        runtime: Option<crate::__runtime::RuntimeResources>,
    ) -> Result<Vec<String>, String> {
        let control = CheckControl::with_runtime(limits, runtime.clone());
        let checked = self.native.as_ref();
        if self.integer_difference && (checked.is_some() || self.unsat_level.is_none()) {
            checked
                .filter(|receipt| receipt.current(&control))
                .ok_or("no current Full unsat check")?;
        } else if !self
            .unsat_level
            .is_some_and(|level| level.satisfies(UnsatEvidenceLevel::Lemma))
        {
            return Err("no current checked unsat check".into());
        }
        #[allow(clippy::disallowed_methods, reason = "R B360")]
        let started = Instant::now();
        let forms: Vec<_> = self.levels.iter().flatten().cloned().collect();
        let names = named_core::names(&forms);
        if !names.shrinkable {
            return Err("ambiguous named assertion ownership".into());
        }
        let first = named_core::seed(&forms, &names, checked.map(|receipt| receipt.support()));
        let kept = named_core::release(
            &names,
            first,
            limits,
            runtime.clone(),
            |kept, control, phase| {
                self.replay(
                    &forms,
                    &names,
                    kept,
                    self.core_probe_control(control, phase),
                )
            },
        );
        let kept = match kept {
            Some(kept) => kept,
            None => {
                let kept = vec![true; names.entries.len()];
                #[allow(clippy::disallowed_methods, reason = "R B361")]
                let remaining = CheckLimits {
                    timeout: limits
                        .timeout
                        .map(|budget| budget.saturating_sub(started.elapsed())),
                    ..limits.clone()
                };
                if self.replay(
                    &forms,
                    &names,
                    &kept,
                    Rc::new(CheckControl::with_runtime(&remaining, runtime)),
                ) != Probe::CheckedUnsat
                {
                    return Err(if self.integer_difference && checked.is_some() {
                        "no fresh Full refutation of the named selection"
                    } else {
                        "no fresh checked refutation of the named selection"
                    }
                    .into());
                }
                kept
            }
        };
        if control.poll().is_err() || checked.is_some_and(|receipt| !receipt.current(&control)) {
            return Err("the core check stopped".into());
        }
        Ok(names
            .entries
            .into_iter()
            .zip(kept)
            .filter_map(|((_, name), keep)| keep.then_some(name))
            .collect())
    }
}
