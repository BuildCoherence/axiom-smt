use std::collections::HashMap;
use std::rc::Rc;

use super::arithmetic::{ArithmeticScript, ScriptAnswer};
use super::{Decision, ScriptDriver};
use crate::certify::fp::{self, Environment, Value};
use crate::check_control::CheckControl;
use crate::engine::fp::{blast::Blast, front::Input};
use crate::query::CheckLimits;
use crate::reader::{Node, NodeKind, SExpr, SExprKind, Syntax, TokenKind};
use crate::session::CheckStatus;

mod affine;
mod existential;
mod propagation;
mod retained;

#[cfg(test)]
mod entry_tests;

#[cfg(test)]
mod retained_tests;

/// Whether a command mentions an array sort whose element sort is an array sort.
pub(super) fn mentions_nested_form(form: Node<'_>) -> bool {
    let is_array =
        |node: Node<'_>| matches!(node.kind(), NodeKind::Atom(token) if token.text() == "Array");
    let mut pending = vec![form];
    while let Some(node) = pending.pop() {
        if let NodeKind::List(items) = node.kind() {
            let children = items.iter().collect::<Vec<_>>();
            if let [head, _, element] = children.as_slice() {
                if is_array(*head)
                    && matches!(element.kind(), NodeKind::List(inner) if inner.iter().next().is_some_and(is_array))
                {
                    return true;
                }
            }
            pending.extend(children);
        }
    }
    false
}

#[cfg(test)]
thread_local! {
    pub(super) static PRINTED_MODEL: std::cell::RefCell<Option<String>> = const { std::cell::RefCell::new(None) };
}

pub(super) struct Driver {
    levels: Vec<Vec<SExpr>>,
    reals: bool,
    quantified: bool,
    #[cfg(feature = "certify")]
    ground_checks: bool,
    model: Option<(String, Environment)>,
    reason: Option<String>,
    retained: Option<retained::Prepared>,
}

impl Default for Driver {
    fn default() -> Self {
        Self {
            levels: vec![Vec::new()],
            reals: false,
            quantified: false,
            #[cfg(feature = "certify")]
            ground_checks: false,
            model: None,
            reason: None,
            retained: None,
        }
    }
}

impl Driver {
    fn accept_model(&mut self, text: String, env: Environment, control: &CheckControl) -> Decision {
        #[cfg(test)]
        if let Some(replacement) = PRINTED_MODEL.with(|fault| fault.borrow_mut().take()) {
            let commands = self.levels.iter().flatten().collect::<Vec<_>>();
            match fp::judge(&commands, &replacement, control) {
                Ok(env) => {
                    self.model = Some((replacement, env));
                    return Decision::Sat;
                }
                Err(reason) => {
                    self.reason = Some(reason);
                    return Decision::Unknown;
                }
            }
        }
        let _ = control;
        self.model = Some((text, env));
        Decision::Sat
    }

    /// A model the search found, restated over the nested sorts and judged against the original
    /// commands when the search ran on the flattened script.
    fn accept_search_model(
        &mut self,
        text: String,
        env: Environment,
        flattened: Option<&fp::nested::Flattened>,
        control: &CheckControl,
    ) -> Decision {
        let Some(flattened) = flattened else {
            return self.accept_model(text, env, control);
        };
        let restored = fp::unflatten_model(&text, &flattened.nested, control).and_then(|text| {
            let commands = self.levels.iter().flatten().collect::<Vec<_>>();
            let env = fp::judge(&commands, &text, control)?;
            Ok((text, env))
        });
        match restored {
            Ok((text, env)) => self.accept_model(text, env, control),
            Err(reason) => {
                self.reason = Some(reason);
                Decision::Unknown
            }
        }
    }

    fn projected_witnesses(
        &self,
        control: &Rc<CheckControl>,
    ) -> Result<Option<(String, Environment)>, String> {
        let commands = self.levels.iter().flatten().collect::<Vec<_>>();
        let prepared = existential::prepare(&commands, control)?;
        if !self.reals && commands.iter().any(|c| fp::nested::mentions_nested(c)) {
            // The ground driver flattens rows and restores the nested model.
            // Recheck the original query with the restored arrays and witnesses.
            let (ground, names) = match prepared {
                Some(p) => (p.commands, p.names),
                None => (commands.iter().copied().cloned().collect(), Vec::new()),
            };
            let mut search = Self {
                levels: vec![ground],
                ..Self::default()
            };
            if !matches!(search.check(Rc::clone(control))?, Decision::Sat) {
                return Ok(None);
            }
            let (text, _) = search.model.ok_or("missing nested FP candidate")?;
            return fp::judge_projected_witnesses(&commands, &text, &names, control).map(Some);
        }
        let lowered = prepared
            .as_ref()
            .map(|p| p.commands.iter().collect::<Vec<_>>());
        let search_commands = lowered.as_deref().unwrap_or(&commands);
        let outcome = match fp::finite::check(search_commands, control) {
            Ok(Some(outcome)) => Some(outcome),
            _ => fp::finite::abstraction::check(search_commands, control)?,
        };
        if let Some(fp::finite::Outcome::Sat(text, _)) = outcome {
            return fp::judge_projected_witnesses(
                &commands,
                &text,
                prepared.as_ref().map(|p| p.names.as_slice()).unwrap_or(&[]),
                control,
            )
            .map(Some);
        }
        Ok(None)
    }

    fn assertion(command: &SExpr) -> bool {
        matches!(&command.kind, SExprKind::List(items) if items.first().is_some_and(|head|
            matches!(&head.kind, SExprKind::Atom(token) if token.kind == TokenKind::Reserved && token.text == "assert")))
    }

    pub(super) fn with_quantifiers(reals: bool) -> Self {
        Self {
            reals,
            quantified: true,
            ..Self::default()
        }
    }

    pub(super) fn with_reals() -> Self {
        Self {
            reals: true,
            ..Self::default()
        }
    }

    fn false_refutation(&self, control: &Rc<CheckControl>) -> Result<bool, String> {
        let mut candidate = false;
        for command in self.levels.iter().flatten() {
            control.poll().map_err(|e| format!("stopped: {e:?}"))?;
            if let SExprKind::List(items) = &command.kind {
                if let [head, root] = items.as_slice() {
                    if matches!(&head.kind, SExprKind::Atom(token) if token.kind == TokenKind::Reserved && token.text == "assert")
                        && matches!(&root.kind, SExprKind::Atom(token) if token.kind == TokenKind::SimpleSymbol && token.text == "false")
                    {
                        candidate = true;
                        break;
                    }
                }
            }
        }
        if !candidate {
            return Ok(false);
        }
        let Some(position) = super::ufla::literal_false_root(&self.levels, control)? else {
            return Ok(false);
        };
        let assertion = self
            .levels
            .iter()
            .flatten()
            .filter(|command| {
                matches!(&command.kind, SExprKind::List(items) if items.first().is_some_and(|head|
                    matches!(&head.kind, SExprKind::Atom(token) if token.kind == TokenKind::Reserved && token.text == "assert")))
            })
            .nth(position)
            .ok_or("false assertion occurrence")?;
        let mut arithmetic = ArithmeticScript::new("QF_LIA").expect("integer lane");
        let syntax = Syntax::from_tree(assertion);
        arithmetic.command(syntax.root());
        let binding = Rc::new(());
        let (answer, receipt, support) = arithmetic.check_full(control.clone(), binding.clone());
        Ok(answer == ScriptAnswer::Unsat
            && receipt.is_some_and(|receipt| {
                receipt.verifies(&binding, control) && receipt.support() == [0]
            })
            && support.as_deref() == Some(&[0]))
    }

    fn decide(
        &mut self,
        flattened: Option<&fp::nested::Flattened>,
        control: &CheckControl,
    ) -> Result<(String, Environment), String> {
        let retained = self.retained.take();
        let commands = match flattened {
            Some(flattened) => flattened.commands.iter().collect::<Vec<_>>(),
            None => self.levels.iter().flatten().collect::<Vec<_>>(),
        };
        let prepared = if self.quantified {
            existential::prepare(&commands, control)?
        } else {
            None
        };
        let lowered = prepared
            .as_ref()
            .map(|p| p.commands.iter().collect::<Vec<_>>());
        let search_commands = lowered.as_deref().unwrap_or(&commands);
        let retain = !self.reals && !self.quantified && flattened.is_none();
        let mut state = if retain {
            if let Some(mut state) = retained {
                state.append(&self.levels, control)?;
                state
            } else {
                retained::Prepared::new(&self.levels, control)?
            }
        } else {
            let input = if self.reals {
                Input::read_reals(search_commands, control)?
            } else {
                Input::read(search_commands, control)?
            };
            retained::Prepared::cold(input, control)?
        };
        let outcome = (|| {
            let retained::Prepared {
                input,
                session,
                terms,
                ..
            } = &mut state;
            let limits = CheckLimits {
                timeout: control.remaining(),
                cancellation: control.cancellation(),
            };
            if session
                .check(&[], limits)
                .map_err(|e| format!("BV check: {e:?}"))?
                != CheckStatus::Sat
            {
                return Err("FP search has no SAT candidate; FP UNSAT is unavailable".into());
            }
            let handle = session.current_model_handle().ok_or("missing BV model")?;
            let mut arrays = if input
                .constants
                .iter()
                .any(|(_, sort, _)| sort.array_parts().is_some())
            {
                let text = session
                    .serialize_model(handle)
                    .map_err(|e| format!("BV array model: {e:?}"))?;
                fp::model_values(&text, control)?
            } else {
                HashMap::new()
            };
            let mut printed = String::from("(");
            let mut witness_values = HashMap::new();
            for (ordinal, (name, sort, id)) in input.constants.iter().enumerate() {
                control.poll().map_err(|e| format!("stopped: {e:?}"))?;
                let decoded = if let Some((index, element)) = sort.array_parts() {
                    let width = element.packed_width().unwrap();
                    let value = arrays
                        .remove(&format!("@fp{ordinal}!{index}!{width}"))
                        .ok_or("missing BV array value")?;
                    let Value::Array(array) = value else {
                        return Err("invalid BV array value".into());
                    };
                    Value::Array(array.decode(*sort)?)
                } else if let Some(value) = input.blast.real_value(*id) {
                    Value::Real(value)
                } else {
                    let value = session
                        .get_value(handle, Blast::term(*id, terms))
                        .map_err(|e| format!("BV model: {e:?}"))?;
                    let text = session
                        .serialize_value(handle, value)
                        .map_err(|e| format!("BV model value: {e:?}"))?;
                    Value::decoded(*sort, &text, control)?
                };
                if prepared.as_ref().is_some_and(|p| p.names.contains(name)) {
                    witness_values.insert(name.clone(), decoded);
                    continue;
                }
                printed.push_str(&format!(
                    "\n (define-fun |{name}| () {} {})",
                    sort.text(),
                    decoded.text()
                ));
            }
            printed.push_str("\n)");
            #[cfg(test)]
            if let Some(replacement) = PRINTED_MODEL.with(|fault| fault.borrow_mut().take()) {
                printed = replacement;
            }
            let evaluated = if let Some(prepared) = &prepared {
                let witnesses = prepared
                    .names
                    .iter()
                    .map(|name| {
                        witness_values
                            .remove(name)
                            .ok_or("missing FP witness value")
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                fp::judge_with_witnesses(&commands, &printed, &witnesses, control)?
            } else {
                fp::judge(&commands, &printed, control)?
            };
            control.poll().map_err(|e| format!("stopped: {e:?}"))?;
            Ok((printed, evaluated))
        })();
        if retain {
            self.retained = Some(state);
        }
        outcome
    }
}

impl ScriptDriver for Driver {
    #[cfg(feature = "certify")]
    fn set_ground_checks(&mut self, enabled: bool) {
        self.ground_checks = enabled;
    }

    fn command(&mut self, form: Node<'_>, _: &CheckControl) -> Result<(), String> {
        self.model = None;
        let command = form.to_sexpr();
        if !Self::assertion(&command) {
            self.retained = None;
        }
        self.levels.last_mut().expect("base level").push(command);
        Ok(())
    }

    fn global_command(&mut self, form: Node<'_>, control: &CheckControl) -> Result<(), String> {
        self.retained = None;
        self.command(form, control)?;
        if self.levels.len() > 1 {
            let command = self.levels.last_mut().unwrap().pop().unwrap();
            self.levels[0].push(command);
        }
        Ok(())
    }

    fn push(&mut self, levels: Option<usize>) -> Option<Result<(), String>> {
        self.model = None;
        Some(match levels {
            Some(n) => {
                self.levels.extend(std::iter::repeat_with(Vec::new).take(n));
                Ok(())
            }
            None => Err("push needs a numeral".into()),
        })
    }

    fn pop(&mut self, levels: Option<usize>) -> Option<Result<(), String>> {
        self.model = None;
        Some(match levels {
            Some(n) if n < self.levels.len() => {
                if self.levels[self.levels.len() - n..]
                    .iter()
                    .flatten()
                    .any(|command| !Self::assertion(command))
                {
                    self.retained = None;
                }
                self.levels.truncate(self.levels.len() - n);
                if let Some(mut state) = self.retained.take() {
                    if state.pop(self.levels.len()).is_ok() {
                        self.retained = Some(state);
                    }
                }
                Ok(())
            }
            _ => Err("pop exceeds open levels".into()),
        })
    }

    fn check(&mut self, control: Rc<CheckControl>) -> Result<Decision, String> {
        self.model = None;
        self.reason = None;
        match self.false_refutation(&control) {
            Ok(true) => return Ok(Decision::Unsat),
            Ok(false) => {}
            Err(reason) => {
                self.reason = Some(reason);
                return Ok(Decision::Unknown);
            }
        }
        if self.levels.iter().map(Vec::len).sum::<usize>() <= 256 {
            #[cfg(feature = "certify")]
            if self.ground_checks
                && self.reals
                && !self.quantified
                && super::equality::float_model::satisfies(&self.levels, &control).is_some()
            {
                return Ok(Decision::Sat);
            }
            let commands = self.levels.iter().flatten().collect::<Vec<_>>();
            if !self.quantified {
                if let Some((text, env)) = fp::constant_functions::propose(&commands, &control) {
                    return Ok(self.accept_model(text, env, &control));
                }
            }
            if let Some(fp::finite::Outcome::Sat(text, env)) =
                fp::finite::interval::boundary::search(&commands, &control)
            {
                return Ok(self.accept_model(text, *env, &control));
            }
        }
        let mut exact_first = false;
        let flattened = if self.quantified {
            None
        } else {
            let commands = self.levels.iter().flatten().collect::<Vec<_>>();
            match fp::nested::flatten(&commands, &control) {
                Ok(flattened) => flattened,
                Err(reason) => {
                    self.reason = Some(reason);
                    return Ok(Decision::Unknown);
                }
            }
        };
        if !self.quantified {
            let commands = match &flattened {
                Some(flattened) => flattened.commands.iter().collect::<Vec<_>>(),
                None => self.levels.iter().flatten().collect::<Vec<_>>(),
            };
            match affine::check(&commands, &control) {
                Some(fp::finite::Outcome::Sat(text, env)) => {
                    return Ok(self.accept_search_model(text, *env, flattened.as_ref(), &control))
                }
                Some(fp::finite::Outcome::Unsat) => return Ok(Decision::Unsat),
                None => {}
            }
            if let Some((text, env)) = propagation::propose(&commands, &control) {
                return Ok(self.accept_search_model(text, env, flattened.as_ref(), &control));
            }
            match fp::finite::interval::check(&commands, &control) {
                Some(fp::finite::Outcome::Unsat) => return Ok(Decision::Unsat),
                Some(fp::finite::Outcome::Sat(text, env)) => {
                    return Ok(self.accept_search_model(text, *env, flattened.as_ref(), &control))
                }
                None => {}
            }
            let finite_control = match control.remaining() {
                Some(left) => control.within(left / 4),
                None => control.within_work(1_048_576),
            };
            match fp::finite::check(&commands, &finite_control) {
                Ok(Some(fp::finite::Outcome::Unsat)) => return Ok(Decision::Unsat),
                Ok(Some(fp::finite::Outcome::Sat(text, env))) => {
                    return Ok(self.accept_search_model(text, *env, flattened.as_ref(), &control));
                }
                _ => {}
            }
            #[allow(
                clippy::disallowed_methods,
                reason = "L: bounded untimed FP abstraction fallback; explicit caller deadlines use remaining time"
            )]
            let abstraction_control = match control.remaining() {
                Some(left) => control.within(left / 4),
                None => control.within(std::time::Duration::from_secs(1)),
            };
            match fp::finite::abstraction::check(&commands, &abstraction_control) {
                Ok(Some(fp::finite::Outcome::Unsat)) => return Ok(Decision::Unsat),
                Ok(Some(fp::finite::Outcome::Sat(text, env))) => {
                    return Ok(self.accept_search_model(text, *env, flattened.as_ref(), &control))
                }
                _ => {}
            }
            exact_first =
                fp::finite::abstraction::exact_before_native(&commands, &control).unwrap_or(false);
            if exact_first {
                #[allow(
                    clippy::disallowed_methods,
                    reason = "L: bounded untimed FP search fallback; explicit caller deadlines use remaining time"
                )]
                let exact_control = match control.remaining() {
                    Some(left) => control.within(left),
                    None => control.within(std::time::Duration::from_secs(18)),
                };
                match fp::finite::abstraction::check_exact(&commands, &exact_control) {
                    Ok(Some(fp::finite::Outcome::Unsat)) => return Ok(Decision::Unsat),
                    Ok(Some(fp::finite::Outcome::Sat(text, env))) => {
                        return Ok(self.accept_search_model(
                            text,
                            *env,
                            flattened.as_ref(),
                            &control,
                        ));
                    }
                    _ => {}
                }
            }
        } else {
            let commands = self.levels.iter().flatten().collect::<Vec<_>>();
            #[allow(
                clippy::disallowed_methods,
                reason = "L: bounded untimed FP search fallback; explicit caller deadlines use remaining time"
            )]
            let abstraction_control = match control.remaining() {
                Some(left) => control.within(left / 4),
                None => control.within(std::time::Duration::from_secs(1)),
            };
            if fp::quantified::refute(&commands, &abstraction_control, false).unwrap_or(false) {
                return Ok(Decision::Unsat);
            }
            if fp::quantified::refute_reflected(&commands, &abstraction_control, false)
                .unwrap_or(false)
            {
                return Ok(Decision::Unsat);
            }
            #[allow(
                clippy::disallowed_methods,
                reason = "L: bounded untimed FP search fallback; explicit caller deadlines use remaining time"
            )]
            let candidate_control = match control.remaining() {
                Some(left) => control.within(left / 4),
                None => control.within(std::time::Duration::from_secs(1)),
            };
            if let Ok(Some((text, env))) = self.projected_witnesses(&Rc::new(candidate_control)) {
                return Ok(self.accept_model(text, env, &control));
            }
            #[allow(
                clippy::disallowed_methods,
                reason = "L: bounded untimed FP search fallback; explicit caller deadlines use remaining time"
            )]
            let model_control = match control.remaining() {
                Some(left) => control.within(left / 4),
                None => control.within(std::time::Duration::from_secs(5)),
            };
            if let Ok(Some((text, env))) = fp::quantified::check_model(&commands, &model_control) {
                return Ok(self.accept_model(text, env, &control));
            }
        }
        match self.decide(flattened.as_ref(), &control) {
            Ok((text, env)) if flattened.is_some() => {
                Ok(self.accept_search_model(text, env, flattened.as_ref(), &control))
            }
            Ok(model) => {
                self.model = Some(model);
                Ok(Decision::Sat)
            }
            Err(reason) => {
                if self.quantified {
                    let commands = self.levels.iter().flatten().collect::<Vec<_>>();
                    #[allow(
                        clippy::disallowed_methods,
                        reason = "L: bounded untimed FP search fallback; explicit caller deadlines use remaining time"
                    )]
                    let exact_control = match control.remaining() {
                        Some(left) => control.within(left),
                        None => control.within(std::time::Duration::from_secs(18)),
                    };
                    if fp::quantified::refute(&commands, &exact_control, true).unwrap_or(false) {
                        return Ok(Decision::Unsat);
                    }
                    if fp::quantified::refute_reflected(&commands, &exact_control, true)
                        .unwrap_or(false)
                    {
                        return Ok(Decision::Unsat);
                    }
                } else if !exact_first {
                    let commands = match &flattened {
                        Some(flattened) => flattened.commands.iter().collect::<Vec<_>>(),
                        None => self.levels.iter().flatten().collect::<Vec<_>>(),
                    };
                    #[allow(
                        clippy::disallowed_methods,
                        reason = "L: bounded untimed exact FP fallback; explicit caller deadlines use remaining time"
                    )]
                    let exact_control = match control.remaining() {
                        Some(left) => control.within(left),
                        None => control.within(std::time::Duration::from_secs(18)),
                    };
                    if fp::finite::abstraction::refute_exact(&commands, &exact_control)
                        .unwrap_or(false)
                    {
                        return Ok(Decision::Unsat);
                    }
                    if fp::finite::unused::refute(&commands, &exact_control).unwrap_or(false) {
                        return Ok(Decision::Unsat);
                    }
                }
                self.reason = Some(reason);
                Ok(Decision::Unknown)
            }
        }
    }

    fn serves_models(&self) -> bool {
        true
    }
    fn has_model(&self) -> bool {
        self.model.is_some()
    }
    fn model(&self, control: &CheckControl) -> Result<String, String> {
        control.poll().map_err(|e| format!("stopped: {e:?}"))?;
        Ok(self.model.as_ref().ok_or("no current sat model")?.0.clone())
    }
    fn values(&self, terms: &[Node<'_>], control: &CheckControl) -> Result<Vec<String>, String> {
        let (_, env) = self.model.as_ref().ok_or("no current sat model")?;
        terms
            .iter()
            .map(|term| {
                env.eval(&term.to_sexpr(), &HashMap::new(), control)
                    .map(|v| v.text())
            })
            .collect()
    }
}

#[cfg(test)]
#[test]
fn fp_literal_false_has_a_checked_original_occurrence() {
    for source in [
        "(assert false)",
        "(declare-const x Float32)(assert (fp.isZero x))(assert false)",
        "(assert (let ((p false)) p))(assert false)",
    ] {
        let mut driver = entry_tests::driver(source);
        let control = Rc::new(CheckControl::new(&CheckLimits::default()));
        assert!(driver.false_refutation(&control).unwrap());
        assert_eq!(driver.check(control).unwrap(), Decision::Unsat);
        assert!(!driver.has_model());
    }
}
