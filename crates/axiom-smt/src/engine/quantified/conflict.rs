//! Bounded conflict, unit-propagation and E-matching proposals from the saved ground model.
//!
//! Equal classes and explicit disequalities guide tuple selection; unmerged
//! classes alone establish no disequality. Proposals use ordinary instance
//! admission and confer no authority to publish either answer.

use super::*;
use crate::term::Declaration;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Value {
    Bool(bool),
    Class(u32),
}
pub(crate) type State = Vec<Option<Value>>;

fn first_unbound(state: &State, control: &CheckControl) -> Result<Option<usize>, Incomplete> {
    for (index, value) in state.iter().enumerate() {
        control.poll().map_err(Incomplete::Stopped)?;
        if value.is_none() {
            return Ok(Some(index));
        }
    }
    Ok(None)
}
mod ematch;
mod model;
mod search;
pub(crate) use model::{Interpretation, Model};
use search::{propagating, Search};

fn copied<T: Copy>(values: &[T], control: &CheckControl) -> Result<Vec<T>, Incomplete> {
    let mut out = Vec::new();
    reserve(&mut out, values.len(), control)?;
    for &value in values {
        control.poll().map_err(Incomplete::Stopped)?;
        out.push(value);
    }
    Ok(out)
}
fn push<T>(out: &mut Vec<T>, value: T, control: &CheckControl) -> Result<(), Incomplete> {
    control.poll().map_err(Incomplete::Stopped)?;
    out.try_reserve(1).map_err(|_| memory_stop(control))?;
    out.push(value);
    Ok(())
}
fn append<T>(
    out: &mut Vec<T>,
    mut values: Vec<T>,
    control: &CheckControl,
) -> Result<(), Incomplete> {
    control.poll().map_err(Incomplete::Stopped)?;
    out.try_reserve(values.len())
        .map_err(|_| memory_stop(control))?;
    out.append(&mut values);
    Ok(())
}
fn single<T>(value: T, control: &CheckControl) -> Result<Vec<T>, Incomplete> {
    let mut out = Vec::new();
    push(&mut out, value, control)?;
    Ok(out)
}

fn representatives<'a>(
    formulas: impl Iterator<Item = &'a Formula>,
    model: &Model,
    control: &CheckControl,
) -> Result<HashMap<(Sort, Value), &'a Formula>, Incomplete> {
    let mut representatives = HashMap::new();
    let mut evaluation = model::Evaluation::new(model, control);
    let empty = Vec::new();
    let mut stack = Vec::new();
    for f in formulas {
        push(&mut stack, (f, false), control)?;
    }
    stack.reverse();
    let atomic = |f: &Formula| {
        matches!(f, Formula::Witness { .. })
            || matches!(f,Formula::Ground{arguments,..} if arguments.is_empty())
    };
    while let Some((f, visited)) = stack.pop() {
        control.poll().map_err(Incomplete::Stopped)?;
        if !visited {
            if let Formula::Ground { arguments, .. } = f {
                if !arguments.is_empty() {
                    push(&mut stack, (f, true), control)?;
                    for a in arguments.iter().rev() {
                        push(&mut stack, (a, false), control)?;
                    }
                    continue;
                }
            }
        }
        let sort = match f {
            Formula::Ground { sort, .. } | Formula::Witness { sort, .. } => Some(*sort),
            _ => None,
        };
        if let (Some(sort), Some(v)) = (sort, evaluation.eval(f, &empty)?) {
            representatives
                .try_reserve(1)
                .map_err(|_| memory_stop(control))?;
            let old = representatives.entry((sort, v)).or_insert(f);
            if atomic(f) && !atomic(old) {
                *old = f;
            }
        }
    }
    Ok(representatives)
}

/// The instances a model-guided sweep may select.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Guidance {
    /// False instances, then, when there is none, clauses with one unknown literal.
    Conflicts,
    /// False instances only.
    Falsifying,
    /// Clauses with one unknown literal only.
    Propagating,
}

/// The classes of `representatives` by sort, Boolean values first, then classes in order.
fn class_domains(
    representatives: &HashMap<(Sort, Value), &Formula>,
    control: &CheckControl,
) -> Result<HashMap<Sort, Vec<Value>>, Incomplete> {
    let mut domains: HashMap<Sort, Vec<Value>> = HashMap::new();
    for &(sort, v) in representatives.keys() {
        control.poll().map_err(Incomplete::Stopped)?;
        domains.try_reserve(1).map_err(|_| memory_stop(control))?;
        push(domains.entry(sort).or_default(), v, control)?;
    }
    for values in domains.values_mut() {
        control.poll().map_err(Incomplete::Stopped)?;
        values.sort_unstable_by_key(|v| match v {
            Value::Bool(b) => (0, u32::from(*b)),
            Value::Class(c) => (1, *c),
        });
    }
    Ok(domains)
}

/// The value of every variable of `state`, or `None` while one is unbound.
fn complete_binding(
    state: &State,
    control: &CheckControl,
) -> Result<Option<Vec<Value>>, Incomplete> {
    let mut binding = Vec::new();
    reserve(&mut binding, state.len(), control)?;
    for v in state {
        control.poll().map_err(Incomplete::Stopped)?;
        let Some(v) = v else {
            return Ok(None);
        };
        binding.push(*v);
    }
    Ok(Some(binding))
}

/// The instance tuple of a complete `state`, outermost binder first, each value written as the
/// representative of its class; `None` when a class has no closed representative of its sort.
fn represented(
    binders: &[Sort],
    state: &State,
    representatives: &HashMap<(Sort, Value), &Formula>,
    control: &CheckControl,
) -> Result<Option<Vec<Formula>>, Incomplete> {
    let mut tuple = Vec::new();
    reserve(&mut tuple, binders.len(), control)?;
    for (sort, b) in binders.iter().zip(state.iter().rev()) {
        control.poll().map_err(Incomplete::Stopped)?;
        let Some(f) = b.and_then(|b| representatives.get(&(*sort, b))) else {
            return Ok(None);
        };
        let actual = match f {
            Formula::Ground { sort, .. } | Formula::Witness { sort, .. } => Some(*sort),
            _ => None,
        };
        if actual != Some(*sort) || !closed_with(f, control)? {
            return Ok(None);
        }
        tuple.push(f.copy_with(control)?);
    }
    Ok(Some(tuple))
}

impl Lowering {
    /// Search each active atom first for false instances, then for clauses with
    /// one unknown literal. Each atom/pass gets `effort` join steps; the selected
    /// batch has the same bound. The caller shares its cumulative lemma ceiling
    /// and stop control with ordinary matching and enumeration.
    #[cfg(test)]
    pub(crate) fn conflict_instances(
        &mut self,
        model: &Model,
        budget: usize,
        effort: usize,
        control: &CheckControl,
    ) -> Result<usize, Incomplete> {
        self.guided_instances(model, Guidance::Conflicts, budget, effort, control)
    }

    /// The instances of one model-guided sweep that `guidance` admits, as
    /// [`Self::conflict_instances`] selects them.
    #[cfg(any(test, feature = "certify"))]
    pub(crate) fn guided_instances(
        &mut self,
        model: &Model,
        guidance: Guidance,
        budget: usize,
        effort: usize,
        control: &CheckControl,
    ) -> Result<usize, Incomplete> {
        self.skolemize_all(control)?;
        self.select_guided_instances(model, &[], guidance, budget, effort, control)
    }

    /// The Boolean constants and the witnesses: the leaves whose classes the saved model names
    /// besides those of the roots and lemmas.
    fn model_leaves(&self, control: &CheckControl) -> Result<Vec<Formula>, Incomplete> {
        let mut leaves = Vec::new();
        reserve(&mut leaves, self.witnesses.len() + 2, control)?;
        for value in [false, true] {
            leaves.push(Formula::Ground {
                operator: Operator::BoolConst(value),
                sort: self.bool_sort,
                arguments: Box::new([]),
            });
        }
        for (i, &sort) in self.witnesses.iter().enumerate() {
            control.poll().map_err(Incomplete::Stopped)?;
            leaves.push(Formula::Witness {
                symbol: described(i),
                sort,
            });
        }
        Ok(leaves)
    }

    pub(crate) fn activate_false_atoms(
        &mut self,
        model: &Model,
        control: &CheckControl,
    ) -> Result<(), Incomplete> {
        control.poll().map_err(Incomplete::Stopped)?;
        for i in 0..self.atoms.len() {
            control.poll().map_err(Incomplete::Stopped)?;
            if model.atoms.get(i) == Some(&Some(Value::Bool(false))) && !self.atoms[i].skolemized {
                self.skolemize_with(AtomId(described(i)), control)?;
            }
        }
        Ok(())
    }

    pub(crate) fn select_conflict_instances(
        &mut self,
        model: &Model,
        probes: &[Formula],
        budget: usize,
        effort: usize,
        control: &CheckControl,
    ) -> Result<usize, Incomplete> {
        self.select_guided_instances(model, probes, Guidance::Conflicts, budget, effort, control)
    }

    fn select_guided_instances(
        &mut self,
        model: &Model,
        probes: &[Formula],
        guidance: Guidance,
        budget: usize,
        effort: usize,
        control: &CheckControl,
    ) -> Result<usize, Incomplete> {
        let leaves = self.model_leaves(control)?;
        let representatives = representatives(
            leaves
                .iter()
                .chain(&self.roots)
                .chain(&self.lemmas)
                .chain(probes),
            model,
            control,
        )?;
        let domains = class_domains(&representatives, control)?;
        let mut selected = Vec::new();
        let mut selected_bindings = HashSet::new();
        for (propagation, fresh) in [(false, false), (true, false), (true, true)] {
            control.poll().map_err(Incomplete::Stopped)?;
            if fresh && (model.has_interpretation() || self.observed_candidates) {
                break;
            }
            if propagation && guidance == Guidance::Falsifying
                || !propagation && guidance == Guidance::Propagating
            {
                continue;
            }
            'atoms: for (i, entry) in self.atoms.iter().enumerate() {
                control.poll().map_err(Incomplete::Stopped)?;
                if model.atoms.get(i) != Some(&Some(Value::Bool(true))) {
                    continue;
                }
                let mut search = Search {
                    model,
                    evaluation: model::Evaluation::new(model, control),
                    domains: &domains,
                    remaining: effort,
                    observed: self.observed_candidates,
                    depth: 0,
                    control,
                };
                let mut empty = Vec::new();
                reserve(&mut empty, entry.binders.len(), control)?;
                empty.resize(entry.binders.len(), None);
                let states = if propagation {
                    search.propagation_states_with_arguments(&entry.body, empty, fresh)?
                } else {
                    search.seek(&entry.body, false, empty)?
                };
                let mut completed = Vec::new();
                for state in states {
                    control.poll().map_err(Incomplete::Stopped)?;
                    let fresh = fresh && first_unbound(&state, control)?.is_none();
                    for state in search.complete(state, &entry.binders)? {
                        push(&mut completed, (state, fresh), control)?;
                    }
                }
                let literals =
                    if propagation && !completed.is_empty() && !model.has_interpretation() {
                        search::validation_literals(&entry.body, control)?
                    } else {
                        None
                    };
                for (state, fresh) in completed {
                    control.poll().map_err(Incomplete::Stopped)?;
                    let valid = first_unbound(&state, control)?.is_none();
                    let useful = if let Some(literals) = &literals {
                        search::clause_unknowns(model, literals, &state, control)?
                            .is_some_and(|unknown| unknown <= 1)
                            || fresh
                                && search::clause_unknowns_with_fresh(
                                    model, literals, &state, true, control,
                                )?
                                .is_some_and(|unknown| unknown <= 1)
                                && search::evidenced_bindings(model, literals, &state, control)?
                    } else {
                        model.eval(&entry.body, &state, control)? == Some(Value::Bool(false))
                            || propagation && propagating(model, &entry.body, &state, control)?
                    };
                    if !valid || !useful {
                        continue;
                    }
                    let Some(binding) = complete_binding(&state, control)? else {
                        continue;
                    };
                    let key = (i, binding);
                    if selected_bindings.contains(&key) {
                        continue;
                    }
                    let Some(tuple) =
                        represented(&entry.binders, &state, &representatives, control)?
                    else {
                        continue;
                    };
                    if !entry.instances.contains(tuple.as_slice()) {
                        selected_bindings
                            .try_reserve(1)
                            .map_err(|_| memory_stop(control))?;
                        selected_bindings.insert(key);
                        push(&mut selected, (AtomId(described(i)), tuple), control)?;
                        if selected.len() >= effort {
                            break 'atoms;
                        }
                    }
                }
            }
            if !selected.is_empty() {
                break;
            }
        }
        let before = self.instances;
        for (atom, tuple) in selected {
            control.poll().map_err(Incomplete::Stopped)?;
            match self.instantiate_with(atom, &tuple, budget, control) {
                Ok(()) => {}
                Err(Incomplete::Budget) => break,
                Err(e) => return Err(e),
            }
        }
        Ok(self.instances - before)
    }
}

#[cfg(test)]
mod tests;
