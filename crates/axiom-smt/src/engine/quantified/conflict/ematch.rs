//! E-matching modulo the saved ground model.
//!
//! An active atom's inferred trigger groups are matched against the model's application rows:
//! a pattern application meets the rows of its head, an argument meets the rows whose value is
//! the argument's class, and a variable binds the class it meets. A complete binding names one
//! instance per tuple of classes, written with the representative term of each class. Matching
//! through classes finds the instances that syntactic trigger matching misses when the ground
//! problem equates a trigger's argument with another application.
//!
//! The selection is a proposal like any other: every instance of an atom is valid, so it confers
//! no answer authority. An instance whose body is already true under the model is skipped; it
//! cannot change the model.

use super::*;

impl Lowering {
    /// Up to `effort` new E-matched instances of the atoms true under `model`, taken in turns,
    /// one per atom in each turn, so that no atom's matches starve the others. Each atom's join
    /// spends at most `effort` steps. The caller shares its cumulative lemma ceiling `budget`.
    /// The observed-candidates policy of a bounded probe E-matches nothing: it proposes only
    /// observed operands.
    #[cfg(any(test, feature = "certify"))]
    pub(crate) fn ematch_instances(
        &mut self,
        model: &Model,
        budget: usize,
        effort: usize,
        control: &CheckControl,
    ) -> Result<usize, Incomplete> {
        if self.observed_candidates {
            return Ok(0);
        }
        self.skolemize_all(control)?;
        for i in 0..self.atoms.len() {
            control.poll().map_err(Incomplete::Stopped)?;
            if model.atoms.get(i) == Some(&Some(Value::Bool(true)))
                && self.atoms[i].triggers.is_none()
            {
                let width = self.atoms[i].binders.len();
                let inferred = triggers(width, &self.atoms[i].body, control)?;
                self.atoms[i].triggers = Some(inferred);
            }
        }
        let leaves = self.model_leaves(control)?;
        let representatives = representatives(
            leaves.iter().chain(&self.roots).chain(&self.lemmas),
            model,
            control,
        )?;
        let domains = class_domains(&representatives, control)?;
        // (turn, atom, tuple): the turn is the instance's position among its atom's matches.
        let mut selected = Vec::new();
        for (i, entry) in self.atoms.iter().enumerate() {
            control.poll().map_err(Incomplete::Stopped)?;
            if model.atoms.get(i) != Some(&Some(Value::Bool(true))) {
                continue;
            }
            let Some(groups) = entry.triggers.as_ref() else {
                continue;
            };
            let width = entry.binders.len();
            let mut search = Search {
                model,
                evaluation: model::Evaluation::new(model, control),
                domains: &domains,
                remaining: effort,
                observed: self.observed_candidates,
                depth: 0,
                control,
            };
            let mut bindings = HashSet::new();
            let mut turn = 0;
            'groups: for group in groups {
                let mut unbound = Vec::new();
                reserve(&mut unbound, width, control)?;
                unbound.resize(width, None);
                let mut states = single(unbound, control)?;
                for pattern in group {
                    let mut next = Vec::new();
                    for state in states {
                        for (state, _) in search.values(pattern, state, None)? {
                            push(&mut next, state, control)?;
                        }
                    }
                    states = next;
                    if states.is_empty() {
                        break;
                    }
                }
                for state in states {
                    control.poll().map_err(Incomplete::Stopped)?;
                    let Some(binding) = complete_binding(&state, control)? else {
                        continue;
                    };
                    if bindings.contains(&binding)
                        || model.eval(&entry.body, &state, control)? == Some(Value::Bool(true))
                    {
                        continue;
                    }
                    let Some(tuple) =
                        represented(&entry.binders, &state, &representatives, control)?
                    else {
                        continue;
                    };
                    if entry.instances.contains(tuple.as_slice()) {
                        continue;
                    }
                    bindings.try_reserve(1).map_err(|_| memory_stop(control))?;
                    bindings.insert(binding);
                    push(&mut selected, (turn, AtomId(described(i)), tuple), control)?;
                    turn += 1;
                    if turn >= effort {
                        break 'groups;
                    }
                }
            }
        }
        selected.sort_by_key(|&(turn, atom, _)| (turn, atom.0));
        selected.truncate(effort);
        let before = self.instances;
        for (_, atom, tuple) in selected {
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
