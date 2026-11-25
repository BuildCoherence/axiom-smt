use std::collections::{BTreeMap, BTreeSet};

use super::*;
use crate::engine::nfa::NfaBudget;

pub(super) const WORK: usize = 262_144;
const VARIABLES: usize = 256;
const OCCURRENCES: usize = 256;
const CONDITIONS: usize = 2048;
const DEPTH: usize = 12;
const MODELS: usize = 4;
const BUDGETS: LengthBudgets = LengthBudgets {
    automaton: NfaBudget::new(4096, 65_536, 1 << 20),
    branches: 2_000,
    witness_length: 256,
    witness_work: 65_536,
    cases: 256,
    recheck: super::super::super::original::ORIGINAL_WORK,
};

#[derive(Clone, Default, PartialEq, Eq, PartialOrd, Ord)]
struct Offset {
    lengths: BTreeMap<u32, u64>,
    literal: u64,
}

impl Offset {
    fn advance(&mut self, piece: &Piece) -> Option<()> {
        match piece {
            Piece::Var(var) => {
                let coefficient = self.lengths.entry(*var).or_default();
                *coefficient = coefficient.checked_add(1)?;
            }
            Piece::Word(word) => {
                self.literal = self.literal.checked_add(u64::try_from(word.len()).ok()?)?;
            }
        }
        Some(())
    }

    fn form(&self, names: &[Declaration]) -> Option<Form> {
        let mut parts = vec![Form::Sym("+".into()), Form::Num(self.literal.to_string())];
        for (&var, coefficient) in &self.lengths {
            let length = Form::List(vec![
                Form::Sym("str.len".into()),
                Form::Sym(names.get(var as usize)?.name.clone()),
            ]);
            parts.push(Form::List(vec![
                Form::Sym("*".into()),
                Form::Num(coefficient.to_string()),
                length,
            ]));
        }
        Some(Form::List(parts))
    }
}

fn conditions(
    names: &[Declaration],
    equations: &[(Vec<Piece>, Vec<Piece>)],
    forms: &[Form],
    control: &CheckControl,
) -> Option<Vec<Form>> {
    if names.len() > VARIABLES {
        return None;
    }
    let mut forbidden = vec![Vec::new(); names.len()];
    for form in forms {
        control.poll().ok()?;
        let Ok((name, expression, false)) = crate::engine::strings::binding::membership_input(form)
        else {
            continue;
        };
        let (middle, singleton) = match (expression.head(), expression.args()) {
            (Some("re.++"), Some([before, middle, after]))
                if before.sym_text() == Some("re.all") && after.sym_text() == Some("re.all") =>
            {
                (middle, false)
            }
            _ => (expression, true),
        };
        if let (Some("str.to_re"), Some([Form::Str(word)])) = (middle.head(), middle.args()) {
            if let [letter] = word.as_slice() {
                let variable = names.iter().position(|d| d.name == name)?;
                forbidden[variable].push((*letter, singleton));
            }
        }
    }
    let mut definitions = vec![Vec::new(); names.len()];
    for (left, right) in equations {
        control.poll().ok()?;
        for (whole, parts) in [(left, right), (right, left)] {
            if let [Piece::Var(var)] = whole.as_slice() {
                definitions.get_mut(*var as usize)?.push(parts.as_slice());
            }
        }
    }
    let mut distinct = BTreeSet::new();
    let mut disjoint = BTreeSet::new();
    for root in 0..names.len() {
        let mut pending = vec![(root, Offset::default(), vec![root])];
        let mut marks = Vec::new();
        let mut ranges = BTreeSet::new();
        let mut visits = 0;
        while let Some((var, offset, path)) = pending.pop() {
            control.poll().ok()?;
            if !forbidden[var].is_empty() {
                ranges.insert((offset.clone(), var));
            }
            visits += 1;
            if visits > OCCURRENCES {
                return None;
            }
            for parts in &definitions[var] {
                let mut offset = offset.clone();
                for piece in *parts {
                    control.poll().ok()?;
                    match piece {
                        Piece::Word(word) => {
                            for (index, &letter) in word.iter().enumerate() {
                                control.poll().ok()?;
                                if marks.len() >= OCCURRENCES {
                                    return None;
                                }
                                let mut at = offset.clone();
                                at.literal = at.literal.checked_add(index as u64)?;
                                marks.push((at, letter));
                            }
                        }
                        Piece::Var(next) => {
                            let next = usize::try_from(*next).ok()?;
                            if next >= names.len() {
                                return None;
                            }
                            if path.len() < DEPTH && !path.contains(&next) {
                                let mut path = path.clone();
                                path.push(next);
                                pending.push((next, offset.clone(), path));
                                if pending.len() > OCCURRENCES {
                                    return None;
                                }
                            }
                        }
                    }
                    offset.advance(piece)?;
                }
            }
        }
        for (at, letter) in &marks {
            for (start, var) in &ranges {
                control.poll().ok()?;
                for &(excluded, singleton) in &forbidden[*var] {
                    control.poll().ok()?;
                    if excluded != *letter {
                        continue;
                    }
                    let mut end = start.clone();
                    end.advance(&Piece::Var(*var as u32))?;
                    disjoint.insert((at.clone(), start.clone(), end, singleton.then_some(*var)));
                    if distinct.len() + disjoint.len() > CONDITIONS {
                        return None;
                    }
                }
            }
        }
        for (index, (left, letter)) in marks.iter().enumerate() {
            for (right, other) in &marks[..index] {
                control.poll().ok()?;
                if letter == other {
                    continue;
                }
                if left.lengths == right.lengths {
                    if left.literal == right.literal {
                        return Some(vec![Form::Sym("false".into())]);
                    }
                    continue;
                }
                let pair = if left < right {
                    (left.clone(), right.clone())
                } else {
                    (right.clone(), left.clone())
                };
                distinct.insert(pair);
                if distinct.len() + disjoint.len() > CONDITIONS {
                    return None;
                }
            }
        }
    }
    let mut result: Vec<Form> = distinct
        .into_iter()
        .map(|(left, right)| {
            Some(Form::List(vec![
                Form::Sym("not".into()),
                Form::List(vec![
                    Form::Sym("=".into()),
                    left.form(names)?,
                    right.form(names)?,
                ]),
            ]))
        })
        .collect::<Option<_>>()?;
    for (at, start, end, singleton) in disjoint {
        let mut parts = vec![Form::Sym("or".into())];
        if let Some(var) = singleton {
            parts.push(Form::List(vec![
                Form::Sym("not".into()),
                length_value(names.get(var)?, 1),
            ]));
        }
        parts.extend([
            Form::List(vec![
                Form::Sym("<".into()),
                at.form(names)?,
                start.form(names)?,
            ]),
            Form::List(vec![
                Form::Sym(">=".into()),
                at.form(names)?,
                end.form(names)?,
            ]),
        ]);
        result.push(Form::List(parts));
    }
    Some(result)
}

pub(super) fn recover(
    deferred: &Deferred,
    control: &Rc<CheckControl>,
    judge: &mut impl FnMut(Vec<(String, ConstantValue)>) -> OriginalVerdict,
) -> Option<Recovery> {
    let extra = conditions(
        &deferred.strings,
        &deferred.equations,
        &deferred.forms,
        control,
    )?;
    if extra.is_empty() {
        return None;
    }
    let mut declarations = deferred.strings.clone();
    declarations.extend_from_slice(&deferred.ints);
    let cache = RefCell::new(LengthCache::default());
    let last = RefCell::new(None);
    let problem = Problem {
        policy: deferred.policy,
        declarations,
        strings: deferred.strings.len(),
        ints: deferred.ints.len(),
        control,
        cache: &cache,
        last: &last,
    };
    let mut forms = deferred.forms.clone();
    forms.extend(extra);
    for _ in 0..MODELS {
        control.poll().ok()?;
        let Solve::Model(model) = problem.solve(forms.clone(), &BUDGETS) else {
            return None;
        };
        let lengths: Vec<u64> = model
            .values
            .get(..deferred.strings.len())?
            .iter()
            .map(|value| value.as_small().and_then(|n| u64::try_from(n).ok()))
            .collect::<Option<_>>()?;
        let input = FixedInput {
            lengths: &lengths,
            automata: &model.automata,
            constrained: &deferred.constrained,
            equations: &deferred.equations,
            fresh: &deferred.fresh,
        };
        if let Ok(words) = fixed_words(&input, &BUDGETS, control) {
            let values = deferred
                .strings
                .iter()
                .zip(words)
                .map(|(d, word)| (d.name.clone(), ConstantValue::Word(word)))
                .chain(
                    deferred
                        .ints
                        .iter()
                        .zip(model.values.get(deferred.strings.len()..)?)
                        .map(|(d, value)| (d.name.clone(), ConstantValue::Int(value.clone()))),
                )
                .collect();
            match judge(values) {
                OriginalVerdict::True => return Some(Recovery::Sat),
                OriginalVerdict::Stopped(reason) => return Some(Recovery::Stopped(reason)),
                OriginalVerdict::Vetoed(_) => {}
            }
        }
        forms.push(excluded_lengths(&deferred.strings, &lengths));
    }
    None
}

#[cfg(test)]
#[path = "boolean_positions_tests.rs"]
mod tests;
