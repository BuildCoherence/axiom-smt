use super::*;
use crate::engine::strings::length::fixed::{fixed_words, FixedInput};
use crate::engine::strings::{stab, Builder, RegExpr};

pub(super) fn propose(lowered: &Lowered, control: &Rc<CheckControl>) -> Option<Recovery> {
    if lowered.declarations.len() != 2
        || lowered
            .declarations
            .iter()
            .any(|d| d.sort.sym_text() != Some("String"))
    {
        return None;
    }
    let Problem::Equations(system) = problem_of(lowered).ok()? else {
        return None;
    };
    if system.equations.len() != 1 || !system.memberships.is_empty() {
        return None;
    }
    let local = Rc::new(control.within_work(WORK));
    let equation = &system.equations[0];
    let convert = |pieces: &[stab::Piece]| {
        pieces
            .iter()
            .map(|piece| match piece {
                stab::Piece::Var(variable) => crate::engine::strings::length::Piece::Var(*variable),
                stab::Piece::Lit(word) => crate::engine::strings::length::Piece::Word(word.clone()),
            })
            .collect()
    };
    let equations = vec![(convert(&equation.lhs), convert(&equation.rhs))];
    let universal = Builder::new(STAB_BUDGET)
        .build(&RegExpr::All, &local)
        .ok()?
        .into_nfa();
    let automata = [universal.clone(), universal];
    let mut tried = 0;
    for total in 0..=SEED_LENGTH {
        for first in 0..=total {
            tried += 1;
            if tried > MODELS {
                return None;
            }
            let lengths = [first as u64, (total - first) as u64];
            let input = FixedInput {
                lengths: &lengths,
                automata: &automata,
                constrained: &[false, false],
                equations: &equations,
                fresh: &[],
            };
            #[allow(unused_mut, reason = "Only a planted-model build changes the words.")]
            if let Ok(mut words) = fixed_words(&input, &LENGTH_BUDGETS, &local) {
                #[cfg(any(test, feature = "test-panic-injection"))]
                plant(&mut words);
                let values: Vec<_> = words.into_iter().map(ConstantValue::Word).collect();
                if publish_sat(lowered, &values, &local) == ScriptAnswer::Sat {
                    control.propagate_stop(&local).ok()?;
                    return (!local.work_exhausted()).then_some(Recovery::Sat);
                }
            }
            if local.poll().is_err() {
                control.propagate_stop(&local).ok()?;
                return control.poll().err().map(Recovery::Stopped);
            }
        }
    }
    control.propagate_stop(&local).ok()?;
    None
}
