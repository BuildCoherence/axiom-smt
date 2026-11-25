use super::*;

#[derive(Clone, Copy)]
pub(super) enum Search {
    Checked,
    Model,
}

impl Search {
    pub(super) fn solve(
        self,
        payload: Cnf<'_>,
        frozen: &[Var],
        control: &CheckControl,
        polls: Option<u64>,
        #[cfg(test)] progress: fn(&'static str),
    ) -> TerminalResult {
        match self {
            Self::Checked => solve_cnf(
                payload,
                frozen,
                control,
                polls,
                #[cfg(test)]
                Fault::None,
                #[cfg(test)]
                progress,
            ),
            Self::Model => solve_model(payload, frozen, control, polls),
        }
    }
}

/// A model proposal has no refutation authority; reconstructed values must pass original-clause
/// checks and the consumer's independent evaluation.
pub(crate) fn propose(
    accepted: &AcceptedBitBlast<u32>,
    payload: &BitBlast<u32>,
    frozen: &[Var],
    elimination: Elimination,
    control: &CheckControl,
) -> Result<Option<Vec<LBool>>, Reason> {
    poll(control)?;
    if !accepted.matches(payload) {
        return Err(rejected());
    }
    let result = match eliminates(elimination, payload.clauses.len()) {
        Elimination::Run | Elimination::Bounded => solve_bve_using(
            payload,
            frozen,
            eliminated_search_polls(elimination),
            control,
            Search::Model,
            #[cfg(test)]
            BveFault::None,
            #[cfg(test)]
            |_| {},
        ),
        Elimination::Skip => solve_model(payload.into(), frozen, control, None),
    };
    poll(control)?;
    match result.outcome {
        Outcome::Sat(model) => Ok(Some(model)),
        Outcome::Unknown(Reason::Incomplete) | Outcome::CheckedUnsat => Ok(None),
        Outcome::Unknown(reason) => Err(reason),
    }
}

fn solve_model(
    payload: Cnf<'_>,
    frozen: &[Var],
    control: &CheckControl,
    polls: Option<u64>,
) -> TerminalResult {
    let mut result = unknown_terminal(Reason::Incomplete, 0);
    let outcome = (|| {
        let mut solver = Solver::new_with_certificate(
            super::super::super::theory::NoTheory,
            sat::certificate::UnplacedSink,
        );
        for _ in 0..payload.num_vars {
            poll(control)?;
            solver.new_var();
        }
        for &variable in frozen {
            poll(control)?;
            if variable.0 >= payload.num_vars {
                return Err(rejected());
            }
            solver.freeze_var(variable);
        }
        for clause in payload.clauses {
            let mut literals = buffer(clause.len(), control)?;
            for literal in clause {
                poll(control)?;
                if literal.variable >= payload.num_vars {
                    return Err(rejected());
                }
                literals.push(Var(literal.variable).lit(!literal.positive));
            }
            solver.add_clause(&literals);
        }
        if !payload.excluded.is_empty()
            && !solver
                .exclude_eliminated_variables(payload.excluded, control)
                .map_err(Reason::Stopped)?
        {
            return Err(Reason::Incomplete);
        }
        let mut left = polls;
        result.search_started = true;
        let answer = solver.solve(&[], &mut || {
            control.poll().is_err()
                || match left.as_mut() {
                    Some(0) => {
                        result.capped = true;
                        true
                    }
                    Some(left) => {
                        *left -= 1;
                        false
                    }
                    None => false,
                }
        });
        #[cfg(test)]
        {
            result.decisions = solver.stats().decisions;
            result.conflicts = solver.stats().conflicts;
        }
        poll(control)?;
        if answer != SolveResult::Sat {
            return Err(Reason::Incomplete);
        }
        let mut model = buffer(payload.num_vars as usize, control)?;
        for variable in 0..payload.num_vars {
            poll(control)?;
            model.push(solver.model_value(Var(variable).pos()));
        }
        Ok(Outcome::Sat(model))
    })();
    result.outcome = outcome.unwrap_or_else(Outcome::Unknown);
    result
}
