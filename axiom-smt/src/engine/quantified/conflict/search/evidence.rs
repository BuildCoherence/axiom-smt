use super::*;

pub(super) const WORK_PARTS: usize = 2;

impl<'a> Search<'a> {
    pub(super) fn argument_evidence(
        &mut self,
        literal: &'a Formula,
        state: &State,
        reserved: usize,
    ) -> Result<Vec<State>, Incomplete> {
        self.control.poll().map_err(Incomplete::Stopped)?;
        let available = self.remaining.saturating_sub(reserved);
        if available == 0 {
            return Ok(Vec::new());
        }
        self.remaining = available;
        let result = self.argument_evidence_inner(literal, state);
        self.remaining += reserved;
        result
    }

    fn argument_evidence_inner(
        &mut self,
        literal: &'a Formula,
        state: &State,
    ) -> Result<Vec<State>, Incomplete> {
        let Formula::Ground { arguments, .. } = literal else {
            return Ok(Vec::new());
        };
        let mut pending = Vec::new();
        for argument in arguments.iter().rev() {
            push(&mut pending, (argument, 1), self.control)?;
        }
        let mut patterns = Vec::new();
        while let Some((formula, depth)) = pending.pop() {
            self.control.poll().map_err(Incomplete::Stopped)?;
            if depth >= MAX_DEPTH {
                return Ok(Vec::new());
            }
            if let Formula::Ground {
                operator,
                arguments,
                ..
            } = formula
            {
                if let Operator::Apply(declaration) = operator {
                    if !arguments.is_empty()
                        && self.model.apps.contains_key(declaration)
                        && binds_unbound(formula, state, self.control)?
                    {
                        let cost = self.match_cost(formula, state)?;
                        if cost > 0 {
                            let order = patterns.len();
                            push(&mut patterns, (cost, order, formula), self.control)?;
                        }
                    }
                }
                for argument in arguments.iter().rev() {
                    push(&mut pending, (argument, depth + 1), self.control)?;
                }
            }
        }
        patterns.sort_unstable_by_key(|&(cost, order, _)| (cost, order));
        let mut pending = single(copied(state, self.control)?, self.control)?;
        let mut seen = HashSet::new();
        seen.try_reserve(1).map_err(|_| memory_stop(self.control))?;
        seen.insert(copied(state, self.control)?);
        let mut out = Vec::new();
        let mut next = 0;
        while next < pending.len() {
            if self.remaining == 0 {
                break;
            }
            let state = copied(&pending[next], self.control)?;
            next += 1;
            for &(_, _, pattern) in &patterns {
                if !self.tick()? {
                    break;
                }
                if !uf_bindings(self.model, pattern, &state, self.control)? {
                    continue;
                }
                let before = copied(&state, self.control)?;
                for (matched, _) in self.values(pattern, before, None)? {
                    seen.try_reserve(1).map_err(|_| memory_stop(self.control))?;
                    if !seen.insert(copied(&matched, self.control)?) {
                        continue;
                    }
                    if first_unbound(&matched, self.control)?.is_none() {
                        push(&mut out, matched, self.control)?;
                    } else {
                        push(&mut pending, matched, self.control)?;
                    }
                }
            }
        }
        Ok(out)
    }
}

fn uf_bindings(
    model: &Model,
    formula: &Formula,
    state: &State,
    control: &CheckControl,
) -> Result<bool, Incomplete> {
    let mut pending = single((formula, 0), control)?;
    let mut unbound = false;
    while let Some((formula, depth)) = pending.pop() {
        control.poll().map_err(Incomplete::Stopped)?;
        if depth >= MAX_DEPTH || model.interpreted(formula) {
            return Ok(false);
        }
        match formula {
            Formula::Bound { index, .. }
                if state.get(*index as usize).is_some_and(Option::is_none) =>
            {
                unbound = true;
            }
            Formula::Ground {
                operator: Operator::Apply(_),
                arguments,
                ..
            } if !arguments.is_empty() => {
                for argument in arguments {
                    push(&mut pending, (argument, depth + 1), control)?;
                }
            }
            _ if model.eval(formula, state, control)?.is_some() => {}
            _ => return Ok(false),
        }
    }
    Ok(unbound)
}

fn binds_unbound(
    formula: &Formula,
    state: &State,
    control: &CheckControl,
) -> Result<bool, Incomplete> {
    let mut pending = single((formula, 0), control)?;
    while let Some((formula, depth)) = pending.pop() {
        control.poll().map_err(Incomplete::Stopped)?;
        if depth >= MAX_DEPTH {
            return Ok(false);
        }
        match formula {
            Formula::Bound { index, .. }
                if state.get(*index as usize).is_some_and(Option::is_none) =>
            {
                return Ok(true);
            }
            Formula::Ground { arguments, .. } => {
                for argument in arguments {
                    push(&mut pending, (argument, depth + 1), control)?;
                }
            }
            _ => {}
        }
    }
    Ok(false)
}

pub(super) fn uf_argument(
    model: &Model,
    formula: &Formula,
    state: &State,
    control: &CheckControl,
) -> Result<bool, Incomplete> {
    let mut pending = single((formula, 0), control)?;
    while let Some((formula, depth)) = pending.pop() {
        control.poll().map_err(Incomplete::Stopped)?;
        if depth >= MAX_DEPTH || model.interpreted(formula) {
            return Ok(false);
        }
        match formula {
            Formula::Ground {
                operator: Operator::Apply(_),
                arguments,
                ..
            } if !arguments.is_empty() => {
                for argument in arguments {
                    push(&mut pending, (argument, depth + 1), control)?;
                }
            }
            _ if model.eval(formula, state, control)?.is_some() => {}
            _ => return Ok(false),
        }
    }
    Ok(true)
}

pub(super) fn bindings(
    model: &Model,
    literals: &[(&Formula, bool)],
    state: &State,
    control: &CheckControl,
) -> Result<bool, Incomplete> {
    let mut covered = Vec::new();
    reserve(&mut covered, state.len(), control)?;
    covered.resize(state.len(), false);
    let mut pending = Vec::new();
    for &(literal, _) in literals {
        push(&mut pending, (literal, 0), control)?;
    }
    while let Some((formula, depth)) = pending.pop() {
        control.poll().map_err(Incomplete::Stopped)?;
        if depth >= MAX_DEPTH {
            return Ok(false);
        }
        if let Formula::Ground {
            operator,
            arguments,
            ..
        } = formula
        {
            if matches!(operator, Operator::Apply(_))
                && !arguments.is_empty()
                && model.eval(formula, state, control)?.is_some()
            {
                let mut operands = single((formula, depth), control)?;
                while let Some((operand, depth)) = operands.pop() {
                    control.poll().map_err(Incomplete::Stopped)?;
                    if depth >= MAX_DEPTH {
                        return Ok(false);
                    }
                    match operand {
                        Formula::Bound { index, .. } => {
                            if let Some(slot) = covered.get_mut(*index as usize) {
                                *slot = true;
                            }
                        }
                        Formula::Ground {
                            operator: Operator::Apply(_),
                            arguments,
                            ..
                        } => {
                            for argument in arguments {
                                push(&mut operands, (argument, depth + 1), control)?;
                            }
                        }
                        _ => {}
                    }
                }
            }
            for argument in arguments {
                push(&mut pending, (argument, depth + 1), control)?;
            }
        }
    }
    Ok(covered.into_iter().all(|covered| covered))
}
