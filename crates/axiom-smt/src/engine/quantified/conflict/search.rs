use super::*;

mod evidence;

pub(super) struct Search<'a> {
    pub(super) model: &'a Model,
    pub(super) evaluation: super::model::Evaluation<'a, 'a>,
    pub(super) domains: &'a HashMap<Sort, Vec<Value>>,
    pub(super) remaining: usize,
    pub(super) observed: bool,
    pub(super) depth: usize,
    pub(super) control: &'a CheckControl,
}
impl<'a> Search<'a> {
    pub(super) fn complete(
        &mut self,
        state: State,
        binders: &[Sort],
    ) -> Result<Vec<State>, Incomplete> {
        // Continuation frames preserve depth-first selection without recursion
        // proportional to the number of binders.
        let mut pending = single((state, 0), self.control)?;
        let mut out = Vec::new();
        while let Some((state, next)) = pending.pop() {
            self.control.poll().map_err(Incomplete::Stopped)?;
            let Some(i) = first_unbound(&state, self.control)? else {
                push(&mut out, state, self.control)?;
                continue;
            };
            let Some(domain) = self.domains.get(&binders[binders.len() - 1 - i]) else {
                continue;
            };
            let Some(&v) = domain.get(next) else {
                continue;
            };
            if !self.tick()? {
                break;
            }
            let mut child = copied(&state, self.control)?;
            child[i] = Some(v);
            push(&mut pending, (state, next + 1), self.control)?;
            push(&mut pending, (child, 0), self.control)?;
        }
        Ok(out)
    }
    fn tick(&mut self) -> Result<bool, Incomplete> {
        self.control.poll().map_err(Incomplete::Stopped)?;
        if self.remaining == 0 {
            return Ok(false);
        }
        self.remaining -= 1;
        Ok(true)
    }
    pub(super) fn values(
        &mut self,
        f: &'a Formula,
        state: State,
        target: Option<Value>,
    ) -> Result<Vec<(State, Value)>, Incomplete> {
        if self.depth >= MAX_DEPTH {
            return Ok(Vec::new());
        }
        self.depth += 1;
        let result = self.values_inner(f, state, target);
        self.depth -= 1;
        result
    }
    fn values_inner(
        &mut self,
        f: &'a Formula,
        mut state: State,
        target: Option<Value>,
    ) -> Result<Vec<(State, Value)>, Incomplete> {
        if !self.tick()? {
            return Ok(Vec::new());
        }
        let value = self.evaluation.eval(f, &state)?;
        if let Some(v) = value {
            return if target.is_none_or(|t| t == v) {
                single((state, v), self.control)
            } else {
                Ok(Vec::new())
            };
        }
        match f {
            Formula::Bound { index, sort } => {
                let i = *index as usize;
                if i >= state.len() {
                    return Ok(Vec::new());
                }
                if let Some(v) = state[i] {
                    return if target.is_none_or(|t| t == v) {
                        single((state, v), self.control)
                    } else {
                        Ok(Vec::new())
                    };
                }
                if let Some(value) = target {
                    if !self.tick()? {
                        return Ok(Vec::new());
                    }
                    state[i] = Some(value);
                    return single((state, value), self.control);
                }
                let domain = self.domains.get(sort).map_or(&[][..], Vec::as_slice);
                let mut out = Vec::new();
                for &v in domain {
                    if !self.tick()? {
                        break;
                    }
                    let mut s = copied(&state, self.control)?;
                    s[i] = Some(v);
                    push(&mut out, (s, v), self.control)?;
                }
                Ok(out)
            }
            Formula::Ground {
                operator: Operator::Apply(d),
                arguments,
                ..
            } => {
                if self.model.interpreted(f) {
                    return self.interpreted_values(f, state, target);
                }
                let Some(rows) = self.model.apps.get(d) else {
                    return Ok(Vec::new());
                };
                let mut known = Vec::new();
                reserve(&mut known, arguments.len(), self.control)?;
                for argument in arguments {
                    push(
                        &mut known,
                        self.evaluation.eval(argument, &state)?,
                        self.control,
                    )?;
                }
                let candidates = self
                    .model
                    .candidate_rows(*d, target, &known, self.control)?;
                let mut out = Vec::new();
                let count = candidates.map_or(rows.len(), <[usize]>::len);
                let mut states = Vec::new();
                let mut next = Vec::new();
                for position in 0..count {
                    if !self.tick()? {
                        break;
                    }
                    let index = candidates.map_or(position, |indices| indices[position]);
                    let row = &rows[index];
                    if target.is_some_and(|t| t != row.value)
                        || row.args.len() != arguments.len()
                        || known
                            .iter()
                            .zip(&row.args)
                            .any(|(known, value)| known.is_some_and(|known| known != *value))
                    {
                        continue;
                    }
                    let initial = if position + 1 == count {
                        std::mem::take(&mut state)
                    } else {
                        copied(&state, self.control)?
                    };
                    push(&mut states, initial, self.control)?;
                    for ((arg, v), &known) in arguments.iter().zip(&row.args).zip(&known) {
                        self.control.poll().map_err(Incomplete::Stopped)?;
                        if self.depth >= MAX_DEPTH {
                            states.clear();
                            break;
                        }
                        // The row filter checked known operands. A bare variable
                        // can match at most once per state. Neither case needs
                        // to copy a binding vector or branch the search.
                        if known.is_some() {
                            let kept = states.len().min(self.remaining);
                            self.remaining -= kept;
                            states.truncate(kept);
                            continue;
                        }
                        if let Formula::Bound { index, .. } = arg {
                            self.bind_column(&mut states, *index as usize, *v)?;
                            if states.is_empty() {
                                break;
                            }
                            continue;
                        }
                        for s in states.drain(..) {
                            self.control.poll().map_err(Incomplete::Stopped)?;
                            for (s, _) in self.values(arg, s, Some(*v))? {
                                push(&mut next, s, self.control)?;
                            }
                        }
                        std::mem::swap(&mut states, &mut next);
                        if states.is_empty() {
                            break;
                        }
                    }
                    for s in states.drain(..) {
                        push(&mut out, (s, row.value), self.control)?;
                    }
                }
                Ok(out)
            }
            Formula::Ground {
                operator: Operator::Ite,
                arguments,
                ..
            } => {
                let mut out = Vec::new();
                for (b, i) in [(true, 1), (false, 2)] {
                    self.control.poll().map_err(Incomplete::Stopped)?;
                    for s in self.seek(&arguments[0], b, copied(&state, self.control)?)? {
                        append(
                            &mut out,
                            self.values(&arguments[i], s, target)?,
                            self.control,
                        )?;
                    }
                }
                Ok(out)
            }
            Formula::Ground { sort, .. }
                if self
                    .domains
                    .get(sort)
                    .is_some_and(|v| v.iter().all(|v| matches!(v, Value::Bool(_)))) =>
            {
                let mut out = Vec::new();
                for b in [false, true] {
                    self.control.poll().map_err(Incomplete::Stopped)?;
                    let v = Value::Bool(b);
                    if target.is_none_or(|t| t == v) {
                        for s in self.seek(f, b, copied(&state, self.control)?)? {
                            push(&mut out, (s, v), self.control)?;
                        }
                    }
                }
                Ok(out)
            }
            _ => Ok(Vec::new()),
        }
    }
    fn bind_column(
        &mut self,
        states: &mut Vec<State>,
        slot: usize,
        value: Value,
    ) -> Result<(), Incomplete> {
        let mut kept = 0;
        for row in 0..states.len() {
            if !self.tick()? {
                break;
            }
            let Some(binding) = states[row].get_mut(slot) else {
                continue;
            };
            match *binding {
                Some(previous) if previous != value => continue,
                Some(_) => {}
                // An unbound variable also spends the singleton domain visit.
                None if !self.tick()? => break,
                None => *binding = Some(value),
            }
            states.swap(kept, row);
            kept += 1;
        }
        states.truncate(kept);
        Ok(())
    }

    fn interpreted_values(
        &mut self,
        formula: &'a Formula,
        state: State,
        target: Option<Value>,
    ) -> Result<Vec<(State, Value)>, Incomplete> {
        let mut variables = Vec::new();
        let mut pending = single(formula, self.control)?;
        while let Some(f) = pending.pop() {
            self.control.poll().map_err(Incomplete::Stopped)?;
            match f {
                Formula::Bound { index, sort }
                    if (*index as usize) < state.len() && state[*index as usize].is_none() =>
                {
                    let pair = (*index as usize, *sort);
                    if !variables.contains(&pair) {
                        push(&mut variables, pair, self.control)?;
                    }
                }
                Formula::Ground { arguments, .. } => {
                    for arg in arguments.iter().rev() {
                        push(&mut pending, arg, self.control)?;
                    }
                }
                _ => {}
            }
        }
        let mut pending = single((state, 0, 0), self.control)?;
        let mut out = Vec::new();
        while let Some((state, position, next)) = pending.pop() {
            if !self.tick()? {
                break;
            }
            let Some(&(index, sort)) = variables.get(position) else {
                if let Some(value) = self.evaluation.eval(formula, &state)? {
                    if target.is_none_or(|t| t == value) {
                        push(&mut out, (state, value), self.control)?;
                    }
                }
                continue;
            };
            let Some(&value) = self.domains.get(&sort).and_then(|values| values.get(next)) else {
                continue;
            };
            let mut child = copied(&state, self.control)?;
            child[index] = Some(value);
            push(&mut pending, (state, position, next + 1), self.control)?;
            push(&mut pending, (child, position + 1, 0), self.control)?;
        }
        Ok(out)
    }

    fn match_cost(&mut self, formula: &'a Formula, state: &State) -> Result<usize, Incomplete> {
        if self.evaluation.eval(formula, state)?.is_some() {
            return Ok(0);
        }
        let mut pending = single(formula, self.control)?;
        let mut cost = usize::MAX;
        while let Some(formula) = pending.pop() {
            self.control.poll().map_err(Incomplete::Stopped)?;
            let Formula::Ground {
                operator,
                arguments,
                ..
            } = formula
            else {
                continue;
            };
            if let Operator::Apply(declaration) = operator {
                if !self.model.interpreted(formula) && !arguments.is_empty() {
                    let mut known = Vec::new();
                    reserve(&mut known, arguments.len(), self.control)?;
                    for argument in arguments {
                        known.push(self.evaluation.eval(argument, state)?);
                    }
                    // Closed observations do not narrow any unassigned binder.
                    if known.iter().any(Option::is_none) {
                        let rows = self.model.apps.get(declaration).map_or(0, Vec::len);
                        let candidates =
                            self.model
                                .candidate_rows(*declaration, None, &known, self.control)?;
                        cost = cost.min(candidates.map_or(rows, <[usize]>::len));
                    }
                }
            }
            reserve(&mut pending, arguments.len(), self.control)?;
            pending.extend(arguments.iter());
        }
        Ok(cost)
    }

    fn all(
        &mut self,
        goals: &[(&'a Formula, bool)],
        state: State,
    ) -> Result<Vec<State>, Incomplete> {
        let mut ordered = Vec::new();
        reserve(&mut ordered, goals.len(), self.control)?;
        for (index, &(formula, want)) in goals.iter().enumerate() {
            let cost = if goals.len() > 1 && !self.observed {
                self.match_cost(formula, &state)?
            } else {
                0
            };
            ordered.push((
                (self.model.interpreted(formula), cost, index),
                formula,
                want,
            ));
        }
        ordered.sort_unstable_by_key(|&(key, _, _)| key);
        let mut states = single(state, self.control)?;
        for (_, f, b) in ordered {
            self.control.poll().map_err(Incomplete::Stopped)?;
            let mut next = Vec::new();
            for s in states {
                self.control.poll().map_err(Incomplete::Stopped)?;
                self.control.poll().map_err(Incomplete::Stopped)?;
                append(&mut next, self.seek(f, b, s)?, self.control)?;
            }
            states = next;
            if states.is_empty() {
                break;
            }
        }
        Ok(states)
    }
    fn equality(
        &mut self,
        a: &'a Formula,
        b: &'a Formula,
        want: bool,
        state: State,
    ) -> Result<Vec<State>, Incomplete> {
        let mut out = Vec::new();
        for (s, v) in self.values(a, state, None)? {
            self.control.poll().map_err(Incomplete::Stopped)?;
            for (s, w) in self.values(b, s, if want { Some(v) } else { None })? {
                self.control.poll().map_err(Incomplete::Stopped)?;
                if self.model.equal(v, w) == Some(want) {
                    push(&mut out, s, self.control)?;
                }
            }
        }
        Ok(out)
    }
    pub(super) fn seek(
        &mut self,
        f: &'a Formula,
        want: bool,
        state: State,
    ) -> Result<Vec<State>, Incomplete> {
        if self.depth >= MAX_DEPTH {
            return Ok(Vec::new());
        }
        self.depth += 1;
        let result = self.seek_inner(f, want, state);
        self.depth -= 1;
        result
    }
    fn seek_inner(
        &mut self,
        f: &'a Formula,
        want: bool,
        state: State,
    ) -> Result<Vec<State>, Incomplete> {
        if !self.tick()? {
            return Ok(Vec::new());
        }
        if let Some(Value::Bool(b)) = self.evaluation.eval(f, &state)? {
            return if b == want {
                single(state, self.control)
            } else {
                Ok(Vec::new())
            };
        }
        let Formula::Ground {
            operator,
            arguments: a,
            ..
        } = f
        else {
            return {
                let mut out = Vec::new();
                for (s, _) in self.values(f, state, Some(Value::Bool(want)))? {
                    push(&mut out, s, self.control)?;
                }
                Ok(out)
            };
        };
        match operator {
            Operator::Apply(_) => {
                let mut out = Vec::new();
                for (s, _) in self.values(f, state, Some(Value::Bool(want)))? {
                    push(&mut out, s, self.control)?;
                }
                Ok(out)
            }
            Operator::Not => self.seek(&a[0], !want, state),
            Operator::And | Operator::Or => {
                let conjunctive = matches!(operator, Operator::And) == want;
                if conjunctive {
                    let mut goals = Vec::new();
                    for f in a {
                        push(&mut goals, (f, want), self.control)?;
                    }
                    self.all(&goals, state)
                } else {
                    let mut out = Vec::new();
                    for f in a {
                        self.control.poll().map_err(Incomplete::Stopped)?;
                        append(
                            &mut out,
                            self.seek(f, want, copied(&state, self.control)?)?,
                            self.control,
                        )?;
                    }
                    Ok(out)
                }
            }
            Operator::Implies => {
                if !want {
                    let mut goals = Vec::new();
                    for f in &a[..a.len() - 1] {
                        self.control.poll().map_err(Incomplete::Stopped)?;
                        push(&mut goals, (f, true), self.control)?;
                    }
                    push(&mut goals, (&a[a.len() - 1], false), self.control)?;
                    self.all(&goals, state)
                } else {
                    let mut out =
                        self.seek(a.last().unwrap(), true, copied(&state, self.control)?)?;
                    for f in &a[..a.len() - 1] {
                        self.control.poll().map_err(Incomplete::Stopped)?;
                        append(
                            &mut out,
                            self.seek(f, false, copied(&state, self.control)?)?,
                            self.control,
                        )?;
                    }
                    Ok(out)
                }
            }
            Operator::Equal => {
                if want {
                    let mut states = single(state, self.control)?;
                    for b in &a[1..] {
                        self.control.poll().map_err(Incomplete::Stopped)?;
                        let mut next = Vec::new();
                        for s in states {
                            self.control.poll().map_err(Incomplete::Stopped)?;
                            append(&mut next, self.equality(&a[0], b, true, s)?, self.control)?;
                        }
                        states = next;
                    }
                    Ok(states)
                } else {
                    let mut out = Vec::new();
                    for b in &a[1..] {
                        self.control.poll().map_err(Incomplete::Stopped)?;
                        append(
                            &mut out,
                            self.equality(&a[0], b, false, copied(&state, self.control)?)?,
                            self.control,
                        )?;
                    }
                    Ok(out)
                }
            }
            Operator::Distinct => {
                if want {
                    let mut states = single(state, self.control)?;
                    for i in 0..a.len() {
                        self.control.poll().map_err(Incomplete::Stopped)?;
                        for j in i + 1..a.len() {
                            self.control.poll().map_err(Incomplete::Stopped)?;
                            let mut next = Vec::new();
                            for s in states {
                                self.control.poll().map_err(Incomplete::Stopped)?;
                                append(
                                    &mut next,
                                    self.equality(&a[i], &a[j], false, s)?,
                                    self.control,
                                )?;
                            }
                            states = next;
                        }
                    }
                    Ok(states)
                } else {
                    let mut out = Vec::new();
                    for i in 0..a.len() {
                        self.control.poll().map_err(Incomplete::Stopped)?;
                        for j in i + 1..a.len() {
                            self.control.poll().map_err(Incomplete::Stopped)?;
                            append(
                                &mut out,
                                self.equality(&a[i], &a[j], true, copied(&state, self.control)?)?,
                                self.control,
                            )?;
                        }
                    }
                    Ok(out)
                }
            }
            Operator::Ite => {
                let mut out = Vec::new();
                for (b, i) in [(true, 1), (false, 2)] {
                    self.control.poll().map_err(Incomplete::Stopped)?;
                    append(
                        &mut out,
                        self.all(&[(&a[0], b), (&a[i], want)], copied(&state, self.control)?)?,
                        self.control,
                    )?;
                }
                Ok(out)
            }
            Operator::Xor if a.len() == 2 => {
                let mut out = Vec::new();
                for b in [false, true] {
                    self.control.poll().map_err(Incomplete::Stopped)?;
                    append(
                        &mut out,
                        self.all(
                            &[(&a[0], b), (&a[1], b ^ want)],
                            copied(&state, self.control)?,
                        )?,
                        self.control,
                    )?;
                }
                Ok(out)
            }
            _ => Ok(Vec::new()),
        }
    }
}
// Walk clauses lazily; unsupported forms retain the ordinary fallback.
fn clause<'a>(
    f: &'a Formula,
    positive: bool,
    literals: &mut Vec<(&'a Formula, bool)>,
    quantified: bool,
    control: &CheckControl,
) -> Result<bool, Incomplete> {
    let mut pending = single((f, positive, 0), control)?;
    while let Some((f, positive, depth)) = pending.pop() {
        control.poll().map_err(Incomplete::Stopped)?;
        if depth >= MAX_DEPTH {
            return Ok(false);
        }
        if let Formula::Ground {
            operator,
            arguments,
            ..
        } = f
        {
            if matches!(operator, Operator::Not) {
                push(&mut pending, (&arguments[0], !positive, depth + 1), control)?;
                continue;
            }
            if matches!(
                (operator, positive),
                (Operator::Or, true) | (Operator::And, false) | (Operator::Implies, true)
            ) {
                for (i, arg) in arguments.iter().enumerate().rev() {
                    control.poll().map_err(Incomplete::Stopped)?;
                    let sign = if matches!(operator, Operator::Implies) {
                        i + 1 == arguments.len()
                    } else {
                        positive
                    };
                    push(&mut pending, (arg, sign, depth + 1), control)?;
                }
                continue;
            }
            if !matches!(
                operator,
                Operator::Apply(_) | Operator::Equal | Operator::Distinct | Operator::BoolConst(_)
            ) {
                return Ok(false);
            }
        } else if matches!(f, Formula::Forall { .. }) && !quantified {
            return Ok(false);
        }
        push(literals, (f, positive), control)?;
    }
    Ok(true)
}
impl<'a> Search<'a> {
    #[cfg(test)]
    pub(super) fn propagation_states(
        &mut self,
        body: &'a Formula,
        state: State,
    ) -> Result<Vec<State>, Incomplete> {
        self.propagation_states_with_arguments(body, state, true)
    }

    pub(super) fn propagation_states_with_arguments(
        &mut self,
        body: &'a Formula,
        state: State,
        arguments: bool,
    ) -> Result<Vec<State>, Incomplete> {
        let native = !self.model.has_interpretation() && !self.observed;
        let reserved = self.remaining.div_ceil(evidence::WORK_PARTS);
        let mut literals = Vec::new();
        if !clause(body, true, &mut literals, native, self.control)? {
            return Ok(Vec::new());
        }
        let mut out = Vec::new();
        for hole in 0..literals.len() {
            self.control.poll().map_err(Incomplete::Stopped)?;
            let mut goals = Vec::new();
            for (i, &(f, p)) in literals.iter().enumerate() {
                self.control.poll().map_err(Incomplete::Stopped)?;
                if i != hole {
                    push(&mut goals, (f, !p), self.control)?;
                }
            }
            for candidate in self.all(&goals, copied(&state, self.control)?)? {
                if matches!(literals[hole].0, Formula::Forall { .. })
                    && first_unbound(&candidate, self.control)?.is_some()
                {
                    continue;
                }
                if native
                    && arguments
                    && matches!(literals[hole].0, Formula::Ground { .. })
                    && first_unbound(&candidate, self.control)?.is_some()
                {
                    append(
                        &mut out,
                        self.argument_evidence(literals[hole].0, &candidate, reserved)?,
                        self.control,
                    )?;
                }
                push(&mut out, candidate, self.control)?;
            }
        }
        Ok(out)
    }
}
pub(super) fn validation_literals<'a>(
    body: &'a Formula,
    control: &CheckControl,
) -> Result<Option<Vec<(&'a Formula, bool)>>, Incomplete> {
    // Extracted literals start at depth zero, so their original context must not truncate evaluation.
    let mut pending = single((body, 0), control)?;
    while let Some((formula, depth)) = pending.pop() {
        control.poll().map_err(Incomplete::Stopped)?;
        if depth >= MAX_DEPTH {
            return Ok(None);
        }
        if let Formula::Ground { arguments, .. } = formula {
            for argument in arguments {
                push(&mut pending, (argument, depth + 1), control)?;
            }
        }
    }
    let mut literals = Vec::new();
    Ok(clause(body, true, &mut literals, true, control)?.then_some(literals))
}

pub(super) fn evidenced_bindings(
    model: &Model,
    literals: &[(&Formula, bool)],
    state: &State,
    control: &CheckControl,
) -> Result<bool, Incomplete> {
    evidence::bindings(model, literals, state, control)
}

pub(super) fn clause_unknowns(
    model: &Model,
    literals: &[(&Formula, bool)],
    state: &State,
    control: &CheckControl,
) -> Result<Option<usize>, Incomplete> {
    clause_unknowns_with_fresh(model, literals, state, false, control)
}

pub(super) fn clause_unknowns_with_fresh(
    model: &Model,
    literals: &[(&Formula, bool)],
    state: &State,
    fresh: bool,
    control: &CheckControl,
) -> Result<Option<usize>, Incomplete> {
    control.poll().map_err(Incomplete::Stopped)?;
    let fresh = fresh && !model.has_interpretation() && first_unbound(state, control)?.is_none();
    let mut unknown = 0;
    for &(f, positive) in literals {
        control.poll().map_err(Incomplete::Stopped)?;
        match model.eval(f, state, control)? {
            Some(Value::Bool(b)) if b == positive => return Ok(None),
            Some(Value::Bool(_)) => {}
            None => {
                if matches!(f, Formula::Forall { .. }) {
                    if model.has_interpretation() || first_unbound(state, control)?.is_some() {
                        return Ok(None);
                    }
                    unknown += 1;
                    continue;
                }
                let Formula::Ground {
                    operator,
                    arguments,
                    ..
                } = f
                else {
                    return Ok(None);
                };
                if !matches!(
                    operator,
                    Operator::Apply(_) | Operator::Equal | Operator::Distinct
                ) {
                    return Ok(None);
                }
                for arg in arguments {
                    control.poll().map_err(Incomplete::Stopped)?;
                    if model.eval(arg, state, control)?.is_none()
                        && (!fresh || !evidence::uf_argument(model, arg, state, control)?)
                    {
                        return Ok(None);
                    }
                }
                unknown += 1;
            }
            _ => return Ok(None),
        }
    }
    Ok(Some(unknown))
}

pub(super) fn propagating(
    model: &Model,
    body: &Formula,
    state: &State,
    control: &CheckControl,
) -> Result<bool, Incomplete> {
    let mut literals = Vec::new();
    if !clause(body, true, &mut literals, false, control)? {
        return Ok(false);
    }
    Ok(clause_unknowns(model, &literals, state, control)? == Some(1))
}
