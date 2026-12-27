use super::*;

fn truth(expression: &Expression) -> Option<bool> {
    let Expression::Application(op, _, args) = expression else {
        return None;
    };
    match (op, args.as_slice()) {
        (Op::True, []) => Some(true),
        (Op::False, []) => Some(false),
        (Op::Not, [body]) => Some(!truth(body)?),
        (Op::And | Op::Or, _) => {
            let stop = *op == Op::Or;
            let mut result = Some(!stop);
            for arg in args {
                match truth(arg) {
                    Some(v) if v == stop => return Some(stop),
                    None => result = None,
                    _ => (),
                }
            }
            result
        }
        _ => None,
    }
}

fn terms<'a>(matrix: &'a Expression, op: Op, budget: &CheckControl) -> Option<Vec<&'a Expression>> {
    let mut pending = vec![matrix];
    let mut parts = Vec::new();
    while let Some(term) = pending.pop() {
        budget.poll().ok()?;
        if let Expression::Application(inner, _, args) = term {
            if *inner == op {
                pending.extend(args);
                continue;
            }
        }
        if parts.len() == 12 {
            return None;
        }
        parts.push(term);
    }
    Some(parts)
}

// Enumerate nonempty proper subsets, preferring short projections.
fn selections(
    parts: &[&Expression],
    limit: u32,
    budget: &CheckControl,
) -> Option<Vec<(usize, usize)>> {
    let mut sizes = Vec::new();
    for &part in parts {
        let mut size = 0usize;
        let mut pending = vec![part];
        while let Some(term) = pending.pop() {
            budget.poll().ok()?;
            size += 1;
            if let Expression::Application(_, _, args) = term {
                pending.extend(args);
            }
        }
        sizes.push(size);
    }
    let mut groups = Vec::new();
    for mask in 1usize..(1usize << parts.len()) - 1 {
        budget.poll().ok()?;
        if mask.count_ones() <= limit {
            let cost = sizes
                .iter()
                .enumerate()
                .filter(|(i, _)| mask & (1 << i) != 0)
                .map(|(_, n)| *n)
                .sum::<usize>();
            groups.push((cost, mask));
        }
    }
    groups.sort_unstable();
    Some(groups)
}

#[derive(Clone)]
struct Move {
    name: String,
    universal: bool,
}

struct Choice<'a> {
    index: usize,
    lower: bool,
    atom: &'a Expression,
}

impl Elimination {
    pub(super) fn eliminate_prefix(&mut self, mut body: &Expression) -> Result<Expression, String> {
        let mut prefix = Vec::new();
        let mut bound = Vec::new();
        while let Expression::Quantifier(universal, Ty::Real, inner) = body {
            self.charge(prefix.len())?;
            let variable = self.variable(Ty::Real);
            prefix.push(Move {
                name: variable.print()?,
                universal: *universal,
            });
            bound.push(variable);
            body = inner;
        }
        let matrix = self.eliminate(body, &mut bound, prefix.len())?;
        if let Some(goal) = self
            .strategy(&matrix, &prefix)?
            .or_else(|| self.subset(&matrix, &prefix))
        {
            return application(if goal { Op::True } else { Op::False }, Ty::Boolean, vec![]);
        }
        self.project_prefix(matrix, prefix)
    }

    fn project_prefix(
        &mut self,
        mut matrix: Expression,
        mut prefix: Vec<Move>,
    ) -> Result<Expression, String> {
        while let Some(binder) = prefix.pop() {
            let depth = prefix.len();
            matrix = self.eliminate_bound(matrix, binder.name, binder.universal, depth)?;
            // Projecting an existential block exposes the conditions on
            // its witnesses. A preceding universal move may now be able
            // to refute every alternative, even with no fixed direction
            // against the existential variables in the original matrix.
            if !binder.universal && prefix.last().is_some_and(|outer| outer.universal) {
                if let Some(goal) = self.strategy(&matrix, &prefix)? {
                    return application(
                        if goal { Op::True } else { Op::False },
                        Ty::Boolean,
                        vec![],
                    );
                }
            }
        }
        Ok(matrix)
    }

    // Both quantifiers preserve implication. A subset of disjuncts can
    // establish truth, and a subset of conjuncts can establish falsity.
    // Project the selected terms together under the entire prefix so
    // they cannot make incompatible choices for a shared witness.
    fn subset(&self, matrix: &Expression, prefix: &[Move]) -> Option<bool> {
        let Expression::Application(op @ (Op::And | Op::Or), _, _) = matrix else {
            return None;
        };
        if !prefix.windows(2).any(|p| p[0].universal != p[1].universal) {
            return None;
        }
        let budget = self.control.within_work(ELIMINATION_WORK / 8);
        let parts = terms(matrix, *op, &budget)?;
        if let [left, right] = parts.as_slice() {
            // Strengthen both clauses of a conjunction, or weaken both
            // terms of a disjunction. The inner connective now determines
            // which result implies the answer for the original matrix.
            let inner = if *op == Op::Or { Op::And } else { Op::Or };
            let a = terms(left, inner, &budget)?;
            let b = terms(right, inner, &budget)?;
            if a.len() < 2 || b.len() < 2 {
                return None;
            }
            let mut pairs = Vec::new();
            let choices_b = selections(&b, 2, &budget)?;
            for (size, mask) in selections(&a, 2, &budget)? {
                for &(other, bits) in &choices_b {
                    budget.poll().ok()?;
                    let count = mask.count_ones() + bits.count_ones();
                    if count <= 3 {
                        pairs.push((count, size + other, mask, bits));
                    }
                }
            }
            pairs.sort_unstable();
            for (_, _, mask, bits) in pairs {
                budget.poll().ok()?;
                let mut trial = self.trial(&budget);
                let x = trial.selected(&a, mask, inner).ok()?;
                let y = trial.selected(&b, bits, inner).ok()?;
                let piece = connect(*op, vec![x, y]).ok()?;
                let goal = inner == Op::Or;
                if trial.decide(piece, prefix) == Some(goal) {
                    self.control.poll().ok()?;
                    return Some(goal);
                }
            }
        } else if parts.len() >= 3 {
            let goal = *op == Op::Or;
            for (_, mask) in selections(&parts, 3, &budget)? {
                budget.poll().ok()?;
                let mut trial = self.trial(&budget);
                let Ok(piece) = trial.selected(&parts, mask, *op) else {
                    continue;
                };
                if trial.decide(piece, prefix) == Some(goal) {
                    self.control.poll().ok()?;
                    return Some(goal);
                }
            }
        }
        None
    }

    fn trial(&self, budget: &CheckControl) -> Self {
        let mut trial = Self::new(Rc::new(budget.within_work(NODE_BUDGET / 4)), false);
        trial.fresh = self.fresh;
        trial
    }

    fn selected(
        &mut self,
        parts: &[&Expression],
        mask: usize,
        op: Op,
    ) -> Result<Expression, String> {
        let args = parts
            .iter()
            .enumerate()
            .filter(|(i, _)| mask & (1 << i) != 0)
            .map(|(_, part)| part.shifted(0, 0, &self.control, &mut self.remaining, 0))
            .collect::<Result<Vec<_>, _>>()?;
        connect(op, args)
    }

    fn decide(&mut self, piece: Expression, prefix: &[Move]) -> Option<bool> {
        match self.strategy(&piece, prefix).ok()? {
            Some(value) => Some(value),
            None => truth(&self.project_prefix(piece, prefix.to_vec()).ok()?),
        }
    }

    // Adjacent quantifiers of the same kind commute. After opening the
    // binders, changing their order only changes which move must force a
    // literal. Try each last position in both directions within each block.
    fn strategy(&mut self, matrix: &Expression, prefix: &[Move]) -> Result<Option<bool>, String> {
        let same = |a: &Move, b: &Move| a.universal == b.universal;
        let width = prefix.chunk_by(same).map(<[_]>::len).max().unwrap_or(0);
        if width == prefix.len() {
            return Ok(None);
        }
        for offset in 0..width {
            for reverse in [false, true] {
                if reverse && width <= 2 {
                    break;
                }
                let mut order = prefix.to_vec();
                for block in order.chunk_by_mut(same) {
                    self.charge(0)?;
                    // Rotate from the original order each time. Shorter
                    // blocks wrap independently of the longest one.
                    block.rotate_left(offset % block.len());
                    if reverse {
                        block.reverse();
                    }
                }
                let mut failed = false;
                for goal in [false, true] {
                    match self.forces(matrix, &order, goal) {
                        Ok(true) => return Ok(Some(goal)),
                        Ok(false) => {}
                        Err(_) => failed = true,
                    }
                }
                if failed {
                    return Ok(None);
                }
            }
        }
        for goal in [false, true] {
            if self.joint_strategy(matrix, prefix, goal).unwrap_or(false) {
                return Ok(Some(goal));
            }
        }
        Ok(None)
    }

    // Opposite bounds can still leave a nonempty interval. Project a
    // trial conjunction from the inside out, then check the chosen one
    // against its actual literals, including every projection witness.
    fn joint_strategy(
        &mut self,
        matrix: &Expression,
        prefix: &[Move],
        goal: bool,
    ) -> Result<bool, String> {
        for reverse in [false, true] {
            let mut selected = Vec::new();
            let fits = |this: &mut Self, atom, choices: &mut Vec<_>, depth| {
                let expansion = this.dnf(atom, goal, depth)?;
                for part in expansion {
                    if !part.literals.is_empty() {
                        continue;
                    }
                    choices.push((atom, part));
                    if this.joint_projection(choices, prefix, goal, false, depth)? {
                        return Ok(true);
                    }
                    choices.pop();
                }
                Ok(false)
            };
            if self.select(matrix, goal, &mut selected, 0, reverse, &fits)? {
                return self.joint_projection(&selected, prefix, goal, true, 0);
            }
        }
        Ok(false)
    }

    fn joint_projection(
        &mut self,
        selected: &[(&Expression, Clause)],
        prefix: &[Move],
        goal: bool,
        check: bool,
        depth: usize,
    ) -> Result<bool, String> {
        let mut clause = Clause::default();
        for (atom, part) in selected {
            clause.bounds.extend(self.copy_clause(part)?.bounds);
            if check {
                // One strict ordering suffices for a disequality. Check
                // equivalence against the full disjunction, then require
                // the chosen bounds to be one of its actual alternatives.
                let expansion = self.dnf(atom, goal, depth)?;
                if !part.literals.is_empty() || !expansion.contains(part) {
                    return Ok(false);
                }
                let literal = atom.shifted(0, 0, &self.control, &mut self.remaining, depth)?;
                let original = if goal {
                    literal
                } else {
                    application(Op::Not, Ty::Boolean, vec![literal])?
                };
                self.verify_expansion(&original, &expansion)?;
            }
        }
        for binder in prefix.iter().rev() {
            self.charge(depth)?;
            let name = &binder.name;
            let mut present = false;
            for bound in &clause.bounds {
                self.charge_linear(&bound.value)?;
                if bound.value.terms.keys().any(|key| self.hidden(key, name)) {
                    return Ok(false);
                }
                present |= bound.value.terms.contains_key(name);
            }
            if !present {
                continue;
            }
            // A residual constraint on an adversarial move cannot be
            // discharged by any earlier witness.
            if binder.universal == goal {
                return Ok(false);
            }
            let before = check.then(|| self.copy_clause(&clause)).transpose()?;
            let Some(after) = self.project_plain(clause, name)? else {
                return Ok(false);
            };
            if let Some(before) = before {
                self.verify_projection(&before, Some(&after), name)?;
            }
            clause = after;
        }
        Ok(clause.bounds.is_empty() && clause.literals.is_empty())
    }

    // A sufficient conjunction for the matrix (or its negation). Each move
    // must force all its selected literals together, for arbitrary earlier
    // moves. The last syntactic occurrence rule excludes later dependencies.
    fn forces(&mut self, matrix: &Expression, prefix: &[Move], goal: bool) -> Result<bool, String> {
        let mut choices = Vec::new();
        let directed = |this: &mut Self, node, choices: &mut Vec<_>, depth| {
            this.directed_choice(node, prefix, goal, choices, depth)
        };
        if !self.select(matrix, goal, &mut choices, 0, false, &directed)? {
            // The first feasible disjunct can commit a move to a direction
            // incompatible with a later conjunct. Give the other end of
            // the matrix priority once before changing the binder order.
            choices.clear();
            if !self.select(matrix, goal, &mut choices, 0, true, &directed)? {
                return Ok(false);
            }
        }
        let mut groups = vec![Vec::new(); prefix.len()];
        for choice in choices {
            let atom = choice
                .atom
                .shifted(0, 0, &self.control, &mut self.remaining, 0)?;
            groups[choice.index].push(if goal {
                atom
            } else {
                application(Op::Not, Ty::Boolean, vec![atom])?
            });
        }
        for (binder, group) in prefix.iter().zip(groups) {
            if group.is_empty() {
                continue;
            }
            // Direction is a search hint only. Check the actual source
            // literals by projection, including a finite reverse witness.
            let projected =
                self.project_body(connect(Op::And, group)?, binder.name.clone(), false, 0)?;
            if !matches!(projected, Expression::Application(Op::True, _, _)) {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn select<'a, T>(
        &mut self,
        node: &'a Expression,
        goal: bool,
        choices: &mut Vec<T>,
        depth: usize,
        reverse: bool,
        accept: &impl Fn(&mut Self, &'a Expression, &mut Vec<T>, usize) -> Result<bool, String>,
    ) -> Result<bool, String> {
        self.charge(depth)?;
        let Expression::Application(op, _, args) = node else {
            return Ok(false);
        };
        if matches!(op, Op::And | Op::Or) {
            let all = (*op == Op::And) == goal;
            let start = choices.len();
            for i in 0..args.len() {
                let child = &args[if reverse { args.len() - 1 - i } else { i }];
                let found = self.select(child, goal, choices, depth + 1, reverse, accept)?;
                if !found {
                    choices.truncate(start);
                }
                if found != all {
                    return Ok(found);
                }
            }
            return Ok(all);
        }
        let comparison = match (op, args.as_slice()) {
            (Op::Not, [inner]) => inner,
            _ => node,
        };
        if !matches!(comparison,
            Expression::Application(Op::Lt | Op::Leq | Op::Gt | Op::Geq | Op::Equal | Op::Distinct, _, terms)
            if terms.len() == 2 && terms.iter().all(|term| term.sort() == Ty::Real)
        ) {
            return Ok(false);
        }
        accept(self, node, choices, depth)
    }

    fn directed_choice<'a>(
        &mut self,
        node: &'a Expression,
        prefix: &[Move],
        goal: bool,
        choices: &mut Vec<Choice<'a>>,
        depth: usize,
    ) -> Result<bool, String> {
        let Expression::Application(op, _, args) = node else {
            return Ok(false);
        };
        if !matches!(op, Op::Lt | Op::Leq | Op::Gt | Op::Geq) {
            return Ok(false);
        }
        let names = self.variables(node, false)?;
        let mut last = None;
        for (index, binder) in prefix.iter().enumerate().rev() {
            self.charge(depth)?;
            if names.contains(&binder.name) {
                last = Some(index);
                break;
            }
        }
        let Some(index) = last else {
            return Ok(false);
        };
        let binder = &prefix[index];
        if binder.universal == goal {
            return Ok(false);
        }
        let mut value = self.numeric(&args[0], depth + 1)?;
        value.add(&self.numeric(&args[1], depth + 1)?, &Rational::from(-1));
        let Some(coefficient) = value.terms.get(&binder.name) else {
            return Ok(false);
        };
        let lower = (coefficient > &0) == (matches!(op, Op::Gt | Op::Geq) == goal);
        for other in choices.iter().rev() {
            self.charge(depth)?;
            if other.index == index {
                if other.lower != lower {
                    return Ok(false);
                }
                break;
            }
        }
        choices.push(Choice {
            index,
            lower,
            atom: node,
        });
        Ok(true)
    }
}
