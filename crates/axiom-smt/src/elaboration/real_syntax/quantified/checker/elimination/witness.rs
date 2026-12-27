//! A negated existential entails every negative ground instance. A
//! potential tuple from a model is only a proposal. The checker must
//! refute the instance with the original free variables still arbitrary.
use super::*;

mod boundary;
mod products;

impl Elimination {
    pub(super) fn refutes_instance(&mut self, assertions: &[Expression]) -> Option<()> {
        if self.integer && self.refute_shared_instances(assertions).is_some() {
            return Some(());
        }
        let mut guards = Vec::new();
        let mut target = None;
        for assertion in assertions {
            if let Expression::Application(Op::Not, _, args) = assertion {
                if let [body @ Expression::Quantifier(false, _, _)] = args.as_slice() {
                    if target.replace(body).is_some() {
                        return None;
                    }
                    continue;
                }
            }
            self.variables(assertion, false).ok()?;
            guards.push(assertion.clone());
        }
        let mut body = target?;
        let sort = if self.integer { Ty::Integer } else { Ty::Real };
        let mut tuple = Vec::new();
        while let Expression::Quantifier(false, ty, inner) = body {
            if *ty != sort || tuple.len() == 8 {
                return None;
            }
            tuple.push(self.variable(sort));
            body = inner;
        }
        if !self.integer && tuple.len() == 1 {
            if let Expression::Quantifier(true, Ty::Real, matrix) = body {
                let mut local = Elimination::new(Rc::clone(&self.control), false);
                local.remaining = self.remaining.min(100_000);
                return boundary::refute(&mut local, matrix);
            }
        }
        let mut todo = vec![body];
        let mut terms = Vec::new();
        let mut nodes = 0;
        while let Some(term) = todo.pop() {
            self.charge(0).ok()?;
            nodes += 1;
            if nodes > 512 {
                return None;
            }
            match term {
                Expression::Quantifier(..) | Expression::Function(..) => return None,
                Expression::Application(_, _, args) => todo.extend(args),
                Expression::Variable(_, ty) if *ty == sort && !terms.contains(term) => {
                    terms.push(term.clone())
                }
                _ => {}
            }
        }
        if self.integer {
            let opened = self.eliminate(body, &mut tuple, 0).ok()?;
            // Parameter constraints (especially remainders) can obscure a
            // small tuple already determined by the local conjuncts. Use
            // their model only to propose values, then check the full body.
            if let Expression::Application(Op::And, _, parts) = &opened {
                let names = tuple
                    .iter()
                    .map(Expression::print)
                    .collect::<Result<Vec<_>, _>>()
                    .ok()?;
                let mut local = Vec::new();
                for part in parts {
                    if self
                        .variables(part, false)
                        .ok()?
                        .iter()
                        .all(|name| names.contains(name))
                    {
                        local.push(part.clone());
                    }
                }
                if !local.is_empty() && local.len() < parts.len() {
                    if let Some(mut values) = self.integer_tuple(local, &tuple) {
                        if self.check_instance(&guards, body, &mut values).is_some() {
                            return Some(());
                        }
                    }
                }
            }
            let mut positive = guards.clone();
            positive.push(opened);
            let mut values = self.integer_tuple(positive, &tuple)?;
            return self.check_instance(&guards, body, &mut values);
        }
        if tuple.len() != 1 {
            let mut values = self.affine_tuple(body, &mut tuple)?;
            let instance = self.eliminate(body, &mut values, 0).ok()?;
            return boundary::refute_tuple(self, instance);
        }
        let mut condition = body.clone();
        if self.range_condition(&mut condition, &mut Vec::new(), 0) == Some(true)
            && self
                .check_instance(&guards, &condition, &mut Vec::new())
                .is_some()
        {
            return Some(());
        }
        terms.push(number(0.into(), sort).ok()?);
        for term in terms.into_iter().take(24) {
            tuple[0] = term;
            if self.check_instance(&guards, body, &mut tuple).is_some() {
                return Some(());
            }
        }
        None
    }

    /// Solve one affine equality for each component of a proposed tuple.
    /// Equations can occur in any polarity. Only the full instance can
    /// justify an answer, so a poor choice simply misses a witness.
    fn affine_tuple(
        &mut self,
        body: &Expression,
        tuple: &mut Vec<Expression>,
    ) -> Option<Vec<Expression>> {
        let opened = self.eliminate(body, tuple, 0).ok()?;
        let names = tuple
            .iter()
            .map(Expression::print)
            .collect::<Result<Vec<_>, _>>()
            .ok()?;
        let mut values = vec![None; tuple.len()];
        let mut todo = vec![&opened];
        while let Some(expr) = todo.pop() {
            self.charge(0).ok()?;
            let Expression::Application(op, _, args) = expr else {
                continue;
            };
            todo.extend(args);
            if *op != Op::Equal || args.len() != 2 {
                continue;
            }
            let (Ok(mut line), Ok(right)) = (self.numeric(&args[0], 0), self.numeric(&args[1], 0))
            else {
                continue;
            };
            line.add(&right, &(-1).into());
            let Some(i) = names.iter().position(|x| line.terms.contains_key(x)) else {
                continue;
            };
            let coefficient = line.terms.remove(&names[i])?;
            if values[i].is_none() && names.iter().all(|x| !line.terms.contains_key(x)) {
                values[i] = Some(
                    self.expression(&line.scaled(&(-coefficient.recip())))
                        .ok()?,
                );
            }
        }
        values.into_iter().collect()
    }

    /// Find a sufficient condition for a real witness. A single occurrence
    /// under sums and differences ranges over all reals. Multiplication
    /// preserves that range if each other factor is nonzero. Thus any
    /// binary comparison can be satisfied under those guards. Propagate
    /// only through positive Boolean positions with no second occurrence.
    fn range_condition(
        &mut self,
        term: &mut Expression,
        nonzero: &mut Vec<Expression>,
        depth: usize,
    ) -> Option<bool> {
        self.charge(depth).ok()?;
        let Expression::Application(op, _, args) = term else {
            return match term {
                Expression::Bound(0, Ty::Real) => Some(true),
                Expression::Number(..) | Expression::Variable(..) => Some(false),
                _ => None,
            };
        };
        let mut occurrence = None;
        for (i, child) in args.iter_mut().enumerate() {
            if self.range_condition(child, nonzero, depth + 1)? && occurrence.replace(i).is_some() {
                return None;
            }
        }
        let Some(index) = occurrence else {
            return Some(false);
        };
        match op {
            Op::Add | Op::Sub | Op::And | Op::Or => {}
            Op::Implies if index + 1 == args.len() => {}
            Op::Mul => {
                for (i, factor) in args.iter().enumerate() {
                    if i != index {
                        nonzero.push(
                            application(
                                Op::Distinct,
                                Ty::Boolean,
                                vec![factor.clone(), number(0.into(), Ty::Real).ok()?],
                            )
                            .ok()?,
                        );
                    }
                }
            }
            Op::Equal | Op::Distinct | Op::Geq | Op::Leq | Op::Gt | Op::Lt
                if args.len() == 2 && args[index].sort() == Ty::Real =>
            {
                *term = connect(Op::And, std::mem::take(nonzero)).ok()?;
            }
            _ => return None,
        }
        Some(true)
    }

    /// In a model, each false universal has a counterexample and each
    /// true existential has a witness. Reserve one independent tuple per
    /// block so all those choices can coexist, even under negation. Every
    /// block can then be evaluated over the shared pool without changing
    /// its truth. A satisfiable finite query proves nothing.
    fn refute_shared_instances(&mut self, assertions: &[Expression]) -> Option<()> {
        let mut todo: Vec<_> = assertions.iter().collect();
        let (mut blocks, mut width, mut division) = (0, 0, false);
        let mut visited = 0;
        while let Some(mut term) = todo.pop() {
            self.charge(0).ok()?;
            visited += 1;
            if visited > 1024 || blocks > 8 {
                return None;
            }
            if let Expression::Quantifier(all, _, _) = term {
                let mut arity = 0;
                while let Expression::Quantifier(next, sort, inner) = term {
                    if all != next || *sort != Ty::Integer || arity == 4 {
                        return None;
                    }
                    arity += 1;
                    term = inner;
                }
                width = width.max(arity);
                blocks += 1;
            }
            if let Expression::Application(op, _, args) = term {
                division |= matches!(op, Op::Mod | Op::IntegerDiv);
                todo.extend(args);
            }
        }
        if !division || !(2..=8).contains(&blocks) {
            return None;
        }
        let tuples: Vec<Vec<_>> = (0..blocks)
            .map(|_| (0..width).map(|_| self.variable(Ty::Integer)).collect())
            .collect();
        let mut residues = HashMap::new();
        let mut ground = Vec::new();
        for assertion in assertions {
            ground.push(self.sample_blocks(assertion, &tuples, &[], &mut residues, 0)?);
        }
        self.refute(connect(Op::And, ground).ok()?).ok()
    }

    fn sample_blocks(
        &mut self,
        term: &Expression,
        tuples: &[Vec<Expression>],
        bound: &[Expression],
        residues: &mut HashMap<Expression, Expression>,
        depth: usize,
    ) -> Option<Expression> {
        self.charge(depth).ok()?;
        match term {
            Expression::Quantifier(all, _, _) if bound.is_empty() => {
                let mut body = term;
                let mut arity = 0;
                while let Expression::Quantifier(_, _, inner) = body {
                    arity += 1;
                    body = inner;
                }
                let mut instances = Vec::new();
                for tuple in tuples {
                    let mut row = tuple.get(..arity)?.to_vec();
                    instances.push(self.sample_blocks(body, tuples, &row, residues, depth + 1)?);
                    if arity > 1 {
                        row.reverse();
                        instances.push(self.sample_blocks(
                            body,
                            tuples,
                            &row,
                            residues,
                            depth + 1,
                        )?);
                    }
                }
                connect(if *all { Op::And } else { Op::Or }, instances).ok()
            }
            Expression::Quantifier(..) | Expression::Function(..) => None,
            Expression::Bound(index, Ty::Integer) => bound.iter().rev().nth(*index).cloned(),
            Expression::Bound(..) => None,
            Expression::Application(op, sort, args) => {
                let mut children = args
                    .iter()
                    .map(|arg| self.sample_blocks(arg, tuples, bound, residues, depth + 1))
                    .collect::<Option<Vec<_>>>()?;
                if matches!(op, Op::Add | Op::Mul) {
                    children.sort_by_cached_key(Expression::print);
                }
                let result = application(*op, *sort, children).ok()?;
                // Every model extends to this relaxation, including a
                // chosen interpretation at zero divisors.
                if matches!(op, Op::IntegerDiv | Op::Mod) {
                    return Some(
                        residues
                            .entry(result)
                            .or_insert_with(|| self.variable(Ty::Integer))
                            .clone(),
                    );
                }
                Some(result)
            }
            _ => Some(term.clone()),
        }
    }

    fn integer_tuple(
        &mut self,
        positive: Vec<Expression>,
        tuple: &[Expression],
    ) -> Option<Vec<Expression>> {
        let script = self.obligation(&connect(Op::And, positive).ok()?).ok()?;
        let child = Rc::new(self.control.within_work(NODE_BUDGET));
        let (answer, model) = script.check_model(Rc::clone(&child));
        self.control.propagate_stop(&child).ok()?;
        if answer != ScriptAnswer::Sat {
            return None;
        }
        let model = model?;
        tuple
            .iter()
            .map(|term| {
                existential::literal_value(&model, &term.print().ok()?, Ty::Integer, &self.control)
            })
            .collect()
    }

    fn check_instance(
        &mut self,
        guards: &[Expression],
        body: &Expression,
        tuple: &mut Vec<Expression>,
    ) -> Option<()> {
        let instance = self.eliminate(body, tuple, 0).ok()?;
        let mut all = guards.to_vec();
        all.push(application(Op::Not, Ty::Boolean, vec![instance]).ok()?);
        let mut query = connect(Op::And, all).ok()?;
        if !self.integer {
            let original = query.clone();
            let mut atoms = HashMap::new();
            self.relax(&mut query, &mut atoms, 0).ok()?;
            if (2..=10).contains(&atoms.len()) {
                if self.refute(query).is_ok() {
                    return Some(());
                }
                return products::refute(self, original.clone())
                    .or_else(|| boundary::ground(self, original));
            }
            // Check larger product systems before weakening them to
            // independent atoms. The instance checker has its own work cap.
            if (1..=48).contains(&atoms.len()) {
                return boundary::ground(self, original).or_else(|| self.refute(query).ok());
            }
        }
        self.refute(query).ok()
    }

    // Replace each nonlinear term by an unconstrained fresh real. Every
    // original model extends to this relaxation. Product order is immaterial.
    fn relax(
        &mut self,
        expression: &mut Expression,
        atoms: &mut HashMap<Expression, Expression>,
        depth: usize,
    ) -> Result<(), String> {
        self.charge(depth)?;
        let Expression::Application(op, Ty::Real | Ty::Boolean, args) = expression else {
            return Ok(());
        };
        for arg in args.iter_mut() {
            self.relax(arg, atoms, depth + 1)?;
        }
        let opaque = match *op {
            Op::Mul
                if args
                    .iter()
                    .filter(|arg| !matches!(arg, Expression::Number(..)))
                    .count()
                    > 1 =>
            {
                args.sort_by_cached_key(|arg| arg.print());
                true
            }
            Op::Div => !matches!(args.as_slice(), [_, Expression::Number(n,_)] if n != &0),
            _ => false,
        };
        if opaque {
            *expression = atoms
                .entry(expression.clone())
                .or_insert_with(|| self.variable(Ty::Real))
                .clone();
        }
        Ok(())
    }
}
