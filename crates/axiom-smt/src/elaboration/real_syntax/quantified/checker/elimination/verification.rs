use super::*;
use std::collections::BTreeSet;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::query::CheckLimits;

    fn bounds(work: usize) -> (Elimination, Clause) {
        let control = Rc::new(CheckControl::new(&CheckLimits::default()).within_work(work));
        let elimination = Elimination {
            control,
            integer: false,
            divisions: false,
            fresh: 0,
            remaining: NODE_BUDGET,
            terms: BTreeMap::new(),
            quotients: HashMap::new(),
            auxiliary: Vec::new(),
            definitions: Vec::new(),
            division_recipes: HashMap::new(),
        };
        let clause = Clause {
            bounds: (0..30)
                .map(|value| Bound {
                    value: Linear {
                        constant: Rational::from(value),
                        terms: BTreeMap::from([("x".into(), Rational::from(-1))]),
                    },
                    strict: false,
                })
                .collect(),
            ..Clause::default()
        };
        (elimination, clause)
    }

    #[test]
    fn a_many_endpoint_witness_is_checked_against_its_largest_bound() {
        let (mut elimination, clause) = bounds(NODE_BUDGET);
        let witness = elimination.witness(&clause, "x").unwrap();
        let violation = application(
            Op::Leq,
            Ty::Boolean,
            vec![witness, number(Rational::from(29), Ty::Real).unwrap()],
        )
        .unwrap();
        elimination.refute(violation).unwrap();
    }

    #[test]
    fn a_many_endpoint_witness_stops_before_exceeding_its_copy_budget() {
        let (mut elimination, clause) = bounds(2048);
        assert!(elimination.witness(&clause, "x").is_err());
    }
}

struct DivisionState {
    original: BTreeSet<String>,
    auxiliary: BTreeSet<String>,
    meanings: BTreeMap<String, (Expression, Rational)>,
    definitions: Vec<Expression>,
}

impl Elimination {
    fn refute(&mut self, expression: Expression) -> Result<(), String> {
        let mut declarations = BTreeMap::new();
        let mut todo = vec![(&expression, 0)];
        while let Some((term, depth)) = todo.pop() {
            self.charge(depth)?;
            match term {
                Expression::Variable(name, sort) => {
                    if declarations
                        .insert(name.clone(), *sort)
                        .is_some_and(|old| old != *sort)
                    {
                        return Err("projection declaration collision".into());
                    }
                }
                Expression::Application(_, _, args) => {
                    todo.extend(args.iter().map(|arg| (arg, depth + 1)))
                }
                Expression::Number(..) => {}
                _ => return Err("open projection verification".into()),
            }
        }
        let mut text = String::new();
        for (name, sort) in declarations {
            self.charge(0)?;
            text.push_str(&format!("(declare-const {name} {})\n", sort_name(sort)?));
        }
        text.push_str(&format!("(assert {})\n", expression.print()?));
        let mut script = ArithmeticScript::new(if self.integer { "QF_LIA" } else { "QF_LRA" })
            .ok_or("projection checker lane")?;
        let mut reader = SExprReader::new("projection obligation");
        reader
            .feed(text.as_bytes())
            .map_err(|error| format!("{error:?}"))?;
        reader.finish();
        loop {
            match reader.next_form().map_err(|error| format!("{error:?}"))? {
                ReadOutcome::Item(form) => {
                    let syntax = Syntax::from_tree(&form);
                    script.command(syntax.root());
                }
                ReadOutcome::Eof => break,
                ReadOutcome::NeedMore => return Err("incomplete projection obligation".into()),
            }
        }
        let control = Rc::new(self.control.within_work(NODE_BUDGET));
        let (answer, _, level) =
            script.check_refinement(&[], UnsatEvidenceLevel::Lemma, Rc::clone(&control));
        self.control
            .propagate_stop(&control)
            .map_err(|error| format!("{error:?}"))?;
        #[cfg(test)]
        let level = faults::evidence(level);
        self.charge(0)?;
        if checked_ground_answer(&answer, level) {
            Ok(())
        } else {
            #[cfg(test)]
            eprintln!("unproved projection obligation ({answer:?}, {level:?}):\n{text}");
            Err("unchecked projection obligation".into())
        }
    }

    pub(super) fn verify_expansion(
        &mut self,
        original: &Expression,
        clauses: &Dnf,
    ) -> Result<(), String> {
        let mut state = DivisionState {
            original: self.variables(original, false)?,
            auxiliary: self.auxiliary.iter().cloned().collect(),
            meanings: BTreeMap::new(),
            definitions: Vec::new(),
        };
        if state.auxiliary.len() != self.auxiliary.len()
            || !state.original.is_disjoint(&state.auxiliary)
        {
            return Err("quotient freshness".into());
        }
        let rewritten = self.rewrite_divisions(original, &mut state, 0)?;
        if state.meanings.keys().cloned().collect::<BTreeSet<_>>() != state.auxiliary {
            return Err("unbound quotient definition".into());
        }
        let definitions = connect(Op::And, state.definitions)?;
        let checked_definitions = Clause {
            bounds: std::mem::take(&mut self.definitions),
            ..Clause::default()
        };
        let actual = self.render(std::slice::from_ref(&checked_definitions))?;
        self.definitions = checked_definitions.bounds;
        self.equivalent(definitions.clone(), actual)?;
        let original = connect(Op::And, vec![definitions, rewritten])?;
        let expanded = self.render(clauses)?;
        self.equivalent(original, expanded)
    }

    fn equivalent(&mut self, left: Expression, right: Expression) -> Result<(), String> {
        let equal = application(Op::Equal, Ty::Boolean, vec![left, right])?;
        self.refute(application(Op::Not, Ty::Boolean, vec![equal])?)
    }

    fn variables(
        &mut self,
        expression: &Expression,
        division_free: bool,
    ) -> Result<BTreeSet<String>, String> {
        let mut variables = BTreeSet::new();
        let mut todo = vec![(expression, 0)];
        while let Some((node, depth)) = todo.pop() {
            self.charge(depth)?;
            match node {
                Expression::Variable(name, _) => {
                    variables.insert(name.clone());
                }
                Expression::Number(..) => {}
                Expression::Application(op, _, args) => {
                    if division_free && matches!(op, Op::IntegerDiv | Op::Mod) {
                        return Err("unverified quotient output".into());
                    }
                    todo.extend(args.iter().map(|arg| (arg, depth + 1)));
                }
                _ => return Err("open quotient definition".into()),
            }
        }
        Ok(variables)
    }

    fn rewrite_divisions(
        &mut self,
        expression: &Expression,
        state: &mut DivisionState,
        depth: usize,
    ) -> Result<Expression, String> {
        self.charge(depth)?;
        let Expression::Application(op, sort, args) = expression else {
            return match expression {
                Expression::Number(..) | Expression::Variable(..) => Ok(expression.clone()),
                _ => Err("open division source".into()),
            };
        };
        let arguments = args
            .iter()
            .map(|arg| self.rewrite_divisions(arg, state, depth + 1))
            .collect::<Result<Vec<_>, _>>()?;
        if !matches!(op, Op::IntegerDiv | Op::Mod) {
            return application(*op, *sort, arguments);
        }
        let [numerator, denominator] = arguments.as_slice() else {
            return Err("quotient source arity".into());
        };
        let recipe = self
            .division_recipes
            .get(expression)
            .cloned()
            .ok_or("missing quotient recipe")?;
        if recipe.divisor == 0
            || *recipe.divisor.denom() != 1
            || *sort != Ty::Integer
            || recipe.quotient.sort() != Ty::Integer
            || recipe.remainder.sort() != Ty::Integer
        {
            return Err("quotient recipe signature".into());
        }
        self.equivalent(
            denominator.clone(),
            number(recipe.divisor.clone(), Ty::Integer)?,
        )?;
        let dependencies = self.variables(numerator, true)?;
        if dependencies
            .iter()
            .any(|name| !state.original.contains(name) && !state.meanings.contains_key(name))
        {
            return Err("cyclic quotient definition".into());
        }
        let fresh = recipe.fresh.as_ref();
        if let Some(name) = fresh {
            if !state.auxiliary.contains(name)
                || recipe.quotient != Expression::Variable(name.clone(), Ty::Integer)
            {
                return Err("foreign quotient witness".into());
            }
            if let Some((previous, divisor)) = state.meanings.get(name).cloned() {
                if divisor != recipe.divisor {
                    return Err("quotient divisor alias".into());
                }
                self.equivalent(numerator.clone(), previous)?;
            } else {
                state
                    .meanings
                    .insert(name.clone(), (numerator.clone(), recipe.divisor.clone()));
                state.definitions.extend(self.remainder_range(&recipe)?);
            }
        }
        for output in [&recipe.quotient, &recipe.remainder] {
            if self
                .variables(output, true)?
                .iter()
                .any(|name| !state.original.contains(name) && !state.meanings.contains_key(name))
            {
                return Err("foreign quotient term".into());
            }
        }
        let product = application(
            Op::Mul,
            Ty::Integer,
            vec![
                number(recipe.divisor.clone(), Ty::Integer)?,
                recipe.quotient.clone(),
            ],
        )?;
        let combined = application(
            Op::Add,
            Ty::Integer,
            vec![product, recipe.remainder.clone()],
        )?;
        self.equivalent(numerator.clone(), combined)?;
        if fresh.is_none() {
            let range = connect(Op::And, self.remainder_range(&recipe)?)?;
            self.refute(application(Op::Not, Ty::Boolean, vec![range])?)?;
        }
        Ok(if *op == Op::Mod {
            recipe.remainder
        } else {
            recipe.quotient
        })
    }

    fn remainder_range(&self, recipe: &DivisionRecipe) -> Result<Vec<Expression>, String> {
        Ok(vec![
            application(
                Op::Leq,
                Ty::Boolean,
                vec![
                    number(Rational::from(0), Ty::Integer)?,
                    recipe.remainder.clone(),
                ],
            )?,
            application(
                Op::Leq,
                Ty::Boolean,
                vec![
                    recipe.remainder.clone(),
                    number(recipe.divisor.clone().abs() - 1, Ty::Integer)?,
                ],
            )?,
        ])
    }

    fn substitute(
        &mut self,
        expression: &Expression,
        variable: &str,
        value: &Expression,
        depth: usize,
    ) -> Result<Expression, String> {
        self.charge(depth)?;
        match expression {
            Expression::Variable(name, _) if name == variable => self.copy(value, depth + 1),
            Expression::Application(op, sort, args) => {
                let args = args
                    .iter()
                    .map(|arg| self.substitute(arg, variable, value, depth + 1))
                    .collect::<Result<Vec<_>, _>>()?;
                application(*op, *sort, args)
            }
            Expression::Variable(..) | Expression::Number(..) => Ok(expression.clone()),
            _ => Err("open projection witness".into()),
        }
    }

    fn copy(&mut self, expression: &Expression, depth: usize) -> Result<Expression, String> {
        expression.shifted(0, 0, &self.control, &mut self.remaining, depth)
    }

    fn nodes(&mut self, expression: &Expression) -> Result<usize, String> {
        let mut nodes = 0usize;
        let mut todo = vec![(expression, 0)];
        while let Some((term, depth)) = todo.pop() {
            self.charge(depth)?;
            nodes = nodes.checked_add(1).ok_or("projection size overflow")?;
            if nodes > NODE_BUDGET {
                return Err("projection size budget".into());
            }
            if let Expression::Application(_, _, args) = term {
                todo.extend(args.iter().map(|arg| (arg, depth + 1)));
            }
        }
        Ok(nodes)
    }

    fn extremum(
        &mut self,
        values: Vec<Expression>,
        maximum: bool,
    ) -> Result<Option<Expression>, String> {
        let mut level = values
            .into_iter()
            .map(|value| self.nodes(&value).map(|nodes| (value, nodes)))
            .collect::<Result<Vec<_>, _>>()?;
        while level.len() > 1 {
            let mut next = Vec::new();
            let mut pairs = level.into_iter();
            while let Some((left, left_nodes)) = pairs.next() {
                self.charge(0)?;
                let Some((right, right_nodes)) = pairs.next() else {
                    next.push((left, left_nodes));
                    break;
                };
                let nodes = left_nodes
                    .checked_add(right_nodes)
                    .and_then(|sum| sum.checked_mul(2))
                    .and_then(|sum| sum.checked_add(2))
                    .ok_or("projection size overflow")?;
                if nodes > NODE_BUDGET {
                    return Err("projection size budget".into());
                }
                let comparison = application(
                    if maximum { Op::Geq } else { Op::Leq },
                    Ty::Boolean,
                    vec![self.copy(&left, 0)?, self.copy(&right, 0)?],
                )?;
                let value = application(Op::Ite, left.sort(), vec![comparison, left, right])?;
                next.push((value, nodes));
            }
            level = next;
        }
        Ok(level.pop().map(|(value, _)| value))
    }

    fn witness(&mut self, clause: &Clause, variable: &str) -> Result<Expression, String> {
        let sort = if self.integer { Ty::Integer } else { Ty::Real };
        let mut lower = Vec::new();
        let mut upper = Vec::new();
        for bound in &clause.bounds {
            self.charge(0)?;
            let mut rest = bound.value.clone();
            let Some(coefficient) = rest.terms.remove(variable) else {
                continue;
            };
            let positive = coefficient > 0;
            let endpoint = if self.integer {
                let scale = rest
                    .terms
                    .values()
                    .chain(std::iter::once(&rest.constant))
                    .chain(std::iter::once(&coefficient))
                    .fold(rug::Integer::from(1), |scale, value| {
                        scale.lcm(value.denom())
                    });
                let scale = Rational::from(scale);
                let denominator = coefficient.abs() * &scale;
                rest = rest.scaled(&scale);
                if bound.strict {
                    rest.constant += 1;
                }
                let numerator = application(Op::Sub, sort, vec![self.expression(&rest)?])?;
                let quotient = application(
                    Op::IntegerDiv,
                    sort,
                    vec![numerator, number(denominator, sort)?],
                )?;
                if positive {
                    quotient
                } else {
                    application(Op::Sub, sort, vec![quotient])?
                }
            } else {
                let numerator = application(Op::Sub, sort, vec![self.expression(&rest)?])?;
                application(Op::Div, sort, vec![numerator, number(coefficient, sort)?])?
            };
            if positive {
                upper.push(endpoint);
            } else {
                lower.push(endpoint);
            }
        }
        let lower = self.extremum(lower, true)?;
        let upper = self.extremum(upper, false)?;
        if self.integer {
            return Ok(lower.or(upper).unwrap_or(number(Rational::from(0), sort)?));
        }
        match (lower, upper) {
            (Some(lower), Some(upper)) => application(
                Op::Div,
                sort,
                vec![
                    application(Op::Add, sort, vec![lower, upper])?,
                    number(Rational::from(2), sort)?,
                ],
            ),
            (Some(lower), None) => {
                application(Op::Add, sort, vec![lower, number(Rational::from(1), sort)?])
            }
            (None, Some(upper)) => {
                application(Op::Sub, sort, vec![upper, number(Rational::from(1), sort)?])
            }
            (None, None) => number(Rational::from(0), sort),
        }
    }

    pub(super) fn verify_projection(
        &mut self,
        before: &Clause,
        after: Option<&Clause>,
        variable: &str,
    ) -> Result<(), String> {
        let input = self.render(std::slice::from_ref(before))?;
        let output = self.render(after.map_or(&[], std::slice::from_ref))?;
        let mut todo = vec![&output];
        while let Some(term) = todo.pop() {
            self.charge(0)?;
            match term {
                Expression::Variable(name, _) if name == variable => {
                    return Err("open projection result".into())
                }
                Expression::Application(_, _, args) => todo.extend(args),
                _ => {}
            }
        }
        let not_output = application(Op::Not, Ty::Boolean, vec![output.clone()])?;
        self.refute(connect(Op::And, vec![input.clone(), not_output])?)
            .map_err(|error| format!("forward implication: {error}"))?;
        let witness = self.witness(before, variable)?;
        let instantiated = self.substitute(&input, variable, &witness, 0)?;
        let not_input = application(Op::Not, Ty::Boolean, vec![instantiated])?;
        self.refute(connect(Op::And, vec![output, not_input])?)
            .map_err(|error| format!("witness implication: {error}"))
    }
}
