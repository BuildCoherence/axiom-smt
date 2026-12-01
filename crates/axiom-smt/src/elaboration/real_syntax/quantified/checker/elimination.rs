use std::collections::BTreeMap;

use super::*;

mod verification;

pub(super) fn application(op: Op, ty: Ty, args: Vec<Expression>) -> Result<Expression, String> {
    if matches!(op, Op::IntegerDiv | Op::Mod) {
        if ty != Ty::Integer
            || args.len() < 2
            || (op == Op::Mod && args.len() != 2)
            || args.iter().any(|arg| arg.sort() != Ty::Integer)
        {
            return Err("elimination division signature".into());
        }
        Ok(Expression::Application(op, ty, args))
    } else {
        super::application(op, ty, args)
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Linear {
    terms: BTreeMap<String, Rational>,
    constant: Rational,
}

impl Linear {
    fn constant(value: Rational) -> Self {
        Self {
            constant: value,
            ..Self::default()
        }
    }

    fn add(&mut self, other: &Self, scale: &Rational) {
        self.constant += other.constant.clone() * scale;
        for (term, coefficient) in &other.terms {
            let entry = self.terms.entry(term.clone()).or_default();
            *entry += coefficient.clone() * scale;
        }
        self.terms.retain(|_, coefficient| coefficient != &0);
    }

    fn scaled(mut self, scale: &Rational) -> Self {
        self.constant *= scale;
        for coefficient in self.terms.values_mut() {
            *coefficient *= scale;
        }
        self.terms.retain(|_, coefficient| coefficient != &0);
        self
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Bound {
    value: Linear,
    strict: bool,
}

#[derive(Clone, Default)]
struct Clause {
    bounds: Vec<Bound>,
    literals: BTreeMap<String, bool>,
}

type Dnf = Vec<Clause>;

#[derive(Clone)]
struct DivisionRecipe {
    divisor: Rational,
    quotient: Expression,
    remainder: Expression,
    fresh: Option<String>,
}

struct Elimination {
    control: Rc<CheckControl>,
    integer: bool,
    divisions: bool,
    fresh: usize,
    remaining: usize,
    terms: BTreeMap<String, Expression>,
    quotients: HashMap<Expression, String>,
    auxiliary: Vec<String>,
    definitions: Vec<Bound>,
    division_recipes: HashMap<Expression, DivisionRecipe>,
}

impl Elimination {
    fn charge(&mut self, depth: usize) -> Result<(), String> {
        tick(&self.control, depth)?;
        self.remaining = self
            .remaining
            .checked_sub(1)
            .ok_or("elimination work budget")?;
        Ok(())
    }

    fn attach_definitions(&mut self, clauses: &mut Dnf) -> Result<(), String> {
        self.charge(0)?;
        let copies = clauses
            .len()
            .checked_mul(self.definitions.len())
            .ok_or("definition expansion size")?;
        if copies > self.remaining {
            return Err("definition expansion budget".into());
        }
        for clause in clauses {
            self.charge(0)?;
            clause
                .bounds
                .try_reserve(self.definitions.len())
                .map_err(|_| "definition expansion allocation")?;
            for index in 0..self.definitions.len() {
                self.charge(0)?;
                let definition = &self.definitions[index];
                let mut cost = 1usize
                    + (definition.value.constant.numer().significant_bits() as usize
                        + definition.value.constant.denom().significant_bits() as usize)
                        .div_ceil(usize::BITS as usize);
                for (name, coefficient) in &definition.value.terms {
                    let words = name.len().div_ceil(std::mem::size_of::<usize>())
                        + (coefficient.numer().significant_bits() as usize
                            + coefficient.denom().significant_bits() as usize)
                            .div_ceil(usize::BITS as usize);
                    cost = cost
                        .checked_add(words.max(1))
                        .ok_or("definition copy size")?;
                }
                self.remaining = self
                    .remaining
                    .checked_sub(cost)
                    .ok_or("definition expansion budget")?;
                self.control.account_work(cost);
                self.control.poll().map_err(|error| format!("{error:?}"))?;
                clause.bounds.push(definition.clone());
            }
        }
        Ok(())
    }

    fn charge_linear(&mut self, value: &Linear) -> Result<(), String> {
        self.charge(0)?;
        let mut cost = (value.constant.numer().significant_bits() as usize
            + value.constant.denom().significant_bits() as usize)
            .div_ceil(usize::BITS as usize);
        for (name, coefficient) in &value.terms {
            self.charge(0)?;
            cost = cost
                .checked_add(
                    name.len().div_ceil(std::mem::size_of::<usize>())
                        + (coefficient.numer().significant_bits() as usize
                            + coefficient.denom().significant_bits() as usize)
                            .div_ceil(usize::BITS as usize),
                )
                .ok_or("linear storage size")?;
        }
        self.remaining = self
            .remaining
            .checked_sub(cost)
            .ok_or("linear storage budget")?;
        self.control.account_work(cost);
        self.control.poll().map_err(|error| format!("{error:?}"))
    }

    fn copy_clause(&mut self, source: &Clause) -> Result<Clause, String> {
        let mut result = Clause::default();
        for bound in &source.bounds {
            self.charge_linear(&bound.value)?;
            result.bounds.push(bound.clone());
        }
        for (name, positive) in &source.literals {
            self.charge(0)?;
            let words = name.len().div_ceil(std::mem::size_of::<usize>());
            self.remaining = self
                .remaining
                .checked_sub(words)
                .ok_or("literal storage budget")?;
            self.control.account_work(words);
            self.control.poll().map_err(|error| format!("{error:?}"))?;
            result.literals.insert(name.clone(), *positive);
        }
        Ok(result)
    }

    fn variable(&mut self, sort: Ty) -> Expression {
        let name = format!("t{}", self.fresh);
        self.fresh += 1;
        Expression::Variable(name, sort)
    }

    fn atom(&mut self, expression: Expression) -> Result<Linear, String> {
        let name = expression.print()?;
        self.terms.insert(name.clone(), expression);
        Ok(Linear {
            terms: BTreeMap::from([(name, Rational::from(1))]),
            constant: Rational::new(),
        })
    }

    fn expression(&mut self, value: &Linear) -> Result<Expression, String> {
        self.charge_linear(value)?;
        let sort = if self.integer { Ty::Integer } else { Ty::Real };
        let mut args = Vec::new();
        if value.constant != 0 || value.terms.is_empty() {
            args.push(number(value.constant.clone(), sort)?);
        }
        for (name, coefficient) in &value.terms {
            let term = self.terms.get(name).ok_or("elimination term")?.shifted(
                0,
                0,
                &self.control,
                &mut self.remaining,
                0,
            )?;
            args.push(if coefficient == &1 {
                term
            } else {
                application(
                    Op::Mul,
                    sort,
                    vec![number(coefficient.clone(), sort)?, term],
                )?
            });
        }
        Ok(if args.len() == 1 {
            args.remove(0)
        } else {
            application(Op::Add, sort, args)?
        })
    }

    fn numeric(&mut self, expression: &Expression, depth: usize) -> Result<Linear, String> {
        self.charge(depth)?;
        let sort = if self.integer { Ty::Integer } else { Ty::Real };
        if expression.sort() != sort {
            return Err("elimination numeric sort".into());
        }
        match expression {
            Expression::Number(value, _) => Ok(Linear::constant(value.clone())),
            Expression::Variable(..) => self.atom(expression.clone()),
            Expression::Application(op, _, args) => match op {
                Op::Add | Op::Sub => {
                    let mut value = Linear::default();
                    for (id, arg) in args.iter().enumerate() {
                        let sign = if *op == Op::Sub && (id > 0 || args.len() == 1) {
                            -1
                        } else {
                            1
                        };
                        value.add(&self.numeric(arg, depth + 1)?, &Rational::from(sign));
                    }
                    Ok(value)
                }
                Op::Mul => {
                    let mut value = Linear::constant(Rational::from(1));
                    for arg in args {
                        let next = self.numeric(arg, depth + 1)?;
                        if next.terms.is_empty() {
                            value = value.scaled(&next.constant);
                        } else if value.terms.is_empty() {
                            value = next.scaled(&value.constant);
                        } else {
                            return Err("nonlinear elimination term".into());
                        }
                    }
                    Ok(value)
                }
                Op::Div if args.len() == 2 && !self.integer => {
                    let denominator = self.numeric(&args[1], depth + 1)?;
                    if !denominator.terms.is_empty() || denominator.constant == 0 {
                        return Err("elimination divisor".into());
                    }
                    Ok(self
                        .numeric(&args[0], depth + 1)?
                        .scaled(&(Rational::from(1) / denominator.constant)))
                }
                Op::IntegerDiv | Op::Mod if self.divisions && args.len() == 2 => {
                    let numerator = self.numeric(&args[0], depth + 1)?;
                    let denominator = self.numeric(&args[1], depth + 1)?;
                    if !denominator.terms.is_empty()
                        || denominator.constant == 0
                        || *denominator.constant.denom() != 1
                    {
                        return Err("elimination integer divisor".into());
                    }
                    let divisor = denominator.constant;
                    if numerator
                        .terms
                        .values()
                        .all(|coefficient| *(coefficient.clone() / &divisor).denom() == 1)
                    {
                        let (quotient, remainder) = numerator
                            .constant
                            .numer()
                            .clone()
                            .div_rem_euc(divisor.numer().clone());
                        let remainder = Rational::from(remainder);
                        let mut value = numerator.scaled(&(Rational::from(1) / &divisor));
                        value.constant = Rational::from(quotient);
                        let checked_quotient = self.expression(&value)?;
                        self.division_recipes.insert(
                            expression.clone(),
                            DivisionRecipe {
                                divisor,
                                quotient: checked_quotient,
                                remainder: number(remainder.clone(), Ty::Integer)?,
                                fresh: None,
                            },
                        );
                        return Ok(if *op == Op::Mod {
                            Linear::constant(remainder)
                        } else {
                            value
                        });
                    }
                    let key = application(
                        Op::IntegerDiv,
                        Ty::Integer,
                        vec![
                            self.expression(&numerator)?,
                            number(divisor.clone(), Ty::Integer)?,
                        ],
                    )?;
                    let quotient = if let Some(name) = self.quotients.get(&key) {
                        Linear {
                            terms: BTreeMap::from([(name.clone(), Rational::from(1))]),
                            constant: Rational::new(),
                        }
                    } else {
                        let variable = self.variable(Ty::Integer);
                        let value = self.atom(variable)?;
                        let name = value.terms.keys().next().unwrap().clone();
                        self.quotients.insert(key, name.clone());
                        self.auxiliary.push(name);
                        let mut remainder = numerator.clone();
                        remainder.add(&value, &(-divisor.clone()));
                        self.definitions.push(Bound {
                            value: remainder.clone().scaled(&Rational::from(-1)),
                            strict: false,
                        });
                        remainder.constant -= divisor.clone().abs() - 1;
                        self.definitions.push(Bound {
                            value: remainder,
                            strict: false,
                        });
                        value
                    };
                    let mut remainder = numerator;
                    remainder.add(&quotient, &(-divisor.clone()));
                    let checked_quotient = self.expression(&quotient)?;
                    let checked_remainder = self.expression(&remainder)?;
                    self.division_recipes.insert(
                        expression.clone(),
                        DivisionRecipe {
                            divisor,
                            quotient: checked_quotient,
                            remainder: checked_remainder,
                            fresh: quotient.terms.keys().next().cloned(),
                        },
                    );
                    Ok(if *op == Op::IntegerDiv {
                        quotient
                    } else {
                        remainder
                    })
                }
                _ => Err("unsupported elimination numeric term".into()),
            },
            _ => Err("open elimination numeric term".into()),
        }
    }

    fn simplify(&mut self, clause: &mut Clause) -> Result<bool, String> {
        let mut bounds: Vec<Bound> = Vec::new();
        for mut bound in clause.bounds.drain(..) {
            self.charge(0)?;
            if bound.value.terms.is_empty() {
                if bound.value.constant > 0 || (bound.value.constant == 0 && bound.strict) {
                    return Ok(false);
                }
                continue;
            }
            let coefficient = bound.value.terms.values().next().unwrap().clone().abs();
            bound.value = bound.value.scaled(&(Rational::from(1) / coefficient));
            if let Some(previous) = bounds
                .iter_mut()
                .find(|previous| previous.value.terms == bound.value.terms)
            {
                if bound.value.constant > previous.value.constant
                    || (bound.value.constant == previous.value.constant && bound.strict)
                {
                    *previous = bound;
                }
            } else {
                bounds.push(bound);
            }
        }
        for (id, left) in bounds.iter().enumerate() {
            for right in &bounds[id + 1..] {
                self.charge(0)?;
                if left.value.terms.len() == right.value.terms.len()
                    && left.value.terms.iter().all(|(name, value)| {
                        right
                            .value
                            .terms
                            .get(name)
                            .is_some_and(|other| other == &(-value.clone()))
                    })
                {
                    let sum = left.value.constant.clone() + &right.value.constant;
                    if sum > 0 || (sum == 0 && (left.strict || right.strict)) {
                        return Ok(false);
                    }
                }
            }
        }
        clause.bounds = bounds;
        Ok(true)
    }

    fn covers(&mut self, weaker: &Clause, stronger: &Clause) -> Result<bool, String> {
        self.charge(0)?;
        for (name, value) in &weaker.literals {
            self.charge(0)?;
            if stronger.literals.get(name) != Some(value) {
                return Ok(false);
            }
        }
        for bound in &weaker.bounds {
            let mut implied = false;
            for other in &stronger.bounds {
                self.charge(0)?;
                if other.value.terms == bound.value.terms
                    && (other.value.constant > bound.value.constant
                        || (other.value.constant == bound.value.constant
                            && (!bound.strict || other.strict)))
                {
                    implied = true;
                    break;
                }
            }
            if !implied {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn disjoin(&mut self, result: &mut Dnf, mut clause: Clause) -> Result<(), String> {
        if !self.simplify(&mut clause)? {
            return Ok(());
        }
        for previous in result.iter() {
            if self.covers(previous, &clause)? {
                return Ok(());
            }
        }
        let mut index = 0;
        while index < result.len() {
            if self.covers(&clause, &result[index])? {
                result.remove(index);
            } else {
                index += 1;
            }
        }
        if result.len() >= super::super::INSTANCE_LIMIT {
            return Err("elimination clause budget".into());
        }
        result.push(clause);
        Ok(())
    }

    fn join(&mut self, left: Dnf, right: Dnf) -> Result<Dnf, String> {
        let mut result = Vec::new();
        for a in &left {
            for b in &right {
                self.charge(0)?;
                let mut clause = self.copy_clause(a)?;
                if b.literals.iter().any(|(name, value)| {
                    clause
                        .literals
                        .get(name)
                        .is_some_and(|other| other != value)
                }) {
                    continue;
                }
                let copied = self.copy_clause(b)?;
                clause.literals.extend(copied.literals);
                clause.bounds.extend(copied.bounds);
                self.disjoin(&mut result, clause)?;
            }
        }
        Ok(result)
    }

    fn dnf(
        &mut self,
        expression: &Expression,
        positive: bool,
        depth: usize,
    ) -> Result<Dnf, String> {
        self.charge(depth)?;
        if expression.sort() != Ty::Boolean {
            return Err("elimination Boolean sort".into());
        }
        let Expression::Application(op, _, args) = expression else {
            if !matches!(expression, Expression::Variable(_, Ty::Boolean)) {
                return Err("elimination Boolean atom".into());
            }
            let name = expression.print()?;
            self.terms.insert(name.clone(), expression.clone());
            return Ok(vec![Clause {
                literals: BTreeMap::from([(name, positive)]),
                ..Clause::default()
            }]);
        };
        match op {
            Op::True | Op::False => Ok(if (*op == Op::True) == positive {
                vec![Clause::default()]
            } else {
                vec![]
            }),
            Op::Not => self.dnf(&args[0], !positive, depth + 1),
            Op::And | Op::Or => {
                let conjunction = (*op == Op::And) == positive;
                let mut result = if conjunction {
                    vec![Clause::default()]
                } else {
                    vec![]
                };
                for arg in args {
                    let next = self.dnf(arg, positive, depth + 1)?;
                    if conjunction {
                        result = self.join(result, next)?;
                    } else {
                        for clause in next {
                            self.disjoin(&mut result, clause)?;
                        }
                    }
                }
                Ok(result)
            }
            Op::Implies if args.len() == 2 => {
                let expression = application(
                    Op::Or,
                    Ty::Boolean,
                    vec![
                        application(Op::Not, Ty::Boolean, vec![args[0].clone()])?,
                        args[1].clone(),
                    ],
                )?;
                self.dnf(&expression, positive, depth + 1)
            }
            Op::Lt | Op::Leq | Op::Gt | Op::Geq | Op::Equal | Op::Distinct
                if args.iter().all(|arg| numeric(arg.sort())) =>
            {
                let mut result = vec![Clause::default()];
                let pairs = (0..args.len()).flat_map(|i| {
                    let end = if *op == Op::Distinct {
                        args.len()
                    } else {
                        (i + 2).min(args.len())
                    };
                    (i + 1..end).map(move |j| (i, j))
                });
                if !positive {
                    result.clear();
                }
                for (a, b) in pairs {
                    self.charge(depth)?;
                    let mut value = self.numeric(&args[a], depth + 1)?;
                    value.add(&self.numeric(&args[b], depth + 1)?, &Rational::from(-1));
                    let reverse = value.clone().scaled(&Rational::from(-1));
                    let make = |value, strict| Clause {
                        bounds: vec![Bound { value, strict }],
                        ..Clause::default()
                    };
                    let equality = *op == Op::Equal;
                    let disequality = *op == Op::Distinct;
                    let next = if equality || disequality {
                        if positive == equality {
                            vec![Clause {
                                bounds: vec![
                                    Bound {
                                        value,
                                        strict: false,
                                    },
                                    Bound {
                                        value: reverse,
                                        strict: false,
                                    },
                                ],
                                ..Clause::default()
                            }]
                        } else {
                            vec![make(value, true), make(reverse, true)]
                        }
                    } else {
                        let mut value = if matches!(op, Op::Gt | Op::Geq) {
                            reverse
                        } else {
                            value
                        };
                        let mut strict = matches!(op, Op::Lt | Op::Gt);
                        if !positive {
                            value = value.scaled(&Rational::from(-1));
                            strict = !strict;
                        }
                        vec![make(value, strict)]
                    };
                    if positive {
                        result = self.join(result, next)?;
                    } else {
                        for clause in next {
                            self.disjoin(&mut result, clause)?;
                        }
                    }
                }
                Ok(result)
            }
            _ => Err("unsupported elimination Boolean operation".into()),
        }
    }

    fn hidden(&self, key: &str, variable: &str) -> bool {
        fn contains(expression: &Expression, variable: &str) -> bool {
            match expression {
                Expression::Variable(name, _) => name == variable,
                Expression::Application(_, _, args) => {
                    args.iter().any(|arg| contains(arg, variable))
                }
                _ => false,
            }
        }
        key != variable
            && self
                .terms
                .get(key)
                .is_some_and(|expression| contains(expression, variable))
    }

    fn floor(&mut self, value: Linear, divisor: Rational) -> Result<Linear, String> {
        if divisor == 1 {
            return Ok(value);
        }
        if value.terms.is_empty() {
            return Ok(Linear::constant((value.constant / divisor).floor()));
        }
        let numerator = self.expression(&value)?;
        self.atom(application(
            Op::IntegerDiv,
            Ty::Integer,
            vec![numerator, number(divisor, Ty::Integer)?],
        )?)
    }

    fn project(&mut self, clause: Clause, variable: &str) -> Result<Option<Clause>, String> {
        let mut result = Clause {
            literals: clause.literals,
            ..Clause::default()
        };
        let mut lower = Vec::new();
        let mut upper = Vec::new();
        for mut bound in clause.bounds {
            self.charge(0)?;
            if bound
                .value
                .terms
                .keys()
                .any(|key| self.hidden(key, variable))
            {
                return Err("nested integer projection".into());
            }
            let Some(coefficient) = bound.value.terms.remove(variable) else {
                result.bounds.push(bound);
                continue;
            };
            if self.integer {
                let scale = bound
                    .value
                    .terms
                    .values()
                    .chain(std::iter::once(&bound.value.constant))
                    .chain(std::iter::once(&coefficient))
                    .fold(rug::Integer::from(1), |scale, value| {
                        scale.lcm(value.denom())
                    });
                let scale = Rational::from(scale);
                bound.value = bound.value.scaled(&scale);
                let coefficient = coefficient * scale;
                if bound.strict {
                    bound.value.constant += 1;
                }
                if coefficient > 0 {
                    upper.push((
                        self.floor(bound.value.scaled(&Rational::from(-1)), coefficient)?,
                        false,
                    ));
                } else {
                    lower.push((
                        self.floor(bound.value.scaled(&Rational::from(-1)), -coefficient)?
                            .scaled(&Rational::from(-1)),
                        false,
                    ));
                }
            } else {
                let value = bound.value.scaled(&(-Rational::from(1) / &coefficient));
                if coefficient > 0 {
                    upper.push((value, bound.strict));
                } else {
                    lower.push((value, bound.strict));
                }
            }
        }
        for (low, low_strict) in &lower {
            for (high, high_strict) in &upper {
                self.charge(0)?;
                let mut value = low.clone();
                value.add(high, &Rational::from(-1));
                result.bounds.push(Bound {
                    value,
                    strict: *low_strict || *high_strict,
                });
            }
        }
        if self.simplify(&mut result)? {
            Ok(Some(result))
        } else {
            Ok(None)
        }
    }

    fn render(&mut self, dnf: &[Clause]) -> Result<Expression, String> {
        let sort = if self.integer { Ty::Integer } else { Ty::Real };
        let mut disjunction = Vec::new();
        for clause in dnf {
            self.charge(0)?;
            let mut conjunction = Vec::new();
            for bound in &clause.bounds {
                self.charge_linear(&bound.value)?;
                let mut bound = bound.clone();
                if self.integer {
                    let scale = bound
                        .value
                        .terms
                        .values()
                        .chain(std::iter::once(&bound.value.constant))
                        .fold(rug::Integer::from(1), |scale, value| {
                            scale.lcm(value.denom())
                        });
                    bound.value = bound.value.scaled(&Rational::from(scale));
                }
                conjunction.push(application(
                    if bound.strict { Op::Lt } else { Op::Leq },
                    Ty::Boolean,
                    vec![
                        self.expression(&bound.value)?,
                        number(Rational::new(), sort)?,
                    ],
                )?);
            }
            for (name, positive) in &clause.literals {
                self.charge(0)?;
                let expression = self.terms.get(name).ok_or("elimination literal")?.shifted(
                    0,
                    0,
                    &self.control,
                    &mut self.remaining,
                    0,
                )?;
                conjunction.push(if *positive {
                    expression
                } else {
                    application(Op::Not, Ty::Boolean, vec![expression])?
                });
            }
            disjunction.push(connect(Op::And, conjunction)?);
        }
        connect(Op::Or, disjunction)
    }

    fn eliminate(
        &mut self,
        expression: &Expression,
        bound: &mut Vec<Expression>,
        depth: usize,
    ) -> Result<Expression, String> {
        self.charge(depth)?;
        match expression {
            Expression::Bound(index, _) => bound
                .get(
                    bound
                        .len()
                        .checked_sub(index + 1)
                        .ok_or("elimination binder")?,
                )
                .cloned()
                .ok_or_else(|| "elimination binder".into()),
            Expression::Quantifier(universal, sort, body) => {
                if !numeric(*sort) {
                    return Err("elimination binder sort".into());
                }
                let variable = self.variable(*sort);
                let name = variable.print()?;
                bound.push(variable);
                let body = self.eliminate(body, bound, depth + 1)?;
                bound.pop();
                self.quotients.clear();
                self.auxiliary.clear();
                self.definitions.clear();
                self.division_recipes.clear();
                let mut clauses = self.dnf(&body, !*universal, depth + 1)?;
                self.attach_definitions(&mut clauses)?;
                let original = if *universal {
                    application(Op::Not, Ty::Boolean, vec![body])?
                } else {
                    body
                };
                self.verify_expansion(&original, &clauses)
                    .map_err(|error| format!("Boolean expansion: {error}"))?;
                let variables = std::iter::once(name)
                    .chain(std::mem::take(&mut self.auxiliary))
                    .collect::<Vec<_>>();
                for variable in variables {
                    let mut projected = Vec::new();
                    for clause in clauses {
                        let before = self.copy_clause(&clause)?;
                        let after = self.project(clause, &variable)?;
                        self.verify_projection(&before, after.as_ref(), &variable)
                            .map_err(|error| format!("projection {variable}: {error}"))?;
                        if let Some(after) = after {
                            projected.push(after);
                        }
                    }
                    clauses = projected;
                }
                let result = self.render(&clauses)?;
                if *universal {
                    application(Op::Not, Ty::Boolean, vec![result])
                } else {
                    Ok(result)
                }
            }
            Expression::Application(op, sort, args) => {
                let args = args
                    .iter()
                    .map(|arg| self.eliminate(arg, bound, depth + 1))
                    .collect::<Result<Vec<_>, _>>()?;
                application(*op, *sort, args)
            }
            Expression::Function(..) => Err("elimination function".into()),
            _ => Ok(expression.clone()),
        }
    }
}

fn connect(op: Op, mut arguments: Vec<Expression>) -> Result<Expression, String> {
    match arguments.len() {
        0 => application(
            if op == Op::And { Op::True } else { Op::False },
            Ty::Boolean,
            vec![],
        ),
        1 => Ok(arguments.remove(0)),
        _ => application(op, Ty::Boolean, arguments),
    }
}

pub(crate) fn check(
    source: &str,
    logic: &str,
    control: Rc<CheckControl>,
) -> Option<(ScriptAnswer, Option<ScriptModel>)> {
    let dialect = match logic {
        "QF_LIA" => RealSyntaxLogic::QfLia,
        "QF_LRA" => RealSyntaxLogic::QfLra,
        "QF_NIA" => RealSyntaxLogic::QfNia,
        "QF_NRA" => RealSyntaxLogic::QfNra,
        _ => return None,
    };
    let parsed = pipe::read_integer(&mut source.as_bytes(), &control, dialect).ok()?;
    if !control.has_work_slice() {
        let assertions = parsed.forms().len().max(1);
        if assertions > super::super::INSTANCE_LIMIT {
            return None;
        }
        let child = Rc::new(control.within_work(NODE_BUDGET.checked_mul(assertions)?));
        let result = check(source, logic, Rc::clone(&child));
        control
            .propagate_stop(&child)
            .and_then(|()| control.poll())
            .ok()?;
        return result;
    }
    let environment = parsed.environment();
    if environment.logic != dialect
        || environment
            .symbols
            .iter()
            .any(|symbol| !symbol.arg_sorts.is_empty())
    {
        return None;
    }
    let mut elimination = Elimination {
        control: Rc::clone(&control),
        integer: dialect.is_integer(),
        divisions: dialect == RealSyntaxLogic::QfNia,
        fresh: 0,
        remaining: NODE_BUDGET,
        terms: BTreeMap::new(),
        quotients: HashMap::new(),
        auxiliary: Vec::new(),
        definitions: Vec::new(),
        division_recipes: HashMap::new(),
    };
    let mut assertions = Vec::new();
    let mut originals = Vec::new();
    for form in parsed.forms() {
        let expression =
            source::read_elimination(form, environment, &|id| Ok(format!("v{id}")), &control)
                .ok()?;
        let syntax = Syntax::from_tree(form);
        let RealSyntaxOutcome::Prepared(graph) =
            prepare_quantified(syntax.root(), environment, &control, NODE_BUDGET)
        else {
            return None;
        };
        if prepared(
            &graph,
            graph.root,
            &[],
            0,
            &|id| Ok(format!("v{id}")),
            &control,
            0,
        )
        .ok()?
            != expression
        {
            return None;
        }
        assertions.push(
            elimination
                .eliminate(&expression, &mut Vec::new(), 0)
                .ok()?,
        );
        originals.push(expression);
    }
    let mut script = ArithmeticScript::new(if dialect.is_integer() {
        "QF_LIA"
    } else {
        "QF_LRA"
    })?;
    let mut text = String::new();
    for (id, symbol) in environment.symbols.iter().enumerate() {
        text.push_str(&format!(
            "(declare-const v{id} {})\n",
            sort_name(symbol.result_sort).ok()?
        ));
    }
    for assertion in assertions {
        text.push_str(&format!("(assert {})\n", assertion.print().ok()?));
    }
    let mut reader = SExprReader::new("eliminated arithmetic");
    reader.feed(text.as_bytes()).ok()?;
    reader.finish();
    while let ReadOutcome::Item(form) = reader.next_form().ok()? {
        let syntax = Syntax::from_tree(&form);
        script.command(syntax.root());
    }
    let (answer, model, level) =
        script.check_refinement(&[], UnsatEvidenceLevel::Lemma, Rc::clone(&control));
    #[cfg(test)]
    let level = faults::evidence(level);
    control.poll().ok()?;
    match answer {
        ScriptAnswer::Unsat if checked_ground_answer(&answer, level) => Some((answer, None)),
        ScriptAnswer::Sat => {
            let names = environment
                .symbols
                .iter()
                .map(|symbol| symbol.name.to_string())
                .collect::<Vec<_>>();
            let model = model?;
            if !check_model(&originals, &model, &mut elimination, Rc::clone(&control)) {
                return None;
            }
            Some((answer, Some(model.renamed_constants(&names)?)))
        }
        _ => None,
    }
}

fn check_model(
    originals: &[Expression],
    model: &ScriptModel,
    elimination: &mut Elimination,
    control: Rc<CheckControl>,
) -> bool {
    fn pin(
        expression: &Expression,
        model: &ScriptModel,
        control: &CheckControl,
        depth: usize,
    ) -> Option<Expression> {
        tick(control, depth).ok()?;
        Some(match expression {
            Expression::Variable(name, sort) => {
                existential::literal_value(model, name, *sort, control)?
            }
            Expression::Quantifier(universal, sort, body) => Expression::Quantifier(
                *universal,
                *sort,
                Box::new(pin(body, model, control, depth + 1)?),
            ),
            Expression::Application(op, sort, args) => application(
                *op,
                *sort,
                args.iter()
                    .map(|arg| pin(arg, model, control, depth + 1))
                    .collect::<Option<Vec<_>>>()?,
            )
            .ok()?,
            Expression::Function(..) => return None,
            _ => expression.clone(),
        })
    }
    let reduced = originals
        .iter()
        .map(|original| {
            let pinned = pin(original, model, &control, 0)?;
            elimination.eliminate(&pinned, &mut Vec::new(), 0).ok()
        })
        .collect::<Option<Vec<_>>>();
    let Some(reduced) = reduced else {
        return false;
    };
    let Ok(body) = connect(Op::And, reduced) else {
        return false;
    };
    let Ok(body) = application(Op::Not, Ty::Boolean, vec![body]).and_then(|body| body.print())
    else {
        return false;
    };
    let Some(mut script) = ArithmeticScript::new(if elimination.integer {
        "QF_LIA"
    } else {
        "QF_LRA"
    }) else {
        return false;
    };
    let mut reader = SExprReader::new("original quantified model check");
    if reader.feed(format!("(assert {body})").as_bytes()).is_err() {
        return false;
    }
    reader.finish();
    while let Ok(ReadOutcome::Item(form)) = reader.next_form() {
        let syntax = Syntax::from_tree(&form);
        script.command(syntax.root());
    }
    let (answer, _, level) = script.check_refinement(&[], UnsatEvidenceLevel::Lemma, control);
    #[cfg(test)]
    let level = faults::evidence(level);
    checked_ground_answer(&answer, level)
}

#[cfg(test)]
#[path = "elimination_tests.rs"]
mod tests;
