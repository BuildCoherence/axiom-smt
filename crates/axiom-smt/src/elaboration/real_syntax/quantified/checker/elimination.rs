use std::collections::BTreeMap;

// Local arithmetic checks and residue branches share the caller's work slice.
pub(crate) const ELIMINATION_WORK: usize = 32 * NODE_BUDGET;
use super::*;

mod strategy;
mod verification;
mod witness;

/// Most cases one projection may split into.
const RESIDUE_LIMIT: u32 = 64;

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

#[derive(Clone, Default, PartialEq, Eq)]
struct Clause {
    bounds: Vec<Bound>,
    literals: BTreeMap<String, bool>,
}

type Dnf = Vec<Clause>;

// Keep filters only while collecting alternatives. Subsequent projection
// and definition expansion can change the bounds of a returned clause.
#[derive(Default)]
struct Alternatives(Vec<(u64, Clause)>);

impl Alternatives {
    fn finish(self) -> Dnf {
        self.0.into_iter().map(|(_, clause)| clause).collect()
    }
}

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
    floors: HashMap<String, (Linear, Rational)>,
    /// Typed obligations, with variables renamed in first-seen order, already refuted by the solver.
    refuted: std::collections::HashSet<Expression>,
}

/// One case `variable = modulus * fresh + residue` of a projection whose quotients mention the variable.
struct SplitCase {
    modulus: Rational,
    residue: Rational,
    fresh: String,
    quotients: BTreeMap<String, Linear>,
    transformed: Clause,
}

struct Projected {
    clause: Option<Clause>,
    split: Option<SplitCase>,
}

fn integer_value(value: &Rational) -> Option<rug::Integer> {
    if *value.denom() == 1 {
        Some(value.numer().clone())
    } else {
        None
    }
}

impl Elimination {
    fn new(control: Rc<CheckControl>, integer: bool) -> Self {
        Self {
            control,
            integer,
            divisions: integer,
            fresh: 0,
            remaining: ELIMINATION_WORK,
            terms: BTreeMap::new(),
            quotients: HashMap::new(),
            auxiliary: Vec::new(),
            definitions: Vec::new(),
            division_recipes: HashMap::new(),
            floors: HashMap::new(),
            refuted: std::collections::HashSet::new(),
        }
    }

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

    fn signature(&mut self, clause: &Clause) -> Result<u64, String> {
        use std::collections::hash_map::DefaultHasher;
        use std::hash::{Hash, Hasher};
        let mut mask = 0;
        for bound in &clause.bounds {
            self.charge(0)?;
            // Implication permits different constants and strictness.
            // Only the normalized coefficient map must match exactly.
            let mut hash = DefaultHasher::new();
            bound.value.terms.hash(&mut hash);
            mask |= 1 << (hash.finish() % 64);
        }
        Ok(mask)
    }

    fn covers(&mut self, weaker: &(u64, Clause), stronger: &(u64, Clause)) -> Result<bool, String> {
        self.charge(0)?;
        if weaker.0 & !stronger.0 != 0 {
            return Ok(false);
        }
        let (weaker, stronger) = (&weaker.1, &stronger.1);
        // Simplification keeps at most one bound per direction. Hash
        // collisions can only send more pairs to the exact checks below.
        if weaker.bounds.len() > stronger.bounds.len()
            || weaker.literals.len() > stronger.literals.len()
        {
            return Ok(false);
        }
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

    fn disjoin(
        &mut self,
        alternatives: &mut Alternatives,
        mut clause: Clause,
    ) -> Result<(), String> {
        if !self.simplify(&mut clause)? {
            return Ok(());
        }
        let result = &mut alternatives.0;
        let clause = (self.signature(&clause)?, clause);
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
        let mut result = Alternatives::default();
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
        Ok(result.finish())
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
                let mut alternatives = Alternatives::default();
                let mut result = vec![Clause::default()];
                for arg in args {
                    let next = self.dnf(arg, positive, depth + 1)?;
                    if conjunction {
                        result = self.join(result, next)?;
                    } else {
                        for clause in next {
                            self.disjoin(&mut alternatives, clause)?;
                        }
                    }
                }
                Ok(if conjunction {
                    result
                } else {
                    alternatives.finish()
                })
            }
            Op::Ite if args.len() == 3 => {
                let split = application(
                    Op::Or,
                    Ty::Boolean,
                    vec![
                        application(Op::And, Ty::Boolean, vec![args[0].clone(), args[1].clone()])?,
                        application(
                            Op::And,
                            Ty::Boolean,
                            vec![
                                application(Op::Not, Ty::Boolean, vec![args[0].clone()])?,
                                args[2].clone(),
                            ],
                        )?,
                    ],
                )?;
                self.dnf(&split, positive, depth + 1)
            }
            Op::Lt | Op::Leq | Op::Gt | Op::Geq | Op::Equal | Op::Distinct
                if args.iter().any(contains_ite) =>
            {
                let comparison = Expression::Application(*op, Ty::Boolean, args.clone());
                let (condition, on_true, on_false) = split_first_ite(&comparison)
                    .ok_or("unsupported elimination Boolean operation")?;
                let split = application(
                    Op::Or,
                    Ty::Boolean,
                    vec![
                        application(Op::And, Ty::Boolean, vec![condition.clone(), on_true])?,
                        application(
                            Op::And,
                            Ty::Boolean,
                            vec![
                                application(Op::Not, Ty::Boolean, vec![condition])?,
                                on_false,
                            ],
                        )?,
                    ],
                )?;
                self.dnf(&split, positive, depth + 1)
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
                let mut alternatives = Alternatives::default();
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
                            self.disjoin(&mut alternatives, clause)?;
                        }
                    }
                }
                Ok(if positive {
                    result
                } else {
                    alternatives.finish()
                })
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

    fn endpoint_floor(&mut self, mut value: Linear, divisor: Rational) -> Result<Linear, String> {
        if divisor == 1 {
            return Ok(value);
        }
        // Integer terms with integral scaled coefficients translate the
        // floor exactly. Keeping them outside div exposes cancellation
        // before the next variable would need a residue split.
        let mut integral = Linear::default();
        self.charge_linear(&value)?;
        value.terms.retain(|name, coefficient| {
            let scaled = Rational::from(&*coefficient / &divisor);
            if *scaled.denom() != 1 {
                return true;
            }
            integral.terms.insert(name.clone(), scaled);
            false
        });
        let residual = self.floor(value, divisor)?;
        integral.add(&residual, &Rational::from(1));
        Ok(integral)
    }

    fn floor(&mut self, value: Linear, divisor: Rational) -> Result<Linear, String> {
        if divisor == 1 {
            return Ok(value);
        }
        if value.terms.is_empty() {
            return Ok(Linear::constant((value.constant / divisor).floor()));
        }
        let numerator = self.expression(&value)?;
        let result = self.atom(application(
            Op::IntegerDiv,
            Ty::Integer,
            vec![numerator, number(divisor.clone(), Ty::Integer)?],
        )?)?;
        if let Some((key, _)) = result.terms.iter().next() {
            self.floors.insert(key.clone(), (value, divisor));
        }
        Ok(result)
    }

    fn project_plain(&mut self, clause: Clause, variable: &str) -> Result<Option<Clause>, String> {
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
                        self.endpoint_floor(bound.value.scaled(&Rational::from(-1)), coefficient)?,
                        false,
                    ));
                } else {
                    lower.push((
                        self.endpoint_floor(bound.value.scaled(&Rational::from(-1)), -coefficient)?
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

    /// Over a multiple of all child periods the numerator changes linearly.
    /// Require that shift times the quotient slope to be integral as well.
    fn period(
        &self,
        key: &str,
        variable: &str,
        memo: &mut HashMap<String, (rug::Integer, rug::Integer)>,
    ) -> Option<(rug::Integer, rug::Integer)> {
        if let Some(result) = memo.get(key) {
            return Some(result.clone());
        }
        let (numerator, divisor) = self.floors.get(key)?;
        let mut period = rug::Integer::from(1);
        let mut slope = Rational::new();
        for (name, coefficient) in &numerator.terms {
            self.control.poll().ok()?;
            if name == variable {
                slope += coefficient;
            } else if self.hidden(name, variable) {
                let (step, change) = self.period(name, variable, memo)?;
                period.lcm_mut(&step);
                if period > RESIDUE_LIMIT {
                    return None;
                }
                slope += coefficient.clone() * Rational::from((change, step));
            }
        }
        slope /= integer_value(divisor).filter(|d| *d > 0)?;
        period.lcm_mut(slope.denom());
        if period > RESIDUE_LIMIT {
            return None;
        }
        let result = (period.clone(), integer_value(&(slope * period))?);
        memo.insert(key.to_owned(), result.clone());
        Some(result)
    }

    /// `value` at the case's `variable`, given its quotients there. `None` when a quotient is missing.
    fn at_residue(&self, value: &Linear, variable: &str, split: &SplitCase) -> Option<Linear> {
        let mut result = Linear::constant(value.constant.clone());
        for (name, coefficient) in &value.terms {
            if name == variable {
                result.constant += coefficient.clone() * &split.residue;
                *result.terms.entry(split.fresh.clone()).or_default() +=
                    coefficient.clone() * &split.modulus;
            } else if let Some(quotient) = split.quotients.get(name) {
                result.add(quotient, coefficient);
            } else if self.hidden(name, variable) {
                return None;
            } else {
                *result.terms.entry(name.clone()).or_default() += coefficient;
            }
        }
        result.terms.retain(|_, coefficient| coefficient != &0);
        Some(result)
    }

    /// Records the quotient `key` at the case's `variable`, innermost quotients first.
    fn split_quotient(
        &mut self,
        key: &str,
        variable: &str,
        split: &mut SplitCase,
    ) -> Result<(), String> {
        const NESTED: &str = "nested integer projection";
        self.charge(0)?;
        if split.quotients.contains_key(key) {
            return Ok(());
        }
        let (numerator, divisor) = self.floors.get(key).cloned().ok_or(NESTED)?;
        for inner in numerator.terms.keys() {
            if self.hidden(inner, variable) {
                self.split_quotient(inner, variable, split)?;
            }
        }
        let mut rest = self.at_residue(&numerator, variable, split).ok_or(NESTED)?;
        let slope = rest.terms.remove(&split.fresh).unwrap_or_default() / &divisor;
        if *slope.denom() != 1 {
            return Err(NESTED.into());
        }
        let mut quotient = self.floor(rest, divisor)?;
        if slope != 0 {
            quotient.terms.insert(split.fresh.clone(), slope);
        }
        split.quotients.insert(key.into(), quotient);
        Ok(())
    }

    fn project(&mut self, clause: Clause, variable: &str) -> Result<Vec<Projected>, String> {
        let hidden = clause
            .bounds
            .iter()
            .flat_map(|bound| bound.value.terms.keys())
            .filter(|key| self.hidden(key, variable))
            .cloned()
            .collect::<std::collections::BTreeSet<_>>();
        if hidden.is_empty() {
            return Ok(vec![Projected {
                clause: self.project_plain(clause, variable)?,
                split: None,
            }]);
        }
        let mut modulus = rug::Integer::from(1);
        let mut memo = HashMap::new();
        for key in &hidden {
            let (period, _) = self
                .period(key, variable, &mut memo)
                .ok_or("nested integer projection")?;
            modulus.lcm_mut(&period);
        }
        let modulus = modulus
            .to_u32()
            .filter(|modulus| self.integer && *modulus <= RESIDUE_LIMIT)
            .ok_or("nested integer projection")?;
        let Expression::Variable(fresh, _) = self.variable(Ty::Integer) else {
            return Err("residue variable".into());
        };
        self.terms.insert(
            fresh.clone(),
            Expression::Variable(fresh.clone(), Ty::Integer),
        );
        let mut projected = Vec::new();
        for residue in 0..modulus {
            self.charge(0)?;
            let mut split = SplitCase {
                modulus: Rational::from(modulus),
                residue: Rational::from(residue),
                fresh: fresh.clone(),
                quotients: BTreeMap::new(),
                transformed: Clause {
                    literals: clause.literals.clone(),
                    ..Clause::default()
                },
            };
            for key in &hidden {
                self.split_quotient(key, variable, &mut split)?;
            }
            for bound in &clause.bounds {
                self.charge_linear(&bound.value)?;
                let value = self
                    .at_residue(&bound.value, variable, &split)
                    .ok_or("nested integer projection")?;
                split.transformed.bounds.push(Bound {
                    value,
                    strict: bound.strict,
                });
            }
            let transformed = self.copy_clause(&split.transformed)?;
            projected.push(Projected {
                clause: self.project_plain(transformed, &fresh)?,
                split: Some(split),
            });
        }
        Ok(projected)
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
        if depth == 0
            && !self.integer
            && matches!(expression, Expression::Quantifier(_, Ty::Real, _))
        {
            return self.eliminate_prefix(expression);
        }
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
                if *sort == Ty::Boolean {
                    bound.push(application(Op::True, Ty::Boolean, vec![])?);
                    let on_true = self.eliminate(body, bound, depth + 1)?;
                    bound.pop();
                    bound.push(application(Op::False, Ty::Boolean, vec![])?);
                    let on_false = self.eliminate(body, bound, depth + 1)?;
                    bound.pop();
                    return connect(
                        if *universal { Op::And } else { Op::Or },
                        vec![on_true, on_false],
                    );
                }
                if !numeric(*sort) {
                    return Err("elimination binder sort".into());
                }
                let variable = self.variable(*sort);
                let name = variable.print()?;
                bound.push(variable);
                let body = self.eliminate(body, bound, depth + 1)?;
                bound.pop();
                self.eliminate_bound(body, name, *universal, depth)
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
    // Normalize only Boolean connectives. A negative arithmetic atom stays
    // negated, including the strict boundary of a real inequality.
    fn normalize_connectives(
        &mut self,
        body: Expression,
        negative: bool,
        depth: usize,
    ) -> Result<Expression, String> {
        self.charge(depth)?;
        match body {
            Expression::Application(Op::Not, _, mut args) if args.len() == 1 => {
                self.normalize_connectives(args.remove(0), !negative, depth + 1)
            }
            Expression::Application(op @ (Op::True | Op::False), _, _) => application(
                if (op == Op::True) != negative {
                    Op::True
                } else {
                    Op::False
                },
                Ty::Boolean,
                vec![],
            ),
            Expression::Application(op @ (Op::And | Op::Or), _, args) => {
                let and = (op == Op::And) != negative;
                let join = if and { Op::And } else { Op::Or };
                let mut parts = Vec::new();
                for arg in args {
                    match self.normalize_connectives(arg, negative, depth + 1)? {
                        Expression::Application(inner, _, children) if inner == join => {
                            parts.extend(children)
                        }
                        value @ Expression::Application(k @ (Op::True | Op::False), _, _) => {
                            if (k == Op::True) != and {
                                return Ok(value);
                            }
                        }
                        value => parts.push(value),
                    }
                }
                connect(join, parts)
            }
            atom if negative => application(Op::Not, Ty::Boolean, vec![atom]),
            atom => Ok(atom),
        }
    }

    // Distribute before expanding a product. Domains are nonempty.
    // Each dependent leaf still needs both projection implications.
    fn eliminate_bound(
        &mut self,
        body: Expression,
        name: String,
        universal: bool,
        depth: usize,
    ) -> Result<Expression, String> {
        self.charge(depth)?;
        if !self.integer {
            match self.normalize_connectives(body, false, depth)? {
                Expression::Application(Op::Not, _, mut args) if args.len() == 1 => {
                    let reduced =
                        self.eliminate_bound(args.remove(0), name, !universal, depth + 1)?;
                    return application(Op::Not, Ty::Boolean, vec![reduced]);
                }
                Expression::Application(op @ (Op::And | Op::Or), _, args) => {
                    let distribute = (op == Op::And) == universal;
                    let mut parts = Vec::new();
                    let mut dependent = Vec::new();
                    for arg in args {
                        if !self.variables(&arg, false)?.contains(&name) {
                            parts.push(arg);
                        } else if distribute {
                            parts.push(self.eliminate_bound(
                                arg,
                                name.clone(),
                                universal,
                                depth + 1,
                            )?);
                        } else {
                            dependent.push(arg);
                        }
                    }
                    if !dependent.is_empty() {
                        let local = connect(op, dependent)?;
                        parts.push(self.project_body(local, name, universal, depth)?);
                    }
                    return connect(op, parts);
                }
                atom => return self.project_body(atom, name, universal, depth),
            }
        }
        self.project_body(body, name, universal, depth)
    }

    fn project_body(
        &mut self,
        body: Expression,
        name: String,
        universal: bool,
        depth: usize,
    ) -> Result<Expression, String> {
        self.quotients.clear();
        self.auxiliary.clear();
        self.definitions.clear();
        self.division_recipes.clear();
        let mut clauses = self.dnf(&body, !universal, depth + 1)?;
        self.attach_definitions(&mut clauses)?;
        let original = if universal {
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
            let mut projected = Alternatives::default();
            let mut batch: Vec<(Clause, Clause)> = Vec::new();
            for clause in clauses {
                let before = self.copy_clause(&clause)?;
                let entries = self.project(clause, &variable)?;
                let batched = !self.integer
                    && entries.len() == 1
                    && entries[0].split.is_none()
                    && entries[0]
                        .clause
                        .as_ref()
                        .is_some_and(|after| *after != before);
                if batched {
                    let after = entries.into_iter().next().unwrap().clause.unwrap();
                    batch.push((before, after.clone()));
                    self.disjoin(&mut projected, after)?;
                } else {
                    self.verify_projected(&before, &entries, &variable)
                        .map_err(|error| format!("projection {variable}: {error}"))?;
                    for entry in entries {
                        if let Some(after) = entry.clause {
                            self.disjoin(&mut projected, after)?;
                        }
                    }
                }
            }
            if !batch.is_empty() {
                self.verify_projected_batch(&batch, &variable)
                    .map_err(|error| format!("projection {variable}: {error}"))?;
            }
            clauses = projected.finish();
        }
        let result = self.render(&clauses)?;
        if universal {
            application(Op::Not, Ty::Boolean, vec![result])
        } else {
            Ok(result)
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

fn contains_ite(expression: &Expression) -> bool {
    match expression {
        Expression::Application(Op::Ite, _, _) => true,
        Expression::Application(_, _, args) | Expression::Function(_, _, args) => {
            args.iter().any(contains_ite)
        }
        _ => false,
    }
}

/// The first `ite` in `expression`, with the expression rebuilt using each branch in turn.
/// Returns `(condition, expression_with_then, expression_with_else)`. Does not descend
/// into nested quantifiers.
fn split_first_ite(expression: &Expression) -> Option<(Expression, Expression, Expression)> {
    if let Expression::Application(Op::Ite, _, args) = expression {
        if args.len() == 3 {
            return Some((args[0].clone(), args[1].clone(), args[2].clone()));
        }
        return None;
    }
    let Expression::Application(op, sort, args) = expression else {
        return None;
    };
    for (index, arg) in args.iter().enumerate() {
        if let Some((condition, on_true, on_false)) = split_first_ite(arg) {
            let mut then_args = args.clone();
            then_args[index] = on_true;
            let mut else_args = args.clone();
            else_args[index] = on_false;
            return Some((
                condition,
                Expression::Application(*op, *sort, then_args),
                Expression::Application(*op, *sort, else_args),
            ));
        }
    }
    None
}

/// Whether the source applies `div` or `mod` inside a quantifier body. Linear integer arithmetic has no such
/// operators to eliminate; the only quotients it may project are the ones the eliminator introduces itself.
fn quantified_division(expression: &Expression, quantified: bool) -> bool {
    match expression {
        Expression::Application(op, _, args) => {
            (quantified && matches!(op, Op::IntegerDiv | Op::Mod))
                || args.iter().any(|arg| quantified_division(arg, quantified))
        }
        Expression::Function(_, _, args) => {
            args.iter().any(|arg| quantified_division(arg, quantified))
        }
        Expression::Quantifier(_, _, body) => quantified_division(body, true),
        Expression::Number(..) | Expression::Variable(..) | Expression::Bound(..) => false,
    }
}

fn prepare(
    parsed: &pipe::Parsed,
    dialect: RealSyntaxLogic,
    control: &Rc<CheckControl>,
) -> Option<(Elimination, Vec<Expression>)> {
    let environment = parsed.environment();
    if environment.logic != dialect
        || environment
            .symbols
            .iter()
            .any(|symbol| !symbol.arg_sorts.is_empty())
    {
        return None;
    }
    let elimination = Elimination::new(Rc::clone(control), dialect.is_integer());
    let mut originals = Vec::new();
    for form in parsed.forms() {
        let expression =
            source::read_elimination(form, environment, &|id| Ok(format!("v{id}")), control)
                .ok()?;
        if dialect == RealSyntaxLogic::QfLia && quantified_division(&expression, false) {
            return None;
        }
        let syntax = Syntax::from_tree(form);
        let RealSyntaxOutcome::Prepared(graph) =
            prepare_quantified(syntax.root(), environment, control, NODE_BUDGET)
        else {
            return None;
        };
        if prepared(
            &graph,
            graph.root,
            &[],
            0,
            &|id| Ok(format!("v{id}")),
            control,
            0,
        )
        .ok()?
            != expression
        {
            return None;
        }
        originals.push(expression);
    }
    Some((elimination, originals))
}

/// Pin Boolean guards and real parameters before projection. One is
/// nonzero and neutral for scaling. This is only a proposal: both source
/// readings must agree and the original model check must refute its negation.
pub(crate) fn uniform_model(
    parsed: &pipe::Parsed,
    parent: &Rc<CheckControl>,
) -> Option<ScriptModel> {
    let symbols = &parsed.environment().symbols;
    if !symbols.iter().any(|s| s.result_sort == Ty::Real) || parent.has_work_slice() {
        return None;
    }
    let child = Rc::new(parent.within_work(ELIMINATION_WORK));
    let attempt = || {
        let (mut elimination, originals) = prepare(parsed, RealSyntaxLogic::QfLra, &child)?;
        let mut values = Vec::new();
        let mut names = Vec::new();
        for (id, symbol) in symbols.iter().enumerate() {
            child.poll().ok()?;
            let value = match symbol.result_sort {
                Ty::Boolean => "false",
                Ty::Real => "1.0",
                _ => return None,
            };
            names.push(symbol.name.to_string());
            values.push((
                format!("v{id}"),
                sort_name(symbol.result_sort).ok()?,
                value.to_string(),
            ));
        }
        let model = ScriptModel::from_constants(values);
        if !check_model(&originals, &model, &mut elimination, Rc::clone(&child)) {
            return None;
        }
        model.renamed_constants(&names)
    };
    let model = attempt();
    parent
        .propagate_stop(&child)
        .and_then(|()| parent.poll())
        .ok()?;
    model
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
        let child = Rc::new(control.within_work(ELIMINATION_WORK.checked_mul(assertions)?));
        let result = check(source, logic, Rc::clone(&child));
        control
            .propagate_stop(&child)
            .and_then(|()| control.poll())
            .ok()?;
        return result;
    }
    let (mut elimination, originals) = prepare(&parsed, dialect, &control)?;
    let environment = parsed.environment();
    if matches!(dialect, RealSyntaxLogic::QfNra | RealSyntaxLogic::QfNia)
        && elimination.refutes_instance(&originals).is_some()
    {
        control.poll().ok()?;
        return Some((ScriptAnswer::Unsat, None));
    }
    if dialect == RealSyntaxLogic::QfLia {
        if let Some(model) = super::frobenius::model(&originals, environment, &control) {
            let names = environment
                .symbols
                .iter()
                .map(|symbol| symbol.name.to_string())
                .collect::<Vec<_>>();
            return Some((ScriptAnswer::Sat, Some(model.renamed_constants(&names)?)));
        }
    }
    let mut assertions = Vec::new();
    for expression in &originals {
        assertions.push(elimination.eliminate(expression, &mut Vec::new(), 0).ok()?);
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

// After pinning, discard decided Boolean branches and neutral factors
// before building a DNF. Never distribute over unresolved bound terms.
fn fold_pinned(op: Op, sort: Ty, mut args: Vec<Expression>) -> Option<Expression> {
    use Expression::{Application, Number};
    let truth = |yes: bool| {
        Application(
            if yes { Op::True } else { Op::False },
            Ty::Boolean,
            Vec::new(),
        )
    };
    match (op, args.as_slice()) {
        (Op::Not, [Application(b @ (Op::True | Op::False), _, _)]) => Some(truth(*b == Op::False)),
        (Op::And | Op::Or, _) => {
            let decisive = op == Op::Or;
            if args.contains(&truth(decisive)) {
                return Some(truth(decisive));
            }
            args.retain(|arg| *arg != truth(!decisive));
            match args.len() {
                0 => Some(truth(!decisive)),
                1 => args.pop(),
                _ => application(op, sort, args).ok(),
            }
        }
        (Op::Mul, _) if args.iter().any(|a| matches!(a, Number(v, _) if *v == 0)) => {
            Some(Number(Rational::new(), sort))
        }
        (Op::Mul | Op::Add, [Number(a, _), _]) if *a == i32::from(op == Op::Mul) => args.pop(),
        (Op::Mul | Op::Add, [_, Number(b, _)]) if *b == i32::from(op == Op::Mul) => {
            Some(args.remove(0))
        }
        (Op::Leq | Op::Geq | Op::Gt | Op::Lt, [Number(a, _), Number(b, _)]) => {
            Some(truth(match op {
                Op::Leq => a <= b,
                Op::Geq => a >= b,
                Op::Gt => a > b,
                _ => a < b,
            }))
        }
        _ => application(op, sort, args).ok(),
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
            Expression::Application(op, sort, args) => fold_pinned(
                *op,
                *sort,
                args.iter()
                    .map(|arg| pin(arg, model, control, depth + 1))
                    .collect::<Option<Vec<_>>>()?,
            )?,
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
