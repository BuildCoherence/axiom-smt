use super::*;
use std::collections::BTreeSet;

/// For each signed coefficient vector, retain the strongest bound.
/// An open endpoint wins a tie at the same constant.
type BoundIndex = HashMap<BTreeMap<String, Rational>, (Rational, bool)>;

struct DivisionState {
    original: BTreeSet<String>,
    auxiliary: BTreeSet<String>,
    meanings: BTreeMap<String, (Expression, Rational)>,
    definitions: Vec<Expression>,
}

/// Canonical atom key for `div(remainder, d)` after splitting: constant first, then terms in
/// sorted order. Both spellings of one split remainder produce the same key.
fn remainder_key(remainder: &Linear, denominator: &Rational) -> String {
    let mut key = format!("div#{}#{}", denominator, remainder.constant);
    for (name, coefficient) in &remainder.terms {
        key.push_str(&format!(",{}:{}", name, coefficient));
    }
    key
}

impl Elimination {
    pub(super) fn refute(&mut self, expression: Expression) -> Result<(), String> {
        self.refute_budgeted(expression, NODE_BUDGET)
    }

    /// Normal form of a numeric expression as a linear form over opaque atoms (keyed by their printed
    /// spelling). `None` when the expression is not linear in its atoms. Sound over the rationals, hence
    /// over integers too; `Div` only scales by a nonzero constant, other operations stay opaque.
    fn linear_of(expression: &Expression, depth: usize) -> Option<Linear> {
        if depth > 512 {
            return None;
        }
        match expression {
            Expression::Number(value, _) => Some(Linear::constant(value.clone())),
            Expression::Variable(name, _) => Some(Linear {
                terms: BTreeMap::from([(name.clone(), Rational::from(1))]),
                constant: Rational::new(),
            }),
            Expression::Application(op, _, args) => match op {
                Op::Add | Op::Sub => {
                    let mut value = Linear::default();
                    for (id, arg) in args.iter().enumerate() {
                        let sign = if *op == Op::Sub && (id > 0 || args.len() == 1) {
                            -1
                        } else {
                            1
                        };
                        value.add(&Self::linear_of(arg, depth + 1)?, &Rational::from(sign));
                    }
                    Some(value)
                }
                Op::Mul => {
                    let mut scale = Rational::from(1);
                    let mut base: Option<Linear> = None;
                    for arg in args {
                        let next = Self::linear_of(arg, depth + 1)?;
                        if next.terms.is_empty() {
                            scale *= next.constant;
                        } else if base.is_none() {
                            base = Some(next);
                        } else {
                            return None;
                        }
                    }
                    Some(match base {
                        Some(base) => base.scaled(&scale),
                        None => Linear::constant(scale),
                    })
                }
                Op::Div if args.len() == 2 => {
                    let denominator = Self::linear_of(&args[1], depth + 1)?;
                    if !denominator.terms.is_empty() || denominator.constant == 0 {
                        return None;
                    }
                    Some(
                        Self::linear_of(&args[0], depth + 1)?
                            .scaled(&(Rational::from(1) / denominator.constant)),
                    )
                }
                _ => Some(Linear {
                    terms: BTreeMap::from([(expression.print().ok()?, Rational::from(1))]),
                    constant: Rational::new(),
                }),
            },
            _ => None,
        }
    }

    /// A term `coeff * div(numerator, d) + remainder` with a positive integer constant divisor and
    /// a linear remainder, if the expression has that shape.
    fn div_term(
        expression: &Expression,
        depth: usize,
    ) -> Option<(Linear, Rational, Rational, Linear)> {
        if depth > 512 {
            return None;
        }
        let Expression::Application(op, _, args) = expression else {
            return None;
        };
        match op {
            Op::IntegerDiv if args.len() == 2 => {
                let Expression::Number(denominator, Ty::Integer) = &args[1] else {
                    return None;
                };
                if *denominator.denom() != 1 || *denominator <= 0 {
                    return None;
                }
                Some((
                    Self::linear_of(&args[0], 0)?,
                    denominator.clone(),
                    Rational::from(1),
                    Linear::default(),
                ))
            }
            Op::Mul => {
                let mut inner: Option<(Linear, Rational, Rational, Linear)> = None;
                let mut scale = Rational::from(1);
                for arg in args {
                    if let Some(term) = Self::div_term(arg, depth + 1) {
                        if inner.replace(term).is_some() {
                            return None;
                        }
                    } else {
                        let constant = Self::linear_of(arg, depth + 1)?;
                        if !constant.terms.is_empty() {
                            return None;
                        }
                        scale *= constant.constant;
                    }
                }
                let (numerator, d, coeff, remainder) = inner?;
                Some((
                    numerator,
                    d,
                    coeff * scale.clone(),
                    remainder.scaled(&scale),
                ))
            }
            Op::Add | Op::Sub => {
                let mut inner: Option<(Linear, Rational, Rational, Linear)> = None;
                let mut remainder = Linear::default();
                for (id, arg) in args.iter().enumerate() {
                    let sign = if *op == Op::Sub && (id > 0 || args.len() == 1) {
                        -1
                    } else {
                        1
                    };
                    if let Some((numerator, d, coeff, inner_remainder)) =
                        Self::div_term(arg, depth + 1)
                    {
                        if inner.is_some() {
                            return None;
                        }
                        inner = Some((
                            numerator,
                            d,
                            coeff * Rational::from(sign),
                            inner_remainder.scaled(&Rational::from(sign)),
                        ));
                    } else {
                        remainder.add(&Self::linear_of(arg, depth + 1)?, &Rational::from(sign));
                    }
                }
                let (numerator, d, coeff, inner_remainder) = inner?;
                remainder.add(&inner_remainder, &Rational::from(1));
                Some((numerator, d, coeff, remainder))
            }
            _ => None,
        }
    }

    /// `linear_of` with floor division split: `div(N, d)` becomes the part of `N` divisible by `d`
    /// plus an atom for the remainder, so `div(k*d*x + N, d) = k*x + div(N, d)` normalizes.
    fn split_of(expression: &Expression, depth: usize) -> Option<Linear> {
        if depth > 512 {
            return None;
        }
        match expression {
            Expression::Application(Op::IntegerDiv, _, args) if args.len() == 2 => {
                let Expression::Number(denominator, Ty::Integer) = &args[1] else {
                    return None;
                };
                if *denominator.denom() != 1 || *denominator <= 0 {
                    return None;
                }
                let numerator = Self::linear_of(&args[0], 0)?;
                let mut quotient = Linear::default();
                let mut remainder = Linear::default();
                for (name, coefficient) in numerator.terms {
                    if *coefficient.denom() != 1 {
                        return None;
                    }
                    let scaled = coefficient.clone() / denominator.clone();
                    if *scaled.denom() == 1 {
                        quotient.terms.insert(name, scaled);
                    } else {
                        remainder.terms.insert(name, coefficient);
                    }
                }
                if *numerator.constant.denom() != 1 {
                    return None;
                }
                let q = (numerator.constant.clone() / denominator).floor();
                quotient.constant = q.clone();
                remainder.constant = numerator.constant - q * denominator;
                let key = remainder_key(&remainder, denominator);
                quotient.terms.insert(key, Rational::from(1));
                Some(quotient)
            }
            Expression::Application(Op::Add | Op::Sub, _, args) => {
                let mut value = Linear::default();
                for (id, arg) in args.iter().enumerate() {
                    let sign = if matches!(expression, Expression::Application(Op::Sub, _, _))
                        && (id > 0 || args.len() == 1)
                    {
                        -1
                    } else {
                        1
                    };
                    value.add(&Self::split_of(arg, depth + 1)?, &Rational::from(sign));
                }
                Some(value)
            }
            Expression::Application(Op::Mul, _, args) => {
                let mut scale = Rational::from(1);
                let mut base: Option<Linear> = None;
                for arg in args {
                    let next = Self::split_of(arg, depth + 1)?;
                    if next.terms.is_empty() {
                        scale *= next.constant;
                    } else if base.is_none() {
                        base = Some(next);
                    } else {
                        return None;
                    }
                }
                Some(match base {
                    Some(base) => base.scaled(&scale),
                    None => Linear::constant(scale),
                })
            }
            _ => Self::linear_of(expression, depth),
        }
    }

    /// A comparison as a sorted set of canonical `linear <= 0` / `< 0` constraints. Floor division by a
    /// positive integer constant is rewritten through its characterization (`x <= div(N, d)` iff
    /// `d * x <= N`, `div(N, d) <= x` iff `N <= d * x + d - 1`), so both spellings of one bound agree.
    fn comparison(expression: &Expression) -> Option<Vec<(Linear, bool)>> {
        let Expression::Application(op, _, args) = expression else {
            return None;
        };
        if args.len() != 2 || !matches!(op, Op::Leq | Op::Lt | Op::Gt | Op::Geq | Op::Equal) {
            return None;
        }
        let shift = |value: Linear, delta: Rational| Linear {
            terms: value.terms,
            constant: value.constant + delta,
        };
        let mut constraints: Vec<(Linear, bool)> = Vec::new();
        let div_side = Self::div_term(&args[0], 0)
            .zip(Self::linear_of(&args[1], 0))
            .map(|(term, other)| (term, other, false))
            .or_else(|| {
                Self::div_term(&args[1], 0)
                    .zip(Self::linear_of(&args[0], 0))
                    .map(|(term, other)| (term, other, true))
            });
        if let Some(((numerator, d, mut coeff, remainder), mut other, flipped)) = div_side {
            if coeff == 0 {
                return None;
            }
            // `coeff * div(N, d) + remainder OP other` is `coeff * div(N, d) OP (other - remainder)`.
            other.add(&remainder, &Rational::from(-1));
            let mut op = *op;
            if flipped {
                op = match op {
                    Op::Leq => Op::Geq,
                    Op::Geq => Op::Leq,
                    Op::Lt => Op::Gt,
                    Op::Gt => Op::Lt,
                    other => other,
                };
            }
            if coeff < 0 {
                coeff = -coeff;
                other = other.scaled(&Rational::from(-1));
                op = match op {
                    Op::Leq => Op::Geq,
                    Op::Geq => Op::Leq,
                    Op::Lt => Op::Gt,
                    Op::Gt => Op::Lt,
                    other => other,
                };
            }
            // Bound the division value `y = other / coeff`: `div <= y` iff `N - d*y <= d - 1`,
            // `div >= y` iff `d*y - N <= 0`, strict forms shift by one.
            let y = other.scaled(&(Rational::from(1) / coeff));
            // The one-unit shifts below require integer endpoints.
            if y.terms
                .values()
                .chain([&y.constant])
                .any(|x| *x.denom() != 1)
            {
                return None;
            }
            let upper = |y: &Linear| {
                let mut value = numerator.clone();
                value.add(&y.clone().scaled(&d), &Rational::from(-1));
                value
            };
            let lower = |y: &Linear| {
                let mut value = y.clone().scaled(&d);
                value.add(&numerator, &Rational::from(-1));
                value
            };
            match op {
                Op::Leq => {
                    constraints.push((shift(upper(&y), -(d.clone() - Rational::from(1))), false))
                }
                Op::Lt => constraints.push((shift(upper(&y), Rational::from(1)), false)),
                Op::Geq => constraints.push((lower(&y), false)),
                Op::Gt => constraints.push((shift(lower(&y), d.clone()), false)),
                Op::Equal if numeric(args[0].sort()) || numeric(args[1].sort()) => {
                    constraints.push((shift(upper(&y), -(d.clone() - Rational::from(1))), false));
                    constraints.push((lower(&y), false));
                }
                _ => return None,
            }
        } else if let (Some(left), Some(right)) =
            (Self::linear_of(&args[0], 0), Self::linear_of(&args[1], 0))
        {
            let mut value = left;
            value.add(&right, &Rational::from(-1));
            match op {
                Op::Leq => constraints.push((value, false)),
                Op::Lt => constraints.push((value, true)),
                Op::Geq => constraints.push((value.scaled(&Rational::from(-1)), false)),
                Op::Gt => constraints.push((value.scaled(&Rational::from(-1)), true)),
                Op::Equal if numeric(args[0].sort()) => {
                    constraints.push((value.clone(), false));
                    constraints.push((value.scaled(&Rational::from(-1)), false));
                }
                _ => return None,
            }
        } else {
            return None;
        }
        if args[0].sort() == Ty::Integer && args[1].sort() == Ty::Integer {
            // Over integers `L < 0` is `L + 1 <= 0`; normalize so strict and shifted
            // non-strict spellings of one bound agree.
            for (value, strict) in &mut constraints {
                if *strict {
                    value.constant += Rational::from(1);
                    *strict = false;
                }
            }
        }
        constraints.sort_by(|a, b| {
            a.0.terms
                .cmp(&b.0.terms)
                .then_with(|| a.0.constant.cmp(&b.0.constant))
                .then_with(|| a.1.cmp(&b.1))
        });
        Some(constraints)
    }

    /// Whether two ground expressions are equal by linear normalization alone: arithmetic terms up to
    /// constant scaling, comparisons up to moving terms across, and Boolean structure pairwise.
    fn bool_eq(left: &Expression, right: &Expression, depth: usize) -> bool {
        if depth > 512 || left == right {
            return left == right;
        }
        if numeric(left.sort()) && numeric(right.sort()) {
            return Self::linear_of(left, 0)
                .zip(Self::linear_of(right, 0))
                .is_some_and(|(a, b)| a == b)
                || Self::split_of(left, 0)
                    .zip(Self::split_of(right, 0))
                    .is_some_and(|(a, b)| a == b);
        }
        let (Expression::Application(op, _, args), Expression::Application(other, _, other_args)) =
            (left, right)
        else {
            return false;
        };
        match op {
            Op::Leq | Op::Lt | Op::Gt | Op::Geq => {
                matches!(other, Op::Leq | Op::Lt | Op::Gt | Op::Geq)
                    && Self::comparison(left)
                        .zip(Self::comparison(right))
                        .is_some_and(|(a, b)| a == b)
            }
            Op::Equal if *other == Op::Equal && args.len() == 2 && other_args.len() == 2 => {
                if numeric(args[0].sort()) && numeric(other_args[0].sort()) {
                    return Self::comparison(left)
                        .zip(Self::comparison(right))
                        .is_some_and(|(a, b)| a == b);
                }
                Self::bool_eq(&args[0], &other_args[0], depth + 1)
                    && Self::bool_eq(&args[1], &other_args[1], depth + 1)
            }
            Op::Not if *other == Op::Not && args.len() == 1 && other_args.len() == 1 => {
                Self::bool_eq(&args[0], &other_args[0], depth + 1)
            }
            Op::And | Op::Or => {
                *op == *other
                    && Self::flatten(op, args, depth)
                        .zip(Self::flatten(other, other_args, depth))
                        .is_some_and(|(left, right)| {
                            if left.len() != right.len() {
                                return false;
                            }
                            // Drop syntactically identical operands first so the bounded
                            // backtracking matching only sees genuinely respelled ones.
                            let mut remaining: Vec<Expression> = right;
                            let mut rest: Vec<Expression> = Vec::new();
                            for item in left {
                                match remaining.iter().position(|other| *other == item) {
                                    Some(at) => {
                                        remaining.remove(at);
                                    }
                                    None => rest.push(item),
                                }
                            }
                            rest.len() == remaining.len()
                                && rest.len() <= 32
                                && Self::match_all(&rest, &remaining, 0, 0, depth, &mut 4096)
                        })
            }
            _ => false,
        }
    }

    /// The operands of a (possibly nested) `And`/`Or`, flattened in order.
    fn flatten(op: &Op, args: &[Expression], depth: usize) -> Option<Vec<Expression>> {
        if depth > 512 {
            return None;
        }
        let mut flat = Vec::new();
        for arg in args {
            if let Expression::Application(inner, _, inner_args) = arg {
                if inner == op {
                    flat.extend(Self::flatten(inner, inner_args, depth + 1)?);
                    continue;
                }
            }
            flat.push(arg.clone());
        }
        Some(flat)
    }

    /// Whether every left conjunct/disjunct matches a distinct right one under `bool_eq`.
    fn match_all(
        left: &[Expression],
        right: &[Expression],
        index: usize,
        used: u32,
        depth: usize,
        budget: &mut u32,
    ) -> bool {
        if index == left.len() {
            return true;
        }
        for candidate in 0..right.len() {
            if *budget == 0 {
                return false;
            }
            *budget -= 1;
            if used & (1 << candidate) == 0
                && Self::bool_eq(&left[index], &right[candidate], depth + 1)
                && Self::match_all(
                    left,
                    right,
                    index + 1,
                    used | (1 << candidate),
                    depth,
                    budget,
                )
            {
                return true;
            }
        }
        false
    }

    /// The typed obligation with variables renamed `v0, v1, ...` in first-seen order, so obligations
    /// differing only in fresh names share a cache entry.
    fn refute_key(expression: &Expression) -> Option<Expression> {
        fn renamed(
            expression: &Expression,
            names: &mut BTreeMap<String, String>,
        ) -> Option<Expression> {
            Some(match expression {
                Expression::Number(..) => expression.clone(),
                Expression::Variable(name, sort) => {
                    let id = names.len();
                    Expression::Variable(
                        names
                            .entry(name.clone())
                            .or_insert_with(|| format!("v{id}"))
                            .clone(),
                        *sort,
                    )
                }
                Expression::Application(op, sort, args) => Expression::Application(
                    *op,
                    *sort,
                    args.iter()
                        .map(|arg| renamed(arg, names))
                        .collect::<Option<Vec<_>>>()?,
                ),
                _ => return None,
            })
        }
        let mut names = BTreeMap::new();
        renamed(expression, &mut names)
    }

    fn refute_budgeted(&mut self, expression: Expression, work: usize) -> Result<(), String> {
        if let Expression::Application(Op::Not, _, args) = &expression {
            if let [Expression::Application(Op::Equal, _, pair)] = args.as_slice() {
                if let [left, right] = pair.as_slice() {
                    if Self::bool_eq(left, right, 0) {
                        self.charge(0)?;
                        return Ok(());
                    }
                }
            }
        }
        let key = Self::refute_key(&expression);
        if key.as_ref().is_some_and(|key| self.refuted.contains(key)) {
            self.charge(0)?;
            return Ok(());
        }
        let script = self.obligation(&expression)?;
        let control = Rc::new(self.control.within_work(work));
        let (answer, _, level) =
            script.check_refinement(&[], UnsatEvidenceLevel::Lemma, Rc::clone(&control));
        self.control
            .propagate_stop(&control)
            .map_err(|error| format!("{error:?}"))?;
        #[cfg(test)]
        let level = faults::evidence(level);
        self.charge(0)?;
        if checked_ground_answer(&answer, level) {
            if let Some(key) =
                key.filter(|_| self.refuted.len() < super::super::super::INSTANCE_LIMIT)
            {
                self.refuted.insert(key);
            }
            Ok(())
        } else {
            Err("unchecked projection obligation".into())
        }
    }

    pub(super) fn obligation(
        &mut self,
        expression: &Expression,
    ) -> Result<ArithmeticScript, String> {
        let mut declarations = BTreeMap::new();
        let mut todo = vec![(expression, 0)];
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
        Ok(script)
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

    pub(super) fn variables(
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
        self.verify_projection_budgeted(before, after, variable, NODE_BUDGET)
    }

    fn verify_projection_budgeted(
        &mut self,
        before: &Clause,
        after: Option<&Clause>,
        variable: &str,
        work: usize,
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
        if after == Some(before) {
            // Projection returned the clause unchanged: the variable occurs in no
            // bound, so the projection obligation is syntactic identity.
            return Ok(());
        }
        if self.integer {
            let Some(after) = after else {
                return self
                    .refute_budgeted(input, work)
                    .map_err(|error| format!("empty projection: {error}"));
            };
            let derived = self.integer_projection(before, variable, work)?;
            if !self.implied(after, &derived)? {
                let not_output = application(Op::Not, Ty::Boolean, vec![output.clone()])?;
                self.refute_budgeted(connect(Op::And, vec![input, not_output])?, work)
                    .map_err(|error| format!("forward implication: {error}"))?;
            }
            return self.verify_integer_backward(&derived, after, output, work);
        }
        let not_output = application(Op::Not, Ty::Boolean, vec![output.clone()])?;
        self.refute_budgeted(connect(Op::And, vec![input.clone(), not_output])?, work)
            .map_err(|error| format!("forward implication: {error}"))?;
        let witness = self.witness(before, variable)?;
        let instantiated = self.substitute(&input, variable, &witness, 0)?;
        let not_input = application(Op::Not, Ty::Boolean, vec![instantiated])?;
        self.refute_budgeted(connect(Op::And, vec![output, not_input])?, work)
            .map_err(|error| format!("witness implication: {error}"))?;
        Ok(())
    }

    /// Integer endpoint of a bound on `variable`, mirroring `project_plain`:
    /// returns `(is_lower, endpoint)` where the endpoint is the integer
    /// ceiling (lower bound) or floor (upper bound) of the bound's
    /// rational endpoint. `None` when the bound does not mention `variable`.
    fn integer_endpoint(
        &mut self,
        bound: &Bound,
        variable: &str,
    ) -> Result<Option<(bool, Linear)>, String> {
        let Some(coefficient) = bound.value.terms.get(variable).cloned() else {
            return Ok(None);
        };
        if coefficient == 0 {
            return Ok(None);
        }
        let mut bound = bound.clone();
        bound.value.terms.remove(variable);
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
            Ok(Some((
                false,
                self.endpoint_floor(bound.value.scaled(&Rational::from(-1)), coefficient)?,
            )))
        } else {
            Ok(Some((
                true,
                self.endpoint_floor(bound.value.scaled(&Rational::from(-1)), -coefficient)?
                    .scaled(&Rational::from(-1)),
            )))
        }
    }

    /// The integer projection of `before`, derived without `project`: its bounds and literals that do not mention
    /// `variable`, plus `lower <= upper` for every pair of endpoints. The refuter proves that each bound on
    /// `variable` holds exactly from its integer endpoint onward, so some integer satisfies all of them if and
    /// only if no lower endpoint exceeds an upper one.
    fn integer_projection(
        &mut self,
        before: &Clause,
        variable: &str,
        work: usize,
    ) -> Result<Clause, String> {
        let mut derived = Clause {
            literals: before.literals.clone(),
            ..Clause::default()
        };
        let (mut lowers, mut uppers) = (Vec::new(), Vec::new());
        for bound in &before.bounds {
            self.charge(0)?;
            let Some((is_lower, endpoint)) = self.integer_endpoint(bound, variable)? else {
                self.charge_linear(&bound.value)?;
                derived.bounds.push(bound.clone());
                continue;
            };
            self.verify_endpoint(bound, variable, is_lower, &endpoint, work)
                .map_err(|error| format!("endpoint exactness: {error}"))?;
            if is_lower {
                lowers.push(endpoint);
            } else {
                uppers.push(endpoint);
            }
        }
        for lower in &lowers {
            for upper in &uppers {
                self.charge_linear(lower)?;
                let mut value = lower.clone();
                value.add(upper, &Rational::from(-1));
                derived.bounds.push(Bound {
                    value,
                    strict: false,
                });
            }
        }
        Ok(derived)
    }

    /// `bound` holds at a value of `variable` if and only if the value is on the right side of the integer
    /// `endpoint`. The value is a fresh constant, so refuting a disagreement covers every integer. One small
    /// obligation per bound: a disjunction over all of them multiplies the case splits on their quotients.
    fn verify_endpoint(
        &mut self,
        bound: &Bound,
        variable: &str,
        is_lower: bool,
        endpoint: &Linear,
        work: usize,
    ) -> Result<(), String> {
        let value = self.variable(Ty::Integer);
        let single = Clause {
            bounds: vec![bound.clone()],
            ..Clause::default()
        };
        let rendered = self.render(std::slice::from_ref(&single))?;
        let bounded = self.substitute(&rendered, variable, &value, 0)?;
        let endpoint = self.expression(endpoint)?;
        let beyond = application(
            Op::Leq,
            Ty::Boolean,
            if is_lower {
                vec![endpoint, value]
            } else {
                vec![value, endpoint]
            },
        )?;
        let equal = application(Op::Equal, Ty::Boolean, vec![bounded, beyond])?;
        self.refute_budgeted(application(Op::Not, Ty::Boolean, vec![equal])?, work)
    }

    /// `after` implies every literal and bound of `derived`; the refuter proves the bounds that no single bound
    /// of `after` covers.
    fn verify_integer_backward(
        &mut self,
        derived: &Clause,
        after: &Clause,
        output: Expression,
        work: usize,
    ) -> Result<(), String> {
        if derived
            .literals
            .iter()
            .any(|(name, value)| after.literals.get(name) != Some(value))
        {
            return Err("projection literal".into());
        }
        let index = self.index_bounds(after)?;
        let mut uncovered = Clause::default();
        for bound in &derived.bounds {
            self.charge(0)?;
            if !Self::bound_covers(bound, &index) {
                uncovered.bounds.push(bound.clone());
            }
        }
        if uncovered.bounds.is_empty() {
            return Ok(());
        }
        let covered = self.render(std::slice::from_ref(&uncovered))?;
        let gap = application(Op::Not, Ty::Boolean, vec![covered])?;
        self.refute_budgeted(connect(Op::And, vec![output, gap])?, work)
            .map_err(|error| format!("endpoint gap: {error}"))
    }

    /// Whether every literal of `weaker` is one of `stronger` and every bound follows from a single one of its
    /// bounds.
    fn implied(&mut self, weaker: &Clause, stronger: &Clause) -> Result<bool, String> {
        if weaker
            .literals
            .iter()
            .any(|(name, value)| stronger.literals.get(name) != Some(value))
        {
            return Ok(false);
        }
        let index = self.index_bounds(stronger)?;
        for bound in &weaker.bounds {
            self.charge(0)?;
            if !Self::bound_covers(bound, &index) {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn unit_bound(value: &Linear) -> Option<Linear> {
        let first = value.terms.values().next()?.clone().abs();
        Some(value.clone().scaled(&(Rational::from(1) / first)))
    }

    fn index_bounds(&mut self, clause: &Clause) -> Result<BoundIndex, String> {
        let mut index = BoundIndex::new();
        for bound in &clause.bounds {
            self.charge(0)?;
            if let Some(value) = Self::unit_bound(&bound.value) {
                let strength = (value.constant, bound.strict);
                let best = index.entry(value.terms).or_insert_with(|| strength.clone());
                if strength > *best {
                    *best = strength;
                }
            }
        }
        Ok(index)
    }

    /// Whether `wanted` is trivially true or follows from a single bound
    /// with identical terms up to positive scaling.
    fn bound_covers(wanted: &Bound, index: &BoundIndex) -> bool {
        let Some(value) = Self::unit_bound(&wanted.value) else {
            return wanted.value.constant < 0 || (wanted.value.constant == 0 && !wanted.strict);
        };
        index.get(&value.terms).is_some_and(|(constant, strict)| {
            constant > &value.constant
                || (constant == &value.constant && (*strict || !wanted.strict))
        })
    }

    /// The recorded value of the quotient `key` in a residue case is right. `key` must be the quotient its
    /// numerator and divisor spell. With the numerator `step * fresh + rest` there, the refuter proves that
    /// `step * fresh` leaves the quotient as `slope * fresh` for every integer rest, and that the remaining part
    /// is the quotient of this rest. Quotients inside the numerator are used at their recorded values, which are
    /// checked the same way.
    fn verify_quotient(
        &mut self,
        key: &str,
        variable: &str,
        split: &SplitCase,
    ) -> Result<(), String> {
        let (numerator, divisor) = self
            .floors
            .get(key)
            .cloned()
            .ok_or("undefined residue quotient")?;
        let divisor = number(divisor, Ty::Integer)?;
        let quotient = |numerator| {
            application(
                Op::IntegerDiv,
                Ty::Integer,
                vec![numerator, divisor.clone()],
            )
        };
        let spelled = quotient(self.expression(&numerator)?)?;
        if self.terms.get(key) != Some(&spelled) {
            return Err("residue quotient definition".into());
        }
        let mut rest = self
            .at_residue(&numerator, variable, split)
            .ok_or("missing residue quotient")?;
        let mut recorded = split
            .quotients
            .get(key)
            .cloned()
            .ok_or("missing residue quotient")?;
        let step = rest.terms.remove(&split.fresh).unwrap_or_default();
        let slope = recorded.terms.remove(&split.fresh).unwrap_or_default();
        let any = self.variable(Ty::Integer);
        let shifted = |scale: Rational, term: Expression| {
            let fresh = Expression::Variable(split.fresh.clone(), Ty::Integer);
            let scaled = application(
                Op::Mul,
                Ty::Integer,
                vec![number(scale, Ty::Integer)?, fresh],
            )?;
            application(Op::Add, Ty::Integer, vec![scaled, term])
        };
        let moved = quotient(shifted(step, any.clone())?)?;
        let split_off = shifted(slope, quotient(any)?)?;
        self.equivalent(moved, split_off)?;
        let rest = quotient(self.expression(&rest)?)?;
        let recorded = self.expression(&recorded)?;
        self.equivalent(rest, recorded)
    }

    /// Verifies a projection split into residues: the cases are exactly the residues of one modulus, so they
    /// cover every integer, each case is `before` at its residue, and each projects soundly on its own.
    pub(super) fn verify_projected(
        &mut self,
        before: &Clause,
        entries: &[Projected],
        variable: &str,
    ) -> Result<(), String> {
        const SPLIT_WORK: usize = 16 * NODE_BUDGET;
        if let [Projected {
            clause,
            split: None,
        }] = entries
        {
            return self.verify_projection(before, clause.as_ref(), variable);
        }
        let input = self.render(std::slice::from_ref(before))?;
        let names = self.variables(&input, false)?;
        if entries.is_empty() {
            return Err("projection without cases".into());
        }
        for (residue, entry) in entries.iter().enumerate() {
            let split = entry.split.as_ref().ok_or("projection residue")?;
            if split.modulus != entries.len() || split.residue != residue {
                return Err("projection residue".into());
            }
            if names.contains(&split.fresh) {
                return Err("residue variable freshness".into());
            }
            for key in split.quotients.keys() {
                self.verify_quotient(key, variable, split)
                    .map_err(|error| format!("residue quotient: {error}"))?;
            }
            let mut same = split.transformed.literals == before.literals
                && split.transformed.bounds.len() == before.bounds.len();
            for (transformed, bound) in split.transformed.bounds.iter().zip(&before.bounds) {
                self.charge_linear(&bound.value)?;
                same &= transformed.strict == bound.strict
                    && self.at_residue(&bound.value, variable, split).as_ref()
                        == Some(&transformed.value);
            }
            if !same {
                return Err("residue substitution".into());
            }
            if let Some(after) = &entry.clause {
                let output = self.render(std::slice::from_ref(after))?;
                if self.variables(&output, false)?.contains(variable) {
                    return Err("open projection result".into());
                }
            }
            self.verify_projection_budgeted(
                &split.transformed,
                entry.clause.as_ref(),
                &split.fresh,
                SPLIT_WORK,
            )
            .map_err(|error| format!("residue projection: {error}"))?;
        }
        Ok(())
    }

    /// Verifies a whole variable's worth of real projections in two ground
    /// checks instead of two per clause: the disjunction of all forward
    /// counterexamples (`before ∧ ¬after`) and of all witness counterexamples
    /// (`after ∧ ¬before[witness]`) is unsatisfiable exactly when every
    /// projection is correct. Only called for non-identity, split-free
    /// single-entry projections of the real path.
    pub(super) fn verify_projected_batch(
        &mut self,
        pairs: &[(Clause, Clause)],
        variable: &str,
    ) -> Result<(), String> {
        // A single disjunction over every clause is too large for the ground
        // check, so verify in bounded chunks; each chunk is still one check
        // per direction instead of one per clause.
        const CHUNK: usize = 16;
        for chunk in pairs.chunks(CHUNK) {
            let mut forward = Vec::with_capacity(chunk.len());
            let mut backward = Vec::with_capacity(chunk.len());
            for (before, after) in chunk {
                let input = self.render(std::slice::from_ref(before))?;
                let output = self.render(std::slice::from_ref(after))?;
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
                forward.push(connect(Op::And, vec![input.clone(), not_output])?);
                let witness = self.witness(before, variable)?;
                let instantiated = self.substitute(&input, variable, &witness, 0)?;
                let not_input = application(Op::Not, Ty::Boolean, vec![instantiated])?;
                backward.push(connect(Op::And, vec![output, not_input])?);
            }
            let counterexample = |mut parts: Vec<Expression>| -> Result<Expression, String> {
                if parts.len() == 1 {
                    Ok(parts.pop().unwrap())
                } else {
                    connect(Op::Or, parts)
                }
            };
            self.refute_budgeted(counterexample(forward)?, NODE_BUDGET)
                .map_err(|error| format!("forward implication: {error}"))?;
            self.refute_budgeted(counterexample(backward)?, NODE_BUDGET)
                .map_err(|error| format!("witness implication: {error}"))?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::query::CheckLimits;

    #[test]
    fn a_scaled_floor_cannot_round_a_fractional_endpoint_up() {
        let num = |n: i32| Expression::Number(Rational::from(n), Ty::Integer);
        let div = application(Op::IntegerDiv, Ty::Integer, vec![num(2), num(2)]).unwrap();
        let twice = application(Op::Mul, Ty::Integer, vec![num(2), div]).unwrap();
        let false_bound = application(Op::Leq, Ty::Boolean, vec![twice, num(1)]).unwrap();
        let true_bound = application(Op::Leq, Ty::Boolean, vec![num(2), num(2)]).unwrap();
        assert!(!Elimination::bool_eq(&false_bound, &true_bound, 0));
    }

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
            floors: HashMap::new(),
            refuted: std::collections::HashSet::new(),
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

    #[test]
    fn an_integer_endpoint_is_exact_in_both_directions() {
        let (mut elimination, _) = bounds(NODE_BUDGET);
        elimination.integer = true;
        for (coefficient, strict) in [(2, false), (2, true), (-3, false), (-3, true)] {
            let bound = Bound {
                value: Linear {
                    constant: Rational::from(-1),
                    terms: BTreeMap::from([
                        ("x".into(), Rational::from(coefficient)),
                        ("c".into(), Rational::from(1)),
                    ]),
                },
                strict,
            };
            for name in ["x", "c"] {
                let variable = Expression::Variable(name.into(), Ty::Integer);
                elimination.atom(variable).unwrap();
            }
            let (is_lower, endpoint) = elimination.integer_endpoint(&bound, "x").unwrap().unwrap();
            for offset in [-1, 0, 1] {
                let mut endpoint = endpoint.clone();
                endpoint.constant += offset;
                let exact = elimination.verify_endpoint(&bound, "x", is_lower, &endpoint, 100_000);
                assert_eq!(
                    exact.is_ok(),
                    offset == 0,
                    "{coefficient} {strict} {offset}"
                );
            }
        }
    }
}
