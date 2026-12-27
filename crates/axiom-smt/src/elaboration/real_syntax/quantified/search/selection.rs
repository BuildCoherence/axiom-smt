use super::*;

mod explanation;

pub(super) use explanation::{truth, units};

struct Affine {
    coefficient: Rational,
    rest: Formula,
}

struct Bound {
    term: Formula,
    value: Rational,
    strict: bool,
    symbolic: bool,
}

impl Bound {
    fn preferred_to(&self, other: &Self) -> bool {
        (self.strict && !other.strict)
            || (self.strict == other.strict && self.symbolic && !other.symbolic)
    }
}

fn poll(control: &CheckControl, depth: usize) -> Result<(), String> {
    control.poll().map_err(|e| format!("{e:?}"))?;
    if depth > MAX_DEPTH {
        return Err("arithmetic selection depth".into());
    }
    Ok(())
}

fn operation(transport: &Transport, formula: &Formula) -> Option<Op> {
    let Formula::Ground { operator, .. } = formula else {
        return None;
    };
    match operator {
        Operator::Apply(d) => match transport.meanings.get(d)? {
            Meaning::Operation(op, _, _) => Some(*op),
            _ => None,
        },
        Operator::Equal => Some(Op::Equal),
        Operator::Distinct => Some(Op::Distinct),
        Operator::Ite => Some(Op::Ite),
        Operator::Not => Some(Op::Not),
        Operator::And => Some(Op::And),
        Operator::Or => Some(Op::Or),
        Operator::Implies => Some(Op::Implies),
        Operator::Xor => Some(Op::Xor),
        _ => None,
    }
}

fn number(
    formula: &Formula,
    transport: &Transport,
    model: Option<&Counterexample>,
    control: &CheckControl,
    depth: usize,
) -> Option<Rational> {
    poll(control, depth).ok()?;
    match formula {
        Formula::Witness { symbol, .. } => parse_number(model?.value(&format!("k{symbol}"))?).ok(),
        Formula::Ground {
            operator: Operator::Apply(d),
            ..
        } => {
            match transport.meanings.get(d)? {
                Meaning::Number(value, _) => return Some(value.clone()),
                Meaning::Variable(id, _) => {
                    return parse_number(model?.value(&format!("v{id}"))?).ok()
                }
                _ => {}
            }
            numeric_operation(formula, transport, model, control, depth)
        }
        Formula::Ground { .. } => numeric_operation(formula, transport, model, control, depth),
        _ => None,
    }
}

fn numeric_operation(
    formula: &Formula,
    transport: &Transport,
    model: Option<&Counterexample>,
    control: &CheckControl,
    depth: usize,
) -> Option<Rational> {
    let Formula::Ground { arguments, .. } = formula else {
        return None;
    };
    let op = operation(transport, formula)?;
    if !matches!(
        op,
        Op::Add | Op::Sub | Op::Mul | Op::Div | Op::IntegerDiv | Op::Mod | Op::Abs
    ) {
        return None;
    }
    let mut values = Vec::new();
    for argument in arguments {
        poll(control, depth).ok()?;
        reserve(&mut values, 1, control).ok()?;
        values.push(number(argument, transport, model, control, depth + 1)?);
    }
    let mut values = values.into_iter();
    let first = values.next()?;
    Some(match op {
        Op::Add | Op::Mul | Op::Sub if arguments.len() > 1 => {
            let mut result = first;
            for value in values {
                poll(control, depth).ok()?;
                match op {
                    Op::Add => result += value,
                    Op::Mul => result *= value,
                    _ => result -= value,
                }
            }
            result
        }
        Op::Sub => -first,
        Op::Add | Op::Mul => first,
        Op::Div if arguments.len() == 2 => {
            let denominator = values.next()?;
            if denominator == 0 {
                return None;
            }
            first / denominator
        }
        Op::Abs => first.abs(),
        Op::IntegerDiv | Op::Mod if arguments.len() == 2 => {
            let denominator = values.next()?;
            if *first.denom() != 1 || *denominator.denom() != 1 || denominator == 0 {
                return None;
            }
            let (quotient, remainder) = first
                .numer()
                .clone()
                .div_rem_euc(denominator.numer().clone());
            Rational::from(if op == Op::Mod { remainder } else { quotient })
        }
        _ => return None,
    })
}

fn raw_arithmetic(
    transport: &mut Transport,
    op: Op,
    sort: Sort,
    arguments: Vec<Formula>,
    control: &CheckControl,
) -> Result<Formula, String> {
    control.poll().map_err(|e| format!("{e:?}"))?;
    let ty = transport.ty(sort)?;
    let declaration = transport.declaration(Meaning::Operation(
        op,
        collected(std::iter::repeat_n(ty, arguments.len()), control)?,
        ty,
    ))?;
    let formula = Formula::Ground {
        operator: Operator::Apply(declaration),
        sort,
        arguments: arguments.into(),
    };
    if let Some(value) = number(&formula, transport, None, control, 0) {
        return transport.number(value, sort);
    }
    Ok(formula)
}

#[derive(Default)]
struct Sum {
    constant: Rational,
    indices: std::collections::HashMap<Formula, usize>,
    terms: Vec<(Formula, Rational)>,
}

impl Sum {
    fn collect(
        &mut self,
        transport: &Transport,
        formula: &Formula,
        factor: Rational,
        control: &CheckControl,
        depth: usize,
    ) -> Result<(), String> {
        poll(control, depth)?;
        if factor == 0 {
            return Ok(());
        }
        if let Some(value) = number(formula, transport, None, control, depth) {
            self.constant += factor * value;
            return Ok(());
        }
        if let Formula::Ground {
            arguments, sort, ..
        } = formula
        {
            match operation(transport, formula) {
                Some(op @ (Op::Add | Op::Sub)) => {
                    for (i, argument) in arguments.iter().enumerate() {
                        poll(control, depth)?;
                        let coefficient = if op == Op::Sub && (i > 0 || arguments.len() == 1) {
                            -factor.clone()
                        } else {
                            factor.clone()
                        };
                        self.collect(transport, argument, coefficient, control, depth + 1)?;
                    }
                    return Ok(());
                }
                Some(Op::Mul) => {
                    let mut term = None;
                    let mut linear = true;
                    let mut product_factor = factor.clone();
                    for argument in arguments {
                        poll(control, depth)?;
                        if let Some(value) = number(argument, transport, None, control, depth + 1) {
                            product_factor *= value;
                        } else if term.replace(argument).is_some() {
                            linear = false;
                        }
                    }
                    if linear {
                        if let Some(term) = term {
                            return self.collect(
                                transport,
                                term,
                                product_factor,
                                control,
                                depth + 1,
                            );
                        }
                    }
                    // An unsupported product remains one leaf, with its original coefficient.
                }
                Some(Op::Div) if arguments.len() == 2 && transport.ty(*sort)? == Ty::Real => {
                    if let Some(divisor) =
                        number(&arguments[1], transport, None, control, depth + 1)
                    {
                        if divisor != 0 {
                            return self.collect(
                                transport,
                                &arguments[0],
                                factor / divisor,
                                control,
                                depth + 1,
                            );
                        }
                    }
                }
                _ => {}
            }
        }
        match self.indices.get(formula) {
            Some(&index) => self.terms[index].1 += factor,
            None => {
                self.indices
                    .try_reserve(1)
                    .map_err(|_| memory_stop(control))?;
                self.indices.insert(
                    formula.copy_with(control).map_err(|e| format!("{e:?}"))?,
                    self.terms.len(),
                );
                reserve(&mut self.terms, 1, control)?;
                self.terms.push((
                    formula.copy_with(control).map_err(|e| format!("{e:?}"))?,
                    factor,
                ));
            }
        }
        Ok(())
    }

    fn term(
        self,
        transport: &mut Transport,
        sort: Sort,
        control: &CheckControl,
    ) -> Result<Formula, String> {
        let mut arguments = Vec::new();
        // The vector preserves first occurrence order; hash iteration never orders terms.
        for (term, coefficient) in self.terms {
            control.poll().map_err(|e| format!("{e:?}"))?;
            if coefficient == 0 {
                continue;
            }
            reserve(&mut arguments, 1, control)?;
            arguments.push(if coefficient == 1 {
                term
            } else {
                let literal = transport.number(coefficient, sort)?;
                raw_arithmetic(
                    transport,
                    Op::Mul,
                    sort,
                    collected([literal, term], control)?,
                    control,
                )?
            });
        }
        if self.constant != 0 || arguments.is_empty() {
            reserve(&mut arguments, 1, control)?;
            arguments.push(transport.number(self.constant, sort)?);
        }
        if arguments.len() == 1 {
            return Ok(arguments.pop().expect("one linear term"));
        }
        raw_arithmetic(transport, Op::Add, sort, arguments, control)
    }
}

fn normalize(
    transport: &mut Transport,
    formula: &Formula,
    sort: Sort,
    control: &CheckControl,
) -> Result<Formula, String> {
    let mut sum = Sum::default();
    sum.collect(transport, formula, Rational::from(1), control, 0)?;
    sum.term(transport, sort, control)
}

fn arithmetic(
    transport: &mut Transport,
    op: Op,
    sort: Sort,
    arguments: Vec<Formula>,
    control: &CheckControl,
) -> Result<Formula, String> {
    let formula = raw_arithmetic(transport, op, sort, arguments, control)?;
    normalize(transport, &formula, sort, control)
}

fn scale(
    transport: &mut Transport,
    term: Formula,
    value: Rational,
    sort: Sort,
    control: &CheckControl,
) -> Result<Formula, String> {
    if value == 0 {
        return transport.number(value, sort);
    }
    if value == 1 {
        return Ok(term);
    }
    let factor = transport.number(value, sort)?;
    arithmetic(
        transport,
        Op::Mul,
        sort,
        collected([factor, term], control)?,
        control,
    )
}

fn contains(formula: &Formula, symbol: u32, control: &CheckControl) -> Result<bool, String> {
    let mut todo = collected([formula], control)?;
    while let Some(formula) = todo.pop() {
        control.poll().map_err(|e| format!("{e:?}"))?;
        match formula {
            Formula::Witness { symbol: actual, .. } if *actual == symbol => return Ok(true),
            Formula::Ground { arguments, .. } => {
                reserve(&mut todo, arguments.len(), control)?;
                todo.extend(arguments);
            }
            Formula::Forall { body, .. } => {
                reserve(&mut todo, 1, control)?;
                todo.push(body);
            }
            _ => {}
        }
    }
    Ok(false)
}

fn affine(
    transport: &mut Transport,
    formula: &Formula,
    symbol: u32,
    sort: Sort,
    control: &CheckControl,
    depth: usize,
) -> Result<Option<Affine>, String> {
    poll(control, depth)?;
    if !contains(formula, symbol, control)? {
        return Ok(Some(Affine {
            coefficient: Rational::new(),
            rest: formula.copy_with(control).map_err(|e| format!("{e:?}"))?,
        }));
    }
    if matches!(formula, Formula::Witness { symbol: actual, .. } if *actual == symbol) {
        return Ok(Some(Affine {
            coefficient: Rational::from(1),
            rest: transport.number(Rational::new(), sort)?,
        }));
    }
    let Formula::Ground { arguments, .. } = formula else {
        return Ok(None);
    };
    let Some(op) = operation(transport, formula) else {
        return Ok(None);
    };
    match op {
        Op::Add | Op::Sub => {
            let mut coefficient = Rational::new();
            let mut rests = Vec::new();
            for (i, argument) in arguments.iter().enumerate() {
                poll(control, depth)?;
                let Some(part) = affine(transport, argument, symbol, sort, control, depth + 1)?
                else {
                    return Ok(None);
                };
                if op == Op::Sub && (i > 0 || arguments.len() == 1) {
                    coefficient -= part.coefficient;
                } else {
                    coefficient += part.coefficient;
                }
                reserve(&mut rests, 1, control)?;
                rests.push(part.rest);
            }
            Ok(Some(Affine {
                coefficient,
                rest: arithmetic(transport, op, sort, rests, control)?,
            }))
        }
        Op::Mul => {
            let mut factor = Rational::from(1);
            let mut variable = None;
            for argument in arguments {
                poll(control, depth)?;
                if let Some(value) = number(argument, transport, None, control, depth + 1) {
                    factor *= value;
                } else if variable.replace(argument).is_some() {
                    return Ok(None);
                }
            }
            let Some(variable) = variable else {
                return Ok(None);
            };
            let Some(part) = affine(transport, variable, symbol, sort, control, depth + 1)? else {
                return Ok(None);
            };
            Ok(Some(Affine {
                coefficient: part.coefficient * &factor,
                rest: scale(transport, part.rest, factor, sort, control)?,
            }))
        }
        Op::Div if arguments.len() == 2 && transport.ty(sort)? == Ty::Real => {
            let Some(denominator) = number(&arguments[1], transport, None, control, depth + 1)
            else {
                return Ok(None);
            };
            if denominator == 0 {
                return Ok(None);
            }
            let Some(part) = affine(transport, &arguments[0], symbol, sort, control, depth + 1)?
            else {
                return Ok(None);
            };
            Ok(Some(Affine {
                coefficient: part.coefficient / &denominator,
                rest: scale(
                    transport,
                    part.rest,
                    Rational::from(1) / denominator,
                    sort,
                    control,
                )?,
            }))
        }
        _ => Ok(None),
    }
}

fn choose(
    transport: &mut Transport,
    body: &Formula,
    symbol: u32,
    sort: Sort,
    model: &Counterexample,
    control: &CheckControl,
) -> Result<Option<Formula>, String> {
    let mut lower: Option<Bound> = None;
    let mut upper: Option<Bound> = None;
    let mut todo = collected([body], control)?;
    while let Some(formula) = todo.pop() {
        control.poll().map_err(|e| format!("{e:?}"))?;
        match formula {
            Formula::Ground { arguments, .. } => {
                reserve(&mut todo, arguments.len(), control)?;
                todo.extend(arguments);
                let Some(op) = operation(transport, formula) else {
                    continue;
                };
                if !matches!(
                    op,
                    Op::Lt | Op::Leq | Op::Gt | Op::Geq | Op::Equal | Op::Distinct
                ) {
                    continue;
                }
                for pair in arguments.windows(2) {
                    control.poll().map_err(|e| format!("{e:?}"))?;
                    let (Some(left), Some(right)) = (
                        number(&pair[0], transport, Some(model), control, 0),
                        number(&pair[1], transport, Some(model), control, 0),
                    ) else {
                        continue;
                    };
                    let difference = left - right;
                    let (less, strict, equality) = match op {
                        Op::Lt => (difference < 0, difference < 0, false),
                        Op::Leq => (difference <= 0, difference > 0, false),
                        Op::Gt => (difference <= 0, difference > 0, false),
                        Op::Geq => (difference < 0, difference < 0, false),
                        _ => (difference < 0, difference != 0, difference == 0),
                    };
                    let diff = arithmetic(transport, Op::Sub, sort, pair.to_vec(), control)?;
                    let Some(part) = affine(transport, &diff, symbol, sort, control, 0)? else {
                        continue;
                    };
                    if part.coefficient == 0 {
                        continue;
                    }
                    let Some(rest) = number(&part.rest, transport, Some(model), control, 0) else {
                        continue;
                    };
                    let value = -rest / &part.coefficient;
                    let factor = -Rational::from(1) / &part.coefficient;
                    let term = if transport.ty(sort)? == Ty::Integer && *factor.denom() != 1 {
                        let mut sum = Sum::default();
                        sum.collect(transport, &part.rest, factor, control, 0)?;
                        if *sum.constant.denom() != 1
                            || sum
                                .terms
                                .iter()
                                .any(|(_, coefficient)| *coefficient.denom() != 1)
                        {
                            continue;
                        }
                        sum.term(transport, sort, control)?
                    } else {
                        scale(transport, part.rest, factor, sort, control)?
                    };
                    let is_lower = (part.coefficient < 0) == less;
                    let symbolic = number(&term, transport, None, control, 0).is_none();
                    if equality || is_lower {
                        let candidate = Bound {
                            term: term.copy_with(control).map_err(|e| format!("{e:?}"))?,
                            value: value.clone(),
                            strict,
                            symbolic,
                        };
                        if lower.as_ref().is_none_or(|old| {
                            candidate.value > old.value
                                || (candidate.value == old.value && candidate.preferred_to(old))
                        }) {
                            lower = Some(candidate);
                        }
                    }
                    if equality || !is_lower {
                        let candidate = Bound {
                            term,
                            value,
                            strict,
                            symbolic,
                        };
                        if upper.as_ref().is_none_or(|old| {
                            candidate.value < old.value
                                || (candidate.value == old.value && candidate.preferred_to(old))
                        }) {
                            upper = Some(candidate);
                        }
                    }
                }
            }
            Formula::Forall { body, .. } => {
                reserve(&mut todo, 1, control)?;
                todo.push(body);
            }
            _ => {}
        }
    }
    match (lower, upper) {
        (Some(lower), Some(upper))
            if transport.ty(sort)? == Ty::Real && lower.strict && upper.strict =>
        {
            let sum = arithmetic(
                transport,
                Op::Add,
                sort,
                collected([lower.term, upper.term], control)?,
                control,
            )?;
            Ok(Some(scale(
                transport,
                sum,
                Rational::from((1, 2)),
                sort,
                control,
            )?))
        }
        (Some(lower), upper)
            if !lower.strict
                || upper.as_ref().is_none_or(|b| b.strict)
                || transport.ty(sort)? == Ty::Integer =>
        {
            if lower.strict {
                let one = transport.number(Rational::from(1), sort)?;
                Ok(Some(arithmetic(
                    transport,
                    Op::Add,
                    sort,
                    collected([lower.term, one], control)?,
                    control,
                )?))
            } else {
                Ok(Some(lower.term))
            }
        }
        (_, Some(upper)) => {
            if upper.strict {
                let one = transport.number(Rational::from(1), sort)?;
                Ok(Some(arithmetic(
                    transport,
                    Op::Sub,
                    sort,
                    collected([upper.term, one], control)?,
                    control,
                )?))
            } else {
                Ok(Some(upper.term))
            }
        }
        _ => Ok(None),
    }
}

fn translate(
    origin: &mut Transport,
    source: &Transport,
    formula: &Formula,
    model: &ScriptModel,
    control: &CheckControl,
    depth: usize,
) -> Result<Option<Formula>, String> {
    poll(control, depth)?;
    match formula {
        Formula::Witness { symbol, sort } => {
            let Some(value) = model.value(&format!("k{symbol}")) else {
                return Ok(None);
            };
            let sort = origin.sort(source.ty(*sort)?)?;
            if origin.ty(sort)? == Ty::Boolean {
                return Ok(Some(Formula::Ground {
                    operator: Operator::BoolConst(value == "true"),
                    sort,
                    arguments: Box::new([]),
                }));
            }
            Ok(Some(origin.number(parse_number(value)?, sort)?))
        }
        Formula::Ground {
            operator,
            sort,
            arguments,
        } => {
            let sort = origin.sort(source.ty(*sort)?)?;
            let operator = if let Operator::Apply(declaration) = operator {
                let meaning = source
                    .meanings
                    .get(declaration)
                    .ok_or("foreign counterexample declaration")?;
                match meaning {
                    Meaning::Variable(id, ty) => {
                        let name = &source.parsed.environment().symbols[*id].name;
                        if let Some(id) =
                            name.strip_prefix('v').and_then(|s| s.parse::<usize>().ok())
                        {
                            let Some(symbol) = origin.parsed.environment().symbols.get(id) else {
                                return Ok(None);
                            };
                            if symbol.result_sort != *ty || !symbol.arg_sorts.is_empty() {
                                return Ok(None);
                            }
                            return Ok(Some(Formula::Ground {
                                operator: Operator::Apply(
                                    origin.declaration(Meaning::Variable(id, *ty))?,
                                ),
                                sort,
                                arguments: Box::new([]),
                            }));
                        }
                        if let Some(symbol) =
                            name.strip_prefix('k').and_then(|s| s.parse::<u32>().ok())
                        {
                            return Ok(Some(Formula::Witness { symbol, sort }));
                        }
                        return Ok(None);
                    }
                    Meaning::Number(value, _) => {
                        return Ok(Some(origin.number(value.clone(), sort)?))
                    }
                    Meaning::Operation(op, parameters, result) => {
                        Operator::Apply(origin.declaration(Meaning::Operation(
                            *op,
                            collected(parameters.iter().copied(), control)?,
                            *result,
                        ))?)
                    }
                    Meaning::Function(..) => return Ok(None),
                }
            } else {
                *operator
            };
            let mut result = Vec::new();
            for argument in arguments {
                poll(control, depth)?;
                let Some(argument) =
                    translate(origin, source, argument, model, control, depth + 1)?
                else {
                    return Ok(None);
                };
                reserve(&mut result, 1, control)?;
                result.push(argument);
            }
            Ok(Some(Formula::Ground {
                operator,
                sort,
                arguments: result.into(),
            }))
        }
        _ => Ok(None),
    }
}

pub(super) fn literals(
    origin: &mut Transport,
    source: &Transport,
    lowering: &Lowering,
    model: &ScriptModel,
    control: &CheckControl,
) -> Result<Vec<Formula>, String> {
    // These terms guide selection; only original-query instances enter the receipt.
    let mut result = Vec::new();
    let values = Counterexample {
        model: model.clone(),
        names: None,
        literals: Vec::new(),
    };
    for root in lowering.roots().iter().chain(lowering.lemmas()) {
        control.poll().map_err(|e| format!("{e:?}"))?;
        let formulas = explanation::literals(source, root, true, &values, control);
        #[cfg(test)]
        let formulas = if formulas.as_ref().is_ok_and(Vec::is_empty) && take_producer_failure(3) {
            Err("unsupported Boolean explanation".into())
        } else {
            formulas
        };
        let Some(formulas) = candidate(formulas, control)? else {
            continue;
        };
        for formula in formulas {
            if let Some(formula) = candidate(
                translate(origin, source, &formula, model, control, 0),
                control,
            )?
            .flatten()
            {
                reserve(&mut result, 1, control)?;
                result.push(formula);
            }
        }
    }
    Ok(result)
}

fn replace(
    formula: &Formula,
    symbol: u32,
    replacement: &Formula,
    control: &CheckControl,
    depth: usize,
) -> Result<Formula, String> {
    poll(control, depth)?;
    formula
        .replace_witness_with(symbol, replacement, control)
        .map_err(|e| format!("{e:?}"))
}

/// A `mod`/`div` atom `(= (op linear modulus) rhs)` occurring at positive
/// polarity, with the linear argument kept as a formula.
struct ResidueAtom {
    op: Op,
    modulus: Rational,
    rhs: Rational,
    linear: Formula,
}

fn residue_atom(
    transport: &Transport,
    formula: &Formula,
    control: &CheckControl,
    depth: usize,
) -> Option<ResidueAtom> {
    poll(control, depth).ok()?;
    let Formula::Ground {
        arguments,
        operator,
        ..
    } = formula
    else {
        return None;
    };
    if !matches!(operator, Operator::Equal) || arguments.len() != 2 {
        return None;
    }
    let (call, rhs) = if matches!(
        operation(transport, &arguments[0]),
        Some(Op::Mod | Op::IntegerDiv)
    ) {
        (&arguments[0], &arguments[1])
    } else if matches!(
        operation(transport, &arguments[1]),
        Some(Op::Mod | Op::IntegerDiv)
    ) {
        (&arguments[1], &arguments[0])
    } else {
        return None;
    };
    let Formula::Ground {
        arguments: call_arguments,
        ..
    } = call
    else {
        return None;
    };
    if call_arguments.len() != 2 {
        return None;
    }
    let modulus = number(&call_arguments[1], transport, None, control, depth + 1)?;
    let rhs = number(rhs, transport, None, control, depth + 1)?;
    Some(ResidueAtom {
        op: operation(transport, call)?,
        modulus,
        rhs,
        linear: call_arguments[0].copy_with(control).ok()?,
    })
}

fn residue_atoms(
    transport: &Transport,
    formula: &Formula,
    positive: bool,
    control: &CheckControl,
    depth: usize,
) -> Option<Vec<ResidueAtom>> {
    poll(control, depth).ok()?;
    let mut result = Vec::new();
    if positive {
        if let Some(atom) = residue_atom(transport, formula, control, depth) {
            result.push(atom);
        }
    }
    let Formula::Ground { arguments, .. } = formula else {
        return Some(result);
    };
    let op = operation(transport, formula)?;
    if !matches!(op, Op::Not | Op::And | Op::Or) {
        return Some(result);
    }
    for argument in arguments {
        let child_positive = positive != (op == Op::Not);
        result.extend(residue_atoms(
            transport,
            argument,
            child_positive,
            control,
            depth + 1,
        )?);
    }
    Some(result)
}

fn integral(value: &Rational) -> bool {
    value.denom() == &1
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum LeafKey {
    Witness(u32),
    Variable(usize),
}

/// Leaf of a linear form: a witness symbol or a declared variable.
fn leaf_kind(transport: &Transport, formula: &Formula) -> Option<LeafKey> {
    match formula {
        Formula::Witness { symbol, .. } => Some(LeafKey::Witness(*symbol)),
        Formula::Ground {
            operator: Operator::Apply(d),
            arguments,
            ..
        } if arguments.is_empty() => match transport.meanings.get(d)? {
            Meaning::Variable(id, _) => Some(LeafKey::Variable(*id)),
            _ => None,
        },
        _ => None,
    }
}

fn decompose(transport: &Transport, formula: &Formula, control: &CheckControl) -> Option<Sum> {
    let mut sum = Sum::default();
    sum.collect(transport, formula, Rational::from(1), control, 0)
        .ok()?;
    if !integral(&sum.constant) || sum.terms.iter().any(|(_, c)| !integral(c)) {
        return None;
    }
    if sum
        .terms
        .iter()
        .any(|(term, _)| leaf_kind(transport, term).is_none())
    {
        return None;
    }
    Some(sum)
}

/// Choose binder terms so the target residue form becomes the source form:
/// for every source witness coefficient and for the constant difference,
/// assign the quotient to the first binder whose coefficient divides it.
fn match_residue(
    transport: &mut Transport,
    binders: &[Sort],
    start: usize,
    target: &ResidueAtom,
    source: &ResidueAtom,
    control: &CheckControl,
) -> Option<Vec<Formula>> {
    if target.op != source.op || target.modulus != source.modulus || target.rhs != source.rhs {
        return None;
    }
    let target_sum = decompose(transport, &target.linear, control)?;
    let source_sum = decompose(transport, &source.linear, control)?;
    let binder_count = binders.len();
    let mut binder_coeff = vec![Rational::from(0); binder_count];
    let mut fixed: std::collections::HashMap<LeafKey, Rational> = Default::default();
    for (term, coefficient) in &target_sum.terms {
        let kind = leaf_kind(transport, term)?;
        if let LeafKey::Witness(symbol) = kind {
            if let Some(index) = symbol
                .checked_sub(start as u32)
                .and_then(|offset| usize::try_from(offset).ok())
            {
                if index < binder_count {
                    binder_coeff[index] += coefficient;
                    continue;
                }
            }
        }
        fixed.insert(kind, coefficient.clone());
    }
    let mut contributions: Vec<Vec<(Formula, Rational)>> = vec![Vec::new(); binder_count];
    let mut constant = vec![Rational::from(0); binder_count];
    let mut consumed_fixed: std::collections::HashSet<LeafKey> = Default::default();
    for (term, coefficient) in &source_sum.terms {
        let kind = leaf_kind(transport, term)?;
        if let Some(expected) = fixed.get(&kind) {
            if expected != coefficient {
                return None;
            }
            consumed_fixed.insert(kind);
            continue;
        }
        if matches!(kind, LeafKey::Witness(symbol) if symbol >= start as u32) {
            return None;
        }
        let binder = binder_coeff.iter().position(|c| {
            if *c == 0 {
                return false;
            }
            let quotient: Rational = (coefficient / c).into();
            integral(&quotient)
        })?;
        let quotient: Rational = (coefficient / &binder_coeff[binder]).into();
        contributions[binder].push((term.copy_with(control).ok()?, quotient));
    }
    if fixed.len() != consumed_fixed.len() {
        return None;
    }
    let difference = source_sum.constant.clone() - target_sum.constant.clone();
    if difference != 0 {
        let binder = binder_coeff.iter().position(|c| {
            if *c == 0 {
                return false;
            }
            let quotient = difference.clone() / c;
            integral(&quotient)
        })?;
        let quotient = difference / &binder_coeff[binder];
        constant[binder] = quotient;
    }
    let mut tuple = Vec::new();
    for (i, &sort) in binders.iter().enumerate() {
        if transport.ty(sort).ok()? != Ty::Integer {
            return None;
        }
        let mut sum = Sum {
            constant: constant[i].clone(),
            indices: Default::default(),
            terms: contributions[i].clone(),
        };
        // Drop zero coefficients; Sum::term skips them anyway.
        sum.terms.retain(|(_, c)| *c != 0);
        tuple.push(sum.term(transport, sort, control).ok()?);
    }
    Some(tuple)
}

/// Try to pick a symbolic tuple for a residue atom by matching a residue
/// atom already forced by the current lemmas. Returns `None` to fall back
/// to the ordinary per-binder selection.
fn match_residue_tuple(
    transport: &mut Transport,
    lowering: &Lowering,
    negated: &Formula,
    binders: &[Sort],
    start: usize,
    control: &CheckControl,
) -> Option<Vec<Formula>> {
    if binders.is_empty() {
        return None;
    }
    for sort in binders {
        if transport.ty(*sort).ok()? != Ty::Integer {
            return None;
        }
    }
    let targets = residue_atoms(transport, negated, true, control, 0)?;
    if targets.is_empty() {
        return None;
    }
    let mut sources = Vec::new();
    for lemma in lowering.lemmas() {
        if let Some(mut found) = residue_atoms(transport, lemma, true, control, 0) {
            sources.append(&mut found);
        }
    }
    for target in &targets {
        for source in &sources {
            if let Some(tuple) = match_residue(transport, binders, start, target, source, control) {
                return Some(tuple);
            }
        }
    }
    None
}

/// An equality atom `(= lhs rhs)` at any polarity, sides kept as formulas.
struct AffineAtom {
    lhs: Formula,
    rhs: Formula,
}

/// Collect equality atoms anywhere in `formula` (any polarity).
fn affine_atoms(
    formula: &Formula,
    control: &CheckControl,
    depth: usize,
) -> Option<Vec<AffineAtom>> {
    if depth > MAX_DEPTH {
        return None;
    }
    poll(control, depth).ok()?;
    let mut found = Vec::new();
    if let Formula::Ground {
        operator: Operator::Equal,
        arguments,
        ..
    } = formula
    {
        if arguments.len() == 2 {
            found.push(AffineAtom {
                lhs: arguments[0].copy_with(control).ok()?,
                rhs: arguments[1].copy_with(control).ok()?,
            });
        }
    }
    if let Formula::Ground { arguments, .. } = formula {
        for argument in arguments.iter() {
            found.extend(affine_atoms(argument, control, depth + 1)?);
        }
    }
    Some(found)
}

/// Decompose `lhs - rhs` into an integral affine form whose leaves are
/// witness symbols or declared variables; `None` if not affine/integral.
fn decompose_diff(
    transport: &Transport,
    lhs: &Formula,
    rhs: &Formula,
    control: &CheckControl,
) -> Option<Sum> {
    let mut sum = Sum::default();
    sum.collect(transport, lhs, Rational::from(1), control, 0)
        .ok()?;
    sum.collect(transport, rhs, Rational::from(-1), control, 0)
        .ok()?;
    if !integral(&sum.constant) || sum.terms.iter().any(|(_, c)| !integral(c)) {
        return None;
    }
    if sum
        .terms
        .iter()
        .any(|(term, _)| leaf_kind(transport, term).is_none())
    {
        return None;
    }
    Some(sum)
}

/// Choose binder terms so the target difference becomes the source
/// difference (up to sign): fixed leaves must agree, and each source
/// witness/variable coefficient is assigned to the first binder whose
/// coefficient divides it. Sound for any tuple; matching only helps
/// convergence when the source form is forced by a lemma.
fn match_affine(
    transport: &mut Transport,
    binders: &[Sort],
    start: usize,
    target: &AffineAtom,
    source: &AffineAtom,
    control: &CheckControl,
) -> Option<Vec<Formula>> {
    let target_sum = decompose_diff(transport, &target.lhs, &target.rhs, control)?;
    let source_sum = decompose_diff(transport, &source.lhs, &source.rhs, control)?;
    let binder_count = binders.len();
    let mut binder_coeff = vec![Rational::from(0); binder_count];
    let mut fixed: std::collections::HashMap<LeafKey, Rational> = Default::default();
    for (term, coefficient) in &target_sum.terms {
        let kind = leaf_kind(transport, term)?;
        if let LeafKey::Witness(symbol) = kind {
            if let Some(index) = symbol
                .checked_sub(start as u32)
                .and_then(|offset| usize::try_from(offset).ok())
            {
                if index < binder_count {
                    binder_coeff[index] += coefficient;
                    continue;
                }
            }
        }
        fixed.insert(kind, coefficient.clone());
    }
    if binder_coeff.iter().all(|c| *c == 0) {
        return None;
    }
    for sign in [Rational::from(1), Rational::from(-1)] {
        let mut contributions: Vec<Vec<(Formula, Rational)>> = vec![Vec::new(); binder_count];
        let mut constant = vec![Rational::from(0); binder_count];
        let mut consumed: std::collections::HashSet<LeafKey> = Default::default();
        let mut ok = true;
        for (term, coefficient) in &source_sum.terms {
            let kind = leaf_kind(transport, term)?;
            if let Some(expected) = fixed.get(&kind) {
                let want = sign.clone() * expected.clone();
                if want != *coefficient {
                    ok = false;
                    break;
                }
                consumed.insert(kind);
                continue;
            }
            if matches!(kind, LeafKey::Witness(symbol) if symbol >= start as u32) {
                ok = false;
                break;
            }
            let wanted = sign.clone() * coefficient.clone();
            let binder = binder_coeff.iter().position(|c| {
                if *c == 0 {
                    return false;
                }
                let quotient = wanted.clone() / c;
                integral(&quotient)
            });
            let Some(binder) = binder else {
                ok = false;
                break;
            };
            let quotient = wanted / &binder_coeff[binder];
            contributions[binder].push((term.copy_with(control).ok()?, quotient));
        }
        if !ok || consumed.len() != fixed.len() || contributions.iter().all(Vec::is_empty) {
            continue;
        }
        let needed = sign.clone() * source_sum.constant.clone() - target_sum.constant.clone();
        if needed != 0 {
            let binder = binder_coeff.iter().position(|c| {
                if *c == 0 {
                    return false;
                }
                let quotient = needed.clone() / c;
                integral(&quotient)
            })?;
            let quotient = needed / &binder_coeff[binder];
            constant[binder] = quotient;
        }
        let mut tuple = Vec::new();
        for (i, &sort) in binders.iter().enumerate() {
            if transport.ty(sort).ok()? != Ty::Integer {
                return None;
            }
            let mut sum = Sum {
                constant: constant[i].clone(),
                indices: Default::default(),
                terms: contributions[i].clone(),
            };
            sum.terms.retain(|(_, c)| *c != 0);
            tuple.push(sum.term(transport, sort, control).ok()?);
        }
        return Some(tuple);
    }
    None
}

/// Try a symbolic tuple by matching an affine equality in the negated
/// body against an affine equality already present in the lemmas.
fn match_affine_tuple(
    transport: &mut Transport,
    lowering: &Lowering,
    negated: &Formula,
    binders: &[Sort],
    start: usize,
    control: &CheckControl,
) -> Option<Vec<Formula>> {
    if binders.is_empty() {
        return None;
    }
    for sort in binders {
        if transport.ty(*sort).ok()? != Ty::Integer {
            return None;
        }
    }
    let targets = affine_atoms(negated, control, 0)?;
    if targets.is_empty() {
        return None;
    }
    let mut sources = Vec::new();
    for lemma in lowering.skolem_lemmas() {
        sources.extend(affine_atoms(lemma, control, 0)?);
    }
    for target in &targets {
        for source in &sources {
            if let Some(tuple) = match_affine(transport, binders, start, target, source, control) {
                return Some(tuple);
            }
        }
    }
    None
}

#[allow(clippy::too_many_arguments)]
pub(super) fn tuple(
    transport: &mut Transport,
    lowering: &Lowering,
    atom: AtomId,
    body: &Formula,
    binders: &[Sort],
    start: usize,
    model: &Counterexample,
    control: &CheckControl,
) -> Result<(Vec<Formula>, bool), String> {
    // With only Boolean parameters, a concrete counterexample can rule
    // out a guard assignment without constructing symbolic integer bounds.
    let env = transport.parsed.environment();
    if env.logic == RealSyntaxLogic::QfLia
        && !env.symbols.is_empty()
        && env.symbols.iter().all(|s| s.result_sort == Ty::Boolean)
        && model.names.is_none()
    {
        let mut values = Vec::new();
        reserve(&mut values, binders.len(), control)?;
        for (index, &sort) in binders.iter().enumerate() {
            control.poll().map_err(|e| format!("{e:?}"))?;
            let value = model.value(&format!("k{}", start + index));
            values.push(if transport.ty(sort)? == Ty::Boolean {
                Formula::Ground {
                    operator: Operator::BoolConst(value == Some("true")),
                    sort,
                    arguments: Box::new([]),
                }
            } else {
                transport.number(parse_number(value.unwrap_or("0"))?, sort)?
            });
        }
        if !lowering.has_instance(atom, &values) {
            return Ok((values, false));
        }
    }
    let negated = Formula::Ground {
        operator: Operator::Not,
        sort: transport.session.bool_sort(),
        arguments: collected(
            [body.copy_with(control).map_err(|e| format!("{e:?}"))?],
            control,
        )?
        .into(),
    };
    if let Some(tuple) = match_affine_tuple(transport, lowering, &negated, binders, start, control)
    {
        if tuple.len() == binders.len() && !lowering.has_instance(atom, &tuple) {
            return Ok((tuple, true));
        }
    }
    if let Some(tuple) = match_residue_tuple(transport, lowering, &negated, binders, start, control)
    {
        if tuple.len() == binders.len() && !lowering.has_instance(atom, &tuple) {
            return Ok((tuple, true));
        }
    }
    let arguments = copied_formulas(
        model.literals.iter().chain(std::iter::once(&negated)),
        control,
    )?;
    let body = Formula::Ground {
        operator: Operator::And,
        sort: transport.session.bool_sort(),
        arguments: arguments.into(),
    };
    let mut body = Formula::Ground {
        operator: Operator::And,
        sort: transport.session.bool_sort(),
        arguments: explanation::literals(transport, &body, true, model, control)?.into(),
    };
    let mut tuple = Vec::new();
    let mut fallback = false;
    for (i, &sort) in binders.iter().enumerate() {
        control.poll().map_err(|e| format!("{e:?}"))?;
        let symbol = u32::try_from(start + i).map_err(|_| "counterexample witness overflow")?;
        let term = if transport.ty(sort)? == Ty::Boolean {
            Formula::Ground {
                operator: Operator::BoolConst(model.value(&format!("k{symbol}")) == Some("true")),
                sort,
                arguments: Box::new([]),
            }
        } else if !contains(&body, symbol, control)? {
            transport.number(Rational::new(), sort)?
        } else if let Some(term) = choose(transport, &body, symbol, sort, model, control)? {
            term
        } else {
            fallback = true;
            transport.number(
                parse_number(model.value(&format!("k{symbol}")).unwrap_or("0"))?,
                sort,
            )?
        };
        body = replace(&body, symbol, &term, control, 0)?;
        reserve(&mut tuple, 1, control)?;
        tuple.push(term);
    }
    for i in (0..tuple.len()).rev() {
        control.poll().map_err(|e| format!("{e:?}"))?;
        for j in 0..i {
            control.poll().map_err(|e| format!("{e:?}"))?;
            let replaced = replace(&tuple[j], (start + i) as u32, &tuple[i], control, 0)?;
            tuple[j] = if transport.ty(binders[j])? == Ty::Boolean {
                replaced
            } else {
                normalize(transport, &replaced, binders[j], control)?
            };
        }
    }
    let mut symbolic = false;
    for (term, &sort) in tuple.iter().zip(binders) {
        control.poll().map_err(|e| format!("{e:?}"))?;
        symbolic |= transport.ty(sort)? != Ty::Boolean
            && number(term, transport, None, control, 0).is_none();
        let mut todo = collected([term], control)?;
        while let Some(part) = todo.pop() {
            control.poll().map_err(|e| format!("{e:?}"))?;
            match part {
                Formula::Ground {
                    operator,
                    arguments,
                    ..
                } => {
                    if matches!(operator, Operator::Apply(d) if !transport.meanings.contains_key(d))
                    {
                        return Err("foreign selected declaration".into());
                    }
                    reserve(&mut todo, arguments.len(), control)?;
                    todo.extend(arguments);
                }
                Formula::Witness { symbol, .. } if (*symbol as usize) < start => {}
                _ => return Err("open selected instance".into()),
            }
        }
    }
    Ok((tuple, symbolic && !fallback))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn integer_selection_divides_only_integral_symbolic_coefficients() {
        for (coefficient, offset, quotient) in [(2, 2, Some(1)), (-3, 6, Some(-2)), (2, 1, None)] {
            let control = Rc::new(CheckControl::new(&CheckLimits::default()));
            let coefficient = numeral(&Rational::from(coefficient), false);
            let source = format!("(set-logic QF_LIA)(declare-const a Int)(assert (forall ((x Int)) (= (* {coefficient} x) (+ (* {coefficient} a) {offset}))))");
            let mut transport = Transport::capture(&source, true, &control).unwrap();
            let lowering = Lowering::of_query(&transport.snapshot).unwrap();
            let sort = transport.integer_sort;
            let body = substitute_with(
                &lowering.atoms()[0].body,
                &[Formula::Witness { symbol: 0, sort }],
                0,
                0,
                &control,
            )
            .unwrap();
            let model = Counterexample {
                model: ScriptModel::from_constants(vec![
                    ("v0".into(), "Int", "0".into()),
                    (
                        "k0".into(),
                        "Int",
                        numeral(&Rational::from(quotient.unwrap_or(0)), false),
                    ),
                ]),
                names: None,
                literals: Vec::new(),
            };
            let selected = choose(&mut transport, &body, 0, sort, &model, &control).unwrap();
            assert_eq!(selected.is_some(), quotient.is_some());
            if let (Some(selected), Some(quotient)) = (selected, quotient) {
                let selected = term(&transport, &selected, 0, &mut Vec::new(), &control).unwrap();
                let quotient = numeral(&Rational::from(quotient), false);
                let source = format!("(set-logic QF_LIA)(declare-const v0 Int)(assert (distinct {selected} (+ v0 {quotient})))");
                assert_eq!(
                    decide(&source, true, control, false).unwrap().0,
                    ScriptAnswer::Unsat
                );
            }
        }
    }

    #[test]
    fn exact_integer_quotients_keep_original_model_checks() {
        let source = "(set-logic QF_LIA)(assert (forall ((a Int)) (exists ((x Int)) (= (* 2 x) (+ (* 2 a) 2)))))";
        let control = Rc::new(CheckControl::new(&CheckLimits::default()));
        let (refutation, model) = check_with_model(source, true, Rc::clone(&control)).unwrap();
        assert!(refutation.is_none());
        assert!(
            checker::sat::check(source, true, model.unwrap(), Rc::clone(&control))
                .unwrap()
                .matches(source)
        );
        let false_source = "(set-logic QF_LIA)(assert (forall ((a Int)) (exists ((x Int)) (= (* 2 x) (+ (* 2 a) 1)))))";
        assert!(checker::sat::check(
            false_source,
            true,
            ScriptModel::from_constants(Vec::new()),
            control
        )
        .is_none());
    }

    #[test]
    fn symbolic_tuple_preserves_memory_and_cancellation_stops() {
        let control = Rc::new(CheckControl::new(&CheckLimits::default()));
        let mut transport = Transport::capture(
            "(set-logic QF_LIA)(declare-const a Int)(assert (= a 0))",
            true,
            &control,
        )
        .unwrap();
        let lowering = Lowering::of_query(&transport.snapshot).unwrap();
        let (_, model) = decide(
            "(set-logic QF_LIA)(declare-const a Int)(assert (= a 0))",
            true,
            Rc::clone(&control),
            false,
        )
        .unwrap();
        let boolean = transport.session.bool_sort();
        let truth = Formula::Ground {
            operator: Operator::BoolConst(true),
            sort: boolean,
            arguments: Box::new([]),
        };
        let values = Counterexample {
            model: model.unwrap(),
            names: None,
            literals: vec![Formula::Ground {
                operator: Operator::And,
                sort: boolean,
                arguments: vec![truth.clone(); 4096].into(),
            }],
        };
        let result =
            crate::check_control::test_allocations::refusing_allocations_from(4096, || {
                tuple(
                    &mut transport,
                    &lowering,
                    AtomId(0),
                    &truth,
                    &[boolean],
                    0,
                    &values,
                    &control,
                )
            });
        assert!(result.is_err());
        assert_eq!(
            control.poll(),
            Err(crate::check_control::StopReason::ResourceExhausted(
                crate::check_control::ResourceKind::Memory
            ))
        );
        let token = crate::query::CancellationToken::new();
        token.cancel();
        let stopped = CheckControl::new(&CheckLimits {
            cancellation: Some(token),
            ..Default::default()
        });
        assert!(tuple(
            &mut transport,
            &lowering,
            AtomId(0),
            &truth,
            &[boolean],
            0,
            &values,
            &stopped
        )
        .is_err());
        assert_eq!(
            stopped.poll(),
            Err(crate::check_control::StopReason::Cancelled)
        );
    }

    #[test]
    fn symbolic_bounds_skip_invalid_model_hints_and_keep_other_literals() {
        let control = Rc::new(CheckControl::new(&CheckLimits::default()));
        let mut origin = Transport::capture(
            "(set-logic QF_LIA)(declare-const a Int)(assert true)",
            true,
            &control,
        )
        .unwrap();
        let source_text = "(set-logic QF_LIA)(declare-const v0 Int)(assert (forall ((z Int)) (and (= z 0) (>= v0 1))))";
        let source = Transport::capture(source_text, true, &control).unwrap();
        let mut lowering = Lowering::of_query(&source.snapshot).unwrap();
        lowering.skolemize_all(&control).unwrap();
        let (_, model) = decide("(set-logic QF_LIA)(declare-const k0 Bool)(declare-const v0 Int)(assert k0)(assert (= v0 2))", true, Rc::clone(&control), false).unwrap();
        let model = model.unwrap();
        for failure in [0, 3] {
            let previous = PRODUCER_FAILURE.with(|state| state.replace(failure));
            let translated = literals(&mut origin, &source, &lowering, &model, &control);
            assert_eq!(PRODUCER_FAILURE.with(|state| state.replace(previous)), 0);
            let translated = translated.unwrap();
            assert!(!translated.is_empty());
            for literal in translated {
                let text = term(&origin, &literal, 0, &mut Vec::new(), &control).unwrap();
                assert!(text.contains("v0"), "{text}");
                assert!(!text.contains("k0"), "{text}");
            }
            assert!(check(source_text, true, Rc::clone(&control))
                .unwrap()
                .unwrap()
                .matches(source_text));
        }
    }

    #[test]
    fn symbolic_bounds_normalize_linear_terms_without_expanding_opaque_leaves() {
        let control = Rc::new(CheckControl::new(&CheckLimits::default()));
        let mut transport = Transport::capture(
            "(set-logic QF_LRA)(declare-const a Real)(declare-const b Real)(assert (>= a b))",
            false,
            &control,
        )
        .unwrap();
        let sort = transport.real_sort;
        let mut variables = Vec::new();
        for id in 0..2 {
            let declaration = transport
                .declaration(Meaning::Variable(id, Ty::Real))
                .unwrap();
            variables.push(Formula::Ground {
                operator: Operator::Apply(declaration),
                sort,
                arguments: Box::new([]),
            });
        }
        let a = variables[0].clone();
        let b = variables[1].clone();
        let zero = transport.number(Rational::from(0), sort).unwrap();
        let two = transport.number(Rational::from(2), sort).unwrap();
        let three = transport.number(Rational::from(3), sort).unwrap();
        let negative = transport.number(Rational::from(-1), sort).unwrap();
        let difference = raw_arithmetic(
            &mut transport,
            Op::Sub,
            sort,
            vec![zero.clone(), a.clone()],
            &control,
        )
        .unwrap();
        let negated = raw_arithmetic(
            &mut transport,
            Op::Mul,
            sort,
            vec![negative.clone(), difference],
            &control,
        )
        .unwrap();
        let opposite = raw_arithmetic(
            &mut transport,
            Op::Mul,
            sort,
            vec![negative, a.clone()],
            &control,
        )
        .unwrap();
        let cancellation = raw_arithmetic(
            &mut transport,
            Op::Add,
            sort,
            vec![a.clone(), opposite],
            &control,
        )
        .unwrap();
        let doubled = raw_arithmetic(
            &mut transport,
            Op::Add,
            sort,
            vec![a.clone(), a.clone()],
            &control,
        )
        .unwrap();
        let quotient =
            raw_arithmetic(&mut transport, Op::Div, sort, vec![doubled, two], &control).unwrap();
        let product =
            raw_arithmetic(&mut transport, Op::Mul, sort, vec![a.clone(), b], &control).unwrap();
        let opaque_product = raw_arithmetic(
            &mut transport,
            Op::Mul,
            sort,
            vec![three, product],
            &control,
        )
        .unwrap();
        let zero_divisor = raw_arithmetic(
            &mut transport,
            Op::Div,
            sort,
            vec![a.clone(), zero.clone()],
            &control,
        )
        .unwrap();
        for (source, expected) in [
            (negated, a.clone()),
            (cancellation, zero),
            (quotient, a),
            (opaque_product.clone(), opaque_product),
            (zero_divisor.clone(), zero_divisor),
        ] {
            let normalized = normalize(&mut transport, &source, sort, &control).unwrap();
            assert_eq!(normalized, expected);
            assert_eq!(
                normalize(&mut transport, &normalized, sort, &control).unwrap(),
                normalized
            );
        }
    }
}
