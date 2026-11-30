use super::*;
use crate::certify::fp::Float;
use std::time::Duration;

const MAX_ROOTS: usize = 2;
const MAX_CANDIDATES: usize = 64;
#[allow(
    clippy::disallowed_methods,
    reason = "L: fixed FP sampling ceiling; the parent control clamps the child deadline"
)]
const SAMPLING_TIME: Duration = Duration::from_millis(100);

fn scalar_fp_view(
    commands: &[&SExpr],
    name: &str,
    width: u32,
    control: &CheckControl,
) -> Result<Option<crate::term::floating_point::Format>, String> {
    let mut pending = commands.to_vec();
    while let Some(expr) = pending.pop() {
        control.poll().map_err(|e| format!("stopped: {e:?}"))?;
        let Ok(xs) = items(expr) else { continue };
        if xs.len() == 2 && atom(&xs[1]) == Some(name) {
            if let Ok(head) = items(&xs[0]) {
                if head.len() == 4 && reserved(&head[0], "_") && atom(&head[1]) == Some("to_fp") {
                    if let (Ok(exponent), Ok(precision)) = (
                        super::super::numeral(&head[2]),
                        super::super::numeral(&head[3]),
                    ) {
                        if let Ok(format) =
                            crate::term::floating_point::Format::new(exponent, precision)
                        {
                            if format.width() == width {
                                return Ok(Some(format));
                            }
                        }
                    }
                }
            }
        }
        pending.extend(xs);
    }
    Ok(None)
}

fn sample_scalar_view(
    analysis: &mut Analysis<'_>,
    commands: &[&SExpr],
    name: &str,
    width: u32,
    parent: &CheckControl,
    budget: &CheckControl,
) -> Result<Option<Outcome>, String> {
    let control = budget.within_work(1_048_576);
    let Some(format) = scalar_fp_view(commands, name, width, &control)? else {
        return Ok(None);
    };
    // These are only candidate bit patterns. Original BV constraints and every
    // FP assertion remain authoritative, including uses outside this FP view.
    for negative in [false, true] {
        for numerator in 0..32 {
            control.poll().map_err(|e| format!("stopped: {e:?}"))?;
            let value = rug::Rational::from((if negative { -numerator } else { numerator }, 8));
            let bits = Float::round(format, 0, value, negative)?.bits;
            analysis
                .env
                .values
                .insert(name.into(), Value::Bits(width, bits.into()));
            if !analysis.assertions.iter().all(|assertion| {
                matches!(
                    analysis.env.eval(assertion, &HashMap::new(), &control),
                    Ok(Value::Boolean(true))
                )
            }) {
                continue;
            }
            let printed = super::super::printed_model(analysis.env.values.clone());
            if let Ok(env) = super::super::judge(commands, &printed, &control) {
                control.poll().map_err(|e| format!("stopped: {e:?}"))?;
                parent.poll().map_err(|e| format!("stopped: {e:?}"))?;
                return Ok(Some(Outcome::Sat(printed, Box::new(env))));
            }
        }
    }
    Ok(None)
}

struct Binding<'a> {
    expression: &'a SExpr,
    dependencies: HashSet<String>,
}

fn support(analysis: &Analysis<'_>, expr: &SExpr) -> Result<Option<HashSet<String>>, String> {
    let expression = analysis.expression(expr, &HashMap::new(), 0)?;
    Ok(expression
        .support
        .iter()
        .map(|leaf| match leaf {
            Leaf::Scalar(name, Sort::Float(_)) => Some(name.clone()),
            _ => None,
        })
        .collect())
}

fn insert(values: &mut Vec<Value>, value: Value) {
    if values.len() < MAX_CANDIDATES && !values.contains(&value) {
        values.push(value);
    }
}

fn constant(analysis: &Analysis<'_>, expr: &SExpr) -> Result<Option<Value>, String> {
    let value = analysis.expression(expr, &HashMap::new(), 0)?;
    Ok(value
        .support
        .is_empty()
        .then(|| value.value.clone())
        .flatten())
}

fn domains(
    analysis: &Analysis<'_>,
    atoms: &[&SExpr],
    bodies: &[SExpr],
    roots: &[(String, Sort)],
    control: &CheckControl,
) -> Result<Vec<Vec<Value>>, String> {
    let mut domains = roots.iter().map(|_| Vec::new()).collect::<Vec<_>>();
    let mut bounds = vec![Vec::new(); roots.len()];
    for atom_expr in atoms {
        control.poll().map_err(|e| format!("stopped: {e:?}"))?;
        let Ok(xs) = items(atom_expr) else { continue };
        let Some(operator) = xs.first().and_then(atom) else {
            continue;
        };
        if xs.len() != 3
            || analysis.env.functions.contains_key(operator)
            || !matches!(operator, "fp.leq" | "fp.geq" | "fp.lt" | "fp.gt")
        {
            continue;
        }
        for (variable, value, reverse) in [(&xs[1], &xs[2], false), (&xs[2], &xs[1], true)] {
            let Some(name) = atom(variable) else { continue };
            let Some(index) = roots.iter().position(|(root, _)| root == name) else {
                continue;
            };
            let Some(value) = constant(analysis, value)? else {
                continue;
            };
            if value.sort() != roots[index].1 {
                continue;
            }
            let lower = matches!(
                (operator, reverse),
                ("fp.geq" | "fp.gt", false) | ("fp.leq" | "fp.lt", true)
            );
            bounds[index].push((!lower, value));
        }
    }
    for (values, mut candidates) in domains.iter_mut().zip(bounds) {
        candidates.sort_by_key(|(upper, _)| *upper);
        for (_, value) in candidates {
            insert(values, value);
        }
    }
    for ((_, sort), values) in roots.iter().zip(&mut domains) {
        let Sort::Float(format) = sort else {
            unreachable!("FP sampling root")
        };
        for (numerator, denominator) in [(0, 1), (1, 2), (-1, 2), (1, 1), (-1, 1)] {
            let value = Float::round(
                *format,
                0,
                rug::Rational::from((numerator, denominator)),
                false,
            )?;
            insert(values, Value::Float(*format, value.bits));
        }
        insert(values, Value::Float(*format, 1u128 << (format.width() - 1)));
    }
    let mut pending = bodies.iter().collect::<Vec<_>>();
    while let Some(expr) = pending.pop() {
        control.poll().map_err(|e| format!("stopped: {e:?}"))?;
        let candidate = match &expr.kind {
            SExprKind::Atom(_) => atom(expr).is_some_and(|name| {
                analysis
                    .env
                    .functions
                    .get(name)
                    .is_some_and(|f| f.parameters.is_empty())
            }),
            SExprKind::List(xs) => {
                pending.extend(xs.iter().skip(1));
                xs.first()
                    .and_then(atom)
                    .is_some_and(|name| matches!(name, "fp" | "_"))
                    || xs
                        .first()
                        .and_then(|head| items(head).ok())
                        .is_some_and(|head| {
                            head.get(1)
                                .and_then(atom)
                                .is_some_and(|name| matches!(name, "to_fp" | "to_fp_unsigned"))
                        })
            }
        };
        if candidate {
            if let Some(value @ Value::Float(_, _)) = constant(analysis, expr)? {
                for ((_, sort), values) in roots.iter().zip(&mut domains) {
                    if value.sort() == *sort {
                        insert(values, value.clone());
                    }
                }
            }
        }
    }
    Ok(domains)
}

pub(super) fn check(commands: &[&SExpr], parent: &CheckControl) -> Result<Option<Outcome>, String> {
    #[allow(
        clippy::disallowed_methods,
        reason = "L: fixed scalar-carrier search ceiling; the parent control clamps the child deadline"
    )]
    let carrier_budget = parent.within(Duration::from_secs(1));
    let deadline = parent.within(SAMPLING_TIME);
    let control = deadline.within_work(MAX_ANALYSIS_WORK);
    let mut analysis = Analysis::read(commands, &control)?;
    if let [(name, Sort::Bits(width @ (32 | 64)))] = analysis.declarations.as_slice() {
        let (name, width) = (name.clone(), *width);
        return sample_scalar_view(
            &mut analysis,
            commands,
            &name,
            width,
            parent,
            &carrier_budget,
        );
    }
    if analysis
        .declarations
        .iter()
        .any(|(_, sort)| !matches!(sort, Sort::Float(_)))
    {
        return Ok(None);
    }
    let bodies = analysis
        .assertions
        .iter()
        .map(|assertion| {
            crate::certify::fp::quantified::ground_body(&analysis.env, assertion, &control)
        })
        .collect::<Result<Vec<_>, _>>()?;
    let mut pending = bodies.iter().collect::<Vec<_>>();
    let mut atoms = Vec::new();
    while let Some(expr) = pending.pop() {
        control.poll().map_err(|e| format!("stopped: {e:?}"))?;
        if let Ok(xs) = items(expr) {
            if xs.first().and_then(atom) == Some("and")
                && !analysis.env.functions.contains_key("and")
            {
                pending.extend(xs.iter().skip(1).rev());
                continue;
            }
        }
        atoms.push(expr);
    }
    let mut needed = HashSet::new();
    for body in &bodies {
        let Some(names) = support(&analysis, body)? else {
            return Ok(None);
        };
        needed.extend(names);
    }
    if needed.is_empty() {
        return Ok(None);
    }
    let sorts = analysis
        .declarations
        .iter()
        .cloned()
        .collect::<HashMap<_, _>>();
    let mut bindings = HashMap::new();
    for atom_expr in &atoms {
        control.poll().map_err(|e| format!("stopped: {e:?}"))?;
        let Ok(xs) = items(atom_expr) else { continue };
        let Some(operator) = xs.first().and_then(atom) else {
            continue;
        };
        if xs.len() != 3
            || !matches!(operator, "=" | "fp.eq")
            || analysis.env.functions.contains_key(operator)
        {
            continue;
        }
        for (variable, expression) in [(&xs[1], &xs[2]), (&xs[2], &xs[1])] {
            let Some(name) = atom(variable) else { continue };
            if !needed.contains(name) || !matches!(sorts.get(name), Some(Sort::Float(_))) {
                continue;
            }
            let Some(dependencies) = support(&analysis, expression)? else {
                return Ok(None);
            };
            if dependencies.contains(name) {
                continue;
            }
            bindings.entry(name.to_owned()).or_insert(Binding {
                expression,
                dependencies,
            });
            break;
        }
    }
    let roots = analysis
        .declarations
        .iter()
        .filter(|(name, _)| needed.contains(name) && !bindings.contains_key(name))
        .cloned()
        .collect::<Vec<_>>();
    if roots.is_empty() || roots.len() > MAX_ROOTS {
        return Ok(None);
    }
    let mut assigned = roots
        .iter()
        .map(|(name, _)| name.clone())
        .collect::<HashSet<_>>();
    let mut order = Vec::new();
    while assigned.len() < needed.len() {
        let previous = assigned.len();
        for (name, _) in &analysis.declarations {
            if assigned.contains(name) {
                continue;
            }
            if let Some(binding) = bindings.get(name) {
                if binding.dependencies.is_subset(&assigned) {
                    order.push(name.clone());
                    assigned.insert(name.clone());
                }
            }
        }
        if assigned.len() == previous {
            return Ok(None);
        }
    }
    let domains = domains(&analysis, &atoms, &bodies, &roots, &control)?;
    let Some(count) = domains
        .iter()
        .try_fold(1usize, |total, values| total.checked_mul(values.len()))
    else {
        return Ok(None);
    };
    if count > MAX_ASSIGNMENTS {
        return Ok(None);
    }
    for mut ordinal in 0..count {
        control.poll().map_err(|e| format!("stopped: {e:?}"))?;
        for ((name, _), values) in roots.iter().zip(&domains) {
            analysis
                .env
                .values
                .insert(name.clone(), values[ordinal % values.len()].clone());
            ordinal /= values.len();
        }
        let mut valid = true;
        for name in &order {
            let binding = &bindings[name];
            match analysis
                .env
                .eval(binding.expression, &HashMap::new(), &control)
            {
                Ok(value) if value.sort() == sorts[name] => {
                    analysis.env.values.insert(name.clone(), value);
                }
                _ => {
                    valid = false;
                    break;
                }
            }
        }
        if !valid {
            continue;
        }
        let printed = super::super::printed_model(analysis.env.values.clone());
        match super::super::judge(commands, &printed, &control) {
            Ok(env) => {
                parent.poll().map_err(|e| format!("stopped: {e:?}"))?;
                return Ok(Some(Outcome::Sat(printed, Box::new(env))));
            }
            Err(_) => {
                control.poll().map_err(|e| format!("stopped: {e:?}"))?;
            }
        }
    }
    Ok(None)
}

#[cfg(test)]
mod tests;
