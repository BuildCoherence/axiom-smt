use super::*;

// Bound the parameter grid and the exact arithmetic used to construct its critical cells.
const PARAMETER_DENOMINATOR: i32 = 5;
const PARAMETER_BITS: usize = 256;
const PARAMETER_CELL_DEGREE: usize = 8;
pub(super) const PARAMETER_SYMBOLS: usize = 40;
const PARAMETER_ROOT_REFINEMENTS: usize = 16;

#[derive(Clone, Copy)]
enum Strategy {
    Definitions,
    Bounds,
    Grid,
}

fn order(definitions: &[Option<Polynomial>]) -> Option<Vec<usize>> {
    let mut order: Vec<usize> = definitions
        .iter()
        .enumerate()
        .filter_map(|(symbol, definition)| definition.is_none().then_some(symbol))
        .collect();
    while order.len() < definitions.len() {
        let ready = definitions.iter().enumerate().find_map(|(symbol, p)| {
            (!order.contains(&symbol)
                && p.as_ref()?.degrees().keys().all(|&dependency| {
                    dependency as usize == symbol || order.contains(&(dependency as usize))
                }))
            .then_some(symbol)
        })?;
        order.push(ready);
    }
    Some(order)
}

fn plan(
    nodes: &[RealNode],
    roots: &[RealRoot],
    count: usize,
    bounded: bool,
    control: &CheckControl,
) -> Option<Vec<Option<Polynomial>>> {
    let polynomials = polynomials(nodes, control)?;
    let mut equations = Vec::new();
    for id in clauses(nodes, roots, control)? {
        control.poll().ok()?;
        let node = nodes.get(id)?;
        if node.kind == K::Equal && node.args.len() == 2 {
            if let (Some(left), Some(right)) = (
                polynomials.get(node.args[0] as usize)?.as_ref(),
                polynomials.get(node.args[1] as usize)?.as_ref(),
            ) {
                equations.push(left.add(right, -1));
            }
        }
    }
    // Purely affine definitions already have a search using the linear relaxation's preferred model.
    if !bounded
        && !equations.iter().any(|p| {
            p.0.keys()
                .any(|monomial| monomial.iter().map(|&(_, exponent)| exponent).sum::<u32>() > 1)
        })
    {
        return None;
    }
    let mut definitions = vec![None; count];
    let mut used = vec![false; equations.len()];
    loop {
        control.poll().ok()?;
        let mut choices = Vec::new();
        let mut frequency = BTreeMap::<u32, usize>::new();
        for (id, p) in equations.iter().enumerate() {
            control.poll().ok()?;
            if bounded || !used[id] {
                for symbol in p.degrees().keys() {
                    control.poll().ok()?;
                    *frequency.entry(*symbol).or_default() += 1;
                }
            }
        }
        for (id, p) in equations.iter().enumerate().filter(|(id, _)| !used[*id]) {
            control.poll().ok()?;
            for (symbol, degree) in p.degrees() {
                control.poll().ok()?;
                if degree > 2 || definitions.get(symbol as usize)?.is_some() {
                    continue;
                }
                choices.push((degree, frequency[&symbol], std::cmp::Reverse(symbol), id));
            }
        }
        choices.sort();
        let mut selected = None;
        for (_, _, symbol, id) in choices {
            control.poll().ok()?;
            let symbol = symbol.0 as usize;
            definitions[symbol] = Some(equations[id].clone());
            let acyclic = order(&definitions).is_some();
            definitions[symbol] = None;
            if acyclic {
                selected = Some((symbol, id));
                break;
            }
        }
        let Some((symbol, id)) = selected else { break };
        definitions[symbol] = Some(equations[id].clone());
        used[id] = true;
    }
    Some(definitions)
}

fn remap(polynomial: &Polynomial, mapping: &[usize]) -> Polynomial {
    Polynomial(
        polynomial
            .0
            .iter()
            .map(|(monomial, coefficient)| {
                let mut monomial: Vec<_> = monomial
                    .iter()
                    .map(|&(symbol, exponent)| (mapping[symbol as usize] as u32, exponent))
                    .collect();
                monomial.sort();
                (monomial, coefficient.clone())
            })
            .collect(),
    )
}

pub(in super::super) fn search(
    nodes: &[RealNode],
    roots: &[RealRoot],
    sorts: &[RealSort],
    preferred: &[RealEvalValue],
    bits: usize,
    accept: &dyn Fn(&[RealEvalValue]) -> bool,
    control: &CheckControl,
) -> Option<Vec<RealEvalValue>> {
    search_with_strategy(
        (nodes, roots),
        sorts,
        preferred,
        bits,
        accept,
        control,
        Strategy::Definitions,
    )
}

pub(in super::super) fn search_bounds(
    nodes: &[RealNode],
    roots: &[RealRoot],
    sorts: &[RealSort],
    preferred: &[RealEvalValue],
    bits: usize,
    accept: &dyn Fn(&[RealEvalValue]) -> bool,
    control: &CheckControl,
) -> Option<Vec<RealEvalValue>> {
    search_with_strategy(
        (nodes, roots),
        sorts,
        preferred,
        bits,
        accept,
        control,
        Strategy::Bounds,
    )
}

/// A bounded parameter grid, including when no rational coordinate can be completed.
/// Algebraic callers reconstruct their coordinates in `accept` before judging the originals.
pub(in super::super) fn search_grid(
    nodes: &[RealNode],
    roots: &[RealRoot],
    sorts: &[RealSort],
    preferred: &[RealEvalValue],
    bits: usize,
    accept: &dyn Fn(&[RealEvalValue]) -> bool,
    control: &CheckControl,
) -> Option<Vec<RealEvalValue>> {
    search_with_strategy(
        (nodes, roots),
        sorts,
        preferred,
        bits,
        accept,
        control,
        Strategy::Grid,
    )
}

fn search_with_strategy(
    originals: (&[RealNode], &[RealRoot]),
    sorts: &[RealSort],
    preferred: &[RealEvalValue],
    bits: usize,
    accept: &dyn Fn(&[RealEvalValue]) -> bool,
    control: &CheckControl,
    strategy: Strategy,
) -> Option<Vec<RealEvalValue>> {
    let bounded = !matches!(strategy, Strategy::Definitions);
    let (nodes, roots) = originals;
    if sorts.is_empty()
        || sorts.len() > PARAMETER_SYMBOLS
        || sorts.len() != preferred.len()
        || sorts.iter().any(|sort| *sort != RealSort::Real)
    {
        return None;
    }
    let definitions = plan(nodes, roots, sorts.len(), bounded, control)?;
    let order = order(&definitions)?;
    let mut mapping = vec![0; sorts.len()];
    for (new, &old) in order.iter().enumerate() {
        mapping[old] = new;
    }
    let mut nodes = nodes.to_vec();
    for node in &mut nodes {
        control.poll().ok()?;
        if let K::Variable(symbol) = node.kind {
            node.kind = K::Variable(*mapping.get(symbol as usize)? as u32);
        }
    }
    let completion: Vec<_> = order
        .iter()
        .map(|&old| definitions[old].as_ref().map(|p| remap(p, &mapping)))
        .collect();
    let preferred: Vec<_> = order.iter().map(|&old| preferred[old].clone()).collect();
    let comparisons = comparisons(&nodes, &polynomials(&nodes, control)?);
    let clauses = clauses(&nodes, roots, control)?;
    let bounds = if bounded {
        Some(bounds::comparisons(
            &nodes,
            &clauses,
            &comparisons,
            control,
        )?)
    } else {
        None
    };
    if bounded && bounds.as_ref().is_none_or(Vec::is_empty) {
        return None;
    }
    let mut space = Space {
        nodes: &nodes,
        roots,
        sorts,
        preferred: &preferred,
        atoms: atoms(&comparisons),
        comparisons,
        clauses,
        bits: bits.min(PARAMETER_BITS),
        completion: Some(&completion),
        bounds,
    };
    let mut seeded = preferred.clone();
    if bounded {
        for (symbol, value) in seeded.iter_mut().enumerate() {
            control.poll().ok()?;
            let range = bounds::range(&space, symbol, &[], control)?;
            if let Some(point) = range.seed(Rational::from(1)) {
                let (numerator, denominator) = point.into_numer_denom();
                *value = RealEvalValue::Real(RealRational::from_parts(numerator, denominator));
            }
        }
        space.preferred = &seeded;
    }
    let restore = |values: &[RealEvalValue]| {
        mapping
            .iter()
            .map(|&new| values[new].clone())
            .collect::<Vec<_>>()
    };
    let accept = |values: &[RealEvalValue]| accept(&restore(values));
    let found = if matches!(strategy, Strategy::Bounds) && completion.iter().all(Option::is_none) {
        jump(&space, &accept, control)
    } else {
        descend(&space, matches!(strategy, Strategy::Grid), &accept, control)
    }?;
    Some(restore(&found))
}

fn univariate(
    p: &Polynomial,
    symbol: u32,
    assigned: &[Rational],
    bits: usize,
    control: &CheckControl,
) -> Option<Vec<Rational>> {
    let degree = p.degrees().get(&symbol).copied().unwrap_or(0) as usize;
    let mut coefficients = vec![Polynomial::default(); degree + 1];
    for (monomial, coefficient) in &p.0 {
        control.poll().ok()?;
        let degree = monomial
            .iter()
            .find(|&&(s, _)| s == symbol)
            .map_or(0, |&(_, e)| e) as usize;
        let monomial = monomial
            .iter()
            .copied()
            .filter(|&(s, _)| s != symbol)
            .collect();
        coefficients[degree].0.insert(monomial, coefficient.clone());
    }
    Some(trimmed(
        coefficients
            .iter()
            .map(|p| p.value(assigned, bits, control))
            .collect::<Option<Vec<_>>>()?,
    ))
}

pub(in super::super) fn rational_roots(p: &[Rational]) -> Vec<Rational> {
    match p.len() {
        2 => vec![-Rational::from(&p[0] / &p[1])],
        3 => {
            let discriminant: Rational =
                Rational::from(&p[1] * &p[1]) - Rational::from(&p[0] * &p[2]) * 4;
            if discriminant < 0
                || !discriminant.numer().is_perfect_square()
                || !discriminant.denom().is_perfect_square()
            {
                return Vec::new();
            }
            let root = Rational::from((
                discriminant.numer().clone().sqrt(),
                discriminant.denom().clone().sqrt(),
            ));
            let denominator = Rational::from(&p[2] * 2);
            vec![
                (-p[1].clone() + &root) / &denominator,
                (-p[1].clone() - root) / denominator,
            ]
        }
        _ => Vec::new(),
    }
}

pub(super) fn candidates(
    space: &Space<'_>,
    completion: &[Option<Polynomial>],
    level: usize,
    assigned: &[RealEvalValue],
    widened: bool,
    control: &CheckControl,
) -> Vec<RealEvalValue> {
    let propose = || -> Option<Vec<Rational>> {
        control.poll().ok()?;
        let numbers = assigned.iter().map(number).collect::<Option<Vec<_>>>()?;
        if let Some(p) = &completion[level] {
            let p = univariate(p, level as u32, &numbers, space.bits, control)?;
            if !p.is_empty() {
                return Some(rational_roots(&p));
            }
        }
        let range = if space.bounds.is_some() {
            Some(bounds::range(space, level, &numbers, control)?)
        } else {
            None
        };
        let mut points = vec![number(&space.preferred[level])?];
        if let Some(range) = &range {
            points.extend(range.points());
        }
        let mut together = vec![Rational::from(1)];
        for atom in &space.atoms {
            control.poll().ok()?;
            if atom.last_symbol() != Some(level as u32) {
                continue;
            }
            let p = univariate(atom, level as u32, &numbers, space.bits, control)?;
            points.extend(rational_roots(&p));
            if space.bounds.is_some() {
                points.extend(samples(space, &p, widened.then_some(control)));
            }
            if p.len() > 1 && together.len() + p.len() - 2 <= PARAMETER_CELL_DEGREE {
                together = product(&together, &p);
            }
        }
        for denominator in 1..=PARAMETER_DENOMINATOR {
            // The fallback also samples between one and the existing outer anchor, two.
            let upper = denominator * if widened { 2 } else { 1 };
            for numerator in 1..=upper {
                let q = Rational::from((numerator, denominator));
                for value in [q.clone(), Rational::from(&q * &q)] {
                    points.push(value.clone());
                    points.push(-value);
                }
            }
        }
        points.extend([Rational::from(2), Rational::from(-2)]);
        if let Some(range) = &range {
            points.extend(range.refinements());
        }
        points.extend(samples(space, &together, widened.then_some(control)));
        if let Some(range) = &range {
            points.retain(|point| range.contains(point));
        }
        Some(points)
    };
    let mut seen = Vec::new();
    propose()
        .unwrap_or_default()
        .into_iter()
        .filter(|point| {
            if seen.contains(point) {
                false
            } else {
                seen.push(point.clone());
                true
            }
        })
        .map(|point| {
            let (numerator, denominator) = point.into_numer_denom();
            RealEvalValue::Real(RealRational::from_parts(numerator, denominator))
        })
        .collect()
}

pub(super) fn cell_degree(space: &Space<'_>) -> usize {
    if space.bounds.is_some() {
        PARAMETER_CELL_DEGREE
    } else {
        SEARCH_DEGREE as usize
    }
}

pub(super) fn restriction(
    space: &Space<'_>,
    p: &Polynomial,
    symbol: u32,
    assigned: &[Rational],
    control: &CheckControl,
) -> Option<Vec<Rational>> {
    if space.bounds.is_some() {
        univariate(p, symbol, assigned, space.bits, control)
    } else {
        p.univariate(symbol, assigned)
    }
}

pub(super) fn samples(
    space: &Space<'_>,
    p: &[Rational],
    control: Option<&CheckControl>,
) -> Vec<Rational> {
    if space.bounds.is_some()
        && (p.len() > PARAMETER_CELL_DEGREE + 1
            || p.iter().any(|q| {
                q.numer().significant_bits() as usize > space.bits
                    || q.denom().significant_bits() as usize > space.bits
            }))
    {
        return Vec::new();
    }
    let refinements = if space.bounds.is_some() {
        PARAMETER_ROOT_REFINEMENTS
    } else {
        0
    };
    cell_samples_inner(p, space.bits, refinements, control).unwrap_or_default()
}

#[path = "nonlinear_model_bounds.rs"]
pub(super) mod bounds;
