use super::*;

pub(super) const SUBSTITUTION_DEFINITIONS: usize = 32;

struct Definition {
    symbol: u32,
    rhs: u32,
    polynomial: Polynomial,
    dependencies: std::collections::BTreeSet<u32>,
}

fn dependencies(
    nodes: &[RealNode],
    rhs: u32,
    control: &CheckControl,
) -> Option<std::collections::BTreeSet<u32>> {
    let mut dependencies = std::collections::BTreeSet::new();
    let mut visited = vec![false; nodes.len()];
    let mut pending = vec![rhs];
    while let Some(id) = pending.pop() {
        control.poll().ok()?;
        if std::mem::replace(&mut visited[id as usize], true) {
            continue;
        }
        let node = &nodes[id as usize];
        if let K::Variable(symbol) = node.kind {
            dependencies.insert(symbol);
        }
        pending.extend(node.args.iter().copied());
    }
    Some(dependencies)
}

fn definitions(
    nodes: &[RealNode],
    roots: &[RealRoot],
    control: &CheckControl,
) -> Option<Vec<Definition>> {
    let polynomials = polynomials(nodes, control)?;
    let mut pending = BTreeMap::new();
    for id in clauses(nodes, roots, control)? {
        control.poll().ok()?;
        let node = &nodes[id];
        if node.kind != K::Equal || node.args.len() != 2 {
            continue;
        }
        for (left, rhs) in [(node.args[0], node.args[1]), (node.args[1], node.args[0])] {
            let K::Variable(symbol) = nodes[left as usize].kind else {
                continue;
            };
            let Some(polynomial) = polynomials[rhs as usize].as_ref() else {
                continue;
            };
            let dependencies = dependencies(nodes, rhs, control)?;
            if dependencies.contains(&symbol) {
                continue;
            }
            pending.entry(symbol).or_insert_with(|| Definition {
                symbol,
                rhs,
                polynomial: polynomial.clone(),
                dependencies,
            });
            break;
        }
        if pending.len() > SUBSTITUTION_DEFINITIONS {
            return None;
        }
    }
    let mut ordered = Vec::new();
    loop {
        control.poll().ok()?;
        let ready = pending.iter().find_map(|(&symbol, definition)| {
            definition
                .dependencies
                .iter()
                .all(|dependency| !pending.contains_key(dependency))
                .then_some(symbol)
        });
        let Some(symbol) = ready else { break };
        ordered.push(pending.remove(&symbol)?);
    }
    (!ordered.is_empty()).then_some(ordered)
}

pub(in super::super) fn has_nonlinear_definition(
    nodes: &[RealNode],
    roots: &[RealRoot],
    control: &CheckControl,
) -> bool {
    definitions(nodes, roots, control).is_some_and(|definitions| {
        definitions.iter().any(|definition| {
            definition.polynomial.0.keys().any(|monomial| {
                monomial.len() > 1 || monomial.iter().any(|&(_, degree)| degree > 1)
            })
        })
    })
}

fn rebuild(
    nodes: &[RealNode],
    definitions: &[Definition],
    control: &CheckControl,
) -> Option<(Vec<RealNode>, Vec<u32>)> {
    let substitutions: BTreeMap<_, _> = definitions
        .iter()
        .map(|definition| (definition.symbol, definition.rhs))
        .collect();
    let mut translated = vec![None; nodes.len()];
    let mut rebuilt = Vec::new();
    for start in 0..nodes.len() {
        let mut pending = vec![(start, false)];
        while let Some((id, visited)) = pending.pop() {
            control.poll().ok()?;
            if translated[id].is_some() {
                continue;
            }
            let node = &nodes[id];
            let replacement = match node.kind {
                K::Variable(symbol) => substitutions.get(&symbol).copied(),
                _ => None,
            };
            if !visited {
                pending.push((id, true));
                if let Some(rhs) = replacement {
                    pending.push((rhs as usize, false));
                } else {
                    pending.extend(node.args.iter().map(|&child| (child as usize, false)));
                }
                continue;
            }
            if let Some(rhs) = replacement {
                translated[id] = translated[rhs as usize];
            } else {
                let mut node = node.clone();
                node.args = node
                    .args
                    .iter()
                    .map(|&child| translated[child as usize])
                    .collect::<Option<Box<[_]>>>()?;
                translated[id] = Some(u32::try_from(rebuilt.len()).ok()?);
                rebuilt.push(node);
            }
        }
    }
    Some((rebuilt, translated.into_iter().collect::<Option<_>>()?))
}

fn restore(
    assignment: &[RealEvalValue],
    definitions: &[Definition],
    bits: usize,
    control: &CheckControl,
) -> Option<Vec<RealEvalValue>> {
    let mut restored = assignment.to_vec();
    let mut numbers = restored.iter().map(number).collect::<Option<Vec<_>>>()?;
    for definition in definitions {
        control.poll().ok()?;
        let value = definition.polynomial.value(&numbers, bits, control)?;
        if value.numer().significant_bits() as usize > bits
            || value.denom().significant_bits() as usize > bits
        {
            return None;
        }
        let symbol = definition.symbol as usize;
        numbers[symbol] = value.clone();
        let (numerator, denominator) = value.into_numer_denom();
        restored[symbol] = RealEvalValue::Real(RealRational::from_parts(numerator, denominator));
    }
    Some(restored)
}

pub(super) fn search(
    nodes: &[RealNode],
    roots: &[RealRoot],
    sorts: &[RealSort],
    preferred: &[RealEvalValue],
    bits: usize,
    accept: &dyn Fn(&[RealEvalValue]) -> bool,
    control: &CheckControl,
) -> Option<Vec<RealEvalValue>> {
    let definitions = definitions(nodes, roots, control)?;
    search_definitions(
        nodes,
        roots,
        definitions,
        (sorts, preferred, bits),
        accept,
        control,
        false,
    )
}

fn affine_node(
    nodes: &mut Vec<RealNode>,
    polynomial: &Polynomial,
    control: &CheckControl,
) -> Option<u32> {
    let mut terms = Vec::new();
    let numeral = |nodes: &mut Vec<RealNode>, value: &Rational| -> Option<u32> {
        control.poll().ok()?;
        let id = u32::try_from(nodes.len()).ok()?;
        nodes.push(RealNode {
            kind: K::RealNumeral,
            sort: RealSort::Real,
            args: Box::new([]),
            constant: Some(RealRational::from_parts(
                value.numer().clone(),
                value.denom().clone(),
            )),
        });
        Some(id)
    };
    for (monomial, coefficient) in &polynomial.0 {
        control.poll().ok()?;
        let term = if let [(symbol, 1)] = monomial.as_slice() {
            let variable = u32::try_from(nodes.len()).ok()?;
            nodes.push(RealNode {
                kind: K::Variable(*symbol),
                sort: RealSort::Real,
                args: Box::new([]),
                constant: None,
            });
            if *coefficient == 1 {
                variable
            } else {
                let coefficient = numeral(nodes, coefficient)?;
                let id = u32::try_from(nodes.len()).ok()?;
                nodes.push(RealNode {
                    kind: K::Mul,
                    sort: RealSort::Real,
                    args: vec![coefficient, variable].into(),
                    constant: None,
                });
                id
            }
        } else if monomial.is_empty() {
            numeral(nodes, coefficient)?
        } else {
            return None;
        };
        terms.push(term);
    }
    match terms.as_slice() {
        [] => numeral(nodes, &Rational::new()),
        [only] => Some(*only),
        _ => {
            let id = u32::try_from(nodes.len()).ok()?;
            nodes.push(RealNode {
                kind: K::Add,
                sort: RealSort::Real,
                args: terms.into(),
                constant: None,
            });
            Some(id)
        }
    }
}

fn affine_equations(
    nodes: &[RealNode],
    roots: &[RealRoot],
    count: usize,
    bits: usize,
    control: &CheckControl,
) -> Option<Vec<(u32, Polynomial)>> {
    let polynomials = polynomials(nodes, control)?;
    let affine = |p: &Polynomial| {
        p.0.keys()
            .all(|m| m.iter().map(|&(_, e)| e).sum::<u32>() <= 1)
    };
    let fits = |p: &Polynomial| -> Option<()> {
        for value in p.0.values() {
            control.poll().ok()?;
            if value.numer().significant_bits() as usize > bits
                || value.denom().significant_bits() as usize > bits
            {
                return None;
            }
        }
        Some(())
    };
    let mut nonlinear = vec![0usize; count];
    for p in polynomials.iter().flatten().filter(|p| !affine(p)) {
        control.poll().ok()?;
        for symbol in p.degrees().into_keys() {
            control.poll().ok()?;
            *nonlinear.get_mut(symbol as usize)? += 1;
        }
    }
    let mut solved: Vec<(u32, Polynomial)> = Vec::new();
    for id in clauses(nodes, roots, control)? {
        control.poll().ok()?;
        let node = &nodes[id];
        if node.kind != K::Equal || node.args.len() != 2 {
            continue;
        }
        let (Some(left), Some(right)) = (
            &polynomials[node.args[0] as usize],
            &polynomials[node.args[1] as usize],
        ) else {
            continue;
        };
        let mut row = left.add(right, -1);
        if !affine(&row) {
            continue;
        }
        fits(&row)?;
        for (symbol, pivot) in &solved {
            control.poll().ok()?;
            if let Some(coefficient) = row.0.get(&vec![(*symbol, 1)]).cloned() {
                row = row.add(&pivot.scale(&coefficient), -1);
                fits(&row)?;
            }
        }
        let symbol = row
            .degrees()
            .into_keys()
            .min_by_key(|&symbol| (nonlinear[symbol as usize], std::cmp::Reverse(symbol)));
        let Some(symbol) = symbol else {
            if !row.0.is_empty() {
                return None;
            }
            continue;
        };
        let coefficient = row.0.get(&vec![(symbol, 1)])?;
        row = row.scale(&Rational::from(coefficient.recip_ref()));
        fits(&row)?;
        // Keep every solved row in the remaining free variables for direct reconstruction.
        for (_, previous) in &mut solved {
            control.poll().ok()?;
            if let Some(coefficient) = previous.0.get(&vec![(symbol, 1)]).cloned() {
                *previous = previous.add(&row.scale(&coefficient), -1);
                fits(previous)?;
            }
        }
        solved.push((symbol, row));
        if solved.len() == SUBSTITUTION_DEFINITIONS {
            break;
        }
    }
    Some(solved)
}

pub(super) fn search_affine_bounds(
    nodes: &[RealNode],
    roots: &[RealRoot],
    sorts: &[RealSort],
    preferred: &[RealEvalValue],
    bits: usize,
    accept: &dyn Fn(&[RealEvalValue]) -> bool,
    control: &CheckControl,
) -> Option<Vec<RealEvalValue>> {
    let selected = affine_equations(nodes, roots, sorts.len(), bits, control)?;
    let mut nodes = nodes.to_vec();
    let mut definitions = Vec::new();
    for (symbol, mut polynomial) in selected {
        control.poll().ok()?;
        let coefficient = polynomial.0.remove(&vec![(symbol, 1)])?;
        let polynomial = polynomial.scale(&-Rational::from(coefficient.recip_ref()));
        let rhs = affine_node(&mut nodes, &polynomial, control)?;
        let dependencies = polynomial.degrees().into_keys().collect();
        definitions.push(Definition {
            symbol,
            rhs,
            polynomial,
            dependencies,
        });
        if definitions.len() == SUBSTITUTION_DEFINITIONS {
            break;
        }
    }
    if definitions.is_empty() {
        return None;
    }
    search_definitions(
        &nodes,
        roots,
        definitions,
        (sorts, preferred, bits),
        accept,
        control,
        true,
    )
}

fn search_definitions(
    nodes: &[RealNode],
    roots: &[RealRoot],
    definitions: Vec<Definition>,
    space: (&[RealSort], &[RealEvalValue], usize),
    accept: &dyn Fn(&[RealEvalValue]) -> bool,
    control: &CheckControl,
    bounded: bool,
) -> Option<Vec<RealEvalValue>> {
    let (sorts, preferred, bits) = space;
    let (mut nodes, translated) = rebuild(nodes, &definitions, control)?;
    let roots = roots
        .iter()
        .map(|root| RealRoot {
            node: translated[root.node as usize],
            ..*root
        })
        .collect::<Vec<_>>();
    let symbols = nodes
        .iter()
        .filter_map(|node| match node.kind {
            K::Variable(symbol) => Some(symbol),
            _ => None,
        })
        .collect::<std::collections::BTreeSet<_>>()
        .into_iter()
        .collect::<Vec<_>>();
    let indices = symbols
        .iter()
        .enumerate()
        .map(|(index, &symbol)| Some((symbol, u32::try_from(index).ok()?)))
        .collect::<Option<BTreeMap<_, _>>>()?;
    for node in &mut nodes {
        control.poll().ok()?;
        if let K::Variable(symbol) = node.kind {
            node.kind = K::Variable(*indices.get(&symbol)?);
        }
    }
    let expand = |values: &[RealEvalValue]| {
        let mut expanded = preferred.to_vec();
        for (&symbol, value) in symbols.iter().zip(values) {
            *expanded.get_mut(symbol as usize)? = value.clone();
        }
        restore(&expanded, &definitions, bits, control)
    };
    if symbols.is_empty() {
        return expand(&[]).filter(|values| accept(values));
    }
    let compact_sorts = symbols
        .iter()
        .map(|&symbol| sorts.get(symbol as usize).copied())
        .collect::<Option<Vec<_>>>()?;
    let compact_preferred = symbols
        .iter()
        .map(|&symbol| preferred.get(symbol as usize).cloned())
        .collect::<Option<Vec<_>>>()?;
    let lifted = |values: &[RealEvalValue]| expand(values).is_some_and(|values| accept(&values));
    let search = if bounded {
        parameter::search_bounds
    } else {
        super::search_raw
    };
    let found = search(
        &nodes,
        &roots,
        &compact_sorts,
        &compact_preferred,
        bits,
        &lifted,
        control,
    )?;
    expand(&found)
}
