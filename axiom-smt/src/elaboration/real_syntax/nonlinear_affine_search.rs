use super::*;

const AFFINE_DEFINITIONS: usize = 32;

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
            if dependencies.contains(&symbol)
                || polynomial.0.keys().any(|term| {
                    term.len() > 1 || term.first().is_some_and(|&(_, degree)| degree != 1)
                })
            {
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
        if pending.len() > AFFINE_DEFINITIONS {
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
        let polynomial = definition.polynomial.univariate(u32::MAX, &numbers)?;
        let value = polynomial.first().cloned().unwrap_or_default();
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
    let (nodes, translated) = rebuild(nodes, &definitions, control)?;
    let roots = roots
        .iter()
        .map(|root| RealRoot {
            node: translated[root.node as usize],
            ..*root
        })
        .collect::<Vec<_>>();
    let lifted = |values: &[RealEvalValue]| {
        restore(values, &definitions, bits, control).is_some_and(|values| accept(&values))
    };
    let found = super::search_raw(&nodes, &roots, sorts, preferred, bits, &lifted, control)?;
    restore(&found, &definitions, bits, control)
}
