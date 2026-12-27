use super::*;
use crate::certify::bv_eval::BvSort;
use crate::certify::quantified::SampledInstanceClaim;
use crate::term::quantified::{OriginalBinderLocation, OriginalFormulaRef, OriginalKind};

// Follow the one differing operand of two otherwise similar terms.
// Crossed arguments are useful for commutative operations. This only
// proposes a binding, so no commutativity assumption reaches the checker.
fn differing_leaf<'a>(
    mut left: &'a Formula,
    mut right: &'a Formula,
    control: &CheckControl,
) -> Option<(usize, &'a Formula)> {
    loop {
        control.poll().ok()?;
        match (left, right) {
            (
                Formula::Bound { index, sort },
                Formula::Ground {
                    operator: Operator::Apply(_),
                    sort: other,
                    arguments,
                },
            ) if sort == other && arguments.is_empty() => return Some((*index as usize, right)),
            (
                Formula::Ground {
                    operator,
                    arguments: a,
                    ..
                },
                Formula::Ground {
                    operator: other,
                    arguments: b,
                    ..
                },
            ) if operator == other => {
                (left, right) = match (a.as_ref(), b.as_ref()) {
                    ([x], [y]) => (x, y),
                    ([p, x], [q, y]) if p == q => (x, y),
                    ([x, p], [y, q]) if p == q => (x, y),
                    ([p, x], [y, q]) if p == q => (x, y),
                    ([x, p], [q, y]) if p == q => (x, y),
                    _ => return None,
                };
            }
            _ => return None,
        }
    }
}

// Join proposals from separate equalities into a single symbolic tuple.
// Prefer distinct constants for any unconstrained or unused binders.
pub(super) fn aligned(atom: &AtomEntry, control: &CheckControl) -> Option<Vec<Formula>> {
    let n = atom.binders.len();
    if !(2..=16).contains(&n) {
        return None;
    }
    let mut bindings = vec![None; n];
    let mut constants = Vec::new();
    let mut stack = vec![&atom.body];
    while let Some(term) = stack.pop() {
        control.poll().ok()?;
        let Formula::Ground {
            operator,
            arguments,
            sort,
        } = term
        else {
            continue;
        };
        match (operator, arguments.as_ref()) {
            (Operator::Equal, [a, b]) => {
                if let Some((i, value)) =
                    differing_leaf(a, b, control).or_else(|| differing_leaf(b, a, control))
                {
                    bindings
                        .get_mut(n.checked_sub(i + 1)?)?
                        .get_or_insert(value);
                }
            }
            (Operator::Apply(_), []) if constants.len() < 64 => {
                if !constants.contains(&(sort, term)) {
                    constants.push((sort, term));
                }
            }
            _ => {}
        }
        super::super::reserve(&mut stack, arguments.len(), control).ok()?;
        stack.extend(arguments);
    }
    if bindings.iter().flatten().count() * 2 < n {
        return None;
    }
    for (i, sort) in atom.binders.iter().enumerate() {
        if bindings[i].is_none() {
            let (_, value) = constants
                .iter()
                .filter(|(s, _)| *s == sort)
                .min_by_key(|(_, value)| bindings.contains(&Some(*value)))?;
            bindings[i] = Some(*value);
        }
    }
    bindings
        .into_iter()
        .map(|b| b?.copy_with(control).ok())
        .collect()
}

// Try small adjacent values and the signed wrap point on a universal
// implication exposed by Skolemization. The guard only selects tuples.
// Every admitted instance still includes the complete implication.
pub(super) fn guarded(
    snapshot: &mut QuerySnapshot,
    lowering: &mut Lowering,
    start: usize,
    budget: usize,
    control: &CheckControl,
) -> Result<bool, Incomplete> {
    let probe = control.within_work(1 << 19);
    for index in start..lowering.atoms.len() {
        let entry = &lowering.atoms[index];
        let Some(&sort) = entry.binders.first() else {
            continue;
        };
        let Some(width @ 2..=64) = snapshot.bit_vector_width(sort) else {
            continue;
        };
        let count = entry.binders.len();
        if !(2..=12).contains(&count) || !entry.binders.iter().all(|&s| s == sort) {
            continue;
        }
        let Formula::Ground {
            operator: Operator::Implies,
            arguments,
            ..
        } = &entry.body
        else {
            continue;
        };
        let [guard, Formula::Ground {
            operator: Operator::BitVector(_),
            ..
        }] = arguments.as_ref()
        else {
            continue;
        };
        let mut tuples = Vec::new();
        let empty = HashMap::new();
        let witnesses = HashMap::new();
        let sign = 1u64 << (width - 1);
        'grid: for a in [0, 1, sign - 1] {
            let mut pair = Vec::new();
            for n in [a, a + 1] {
                let w = Word::try_from_int(width, Integer::from(n))
                    .map_err(|_| Incomplete::Originals)?;
                pair.push(literal(snapshot, sort, &Value::Word(w))?);
            }
            for mask in 0usize..(1 << count) {
                if probe.poll().is_err() {
                    break 'grid;
                }
                let tuple = (0..count)
                    .map(|i| pair[(mask >> i) & 1].clone())
                    .collect::<Vec<_>>();
                let Ok(closed) = super::super::substitute_with(guard, &tuple, 0, 0, &probe) else {
                    break 'grid;
                };
                if matches!(
                    closed_value(snapshot, &closed, &empty, &witnesses, &probe, 0),
                    Some(Value::Bool(true))
                ) {
                    tuples.push(tuple);
                    if tuples.len() >= 8 {
                        break 'grid;
                    }
                }
            }
        }
        control.poll().map_err(Incomplete::Stopped)?;
        for tuple in tuples {
            lowering.instantiate_with(AtomId(index as u32), &tuple, budget, control)?;
        }
        return Ok(true);
    }
    Ok(false)
}

// Follow definitions in the premise of a guarded universal, in either
// direction. Unresolved slots stay bound, so closed_value skips cycles.
fn defined_tuple(
    snapshot: &mut QuerySnapshot,
    entry: &AtomEntry,
    control: &CheckControl,
) -> Option<Vec<Formula>> {
    let Formula::Ground {
        operator: Operator::Implies,
        arguments,
        ..
    } = &entry.body
    else {
        return None;
    };
    let [guard, _] = arguments.as_ref() else {
        return None;
    };
    let n = entry.binders.len();
    if !(1..=128).contains(&n) {
        return None;
    }
    let mut pending = vec![guard];
    let mut equations = Vec::new();
    while let Some(term) = pending.pop() {
        control.poll().ok()?;
        let Formula::Ground {
            operator,
            arguments,
            ..
        } = term
        else {
            continue;
        };
        match (operator, arguments.as_ref()) {
            (Operator::And, args) => {
                super::super::reserve(&mut pending, args.len(), control).ok()?;
                pending.extend(args);
            }
            (Operator::Equal, [a, b]) => {
                super::super::reserve(&mut equations, 1, control).ok()?;
                equations.push((a, b));
            }
            _ => {}
        }
    }
    if equations.len() < n {
        return None;
    }
    let mut tuple: Vec<_> = entry
        .binders
        .iter()
        .enumerate()
        .map(|(i, &sort)| Formula::Bound {
            index: (n - 1 - i) as u32,
            sort,
        })
        .collect();
    let mut remaining = n;
    let constants = HashMap::new();
    let witnesses = HashMap::new();
    while remaining > 0 {
        let before = remaining;
        for &(a, b) in &equations {
            control.poll().ok()?;
            for (lhs, rhs) in [(a, b), (b, a)] {
                let Formula::Bound { index, sort } = lhs else {
                    continue;
                };
                let i = n.checked_sub(*index as usize + 1)?;
                if !matches!(tuple[i], Formula::Bound { .. }) {
                    continue;
                }
                let term = super::super::substitute_with(rhs, &tuple, 0, 0, control).ok()?;
                if let Some(value) =
                    closed_value(snapshot, &term, &constants, &witnesses, control, 0)
                {
                    tuple[i] = literal(snapshot, *sort, &value).ok()?;
                    remaining -= 1;
                }
            }
        }
        if before == remaining {
            return None;
        }
    }
    Some(tuple)
}

// A successful proposal still has to refute the whole instantiated
// implication, including any additional or contradictory premises.
pub(super) fn defined_refutation(
    snapshot: &QuerySnapshot,
    probe: &CheckControl,
    control: &CheckControl,
    lemma_budget: usize,
    ground_nodes: u64,
) -> Option<QuantifiedRefutation> {
    let mut lowering = Lowering::of_query_controlled(snapshot, probe).ok()?;
    let [entry] = lowering.atoms.as_slice() else {
        return None;
    };
    let mut snapshot = snapshot.clone();
    let tuple = defined_tuple(&mut snapshot, entry, probe)?;
    lowering
        .instantiate_with(AtomId(0), &tuple, lemma_budget, probe)
        .ok()?;
    let steps = lowering
        .certificate_with(&snapshot, ground_nodes, probe)
        .ok()?;
    let mut checker = QuantifiedChecker::new(&snapshot);
    let budget = InstanceBudget {
        nodes: ground_nodes,
    };
    let mut facts = Vec::new();
    for step in steps {
        facts.extend(
            checker
                .step(step, &InstanceBudget::default(), control)
                .ok()?,
        );
    }
    let ground = checker.ground_query(&facts, &budget, control).ok()?;
    checker.ground_bv_refuted(ground, control).ok()?;
    checker.finalize().ok()
}

pub(super) fn refute(
    snapshot: &QuerySnapshot,
    control: &CheckControl,
    ground_nodes: u64,
) -> Option<QuantifiedRefutation> {
    if !matches!(snapshot.config().logic, Logic::Bv | Logic::QfBv) {
        return None;
    }
    let view = snapshot.original_view().ok()?;
    let budget = InstanceBudget {
        nodes: InstanceBudget::DEFAULT_NODES.min(ground_nodes),
    };
    let mut checker = QuantifiedChecker::new(snapshot);
    let mut facts = Vec::new();
    for assertion in view.assertions() {
        control.poll().ok()?;
        let OriginalFormulaRef::Syntax(id) = assertion.root else {
            continue;
        };
        let node = view.node(id).ok()?;
        if node.kind != OriginalKind::Forall || node.binders.is_empty() {
            continue;
        }
        let source = assertion.source?;
        for point in [0, 1, 2] {
            let vector = values(snapshot, node.binders, point, control)?;
            let claim = SampledInstanceClaim {
                assertion_id: assertion.id,
                block: OriginalBinderLocation {
                    root: source,
                    path: Box::new([]),
                },
                vector: vector.into_boxed_slice(),
            };
            let fact = checker
                .admit_sampled_instance(claim, &budget, control)
                .ok()?;
            facts.try_reserve(1).ok()?;
            facts.push(fact);
        }
    }
    if facts.is_empty() {
        return None;
    }
    let query = checker.ground_query(&facts, &budget, control).ok()?;
    checker.ground_bv_refuted(query, control).ok()?;
    let proof = checker.finalize().ok()?;
    control.poll().ok()?;
    (proof.has_bv_receipt() && proof.refutes(snapshot)).then_some(proof)
}

fn values(
    snapshot: &QuerySnapshot,
    binders: &[Sort],
    point: u8,
    control: &CheckControl,
) -> Option<Vec<Value>> {
    let mut values = Vec::new();
    values.try_reserve(binders.len()).ok()?;
    for &sort in binders {
        control.poll().ok()?;
        values.push(match evaluator::sort(snapshot, sort).ok()? {
            BvSort::Boolean => Value::Bool(point != 0),
            BvSort::BitVec { width } => {
                let integer = if point == 2 {
                    (Integer::from(1) << width) - 1
                } else {
                    Integer::from(point)
                };
                Value::Word(Word::try_from_int(width, integer).ok()?)
            }
        });
    }
    Some(values)
}
