use super::*;
#[path = "nonlinear_quadratic_chain.rs"]
mod quadratic;
use crate::query::{CheckLimits, Logic, SessionConfig};
use crate::session::{CheckStatus, Session};
use crate::term::{Operator as B, Term};

const GUARD_SYMBOLS: usize = 128;
const GUARD_NODES: usize = 8192;
const GUARD_CONTEXTS: usize = 8;
const CONTEXT_WORK: usize = 100_000;

struct Skeleton {
    session: Session,
    variables: Vec<(usize, Term)>,
}

impl Skeleton {
    fn new(
        nodes: &[RealNode],
        roots: &[RealRoot],
        sorts: &[RealSort],
        control: &CheckControl,
    ) -> Option<Self> {
        let config = SessionConfig {
            logic: Logic::QfUf,
            ..SessionConfig::default()
        };
        let mut session = match control.runtime() {
            Some(runtime) => Session::try_with_runtime(config, runtime),
            None => Session::try_with_config(config),
        }
        .ok()?;
        let mut variables = Vec::new();
        let mut symbols = vec![None; sorts.len()];
        for (id, sort) in sorts.iter().enumerate() {
            control.poll().ok()?;
            if *sort == RealSort::Boolean {
                let declaration = session
                    .declare(format!("g{id}"), &[], session.bool_sort())
                    .ok()?;
                let term = session.apply(declaration, &[]).ok()?;
                symbols[id] = Some(term);
                variables.push((id, term));
            }
        }
        let mut terms: Vec<Option<Term>> = Vec::with_capacity(nodes.len());
        for (id, node) in nodes.iter().enumerate() {
            control.poll().ok()?;
            if node.sort != RealSort::Boolean {
                terms.push(None);
                continue;
            }
            let args = node
                .args
                .iter()
                .map(|&id| {
                    control.poll().ok()?;
                    terms[id as usize]
                })
                .collect::<Option<Vec<_>>>();
            let term = match (node.kind, args) {
                (K::Variable(symbol), _) => symbols[symbol as usize]?,
                (K::BoolLiteral(truth), _) => session.bool_const(truth).ok()?,
                (K::Xor, Some(args)) => {
                    let mut result = session.bool_const(false).ok()?;
                    for arg in args {
                        control.poll().ok()?;
                        result = session.construct(B::Xor, &[result, arg]).ok()?;
                    }
                    result
                }
                (kind, Some(args)) if matches!(kind, K::And | K::Or) => match args.as_slice() {
                    [] => session.bool_const(kind == K::And).ok()?,
                    [only] => *only,
                    _ => session
                        .construct(
                            match kind {
                                K::And => B::And,
                                K::Or => B::Or,
                                _ => B::Xor,
                            },
                            &args,
                        )
                        .ok()?,
                },
                (K::Equal, Some(args)) => {
                    let mut equalities = Vec::new();
                    for pair in args.windows(2) {
                        control.poll().ok()?;
                        equalities.push(session.construct(B::Equal, pair).ok()?);
                    }
                    match equalities.as_slice() {
                        [] => session.bool_const(true).ok()?,
                        [only] => *only,
                        _ => session.construct(B::And, &equalities).ok()?,
                    }
                }
                (K::Implies, Some(args)) => {
                    let (last, premises) = args.split_last()?;
                    let mut result = *last;
                    for &premise in premises.iter().rev() {
                        control.poll().ok()?;
                        result = session.construct(B::Implies, &[premise, result]).ok()?;
                    }
                    result
                }
                (kind, Some(args)) if matches!(kind, K::Not | K::Itte) => session
                    .construct(if kind == K::Not { B::Not } else { B::Ite }, &args)
                    .ok()?,
                (K::Distinct, Some(args)) => {
                    if args.len() == 2 {
                        let equal = session.construct(B::Equal, &args).ok()?;
                        session.construct(B::Not, &[equal]).ok()?
                    } else {
                        session.bool_const(args.len() < 2).ok()?
                    }
                }
                _ => {
                    let declaration = session
                        .declare(format!("a{id}"), &[], session.bool_sort())
                        .ok()?;
                    session.apply(declaration, &[]).ok()?
                }
            };
            terms.push(Some(term));
        }
        for root in roots {
            control.poll().ok()?;
            session.assert(terms[root.node as usize]?, None).ok()?;
        }
        Some(Self { session, variables })
    }

    fn context(&mut self, control: &CheckControl) -> Option<Vec<(usize, bool)>> {
        control.poll().ok()?;
        let limits = CheckLimits {
            timeout: None,
            cancellation: control.cancellation(),
        };
        let prepared = self
            .session
            .prepare_controlled_query_inputs_with_control(
                &[],
                limits,
                control.within_work(CONTEXT_WORK),
            )
            .ok()?;
        if self.session.check_prepared(prepared).ok()? != CheckStatus::Sat {
            return None;
        }
        let handle = self.session.current_model_handle()?;
        self.variables
            .iter()
            .map(|&(id, term)| {
                control.poll().ok()?;
                Some((id, self.session.get_value(handle, term).ok()?.as_bool()?))
            })
            .collect()
    }

    fn advance(&mut self, context: &[(usize, bool)], control: &CheckControl) -> Option<()> {
        let mut different = Vec::new();
        for (&(_, term), &(_, truth)) in self.variables.iter().zip(context) {
            control.poll().ok()?;
            different.push(if truth {
                self.session.construct(B::Not, &[term]).ok()?
            } else {
                term
            });
        }
        let clause = match different.as_slice() {
            [only] => *only,
            _ => self.session.construct(B::Or, &different).ok()?,
        };
        self.session.assert(clause, None).ok()?;
        Some(())
    }
}

fn literal(nodes: &[RealNode], id: u32) -> Option<bool> {
    match nodes[id as usize].kind {
        K::BoolLiteral(truth) => Some(truth),
        _ => None,
    }
}

fn push(nodes: &mut Vec<RealNode>, node: RealNode) -> u32 {
    let id = nodes.len() as u32;
    nodes.push(node);
    id
}

fn truth(nodes: &mut Vec<RealNode>, value: bool) -> u32 {
    push(
        nodes,
        RealNode {
            kind: K::BoolLiteral(value),
            sort: RealSort::Boolean,
            args: Box::new([]),
            constant: None,
        },
    )
}

fn connective(nodes: &mut Vec<RealNode>, kind: K, args: Vec<u32>) -> u32 {
    let decisive = kind == K::Or;
    if args.iter().any(|&id| literal(nodes, id) == Some(decisive)) {
        return truth(nodes, decisive);
    }
    let args: Vec<_> = args
        .into_iter()
        .filter(|&id| literal(nodes, id).is_none())
        .collect();
    match args.as_slice() {
        [] => truth(nodes, !decisive),
        [only] => *only,
        _ => push(
            nodes,
            RealNode {
                kind,
                sort: RealSort::Boolean,
                args: args.into(),
                constant: None,
            },
        ),
    }
}

fn specialize(
    nodes: &[RealNode],
    roots: &[RealRoot],
    sorts: &[RealSort],
    context: &[(usize, bool)],
    bits: usize,
    control: &CheckControl,
) -> Option<(Vec<RealNode>, Vec<RealRoot>, Vec<usize>)> {
    let real: Vec<_> = sorts
        .iter()
        .enumerate()
        .filter_map(|(id, sort)| (*sort == RealSort::Real).then_some(id))
        .collect();
    let mut mapping = vec![0; sorts.len()];
    let mut assigned = Vec::new();
    for &(symbol, value) in context {
        mapping[symbol] = assigned.len();
        assigned.push(RealEvalValue::Boolean(value));
    }
    for (id, &symbol) in real.iter().enumerate() {
        mapping[symbol] = context.len() + id;
    }
    let mut partial = nodes.to_vec();
    for node in &mut partial {
        control.poll().ok()?;
        if let K::Variable(symbol) = node.kind {
            node.kind = K::Variable(mapping[symbol as usize] as u32);
        }
    }
    // Real symbols have no value here, so arithmetic-dependent predicates stay unknown.
    let known = values(
        &partial,
        &[],
        &vec![false; nodes.len()],
        &Default::default(),
        &assigned,
        bits,
    );
    let mut compact = Vec::new();
    let mut translated = Vec::new();
    for (id, node) in nodes.iter().enumerate() {
        control.poll().ok()?;
        let mut node = node.clone();
        let args: Vec<u32> = node
            .args
            .iter()
            .map(|&id| {
                control.poll().ok()?;
                Some(translated[id as usize])
            })
            .collect::<Option<_>>()?;
        let result = if let Some(Value::Truth(value)) = known[id] {
            truth(&mut compact, value)
        } else if node.kind == K::Distinct && args.iter().all(|&id| literal(&compact, id).is_some())
        {
            let distinct = args.len() < 2
                || (args.len() == 2 && literal(&compact, args[0]) != literal(&compact, args[1]));
            truth(&mut compact, distinct)
        } else if node.kind == K::Not && literal(&compact, args[0]).is_some() {
            let value = !literal(&compact, args[0])?;
            truth(&mut compact, value)
        } else if node.kind == K::Itte && literal(&compact, args[0]).is_some() {
            args[if literal(&compact, args[0])? { 1 } else { 2 }]
        } else if matches!(node.kind, K::And | K::Or) {
            connective(&mut compact, node.kind, args)
        } else if node.kind == K::Implies {
            let (last, premises) = args.split_last()?;
            let mut disjuncts = Vec::new();
            for &premise in premises {
                control.poll().ok()?;
                let negated = match literal(&compact, premise) {
                    Some(value) => truth(&mut compact, !value),
                    None => push(
                        &mut compact,
                        RealNode {
                            kind: K::Not,
                            sort: RealSort::Boolean,
                            args: vec![premise].into(),
                            constant: None,
                        },
                    ),
                };
                disjuncts.push(negated);
            }
            disjuncts.push(*last);
            connective(&mut compact, K::Or, disjuncts)
        } else {
            if let K::Variable(symbol) = node.kind {
                node.kind = K::Variable((mapping[symbol as usize] - context.len()) as u32);
            }
            node.args = args.into();
            push(&mut compact, node)
        };
        translated.push(result);
    }
    let roots = roots
        .iter()
        .map(|root| {
            control.poll().ok()?;
            Some(RealRoot {
                node: translated[root.node as usize],
                position: root.position,
            })
        })
        .collect::<Option<_>>()?;
    let (nodes, roots, real) = reachable(compact, roots, real, control)?;
    propagate(nodes, roots, real, control)
}

// Preserve forced arithmetic literals as constraints while exposing their Boolean consequences.
fn propagate(
    mut nodes: Vec<RealNode>,
    roots: Vec<RealRoot>,
    real: Vec<usize>,
    control: &CheckControl,
) -> Option<(Vec<RealNode>, Vec<RealRoot>, Vec<usize>)> {
    let mut known = vec![None; nodes.len()];
    for (id, node) in nodes.iter().enumerate() {
        control.poll().ok()?;
        if let K::BoolLiteral(value) = node.kind {
            known[id] = Some(value);
        }
    }
    let mut pending: Vec<_> = roots
        .iter()
        .map(|root| (root.node as usize, true))
        .collect();
    loop {
        let mut changed = false;
        while let Some((id, value)) = pending.pop() {
            control.poll().ok()?;
            match known[id] {
                Some(previous) if previous != value => return None,
                Some(_) => {}
                None => {
                    known[id] = Some(value);
                    changed = true;
                }
            }
        }
        for (id, node) in nodes.iter().enumerate() {
            control.poll().ok()?;
            if node.kind == K::Not {
                if let Some(value) = known[id] {
                    pending.push((node.args[0] as usize, !value));
                }
                if let Some(value) = known[node.args[0] as usize] {
                    pending.push((id, !value));
                }
            } else if matches!(node.kind, K::And | K::Or) {
                let decisive = node.kind == K::Or;
                let mut missing = Vec::new();
                let mut decided = false;
                for &child in &node.args {
                    control.poll().ok()?;
                    match known[child as usize] {
                        Some(value) if value == decisive => decided = true,
                        None => missing.push(child as usize),
                        _ => {}
                    }
                }
                if decided {
                    pending.push((id, decisive));
                } else if missing.is_empty() {
                    pending.push((id, !decisive));
                }
                if let Some(value) = known[id] {
                    if value != decisive {
                        pending.extend(node.args.iter().map(|&child| (child as usize, value)));
                    } else if !decided && missing.len() == 1 {
                        pending.push((missing[0], value));
                    }
                }
            }
        }
        let newly_known = pending.iter().any(|&(id, value)| known[id] != Some(value));
        if !changed && !newly_known {
            break;
        }
    }
    let position = roots.first()?.position;
    let mut constraints = roots;
    for (id, value) in known.into_iter().enumerate() {
        control.poll().ok()?;
        let Some(value) = value else { continue };
        let node = &nodes[id];
        if node.sort != RealSort::Boolean
            || matches!(node.kind, K::BoolLiteral(_) | K::And | K::Or | K::Not)
        {
            continue;
        }
        let literal = if value {
            id as u32
        } else {
            push(
                &mut nodes,
                RealNode {
                    kind: K::Not,
                    sort: RealSort::Boolean,
                    args: vec![id as u32].into(),
                    constant: None,
                },
            )
        };
        constraints.push(RealRoot {
            node: literal,
            position,
        });
    }
    reachable(nodes, constraints, real, control)
}

fn reachable(
    nodes: Vec<RealNode>,
    roots: Vec<RealRoot>,
    real: Vec<usize>,
    control: &CheckControl,
) -> Option<(Vec<RealNode>, Vec<RealRoot>, Vec<usize>)> {
    let mut live = vec![false; nodes.len()];
    for root in &roots {
        control.poll().ok()?;
        live[root.node as usize] = true;
    }
    for id in (0..nodes.len()).rev() {
        control.poll().ok()?;
        if live[id] {
            for &child in &nodes[id].args {
                control.poll().ok()?;
                live[child as usize] = true;
            }
        }
    }
    let mut symbols = std::collections::BTreeSet::new();
    for (id, node) in nodes.iter().enumerate() {
        control.poll().ok()?;
        if live[id] {
            if let K::Variable(symbol) = node.kind {
                symbols.insert(symbol);
            }
        }
    }
    let mut indices = vec![None; real.len()];
    let mut retained = Vec::new();
    for symbol in symbols {
        control.poll().ok()?;
        indices[symbol as usize] = Some(retained.len() as u32);
        retained.push(real[symbol as usize]);
    }
    let mut translated = vec![None; nodes.len()];
    let mut compact = Vec::new();
    let mut interned = std::collections::HashMap::new();
    for (id, mut node) in nodes.into_iter().enumerate() {
        control.poll().ok()?;
        if !live[id] {
            continue;
        }
        node.args = node
            .args
            .iter()
            .map(|&child| {
                control.poll().ok()?;
                translated[child as usize]
            })
            .collect::<Option<_>>()?;
        if let K::Variable(symbol) = node.kind {
            node.kind = K::Variable(indices[symbol as usize]?);
        }
        let key = (
            node.kind,
            node.sort,
            node.args.clone(),
            node.constant
                .as_ref()
                .map(|q| (q.numerator().clone(), q.denominator().clone())),
        );
        let entry = interned.entry(key).or_insert_with(|| {
            let id = compact.len() as u32;
            compact.push(node);
            id
        });
        translated[id] = Some(*entry);
    }
    let roots = roots
        .into_iter()
        .map(|root| {
            control.poll().ok()?;
            Some(RealRoot {
                node: translated[root.node as usize]?,
                ..root
            })
        })
        .collect::<Option<_>>()?;
    Some((compact, roots, retained))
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
    let boolean = sorts
        .iter()
        .filter(|sort| **sort == RealSort::Boolean)
        .count();
    let numeric = sorts.iter().filter(|sort| **sort == RealSort::Real).count();
    if boolean == 0
        || boolean > GUARD_SYMBOLS
        || numeric == 0
        || numeric > 96
        || boolean + numeric != sorts.len()
        || preferred.len() != sorts.len()
        || nodes.len() > GUARD_NODES
    {
        return None;
    }
    let mut skeleton = Skeleton::new(nodes, roots, sorts, control)?;
    for _ in 0..GUARD_CONTEXTS {
        control.poll().ok()?;
        let context = skeleton.context(control)?;
        let active = control.within_work(CONTEXT_WORK);
        let (nodes, roots, real) = specialize(nodes, roots, sorts, &context, bits, &active)?;
        let restore = |values: &[RealEvalValue]| {
            let mut full = preferred.to_vec();
            for &(id, truth) in &context {
                full[id] = RealEvalValue::Boolean(truth);
            }
            for (&id, value) in real.iter().zip(values) {
                full[id] = value.clone();
            }
            full
        };
        let preferred: Vec<_> = real.iter().map(|&id| preferred[id].clone()).collect();
        if real.is_empty() {
            let point = restore(&[]);
            if accept(&point) {
                active.poll().ok()?;
                control.poll().ok()?;
                return Some(point);
            }
            skeleton.advance(&context, control)?;
            continue;
        }
        let numeric_sorts = vec![RealSort::Real; real.len()];
        let lifted = |values: &[RealEvalValue]| accept(&restore(values));
        if let Some(found) = quadratic::search(
            &nodes,
            &roots,
            real.len(),
            &lifted,
            &active.within_work(50_000),
        ) {
            control.poll().ok()?;
            return Some(restore(&found));
        }
        if real.len() > parameter::PARAMETER_SYMBOLS {
            skeleton.advance(&context, control)?;
            continue;
        }
        let substituted = substitution::search_affine_bounds(
            &nodes,
            &roots,
            &numeric_sorts,
            &preferred,
            bits,
            &lifted,
            &active,
        );
        if let Some(found) = substituted.or_else(|| {
            parameter::search_bounds(
                &nodes,
                &roots,
                &numeric_sorts,
                &preferred,
                bits,
                &lifted,
                &active,
            )
        }) {
            active.poll().ok()?;
            control.poll().ok()?;
            return Some(restore(&found));
        }
        skeleton.advance(&context, control)?;
    }
    None
}
