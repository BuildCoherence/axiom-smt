use std::sync::{Arc, RwLock};

use crate::check_control::{CheckControl, ProducerFailure};
use crate::engine::encode::{solve, EngineAnswer, EngineStats};
use crate::engine::hash::{FxHashMap, FxHashSet};
use crate::engine::ir::IrArena;
use crate::query::{
    Assumption, CaptureInputs, CheckLimits, LiveSignature, QuerySnapshot, SessionConfig,
};
use crate::term::{Context, Operator, Term};

use super::reduce::{ArrayInstance, ArrayReduction};
use super::{poll, AdmittedShape, ArrayRefusal};

fn class(parents: &mut FxHashMap<Term, Term>, term: Term) -> Term {
    let mut root = term;
    while parents[&root] != root {
        root = parents[&root];
    }
    let mut current = term;
    while current != root {
        current = std::mem::replace(parents.get_mut(&current).expect("array member"), root);
    }
    root
}

fn aliases(
    context: &Context,
    shape: &AdmittedShape,
    control: &CheckControl,
) -> Result<FxHashMap<Term, Term>, ArrayRefusal> {
    let mut parents = FxHashMap::default();
    for array in &shape.arrays {
        for &term in &array.terms {
            poll(control)?;
            parents.insert(term, term);
        }
    }
    let mut pending = shape.roots.clone();
    let mut seen = FxHashSet::default();
    while let Some(term) = pending.pop() {
        poll(control)?;
        if !seen.insert(term) {
            continue;
        }
        let view = context.term(term)?;
        if view.operator == Operator::And {
            pending.extend(view.arguments());
        } else if view.operator == Operator::Equal && parents.contains_key(&view.argument(0)) {
            let first = view.argument(0);
            for other in view.arguments().skip(1) {
                poll(control)?;
                let a = class(&mut parents, first);
                let b = class(&mut parents, other);
                if a.identity_key() < b.identity_key() {
                    parents.insert(b, a);
                } else {
                    parents.insert(a, b);
                }
            }
        }
    }
    Ok(parents)
}

pub(super) fn refine(
    context: &Context,
    shape: &AdmittedShape,
    full: ArrayReduction,
    control: &CheckControl,
) -> Result<ArrayReduction, ArrayRefusal> {
    if shape.arrays.iter().any(|array| !array.selects.is_empty())
        || !full
            .lemmas
            .iter()
            .any(|lemma| matches!(lemma.instance, ArrayInstance::OtherIndex { .. }))
    {
        return Ok(full);
    }
    for &root in &shape.roots {
        poll(control)?;
        if context.term_sort(root)? != context.bool_sort() {
            return Ok(full);
        }
    }
    let mut parents = aliases(context, shape, control)?;
    let mut members = FxHashMap::<Term, Vec<Term>>::default();
    let mut stores = FxHashMap::default();
    let mut pending = Vec::new();
    for array in &shape.arrays {
        for &term in &array.terms {
            poll(control)?;
            members
                .entry(class(&mut parents, term))
                .or_default()
                .push(term);
        }
        for &store in &array.stores {
            poll(control)?;
            stores.insert(store.term, store);
        }
    }
    let mut witnesses = FxHashSet::default();
    for witness in &full.witnesses {
        poll(control)?;
        if class(&mut parents, witness.pair.left) != class(&mut parents, witness.pair.right) {
            witnesses.insert(witness.term);
            pending.push((witness.pair.left, witness.term));
            pending.push((witness.pair.right, witness.term));
        }
    }
    let mut seen = FxHashSet::default();
    let mut needed = FxHashSet::default();
    while let Some((term, index)) = pending.pop() {
        poll(control)?;
        let root = class(&mut parents, term);
        if !seen.insert((root, index)) {
            continue;
        }
        for &member in &members[&root] {
            poll(control)?;
            if let Some(store) = stores.get(&member) {
                if index != store.index {
                    needed.insert((store.term, index));
                    pending.push((store.array, index));
                }
            } else {
                let view = context.term(member)?;
                if view.operator == Operator::Ite {
                    pending.push((view.argument(1), index));
                    pending.push((view.argument(2), index));
                }
            }
        }
    }
    let mut selected = Vec::new();
    for lemma in &full.lemmas {
        poll(control)?;
        let include = match lemma.instance {
            ArrayInstance::SameIndex { .. } => true,
            ArrayInstance::Extensionality { witness, .. } => witnesses.contains(&witness),
            ArrayInstance::OtherIndex { store, index, .. } => needed.contains(&(store.term, index)),
        };
        if include {
            selected.push(*lemma);
        }
    }
    if selected.len() == full.lemmas.len() {
        return Ok(full);
    }
    let mut assumptions = Vec::new();
    for term in shape
        .roots
        .iter()
        .copied()
        .chain(selected.iter().map(|lemma| lemma.term))
    {
        poll(control)?;
        let view = context.term(term)?;
        let negated = view.operator == Operator::Not;
        assumptions.push(Assumption {
            term,
            atom: if negated { view.argument(0) } else { term },
            negated,
        });
    }
    let Ok(arena) = IrArena::try_new(context.bool_sort()) else {
        return Ok(full);
    };
    let snapshot = QuerySnapshot::capture_controlled(
        context,
        CaptureInputs {
            scope: None,
            assertion_depths: Vec::new(),
            generation: 0,
            assertions: Vec::new(),
            assumption_sources: vec![None; assumptions.len()],
            assumptions,
            config: SessionConfig::default(),
            limits: CheckLimits::default(),
            signature: LiveSignature::default(),
        },
        control,
        Arc::new(RwLock::new(arena)),
    );
    let snapshot = match snapshot {
        Ok(snapshot) => snapshot,
        Err(ProducerFailure::Stopped(reason)) => return Err(ArrayRefusal::Stopped(reason)),
        Err(ProducerFailure::Invalid(_)) => return Ok(full),
    };
    // This probe only chooses schemas; the caller independently re-solves and certifies them.
    match solve(&snapshot, control, &mut EngineStats::default()) {
        EngineAnswer::Unsat(_) => Ok(ArrayReduction {
            instances: selected.len() as u64,
            lemmas: selected,
            witnesses: full
                .witnesses
                .into_iter()
                .filter(|witness| witnesses.contains(&witness.term))
                .collect(),
        }),
        EngineAnswer::Stopped(reason) => Err(ArrayRefusal::Stopped(reason)),
        _ => Ok(full),
    }
}
