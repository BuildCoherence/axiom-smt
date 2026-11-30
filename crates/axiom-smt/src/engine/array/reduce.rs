use crate::check_control::CheckControl;
use crate::engine::hash::{FxHashMap, FxHashSet};
use crate::term::{Context, Declaration, Operator, Sort, Term};

use super::{
    checked_total, poll, AdmittedShape, ArrayBound, ArrayBudget, ArrayOperation, ArrayPair,
    ArrayRefusal, ArrayShape, StoreApplication,
};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum LemmaClass {
    Extensionality,
    SameIndex,
    OtherIndex,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum ArrayInstance {
    Extensionality {
        array: Sort,
        pair: ArrayPair,
        witness: Term,
    },
    SameIndex {
        array: Sort,
        store: StoreApplication,
    },
    OtherIndex {
        array: Sort,
        store: StoreApplication,
        index: Term,
    },
}

impl ArrayInstance {
    pub(crate) fn class(self) -> LemmaClass {
        match self {
            Self::Extensionality { .. } => LemmaClass::Extensionality,
            Self::SameIndex { .. } => LemmaClass::SameIndex,
            Self::OtherIndex { .. } => LemmaClass::OtherIndex,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct ArrayLemma {
    pub(crate) term: Term,
    pub(crate) instance: ArrayInstance,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct ArrayWitness {
    pub(crate) array: Sort,
    pub(crate) pair: ArrayPair,
    pub(crate) declaration: Declaration,
    pub(crate) term: Term,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct ArrayReduction {
    /// Every required instance is retained, including repeated terms.
    pub(crate) lemmas: Vec<ArrayLemma>,
    pub(crate) witnesses: Vec<ArrayWitness>,
    pub(crate) instances: u64,
}

/// Extensionality witnesses a caller keeps across reductions in one context, one per compared
/// pair. The context is append-only and hash-conses terms, so a pair reduced again gets its
/// earlier witness and every instance over it is an existing term: repeating a reduction adds no
/// term and no declaration. Keys carry the context generation and the term incarnation, so a
/// cached witness is a live declaration of the keys' context; admission accepts one role per array
/// sort and no other function over it, so a pair's index sort is the same in every reduction. A
/// cached witness stays fresh for a later check only while that check's originals do not mention
/// it, so lemmas and witnesses never enter later originals; the instance matcher refuses a witness
/// found there.
#[derive(Clone, Debug, Default)]
pub(crate) struct WitnessCache {
    witnesses: FxHashMap<(Term, Term), (Declaration, Term)>,
}

/// Emits eager array instances without revisiting the admitted input DAG, with witnesses fresh
/// to this call.
pub(crate) fn reduce(
    context: &mut Context,
    shape: &AdmittedShape,
    budget: &ArrayBudget,
    control: &CheckControl,
) -> Result<ArrayReduction, ArrayRefusal> {
    reduce_eager_with(
        context,
        shape,
        &mut WitnessCache::default(),
        budget,
        control,
    )
}

/// Emits read-reachable instances using cached extensionality witnesses.
pub(crate) fn reduce_with(
    context: &mut Context,
    shape: &AdmittedShape,
    cache: &mut WitnessCache,
    budget: &ArrayBudget,
    control: &CheckControl,
) -> Result<ArrayReduction, ArrayRefusal> {
    let reduction = reduce_impl(context, shape, cache, budget, control, true)?;
    super::refine::refine(context, shape, reduction, control)
}

pub(super) fn reduce_eager_with(
    context: &mut Context,
    shape: &AdmittedShape,
    cache: &mut WitnessCache,
    budget: &ArrayBudget,
    control: &CheckControl,
) -> Result<ArrayReduction, ArrayRefusal> {
    reduce_impl(context, shape, cache, budget, control, false)
}

fn reduce_impl(
    context: &mut Context,
    shape: &AdmittedShape,
    cache: &mut WitnessCache,
    budget: &ArrayBudget,
    control: &CheckControl,
    prune: bool,
) -> Result<ArrayReduction, ArrayRefusal> {
    poll(control)?;
    checked_total(
        Some(shape.instances),
        budget.lemmas,
        ArrayBound::Lemmas,
        ArrayOperation::InstanceCount,
    )?;
    checked_total(
        Some(shape.nodes),
        budget.nodes,
        ArrayBound::Nodes,
        ArrayOperation::Admission,
    )?;
    let mut indices = Vec::new();
    for set in &shape.indices {
        poll(control)?;
        let mut terms = Vec::new();
        for &term in &set.terms {
            poll(control)?;
            terms.push(term);
        }
        indices.push((set.sort, terms));
    }
    let mut reduction = ArrayReduction {
        lemmas: Vec::new(),
        witnesses: Vec::new(),
        instances: shape.instances,
    };
    // A stopped construction returns no reduction; declarations already made remain in context
    // and in the cache, which hands them to the next reduction.
    for array in &shape.arrays {
        poll(control)?;
        for &pair in &array.pairs {
            poll(control)?;
            let key = (pair.left, pair.right);
            let (declaration, term) = match cache.witnesses.get(&key) {
                Some(&witness) => witness,
                None => {
                    let name = format!("__array_w{}", cache.witnesses.len());
                    let declaration = context.declare(name, &[], array.roles.index)?;
                    let term = context.apply(declaration, &[])?;
                    cache.witnesses.insert(key, (declaration, term));
                    (declaration, term)
                }
            };
            let terms = &mut indices
                .iter_mut()
                .find(|(sort, _)| *sort == array.roles.index)
                .expect("admitted array index sort")
                .1;
            terms.push(term);
            reduction.witnesses.push(ArrayWitness {
                array: array.roles.array,
                pair,
                declaration,
                term,
            });
        }
    }
    for array in &shape.arrays {
        poll(control)?;
        for &witness in reduction
            .witnesses
            .iter()
            .filter(|witness| witness.array == array.roles.array)
        {
            poll(control)?;
            let pair = witness.pair;
            let left = context.apply(array.roles.select, &[pair.left, witness.term])?;
            let right = context.apply(array.roles.select, &[pair.right, witness.term])?;
            let reads_equal = context.equal(left, right)?;
            let reads_differ = context.not(reads_equal)?;
            let arrays_equal = context.equal(pair.left, pair.right)?;
            let term = context.or(&[arrays_equal, reads_differ])?;
            reduction.lemmas.push(ArrayLemma {
                term,
                instance: ArrayInstance::Extensionality {
                    array: array.roles.array,
                    pair,
                    witness: witness.term,
                },
            });
        }
        let terms = &indices
            .iter()
            .find(|(sort, _)| *sort == array.roles.index)
            .expect("admitted array index sort")
            .1;
        let needed = if prune {
            Some(read_closure(context, array, terms, control)?)
        } else {
            None
        };
        for &index in terms {
            poll(control)?;
            for &store in &array.stores {
                poll(control)?;
                if needed
                    .as_ref()
                    .is_some_and(|needed| !needed.contains(&(store.term, index)))
                {
                    continue;
                }
                let stored = context.apply(array.roles.select, &[store.term, index])?;
                let (term, instance) = if index == store.index {
                    (
                        context.equal(stored, store.element)?,
                        ArrayInstance::SameIndex {
                            array: array.roles.array,
                            store,
                        },
                    )
                } else {
                    let original = context.apply(array.roles.select, &[store.array, index])?;
                    let reads_equal = context.equal(stored, original)?;
                    let indices_equal = context.equal(store.index, index)?;
                    (
                        context.or(&[indices_equal, reads_equal])?,
                        ArrayInstance::OtherIndex {
                            array: array.roles.array,
                            store,
                            index,
                        },
                    )
                };
                reduction.lemmas.push(ArrayLemma { term, instance });
            }
        }
    }
    poll(control)?;
    if prune {
        reduction.instances = reduction.lemmas.len() as u64;
        assert!(reduction.instances <= shape.instances);
    } else {
        assert_eq!(reduction.lemmas.len() as u64, shape.instances);
    }
    Ok(reduction)
}

fn read_closure(
    context: &Context,
    array: &ArrayShape,
    indices: &[Term],
    control: &CheckControl,
) -> Result<FxHashSet<(Term, Term)>, ArrayRefusal> {
    if array.stores.is_empty() {
        return Ok(FxHashSet::default());
    }
    let mut stores = FxHashMap::default();
    let mut pending = Vec::new();
    for &store in &array.stores {
        poll(control)?;
        stores.insert(store.term, store);
        pending.push((store.term, store.index));
    }
    let mut parents = FxHashMap::<Term, Vec<Term>>::default();
    for &term in &array.terms {
        poll(control)?;
        let view = context.term(term)?;
        if view.operator == Operator::Ite {
            for branch in [view.argument(1), view.argument(2)] {
                parents.entry(branch).or_default().push(term);
            }
        }
    }
    let mut expandable = FxHashSet::default();
    let mut ancestors = array
        .stores
        .iter()
        .map(|store| store.term)
        .collect::<Vec<_>>();
    while let Some(term) = ancestors.pop() {
        poll(control)?;
        if expandable.insert(term) {
            ancestors.extend(parents.get(&term).into_iter().flatten().copied());
        }
    }
    for read in &array.selects {
        poll(control)?;
        if expandable.contains(&read.array) {
            pending.push((read.array, read.index));
        }
    }
    // Equal arrays must agree at every lifted cell, including other pairs' witnesses.
    let mut compared = FxHashSet::default();
    for pair in &array.pairs {
        poll(control)?;
        compared.insert(pair.left);
        compared.insert(pair.right);
    }
    for &term in &array.terms {
        poll(control)?;
        if compared.contains(&term) && expandable.contains(&term) {
            for &index in indices {
                poll(control)?;
                pending.push((term, index));
            }
        }
    }
    let mut needed = FxHashSet::default();
    while let Some((term, index)) = pending.pop() {
        poll(control)?;
        if !needed.insert((term, index)) {
            continue;
        }
        if let Some(store) = stores.get(&term) {
            if index != store.index && expandable.contains(&store.array) {
                pending.push((store.array, index));
            }
        } else {
            let view = context.term(term)?;
            if view.operator == Operator::Ite {
                for branch in [view.argument(1), view.argument(2)] {
                    if expandable.contains(&branch) {
                        pending.push((branch, index));
                    }
                }
            }
        }
    }
    Ok(needed)
}

#[cfg(test)]
#[path = "reduce_pruned_tests.rs"]
mod pruned_tests;
