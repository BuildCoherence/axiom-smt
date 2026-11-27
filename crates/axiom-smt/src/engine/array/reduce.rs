use crate::check_control::CheckControl;
use crate::engine::hash::FxHashMap;
use crate::term::{Context, Declaration, Sort, Term};

use super::{
    checked_total, poll, AdmittedShape, ArrayBound, ArrayBudget, ArrayOperation, ArrayPair,
    ArrayRefusal, StoreApplication,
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
    reduce_with(
        context,
        shape,
        &mut WitnessCache::default(),
        budget,
        control,
    )
}

/// Emits eager array instances, taking each pair's witness from the cache when an earlier
/// reduction made one.
pub(crate) fn reduce_with(
    context: &mut Context,
    shape: &AdmittedShape,
    cache: &mut WitnessCache,
    budget: &ArrayBudget,
    control: &CheckControl,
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
        for &store in &array.stores {
            poll(control)?;
            let read = context.apply(array.roles.select, &[store.term, store.index])?;
            let term = context.equal(read, store.element)?;
            reduction.lemmas.push(ArrayLemma {
                term,
                instance: ArrayInstance::SameIndex {
                    array: array.roles.array,
                    store,
                },
            });
            for &index in terms {
                poll(control)?;
                if index == store.index {
                    continue;
                }
                let stored = context.apply(array.roles.select, &[store.term, index])?;
                let original = context.apply(array.roles.select, &[store.array, index])?;
                let reads_equal = context.equal(stored, original)?;
                let indices_equal = context.equal(store.index, index)?;
                let term = context.or(&[indices_equal, reads_equal])?;
                reduction.lemmas.push(ArrayLemma {
                    term,
                    instance: ArrayInstance::OtherIndex {
                        array: array.roles.array,
                        store,
                        index,
                    },
                });
            }
        }
    }
    poll(control)?;
    assert_eq!(reduction.lemmas.len() as u64, shape.instances);
    Ok(reduction)
}
