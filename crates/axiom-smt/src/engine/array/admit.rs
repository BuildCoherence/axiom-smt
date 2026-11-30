use std::collections::{BTreeMap, BTreeSet};

use crate::check_control::CheckControl;
use crate::term::{Context, Declaration, Operator, Term};

use super::signature::{Role, Signature};
use super::{
    checked_total, poll, AdmittedShape, ArrayBound, ArrayBudget, ArrayOperation, ArrayPair,
    ArrayRefusal, ArrayRoles, ArrayShape, IndexSet, SelectApplication, StoreApplication, TermKey,
};

struct CollectedArray {
    roles: ArrayRoles,
    terms: BTreeMap<TermKey, Term>,
    selects: BTreeMap<TermKey, SelectApplication>,
    stores: BTreeMap<TermKey, StoreApplication>,
    pairs: BTreeMap<(TermKey, TermKey), ArrayPair>,
}

impl CollectedArray {
    fn new(roles: ArrayRoles) -> Self {
        Self {
            roles,
            terms: BTreeMap::new(),
            selects: BTreeMap::new(),
            stores: BTreeMap::new(),
            pairs: BTreeMap::new(),
        }
    }

    fn finish(self) -> ArrayShape {
        ArrayShape {
            roles: self.roles,
            terms: self.terms.into_values().collect(),
            selects: self.selects.into_values().collect(),
            stores: self.stores.into_values().collect(),
            pairs: self.pairs.into_values().collect(),
        }
    }
}

/// Collects the current assertion and assumption DAGs against the Session's live declarations.
pub(crate) fn admit_live(
    context: &Context,
    assertions: &[Term],
    assumptions: &[Term],
    table: &[ArrayRoles],
    live_declarations: &[Declaration],
    budget: &ArrayBudget,
    control: &CheckControl,
) -> Result<AdmittedShape, ArrayRefusal> {
    poll(control)?;
    let signature = Signature::validate(context, table, Some(live_declarations), control)?;
    collect(context, assertions, assumptions, signature, budget, control)
}

/// Collects the assertion and temporary-assumption DAGs without changing the context.
pub(crate) fn admit(
    context: &Context,
    assertions: &[Term],
    assumptions: &[Term],
    table: &[ArrayRoles],
    budget: &ArrayBudget,
    control: &CheckControl,
) -> Result<AdmittedShape, ArrayRefusal> {
    poll(control)?;
    let signature = Signature::validate(context, table, None, control)?;
    collect(context, assertions, assumptions, signature, budget, control)
}

fn collect(
    context: &Context,
    assertions: &[Term],
    assumptions: &[Term],
    signature: Signature,
    budget: &ArrayBudget,
    control: &CheckControl,
) -> Result<AdmittedShape, ArrayRefusal> {
    let mut arrays = BTreeMap::new();
    let mut indices = BTreeMap::new();
    for (&key, &roles) in &signature.arrays {
        poll(control)?;
        arrays.insert(key, CollectedArray::new(roles));
        indices
            .entry(roles.index.identity_key())
            .or_insert((roles.index, BTreeMap::new()));
    }
    let mut pending = Vec::new();
    let mut seen = BTreeSet::new();
    for &root in assertions.iter().chain(assumptions) {
        poll(control)?;
        if seen.insert(root.identity_key()) {
            pending.push(root);
        }
    }
    let mut roots = pending.clone();
    roots.sort_by_key(|term| term.identity_key());
    let mut nodes = 0u64;
    let mut pairs = 0u64;
    while let Some(term) = pending.pop() {
        poll(control)?;
        nodes = checked_total(
            nodes.checked_add(1),
            budget.nodes,
            ArrayBound::Nodes,
            ArrayOperation::Admission,
        )?;
        let view = context.term(term)?;
        if let Some(array) = arrays.get_mut(&view.sort.identity_key()) {
            array.terms.insert(term.identity_key(), term);
        }
        match view.operator {
            Operator::Apply(symbol) => {
                if let Some(&(sort, role)) = signature.symbols.get(&symbol.identity_key()) {
                    let array = arrays.get_mut(&sort).expect("validated array role");
                    let source = view.argument(0);
                    let index = view.argument(1);
                    indices
                        .get_mut(&array.roles.index.identity_key())
                        .expect("registered index sort")
                        .1
                        .insert(index.identity_key(), index);
                    match role {
                        Role::Select => {
                            array.selects.insert(
                                term.identity_key(),
                                SelectApplication {
                                    term,
                                    array: source,
                                    index,
                                },
                            );
                        }
                        Role::Store => {
                            array.stores.insert(
                                term.identity_key(),
                                StoreApplication {
                                    term,
                                    array: source,
                                    index,
                                    element: view.argument(2),
                                },
                            );
                        }
                    }
                }
            }
            Operator::Equal | Operator::Distinct => {
                let first = view.argument(0);
                if let Some(array) = arrays.get_mut(&context.term_sort(first)?.identity_key()) {
                    let arguments: Vec<_> = view.arguments().collect();
                    for (position, &left) in arguments.iter().enumerate() {
                        poll(control)?;
                        for &right in &arguments[position + 1..] {
                            poll(control)?;
                            let (left, right) = if left.identity_key() <= right.identity_key() {
                                (left, right)
                            } else {
                                (right, left)
                            };
                            let key = (left.identity_key(), right.identity_key());
                            if let std::collections::btree_map::Entry::Vacant(entry) =
                                array.pairs.entry(key)
                            {
                                pairs = checked_total(
                                    pairs.checked_add(1),
                                    budget.lemmas,
                                    ArrayBound::Lemmas,
                                    ArrayOperation::InstanceCount,
                                )?;
                                entry.insert(ArrayPair { left, right });
                            }
                        }
                    }
                }
            }
            _ => {}
        }
        for child in view.arguments() {
            poll(control)?;
            if seen.insert(child.identity_key()) {
                pending.push(child);
            }
        }
    }
    let mut shape = AdmittedShape {
        roots,
        arrays: Vec::new(),
        indices: Vec::new(),
        instances: 0,
        nodes,
    };
    for array in arrays.into_values() {
        poll(control)?;
        if !array.terms.is_empty() {
            shape.arrays.push(array.finish());
        }
    }
    for (sort, terms) in indices.into_values() {
        poll(control)?;
        let mut witnesses = 0u64;
        let mut used = false;
        for array in &shape.arrays {
            poll(control)?;
            if array.roles.index == sort {
                used = true;
                witnesses = checked_total(
                    witnesses.checked_add(array.pairs.len() as u64),
                    budget.lemmas,
                    ArrayBound::Lemmas,
                    ArrayOperation::InstanceCount,
                )?;
            }
        }
        if used {
            shape.indices.push(IndexSet {
                sort,
                terms: terms.into_values().collect(),
                witnesses,
            });
        }
    }
    shape.instances = instance_count(&shape, budget, control)?;
    Ok(shape)
}

/// Before merging: sum over index sorts of S * (I + P) + P,
/// where S counts stores, I distinct input indices, and P compared pairs (fresh witnesses).
/// Each store emits one same-index instance and skips its own input index term.
fn instance_count(
    shape: &AdmittedShape,
    budget: &ArrayBudget,
    control: &CheckControl,
) -> Result<u64, ArrayRefusal> {
    let mut total = 0u64;
    for indices in &shape.indices {
        poll(control)?;
        let mut stores = 0u64;
        for array in &shape.arrays {
            poll(control)?;
            if array.roles.index == indices.sort {
                stores = checked_total(
                    stores.checked_add(array.stores.len() as u64),
                    u64::MAX,
                    ArrayBound::Lemmas,
                    ArrayOperation::InstanceCount,
                )?;
            }
        }
        total = checked_total(
            count_group(total, stores, indices.terms.len() as u64, indices.witnesses),
            budget.lemmas,
            ArrayBound::Lemmas,
            ArrayOperation::InstanceCount,
        )?;
    }
    Ok(total)
}

pub(super) fn count_group(total: u64, stores: u64, indices: u64, pairs: u64) -> Option<u64> {
    indices
        .checked_add(pairs)?
        .checked_mul(stores)?
        .checked_add(pairs)?
        .checked_add(total)
}
