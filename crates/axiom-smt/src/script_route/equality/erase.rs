use std::collections::HashMap;
use std::rc::Rc;

use crate::check_control::CheckControl;

use super::source::{Assertion, Operator, Signature, Snapshot, Sort};
use super::{poll, Result};

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(super) struct Key {
    pub(super) operator: Operator,
    pub(super) signature: Signature,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum AbstractOperator {
    Bool(bool),
    Core(String),
    Function(usize),
    Bound(usize),
    Quantifier(bool, Vec<(usize, usize)>),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct AbstractTerm {
    pub(super) operator: AbstractOperator,
    pub(super) arguments: Vec<usize>,
    pub(super) sort: usize,
}

#[derive(Clone)]
pub(super) struct Erased {
    pub(super) source: Rc<Snapshot>,
    // Sort zero is Bool; every other sort is uninterpreted.
    pub(super) sorts: Vec<Sort>,
    pub(super) functions: Vec<Key>,
    pub(super) terms: Vec<AbstractTerm>,
    pub(super) assertions: Vec<Assertion>,
}

pub(super) fn erase(source: &Rc<Snapshot>, control: &CheckControl) -> Result<Erased> {
    poll(control)?;
    let mut erased = Erased {
        source: source.clone(),
        sorts: vec![Sort::Bool],
        functions: Vec::new(),
        terms: Vec::new(),
        assertions: source.assertions.clone(),
    };
    let mut sorts = HashMap::from([(Sort::Bool, 0)]);
    let mut functions = HashMap::new();
    for (ordinal, term) in source.terms.iter().enumerate() {
        poll(control)?;
        if term.arguments.iter().any(|&child| child >= ordinal) {
            return Err("source is not topologically ordered".into());
        }
        let sort = sort_id(&term.sort, &mut erased.sorts, &mut sorts);
        let operator = match &term.operator {
            Operator::Bool(value) => AbstractOperator::Bool(*value),
            Operator::Core(name) => AbstractOperator::Core(name.clone()),
            Operator::Bound(id) => AbstractOperator::Bound(*id),
            Operator::Quantifier(universal, binders) => AbstractOperator::Quantifier(
                *universal,
                binders
                    .iter()
                    .map(|(id, sort)| (*id, sort_id(sort, &mut erased.sorts, &mut sorts)))
                    .collect(),
            ),
            Operator::Declared(_)
            | Operator::Tester(_)
            | Operator::Theory(_, _)
            | Operator::Literal(_) => {
                let key = Key {
                    operator: term.operator.clone(),
                    signature: Signature {
                        arguments: term
                            .arguments
                            .iter()
                            .map(|&id| source.terms[id].sort.clone())
                            .collect(),
                        result: term.sort.clone(),
                    },
                };
                let next = erased.functions.len();
                let id = *functions.entry(key.clone()).or_insert_with(|| {
                    erased.functions.push(key);
                    next
                });
                AbstractOperator::Function(id)
            }
        };
        erased.terms.push(AbstractTerm {
            operator,
            arguments: term.arguments.clone(),
            sort,
        });
    }
    Ok(erased)
}

fn sort_id(sort: &Sort, ordered: &mut Vec<Sort>, index: &mut HashMap<Sort, usize>) -> usize {
    let next = ordered.len();
    *index.entry(sort.clone()).or_insert_with(|| {
        ordered.push(sort.clone());
        next
    })
}
