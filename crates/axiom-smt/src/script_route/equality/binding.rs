use std::collections::HashSet;
use std::rc::Rc;

use crate::check_control::CheckControl;

use super::erase::{AbstractOperator, Erased, Key};
use super::source::{signature, Operator, Signature, Snapshot, Sort};
use super::{poll, Result};

#[derive(Clone)]
pub(super) struct Binding {
    source: Rc<Snapshot>,
    erased: Erased,
}

impl Binding {
    pub(super) fn erased(&self) -> &Erased {
        &self.erased
    }
    pub(super) fn current(&self, source: &Rc<Snapshot>, owner: &Rc<()>, revision: u64) -> bool {
        Rc::ptr_eq(&self.source, source)
            && Rc::ptr_eq(&source.owner, owner)
            && source.revision == revision
    }
}

pub(super) fn bind(
    source: &Rc<Snapshot>,
    erased: Erased,
    control: &CheckControl,
) -> Result<Binding> {
    poll(control)?;
    if !Rc::ptr_eq(source, &erased.source)
        || source.assertions != erased.assertions
        || source.terms.len() != erased.terms.len()
    {
        return Err("abstraction belongs to a different snapshot".into());
    }
    let mut sorts = vec![Sort::Bool];
    let mut functions = Vec::new();
    for (index, original) in source.terms.iter().enumerate() {
        poll(control)?;
        if original.arguments.iter().any(|&id| id >= index) {
            return Err("invalid original edge".into());
        }
        let arguments = original
            .arguments
            .iter()
            .map(|&id| source.terms[id].sort.clone())
            .collect::<Vec<_>>();
        let abstracted = &erased.terms[index];
        let sort = rebuild_sort(&original.sort, &mut sorts);
        if abstracted.sort != sort || abstracted.arguments != original.arguments {
            return Err("changed abstraction node or sort".into());
        }
        let operator = match &original.operator {
            Operator::Bool(value) if arguments.is_empty() && original.sort == Sort::Bool => {
                AbstractOperator::Bool(*value)
            }
            Operator::Core(name) => {
                let (core, result) = signature(name, &[], &arguments)?;
                if !core || result != original.sort {
                    return Err("invalid Boolean original".into());
                }
                AbstractOperator::Core(name.clone())
            }
            Operator::Bound(id) if arguments.is_empty() => AbstractOperator::Bound(*id),
            Operator::Quantifier(universal, binders)
                if arguments == [Sort::Bool]
                    && original.sort == Sort::Bool
                    && !binders.is_empty() =>
            {
                let mut ids = HashSet::new();
                let mut abstract_binders = Vec::new();
                for (id, sort) in binders {
                    if !ids.insert(*id) {
                        return Err("duplicate original binder".into());
                    }
                    abstract_binders.push((*id, rebuild_sort(sort, &mut sorts)));
                }
                AbstractOperator::Quantifier(*universal, abstract_binders)
            }
            Operator::Declared(_)
            | Operator::Tester(_)
            | Operator::Theory(_, _)
            | Operator::Literal(_) => {
                if let Operator::Declared(id) = &original.operator {
                    let declaration = source
                        .declarations
                        .get(*id)
                        .ok_or("missing original declaration")?;
                    if declaration.arguments != arguments || declaration.result != original.sort {
                        return Err("changed declaration signature".into());
                    }
                }
                if let Operator::Theory(name, indices) = &original.operator {
                    if name == "const-array" {
                        let Sort::Array(_, element) = &original.sort else {
                            return Err("invalid constant array original".into());
                        };
                        if arguments != [*element.clone()] || !indices.is_empty() {
                            return Err("invalid constant array signature".into());
                        }
                    } else {
                        let (core, result) = signature(name, indices, &arguments)?;
                        if core || result != original.sort {
                            return Err("invalid theory original".into());
                        }
                    }
                }
                if let Operator::Tester(id) = &original.operator {
                    let declaration = source
                        .declarations
                        .get(*id)
                        .ok_or("missing tester constructor")?;
                    if !source.constructors.contains(id)
                        || arguments != [declaration.result.clone()]
                        || original.sort != Sort::Bool
                    {
                        return Err("invalid tester original".into());
                    }
                }
                if matches!(original.operator, Operator::Literal(_)) && !arguments.is_empty() {
                    return Err("literal with children".into());
                }
                let key = Key {
                    operator: original.operator.clone(),
                    signature: Signature {
                        arguments,
                        result: original.sort.clone(),
                    },
                };
                let id = match functions.iter().position(|existing| *existing == key) {
                    Some(id) => id,
                    None => {
                        functions.push(key);
                        functions.len() - 1
                    }
                };
                AbstractOperator::Function(id)
            }
            _ => return Err("malformed original node".into()),
        };
        if operator != abstracted.operator {
            return Err("changed abstraction operator".into());
        }
    }
    if functions != erased.functions || sorts != erased.sorts {
        return Err("changed abstraction map".into());
    }
    let mut occurrences = HashSet::new();
    for assertion in &source.assertions {
        poll(control)?;
        if !occurrences.insert(assertion.occurrence)
            || source
                .terms
                .get(assertion.root)
                .is_none_or(|term| term.sort != Sort::Bool)
        {
            return Err("invalid original assertion occurrence".into());
        }
        check_binders(source, assertion.root, control)?;
    }
    Ok(Binding {
        source: source.clone(),
        erased,
    })
}

fn rebuild_sort(sort: &Sort, ordered: &mut Vec<Sort>) -> usize {
    if let Some(id) = ordered.iter().position(|existing| existing == sort) {
        return id;
    }
    ordered.push(sort.clone());
    ordered.len() - 1
}

fn check_binders(source: &Snapshot, root: usize, control: &CheckControl) -> Result<()> {
    enum Visit {
        Enter(usize),
        Restore(usize),
    }
    let mut pending = vec![Visit::Enter(root)];
    let mut environment = Vec::new();
    let mut visited = HashSet::new();
    while let Some(visit) = pending.pop() {
        poll(control)?;
        match visit {
            Visit::Restore(length) => environment.truncate(length),
            Visit::Enter(id) => {
                if !visited.insert((id, environment.clone())) {
                    continue;
                }
                let term = source.terms.get(id).ok_or("missing binder node")?;
                match &term.operator {
                    Operator::Bound(id) if !environment.contains(&(*id, term.sort.clone())) => {
                        return Err("unbound or mistyped original variable".into())
                    }
                    Operator::Quantifier(_, binders) => {
                        let length = environment.len();
                        for (id, sort) in binders {
                            if environment.iter().any(|(bound, _)| bound == id) {
                                return Err("reused original binder".into());
                            }
                            environment.push((*id, sort.clone()));
                        }
                        pending.push(Visit::Restore(length));
                    }
                    _ => {}
                }
                pending.extend(term.arguments.iter().rev().map(|&id| Visit::Enter(id)));
            }
        }
    }
    Ok(())
}
