use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::Rc;

use super::{Problem, Queried, CORE_BUDGETS};
use crate::check_control::CheckControl;
use crate::engine::lit::Lit;
use crate::engine::nfa::NfaBudget;
use crate::engine::strings::binding;
use crate::engine::strings::boolean::boolean_terms::linear;
use crate::engine::strings::boolean::{integer, pin, Skeleton};
use crate::engine::strings::length::{IntegerPolicy, LengthCache};
use crate::engine::strings::script::{Declaration, Lowered};
use crate::engine::strings::stab_lazy::{checked_membership_word, MembershipDecision};
use crate::engine::strings::stab_reader::system_of;

const ITEMS: usize = 8192;
const NODES: usize = 1024;
const DEPTH: usize = 128;
const WORK: usize = 131_072;
const GROUP_WORK: usize = 32_768;
const AUTOMATON: NfaBudget = NfaBudget::new(1024, 8192, 131_072);

pub(in crate::engine::strings::boolean) enum LocalConflict {
    Integer(Vec<Vec<Lit>>),
    Membership(pin::CheckedClause),
}

#[derive(Default)]
struct Group {
    memberships: Vec<usize>,
    integers: Vec<usize>,
    size: usize,
}

fn size(form: &super::Form, control: &CheckControl) -> Option<usize> {
    let mut pending = vec![(form, 0)];
    let mut count = 0;
    while let Some((form, depth)) = pending.pop() {
        control.poll().ok()?;
        count += 1;
        if count > NODES || depth > DEPTH {
            return None;
        }
        match form {
            super::Form::Num(value) if value.len() > 64 => return None,
            super::Form::List(parts) => {
                if pending.len().saturating_add(parts.len()) > NODES - count {
                    return None;
                }
                pending.extend(parts.iter().map(|part| (part, depth + 1)));
            }
            _ => {}
        }
    }
    Some(count)
}

fn length_variable(form: &super::Form) -> Option<String> {
    let form = match (form.head(), form.args()) {
        (Some("not"), Some([inner])) => inner,
        _ => form,
    };
    let (Some("=" | "distinct" | "<" | "<=" | ">" | ">="), Some([left, right])) =
        (form.head(), form.args())
    else {
        return None;
    };
    let (left, right) = (linear(left)?, linear(right)?);
    let mut variable = None;
    for (term, coefficient) in left.terms.iter().chain(&right.terms) {
        if coefficient.is_zero() {
            continue;
        }
        let (Some("str.len"), Some([super::Form::Sym(name)])) = (term.head(), term.args()) else {
            return None;
        };
        if variable.as_ref().is_some_and(|previous| previous != name) {
            return None;
        }
        variable = Some(name.clone());
    }
    variable
}

/// Proposes small component conflicts. Every returned clause still enters the
/// ordinary Boolean receipt and its independent final admission.
pub(in crate::engine::strings::boolean) fn local_conflict(
    source: &Lowered,
    skeleton: &Skeleton,
    strings: &[Declaration],
    queried: &[Queried],
    policy: IntegerPolicy,
    issuer: &Rc<()>,
    control: &Rc<CheckControl>,
) -> Option<LocalConflict> {
    if queried.len() > ITEMS {
        return None;
    }
    let local = Rc::new(control.within_work(WORK));
    let components = Components {
        source,
        skeleton,
        strings,
        queried,
        policy,
        issuer,
    };
    let result = components.discover(&local);
    control.propagate_stop(&local).ok()?;
    if local.work_exhausted() || local.poll().is_err() {
        return None;
    }
    result
}

struct Components<'a> {
    source: &'a Lowered,
    skeleton: &'a Skeleton,
    strings: &'a [Declaration],
    queried: &'a [Queried],
    policy: IntegerPolicy,
    issuer: &'a Rc<()>,
}

impl Components<'_> {
    fn discover(&self, control: &Rc<CheckControl>) -> Option<LocalConflict> {
        let Self {
            source: _,
            skeleton: _,
            strings,
            queried,
            policy: _,
            issuer: _,
        } = *self;
        let mut groups: BTreeMap<usize, Group> = BTreeMap::new();
        for (index, item) in queried.iter().enumerate() {
            control.poll().ok()?;
            if item.literals.len() != 1 {
                continue;
            }
            let Some(count) = size(&item.form, control) else {
                continue;
            };
            let variable = if item.integer {
                length_variable(&item.form)
            } else {
                binding::membership_input(&item.form)
                    .ok()
                    .map(|m| m.0.to_owned())
            };
            let Some(variable) =
                variable.and_then(|name| strings.iter().position(|d| d.name == name))
            else {
                continue;
            };
            let group = groups.entry(variable).or_default();
            if item.integer {
                group.integers.push(index);
            } else {
                group.memberships.push(index);
            }
            group.size = group.size.saturating_add(count);
        }
        let mut groups: Vec<_> = groups
            .into_iter()
            .filter(|(_, g)| !g.memberships.is_empty())
            .collect();
        groups.sort_by_key(|(variable, group)| (group.size, *variable));
        for (variable, group) in groups {
            control.poll().ok()?;
            let local = Rc::new(control.within_work(GROUP_WORK));
            let result = self.component(variable, &group, &local);
            control.propagate_stop(&local).ok()?;
            if local.work_exhausted() || local.poll().is_err() {
                continue;
            }
            if result.is_some() {
                return result;
            }
        }
        None
    }

    fn component(
        &self,
        variable: usize,
        group: &Group,
        control: &Rc<CheckControl>,
    ) -> Option<LocalConflict> {
        let Self {
            source,
            skeleton,
            strings,
            queried,
            policy,
            issuer,
        } = *self;
        let membership = Lowered {
            originals: None,
            reglan: None,
            declarations: strings.to_vec(),
            assertions: group
                .memberships
                .iter()
                .map(|&i| queried[i].form.clone())
                .collect(),
        };
        let system = system_of(&membership).ok()?;
        if let Ok(MembershipDecision::Empty(certificate)) =
            checked_membership_word(&system, u32::try_from(variable).ok()?, AUTOMATON, control)
        {
            let literals: Vec<_> = group
                .memberships
                .iter()
                .map(|&i| queried[i].literals[0])
                .collect();
            let context = pin::Context::check(source, skeleton, Rc::clone(issuer), control).ok()?;
            let clause = context
                .bind(&membership, &literals, &[], control)
                .ok()?
                .closure(&certificate, control)
                .ok()?;
            return Some(LocalConflict::Membership(clause));
        }
        if group.integers.is_empty() || control.poll().is_err() {
            return None;
        }
        let cache = RefCell::new(LengthCache::default());
        let last = RefCell::new(None);
        let problem = Problem {
            policy,
            declarations: vec![strings[variable].clone()],
            strings: 1,
            ints: 0,
            control,
            cache: &cache,
            last: &last,
        };
        let items: Vec<_> = group
            .memberships
            .iter()
            .chain(&group.integers)
            .map(|&i| (queried[i].literals.clone(), queried[i].form.clone()))
            .collect();
        let budgets = super::LengthBudgets {
            automaton: AUTOMATON,
            ..CORE_BUDGETS
        };
        if !problem.unsat(items.iter().map(|(_, f)| f.clone()).collect(), &budgets) {
            return None;
        }
        let mut checks = 0;
        let core = problem.core(&items, (0..items.len()).collect(), &mut checks, &budgets);
        let mut literals: Vec<_> = core
            .into_iter()
            .flat_map(|i| items[i].0.iter().copied())
            .collect();
        literals.sort_unstable();
        literals.dedup();
        let cores = vec![literals];
        let clauses: Vec<Vec<Lit>> = cores
            .iter()
            .map(|core| core.iter().map(|&l| !l).collect())
            .collect();
        integer::justified(source, skeleton, &clauses, control)
            .then_some(LocalConflict::Integer(cores))
    }
}

#[cfg(test)]
#[path = "boolean_local_tests.rs"]
mod tests;
