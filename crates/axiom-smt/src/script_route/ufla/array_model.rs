//! Try a shared base table for nested array updates. An unconstrained
//! write index can often use a row outside every observed location.
//! Only the original commands, including all writes, can admit a model.

pub(super) mod propagate;
pub(super) mod updates;

use std::collections::HashSet;
use std::rc::Rc;

use super::model::{Model, Value};
use super::refine::{self, Outcome};
use super::term::{atom, list, reserved, Arena, Id, Node, Script, Sort};
use super::{head_control, judge, model, CheckControl, SExpr, UnsatEvidenceLevel};

// For an assignment of a complete table, a fresh write index lets
// the trial choose the observed rows independently. Reconstruct the
// assigned value by evaluating the original right hand side. This is
// only a proposal: the driver must still check all original commands.
struct Assignment<'a> {
    target: &'a str,
    value: &'a SExpr,
    declarations: Vec<&'a SExpr>,
}

impl<'a> Assignment<'a> {
    fn find(commands: &[&'a SExpr], script: &Script, control: &CheckControl) -> Option<Self> {
        let tables: HashSet<_> = script
            .constants
            .iter()
            .filter(|(_, sort)| sort.element().is_some_and(Sort::is_array))
            .map(|(name, _)| name.as_str())
            .collect();
        let mut declarations = Vec::new();
        let mut pending = Vec::new();
        for &cmd in commands {
            match list(cmd)? {
                [head, body] if reserved(head) == Some("assert") => pending.push(body),
                [head, ..] if matches!(reserved(head), Some("declare-const" | "declare-fun")) => {
                    declarations.push(cmd)
                }
                _ => return None,
            }
        }
        let mut assignment = None;
        while let Some(term) = pending.pop() {
            control.poll().ok()?;
            match list(term) {
                Some([head, args @ ..]) if atom(head) == Some("and") => pending.extend(args),
                Some([head, left, right]) if atom(head) == Some("=") => {
                    for (key, value) in [(left, right), (right, left)] {
                        if let Some(target) = atom(key).filter(|k| tables.contains(k)) {
                            if list(value).is_none()
                                || assignment.replace((target, value)).is_some()
                            {
                                return None;
                            }
                        }
                    }
                }
                _ => (),
            }
        }
        let (target, value) = assignment?;
        Some(Self {
            target,
            value,
            declarations,
        })
    }

    fn reconstruct(self, script: &Script, model: &mut Model) -> Option<()> {
        let printed = model::print(script, model).ok()?;
        let mut values = judge::evaluate(
            &self.declarations,
            &printed,
            std::slice::from_ref(self.value),
        )
        .ok()?;
        let value @ Value::Array(_) = values.pop()? else {
            return None;
        };
        *model.constants.get_mut(self.target)? = value;
        Some(())
    }
}

// A constant row is a fixed point of any sequence of copies within
// that row. Writes of unrelated data have no such simple candidate.
fn copies(arena: &Arena, table: Id, index: Id, mut row: Id, control: &CheckControl) -> Option<()> {
    let mut source = None;
    loop {
        control.poll().ok()?;
        let Node::App(head, args) = arena.node(row) else {
            return None;
        };
        match (head.as_str(), args.as_slice()) {
            ("select", [t, i]) if *t == table && *i == index && source == Some(row) => {
                return Some(())
            }
            ("store", [previous, _, value]) => {
                let Node::App(read, keys) = arena.node(*value) else {
                    return None;
                };
                let [base, _] = keys.as_slice() else {
                    return None;
                };
                if read != "select" || source.is_some_and(|other| other != *base) {
                    return None;
                }
                source = Some(*base);
                row = *previous;
            }
            _ => return None,
        }
    }
}

struct Trial<'a> {
    script: Script,
    free: Vec<&'a str>,
    assignment: Option<Assignment<'a>>,
}

fn trial<'a>(
    script: &'a Script,
    commands: &[&'a SExpr],
    control: &CheckControl,
) -> Option<Trial<'a>> {
    let arena = &script.arena;
    let mut live = vec![false; arena.len()];
    let mut writers = Vec::new();
    let mut reconstruct = false;
    let mut pending = script.roots.clone();
    while let Some(id) = pending.pop() {
        control.poll().ok()?;
        if std::mem::replace(&mut live[id as usize], true) {
            continue;
        }
        if let Node::App(head, args) = arena.node(id) {
            if head == "store" && arena.sort(id).element().is_some_and(Sort::is_array) {
                let [base, key, row] = args.as_slice() else {
                    return None;
                };
                let Node::Var(name) = arena.node(*key) else {
                    return None;
                };
                reconstruct |= copies(arena, *base, *key, *row, control).is_none();
                writers.push((*key, name.as_str()));
                pending.push(*base);
            } else {
                pending.extend(args);
            }
        }
    }
    if writers.is_empty() {
        return None;
    }
    let assignment = if reconstruct {
        if writers.iter().any(|(key, _)| live[*key as usize]) {
            return None;
        }
        Some(Assignment::find(commands, script, control)?)
    } else {
        None
    };
    let mut trial = Script {
        arena: Arena::new(),
        roots: Vec::with_capacity(script.roots.len()),
        constants: script.constants.clone(),
        functions: script.functions.clone(),
        function_order: script.function_order.clone(),
    };
    let mut map = vec![None; arena.len()];
    for (index, &needed) in live.iter().enumerate() {
        control.poll().ok()?;
        let id = index as Id;
        let node = arena.node(id);
        if !needed && !matches!(node, Node::Var(_)) {
            continue;
        }
        let sort = arena.sort(id);
        let next = match node {
            Node::App(head, args)
                if head == "store" && sort.element().is_some_and(Sort::is_array) =>
            {
                map[args[0] as usize]?
            }
            Node::App(head, args) => {
                let children = args
                    .iter()
                    .map(|&a| map[a as usize])
                    .collect::<Option<_>>()?;
                trial
                    .arena
                    .intern(Node::App(head.clone(), children), sort.clone())
            }
            _ => trial.arena.intern(node.clone(), sort.clone()),
        };
        map[index] = Some(next);
    }
    for &root in &script.roots {
        trial.roots.push(map[root as usize]?);
    }
    let free = writers
        .into_iter()
        .filter_map(|(key, name)| (!live[key as usize]).then_some(name))
        .collect();
    Some(Trial {
        script: trial,
        free,
        assignment,
    })
}

// Try a constant zero table before reasoning about aliasing. Even
// reads through writes are guessed zero, and table equalities are
// guessed true. Neither guess can support a refutation. Only the
// original commands can validate the resulting total model.
pub(super) fn zero_candidate(
    script: &Script,
    required: UnsatEvidenceLevel,
    control: &CheckControl,
) -> Option<Model> {
    if !script.functions.is_empty()
        || !script
            .constants
            .iter()
            .any(|(_, sort)| sort.element().is_some_and(Sort::is_array))
    {
        return None;
    }
    let arena = &script.arena;
    let mut trial = Script {
        arena: Arena::new(),
        roots: Vec::with_capacity(script.roots.len()),
        constants: script
            .constants
            .iter()
            .filter(|(_, sort)| !sort.is_array())
            .cloned()
            .collect(),
        functions: script.functions.clone(),
        function_order: script.function_order.clone(),
    };
    let mut map = vec![None; arena.len()];
    let mut reads = false;
    for index in 0..arena.len() {
        control.poll().ok()?;
        let id = index as Id;
        let sort = arena.sort(id);
        if sort.is_array() {
            continue;
        }
        let node = match arena.node(id) {
            Node::App(head, _) if head == "select" && *sort == Sort::Int => {
                reads = true;
                Node::Number(0.into())
            }
            Node::App(head, args) if head == "=" && arena.sort(*args.first()?).is_array() => {
                Node::Bool(true)
            }
            Node::App(head, args) => {
                let children = args
                    .iter()
                    .map(|&a| map[a as usize])
                    .collect::<Option<_>>()?;
                Node::App(head.clone(), children)
            }
            node => node.clone(),
        };
        map[index] = Some(trial.arena.intern(node, sort.clone()));
    }
    if !reads {
        return None;
    }
    for &root in &script.roots {
        trial.roots.push(map[root as usize]?);
    }
    let work = arena.len().saturating_pow(3).min(1_000_000);
    let bounded = Rc::new(head_control(control, work));
    let Outcome::Sat(mut model) = refine::solve(&mut trial, false, true, required, &bounded) else {
        return None;
    };
    for (name, sort) in &script.constants {
        if sort.is_array() {
            model.constants.insert(name.clone(), model::zero(sort));
        }
    }
    control.poll().ok()?;
    Some(model)
}

pub(super) fn candidate(
    commands: &[&SExpr],
    script: &Script,
    required: UnsatEvidenceLevel,
    control: &CheckControl,
) -> Option<Model> {
    if !script.functions.is_empty()
        || !script
            .constants
            .iter()
            .any(|(_, sort)| sort.element().is_some_and(Sort::is_array))
    {
        return None;
    }
    let Trial {
        script: mut trial,
        free,
        assignment,
    } = trial(script, commands, control)?;
    let work = script.arena.len().saturating_pow(3);
    let bounded = Rc::new(head_control(control, work));
    let Outcome::Sat(mut model) = refine::solve(&mut trial, false, true, required, &bounded) else {
        return None;
    };
    let mut fresh = model
        .constants
        .values()
        .filter_map(|value| match value {
            Value::Array(array) => array.entries.keys().next_back(),
            _ => None,
        })
        .max()
        .cloned()
        .unwrap_or_default();
    fresh += 1;
    for name in free {
        *model.constants.get_mut(name)? = Value::Number(fresh.clone());
    }
    if let Some(assignment) = assignment {
        assignment.reconstruct(script, &mut model)?;
    }
    control.poll().ok()?;
    Some(model)
}
