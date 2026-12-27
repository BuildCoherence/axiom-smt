//! Evaluate a system of assignments from simple initial values. Tables
//! begin empty and acquire entries through the actual store expressions.
//! This is only a search for a model. In particular, neither a cycle nor
//! a failed guess can imply a conflict.

use super::*;

fn application(head: &str, args: &[&Value]) -> Option<Value> {
    match (head, args) {
        ("select", [Value::Array(array), Value::Number(key)]) => Some(array.get(key)),
        ("store", [Value::Array(array), Value::Number(key), value]) => {
            if array.entries.len() >= 256 {
                return None;
            }
            Some(Value::Array(Rc::new(
                array.store(key.clone(), (*value).clone()),
            )))
        }
        ("*", args) if args.len() > 8 => None,
        _ => refine::builtin(head, args).ok(),
    }
}

struct Equations {
    assignments: Vec<(Id, Id)>,
    initial: Vec<Option<Value>>,
}

impl Equations {
    fn collect(script: &Script, control: &CheckControl, tight: bool) -> Option<Self> {
        let arena = &script.arena;
        let mut residue_bound = false;
        let mut sources = vec![None; arena.len()];
        let mut initial = vec![None; arena.len()];
        let mut aliases = Vec::new();
        let mut pending = script.roots.clone();
        let mut seen = vec![false; arena.len()];
        while let Some(id) = pending.pop() {
            control.poll().ok()?;
            if std::mem::replace(&mut seen[id as usize], true) {
                continue;
            }
            let Node::App(head, args) = arena.node(id) else {
                continue;
            };
            if head == "and" {
                pending.extend(args);
                continue;
            }
            let [left, right] = args.as_slice() else {
                continue;
            };
            if head != "=" {
                if !tight {
                    continue;
                }
                // Try maximizing the upper residue in a strict comparison.
                // The input -1 gives m-1 for every positive modulus m.
                if matches!(head.as_str(), "<" | ">") {
                    let upper = if head == "<" { *right } else { *left };
                    if let Node::App(op, operands) = arena.node(upper) {
                        if let ("mod", [x, m]) = (op.as_str(), operands.as_slice()) {
                            if matches!(arena.node(*x), Node::Var(_))
                                && matches!(arena.node(*m), Node::Number(n) if n > &0)
                            {
                                initial[*x as usize] = Some(Value::Number((-1).into()));
                                residue_bound = true;
                            }
                        }
                    }
                }
                // Paired bounds often encode assignments with differently
                // ordered operands. Guess that a nonconstant bound is tight.
                if !matches!(head.as_str(), "<=" | ">=")
                    || matches!(arena.node(*left), Node::Number(_))
                    || matches!(arena.node(*right), Node::Number(_))
                {
                    continue;
                }
            }
            if matches!(arena.node(*left), Node::Var(_))
                && matches!(arena.node(*right), Node::Var(_))
            {
                aliases.push((*left, *right));
                continue;
            }
            for (&key, &value) in [(left, right), (right, left)] {
                match (arena.node(key), arena.node(value)) {
                    (Node::Var(_), _) => sources[key as usize] = Some(value),
                    (Node::App(add, terms), Node::Number(n)) if add == "+" => {
                        let [a, b] = terms.as_slice() else { continue };
                        for (&x, &c) in [(a, b), (b, a)] {
                            if let (Node::Var(_), Node::Number(offset)) =
                                (arena.node(x), arena.node(c))
                            {
                                initial[x as usize] = Some(Value::Number(n.clone() - offset));
                            }
                        }
                    }
                    _ => (),
                }
            }
        }
        if tight && !residue_bound {
            return None;
        }
        // Prefer a definition over an alias. An alias transmits a value
        // to an otherwise unassigned variable.
        for (x, y) in aliases {
            for (target, value) in [(x, y), (y, x)] {
                if sources[target as usize].is_none() && initial[target as usize].is_none() {
                    sources[target as usize] = Some(value);
                    break;
                }
            }
        }
        let assignments = sources
            .into_iter()
            .enumerate()
            .filter_map(|(i, rhs)| rhs.map(|value| (i as Id, value)))
            .collect::<Vec<_>>();
        if !assignments.iter().any(|&(id, _)| arena.sort(id).is_array()) {
            return None;
        }
        Some(Self {
            assignments,
            initial,
        })
    }

    fn solve(&self, script: &Script, seed: i32, control: &CheckControl) -> Option<Model> {
        let arena = &script.arena;
        let mut values = self.initial.clone();
        for (index, slot) in values.iter_mut().enumerate() {
            let id = index as Id;
            if slot.is_none() && matches!(arena.node(id), Node::Var(_)) {
                *slot = Some(match arena.sort(id) {
                    Sort::Int => Value::Number(seed.into()),
                    sort => model::zero(sort),
                });
            }
        }
        for _ in 0..16 {
            for index in 0..values.len() {
                control.poll().ok()?;
                let value = match arena.node(index as Id) {
                    Node::Number(n) => Value::Number(n.clone()),
                    Node::Bool(b) => Value::Bool(*b),
                    Node::Var(_) => continue,
                    Node::App(head, args) => {
                        let operands = args
                            .iter()
                            .map(|&x| values[x as usize].as_ref())
                            .collect::<Option<Vec<_>>>()?;
                        application(head.as_str(), &operands)?
                    }
                    Node::Param(..) | Node::Fresh(_) => return None,
                };
                if matches!(&value, Value::Number(n) if n.numer().significant_bits() > 4096) {
                    return None;
                }
                values[index] = Some(value);
            }
            if script
                .roots
                .iter()
                .all(|&id| values[id as usize] == Some(Value::Bool(true)))
            {
                let mut model = Model::default();
                for (i, value) in values.into_iter().enumerate() {
                    if let Node::Var(name) = arena.node(i as Id) {
                        model.constants.insert(name.clone(), value?);
                    }
                }
                return Some(model);
            }
            let mut changed = false;
            for &(target, source) in &self.assignments {
                if values[target as usize] != values[source as usize] {
                    values[target as usize] = values[source as usize].clone();
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        None
    }
}

pub(in super::super) fn candidate(script: &Script, control: &CheckControl) -> Option<Model> {
    if !script.functions.is_empty()
        || !script
            .constants
            .iter()
            .any(|(_, sort)| sort.element().is_some_and(Sort::is_array))
    {
        return None;
    }
    let bounded = control.within_work(500_000);
    let equations = Equations::collect(script, &bounded, false)?;
    [0, 1]
        .into_iter()
        .find_map(|seed| equations.solve(script, seed, &bounded))
        .or_else(|| {
            if control.has_work_slice() {
                return None;
            }
            Equations::collect(script, &bounded, true)
                .and_then(|tight| tight.solve(script, 0, &bounded))
                // A lower bound on a remainder can also be hidden under
                // negation. Try maximal residues without tightening bounds.
                .or_else(|| equations.solve(script, -1, &bounded))
        })
}
