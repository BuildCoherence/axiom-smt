//! Find a small set of assertions to try when guarded writes obscure
//! a conflict at a concrete array index. The trace only guides selection.
//! Only a checked refutation of original roots can establish UNSAT.

use super::model::Value;
use super::term::{Arena, Id, Node, Script};
use super::{head_control, refine, CheckControl, UnsatEvidenceLevel};
use std::collections::{BTreeSet, HashMap};
use std::rc::Rc;

mod components;

type Sources = BTreeSet<Id>;

#[derive(Clone)]
enum Known {
    Scalar(Value),
    Write(Id),
}

#[derive(Clone)]
struct Fact {
    value: Known,
    sources: Sources,
}

struct Trace<'a> {
    arena: &'a Arena,
    facts: Vec<Option<Fact>>,
}

impl Trace<'_> {
    fn fact(&self, id: Id, sources: &mut Sources) -> Option<&Known> {
        let fact = self.facts[id as usize].as_ref()?;
        sources.extend(&fact.sources);
        (sources.len() <= 128).then_some(&fact.value)
    }

    fn scalar(&self, id: Id, sources: &mut Sources) -> Option<&Value> {
        match self.fact(id, sources)? {
            Known::Scalar(v) => Some(v),
            Known::Write(_) => None,
        }
    }

    fn read(&self, mut array: Id, index: Id, sources: &mut Sources) -> Option<Known> {
        let key = self.scalar(index, sources)?;
        // A cycle or a long chain can simply miss a selection.
        for _ in 0..32 {
            let Known::Write(store) = self.fact(array, sources)? else {
                return None;
            };
            let Node::App(_, args) = self.arena.node(*store) else {
                return None;
            };
            let [base, at, value] = args.as_slice() else {
                return None;
            };
            if key == self.scalar(*at, sources)? {
                return self.fact(*value, sources).cloned();
            }
            array = *base;
        }
        None
    }

    fn evaluate(&self, id: Id) -> Option<Fact> {
        let mut sources = Sources::new();
        let value = match self.arena.node(id) {
            Node::Number(n) if n.numer().significant_bits() <= 512 => {
                Known::Scalar(Value::Number(n.clone()))
            }
            Node::Bool(b) => Known::Scalar(Value::Bool(*b)),
            Node::App(head, args) => match (head.as_str(), args.as_slice()) {
                ("store", [_, _, _]) => Known::Write(id),
                ("select", [a, k]) => self.read(*a, *k, &mut sources)?,
                (op @ ("+" | "-" | "mod" | "=" | "<=" | ">=" | "not" | "or"), args)
                    if args.len() <= 8 =>
                {
                    let values = args
                        .iter()
                        .map(|&a| self.scalar(a, &mut sources))
                        .collect::<Option<Vec<_>>>()?;
                    Known::Scalar(refine::builtin(op, &values).ok()?)
                }
                _ => return None,
            },
            _ => return None,
        };
        Some(Fact { value, sources })
    }

    fn assign(&mut self, x: Id, y: Id, mut sources: Sources) -> bool {
        if self.facts[x as usize].is_some() || !matches!(self.arena.node(x), Node::Var(_)) {
            return false;
        }
        let Some(value) = self.fact(y, &mut sources).cloned() else {
            return false;
        };
        self.facts[x as usize] = Some(Fact { value, sources });
        true
    }

    fn false_at(&self, id: Id, sources: &mut Sources) -> bool {
        matches!(self.scalar(id, sources), Some(Value::Bool(false)))
    }

    fn select(&mut self, roots: &[Id], control: &CheckControl) -> Option<Sources> {
        let mut bounds = HashMap::new();
        for &root in roots {
            control.poll().ok()?;
            if let Node::App(h, args) = self.arena.node(root) {
                match (h.as_str(), args.as_slice()) {
                    ("<=", [x, y]) | (">=", [y, x]) => {
                        bounds.insert((*x, *y), root);
                    }
                    _ => (),
                }
            }
        }
        for _ in 0..32 {
            for i in 0..self.facts.len() {
                control.poll().ok()?;
                if self.facts[i].is_none() {
                    self.facts[i] = self.evaluate(i as Id);
                }
            }
            let mut changed = false;
            for &root in roots {
                control.poll().ok()?;
                let mut sources = Sources::from([root]);
                if self.false_at(root, &mut sources) {
                    return Some(sources);
                }
                let Node::App(h, args) = self.arena.node(root) else {
                    continue;
                };
                let (x, y) = match (h.as_str(), args.as_slice()) {
                    ("=", [x, y]) => (*x, *y),
                    ("<=", [x, y]) | (">=", [y, x]) => {
                        let Some(&reverse) = bounds.get(&(*y, *x)) else {
                            continue;
                        };
                        sources.insert(reverse);
                        (*x, *y)
                    }
                    ("or", [a, b]) => {
                        let other = if self.false_at(*a, &mut sources) {
                            *b
                        } else if self.false_at(*b, &mut sources) {
                            *a
                        } else {
                            continue;
                        };
                        let Node::App(eq, terms) = self.arena.node(other) else {
                            continue;
                        };
                        let [x, y] = terms.as_slice() else { continue };
                        if eq != "=" {
                            continue;
                        }
                        (*x, *y)
                    }
                    _ => continue,
                };
                changed |= self.assign(x, y, sources.clone()) || self.assign(y, x, sources);
            }
            if !changed {
                break;
            }
        }
        None
    }
}

pub(super) fn refute(
    script: &Script,
    required: UnsatEvidenceLevel,
    control: &CheckControl,
) -> Option<UnsatEvidenceLevel> {
    if control.has_work_slice()
        || script.roots.len() < 64
        || script.arena.len() > 524_288
        || !script.functions.is_empty()
        || !script.constants.iter().any(|(_, s)| s.is_array())
    {
        return None;
    }
    if script.roots.len() >= 1024 {
        if let Some(level) = components::refute(script, required, control) {
            return Some(level);
        }
    }
    if script.arena.len() > 16384 {
        return None;
    }
    let active = Rc::new(head_control(control, 6_000_000));
    let mut trace = Trace {
        arena: &script.arena,
        facts: vec![None; script.arena.len()],
    };
    let sources = trace.select(&script.roots, &active)?;
    if sources.len() * 2 >= script.roots.len() {
        return None;
    }
    let mut trial = script.clone();
    trial.roots.retain(|id| sources.contains(id));
    match refine::solve(&mut trial, false, true, required, &active) {
        refine::Outcome::Unsat(level) if level.satisfies(required) => Some(level),
        _ => None,
    }
}
