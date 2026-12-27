//! Simplify the selected updates before asking the arithmetic solver.
//! Once idle steps disappear, multiple reads can denote one cell, and
//! assignments to counters can reduce to simple additions of constants.

use super::*;
use rug::Rational;
use std::collections::HashMap;

pub(super) fn constants(
    arena: &Arena,
    roots: &[Id],
    parent: &mut [Id],
    control: &CheckControl,
) -> Option<HashMap<Id, Rational>> {
    let mut reads = HashMap::new();
    let mut defs = Vec::new();
    for &root in roots {
        control.poll().ok()?;
        let Some((x, y)) = equality(arena, root) else {
            continue;
        };
        for (var, value) in [(x, y), (y, x)] {
            if !matches!(arena.node(var), Node::Var(_)) || arena.sort(var) != &Sort::Int {
                continue;
            }
            match arena.node(value) {
                Node::App(head, args) if head == "select" => {
                    let [a, k] = args.as_slice() else { continue };
                    let pair = (representative(parent, *a), representative(parent, *k));
                    if let Some(old) = reads.insert(pair, var) {
                        let a = representative(parent, var);
                        parent[a as usize] = representative(parent, old);
                    }
                }
                Node::Number(_) => defs.push((var, value)),
                Node::App(head, _) if head == "+" => defs.push((var, value)),
                _ => (),
            }
        }
    }
    let mut fixed = HashMap::new();
    loop {
        let before = fixed.len();
        'definition: for &(var, value) in &defs {
            control.poll().ok()?;
            let key = representative(parent, var);
            if fixed.contains_key(&key) {
                continue;
            }
            let n = match arena.node(value) {
                Node::Number(n) => n.clone(),
                Node::App(_, args) if args.len() == 2 => {
                    let mut sum = Rational::new();
                    for &id in args {
                        let arg = match arena.node(id) {
                            Node::Number(n) => Some(n),
                            Node::Var(_) => fixed.get(&representative(parent, id)),
                            _ => None,
                        };
                        let Some(n) = arg else {
                            continue 'definition;
                        };
                        sum += n;
                    }
                    sum
                }
                _ => continue,
            };
            fixed.insert(key, n);
        }
        if fixed.len() == before {
            return Some(fixed);
        }
    }
}
