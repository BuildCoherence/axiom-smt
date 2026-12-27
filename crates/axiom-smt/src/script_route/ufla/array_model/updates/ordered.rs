//! Try a path that visits successive action numbers, then repeats the
//! final action. Order steps by data flow from the old to the new array.
//! Numbering is only a heuristic. A failed trial proves nothing.

use super::*;
use std::collections::HashMap;

struct Step {
    actions: Vec<Id>,
    inputs: Vec<Id>,
    cycle: bool,
    start_key: Option<Id>,
}

pub(super) struct Path {
    pub(super) roots: Vec<Id>,
    pub(super) hints: Vec<(Id, Id)>,
}

fn distinct_keys(arena: &Arena, root: Id) -> Option<[Id; 2]> {
    let Node::App(head, args) = arena.node(root) else {
        return None;
    };
    let (x, y) = match (head.as_str(), args.as_slice()) {
        ("not", [inner]) => equality(arena, *inner)?,
        ("distinct", [x, y]) => (*x, *y),
        _ => return None,
    };
    [x, y]
        .iter()
        .all(|&id| arena.sort(id) == &Sort::Int && matches!(arena.node(id), Node::Var(_)))
        .then_some([x, y])
}

// If successive writes cycle through the guard values, try overlapping
// two traversals. Start the second just before the first returns to its
// initial state, then stop the second one step short of that return.
fn overlap(steps: &[Step]) -> Option<Vec<usize>> {
    let idle = steps.first()?.actions.len() - 1;
    if idle < 2 || !steps.iter().all(|s| s.cycle && s.actions.len() == idle + 1) {
        return None;
    }
    let last = idle - 1;
    let mut plan = vec![idle; steps.len().checked_sub(2 * idle - 1)?];
    plan.extend(0..last);
    plan.extend([0, last]);
    plan.extend(1..last);
    Some(plan)
}

pub(super) fn path(script: &Script, control: &CheckControl) -> Option<Path> {
    let arena = &script.arena;
    let mut roots = Vec::new();
    let mut steps = Vec::new();
    let mut writers = HashMap::new();
    for group in flatten(arena, &script.roots, "and", control)? {
        let branches = flatten(arena, &[group], "or", control)?;
        if branches.len() < 2 {
            roots.push(group);
            continue;
        }
        let mut inputs = Vec::new();
        let mut tags = Vec::new();
        let mut writes = HashMap::new();
        for &branch in &branches {
            for atom in flatten(arena, &[branch], "and", control)? {
                let Some((x, y)) = equality(arena, atom) else {
                    continue;
                };
                for (id, value) in [(x, y), (y, x)] {
                    if !matches!(arena.node(id), Node::Var(_)) {
                        continue;
                    }
                    match arena.node(value) {
                        Node::Number(n) if arena.sort(id) == &Sort::Int => {
                            tags.push((id, n, branch, value))
                        }
                        Node::App(head, args) if head == "store" => {
                            inputs.push(*args.first()?);
                            if matches!(arena.node(*args.get(2)?), Node::Number(_)) {
                                writes.insert(branch, (args[2], args[1]));
                            }
                            if *writers.entry(id).or_insert(steps.len()) != steps.len() {
                                return None;
                            }
                        }
                        _ => (),
                    }
                }
            }
        }
        if inputs.is_empty() {
            roots.push(group);
            continue;
        }
        // Distinguish a selector present in every branch from local
        // numeric guards. Keep at most one such guard per action.
        let mut counts = HashMap::new();
        for &(id, _, _, _) in &tags {
            *counts.entry(id).or_insert(0usize) += 1;
        }
        let mut selectors = counts.into_iter().filter(|&(_, n)| n == branches.len());
        let selector = selectors.next()?.0;
        if selectors.next().is_some() {
            return None;
        }
        let mut guards = HashMap::new();
        for &(id, _, branch, value) in &tags {
            if id != selector && guards.insert(branch, value).is_some() {
                return None;
            }
        }
        tags.retain(|t| t.0 == selector);
        if tags.windows(2).any(|w| w[0].2 == w[1].2) {
            return None;
        }
        tags.sort_unstable_by_key(|t| t.1);
        if tags.windows(2).any(|w| w[0].1 == w[1].1) {
            return None;
        }
        let actions: Vec<_> = tags.into_iter().map(|t| t.2).collect();
        let (&idle, active) = actions.split_last()?;
        let cycle = !guards.is_empty()
            && !writes.contains_key(&idle)
            && active
                .iter()
                .zip(active.iter().cycle().skip(1))
                .all(|(a, b)| writes.get(a).is_some_and(|(v, _)| guards.get(b) == Some(v)));
        if !guards.is_empty() && !cycle {
            return None;
        }
        steps.push(Step {
            inputs,
            start_key: writes.get(&actions[0]).map(|&(_, key)| key),
            actions,
            cycle,
        });
    }
    if steps.len() < 2 {
        return None;
    }
    let mut next = vec![None; steps.len()];
    let mut start = None;
    for (i, step) in steps.iter().enumerate() {
        control.poll().ok()?;
        let mut previous = None;
        for input in &step.inputs {
            if let Some(&writer) = writers.get(input) {
                if previous.replace(writer).is_some_and(|p| p != writer) {
                    return None;
                }
            }
        }
        match previous {
            Some(p) if next[p].replace(i).is_none() => (),
            None if start.replace(i).is_none() => (),
            _ => return None,
        }
    }
    let plan = overlap(&steps);
    // Give each traversal a separate index from an explicit disequality.
    // The path and these identifications only restrict a candidate search.
    let mut keys = roots
        .iter()
        .find_map(|&id| distinct_keys(arena, id))
        .into_iter()
        .flatten();
    let mut hints = Vec::new();
    let mut current = start;
    for index in 0..steps.len() {
        let i = current?;
        let actions = &steps[i].actions;
        let action = plan.as_ref().map_or(index, |p| p[index]);
        if plan.is_some() && action == 0 {
            if let (Some(id), Some(key)) = (steps[i].start_key, keys.next()) {
                hints.push((id, key));
            }
        }
        roots.push(actions[action.min(actions.len() - 1)]);
        current = next[i];
    }
    current.is_none().then_some(Path { roots, hints })
}
