//! In a chain of conditional array updates, try keeping the earlier
//! arrays unchanged and taking a single final write. This restricts the
//! choices only for model search. The original formula remains the judge.

mod ordered;
mod simplify;

use super::*;

fn flatten(arena: &Arena, roots: &[Id], op: &str, control: &CheckControl) -> Option<Vec<Id>> {
    let mut pending = roots.to_vec();
    let mut seen = HashSet::new();
    let mut out = Vec::new();
    while let Some(id) = pending.pop() {
        control.poll().ok()?;
        if !seen.insert(id) {
            continue;
        }
        if let Node::App(head, args) = arena.node(id) {
            if head == op {
                pending.extend(args.iter().rev());
                continue;
            }
        }
        out.push(id);
    }
    Some(out)
}

fn equality(arena: &Arena, id: Id) -> Option<(Id, Id)> {
    let Node::App(head, args) = arena.node(id) else {
        return None;
    };
    let [x, y] = args.as_slice() else { return None };
    (head == "=").then_some((*x, *y))
}

struct Step {
    idle: Id,
    writes: Vec<(Id, Id)>,
}

fn choices(script: &Script, control: &CheckControl) -> Option<(Vec<Id>, Vec<Id>)> {
    let arena = &script.arena;
    let mut fixed = Vec::new();
    let mut steps = Vec::new();
    let mut bases = HashSet::new();
    for group in flatten(arena, &script.roots, "and", control)? {
        let branches = flatten(arena, &[group], "or", control)?;
        if branches.len() < 2 {
            fixed.push(group);
            continue;
        }
        let mut idle = None;
        let mut writes = Vec::new();
        for branch in branches {
            let mut aliases = false;
            let start = writes.len();
            for atom in flatten(arena, &[branch], "and", control)? {
                let Some((left, right)) = equality(arena, atom) else {
                    continue;
                };
                if !arena.sort(left).is_array() {
                    continue;
                }
                for (target, value) in [(left, right), (right, left)] {
                    if !matches!(arena.node(target), Node::Var(_)) {
                        continue;
                    }
                    match arena.node(value) {
                        Node::Var(_) => aliases = true,
                        Node::App(head, args) if head == "store" => {
                            bases.insert(*args.first()?);
                            writes.push((branch, target));
                        }
                        _ => (),
                    }
                }
            }
            if aliases && writes.len() == start {
                idle = Some(branch);
            }
        }
        if writes.is_empty() {
            fixed.push(group);
        } else {
            steps.push(Step {
                idle: idle?,
                writes,
            });
        }
    }
    if steps.len() < 2 {
        return None;
    }
    let mut last = Vec::new();
    for step in steps {
        if step.writes.iter().all(|(_, target)| bases.contains(target)) {
            fixed.push(step.idle);
        } else {
            if !last.is_empty() {
                return None;
            }
            for (branch, _) in step.writes {
                if last.last() != Some(&branch) {
                    last.push(branch);
                }
            }
        }
    }
    Some((fixed, last))
}

fn representative(parent: &mut [Id], mut id: Id) -> Id {
    while parent[id as usize] != id {
        let next = parent[id as usize];
        parent[id as usize] = parent[next as usize];
        id = next;
    }
    id
}

// Collapse the aliases exposed by the chosen branches. Restore their
// values in the full signature before submitting a candidate.
fn attempt(
    script: &Script,
    roots: &[Id],
    hints: &[(Id, Id)],
    required: UnsatEvidenceLevel,
    control: &Rc<CheckControl>,
) -> Option<Model> {
    let arena = &script.arena;
    let roots = flatten(arena, roots, "and", control)?;
    let mut parent: Vec<Id> = (0..Id::try_from(arena.len()).ok()?).collect();
    for (x, y) in roots
        .iter()
        .filter_map(|&id| equality(arena, id))
        .chain(hints.iter().copied())
    {
        if matches!(arena.node(x), Node::Var(_)) && matches!(arena.node(y), Node::Var(_)) {
            let a = representative(&mut parent, x);
            let b = representative(&mut parent, y);
            parent[a as usize] = b;
        }
    }
    let fixed = if hints.is_empty() {
        Default::default()
    } else {
        simplify::constants(arena, &roots, &mut parent, control)?
    };
    let mut trial = script.clone();
    let mut assigned = Vec::new();
    let mut mapped = Vec::with_capacity(arena.len());
    let mut aliases = Vec::new();
    for index in 0..arena.len() {
        control.poll().ok()?;
        let id = index as Id;
        let next = match arena.node(id) {
            Node::Var(name) => {
                let rep = representative(&mut parent, id);
                if let Some(value) = fixed.get(&rep) {
                    assigned.push((name, value));
                    trial.arena.intern(Node::Number(value.clone()), Sort::Int)
                } else {
                    if rep != id {
                        let Node::Var(other) = arena.node(rep) else {
                            return None;
                        };
                        aliases.push((name, other));
                    }
                    rep
                }
            }
            Node::App(head, args) => {
                let children = args.iter().map(|&x| mapped[x as usize]).collect();
                trial
                    .arena
                    .intern(Node::App(head.clone(), children), arena.sort(id).clone())
            }
            _ => id,
        };
        mapped.push(next);
    }
    trial.roots = roots.into_iter().map(|x| mapped[x as usize]).collect();
    let Outcome::Sat(mut model) = refine::solve(&mut trial, false, false, required, control) else {
        return None;
    };
    for (name, value) in assigned {
        model
            .constants
            .insert(name.clone(), Value::Number(value.clone()));
    }
    for (name, other) in aliases {
        model
            .constants
            .insert(name.clone(), model.constants.get(other)?.clone());
    }
    Some(model)
}

pub(in super::super) fn candidate(
    script: &Script,
    required: UnsatEvidenceLevel,
    control: &CheckControl,
) -> Option<Model> {
    if !script.functions.is_empty()
        || !script
            .constants
            .iter()
            .any(|(_, s)| s.element() == Some(&Sort::Int))
    {
        return None;
    }
    let bounded = head_control(control, 8_000_000);
    if let Some(path) = ordered::path(script, &bounded) {
        let slice = Rc::new(bounded.within_work(2_000_000));
        if let Some(model) = attempt(script, &path.roots, &path.hints, required, &slice) {
            return Some(model);
        }
    }
    let (mut fixed, last) = choices(script, &bounded)?;
    for branch in last {
        bounded.poll().ok()?;
        fixed.push(branch);
        let slice = Rc::new(bounded.within_work(2_000_000));
        if let Some(model) = attempt(script, &fixed, &[], required, &slice) {
            return Some(model);
        }
        fixed.pop();
    }
    None
}
