//! In a large update trace, scalar checks can be independent of the
//! arrays. Collect small groups of assertions connected by integer
//! variables and try to refute the ones with competing residue tests.

use super::super::term::Sort;
use super::*;

struct Check {
    root: Id,
    variables: Vec<Id>,
    residue: bool,
    negative: bool,
}

fn checks(script: &Script, control: &CheckControl) -> Option<Vec<Check>> {
    let arena = &script.arena;
    let mut seen = vec![None; arena.len()];
    let mut checks = Vec::new();
    'roots: for &root in &script.roots {
        let mut variables = Vec::new();
        let mut residue = false;
        let mut pending = vec![root];
        while let Some(id) = pending.pop() {
            control.poll().ok()?;
            if seen[id as usize].replace(root) == Some(root) {
                continue;
            }
            match arena.node(id) {
                Node::Var(_) if arena.sort(id) == &Sort::Int => variables.push(id),
                Node::Bool(_) | Node::Number(_) => (),
                Node::App(op, args) if !arena.sort(id).is_array() => {
                    residue |= op == "mod";
                    pending.extend(args);
                }
                _ => continue 'roots,
            }
        }
        let negative = matches!(arena.node(root),Node::App(op,_) if matches!(op.as_str(),"not"|"distinct"|"<"|">"));
        checks.push(Check {
            root,
            variables,
            residue,
            negative,
        });
    }
    Some(checks)
}

fn groups(checks: &[Check], control: &CheckControl) -> Option<Vec<Vec<Id>>> {
    let mut index = HashMap::<Id, Vec<usize>>::new();
    for (i, check) in checks.iter().enumerate() {
        control.poll().ok()?;
        for &x in &check.variables {
            index.entry(x).or_default().push(i)
        }
    }
    let mut seen = vec![false; checks.len()];
    let mut groups = Vec::new();
    for (start, check) in checks.iter().enumerate() {
        if !check.residue || seen[start] {
            continue;
        }
        let mut pending = vec![start];
        let mut group = Vec::new();
        let mut residues = 0;
        let mut negative = false;
        while let Some(i) = pending.pop() {
            control.poll().ok()?;
            if std::mem::replace(&mut seen[i], true) {
                continue;
            }
            let other = &checks[i];
            group.push(other.root);
            residues += usize::from(other.residue);
            negative |= other.negative;
            for x in &other.variables {
                if let Some(more) = index.remove(x) {
                    pending.extend(more)
                }
            }
        }
        if negative && residues >= 2 && group.len() <= 128 {
            group.sort_unstable();
            groups.push(group);
        }
    }
    groups.sort_by_key(Vec::len);
    Some(groups)
}

// Copy the reachable subgraph in arena order, preserving every operand,
// head and sort. No substitutions or additional assertions are made.
fn subset(script: &Script, roots: &[Id], control: &CheckControl) -> Option<Script> {
    let mut live = BTreeSet::new();
    let mut stack = roots.to_vec();
    while let Some(id) = stack.pop() {
        control.poll().ok()?;
        if live.insert(id) {
            if let Node::App(_, args) = script.arena.node(id) {
                stack.extend(args)
            }
        }
    }
    let mut arena = Arena::new();
    let mut ids = HashMap::new();
    let mut constants = Vec::new();
    for id in live {
        control.poll().ok()?;
        let (node, sort) = script.arena.get(id)?;
        let mut node = node.clone();
        match &mut node {
            Node::App(_, args) => {
                for child in args {
                    *child = *ids.get(child)?
                }
            }
            Node::Var(name) => constants.push((name.clone(), sort.clone())),
            _ => (),
        }
        ids.insert(id, arena.intern(node, sort.clone()));
    }
    Some(Script {
        arena,
        roots: roots.iter().map(|id| ids[id]).collect(),
        constants,
        functions: HashMap::new(),
        function_order: Vec::new(),
    })
}

pub(super) fn refute(
    script: &Script,
    required: UnsatEvidenceLevel,
    control: &CheckControl,
) -> Option<UnsatEvidenceLevel> {
    let active = Rc::new(head_control(control, 6_000_000));
    let checks = checks(script, &active)?;
    for roots in groups(&checks, &active)?.into_iter().take(4) {
        let mut trial = subset(script, &roots, &active)?;
        if let refine::Outcome::Unsat(level) =
            refine::solve(&mut trial, false, true, required, &active)
        {
            if level.satisfies(required) {
                return Some(level);
            }
        }
    }
    None
}
