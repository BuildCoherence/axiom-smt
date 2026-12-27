//! Check exclusions for finite integer arguments of ground function tables.
//! Each exclusion discharges only its own equality assumptions. The arithmetic
//! solver must still refute the asserted domains together with the exclusions.
use super::super::{head_control, refine};
use super::*;
use crate::certify::UnsatEvidenceLevel;
use std::rc::Rc;

fn flatten(script: &Script, roots: &[Id], op: &str, control: &CheckControl) -> Option<Vec<Id>> {
    let mut seen = vec![false; script.arena.len()];
    let mut pending = roots.to_vec();
    let mut result = Vec::new();
    while let Some(id) = pending.pop() {
        control.poll().ok()?;
        if std::mem::replace(&mut seen[id as usize], true) {
            continue;
        }
        match script.arena.node(id) {
            Node::App(name, args) if name == op => pending.extend(args),
            _ => result.push(id),
        }
    }
    Some(result)
}

type Rows<'a> = HashMap<(&'a str, Vec<Value>), Value>;

struct Facts<'a> {
    rows: Rows<'a>,
    assertions: Vec<Id>,
    domains: Vec<(Id, Vec<Id>)>,
    definitions: Vec<(Id, Id)>,
}

impl<'a> Facts<'a> {
    fn read(script: &'a Script, control: &CheckControl) -> Option<Self> {
        let assertions = flatten(script, &script.roots, "and", control)?;
        let mut rows = HashMap::new();
        let mut domains = Vec::new();
        let mut definitions = Vec::new();
        for &id in &assertions {
            control.poll().ok()?;
            let Node::App(head, args) = script.arena.node(id) else {
                continue;
            };
            if head == "or" {
                let atoms = flatten(script, &[id], "or", control)?;
                if atoms.iter().all(|&a| {
                    pin(script, a)
                        .is_some_and(|(v, _)| matches!(script.arena.node(v), Node::Var(_)))
                }) {
                    domains.push((id, atoms));
                }
            }
            if head != "=" || args.len() != 2 {
                continue;
            }
            for (x, y) in [(args[0], args[1]), (args[1], args[0])] {
                if matches!(script.arena.node(x), Node::Var(_)) {
                    definitions.push((x, y));
                }
            }
            let Some((app, value)) = pin(script, id) else {
                continue;
            };
            let Node::App(name, keys) = script.arena.node(app) else {
                continue;
            };
            if !script.functions.contains_key(name.as_str()) {
                continue;
            }
            let keys = keys
                .iter()
                .map(|&k| number(script, k).cloned().map(Value::Number))
                .collect::<Option<Vec<_>>>();
            if let Some(keys) = keys {
                rows.insert((name.as_str(), keys), Value::Number(value));
            }
        }
        if rows.is_empty() || domains.is_empty() {
            return None;
        }
        domains.sort_by_key(|(_, atoms)| atoms.len());
        domains.truncate(2);
        Some(Self {
            rows,
            assertions,
            domains,
            definitions,
        })
    }

    // Every known value follows from an assumption, a conjunct, congruence
    // with an asserted row, or exact evaluation of a built-in. Missing rows
    // have no default. A failed derivation cannot justify a blocking clause.
    fn contradicts(
        &self,
        script: &Script,
        assumptions: &[Id],
        control: &CheckControl,
    ) -> Option<()> {
        let mut known = vec![None; script.arena.len()];
        for &id in assumptions {
            let (variable, value) = pin(script, id)?;
            if !matches!(script.arena.node(variable), Node::Var(_)) {
                return None;
            }
            known[variable as usize] = Some(Value::Number(value));
        }
        // A successful pass assigns at least one previously unknown
        // variable, so the number of definitions bounds the extra passes.
        for _ in 0..=self.definitions.len() {
            for index in 0..known.len() {
                if known[index].is_some() {
                    continue;
                }
                control.poll().ok()?;
                let value = match script.arena.node(index as Id) {
                    Node::Var(_) => continue,
                    Node::Bool(b) => Value::Bool(*b),
                    Node::Number(q) => Value::Number(q.clone()),
                    Node::App(name, args) => {
                        let Some(values) = args
                            .iter()
                            .map(|&a| known[a as usize].as_ref())
                            .collect::<Option<Vec<_>>>()
                        else {
                            continue;
                        };
                        if script.functions.contains_key(name.as_str()) {
                            let key = (name.as_str(), values.into_iter().cloned().collect());
                            let Some(result) = self.rows.get(&key) else {
                                continue;
                            };
                            result.clone()
                        } else {
                            if !matches!(
                                name.as_str(),
                                "+" | "-"
                                    | "="
                                    | "distinct"
                                    | "<"
                                    | "<="
                                    | ">"
                                    | ">="
                                    | "ite"
                                    | "not"
                                    | "and"
                                    | "or"
                            ) {
                                return None;
                            }
                            refine::builtin(name, &values).ok()?
                        }
                    }
                    _ => return None,
                };
                known[index] = Some(value);
            }
            if self
                .assertions
                .iter()
                .any(|&id| known[id as usize] == Some(Value::Bool(false)))
            {
                return Some(());
            }
            let mut changed = false;
            for &(x, y) in &self.definitions {
                if known[x as usize].is_none() && known[y as usize].is_some() {
                    known[x as usize] = known[y as usize].clone();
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

pub(in super::super) fn refute(
    script: &Script,
    required: UnsatEvidenceLevel,
    control: &CheckControl,
) -> Option<UnsatEvidenceLevel> {
    let level = UnsatEvidenceLevel::Lemma;
    if control.has_work_slice()
        || !level.satisfies(required)
        || script.functions.is_empty()
        || script.arena.len() > 4096
        || ["and", "or", "=", "not"]
            .iter()
            .any(|&op| script.functions.contains_key(op))
    {
        return None;
    }
    let active = Rc::new(head_control(control, 6_000_000));
    for index in 0..script.arena.len() {
        active.poll().ok()?;
        let id = index as Id;
        if !matches!(script.arena.sort(id), Sort::Int | Sort::Bool)
            || matches!(script.arena.node(id),Node::App(name,_) if name.indexed_text().is_some())
        {
            return None;
        }
    }
    let facts = Facts::read(script, &active)?;
    let mut trial = script.clone();
    trial.roots.clear();
    let mut cases = vec![Vec::new()];
    for (domain, atoms) in &facts.domains {
        if cases.len() * atoms.len() > 512 {
            return None;
        }
        trial.roots.push(*domain);
        let mut expanded = Vec::new();
        for prefix in cases {
            for &atom in atoms {
                let mut branch = prefix.clone();
                branch.push(atom);
                expanded.push(branch);
            }
        }
        cases = expanded;
    }
    for branch in cases {
        facts.contradicts(script, &branch, &active)?;
        let guard = if branch.len() == 1 {
            branch[0]
        } else {
            trial.arena.bool_app("and", branch)
        };
        trial.roots.push(trial.arena.bool_app("not", vec![guard]));
    }
    match refine::solve(&mut trial, false, false, level, &active) {
        refine::Outcome::Unsat(proof) if proof.satisfies(level) => Some(level),
        _ => None,
    }
}
