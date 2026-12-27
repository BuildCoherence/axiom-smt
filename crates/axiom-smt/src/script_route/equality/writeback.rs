//! Refute a negated conjunction by proving each conjunct from unconditional
//! source facts. For an existential, build one simultaneous substitution.
//! A store can supply a witness even for an entire row of a nested array:
//! store(a, i, select(a, i)) = a by read-over-write and extensionality.

use std::collections::{HashMap, HashSet};

use super::source::{Operator, Snapshot, Sort, Term};
use crate::check_control::CheckControl;

struct Proof<'a> {
    terms: &'a [Term],
    control: &'a CheckControl,
    keys: HashMap<Term, usize>,
    facts: HashSet<usize>,
}

impl Proof<'_> {
    fn leaves(&self, mut stack: Vec<usize>) -> Option<Vec<usize>> {
        let mut seen = HashSet::new();
        let mut leaves = Vec::new();
        while let Some(id) = stack.pop() {
            self.control.poll().ok()?;
            if !seen.insert(id) {
                continue;
            }
            let t = &self.terms[id];
            if matches!(&t.operator, Operator::Core(name) if name == "and") {
                stack.extend(&t.arguments);
            } else {
                leaves.push(id);
            }
        }
        Some(leaves)
    }

    fn key(&mut self, mut term: Term) -> usize {
        if let [a, b] = term.arguments.as_mut_slice() {
            match &mut term.operator {
                Operator::Core(op) if op == "=" => {
                    if a == b {
                        term = Term {
                            operator: Operator::Bool(true),
                            arguments: vec![],
                            sort: Sort::Bool,
                        };
                    } else if a > b {
                        std::mem::swap(a, b);
                    }
                }
                Operator::Theory(op, _) if op == "bvugt" => {
                    *op = "bvult".into();
                    std::mem::swap(a, b);
                }
                Operator::Theory(op, _) if matches!(op.as_str(), "bvadd" | "bvmul") && a > b => {
                    std::mem::swap(a, b);
                }
                _ => {}
            }
        }
        let next = self.keys.len();
        *self.keys.entry(term).or_insert(next)
    }

    // Keys denote ground expressions. A binder gets a key only after both
    // the array and index are ground. Never replace an existing assignment.
    fn fill(&mut self, values: &mut [Option<usize>], binders: &[(usize, Sort)]) -> Option<()> {
        for (id, term) in self.terms.iter().enumerate() {
            self.control.poll().ok()?;
            if values[id].is_some()
                || matches!(term.operator, Operator::Bound(_) | Operator::Quantifier(..))
            {
                continue;
            }
            if let (Operator::Theory(op, _), &[a, i, v]) =
                (&term.operator, term.arguments.as_slice())
            {
                if op == "store" {
                    let (Some(array), Some(index)) = (values[a], values[i]) else {
                        continue;
                    };
                    let read = self.key(Term {
                        operator: Operator::Theory("select".into(), vec![]),
                        arguments: vec![array, index],
                        sort: self.terms[v].sort.clone(),
                    });
                    if let Operator::Bound(b) = self.terms[v].operator {
                        if binders.iter().any(|(x, _)| *x == b) {
                            values[v].get_or_insert(read);
                        }
                    }
                    let Some(value) = values[v] else { continue };
                    let equal = self.key(Term {
                        operator: Operator::Core("=".into()),
                        arguments: vec![read, value],
                        sort: Sort::Bool,
                    });
                    if self.facts.contains(&equal) {
                        values[id] = Some(array);
                        continue;
                    }
                }
            }
            let Some(arguments) = term
                .arguments
                .iter()
                .map(|&x| values[x])
                .collect::<Option<Vec<_>>>()
            else {
                continue;
            };
            values[id] = Some(self.key(Term {
                arguments,
                operator: term.operator.clone(),
                sort: term.sort.clone(),
            }));
        }
        Some(())
    }

    fn prove(&mut self, id: usize, ground: &[Option<usize>]) -> Option<bool> {
        let term = &self.terms[id];
        let Operator::Quantifier(false, binders) = &term.operator else {
            return Some(ground[id].is_some_and(|v| self.facts.contains(&v)));
        };
        if binders.len() > 16 {
            return Some(false);
        }
        let body = self.leaves(term.arguments.clone())?;
        // Try writebacks alone, then seed one index from the ground DAG.
        let mut seeds = vec![None];
        for (b, t) in self.terms.iter().enumerate() {
            let Operator::Bound(x) = t.operator else {
                continue;
            };
            if matches!(t.sort, Sort::BitVec(_)) && binders.iter().any(|(y, _)| *y == x) {
                for (s, candidate) in self.terms.iter().enumerate() {
                    self.control.poll().ok()?;
                    if candidate.sort == t.sort && seeds.len() <= 64 {
                        if let Some(k) = ground[s] {
                            seeds.push(Some((b, k)));
                        }
                    }
                }
            }
        }
        for seed in seeds {
            let mut values = ground.to_vec();
            if let Some((b, k)) = seed {
                values[b] = Some(k);
            }
            self.fill(&mut values, binders)?;
            // Earlier terms may have been waiting for a later assignment.
            self.fill(&mut values, &[])?;
            if body
                .iter()
                .all(|&x| values[x].is_some_and(|k| self.facts.contains(&k)))
            {
                return Some(true);
            }
        }
        Some(false)
    }
}

pub(super) fn refuted(source: &Snapshot, control: &CheckControl) -> Option<()> {
    if source.terms.len() > 2048
        || !source
            .terms
            .iter()
            .any(|t| matches!(t.operator, Operator::Quantifier(false, _)))
    {
        return None;
    }
    let control = control.within_work(1 << 16);
    let mut proof = Proof {
        terms: &source.terms,
        control: &control,
        keys: HashMap::new(),
        facts: HashSet::new(),
    };
    let truth = proof.key(Term {
        operator: Operator::Bool(true),
        arguments: vec![],
        sort: Sort::Bool,
    });
    proof.facts.insert(truth);
    let roots = proof.leaves(source.assertions.iter().map(|a| a.root).collect())?;
    let mut ground = vec![None; source.terms.len()];
    let mut goals = Vec::new();
    for &id in &roots {
        let t = &source.terms[id];
        match (&t.operator, t.arguments.as_slice()) {
            (Operator::Core(op), &[arg]) if op == "not" => goals.push(arg),
            (Operator::Core(op), &[a, b]) if op == "=" => {
                let array = |i: usize| {
                    let term = &source.terms[i];
                    matches!(term.operator, Operator::Declared(_))
                        && term.arguments.is_empty()
                        && matches!(term.sort, Sort::Array(..))
                };
                if array(a) && array(b) {
                    // A single representative suffices for reads through aliases.
                    ground[a.max(b)] = Some(proof.key(source.terms[a.min(b)].clone()));
                }
            }
            _ => {}
        }
    }
    proof.fill(&mut ground, &[])?;
    proof
        .facts
        .extend(roots.iter().filter_map(|&id| ground[id]));
    for goal in goals {
        let mut proved = true;
        for id in proof.leaves(vec![goal])? {
            if !proof.prove(id, &ground)? {
                proved = false;
                break;
            }
        }
        if proved {
            return Some(());
        }
    }
    None
}
