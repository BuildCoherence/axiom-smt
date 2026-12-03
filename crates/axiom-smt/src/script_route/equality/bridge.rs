use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::rc::Rc;

use super::super::arithmetic::ArithmeticScript;
use crate::check_control::CheckControl;

use super::erase::Key;
use super::source::{Operator, Signature, Snapshot, Sort};
use super::{poll, Result};

mod binding;
#[cfg(test)]
mod tests;

pub(super) use binding::BridgedUnsat;

const MIN_PROBE_WORK: usize = 1 << 20;
const PROBE_TIME_SHARE: u32 = 4;

#[cfg(test)]
thread_local! {
    static TEST_PROBE_WORK: std::cell::Cell<Option<usize>> = const { std::cell::Cell::new(None) };
}

#[cfg(test)]
pub(crate) fn with_probe_work<T>(work: usize, run: impl FnOnce() -> T) -> T {
    struct Restore(Option<usize>);
    impl Drop for Restore {
        fn drop(&mut self) {
            TEST_PROBE_WORK.with(|current| current.set(self.0));
        }
    }
    let _restore = Restore(TEST_PROBE_WORK.with(|current| current.replace(Some(work))));
    run()
}

pub(super) fn probe(source: Rc<Snapshot>, control: &CheckControl) -> Result<Option<BridgedUnsat>> {
    let work = source
        .terms
        .len()
        .saturating_pow(3)
        .saturating_mul(2)
        .max(MIN_PROBE_WORK);
    #[cfg(test)]
    let work = TEST_PROBE_WORK.with(|current| current.get().unwrap_or(work));
    let bounded = control.within_work(work);
    let bounded = match control.remaining() {
        Some(left) => bounded.within(left / PROBE_TIME_SHARE),
        None => bounded,
    };
    let result = refute(source, &bounded);
    control
        .propagate_stop(&bounded)
        .map_err(|stop| format!("stopped: {stop:?}"))?;
    poll(control)?;
    result
}

pub(super) fn refute(source: Rc<Snapshot>, control: &CheckControl) -> Result<Option<BridgedUnsat>> {
    #[cfg(test)]
    let bounded =
        TEST_PROBE_WORK.with(|current| current.get().map(|work| control.within_work(work)));
    #[cfg(test)]
    let control = bounded.as_ref().unwrap_or(control);
    if !source
        .terms
        .iter()
        .any(|term| matches!(term.operator, Operator::Quantifier(..)))
    {
        return Ok(None);
    }
    for arithmetic in [Arithmetic::Integer, Arithmetic::Real] {
        let numeric = arithmetic.sort();
        if !source.terms.iter().any(|term| {
            term.sort == numeric && matches!(term.operator, Operator::Literal(_))
                || matches!(&term.operator, Operator::Theory(name, indices)
                    if indices.is_empty() && matches!(name.as_str(), "+" | "-" | "<" | "<=" | ">" | ">=")
                    && term.arguments.iter().all(|&id| source.terms[id].sort == numeric))
        }) {
            continue;
        }
        let text = Projection::new(&source, arithmetic, control)?.emit()?;
        let receipt = ArithmeticScript::refute_projection(
            &text,
            arithmetic == Arithmetic::Integer,
            Rc::new(control.capture_control().1),
        )?;
        if let Some(receipt) = receipt {
            return binding::bind(source, text, receipt, arithmetic, control).map(Some);
        }
    }
    Ok(None)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Arithmetic {
    Integer,
    Real,
}

impl Arithmetic {
    fn sort(self) -> Sort {
        match self {
            Self::Integer => Sort::Int,
            Self::Real => Sort::Real,
        }
    }

    fn name(self) -> &'static str {
        match self {
            Self::Integer => "Int",
            Self::Real => "Real",
        }
    }
}

#[derive(Clone)]
enum Head {
    Unused,
    Atom(String),
    Apply(String),
    Function(String),
    Quantifier(bool, Vec<(usize, Sort)>),
}

struct Projection<'a> {
    source: &'a Snapshot,
    arithmetic: Arithmetic,
    heads: Vec<Head>,
    free: Vec<BTreeSet<usize>>,
    sorts: HashMap<Sort, String>,
    functions: Vec<Key>,
    control: &'a CheckControl,
}

impl<'a> Projection<'a> {
    fn new(
        source: &'a Snapshot,
        arithmetic: Arithmetic,
        control: &'a CheckControl,
    ) -> Result<Self> {
        let numeric = arithmetic.sort();
        let mut projection = Self {
            source,
            arithmetic,
            heads: Vec::new(),
            free: Vec::new(),
            sorts: HashMap::from([
                (Sort::Bool, "Bool".into()),
                (numeric.clone(), arithmetic.name().into()),
            ]),
            functions: Vec::new(),
            control,
        };
        let mut closed = Vec::new();
        let mut functions = HashMap::new();
        let mut live = BTreeSet::new();
        let mut pending = source
            .assertions
            .iter()
            .map(|assertion| assertion.root)
            .collect::<Vec<_>>();
        while let Some(id) = pending.pop() {
            poll(control)?;
            if live.insert(id) {
                pending.extend(&source.terms[id].arguments);
            }
        }
        for (id, term) in source.terms.iter().enumerate() {
            poll(control)?;
            if term.arguments.iter().any(|&child| child >= id) {
                return Err("source terms are not topological".into());
            }
            if !live.contains(&id) {
                closed.push(false);
                projection.heads.push(Head::Unused);
                projection.free.push(BTreeSet::new());
                continue;
            }
            projection.sort(&term.sort);
            let all_numeric = term
                .arguments
                .iter()
                .all(|&i| source.terms[i].sort == numeric);
            let numeral = matches!(&term.operator, Operator::Literal(value)
                if term.sort == numeric && !value.is_empty() && (arithmetic == Arithmetic::Real || value.bytes().all(|c| c.is_ascii_digit())));
            let constant = numeral
                || matches!(&term.operator, Operator::Theory(name, indices)
                if indices.is_empty() && term.sort == numeric && all_numeric
                && matches!(name.as_str(), "+" | "-" | "*")
                && term.arguments.iter().all(|&i| closed[i]));
            let arithmetic = match &term.operator {
                Operator::Theory(name, indices) if indices.is_empty() && all_numeric => {
                    (term.sort == numeric && matches!(name.as_str(), "+" | "-"))
                        || (term.sort == Sort::Bool
                            && term.arguments.len() == 2
                            && matches!(name.as_str(), "<" | "<=" | ">" | ">="))
                        || (term.sort == numeric
                            && name == "*"
                            && term.arguments.iter().filter(|&&i| !closed[i]).count() <= 1)
                }
                _ => false,
            };
            let mut free = BTreeSet::new();
            for &child in &term.arguments {
                poll(control)?;
                free.extend(projection.free[child].iter().copied());
            }
            let head = match &term.operator {
                Operator::Bool(value) => Head::Atom(value.to_string()),
                Operator::Bound(id) => {
                    free.insert(*id);
                    Head::Atom(format!("b{id}"))
                }
                Operator::Core(name) => Head::Apply(name.clone()),
                Operator::Quantifier(universal, binders) => {
                    for (id, sort) in binders {
                        poll(control)?;
                        free.remove(id);
                        projection.sort(sort);
                    }
                    Head::Quantifier(*universal, binders.clone())
                }
                Operator::Literal(value) if numeral => Head::Atom(value.clone()),
                Operator::Theory(name, _) if arithmetic => Head::Apply(name.clone()),
                _ => {
                    let key = Key {
                        operator: term.operator.clone(),
                        signature: Signature {
                            arguments: term
                                .arguments
                                .iter()
                                .map(|&i| source.terms[i].sort.clone())
                                .collect(),
                            result: term.sort.clone(),
                        },
                    };
                    let next = projection.functions.len();
                    let function = *functions.entry(key.clone()).or_insert_with(|| {
                        projection.functions.push(key);
                        next
                    });
                    if term.arguments.is_empty() {
                        Head::Atom(format!("f{function}"))
                    } else {
                        Head::Function(format!("f{function}"))
                    }
                }
            };
            closed.push(constant);
            projection.free.push(free);
            projection.heads.push(head);
        }
        Ok(projection)
    }

    fn sort(&mut self, sort: &Sort) -> String {
        let next = self.sorts.len() - 2;
        self.sorts
            .entry(sort.clone())
            .or_insert_with(|| format!("u{next}"))
            .clone()
    }

    fn closure(&self, root: usize) -> Result<BTreeSet<usize>> {
        let mut found = BTreeSet::new();
        let mut pending = vec![root];
        while let Some(id) = pending.pop() {
            poll(self.control)?;
            if found.insert(id) {
                pending.extend(&self.source.terms[id].arguments);
            }
        }
        Ok(found)
    }

    fn expression(
        &self,
        id: usize,
        available: &BTreeSet<usize>,
        aliases: &BTreeMap<usize, String>,
    ) -> Result<String> {
        match &self.heads[id] {
            Head::Unused => Err("unused source node reached during emission".into()),
            Head::Atom(atom) => Ok(atom.clone()),
            Head::Apply(head) | Head::Function(head) => {
                let mut text = format!("({head}");
                for child in &self.source.terms[id].arguments {
                    poll(self.control)?;
                    text.push(' ');
                    let argument = aliases.get(child).ok_or("missing child alias")?;
                    let opaque = matches!(&self.heads[id], Head::Function(_));
                    if opaque && self.source.terms[*child].sort == Sort::Bool {
                        text.push_str(&format!("(ite {argument} 1 0)"));
                    } else {
                        text.push_str(argument);
                    }
                }
                text.push(')');
                Ok(text)
            }
            Head::Quantifier(universal, binders) => {
                let mut inner = available.clone();
                let mut text = format!("({} (", if *universal { "forall" } else { "exists" });
                for (id, sort) in binders {
                    poll(self.control)?;
                    inner.insert(*id);
                    text.push_str(&format!(
                        "(b{id} {})",
                        self.sorts.get(sort).ok_or("missing binder sort")?
                    ));
                }
                text.push_str(") ");
                let [body] = self.source.terms[id].arguments.as_slice() else {
                    return Err("quantifier body arity".into());
                };
                text.push_str(&self.scope(*body, &inner, aliases.clone())?);
                text.push(')');
                Ok(text)
            }
        }
    }

    fn scope(
        &self,
        root: usize,
        available: &BTreeSet<usize>,
        mut aliases: BTreeMap<usize, String>,
    ) -> Result<String> {
        let reachable = self.closure(root)?;
        let mut layers = BTreeMap::<usize, Vec<usize>>::new();
        let mut ranks = HashMap::new();
        for id in reachable {
            poll(self.control)?;
            if aliases.contains_key(&id) || !self.free[id].is_subset(available) {
                continue;
            }
            if let Head::Atom(atom) = &self.heads[id] {
                aliases.insert(id, atom.clone());
                ranks.insert(id, 0);
                continue;
            }
            let dependencies = if matches!(self.heads[id], Head::Quantifier(..)) {
                let [body] = self.source.terms[id].arguments.as_slice() else {
                    return Err("quantifier body arity".into());
                };
                self.closure(*body)?
                    .into_iter()
                    .filter(|&child| self.free[child].is_subset(available))
                    .collect::<Vec<_>>()
            } else {
                self.source.terms[id].arguments.clone()
            };
            let rank = dependencies
                .iter()
                .filter_map(|child| ranks.get(child))
                .max()
                .copied()
                .unwrap_or(0)
                + 1;
            ranks.insert(id, rank);
            layers.entry(rank).or_default().push(id);
        }
        let mut text = String::new();
        let count = layers.len();
        for group in layers.into_values() {
            poll(self.control)?;
            text.push_str("(let (");
            for &id in &group {
                poll(self.control)?;
                text.push_str(&format!(
                    "(n{id} {})",
                    self.expression(id, available, &aliases)?
                ));
            }
            text.push_str(") ");
            for id in group {
                poll(self.control)?;
                aliases.insert(id, format!("n{id}"));
            }
        }
        text.push_str(aliases.get(&root).ok_or("root has a free binder")?);
        for _ in 0..count {
            poll(self.control)?;
            text.push(')');
        }
        Ok(text)
    }

    fn emit(&self) -> Result<String> {
        let mut text = match self.arithmetic {
            Arithmetic::Integer => "(set-logic QF_UFLIA)\n",
            Arithmetic::Real => "(set-logic QF_UFLRA)\n",
        }
        .to_owned();
        for id in 0..self.sorts.len() - 2 {
            poll(self.control)?;
            text.push_str(&format!("(declare-sort u{id} 0)\n"));
        }
        for (id, function) in self.functions.iter().enumerate() {
            poll(self.control)?;
            text.push_str(&format!("(declare-fun f{id} ("));
            for sort in &function.signature.arguments {
                poll(self.control)?;
                text.push_str(if *sort == Sort::Bool {
                    self.arithmetic.name()
                } else {
                    self.sorts.get(sort).ok_or("missing function sort")?
                });
                text.push(' ');
            }
            text.push_str(&format!(
                ") {})\n",
                self.sorts
                    .get(&function.signature.result)
                    .ok_or("missing result sort")?
            ));
        }
        for assertion in &self.source.assertions {
            poll(self.control)?;
            text.push_str("(assert ");
            text.push_str(&self.scope(assertion.root, &BTreeSet::new(), BTreeMap::new())?);
            text.push_str(")\n");
        }
        Ok(text)
    }
}
