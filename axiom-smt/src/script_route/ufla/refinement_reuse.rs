//! Reusable theory requests; each check derives their clauses with a fresh witness registry.

use std::collections::HashMap;

use super::super::super::arithmetic::IncrementalPreparation;
use super::super::term::{Arena, Head, Signature};
use super::{kernel, CheckControl, Id, LemmaRecord, Node, Script, Sort, Terms};
use crate::check_control::StopReason;

pub(crate) struct Reuse {
    pub(super) arithmetic: IncrementalPreparation,
    frozen: Option<Frozen>,
    pending: Option<Pending>,
}

struct Pending {
    source_nodes: usize,
    records: Vec<LemmaRecord>,
    witnesses: kernel::Witnesses,
    discovery: Vec<Id>,
}

struct Frozen {
    arena: Arena,
    pending: Pending,
    functions: HashMap<String, Signature>,
}

pub(super) struct Seed {
    pub(super) records: Vec<LemmaRecord>,
    pub(super) clauses: Vec<Id>,
    pub(super) recorded: Vec<Id>,
    pub(super) discovery: Vec<Id>,
    pub(super) witnesses: kernel::Witnesses,
}

impl Reuse {
    pub(crate) fn new() -> Self {
        Self {
            arithmetic: IncrementalPreparation::new(),
            frozen: None,
            pending: None,
        }
    }

    pub(crate) fn retain_scope(&mut self, generations: &[std::rc::Rc<()>], assertions: usize) {
        self.arithmetic.retain_scope(generations, assertions);
    }

    pub(crate) fn clear_pending(&mut self) {
        self.pending = None;
    }

    pub(super) fn finish(
        &mut self,
        source_nodes: usize,
        records: Vec<LemmaRecord>,
        witnesses: kernel::Witnesses,
        discovery: Vec<Id>,
    ) {
        self.pending = Some(Pending {
            source_nodes,
            records,
            witnesses,
            discovery,
        });
    }

    pub(super) fn discard_instances(&mut self) {
        self.frozen = None;
        self.pending = None;
    }

    pub(crate) fn commit(&mut self, script: Script) {
        let Some(pending) = self.pending.take() else {
            return;
        };
        let bound = super::lemma_limit(pending.source_nodes);
        if pending.records.is_empty() || pending.records.len() > bound || script.arena.len() > bound
        {
            self.frozen = None;
            return;
        }
        self.frozen = Some(Frozen {
            arena: script.arena,
            pending,
            functions: script.functions,
        });
    }

    pub(super) fn seed(
        &mut self,
        script: &mut Script,
        control: &CheckControl,
    ) -> Result<Option<Seed>, StopReason> {
        self.pending = None;
        let Some(frozen) = self.frozen.take() else {
            return Ok(None);
        };
        let start = script.arena.len();
        match import(&frozen, script, control) {
            Ok(seed) => {
                if seed.records.is_empty() {
                    script.arena.truncate(start);
                    Ok(None)
                } else {
                    self.frozen = Some(frozen);
                    Ok(Some(seed))
                }
            }
            Err(failure) => {
                script.arena.truncate(start);
                match failure {
                    Failure::Invalid => Ok(None),
                    Failure::Stopped(reason) => Err(reason),
                }
            }
        }
    }
}

enum Failure {
    Invalid,
    Stopped(StopReason),
}

fn import(frozen: &Frozen, script: &mut Script, control: &CheckControl) -> Result<Seed, Failure> {
    if frozen.pending.source_nodes > frozen.arena.len() {
        return Err(Failure::Invalid);
    }
    if frozen.functions.len() != script.functions.len()
        || frozen.functions.iter().any(|(name, previous)| {
            script.functions.get(name).is_none_or(|current| {
                previous.arguments != current.arguments || previous.result != current.result
            })
        })
    {
        return Err(Failure::Invalid);
    }
    let mut live = vec![false; script.arena.len()];
    let mut pending = script.roots.clone();
    while let Some(id) = pending.pop() {
        control.poll().map_err(Failure::Stopped)?;
        let slot = live.get_mut(id as usize).ok_or(Failure::Invalid)?;
        if std::mem::replace(slot, true) {
            continue;
        }
        if let Node::App(_, arguments) = &script.arena.get(id).ok_or(Failure::Invalid)?.0 {
            pending.extend(arguments);
        }
    }
    let mut prefix = 0;
    for id in 0..frozen.pending.source_nodes.min(script.arena.len()) {
        control.poll().map_err(Failure::Stopped)?;
        if frozen.arena.get(id as Id) != script.arena.get(id as Id) {
            break;
        }
        prefix += 1;
    }
    let mut terms = Importer {
        old: &frozen.arena,
        current: &mut script.arena,
        source_nodes: frozen.pending.source_nodes,
        prefix,
        live: &live,
        memo: vec![None; frozen.arena.len()],
        fresh: HashMap::new(),
        control,
    };
    let mut seed = Seed {
        records: Vec::new(),
        clauses: Vec::new(),
        recorded: Vec::new(),
        discovery: Vec::new(),
        witnesses: kernel::Witnesses::default(),
    };
    for &record in &frozen.pending.records {
        control.poll().map_err(Failure::Stopped)?;
        let Some(mapped) = terms.record(record)? else {
            continue;
        };
        let mut view = Terms {
            arena: &mut *terms.current,
            functions: &script.functions,
        };
        let clauses =
            kernel::derive(&mut view, &mut seed.witnesses, mapped).map_err(|_| Failure::Invalid)?;
        if matches!(mapped, LemmaRecord::Congruence { .. }) {
            seed.recorded.extend(clauses.iter().copied());
        }
        if let (
            LemmaRecord::Extensionality { left, right },
            LemmaRecord::Extensionality {
                left: new_left,
                right: new_right,
            },
        ) = (record, mapped)
        {
            let old = frozen
                .pending
                .witnesses
                .lookup(left, right)
                .ok_or(Failure::Invalid)?;
            let new = seed
                .witnesses
                .lookup(new_left, new_right)
                .ok_or(Failure::Invalid)?;
            if terms
                .fresh
                .insert(old, new)
                .is_some_and(|previous| previous != new)
            {
                return Err(Failure::Invalid);
            }
        }
        seed.records.push(mapped);
        seed.clauses.extend(clauses);
    }
    for &hint in &frozen.pending.discovery {
        if let Some(hint) = terms.term(hint)? {
            seed.discovery.push(hint);
        }
    }
    if seed.discovery.is_empty()
        && seed
            .records
            .iter()
            .any(|record| !matches!(record, LemmaRecord::Congruence { .. }))
    {
        seed.records.clear();
        seed.clauses.clear();
        seed.recorded.clear();
    }
    let mut view = Terms {
        arena: terms.current,
        functions: &script.functions,
    };
    kernel::admit(&mut view, &seed.records, &seed.clauses).map_err(|_| Failure::Invalid)?;
    Ok(seed)
}

struct Importer<'a> {
    old: &'a Arena,
    current: &'a mut Arena,
    source_nodes: usize,
    prefix: usize,
    live: &'a [bool],
    memo: Vec<Option<Option<Id>>>,
    fresh: HashMap<u32, u32>,
    control: &'a CheckControl,
}

impl Importer<'_> {
    fn record(&mut self, record: LemmaRecord) -> Result<Option<LemmaRecord>, Failure> {
        Ok(match record {
            LemmaRecord::Congruence { first, second } => self
                .term(first)?
                .zip(self.term(second)?)
                .map(|(first, second)| LemmaRecord::Congruence { first, second }),
            LemmaRecord::RowHit { read } => {
                self.term(read)?.map(|read| LemmaRecord::RowHit { read })
            }
            LemmaRecord::RowMiss { read } => {
                self.term(read)?.map(|read| LemmaRecord::RowMiss { read })
            }
            LemmaRecord::ReadCongruence { first, second } => self
                .term(first)?
                .zip(self.term(second)?)
                .map(|(first, second)| LemmaRecord::ReadCongruence { first, second }),
            LemmaRecord::ArrayEqualityOrientation { equality } => self
                .term(equality)?
                .map(|equality| LemmaRecord::ArrayEqualityOrientation { equality }),
            LemmaRecord::Extensionality { left, right } => self
                .term(left)?
                .zip(self.term(right)?)
                .map(|(left, right)| LemmaRecord::Extensionality { left, right }),
        })
    }

    fn term(&mut self, root: Id) -> Result<Option<Id>, Failure> {
        let mut pending = vec![(root, false)];
        while let Some((id, finish)) = pending.pop() {
            self.control.poll().map_err(Failure::Stopped)?;
            let (node, sort) = self.old.get(id).ok_or(Failure::Invalid)?;
            let slot = self.memo.get(id as usize).ok_or(Failure::Invalid)?;
            if slot.is_some() {
                continue;
            }
            if (id as usize) < self.source_nodes {
                self.memo[id as usize] =
                    Some(((id as usize) < self.prefix && self.live[id as usize]).then_some(id));
                continue;
            }
            let value = match node {
                Node::Fresh(number) if *sort == Sort::Int => self
                    .fresh
                    .get(number)
                    .copied()
                    .map(|number| self.current.intern(Node::Fresh(number), Sort::Int)),
                Node::Bool(value) if *sort == Sort::Bool => {
                    Some(self.current.intern(Node::Bool(*value), Sort::Bool))
                }
                Node::App(Head::Symbol(head), arguments)
                    if matches!(head.as_str(), "select" | "=" | "not" | "and" | "or" | "=>") =>
                {
                    if arguments.iter().any(|&child| child >= id) {
                        return Err(Failure::Invalid);
                    }
                    if !finish {
                        pending.push((id, true));
                        pending.extend(arguments.iter().rev().map(|&child| (child, false)));
                        continue;
                    }
                    let mapped = arguments
                        .iter()
                        .map(|&child| {
                            self.memo
                                .get(child as usize)
                                .copied()
                                .flatten()
                                .ok_or(Failure::Invalid)
                        })
                        .collect::<Result<Option<Vec<_>>, _>>()?;
                    match mapped {
                        None => None,
                        Some(arguments) => {
                            let sorts = arguments
                                .iter()
                                .map(|&child| {
                                    self.current
                                        .get(child)
                                        .map(|(_, sort)| sort)
                                        .ok_or(Failure::Invalid)
                                })
                                .collect::<Result<Vec<_>, _>>()?;
                            let expected = match (head.as_str(), sorts.as_slice()) {
                                ("select", [array, Sort::Int]) => {
                                    array.element().cloned().ok_or(Failure::Invalid)?
                                }
                                ("=", [left, right]) if left == right => Sort::Bool,
                                ("not", [Sort::Bool]) | ("=>", [Sort::Bool, Sort::Bool]) => {
                                    Sort::Bool
                                }
                                ("and" | "or", sorts)
                                    if sorts.iter().all(|sort| **sort == Sort::Bool) =>
                                {
                                    Sort::Bool
                                }
                                _ => return Err(Failure::Invalid),
                            };
                            if expected != *sort {
                                return Err(Failure::Invalid);
                            }
                            let node = Node::App(head.clone().into(), arguments);
                            if let Some(existing) = self.current.lookup(&node) {
                                if self.current.get(existing).ok_or(Failure::Invalid)?.1 != expected
                                {
                                    return Err(Failure::Invalid);
                                }
                                Some(existing)
                            } else {
                                Some(self.current.intern(node, expected))
                            }
                        }
                    }
                }
                _ => return Err(Failure::Invalid),
            };
            self.memo[id as usize] = Some(value);
        }
        self.memo
            .get(root as usize)
            .copied()
            .flatten()
            .ok_or(Failure::Invalid)
    }
}

#[cfg(test)]
#[path = "refinement_reuse_tests.rs"]
mod tests;
