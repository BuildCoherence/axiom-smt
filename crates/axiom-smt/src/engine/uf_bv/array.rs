//! Arrays on the function route: selects and array equalities are abstracted to fresh constants,
//! and each SAT candidate is checked by following every read through stores whose index differs,
//! selected ite branches and true equalities. A clash yields one lemma per read, built exactly as
//! the reduction checker re-derives it from its schema record.

use std::collections::{HashMap, VecDeque};

use crate::certify::bv_eval::uf::{ArrayKind, ArrayValue, UfNode};
use crate::certify::bv_eval::Value;
use crate::certify::uf_bv::{ArrayRole, Generated, Read, Schema, Step};
use crate::check_control::CheckControl;
use crate::term::{Context, Operator, Sort};

use super::query::Source;
use super::refinement::poll_count;
use super::{equality, model, Error};
use crate::engine::hash::{FxHashMap, FxHashSet};
use crate::engine::ir::{IrArena, IrId};

#[derive(Clone, Copy, Debug)]
pub(super) struct ReadInfo {
    pub(super) read: Read<IrId>,
    /// The array node read from.
    pub(super) base: IrId,
    /// The original index node, for a select or store read.
    pub(super) index: Option<IrId>,
    /// The index's reduced image (the witness itself for a witness read).
    pub(super) image: IrId,
    /// The fresh result constant.
    pub(super) result: IrId,
}

#[derive(Default)]
pub(super) struct Abstraction {
    pub(super) roles: Vec<ArrayRole>,
    pub(super) reads: Vec<ReadInfo>,
    pub(super) stores: FxHashMap<IrId, [IrId; 3]>,
    pub(super) ites: FxHashMap<IrId, [IrId; 3]>,
    pub(super) equalities: FxHashMap<IrId, [IrId; 2]>,
    /// Stores, ites and equalities that have an array node as an operand.
    pub(super) parents: FxHashMap<IrId, Vec<IrId>>,
    pub(super) variables: Vec<IrId>,
    pub(super) generated: Vec<(Generated<IrId>, IrId)>,
}

/// A producer fault a test plants; the reduction checker must refuse each one.
#[cfg(test)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Plant {
    /// An equality's second witness read reuses its first.
    MergedWitnessReads,
    /// An equality's witness reuses a select's result constant.
    WitnessIsSelect,
    /// Each witness read reuses a select of the same side's result constant.
    WitnessReadsAreSelects,
    /// An array equality's leaf reuses a Boolean select's result constant.
    LeafIsSelect,
    /// Both witness reads are taken from the equality's first side.
    WrongSide,
    /// A binary array `distinct` is abstracted as an array equality.
    DistinctAsEqual,
    /// A select off an equality's sides gets a path through that equality's leaf.
    UnanchoredPath,
    /// A read climbs from an ite's else branch through a then step.
    IteSlot,
    /// The witness is one bit narrower than the index sort.
    NarrowWitness,
    /// The witness is an original constant of the index sort.
    WitnessIsOriginal,
}

#[cfg(test)]
thread_local! {
    static PLANT: std::cell::Cell<Option<Plant>> = const { std::cell::Cell::new(None) };
}

#[cfg(test)]
pub(crate) fn plant(fault: Option<Plant>) {
    PLANT.set(fault);
}

#[cfg(test)]
pub(super) fn planted(fault: Plant) -> bool {
    PLANT.get() == Some(fault)
}

fn fresh(
    context: &mut Context,
    arena: &mut IrArena,
    name: &str,
    sort: Sort,
) -> Result<IrId, Error> {
    let declaration = context.declare(name, &[], sort)?;
    Ok(arena.intern_application(declaration, &[], sort, &[])?)
}

fn low_word(arena: &IrArena, node: IrId) -> Option<u64> {
    let bits = arena.bv_constant_bits(node).ok()?;
    Some(
        bits.iter()
            .take(64)
            .rev()
            .fold(0, |n, &bit| (n << 1) | u64::from(bit)),
    )
}

// Filter speculative congruences by the low bits fixed by a stride and
// constant offsets. All actual clashes still go through ordinary refinement.
fn alignment(arena: &IrArena, mut node: IrId) -> Option<(u64, u64)> {
    use crate::engine::ir::{BvKind, IrKind};
    let mut offset = 0u64;
    for _ in 0..8 {
        let view = arena.view(node).ok()?;
        let mut args = view.arguments();
        let a = args.next()?;
        if matches!(view.kind, IrKind::BitVector(BvKind::Extract(_, 0))) {
            node = a;
            continue;
        }
        let b = args.next()?;
        if args.next().is_some() {
            return None;
        }
        let (factor, other) = low_word(arena, a)
            .map(|k| (k, b))
            .or_else(|| low_word(arena, b).map(|k| (k, a)))?;
        match view.kind {
            IrKind::BitVector(BvKind::Add) => {
                offset = offset.wrapping_add(factor);
                node = other;
            }
            IrKind::BitVector(BvKind::Multiply) => {
                let mask = (factor & factor.wrapping_neg()).wrapping_sub(1);
                return Some((mask, offset & mask));
            }
            _ => return None,
        }
    }
    None
}

impl Abstraction {
    pub(super) fn role(&self, sort: Sort) -> Option<ArrayRole> {
        self.roles.iter().copied().find(|role| role.sort == sort)
    }

    /// Classifies one original array node and returns its image: a fresh constant for a select or
    /// an equality, and none for an array-valued node.
    pub(super) fn abstract_node(
        &mut self,
        context: &mut Context,
        arena: &mut IrArena,
        original: IrId,
        node: &crate::certify::bv_eval::uf::ArrayNode,
        arguments: &[IrId],
        map: &HashMap<IrId, IrId>,
    ) -> Result<Option<IrId>, Error> {
        let sort = arena.view(original)?.sort;
        for &argument in arguments {
            let operand = arena.view(argument)?.sort;
            if self.role(operand).is_none() && !map.contains_key(&argument) {
                return Err(Error::MissingNode(argument));
            }
        }
        let image = |id: &IrId| map.get(id).copied().ok_or(Error::MissingNode(*id));
        Ok(match node.kind {
            ArrayKind::Variable => {
                self.variables.push(original);
                None
            }
            ArrayKind::Store => {
                self.stores
                    .insert(original, [arguments[0], arguments[1], arguments[2]]);
                self.parents.entry(arguments[0]).or_default().push(original);
                None
            }
            ArrayKind::Ite => {
                self.ites
                    .insert(original, [arguments[0], arguments[1], arguments[2]]);
                for &branch in &arguments[1..] {
                    self.parents.entry(branch).or_default().push(original);
                }
                None
            }
            ArrayKind::Select => {
                let result = fresh(context, arena, "array-read", sort)?;
                self.reads.push(ReadInfo {
                    read: Read::Select(original),
                    base: arguments[0],
                    index: Some(arguments[1]),
                    image: image(&arguments[1])?,
                    result,
                });
                Some(result)
            }
            ArrayKind::Equal => {
                #[cfg(test)]
                if planted(Plant::LeafIsSelect) {
                    if let Some(read) = self
                        .reads
                        .iter()
                        .find(|read| arena.view(read.result).is_ok_and(|view| view.sort == sort))
                    {
                        let leaf = read.result;
                        self.equalities
                            .insert(original, [arguments[0], arguments[1]]);
                        return Ok(Some(leaf));
                    }
                }
                let leaf = fresh(context, arena, "array-equality", sort)?;
                self.equalities
                    .insert(original, [arguments[0], arguments[1]]);
                for &side in arguments {
                    self.parents.entry(side).or_default().push(original);
                }
                Some(leaf)
            }
        })
    }

    /// One witness and two witness reads per equality, and one read per store at its own index;
    /// every one a fresh constant.
    pub(super) fn generate(
        &mut self,
        context: &mut Context,
        arena: &mut IrArena,
        map: &HashMap<IrId, IrId>,
        control: &CheckControl,
    ) -> Result<(), Error> {
        let mut equalities: Vec<_> = self.equalities.iter().map(|(&k, &v)| (k, v)).collect();
        equalities.sort();
        for (count, (leaf, sides)) in equalities.into_iter().enumerate() {
            poll_count(control, count)?;
            let role = self
                .role(arena.view(sides[0])?.sort)
                .ok_or(Error::InvalidOriginal(leaf))?;
            let witness = fresh(context, arena, "array-witness", role.index)?;
            #[cfg(test)]
            let witness = self.planted_witness(context, arena, role, witness)?;
            self.generated.push((Generated::Witness { leaf }, witness));
            for (side, &base) in sides.iter().enumerate() {
                let result = fresh(context, arena, "array-witness-read", role.element)?;
                #[cfg(test)]
                let (base, result) = self.planted_witness_read(sides, side, base, result);
                self.generated
                    .push((Generated::WitnessRead { leaf, side }, result));
                self.reads.push(ReadInfo {
                    read: Read::Witness { leaf, side },
                    base,
                    index: None,
                    image: witness,
                    result,
                });
            }
        }
        let mut stores: Vec<_> = self.stores.iter().map(|(&k, &v)| (k, v)).collect();
        stores.sort();
        for (count, (store, [_, index, _])) in stores.into_iter().enumerate() {
            poll_count(control, count)?;
            let role = self
                .role(arena.view(store)?.sort)
                .ok_or(Error::InvalidOriginal(store))?;
            let result = fresh(context, arena, "array-store-read", role.element)?;
            self.generated
                .push((Generated::StoreRead { store }, result));
            self.reads.push(ReadInfo {
                read: Read::Store(store),
                base: store,
                index: Some(index),
                image: *map.get(&index).ok_or(Error::MissingNode(index))?,
                result,
            });
        }
        Ok(())
    }

    #[cfg(test)]
    fn planted_witness(
        &self,
        context: &mut Context,
        arena: &mut IrArena,
        role: ArrayRole,
        witness: IrId,
    ) -> Result<IrId, Error> {
        if planted(Plant::WitnessIsSelect) {
            if let Some(read) = self.reads.iter().find(|read| {
                matches!(read.read, Read::Select(_))
                    && arena
                        .view(read.result)
                        .is_ok_and(|view| view.sort == role.index)
            }) {
                return Ok(read.result);
            }
        }
        if planted(Plant::WitnessIsOriginal) {
            if let Some(read) = self.reads.iter().find(|read| {
                read.index.is_some_and(|index| {
                    index == read.image
                        && arena.view(index).is_ok_and(|view| {
                            view.sort == role.index && view.arguments().next().is_none()
                        })
                })
            }) {
                return Ok(read.image);
            }
        }
        if planted(Plant::NarrowWitness) {
            let width = arena.bv_width(witness)?.get();
            if width > 1 {
                let sort = arena.intern_bv_sort(context, width - 1)?;
                return fresh(context, arena, "array-witness", sort);
            }
        }
        Ok(witness)
    }

    #[cfg(test)]
    fn planted_witness_read(
        &self,
        sides: [IrId; 2],
        side: usize,
        base: IrId,
        result: IrId,
    ) -> (IrId, IrId) {
        let previous = self.reads.last().filter(|_| side == 1);
        if planted(Plant::MergedWitnessReads) {
            if let Some(previous) = previous {
                return (base, previous.result);
            }
        }
        if planted(Plant::WitnessReadsAreSelects) {
            if let Some(read) = self
                .reads
                .iter()
                .find(|read| matches!(read.read, Read::Select(_)) && read.base == base)
            {
                return (base, read.result);
            }
        }
        if planted(Plant::WrongSide) {
            return (sides[0], result);
        }
        (base, result)
    }

    fn info(&self, read: Read<IrId>) -> Option<&ReadInfo> {
        self.reads.iter().find(|info| info.read == read)
    }

    /// The schema's lemma node, built exactly as the checker re-derives it.
    pub(super) fn lemma_node(
        &self,
        context: &Context,
        arena: &mut IrArena,
        schema: &Schema<IrId>,
        map: &HashMap<IrId, IrId>,
    ) -> Result<IrId, Error> {
        let boolean = context.bool_sort();
        let image = |id: &IrId| map.get(id).copied().ok_or(Error::MissingNode(*id));
        let mut premises: Vec<IrId> = Vec::new();
        let path = |arena: &mut IrArena,
                    steps: &[Step<IrId>],
                    index: IrId,
                    premises: &mut Vec<IrId>|
         -> Result<(), Error> {
            for step in steps {
                let premise = match *step {
                    Step::StoreDown(store) | Step::StoreUp(store) => {
                        let written = image(&self.stores[&store][1])?;
                        let equal = equality(arena, boolean, written, index)?;
                        arena.intern_ground(Operator::Not, boolean, &[equal])?
                    }
                    Step::IteThen(ite) => image(&self.ites[&ite][0])?,
                    Step::IteElse(ite) => {
                        let condition = image(&self.ites[&ite][0])?;
                        arena.intern_ground(Operator::Not, boolean, &[condition])?
                    }
                    Step::Equal(leaf) => image(&leaf)?,
                };
                premises.push(premise);
            }
            Ok(())
        };
        let read = |read: Read<IrId>| self.info(read).copied().ok_or(Error::NoProgress);
        let conclusion = match schema {
            Schema::Congruence { reads, paths } => {
                let first = read(reads[0])?;
                let second = read(reads[1])?;
                path(arena, &paths[0], first.image, &mut premises)?;
                path(arena, &paths[1], second.image, &mut premises)?;
                if first.image != second.image {
                    premises.push(equality(arena, boolean, first.image, second.image)?);
                }
                equality(arena, boolean, first.result, second.result)?
            }
            Schema::ReadOverWrite {
                read: target,
                path: steps,
            } => {
                let target = read(*target)?;
                path(arena, steps, target.image, &mut premises)?;
                let end = steps
                    .iter()
                    .fold(target.base, |current, step| next(self, current, *step));
                let [_, written, element] = self.stores[&end];
                let written = image(&written)?;
                if written != target.image {
                    premises.push(equality(arena, boolean, target.image, written)?);
                }
                equality(arena, boolean, target.result, image(&element)?)?
            }
            Schema::Extensionality { leaf } => {
                let leaf_image = image(leaf)?;
                premises.push(arena.intern_ground(Operator::Not, boolean, &[leaf_image])?);
                let left = read(Read::Witness {
                    leaf: *leaf,
                    side: 0,
                })?;
                let right = read(Read::Witness {
                    leaf: *leaf,
                    side: 1,
                })?;
                let equal = equality(arena, boolean, left.result, right.result)?;
                arena.intern_ground(Operator::Not, boolean, &[equal])?
            }
        };
        let Some((&first, rest)) = premises.split_first() else {
            return Ok(conclusion);
        };
        let mut antecedent = first;
        for &premise in rest {
            antecedent = arena.intern_ground(Operator::And, boolean, &[antecedent, premise])?;
        }
        Ok(arena.intern_ground(Operator::Implies, boolean, &[antecedent, conclusion])?)
    }

    /// Lemmas that hold without a candidate: each store read is its store's element, and each
    /// false equality makes its witness reads differ.
    pub(super) fn seeds(&self) -> Vec<Schema<IrId>> {
        let mut seeds = Vec::new();
        for (record, _) in &self.generated {
            match *record {
                Generated::StoreRead { store } => seeds.push(Schema::ReadOverWrite {
                    read: Read::Store(store),
                    path: Vec::new(),
                }),
                Generated::Witness { leaf } => seeds.push(Schema::Extensionality { leaf }),
                Generated::WitnessRead { .. } => {}
            }
        }
        #[cfg(test)]
        if planted(Plant::UnanchoredPath) {
            seeds.extend(self.unanchored());
        }
        seeds
    }

    // A symbolic read can collide with a different literal cell in every
    // model. For a dense table with few symbolic reads, cover that small
    // cross product once. Literal pairs cannot need an index search.
    pub(super) fn batch_cells(
        &self,
        arena: &IrArena,
        violations: &mut Vec<Schema<IrId>>,
        control: &CheckControl,
    ) -> Result<(), Error> {
        let mut tables = FxHashSet::default();
        for (i, schema) in violations.iter().enumerate() {
            poll_count(control, i)?;
            if let Schema::Congruence { reads, paths } = schema {
                if paths.iter().all(Vec::is_empty) {
                    if let Some(info) = self.info(reads[0]) {
                        tables.insert(info.base);
                    }
                }
            }
        }
        if tables.is_empty() {
            return Ok(());
        }
        let mut cells = FxHashMap::<IrId, Vec<(Read<IrId>, u64)>>::default();
        let mut symbolic = Vec::new();
        for (i, info) in self.reads.iter().enumerate() {
            poll_count(control, i)?;
            if !tables.contains(&info.base) || !matches!(info.read, Read::Select(_)) {
                continue;
            }
            if let Some(word) = low_word(arena, info.image) {
                cells.entry(info.base).or_default().push((info.read, word));
            } else {
                symbolic.push(info);
            }
        }
        let mut remaining = 1usize << 20;
        for info in symbolic {
            control.poll().map_err(Error::Stopped)?;
            let Some(entries) = cells.get(&info.base).filter(|v| v.len() >= 128) else {
                continue;
            };
            let Ok(width) = arena.bv_width(info.image) else {
                continue;
            };
            let Ok(element) = arena.bv_width(info.result) else {
                continue;
            };
            let bits = width.get() as usize + element.get() as usize;
            let Some(left) = remaining.checked_sub(entries.len().saturating_mul(bits)) else {
                break;
            };
            remaining = left;
            let (mask, residue) = alignment(arena, info.image).unwrap_or_default();
            for (i, &(cell, word)) in entries.iter().enumerate() {
                poll_count(control, i)?;
                if word & mask != residue {
                    continue;
                }
                violations.push(Schema::Congruence {
                    reads: [cell, info.read],
                    paths: Default::default(),
                });
            }
        }
        Ok(())
    }

    /// A congruence between a select off an equality's sides and a select of one side, both
    /// paths through the equality's leaf.
    #[cfg(test)]
    fn unanchored(&self) -> Option<Schema<IrId>> {
        let (&leaf, sides) = self.equalities.iter().next()?;
        let selects = || {
            self.reads
                .iter()
                .filter(|read| matches!(read.read, Read::Select(_)))
        };
        let off = selects().find(|read| !sides.contains(&read.base))?;
        let on = selects().find(|read| read.base == sides[1])?;
        Some(Schema::Congruence {
            reads: [off.read, on.read],
            paths: [vec![Step::Equal(leaf)], vec![Step::Equal(leaf)]],
        })
    }
}

/// The node a step leads to from `current`.
fn next(abstraction: &Abstraction, current: IrId, step: Step<IrId>) -> IrId {
    match step {
        Step::StoreDown(store) => abstraction.stores[&store][0],
        Step::StoreUp(store) => store,
        Step::IteThen(ite) | Step::IteElse(ite) => {
            let branch = abstraction.ites[&ite][if matches!(step, Step::IteThen(_)) {
                1
            } else {
                2
            }];
            if current == ite {
                branch
            } else {
                ite
            }
        }
        Step::Equal(leaf) => {
            let [left, right] = abstraction.equalities[&leaf];
            if current == left {
                right
            } else {
                left
            }
        }
    }
}

/// Candidate values of original scalar nodes and of generated constants.
pub(super) struct Values<'a> {
    pub(super) source: &'a Source,
    pub(super) originals: &'a [Value],
    pub(super) generated: &'a HashMap<IrId, Value>,
}

impl Values<'_> {
    fn original(&self, id: IrId) -> Result<&Value, Error> {
        let position = *self
            .source
            .positions
            .get(&id)
            .ok_or(Error::MissingNode(id))?;
        self.originals
            .get(position as usize)
            .ok_or(Error::MissingNode(id))
    }

    fn read_index(&self, info: &ReadInfo) -> Result<Value, Error> {
        match info.index {
            Some(index) => self.original(index).cloned(),
            None => self.reduced(info.image),
        }
    }

    fn read_result(&self, info: &ReadInfo) -> Result<Value, Error> {
        match info.read {
            Read::Select(select) => self.original(select).cloned(),
            Read::Witness { .. } | Read::Store(_) => self.reduced(info.result),
        }
    }

    fn reduced(&self, id: IrId) -> Result<Value, Error> {
        self.generated
            .get(&id)
            .cloned()
            .ok_or(Error::MissingNode(id))
    }
}

/// Each (node, index) a read reached, the index by its position among the distinct read
/// indices, with the first read there and the value it read.
type Reached = FxHashMap<(IrId, usize), (usize, Value)>;

/// Each node one read's search reached after its base, with the node and step it came from.
type Links = FxHashMap<IrId, (IrId, Step<IrId>)>;

/// The steps of a read's search from its base to `node`, by following the links back.
fn path(links: &Links, mut node: IrId) -> Vec<Step<IrId>> {
    let mut steps = Vec::new();
    while let Some(&(previous, step)) = links.get(&node) {
        steps.push(step);
        node = previous;
    }
    steps.reverse();
    steps
}

pub(super) struct Check {
    pub(super) violations: Vec<Schema<IrId>>,
    /// Each array constant's rows, from the reads that reach it.
    pub(super) rows: HashMap<IrId, Vec<(Value, Value)>>,
}

/// Follows every read from its base through the edges the candidate makes valid for its index;
/// a read whose value disagrees with a store's element at an equal index, or with another read
/// at one node and index, yields one lemma.
pub(super) fn check(
    abstraction: &Abstraction,
    values: &Values<'_>,
    control: &CheckControl,
) -> Result<Check, Error> {
    let truth =
        |id: IrId| -> Result<bool, Error> { Ok(values.original(id)? == &Value::Bool(true)) };
    let mut table = Reached::default();
    // The distinct read indices, each once, so the table hashes positions rather than values.
    let mut indices = FxHashMap::<Value, usize>::default();
    let mut index_values = Vec::new();
    // Each read's search, kept so that a later read's clash can name the earlier read's path;
    // paths are built only for the clashes found.
    let mut searches: Vec<Links> = Vec::with_capacity(abstraction.reads.len());
    let mut violations = Vec::new();
    let mut work = 0usize;
    for (position, info) in abstraction.reads.iter().enumerate() {
        let index = values.read_index(info)?;
        let result = values.read_result(info)?;
        let key = match indices.get(&index) {
            Some(&key) => key,
            None => {
                indices.insert(index.clone(), index_values.len());
                index_values.push(index.clone());
                index_values.len() - 1
            }
        };
        let mut visited = FxHashSet::default();
        let mut links = Links::default();
        let mut queue = VecDeque::from([info.base]);
        visited.insert(info.base);
        'read: while let Some(node) = queue.pop_front() {
            poll_count(control, work)?;
            work = work.wrapping_add(1);
            let mut edges: Vec<Step<IrId>> = Vec::new();
            if let Some(&[array, written, element]) = abstraction.stores.get(&node) {
                if values.original(written)? == &index {
                    if values.original(element)? != &result {
                        violations.push(Schema::ReadOverWrite {
                            read: info.read,
                            path: path(&links, node),
                        });
                        break 'read;
                    }
                } else if abstraction.stores.contains_key(&node) && array != node {
                    edges.push(Step::StoreDown(node));
                }
            }
            if let Some(&[condition, _, _]) = abstraction.ites.get(&node) {
                edges.push(if truth(condition)? {
                    Step::IteThen(node)
                } else {
                    Step::IteElse(node)
                });
            }
            // With stores alone each read follows one chain to either
            // its last matching write or a base cell. Every other read
            // sharing that cell reaches it independently. Walking up to
            // unrelated stores would repeat whole subtrees per index.
            let parents = if abstraction.equalities.is_empty() && abstraction.ites.is_empty() {
                None
            } else {
                abstraction.parents.get(&node)
            };
            for &parent in parents.into_iter().flatten() {
                if let Some(&[array, written, _]) = abstraction.stores.get(&parent) {
                    if array == node && values.original(written)? != &index {
                        edges.push(Step::StoreUp(parent));
                    }
                } else if let Some(&[condition, then, other]) = abstraction.ites.get(&parent) {
                    let chosen = truth(condition)?;
                    if chosen && then == node {
                        edges.push(Step::IteThen(parent));
                    } else if !chosen && other == node {
                        edges.push(Step::IteElse(parent));
                    }
                    #[cfg(test)]
                    if planted(Plant::IteSlot) && chosen && other == node && then != node {
                        edges.push(Step::IteThen(parent));
                    }
                } else if abstraction.equalities.contains_key(&parent) && truth(parent)? {
                    edges.push(Step::Equal(parent));
                }
            }
            match table.get(&(node, key)) {
                Some((other, value)) if value != &result => {
                    let earlier = searches.get(*other).ok_or(Error::MissingNode(node))?;
                    violations.push(Schema::Congruence {
                        reads: [abstraction.reads[*other].read, info.read],
                        paths: [path(earlier, node), path(&links, node)],
                    });
                    break 'read;
                }
                Some(_) => {}
                None => {
                    table.insert((node, key), (position, result.clone()));
                }
            }
            for step in edges {
                let target = next(abstraction, node, step);
                if visited.insert(target) {
                    links.insert(target, (node, step));
                    queue.push_back(target);
                }
            }
        }
        searches.push(links);
    }
    let mut rows: HashMap<IrId, Vec<(Value, Value)>> = HashMap::new();
    for &variable in &abstraction.variables {
        rows.insert(variable, Vec::new());
    }
    for ((node, key), (_, value)) in table {
        if let Some(entries) = rows.get_mut(&node) {
            entries.push((index_values[key].clone(), value));
        }
    }
    Ok(Check { violations, rows })
}

/// The array constants of a consistent candidate, typed zero outside the rows read.
pub(super) fn lift(
    source: &Source,
    rows: HashMap<IrId, Vec<(Value, Value)>>,
) -> Result<Vec<Option<ArrayValue>>, Error> {
    let mut arrays = vec![None; source.query.nodes.len()];
    for (variable, entries) in rows {
        let position = *source
            .positions
            .get(&variable)
            .ok_or(Error::MissingNode(variable))? as usize;
        let UfNode::Array(node) = &source.query.nodes[position] else {
            return Err(Error::InvalidOriginal(variable));
        };
        let default = model::zero(node.sort.element)?;
        let mut value = ArrayValue {
            default: default.clone(),
            rows: HashMap::new(),
        };
        for (index, element) in entries {
            if element != default {
                value.rows.insert(index, element);
            }
        }
        arrays[position] = Some(value);
    }
    Ok(arrays)
}
