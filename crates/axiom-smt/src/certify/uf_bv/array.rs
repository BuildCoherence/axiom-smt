//! Array records of a reduction and the schema checks of their lemmas.
//!
//! Selects and array equalities map to fresh constants like function applications; array-sorted
//! nodes have no image. Generated constants (extensionality witnesses, their two reads, and one
//! read per store at its own index) are fresh against the originals and against every other
//! generated or replacement constant. Each array lemma is re-derived from its schema record: the
//! premises from the steps of its paths, checked slot by slot against the original DAG, and the
//! conclusion from its reads; the submitted node must be exactly that derivation.

use super::*;

/// An array sort with its select and store declarations.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct ArrayRole {
    pub(crate) sort: Sort,
    pub(crate) index: Sort,
    pub(crate) element: Sort,
    pub(crate) select: Declaration,
    pub(crate) store: Declaration,
}

/// A generated constant's role.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub(crate) enum Generated<I> {
    /// The extensionality index of an array equality.
    Witness { leaf: I },
    /// The read of the equality's `side` child at its witness.
    WitnessRead { leaf: I, side: usize },
    /// The read of a store at its own index.
    StoreRead { store: I },
}

/// A read named by a lemma: an original select, a witness read, or a store read.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub(crate) enum Read<I> {
    Select(I),
    Witness { leaf: I, side: usize },
    Store(I),
}

/// One step of a path between array nodes of the original DAG.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub(crate) enum Step<I> {
    /// From a store to its array child; premise: the store's index differs from the read's.
    StoreDown(I),
    /// From a store's array child to the store; premise as for `StoreDown`.
    StoreUp(I),
    /// Between an array ite and its then branch; premise: the condition.
    IteThen(I),
    /// Between an array ite and its else branch; premise: the negated condition.
    IteElse(I),
    /// Between the two sides of an array equality; premise: its leaf.
    Equal(I),
}

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub(crate) enum Schema<I> {
    /// Paths from both reads' bases end at one node, and equal indices give equal reads.
    Congruence {
        reads: [Read<I>; 2],
        paths: [Vec<Step<I>>; 2],
    },
    /// A path from the read's base ends at a store; an equal index reads its element.
    ReadOverWrite { read: Read<I>, path: Vec<Step<I>> },
    /// A false equality leaf makes the two witness reads differ.
    Extensionality { leaf: I },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct ArrayLemma<I> {
    pub(crate) schema: Schema<I>,
    pub(crate) node: I,
}

pub(crate) struct Arrays<'a, I> {
    pub(crate) roles: &'a [ArrayRole],
    pub(crate) generated: &'a [(Generated<I>, I)],
    pub(crate) lemmas: &'a [ArrayLemma<I>],
}

impl<I> Arrays<'_, I> {
    pub(crate) const fn none() -> Self {
        Self {
            roles: &[],
            generated: &[],
            lemmas: &[],
        }
    }
}

/// A premise of an array lemma, over reduced nodes.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Premise<I> {
    Equal(I, I),
    NotEqual(I, I),
    Holds(I),
    Fails(I),
}

/// How an original array operation was classified while the originals were walked.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum ArrayOperation {
    Select(ArrayRole),
    Store(ArrayRole),
    /// An equality of two arrays of this role's sort.
    Equal(ArrayRole),
    /// An ite over arrays of this role's sort.
    Ite(ArrayRole),
    Variable(ArrayRole),
}

pub(crate) struct ArrayIndex<V: ReductionView> {
    pub(crate) operations: HashMap<V::Id, (ArrayOperation, Vec<V::Id>)>,
}

/// A read's base array node, its index image and its result constant.
type ReadParts<V> = (
    <V as ReductionView>::Id,
    <V as ReductionView>::Id,
    <V as ReductionView>::Id,
);

pub(crate) struct GeneratedIndex<V: ReductionView> {
    witnesses: HashMap<V::Id, V::Id>,
    witness_reads: HashMap<(V::Id, usize), V::Id>,
    store_reads: HashMap<V::Id, V::Id>,
}

impl<V: ReductionView> Checker<'_, V> {
    pub(crate) fn array_role(&self, sort: Sort) -> Option<ArrayRole> {
        self.roles.iter().copied().find(|role| role.sort == sort)
    }

    pub(crate) fn role_declaration(&self, declaration: Declaration) -> Option<(bool, ArrayRole)> {
        self.roles.iter().copied().find_map(|role| {
            if role.select == declaration {
                Some((false, role))
            } else if role.store == declaration {
                Some((true, role))
            } else {
                None
            }
        })
    }

    /// Each role has a select `(array, index) -> element` and a store `(array, index, element)
    /// -> array` over Boolean or bit-vector index and element sorts, and no two roles share a
    /// sort or declaration.
    // The copy keeps the measured release bytes; the slice could be iterated in place.
    #[allow(clippy::unnecessary_to_owned)]
    pub(crate) fn check_roles(&mut self) -> CheckResult<V, ()> {
        let mut sorts = HashSet::default();
        let mut declarations = HashSet::default();
        for role in self.roles.to_vec() {
            self.visit(CheckOperation::OriginalTraversal)?;
            for scalar in [role.index, role.element] {
                if !matches!(
                    self.context.sort_descriptor(scalar)?,
                    SortDescriptor::Boolean | SortDescriptor::BitVector(_)
                ) {
                    return Err(CheckError::UnsupportedSort(scalar));
                }
            }
            let select = self.context.declaration(role.select)?;
            let store = self.context.declaration(role.store)?;
            if !sorts.insert(role.sort)
                || !declarations.insert(role.select)
                || !declarations.insert(role.store)
                || select.arguments != [role.sort, role.index]
                || select.result != role.element
                || store.arguments != [role.sort, role.index, role.element]
                || store.result != role.sort
            {
                return Err(CheckError::UnsupportedSort(role.sort));
            }
        }
        Ok(())
    }

    /// Classifies an original node over arrays, or `None` for a scalar node over scalars.
    pub(crate) fn array_operation(
        &mut self,
        id: V::Id,
        kind: NodeKind<V::BvTag>,
        sort: Sort,
        arguments: &[V::Id],
    ) -> CheckResult<V, Option<ArrayOperation>> {
        if self.roles.is_empty() {
            return Ok(None);
        }
        let mut argument_roles = Vec::with_capacity(arguments.len());
        for &argument in arguments {
            let (_, argument_sort, _) = self.node(argument, CheckOperation::OriginalTraversal)?;
            argument_roles.push(self.array_role(argument_sort));
        }
        let own = self.array_role(sort);
        Ok(match kind {
            NodeKind::Ground(Operator::Apply(declaration)) => {
                match (self.role_declaration(declaration), own) {
                    (Some((false, role)), None) if argument_roles[0] == Some(role) => {
                        Some(ArrayOperation::Select(role))
                    }
                    (Some((true, role)), Some(result))
                        if result == role && argument_roles[0] == Some(role) =>
                    {
                        Some(ArrayOperation::Store(role))
                    }
                    (None, Some(role)) if arguments.is_empty() => {
                        Some(ArrayOperation::Variable(role))
                    }
                    (None, None) if argument_roles.iter().all(Option::is_none) => None,
                    _ => return Err(CheckError::UnsupportedNode(id)),
                }
            }
            NodeKind::Ground(Operator::Equal) => match argument_roles.as_slice() {
                [Some(left), Some(right)] if left == right => Some(ArrayOperation::Equal(*left)),
                [None, None] => None,
                _ => return Err(CheckError::UnsupportedNode(id)),
            },
            NodeKind::Ground(Operator::Ite) => match (own, argument_roles.as_slice()) {
                (Some(role), [None, Some(then), Some(other)])
                    if *then == role && *other == role =>
                {
                    Some(ArrayOperation::Ite(role))
                }
                (None, _) if argument_roles.iter().all(Option::is_none) => None,
                _ => return Err(CheckError::UnsupportedNode(id)),
            },
            // An array distinct has no checker rule, so it is refused.
            _ if own.is_some() || argument_roles.iter().any(Option::is_some) => {
                return Err(CheckError::UnsupportedNode(id))
            }
            _ => None,
        })
    }

    /// Every generated constant is a nullary application of a declaration that no original and
    /// no other generated or replacement constant uses, with the sort its record requires.
    pub(crate) fn generated(
        &mut self,
        records: &[(Generated<V::Id>, V::Id)],
        operations: &ArrayIndex<V>,
        declarations: &HashSet<Declaration>,
        fresh: &mut HashSet<Declaration>,
    ) -> CheckResult<V, GeneratedIndex<V>> {
        let mut index = GeneratedIndex {
            witnesses: HashMap::default(),
            witness_reads: HashMap::default(),
            store_reads: HashMap::default(),
        };
        for (position, &(record, node)) in records.iter().enumerate() {
            let (kind, sort, arguments) = self.node(node, CheckOperation::Binding)?;
            let NodeKind::Ground(Operator::Apply(declaration)) = kind else {
                return Err(CheckError::ArrayRecord(position));
            };
            let signature = self.context.declaration(declaration)?;
            if !arguments.is_empty() || !signature.arguments.is_empty() || signature.result != sort
            {
                return Err(CheckError::ArrayRecord(position));
            }
            if declarations.contains(&declaration) {
                return Err(CheckError::OriginalDeclarationReused(declaration));
            }
            if !fresh.insert(declaration) {
                return Err(CheckError::SharedResult(declaration));
            }
            let role_of = |id: V::Id, expected: fn(ArrayOperation) -> Option<ArrayRole>| {
                operations
                    .operations
                    .get(&id)
                    .and_then(|(operation, _)| expected(*operation))
            };
            let (wanted, inserted) = match record {
                Generated::Witness { leaf } => {
                    let role = role_of(leaf, |operation| match operation {
                        ArrayOperation::Equal(role) => Some(role),
                        _ => None,
                    });
                    let inserted = index.witnesses.insert(leaf, node).is_none();
                    (role.map(|role| role.index), inserted)
                }
                Generated::WitnessRead { leaf, side } => {
                    let role = role_of(leaf, |operation| match operation {
                        ArrayOperation::Equal(role) => Some(role),
                        _ => None,
                    })
                    .filter(|_| side < 2 && index.witnesses.contains_key(&leaf));
                    let inserted = index.witness_reads.insert((leaf, side), node).is_none();
                    (role.map(|role| role.element), inserted)
                }
                Generated::StoreRead { store } => {
                    let role = role_of(store, |operation| match operation {
                        ArrayOperation::Store(role) => Some(role),
                        _ => None,
                    });
                    let inserted = index.store_reads.insert(store, node).is_none();
                    (role.map(|role| role.element), inserted)
                }
            };
            let Some(wanted) = wanted.filter(|_| inserted) else {
                return Err(CheckError::ArrayRecord(position));
            };
            // The witness has the role's index sort and a read its element sort, as descriptors.
            if self.context.sort_descriptor(wanted)? != self.context.sort_descriptor(sort)? {
                return Err(CheckError::ArrayRecord(position));
            }
        }
        Ok(index)
    }

    fn equality_node(&mut self, id: V::Id, left: V::Id, right: V::Id) -> CheckResult<V, bool> {
        let (kind, sort, arguments) = self.node(id, CheckOperation::Lemma)?;
        Ok(kind == NodeKind::Ground(Operator::Equal)
            && sort == self.context.bool_sort()
            && arguments == [left, right])
    }

    fn negation(&mut self, id: V::Id) -> CheckResult<V, Option<V::Id>> {
        let (kind, sort, arguments) = self.node(id, CheckOperation::Lemma)?;
        Ok((kind == NodeKind::Ground(Operator::Not)
            && sort == self.context.bool_sort()
            && arguments.len() == 1)
            .then(|| arguments[0]))
    }

    fn premise(&mut self, id: V::Id, premise: Premise<V::Id>) -> CheckResult<V, bool> {
        match premise {
            Premise::Equal(left, right) => self.equality_node(id, left, right),
            Premise::NotEqual(left, right) => match self.negation(id)? {
                Some(inner) => self.equality_node(inner, left, right),
                None => Ok(false),
            },
            Premise::Holds(literal) => Ok(id == literal),
            Premise::Fails(literal) => Ok(self.negation(id)? == Some(literal)),
        }
    }

    /// The lemma node is the conclusion when there are no premises, and otherwise an implication
    /// from the premises, conjoined left to right, to the conclusion.
    fn derivation(
        &mut self,
        node: V::Id,
        premises: &[Premise<V::Id>],
        conclusion: Premise<V::Id>,
        position: usize,
    ) -> CheckResult<V, ()> {
        let wrong = || CheckError::ArraySchema(position);
        let Some((last, earlier)) = premises.split_last() else {
            return if self.premise(node, conclusion)? {
                Ok(())
            } else {
                Err(wrong())
            };
        };
        let (kind, sort, arguments) = self.node(node, CheckOperation::Lemma)?;
        if kind != NodeKind::Ground(Operator::Implies)
            || sort != self.context.bool_sort()
            || arguments.len() != 2
            || !self.premise(arguments[1], conclusion)?
        {
            return Err(wrong());
        }
        let mut antecedent = arguments[0];
        let mut expected = *last;
        for &next in earlier.iter().rev() {
            let (kind, _, arguments) = self.node(antecedent, CheckOperation::Lemma)?;
            if kind != NodeKind::Ground(Operator::And)
                || arguments.len() != 2
                || !self.premise(arguments[1], expected)?
            {
                return Err(wrong());
            }
            antecedent = arguments[0];
            expected = next;
        }
        if self.premise(antecedent, expected)? {
            Ok(())
        } else {
            Err(wrong())
        }
    }

    /// A read's base array node, its index image and its result constant.
    fn read(
        &self,
        read: Read<V::Id>,
        operations: &ArrayIndex<V>,
        generated: &GeneratedIndex<V>,
        mapping: &HashMap<V::Id, V::Id>,
        position: usize,
    ) -> CheckResult<V, ReadParts<V>> {
        let wrong = || CheckError::ArraySchema(position);
        let operation = |id: V::Id| operations.operations.get(&id).ok_or_else(wrong);
        match read {
            Read::Select(select) => match operation(select)? {
                (ArrayOperation::Select(_), arguments) => Ok((
                    arguments[0],
                    *mapping.get(&arguments[1]).ok_or_else(wrong)?,
                    *mapping.get(&select).ok_or_else(wrong)?,
                )),
                _ => Err(wrong()),
            },
            Read::Witness { leaf, side } => match operation(leaf)? {
                (ArrayOperation::Equal(_), arguments) if side < 2 => Ok((
                    arguments[side],
                    *generated.witnesses.get(&leaf).ok_or_else(wrong)?,
                    *generated
                        .witness_reads
                        .get(&(leaf, side))
                        .ok_or_else(wrong)?,
                )),
                _ => Err(wrong()),
            },
            Read::Store(store) => match operation(store)? {
                (ArrayOperation::Store(_), arguments) => Ok((
                    store,
                    *mapping.get(&arguments[1]).ok_or_else(wrong)?,
                    *generated.store_reads.get(&store).ok_or_else(wrong)?,
                )),
                _ => Err(wrong()),
            },
        }
    }

    /// Walks a path from `start`, each step checked by slot against the original DAG, adding each
    /// step's premise for the read index image `index`; returns the end node.
    #[allow(clippy::too_many_arguments)]
    fn path(
        &mut self,
        start: V::Id,
        steps: &[Step<V::Id>],
        index: V::Id,
        operations: &ArrayIndex<V>,
        mapping: &HashMap<V::Id, V::Id>,
        premises: &mut Vec<Premise<V::Id>>,
        position: usize,
    ) -> CheckResult<V, V::Id> {
        let wrong = || CheckError::ArraySchema(position);
        let mut current = start;
        for &step in steps {
            self.visit(CheckOperation::Lemma)?;
            let node = match step {
                Step::StoreDown(node)
                | Step::StoreUp(node)
                | Step::IteThen(node)
                | Step::IteElse(node)
                | Step::Equal(node) => node,
            };
            let (operation, arguments) = operations.operations.get(&node).ok_or_else(wrong)?;
            let image = |id: &V::Id| mapping.get(id).copied().ok_or_else(wrong);
            current = match (step, operation) {
                (Step::StoreDown(_), ArrayOperation::Store(_)) if current == node => {
                    premises.push(Premise::NotEqual(image(&arguments[1])?, index));
                    arguments[0]
                }
                (Step::StoreUp(_), ArrayOperation::Store(_)) if current == arguments[0] => {
                    premises.push(Premise::NotEqual(image(&arguments[1])?, index));
                    node
                }
                (Step::IteThen(_) | Step::IteElse(_), ArrayOperation::Ite(_)) => {
                    let (branch, premise) = if matches!(step, Step::IteThen(_)) {
                        (arguments[1], Premise::Holds(image(&arguments[0])?))
                    } else {
                        (arguments[2], Premise::Fails(image(&arguments[0])?))
                    };
                    premises.push(premise);
                    if current == node {
                        branch
                    } else if current == branch {
                        node
                    } else {
                        return Err(wrong());
                    }
                }
                (Step::Equal(_), ArrayOperation::Equal(_)) => {
                    premises.push(Premise::Holds(image(&node)?));
                    if current == arguments[0] {
                        arguments[1]
                    } else if current == arguments[1] {
                        arguments[0]
                    } else {
                        return Err(wrong());
                    }
                }
                _ => return Err(wrong()),
            };
        }
        Ok(current)
    }

    pub(crate) fn array_lemma(
        &mut self,
        lemma: &ArrayLemma<V::Id>,
        position: usize,
        operations: &ArrayIndex<V>,
        generated: &GeneratedIndex<V>,
        mapping: &HashMap<V::Id, V::Id>,
    ) -> CheckResult<V, ()> {
        let wrong = || CheckError::ArraySchema(position);
        let mut premises = Vec::new();
        let conclusion = match &lemma.schema {
            Schema::Congruence { reads, paths } => {
                if reads[0] == reads[1] {
                    return Err(wrong());
                }
                let first = self.read(reads[0], operations, generated, mapping, position)?;
                let second = self.read(reads[1], operations, generated, mapping, position)?;
                let end = self.path(
                    first.0,
                    &paths[0],
                    first.1,
                    operations,
                    mapping,
                    &mut premises,
                    position,
                )?;
                let other = self.path(
                    second.0,
                    &paths[1],
                    second.1,
                    operations,
                    mapping,
                    &mut premises,
                    position,
                )?;
                if end != other {
                    return Err(wrong());
                }
                if first.1 != second.1 {
                    premises.push(Premise::Equal(first.1, second.1));
                }
                Premise::Equal(first.2, second.2)
            }
            Schema::ReadOverWrite { read, path } => {
                let (base, index, result) =
                    self.read(*read, operations, generated, mapping, position)?;
                let end = self.path(
                    base,
                    path,
                    index,
                    operations,
                    mapping,
                    &mut premises,
                    position,
                )?;
                let Some((ArrayOperation::Store(_), arguments)) = operations.operations.get(&end)
                else {
                    return Err(wrong());
                };
                let written = *mapping.get(&arguments[1]).ok_or_else(wrong)?;
                if written != index {
                    premises.push(Premise::Equal(index, written));
                }
                Premise::Equal(result, *mapping.get(&arguments[2]).ok_or_else(wrong)?)
            }
            Schema::Extensionality { leaf } => {
                let Some((ArrayOperation::Equal(_), _)) = operations.operations.get(leaf) else {
                    return Err(wrong());
                };
                premises.push(Premise::Fails(*mapping.get(leaf).ok_or_else(wrong)?));
                let left = *generated.witness_reads.get(&(*leaf, 0)).ok_or_else(wrong)?;
                let right = *generated.witness_reads.get(&(*leaf, 1)).ok_or_else(wrong)?;
                Premise::NotEqual(left, right)
            }
        };
        self.derivation(lemma.node, &premises, conclusion, position)
    }
}
