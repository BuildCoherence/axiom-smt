//! The validator's re-derivation of the admitted shape and its bound from the elaborated original
//! terms, whose lets are substituted, chained equalities split and `match` lowered to `ite`.
//!
//! Rules, each refusal naming the first that fails:
//! - S1: datatypes are enumerations, linear lists `cons(head, tail) | nil` of one enumeration, and
//!   records of Booleans, enumerations and lists; some sort is a list.
//! - S2: every symbol of the signature is a nullary constant of Bool or a datatype.
//! - S3: a place is a list constant or a list field of a record constant; top-level equalities of
//!   places, record values and ground lists make classes of places, ground ones with one height.
//! - S4: an ite tree whose leaves all set one field place `P` defines `P`; guards are `and`, `or`,
//!   `not`, constants, equalities of an enumeration constant with a constructor or of two
//!   constructors, and list testers of places; each leaf copies a place, pops one, or pushes the
//!   top of one place onto another.
//! - S5: all list fields of a record are defined from one record, and under every assignment of
//!   the guards the selected leaves read the previous places one-to-one, take a head or tail only
//!   of a place tested nonempty, and pop exactly the places they push from.
//! - S6: every record a step reads is a wholly ground state, or matches class for class the result
//!   of one step whose own read comes strictly earlier; the bound is the largest ground state
//!   total, positive, and no ground list anywhere is taller.
//! - S7: outside step leaves a list term is a place or a ground list and no list selector occurs;
//!   every place read there, and every list field of a record read whole, is ground or defined.

use std::collections::HashMap;

use crate::check_control::CheckControl;
use crate::engine::datatype::prepare::{roles, Role};
use crate::engine::datatype::signature::Signature;
use crate::engine::hash::{FxHashMap, FxHashSet};
use crate::term::{Context, Declaration, Operator, Sort, Term};

use super::{post_order, Refused, SortShape};

#[path = "transfers.rs"]
mod transfers;

/// A refused script: the rule that fails and why.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct Refusal {
    pub(crate) rule: &'static str,
    pub(crate) reason: &'static str,
}

impl Refusal {
    pub(crate) const FOREIGN: Refusal = Refusal {
        rule: "S0",
        reason: "a term outside the script's context",
    };

    pub(crate) fn label(&self) -> String {
        format!("{} {}", self.rule, self.reason)
    }
}

fn refuse(rule: &'static str, reason: &'static str) -> Refused {
    Refused::Shape(Refusal { rule, reason })
}

/// An admitted script: the shape of each signature sort, the bound and the number of steps.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Admitted {
    pub(crate) transfers: Option<transfers::Endpoints>,
    pub(crate) shapes: Vec<SortShape>,
    pub(crate) bound: usize,
    pub(crate) steps: usize,
    pub(crate) leaves: Vec<LeafBinding>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct LeafBinding {
    pub(crate) root: Term,
    pub(crate) equality: Term,
    pub(crate) destination: Term,
    pub(crate) value: Term,
    pub(crate) destination_side: usize,
}

/// The guard assignments one step may enumerate; it bounds the validator's work per step.
const MAX_GUARD_CASES: usize = 1 << 16;

/// A list place: a list constant, or list field `field` of a record constant.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
enum Place {
    Variable(Declaration),
    Field(Declaration, usize),
}

/// One side of a field-wise record equality.
#[derive(Clone, Copy)]
enum Side {
    Place(Place),
    Term(Term),
}

/// An assertion, or one field of a record equality, that neither copies, grounds nor defines.
enum Observation {
    Term(Term),
    Fields(Side, Side),
}

/// A record value's sort, its list sides, and a record constructor's other arguments.
type RecordSides = (usize, Vec<Side>, Vec<Term>);

struct Reader<'a> {
    context: &'a Context,
    signature: &'a Signature,
    roles: HashMap<Declaration, Role>,
    shapes: Vec<SortShape>,
}

impl Reader<'_> {
    fn sort_index(&self, sort: Sort) -> Option<usize> {
        self.signature.sort_index(sort)
    }

    fn view(&self, term: Term) -> Result<(Operator, Sort, Vec<Term>), Refused> {
        let view = self
            .context
            .term(term)
            .map_err(|_| Refused::Shape(Refusal::FOREIGN))?;
        Ok((view.operator, view.sort, view.arguments().collect()))
    }

    fn is_list(&self, sort: Sort) -> bool {
        self.sort_index(sort)
            .is_some_and(|index| matches!(self.shapes[index], SortShape::List { .. }))
    }

    fn constant(&self, term: Term) -> Result<Option<Declaration>, Refused> {
        let (operator, _, arguments) = self.view(term)?;
        Ok(match operator {
            Operator::Apply(declaration)
                if arguments.is_empty() && !self.roles.contains_key(&declaration) =>
            {
                Some(declaration)
            }
            _ => None,
        })
    }

    fn place(&self, term: Term) -> Result<Option<Place>, Refused> {
        let (operator, sort, arguments) = self.view(term)?;
        if !self.is_list(sort) {
            return Ok(None);
        }
        if let Some(declaration) = self.constant(term)? {
            return Ok(Some(Place::Variable(declaration)));
        }
        let Operator::Apply(declaration) = operator else {
            return Ok(None);
        };
        let Some(&Role::Selector(sort, _, field)) = self.roles.get(&declaration) else {
            return Ok(None);
        };
        if self.shapes[sort] != SortShape::Record {
            return Ok(None);
        }
        Ok(self
            .constant(arguments[0])?
            .map(|record| Place::Field(record, field)))
    }

    /// The height of a ground list term: constructors only, with enumeration constructor heads.
    fn ground(&self, mut term: Term) -> Result<Option<usize>, Refused> {
        let mut height = 0;
        loop {
            let (operator, _, arguments) = self.view(term)?;
            let Operator::Apply(declaration) = operator else {
                return Ok(None);
            };
            let Some(&Role::Constructor(sort, constructor)) = self.roles.get(&declaration) else {
                return Ok(None);
            };
            let SortShape::List {
                cons, head, tail, ..
            } = self.shapes[sort]
            else {
                return Ok(None);
            };
            if constructor != cons {
                return Ok(Some(height));
            }
            if !self.is_enumeration_constant(arguments[head])? {
                return Ok(None);
            }
            height += 1;
            term = arguments[tail];
        }
    }

    fn is_enumeration_constant(&self, term: Term) -> Result<bool, Refused> {
        let (operator, _, _) = self.view(term)?;
        Ok(matches!(
            operator,
            Operator::Apply(declaration)
                if matches!(self.roles.get(&declaration), Some(&Role::Constructor(sort, _))
                    if self.shapes[sort] == SortShape::Enumeration)
        ))
    }

    fn is_enumeration_variable(&self, term: Term) -> Result<bool, Refused> {
        let (_, sort, _) = self.view(term)?;
        Ok(self.constant(term)?.is_some()
            && self
                .sort_index(sort)
                .is_some_and(|index| self.shapes[index] == SortShape::Enumeration))
    }

    /// The parts of a record value: a record constant's list fields as places, or a record
    /// constructor's list arguments, with the constructor's other arguments apart for observation;
    /// `None` for any other term. A constant's non-list fields are values the reduction keeps.
    fn record_sides(&self, term: Term) -> Result<Option<RecordSides>, Refused> {
        let (operator, sort, arguments) = self.view(term)?;
        let Some(index) = self.sort_index(sort) else {
            return Ok(None);
        };
        if self.shapes[index] != SortShape::Record {
            return Ok(None);
        }
        let fields = &self.signature.sorts[index].constructors[0].fields;
        if let Some(record) = self.constant(term)? {
            let sides = fields
                .iter()
                .enumerate()
                .filter(|&(_, &field)| self.is_list(field))
                .map(|(field, _)| Side::Place(Place::Field(record, field)))
                .collect();
            return Ok(Some((index, sides, Vec::new())));
        }
        if !matches!(operator, Operator::Apply(d) if matches!(self.roles.get(&d), Some(Role::Constructor(..))))
        {
            return Ok(None);
        }
        let mut sides = Vec::new();
        let mut others = Vec::new();
        for (field, &field_sort) in fields.iter().enumerate() {
            let argument = arguments[field];
            if self.is_list(field_sort) {
                sides.push(match self.place(argument)? {
                    Some(place) => Side::Place(place),
                    None => Side::Term(argument),
                });
            } else {
                others.push(argument);
            }
        }
        Ok(Some((index, sides, others)))
    }

    fn list_fields(&self, record: Declaration) -> Result<Vec<usize>, Refused> {
        let sort = self
            .context
            .declaration(record)
            .map_err(|_| Refused::Shape(Refusal::FOREIGN))?
            .result;
        let index = self
            .sort_index(sort)
            .ok_or(Refused::Shape(Refusal::FOREIGN))?;
        Ok(self.signature.sorts[index].constructors[0]
            .fields
            .iter()
            .enumerate()
            .filter(|&(_, &field)| self.is_list(field))
            .map(|(field, _)| field)
            .collect())
    }
}

/// The shape of each signature sort (S1).
fn sort_shapes(signature: &Signature) -> Result<Vec<SortShape>, Refused> {
    let enumeration: Vec<bool> = signature
        .sorts
        .iter()
        .map(|instance| {
            instance
                .constructors
                .iter()
                .all(|constructor| constructor.fields.is_empty())
        })
        .collect();
    let mut shapes = Vec::with_capacity(signature.sorts.len());
    for (index, instance) in signature.sorts.iter().enumerate() {
        if enumeration[index] {
            shapes.push(SortShape::Enumeration);
            continue;
        }
        let own = |sort: &Sort| *sort == instance.sort;
        let recursive: Vec<usize> = (0..instance.constructors.len())
            .filter(|&c| instance.constructors[c].fields.iter().any(own))
            .collect();
        let nil = instance
            .constructors
            .iter()
            .position(|constructor| constructor.fields.is_empty());
        let linear = instance.constructors.len() == 2
            && recursive.len() == 1
            && instance.constructors[recursive[0]]
                .fields
                .iter()
                .filter(|sort| own(sort))
                .count()
                == 1;
        if let (true, Some(nil)) = (linear, nil) {
            let cons = recursive[0];
            let fields = &instance.constructors[cons].fields;
            let tail = fields.iter().position(own).expect("one own-sort field");
            let elements: Vec<usize> = (0..fields.len()).filter(|&f| f != tail).collect();
            let element = match elements.as_slice() {
                &[head] => signature
                    .sort_index(fields[head])
                    .filter(|&sort| enumeration[sort])
                    .map(|sort| (head, sort)),
                _ => None,
            };
            let Some((head, element)) = element else {
                return Err(refuse("S1", "list element not one enumeration"));
            };
            shapes.push(SortShape::List {
                cons,
                nil,
                head,
                tail,
                element,
            });
        } else if instance.constructors.len() == 1 && recursive.is_empty() {
            shapes.push(SortShape::Record);
        } else if !recursive.is_empty() {
            return Err(refuse("S1", "recursive sort not a linear list"));
        } else {
            return Err(refuse("S1", "sum of products"));
        }
    }
    Ok(shapes)
}

/// Re-derives the shape of the script and its bound from the original assertions.
pub(crate) fn admit(
    context: &Context,
    signature: &Signature,
    assertions: &[Term],
    control: &CheckControl,
) -> Result<Admitted, Refused> {
    let bool_sort = context.bool_sort();
    let shapes = sort_shapes(signature)?;
    let reader = Reader {
        context,
        signature,
        roles: roles(signature),
        shapes,
    };
    symbols(&reader, bool_sort)?;
    if !reader
        .shapes
        .iter()
        .any(|shape| matches!(shape, SortShape::List { .. }))
    {
        return Err(refuse("S1", "no list sort (nothing to bound)"));
    }
    Classes::read(&reader, assertions, control)?.admit(&reader, assertions, control)
}

/// Every user symbol is a nullary constant of Bool or a datatype; record fields are Booleans,
/// enumerations and lists (S1, S2).
fn symbols(reader: &Reader<'_>, bool_sort: Sort) -> Result<(), Refused> {
    let declarations = reader.context.storage_stats().live_declarations;
    for index in 0..declarations {
        let declaration = reader.context.declaration_at(index as u32);
        if reader.roles.contains_key(&declaration) {
            continue;
        }
        let view = reader
            .context
            .declaration(declaration)
            .map_err(|_| Refused::Shape(Refusal::FOREIGN))?;
        if !view.arguments.is_empty() {
            return Err(refuse("S2", "function with arguments"));
        }
        if view.result != bool_sort && reader.sort_index(view.result).is_none() {
            let name = reader.context.sort_name(view.result).ok().flatten();
            return Err(match name {
                Some("Int" | "Real") => refuse("S2", "arithmetic sort"),
                _ => refuse("S1", "uninterpreted sort"),
            });
        }
    }
    for (index, shape) in reader.shapes.iter().enumerate() {
        if *shape != SortShape::Record {
            continue;
        }
        for &field in &reader.signature.sorts[index].constructors[0].fields {
            match reader.sort_index(field).map(|sort| reader.shapes[sort]) {
                Some(SortShape::Record) => return Err(refuse("S1", "nested record")),
                Some(_) => {}
                None if field == bool_sort => {}
                None => return Err(refuse("S1", "record field of another sort")),
            }
        }
    }
    Ok(())
}

/// The places of the script grouped by its top-level copies, with their ground heights,
/// definitions and the remaining observations.
struct Classes {
    parent: FxHashMap<Place, Place>,
    ground: FxHashMap<Place, Vec<usize>>,
    defines: FxHashMap<Place, Vec<Term>>,
    observations: Vec<Observation>,
    leaves: FxHashMap<(Term, Term), LeafBinding>,
}

impl Classes {
    fn find(&mut self, place: Place) -> Place {
        let mut root = place;
        while let Some(&next) = self.parent.get(&root) {
            if next == root {
                break;
            }
            root = next;
        }
        let mut current = place;
        while current != root {
            let next = self.parent.insert(current, root).unwrap_or(root);
            current = next;
        }
        self.parent.entry(root).or_insert(root);
        root
    }

    fn union(&mut self, left: Place, right: Place) {
        let left = self.find(left);
        let right = self.find(right);
        self.parent.insert(left, right);
    }

    fn read(
        reader: &Reader<'_>,
        assertions: &[Term],
        control: &CheckControl,
    ) -> Result<Self, Refused> {
        let mut classes = Classes {
            parent: FxHashMap::default(),
            ground: FxHashMap::default(),
            defines: FxHashMap::default(),
            observations: Vec::new(),
            leaves: FxHashMap::default(),
        };
        let mut conditionals = Vec::new();
        for &assertion in assertions {
            control.poll().map_err(Refused::Stopped)?;
            let (operator, _, arguments) = reader.view(assertion)?;
            if operator == Operator::Equal {
                let (left, right) = (arguments[0], arguments[1]);
                if let (Some((sort, lefts, left_others)), Some((other, rights, right_others))) =
                    (reader.record_sides(left)?, reader.record_sides(right)?)
                {
                    if sort == other {
                        for term in left_others.into_iter().chain(right_others) {
                            classes.observations.push(Observation::Term(term));
                        }
                        for (left, right) in lefts.into_iter().zip(rights) {
                            match (left, right) {
                                (Side::Place(left), Side::Place(right)) => {
                                    classes.union(left, right)
                                }
                                sides => classes
                                    .observations
                                    .push(Observation::Fields(sides.0, sides.1)),
                            }
                        }
                        continue;
                    }
                }
                let (left_place, right_place) = (reader.place(left)?, reader.place(right)?);
                if let (Some(left), Some(right)) = (left_place, right_place) {
                    classes.union(left, right);
                    continue;
                }
                let grounded = match (left_place, right_place) {
                    (Some(place), None) => reader.ground(right)?.map(|height| (place, height)),
                    (None, Some(place)) => reader.ground(left)?.map(|height| (place, height)),
                    _ => None,
                };
                if let Some((place, height)) = grounded {
                    classes.find(place);
                    classes.ground.entry(place).or_default().push(height);
                    continue;
                }
            }
            if operator == Operator::Ite {
                conditionals.push(assertion);
            } else {
                classes.observations.push(Observation::Term(assertion));
            }
        }
        let mut pending = Vec::new();
        for assertion in conditionals {
            let candidates = defined_places(reader, assertion)?;
            if candidates.is_empty() {
                classes.observations.push(Observation::Term(assertion));
            } else {
                pending.push((assertion, candidates));
            }
        }
        let grounded: Vec<Place> = classes.ground.keys().copied().collect();
        let mut known: FxHashSet<Place> = grounded
            .into_iter()
            .map(|place| classes.find(place))
            .collect();
        loop {
            let mut remaining = Vec::new();
            let before = pending.len();
            for (assertion, candidates) in pending {
                let unknown: Vec<Place> = candidates
                    .iter()
                    .copied()
                    .filter(|&place| !known.contains(&classes.find(place)))
                    .collect();
                let chosen = if candidates.len() == 1 {
                    Some(candidates[0])
                } else if unknown.len() == 1 {
                    Some(unknown[0])
                } else {
                    None
                };
                if let Some(place) = chosen {
                    classes.define(reader, assertion, place)?;
                    known.insert(classes.find(place));
                } else {
                    remaining.push((assertion, candidates));
                }
            }
            pending = remaining;
            if pending.len() == before {
                break;
            }
        }
        // Unrooted copy components still pass through the ground-state and cycle checks.
        for (assertion, candidates) in pending {
            classes.define(reader, assertion, candidates[0])?;
        }
        Ok(classes)
    }

    fn define(&mut self, reader: &Reader<'_>, root: Term, place: Place) -> Result<(), Refused> {
        self.find(place);
        self.defines.entry(place).or_default().push(root);
        for equality in leaves(reader, root)? {
            let (_, _, arguments) = reader.view(equality)?;
            let destination_side = if reader.place(arguments[0])? == Some(place) {
                0
            } else {
                1
            };
            self.leaves.insert(
                (root, equality),
                LeafBinding {
                    root,
                    equality,
                    destination: arguments[destination_side],
                    value: arguments[1 - destination_side],
                    destination_side,
                },
            );
        }
        Ok(())
    }

    fn admit(
        mut self,
        reader: &Reader<'_>,
        assertions: &[Term],
        control: &CheckControl,
    ) -> Result<Admitted, Refused> {
        let mut ground_class: FxHashMap<Place, usize> = FxHashMap::default();
        let ground: Vec<(Place, Vec<usize>)> = self.ground.drain().collect();
        for (place, heights) in ground {
            if heights.iter().any(|&height| height != heights[0]) {
                return Err(refuse("S3", "one class with two ground heights"));
            }
            let class = self.find(place);
            if *ground_class.entry(class).or_insert(heights[0]) != heights[0] {
                return Err(refuse("S3", "one class with two ground heights"));
            }
        }
        let mut defined_class: FxHashMap<Place, Place> = FxHashMap::default();
        let defines: Vec<(Place, Vec<Term>)> =
            self.defines.iter().map(|(&p, d)| (p, d.clone())).collect();
        for (place, definitions) in &defines {
            if definitions.len() != 1 {
                return Err(refuse("S4", "place defined twice"));
            }
            let class = self.find(*place);
            if defined_class.insert(class, *place).is_some() {
                return Err(refuse("S4", "class defined twice"));
            }
            if ground_class.contains_key(&class) {
                return Err(refuse("S3", "class both ground and defined"));
            }
        }
        // Steps: the list fields of each next record, defined together.
        let mut steps: FxHashMap<Declaration, FxHashMap<usize, Term>> = FxHashMap::default();
        for (place, definitions) in &defines {
            let Place::Field(record, field) = *place else {
                return Err(refuse("S4", "defined place is a bare list variable"));
            };
            steps
                .entry(record)
                .or_default()
                .insert(field, definitions[0]);
        }
        let mut previous: FxHashMap<Declaration, Declaration> = FxHashMap::default();
        let mut single_moves = true;
        let mut next_records: Vec<Declaration> = steps.keys().copied().collect();
        next_records.sort_by_key(|record| record.identity_key());
        for &next in &next_records {
            control.poll().map_err(Refused::Stopped)?;
            let (prior, single) = step(reader, next, &steps[&next], &self.leaves, control)?;
            single_moves &= single;
            previous.insert(next, prior);
        }
        // States: each record a step reads is wholly ground, or matches, class for class, the
        // result of one step; the steps a step depends on come strictly earlier.
        let mut reads: FxHashMap<Declaration, State> = FxHashMap::default();
        for &next in &next_records {
            let read = previous[&next];
            let state = self.state(reader, read, &ground_class, &defined_class, &previous)?;
            reads.insert(next, state);
        }
        let mut totals: FxHashMap<Declaration, usize> = FxHashMap::default();
        let mut roots = Vec::new();
        for &next in &next_records {
            let mut chain = Vec::new();
            let mut on_chain = FxHashSet::default();
            let mut current = next;
            let total = loop {
                if let Some(&total) = totals.get(&current) {
                    break total;
                }
                if !on_chain.insert(current) {
                    return Err(refuse("S6", "cyclic steps"));
                }
                chain.push(current);
                match reads[&current] {
                    State::Ground(total) => {
                        roots.push(total);
                        break total;
                    }
                    State::Result(producer) => current = producer,
                }
            };
            for record in chain {
                totals.insert(record, total);
            }
        }
        if next_records.is_empty() {
            for index in 0..reader.context.storage_stats().live_declarations {
                let declaration = reader.context.declaration_at(index as u32);
                if reader.roles.contains_key(&declaration) || !is_record(reader, declaration)? {
                    continue;
                }
                let mut total = 0;
                for field in reader.list_fields(declaration)? {
                    let class = self.find(Place::Field(declaration, field));
                    total += ground_class.get(&class).copied().unwrap_or(0);
                }
                roots.push(total);
            }
        }
        let Some(&bound) = roots.iter().max() else {
            return Err(refuse("S6", "no ground root state"));
        };
        if bound == 0 {
            return Err(refuse("S6", "a zero bound"));
        }
        if ground_class.values().any(|&height| height > bound) {
            return Err(refuse("S6", "a ground list taller than the bound"));
        }
        self.observe(
            reader,
            &ground_class,
            &defined_class,
            &defines,
            bound,
            control,
        )?;
        let mut leaves = Vec::new();
        for &root in self.defines.values().flatten() {
            for term in post_order(reader.context, &[root], control)? {
                if let Some(binding) = self.leaves.get(&(root, term)) {
                    leaves.push(binding.clone());
                }
            }
        }
        let transfers = if single_moves && !steps.is_empty() && bound <= 64 {
            self.endpoints(reader, assertions, &previous, &reads, control)?
        } else {
            None
        };
        Ok(Admitted {
            transfers,
            shapes: reader.shapes.clone(),
            bound,
            steps: next_records.len(),
            leaves,
        })
    }

    /// What record `read`, which a step reads, is: a ground state and its total, or the result of
    /// the step whose next record's classes it matches field by field.
    fn state(
        &mut self,
        reader: &Reader<'_>,
        read: Declaration,
        ground_class: &FxHashMap<Place, usize>,
        defined_class: &FxHashMap<Place, Place>,
        previous: &FxHashMap<Declaration, Declaration>,
    ) -> Result<State, Refused> {
        let fields = reader.list_fields(read)?;
        let classes: Vec<Place> = fields
            .iter()
            .map(|&field| self.find(Place::Field(read, field)))
            .collect();
        if classes.iter().all(|class| ground_class.contains_key(class)) {
            return Ok(State::Ground(
                classes.iter().map(|class| ground_class[class]).sum(),
            ));
        }
        for class in &classes {
            if !ground_class.contains_key(class) && !defined_class.contains_key(class) {
                return Err(refuse("S6", "a step reads a free place"));
            }
        }
        let Some(&Place::Field(producer, _)) = defined_class.get(&classes[0]) else {
            return Err(refuse(
                "S6",
                "a step reads a state that is neither ground nor one step's result",
            ));
        };
        let matches = previous.contains_key(&producer)
            && fields
                .iter()
                .zip(&classes)
                .all(|(&field, &class)| self.find(Place::Field(producer, field)) == class);
        if !matches {
            return Err(refuse(
                "S6",
                "a step reads a state that is neither ground nor one step's result",
            ));
        }
        Ok(State::Result(producer))
    }

    /// S6's ground-height bound and S7 over the observations and step definitions.
    fn observe(
        &mut self,
        reader: &Reader<'_>,
        ground_class: &FxHashMap<Place, usize>,
        defined_class: &FxHashMap<Place, Place>,
        defines: &[(Place, Vec<Term>)],
        bound: usize,
        control: &CheckControl,
    ) -> Result<(), Refused> {
        let observations = std::mem::take(&mut self.observations);
        let known = |classes: &mut Self, place: Place| -> Result<(), Refused> {
            let class = classes.find(place);
            if ground_class.contains_key(&class) || defined_class.contains_key(&class) {
                Ok(())
            } else {
                Err(refuse("S7", "a free place is observed"))
            }
        };
        let mut terms = Vec::new();
        for observation in &observations {
            match *observation {
                Observation::Term(term) => terms.push(term),
                Observation::Fields(left, right) => {
                    for side in [left, right] {
                        match side {
                            Side::Place(place) => known(self, place)?,
                            Side::Term(term) => terms.push(term),
                        }
                    }
                }
            }
        }
        for term in post_order(reader.context, &terms, control)? {
            let (operator, sort, _) = reader.view(term)?;
            if let Operator::Apply(declaration) = operator {
                if let Some(&Role::Selector(owner, _, _)) = reader.roles.get(&declaration) {
                    if matches!(reader.shapes[owner], SortShape::List { .. }) {
                        return Err(refuse("S7", "a list selector outside a guarded step leaf"));
                    }
                }
            }
            for record in whole_records(reader, term)? {
                for field in reader.list_fields(record)? {
                    known(self, Place::Field(record, field))?;
                }
            }
            if !reader.is_list(sort) {
                continue;
            }
            if let Some(place) = reader.place(term)? {
                known(self, place)?;
            } else if let Some(height) = reader.ground(term)? {
                if height > bound {
                    return Err(refuse("S6", "a ground list taller than the bound"));
                }
            } else {
                return Err(refuse("S7", "a list term outside places and ground lists"));
            }
        }
        let definitions: Vec<Term> = defines
            .iter()
            .flat_map(|(_, terms)| terms.iter().copied())
            .collect();
        for term in post_order(reader.context, &definitions, control)? {
            if let Some(place) = reader.place(term)? {
                known(self, place)?;
            }
            for record in whole_records(reader, term)? {
                for field in reader.list_fields(record)? {
                    known(self, Place::Field(record, field))?;
                }
            }
        }
        Ok(())
    }
}

/// The record constants that `term` reads whole: its record-sorted arguments, unless `term`
/// selects one field of its argument.
fn whole_records(reader: &Reader<'_>, term: Term) -> Result<Vec<Declaration>, Refused> {
    let (operator, _, arguments) = reader.view(term)?;
    if let Operator::Apply(declaration) = operator {
        if let Some(&Role::Selector(owner, _, _)) = reader.roles.get(&declaration) {
            if reader.shapes[owner] == SortShape::Record {
                return Ok(Vec::new());
            }
        }
    }
    let mut records = Vec::new();
    for argument in arguments {
        if let Some(record) = reader.constant(argument)? {
            if is_record(reader, record)? {
                records.push(record);
            }
        }
    }
    Ok(records)
}

enum State {
    Ground(usize),
    Result(Declaration),
}

fn is_record(reader: &Reader<'_>, declaration: Declaration) -> Result<bool, Refused> {
    let view = reader
        .context
        .declaration(declaration)
        .map_err(|_| Refused::Shape(Refusal::FOREIGN))?;
    Ok(view.arguments.is_empty()
        && reader
            .sort_index(view.result)
            .is_some_and(|index| reader.shapes[index] == SortShape::Record))
}

/// The leaves of an ite tree.
fn leaves(reader: &Reader<'_>, root: Term) -> Result<Vec<Term>, Refused> {
    let mut leaves = Vec::new();
    let mut pending = vec![root];
    while let Some(term) = pending.pop() {
        let (operator, _, arguments) = reader.view(term)?;
        if operator == Operator::Ite {
            pending.push(arguments[2]);
            pending.push(arguments[1]);
        } else {
            leaves.push(term);
        }
    }
    Ok(leaves)
}

/// The places occurring on one side of every equality leaf of an ite tree.
fn defined_places(reader: &Reader<'_>, root: Term) -> Result<Vec<Place>, Refused> {
    let mut candidates: Option<Vec<Place>> = None;
    for term in leaves(reader, root)? {
        let (operator, _, arguments) = reader.view(term)?;
        if operator != Operator::Equal || arguments.len() != 2 {
            return Ok(Vec::new());
        }
        let mut places = Vec::new();
        for argument in arguments {
            if let Some(place) = reader.place(argument)? {
                if !places.contains(&place) {
                    places.push(place);
                }
            }
        }
        match &mut candidates {
            Some(candidates) => candidates.retain(|place| places.contains(place)),
            None => candidates = Some(places),
        }
    }
    Ok(candidates.unwrap_or_default())
}

/// One leaf's previous place and what it does with it.
enum Leaf {
    Copy(Place),
    Pop(Place),
    Push { from: Place, onto: Place },
}

fn leaf(reader: &Reader<'_>, value: Term) -> Result<Leaf, Refused> {
    if let Some(place) = reader.place(value)? {
        return Ok(Leaf::Copy(place));
    }
    let (operator, _, arguments) = reader.view(value)?;
    let Operator::Apply(declaration) = operator else {
        return Err(refuse("S4", "leaf outside copy, pop and move"));
    };
    match reader.roles.get(&declaration) {
        Some(&Role::Selector(sort, _, field)) if matches!(reader.shapes[sort], SortShape::List { tail, .. } if tail == field) => {
            match reader.place(arguments[0])? {
                Some(place) => Ok(Leaf::Pop(place)),
                None => Err(refuse("S4", "leaf outside copy, pop and move")),
            }
        }
        Some(&Role::Constructor(sort, constructor)) => {
            let SortShape::List {
                cons, head, tail, ..
            } = reader.shapes[sort]
            else {
                return Err(refuse("S4", "leaf outside copy, pop and move"));
            };
            if constructor != cons {
                return Err(refuse("S4", "leaf outside copy, pop and move"));
            }
            let (head_operator, _, head_arguments) = reader.view(arguments[head])?;
            let from = match head_operator {
                Operator::Apply(selector)
                    if reader.roles.get(&selector) == Some(&Role::Selector(sort, cons, head)) =>
                {
                    reader.place(head_arguments[0])?
                }
                _ => None,
            };
            let Some(from) = from else {
                return Err(refuse("S4", "pushed element is not the top of a place"));
            };
            let Some(onto) = reader.place(arguments[tail])? else {
                return Err(refuse("S4", "push onto a non-place"));
            };
            Ok(Leaf::Push { from, onto })
        }
        _ => Err(refuse("S4", "leaf outside copy, pop and move")),
    }
}

/// A guard atom of a step, in the elaborated node kinds the validator evaluates.
#[derive(Clone, Copy)]
enum Atom {
    Constant(bool),
    /// An enumeration constant equals constructor `constructor`.
    Is(Term, usize),
    /// A list place is nonempty, or, negated, empty.
    Nonempty(Place, bool),
    And,
    Or,
    Not,
}

/// The guards of a step: the enumeration constants and places they test, and every guard
/// subterm with its atom, connectives after their arguments.
struct Guards {
    variables: Vec<Term>,
    testers: Vec<Place>,
    order: Vec<(Term, Atom)>,
}

/// The constructor index of an enumeration constructor constant.
fn enumeration_constructor(reader: &Reader<'_>, term: Term) -> Result<Option<usize>, Refused> {
    let (operator, _, arguments) = reader.view(term)?;
    Ok(match operator {
        Operator::Apply(declaration) if arguments.is_empty() => {
            match reader.roles.get(&declaration) {
                Some(&Role::Constructor(sort, constructor))
                    if reader.shapes[sort] == SortShape::Enumeration =>
                {
                    Some(constructor)
                }
                _ => None,
            }
        }
        _ => None,
    })
}

fn atom(reader: &Reader<'_>, term: Term) -> Result<Atom, Refused> {
    let outside = || refuse("S4", "guard atom outside enumeration equality and tester");
    let (operator, _, arguments) = reader.view(term)?;
    match operator {
        Operator::BoolConst(value) => Ok(Atom::Constant(value)),
        Operator::And => Ok(Atom::And),
        Operator::Or => Ok(Atom::Or),
        Operator::Not => Ok(Atom::Not),
        Operator::Equal => {
            let (left, right) = (arguments[0], arguments[1]);
            let constructors = (
                enumeration_constructor(reader, left)?,
                enumeration_constructor(reader, right)?,
            );
            match constructors {
                (Some(left), Some(right)) => Ok(Atom::Constant(left == right)),
                (None, Some(constructor)) if reader.is_enumeration_variable(left)? => {
                    Ok(Atom::Is(left, constructor))
                }
                (Some(constructor), None) if reader.is_enumeration_variable(right)? => {
                    Ok(Atom::Is(right, constructor))
                }
                _ => Err(outside()),
            }
        }
        Operator::Apply(declaration) => match reader.roles.get(&declaration) {
            Some(&Role::Tester(sort, constructor)) => {
                let SortShape::List { cons, .. } = reader.shapes[sort] else {
                    return Err(outside());
                };
                let place = reader.place(arguments[0])?.ok_or_else(outside)?;
                Ok(Atom::Nonempty(place, constructor == cons))
            }
            _ => Err(outside()),
        },
        _ => Err(outside()),
    }
}

fn guards(reader: &Reader<'_>, roots: &[Term]) -> Result<Guards, Refused> {
    let mut conditions = Vec::new();
    for &root in roots {
        let mut pending = vec![root];
        while let Some(term) = pending.pop() {
            let (operator, _, arguments) = reader.view(term)?;
            if operator == Operator::Ite {
                conditions.push(arguments[0]);
                pending.push(arguments[1]);
                pending.push(arguments[2]);
            }
        }
    }
    let mut variables = FxHashSet::default();
    let mut testers = FxHashSet::default();
    let mut order = Vec::new();
    let mut seen = FxHashSet::default();
    let mut pending: Vec<(Term, bool)> = conditions.iter().map(|&c| (c, false)).collect();
    while let Some((term, expanded)) = pending.pop() {
        if expanded {
            let atom = atom(reader, term)?;
            order.push((term, atom));
            continue;
        }
        if !seen.insert(term) {
            continue;
        }
        let atom = atom(reader, term)?;
        match atom {
            Atom::And | Atom::Or | Atom::Not => {
                let (_, _, arguments) = reader.view(term)?;
                pending.push((term, true));
                pending.extend(arguments.iter().map(|&argument| (argument, false)));
            }
            Atom::Is(variable, _) => {
                variables.insert(variable);
                order.push((term, atom));
            }
            Atom::Nonempty(place, _) => {
                testers.insert(place);
                order.push((term, atom));
            }
            Atom::Constant(_) => order.push((term, atom)),
        }
    }
    let mut variables: Vec<Term> = variables.into_iter().collect();
    variables.sort_by_key(|term| term.identity_key());
    let mut testers: Vec<Place> = testers.into_iter().collect();
    testers.sort_by_key(|place| match *place {
        Place::Variable(d) => (d.identity_key(), usize::MAX),
        Place::Field(d, field) => (d.identity_key(), field),
    });
    Ok(Guards {
        variables,
        testers,
        order,
    })
}

/// The value of every guard subterm under one assignment of the guard atoms.
fn evaluate_guards(
    reader: &Reader<'_>,
    guards: &Guards,
    values: &FxHashMap<Term, usize>,
    nonempty: &FxHashMap<Place, bool>,
) -> Result<FxHashMap<Term, bool>, Refused> {
    let mut truth: FxHashMap<Term, bool> = FxHashMap::default();
    for &(term, atom) in &guards.order {
        let value = match atom {
            Atom::Constant(value) => value,
            Atom::Is(variable, constructor) => values[&variable] == constructor,
            Atom::Nonempty(place, cons) => nonempty[&place] == cons,
            Atom::And | Atom::Or | Atom::Not => {
                let (_, _, arguments) = reader.view(term)?;
                match atom {
                    Atom::And => arguments.iter().all(|argument| truth[argument]),
                    Atom::Or => arguments.iter().any(|argument| truth[argument]),
                    _ => !truth[&arguments[0]],
                }
            }
        };
        truth.insert(term, value);
    }
    Ok(truth)
}

/// Checks the step whose next record is `next`, with its field definitions, under every guard
/// assignment (S5), and returns the record it reads.
fn step(
    reader: &Reader<'_>,
    next: Declaration,
    definitions: &FxHashMap<usize, Term>,
    bindings: &FxHashMap<(Term, Term), LeafBinding>,
    control: &CheckControl,
) -> Result<(Declaration, bool), Refused> {
    let fields = reader.list_fields(next)?;
    let mut single = fields == [0, 1, 2];
    if fields.len() != definitions.len() || fields.iter().any(|f| !definitions.contains_key(f)) {
        return Err(refuse("S5", "step defines only some list fields"));
    }
    let roots: Vec<Term> = fields.iter().map(|field| definitions[field]).collect();
    let guards = guards(reader, &roots)?;
    let mut domains: Vec<usize> = Vec::with_capacity(guards.variables.len());
    let mut cases = 1usize;
    for &variable in &guards.variables {
        let (_, sort, _) = reader.view(variable)?;
        let index = reader.sort_index(sort).expect("an enumeration");
        let domain = reader.signature.sorts[index].constructors.len();
        cases = cases.saturating_mul(domain);
        domains.push(domain);
    }
    cases = cases.saturating_mul(1usize.checked_shl(guards.testers.len() as u32).unwrap_or(0));
    if cases == 0 || cases > MAX_GUARD_CASES {
        return Err(refuse("S5", "too many guard cases"));
    }
    let mut reads = FxHashSet::default();
    for place in &guards.testers {
        match *place {
            Place::Field(record, _) => {
                reads.insert(record);
            }
            Place::Variable(_) => return Err(refuse("S5", "a guard tests a bare list variable")),
        }
    }
    for case in 0..cases {
        if case.is_multiple_of(POLL_CASES) {
            control.poll().map_err(Refused::Stopped)?;
        }
        let mut rest = case;
        let mut values: FxHashMap<Term, usize> = FxHashMap::default();
        for (&variable, &domain) in guards.variables.iter().zip(&domains) {
            values.insert(variable, rest % domain);
            rest /= domain;
        }
        let mut nonempty: FxHashMap<Place, bool> = FxHashMap::default();
        for (bit, &place) in guards.testers.iter().enumerate() {
            nonempty.insert(place, (rest >> bit) & 1 == 1);
        }
        let truth = evaluate_guards(reader, &guards, &values, &nonempty)?;
        let mut sources = Vec::with_capacity(fields.len());
        let mut pops = 0;
        let mut balance: FxHashMap<Place, i64> = FxHashMap::default();
        for &root in &roots {
            let mut term = root;
            loop {
                let (operator, _, arguments) = reader.view(term)?;
                if operator != Operator::Ite {
                    break;
                }
                term = if truth[&arguments[0]] {
                    arguments[1]
                } else {
                    arguments[2]
                };
            }
            let source = match leaf(reader, bindings[&(root, term)].value)? {
                Leaf::Copy(place) => place,
                Leaf::Pop(place) => {
                    pops += 1;
                    if !nonempty.get(&place).copied().unwrap_or(false) {
                        return Err(refuse("S5", "tail of a possibly empty place"));
                    }
                    *balance.entry(place).or_default() += 1;
                    place
                }
                Leaf::Push { from, onto } => {
                    if !nonempty.get(&from).copied().unwrap_or(false) {
                        return Err(refuse("S5", "head of a possibly empty place"));
                    }
                    *balance.entry(from).or_default() -= 1;
                    onto
                }
            };
            let Place::Field(record, field) = source else {
                return Err(refuse("S4", "previous place is a bare variable"));
            };
            reads.insert(record);
            sources.push(field);
        }
        // S5 permits field permutations and simultaneous transfers. The
        // distance bound needs identity routing and at most one transfer.
        single &= pops <= 1 && sources == fields;
        let mut sorted = sources.clone();
        sorted.sort_unstable();
        sorted.dedup();
        if sorted.len() != sources.len() || sorted != fields {
            return Err(refuse(
                "S5",
                "next places not one-to-one on previous places",
            ));
        }
        if balance.values().any(|&count| count != 0) {
            return Err(refuse("S5", "a pushed element without its pop"));
        }
    }
    if reads.len() != 1 {
        return Err(refuse("S5", "a step reads two records"));
    }
    let prior = reads.into_iter().next().expect("one record");
    Ok((prior, single && reader.list_fields(prior)? == fields))
}

/// The guard cases between two polls.
const POLL_CASES: usize = 1 << 10;
