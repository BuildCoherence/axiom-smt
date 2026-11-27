//! The validator's binding of the original script to the solved query: an independent reference
//! translation of every original assertion into the normal form of `reduce`, in a context of its
//! own, compared node for node with the exact snapshot the checking certificate refuted.
//!
//! The snapshot must hold no assumption and no definition, declare exactly the reference's
//! symbols (each nullary, of the reference's sort, one declaration per name) and sorts, and assert
//! the reference's wellformedness constraints in order, then the translation of each original
//! assertion in order.

use std::collections::HashMap;

use crate::check_control::CheckControl;
use crate::engine::datatype::bridge;
use crate::engine::datatype::prepare::{roles, Role};
use crate::engine::hash::FxHashMap;
use crate::query::QuerySnapshot;
use crate::term::{Context, Declaration, Operator, Sort, Term};

use super::names::{self, Part};
use super::{post_order, symbol_index, Admitted, Refused, SortShape, Value};

struct Reference<'a> {
    target: Context,
    source: &'a bridge::Input,
    admitted: &'a Admitted,
    roles: HashMap<Declaration, Role>,
    sorts: Vec<Option<Sort>>,
    constructors: Vec<Vec<Term>>,
    symbols: FxHashMap<String, Sort>,
    originals: FxHashMap<Declaration, Value>,
    heads: FxHashMap<usize, Term>,
    tails: FxHashMap<usize, Value>,
    wellformed: Vec<(String, usize, Term)>,
}

fn target_error(error: crate::term::TermError) -> String {
    format!("slot reference: {error:?}")
}

/// Checks that `snapshot` is exactly the slot reduction of `source`.
pub(crate) fn check(
    source: &bridge::Input,
    admitted: &Admitted,
    snapshot: &QuerySnapshot,
    control: &CheckControl,
) -> Result<(), Refused> {
    let verified = super::admit(
        &source.context,
        &source.signature,
        &source.assertions,
        control,
    )?;
    if &verified != admitted {
        return Err(unbound("the admitted shape or leaf bindings differ"));
    }
    for binding in &admitted.leaves {
        check_leaf_binding(source, binding)?;
    }
    let mut reference = Reference::new(source, admitted).map_err(Refused::Internal)?;
    let order = post_order(&source.context, &source.assertions, control)?;
    let mut values: FxHashMap<Term, Value> = FxHashMap::default();
    for (index, &term) in order.iter().enumerate() {
        if index.is_multiple_of(super::POLL_INTERVAL) {
            control.poll().map_err(Refused::Stopped)?;
        }
        let value = reference.value(term, &values).map_err(Refused::Internal)?;
        values.insert(term, value);
    }
    let mut expected = Vec::new();
    let mut wellformed = std::mem::take(&mut reference.wellformed);
    wellformed.sort_by(|left, right| (&left.0, left.1).cmp(&(&right.0, right.1)));
    expected.extend(wellformed.into_iter().map(|(_, _, term)| term));
    for assertion in &source.assertions {
        match values[assertion] {
            Value::Bool(term) => expected.push(term),
            _ => return Err(Refused::Internal("slot reference assertion".into())),
        }
    }
    reference.compare(snapshot, &expected, control)
}

pub(super) fn check_leaf_binding(
    source: &bridge::Input,
    binding: &super::shape::LeafBinding,
) -> Result<(), Refused> {
    let arguments = match binding.destination_side {
        0 => [binding.destination, binding.value],
        1 => [binding.value, binding.destination],
        _ => return Err(unbound("a leaf orientation outside its two operands")),
    };
    let view = source
        .context
        .term(binding.equality)
        .map_err(|_| unbound("a foreign leaf"))?;
    if view.operator != Operator::Equal || !view.arguments().eq(arguments) {
        return Err(unbound("a leaf differs from its original operands"));
    }
    Ok(())
}

fn unbound(reason: &str) -> Refused {
    Refused::Internal(format!("slot binding: {reason}"))
}

impl<'a> Reference<'a> {
    fn new(source: &'a bridge::Input, admitted: &'a Admitted) -> Result<Self, String> {
        let mut target = Context::try_new().map_err(target_error)?;
        let mut sorts = Vec::new();
        let mut constructors = Vec::new();
        let mut wellformed = Vec::new();
        let mut symbols = FxHashMap::default();
        for (index, shape) in admitted.shapes.iter().enumerate() {
            if *shape != SortShape::Enumeration {
                sorts.push(None);
                constructors.push(Vec::new());
                continue;
            }
            let sort = target
                .fresh_sort(names::enumeration(index))
                .map_err(target_error)?;
            let count = source.signature.sorts[index].constructors.len();
            let mut constants = Vec::with_capacity(count);
            for constructor in 0..count {
                let name = names::constructor(index, constructor);
                let declaration = target.declare(&name, &[], sort).map_err(target_error)?;
                symbols.insert(name, sort);
                constants.push(target.apply(declaration, &[]).map_err(target_error)?);
            }
            if count >= 2 {
                let distinct = target.distinct(&constants).map_err(target_error)?;
                wellformed.push((names::enumeration(index), 0, distinct));
            }
            sorts.push(Some(sort));
            constructors.push(constants);
        }
        Ok(Self {
            target,
            source,
            admitted,
            roles: roles(&source.signature),
            sorts,
            constructors,
            symbols,
            originals: FxHashMap::default(),
            heads: FxHashMap::default(),
            tails: FxHashMap::default(),
            wellformed,
        })
    }

    fn slots(&self) -> usize {
        self.admitted.bound
    }

    fn truth(&mut self, value: bool) -> Result<Term, String> {
        self.target.bool_const(value).map_err(target_error)
    }

    fn holds(&self, term: Term, value: bool) -> bool {
        self.target
            .term(term)
            .is_ok_and(|view| view.operator == Operator::BoolConst(value))
    }

    fn negate(&mut self, term: Term) -> Result<Term, String> {
        if self.holds(term, true) {
            return self.truth(false);
        }
        if self.holds(term, false) {
            return self.truth(true);
        }
        self.target.not(term).map_err(target_error)
    }

    fn all(&mut self, terms: Vec<Term>) -> Result<Term, String> {
        if terms.iter().any(|&term| self.holds(term, false)) {
            return self.truth(false);
        }
        let kept: Vec<Term> = terms
            .into_iter()
            .filter(|&t| !self.holds(t, true))
            .collect();
        match kept.len() {
            0 => self.truth(true),
            1 => Ok(kept[0]),
            _ => self.target.and(&kept).map_err(target_error),
        }
    }

    fn any(&mut self, terms: Vec<Term>) -> Result<Term, String> {
        if terms.iter().any(|&term| self.holds(term, true)) {
            return self.truth(true);
        }
        let kept: Vec<Term> = terms
            .into_iter()
            .filter(|&t| !self.holds(t, false))
            .collect();
        match kept.len() {
            0 => self.truth(false),
            1 => Ok(kept[0]),
            _ => self.target.or(&kept).map_err(target_error),
        }
    }

    fn same(&mut self, left: Term, right: Term) -> Result<Term, String> {
        if left == right {
            self.truth(true)
        } else if self.holds(left, true) {
            Ok(right)
        } else if self.holds(right, true) {
            Ok(left)
        } else if self.holds(left, false) {
            self.negate(right)
        } else if self.holds(right, false) {
            self.negate(left)
        } else {
            self.target.equal(left, right).map_err(target_error)
        }
    }

    fn choose(&mut self, condition: Term, then: Term, otherwise: Term) -> Result<Term, String> {
        if self.holds(condition, true) {
            Ok(then)
        } else if self.holds(condition, false) || then == otherwise {
            Ok(otherwise)
        } else if self.holds(then, true) && self.holds(otherwise, false) {
            Ok(condition)
        } else if self.holds(then, false) && self.holds(otherwise, true) {
            self.negate(condition)
        } else {
            self.target
                .ite(condition, then, otherwise)
                .map_err(target_error)
        }
    }

    fn same_values(&mut self, left: &Value, right: &Value) -> Result<Term, String> {
        let mut parts = Vec::new();
        match (left, right) {
            (Value::Bool(l), Value::Bool(r)) | (Value::Element(l), Value::Element(r)) => {
                return self.same(*l, *r)
            }
            (
                Value::List {
                    occupied: lo,
                    cells: lc,
                },
                Value::List {
                    occupied: ro,
                    cells: rc,
                },
            ) => {
                for slot in 0..lo.len() {
                    parts.push(self.same(lo[slot], ro[slot])?);
                }
                for slot in 0..lc.len() {
                    parts.push(self.same(lc[slot], rc[slot])?);
                }
            }
            (Value::Record(l), Value::Record(r)) => {
                for field in 0..l.len() {
                    parts.push(self.same_values(&l[field], &r[field])?);
                }
            }
            _ => return Err("slot reference equality of two shapes".into()),
        }
        self.all(parts)
    }

    fn choose_values(
        &mut self,
        condition: Term,
        then: &Value,
        otherwise: &Value,
    ) -> Result<Value, String> {
        match (then, otherwise) {
            (Value::Bool(t), Value::Bool(o)) => Ok(Value::Bool(self.choose(condition, *t, *o)?)),
            (Value::Element(t), Value::Element(o)) => {
                Ok(Value::Element(self.choose(condition, *t, *o)?))
            }
            (
                Value::List {
                    occupied: to,
                    cells: tc,
                },
                Value::List {
                    occupied: oo,
                    cells: oc,
                },
            ) => {
                let mut occupied = Vec::new();
                for slot in 0..to.len() {
                    occupied.push(self.choose(condition, to[slot], oo[slot])?);
                }
                let mut cells = Vec::new();
                for slot in 0..tc.len() {
                    cells.push(self.choose(condition, tc[slot], oc[slot])?);
                }
                Ok(Value::List { occupied, cells })
            }
            (Value::Record(t), Value::Record(o)) => {
                let mut fields = Vec::new();
                for field in 0..t.len() {
                    fields.push(self.choose_values(condition, &t[field], &o[field])?);
                }
                Ok(Value::Record(fields))
            }
            _ => Err("slot reference ite of two shapes".into()),
        }
    }

    fn symbol(&mut self, name: String, sort: Sort) -> Result<Term, String> {
        let declaration = self
            .target
            .declare(&name, &[], sort)
            .map_err(target_error)?;
        if self.symbols.insert(name, sort).is_some() {
            return Err("slot reference symbol declared twice".into());
        }
        self.target.apply(declaration, &[]).map_err(target_error)
    }

    fn element_domain(&mut self, term: Term, sort: usize) -> Result<Term, String> {
        let members = self.constructors[sort]
            .clone()
            .into_iter()
            .map(|constant| self.same(term, constant))
            .collect::<Result<Vec<_>, _>>()?;
        self.any(members)
    }

    fn element(&mut self, name: String, sort: usize) -> Result<Term, String> {
        let target = self.sorts[sort].ok_or("slot reference element sort")?;
        let term = self.symbol(name.clone(), target)?;
        let domain = self.element_domain(term, sort)?;
        self.wellformed.push((name, 0, domain));
        Ok(term)
    }

    fn list(&mut self, sort: usize, spell: &dyn Fn(Part) -> String) -> Result<Value, String> {
        let SortShape::List { element, .. } = self.admitted.shapes[sort] else {
            return Err("slot reference list sort".into());
        };
        let group = spell(Part::Whole);
        let padding = self.constructors[element][0];
        let element_sort = self.sorts[element].ok_or("slot reference element sort")?;
        let boolean = self.target.bool_sort();
        let mut occupied: Vec<Term> = Vec::new();
        let mut cells = Vec::new();
        let mut rules = Vec::new();
        for slot in 0..self.slots() {
            let occupancy = self.symbol(spell(Part::Occupied(slot)), boolean)?;
            let cell = self.symbol(spell(Part::Cell(slot)), element_sort)?;
            if let Some(&before) = occupied.last() {
                let vacant = self.negate(occupancy)?;
                rules.push(self.any(vec![vacant, before])?);
            }
            let padded = self.same(cell, padding)?;
            rules.push(self.any(vec![occupancy, padded])?);
            rules.push(self.element_domain(cell, element)?);
            occupied.push(occupancy);
            cells.push(cell);
        }
        for (index, rule) in rules.into_iter().enumerate() {
            self.wellformed.push((group.clone(), index, rule));
        }
        Ok(Value::List { occupied, cells })
    }

    fn original(&mut self, sort: Sort, symbol: u32, field: Option<usize>) -> Result<Value, String> {
        let boolean = self.target.bool_sort();
        if sort == self.source.context.bool_sort() {
            return Ok(Value::Bool(
                self.symbol(names::symbol(symbol, field, Part::Whole), boolean)?,
            ));
        }
        let index = self
            .source
            .signature
            .sort_index(sort)
            .ok_or("slot reference symbol sort")?;
        match self.admitted.shapes[index] {
            SortShape::Enumeration => Ok(Value::Element(
                self.element(names::symbol(symbol, field, Part::Whole), index)?,
            )),
            SortShape::List { .. } => self.list(index, &|part| names::symbol(symbol, field, part)),
            SortShape::Record => {
                let field_sorts = self.source.signature.sorts[index].constructors[0]
                    .fields
                    .clone();
                let mut fields = Vec::new();
                for (position, field_sort) in field_sorts.into_iter().enumerate() {
                    fields.push(self.original(field_sort, symbol, Some(position))?);
                }
                Ok(Value::Record(fields))
            }
        }
    }

    fn value(&mut self, term: Term, values: &FxHashMap<Term, Value>) -> Result<Value, String> {
        let view = self.source.context.term(term).map_err(super::term_error)?;
        let (operator, sort) = (view.operator, view.sort);
        let arguments: Vec<Value> = view.arguments().map(|a| values[&a].clone()).collect();
        let boolean = |value: &Value| match value {
            Value::Bool(term) => Ok(*term),
            _ => Err(String::from("slot reference non-Boolean")),
        };
        match operator {
            Operator::BoolConst(value) => Ok(Value::Bool(self.truth(value)?)),
            Operator::Not => Ok(Value::Bool(self.negate(boolean(&arguments[0])?)?)),
            Operator::And => {
                let terms = arguments.iter().map(boolean).collect::<Result<_, _>>()?;
                Ok(Value::Bool(self.all(terms)?))
            }
            Operator::Or => {
                let terms = arguments.iter().map(boolean).collect::<Result<_, _>>()?;
                Ok(Value::Bool(self.any(terms)?))
            }
            Operator::Implies => {
                let (l, r) = (boolean(&arguments[0])?, boolean(&arguments[1])?);
                Ok(Value::Bool(
                    self.target.implies(l, r).map_err(target_error)?,
                ))
            }
            Operator::Xor => {
                let (l, r) = (boolean(&arguments[0])?, boolean(&arguments[1])?);
                Ok(Value::Bool(self.target.xor(l, r).map_err(target_error)?))
            }
            Operator::Equal => Ok(Value::Bool(self.same_values(&arguments[0], &arguments[1])?)),
            Operator::Distinct => {
                let mut parts = Vec::new();
                for first in 0..arguments.len() {
                    for second in first + 1..arguments.len() {
                        let equal = self.same_values(&arguments[first], &arguments[second])?;
                        parts.push(self.negate(equal)?);
                    }
                }
                Ok(Value::Bool(self.all(parts)?))
            }
            Operator::Ite => {
                let condition = boolean(&arguments[0])?;
                self.choose_values(condition, &arguments[1], &arguments[2])
            }
            Operator::Apply(declaration) => self.apply(declaration, sort, &arguments),
            Operator::BitVector(_) => Err("slot reference bit-vector term".into()),
        }
    }

    fn apply(
        &mut self,
        declaration: Declaration,
        sort: Sort,
        arguments: &[Value],
    ) -> Result<Value, String> {
        let Some(role) = self.roles.get(&declaration).copied() else {
            if let Some(value) = self.originals.get(&declaration) {
                return Ok(value.clone());
            }
            let value = self.original(sort, symbol_index(declaration), None)?;
            self.originals.insert(declaration, value.clone());
            return Ok(value);
        };
        let slots = self.slots();
        match role {
            Role::Constructor(index, constructor) => match self.admitted.shapes[index] {
                SortShape::Enumeration => Ok(Value::Element(self.constructors[index][constructor])),
                SortShape::Record => Ok(Value::Record(arguments.to_vec())),
                SortShape::List {
                    cons,
                    head,
                    tail,
                    element,
                    ..
                } => {
                    if constructor != cons {
                        let unoccupied = self.truth(false)?;
                        return Ok(Value::List {
                            occupied: vec![unoccupied; slots],
                            cells: vec![self.constructors[element][0]; slots],
                        });
                    }
                    let (Value::Element(first), Value::List { occupied, cells }) =
                        (&arguments[head], &arguments[tail])
                    else {
                        return Err("slot reference cons".into());
                    };
                    let occupancy = self.truth(true)?;
                    let mut shifted_occupied = vec![occupancy];
                    let mut shifted_cells = vec![*first];
                    for slot in 0..slots - 1 {
                        shifted_occupied.push(occupied[slot]);
                        shifted_cells.push(cells[slot]);
                    }
                    Ok(Value::List {
                        occupied: shifted_occupied,
                        cells: shifted_cells,
                    })
                }
            },
            Role::Selector(index, _, field) => match self.admitted.shapes[index] {
                SortShape::Record => match &arguments[0] {
                    Value::Record(fields) => Ok(fields[field].clone()),
                    _ => Err("slot reference field".into()),
                },
                SortShape::List { head, element, .. } => {
                    let Value::List { occupied, cells } = arguments[0].clone() else {
                        return Err("slot reference selector".into());
                    };
                    if field == head {
                        let empty = match self.heads.get(&index) {
                            Some(&term) => term,
                            None => {
                                let term = self.element(names::empty_head(index), element)?;
                                self.heads.insert(index, term);
                                term
                            }
                        };
                        return Ok(Value::Element(self.choose(occupied[0], cells[0], empty)?));
                    }
                    let empty = match self.tails.get(&index) {
                        Some(value) => value.clone(),
                        None => {
                            let value = self.list(index, &|part| names::empty_tail(index, part))?;
                            self.tails.insert(index, value.clone());
                            value
                        }
                    };
                    let Value::List {
                        occupied: empty_occupied,
                        cells: empty_cells,
                    } = empty
                    else {
                        return Err("slot reference empty tail".into());
                    };
                    let unoccupied = self.truth(false)?;
                    let padding = self.constructors[element][0];
                    let mut next_occupied = Vec::new();
                    let mut next_cells = Vec::new();
                    for slot in 0..slots {
                        let (o, c) = if slot + 1 < slots {
                            (occupied[slot + 1], cells[slot + 1])
                        } else {
                            (unoccupied, padding)
                        };
                        next_occupied.push(self.choose(occupied[0], o, empty_occupied[slot])?);
                        next_cells.push(self.choose(occupied[0], c, empty_cells[slot])?);
                    }
                    Ok(Value::List {
                        occupied: next_occupied,
                        cells: next_cells,
                    })
                }
                SortShape::Enumeration => Err("slot reference enumeration selector".into()),
            },
            Role::Tester(index, constructor) => {
                match (self.admitted.shapes[index], &arguments[0]) {
                    (SortShape::Enumeration, Value::Element(element)) => {
                        let constant = self.constructors[index][constructor];
                        Ok(Value::Bool(self.same(*element, constant)?))
                    }
                    (SortShape::List { cons, .. }, Value::List { occupied, .. }) => {
                        let first = occupied[0];
                        Ok(Value::Bool(if constructor == cons {
                            first
                        } else {
                            self.negate(first)?
                        }))
                    }
                    (SortShape::Record, _) => Ok(Value::Bool(self.truth(true)?)),
                    _ => Err("slot reference tester".into()),
                }
            }
        }
    }

    /// Compares the snapshot with the expected assertions, node for node.
    fn compare(
        &self,
        snapshot: &QuerySnapshot,
        expected: &[Term],
        control: &CheckControl,
    ) -> Result<(), Refused> {
        let table = snapshot.term_table();
        if !table.assumption_nodes().is_empty() || !snapshot.assumptions().is_empty() {
            return Err(unbound("the query has assumptions"));
        }
        if snapshot.live_definitions().len() != 0 {
            return Err(unbound("the query has definitions"));
        }
        let mut sorts: FxHashMap<Sort, Sort> = FxHashMap::default();
        sorts.insert(snapshot.bool_sort(), self.target.bool_sort());
        let mut sort_names = FxHashMap::default();
        for (sort, captured) in snapshot.live_sorts() {
            let name = captured
                .name
                .clone()
                .ok_or_else(|| unbound("an unnamed sort"))?;
            let index = self
                .sorts
                .iter()
                .position(|&target| {
                    target.is_some_and(|target| {
                        self.target.sort_name(target).ok().flatten() == Some(name.as_str())
                    })
                })
                .ok_or_else(|| unbound("a sort the reduction does not declare"))?;
            if sort_names.insert(name, sort).is_some() {
                return Err(unbound("a sort declared twice"));
            }
            sorts.insert(sort, self.sorts[index].expect("an enumeration sort"));
        }
        if sort_names.len() != self.sorts.iter().flatten().count() {
            return Err(unbound("a missing sort"));
        }
        let mut declarations: FxHashMap<Declaration, String> = FxHashMap::default();
        let mut seen_names = FxHashMap::default();
        for (declaration, captured) in snapshot.live_declarations() {
            if !captured.arguments.is_empty() {
                return Err(unbound("a declaration with arguments"));
            }
            let expected = self
                .symbols
                .get(&captured.name)
                .ok_or_else(|| unbound("a symbol the reduction does not declare"))?;
            if sorts.get(&captured.result) != Some(expected) {
                return Err(unbound("a symbol of the wrong sort"));
            }
            if seen_names
                .insert(captured.name.clone(), declaration)
                .is_some()
            {
                return Err(unbound("one name declared twice"));
            }
            declarations.insert(declaration, captured.name.clone());
        }
        if declarations.len() != self.symbols.len() {
            return Err(unbound("a missing symbol"));
        }
        let roots = table.assertion_nodes();
        if roots.len() != expected.len() {
            return Err(unbound("the assertion count differs"));
        }
        let mut matched: FxHashMap<u32, Term> = FxHashMap::default();
        let mut pending: Vec<(u32, Term)> = roots
            .iter()
            .copied()
            .zip(expected.iter().copied())
            .collect();
        let mut steps = 0usize;
        while let Some((node, term)) = pending.pop() {
            steps += 1;
            if steps.is_multiple_of(super::POLL_INTERVAL) {
                control.poll().map_err(Refused::Stopped)?;
            }
            if let Some(&previous) = matched.get(&node) {
                if previous != term {
                    return Err(unbound("one query node for two expected terms"));
                }
                continue;
            }
            matched.insert(node, term);
            let captured = table.node(node);
            let view = self
                .target
                .term(term)
                .map_err(|e| Refused::Internal(target_error(e)))?;
            if sorts.get(&captured.sort) != Some(&view.sort) {
                return Err(unbound("a node of the wrong sort"));
            }
            let same_operator = match (captured.operator, view.operator) {
                (Operator::Apply(left), Operator::Apply(right)) => {
                    let left = declarations.get(&left);
                    let right = self.target.declaration_name(right).ok();
                    left.is_some() && left.map(String::as_str) == right
                }
                (left, right) => left == right,
            };
            if !same_operator {
                return Err(unbound("a node of another operator"));
            }
            let arguments = table.args(node);
            if arguments.len() != view.arguments().len() {
                return Err(unbound("a node of another arity"));
            }
            pending.extend(arguments.iter().copied().zip(view.arguments()));
        }
        Ok(())
    }
}
