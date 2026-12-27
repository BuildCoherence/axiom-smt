//! The slot reduction of an admitted script into a QF_UF query, built through a `Session`.
//!
//! Normal form (the validator's reference translation in `bind` builds the same terms):
//! - An element of an enumeration with `K` constructors is `B = ceil(log2 K)` Booleans, the
//!   binary index of its constructor, least significant first; constructor `c` is the constants
//!   of `c`'s bits, and a fresh element's Booleans are named by `names::bit`.
//! - A list value is `N` occupancy Booleans and `N` cells of its element sort; a record value is
//!   its field values; an original constant gets fresh symbols named by `names::symbol`.
//! - `nil` is unoccupied padding cells (constructor 0 of the element); `cons(h, t)` shifts `t` one
//!   slot right and drops its last slot; `tail(t)` shifts left when `t` is occupied, else is the
//!   fresh `slot_tl` value; `head(t)` is cell 0 when occupied, else the fresh `slot_hd` constant;
//!   a list tester is slot 0's occupancy; an enumeration tester is an equality with its constant.
//! - Equality, `distinct` and `ite` act component-wise: occupancies, then cells, then fields, an
//!   element bit by bit; the conjunction of a list equality lists every occupancy equality, then
//!   every bit equality cell by cell.
//! - Connectives fold constants and equal arguments: `not` of a constant; `and`/`or` drop neutral
//!   constants, become the absorbing constant, the neutral constant when empty, or their one
//!   argument; `=` of equal terms is `true` and against a Boolean constant is the other side or its
//!   negation; `ite` with a constant condition or equal branches is that branch, and over `true`
//!   and `false` is its condition or its negation.
//! - Wellformedness, asserted first in `(group, index)` order: per fresh list value, for each slot
//!   `i`, `(or (not o_i) o_{i-1})` for `i > 0`, `(or o_i (= c_i pad))`, and the cell's domain;
//!   per fresh enumeration element its domain. A domain bounds the index by `K - 1`, folded from
//!   the least significant bit: `(or (not b_j) r)` under a one bit of `K - 1`, else
//!   `(and (not b_j) r)`, from `r = true`; it is `true`, and not asserted, when `K` is a power of
//!   two. Then one translated assertion per original assertion, in order,
//!   followed by the optional exclusion of incompatible stack endpoints.

use crate::check_control::CheckControl;
use crate::engine::datatype::bridge;
use crate::engine::datatype::prepare::{roles, Role};
use crate::engine::hash::FxHashMap;
use crate::query::{CheckLimits, QuerySnapshot};
use crate::session::Session;
use crate::term::{Declaration, Operator, Sort, Term};

use super::names::{self, Part};
use super::{code_width, post_order, symbol_index, Admitted, Refused, SortShape, Value};

/// A reduced query: its exact captured snapshot, and the values the reduction gave every
/// original constant and every empty-list selector, for decoding a model.
pub(crate) struct Reduction {
    pub(crate) snapshot: QuerySnapshot,
    pub(super) cut: Option<super::TransferCut>,
    pub(super) guided: Option<QuerySnapshot>,
    pub(crate) constants: FxHashMap<Declaration, Value>,
    pub(crate) empty_heads: FxHashMap<usize, Vec<Term>>,
    pub(crate) empty_tails: FxHashMap<usize, Value>,
}

struct Producer<'a> {
    session: Session,
    source: &'a bridge::Input,
    admitted: &'a Admitted,
    roles: std::collections::HashMap<Declaration, Role>,
    /// Each enumeration's constructor codes; empty for other sorts.
    constructors: Vec<Vec<Vec<Term>>>,
    constants: FxHashMap<Declaration, Value>,
    empty_heads: FxHashMap<usize, Vec<Term>>,
    empty_tails: FxHashMap<usize, Value>,
    wellformed: Vec<(String, usize, Term)>,
}

fn session_error(error: impl std::fmt::Debug) -> String {
    format!("slot session: {error:?}")
}

/// Builds the reduced query of an admitted script.
pub(crate) fn reduce(
    source: &bridge::Input,
    admitted: &Admitted,
    control: &CheckControl,
) -> Result<Reduction, Refused> {
    let mut producer = Producer::new(source, admitted).map_err(Refused::Internal)?;
    let order = post_order(&source.context, &source.assertions, control)?;
    let mut values: FxHashMap<Term, Value> = FxHashMap::default();
    for (index, &term) in order.iter().enumerate() {
        if index.is_multiple_of(super::POLL_INTERVAL) {
            control.poll().map_err(Refused::Stopped)?;
        }
        let value = producer
            .translate(term, &values)
            .map_err(Refused::Internal)?;
        values.insert(term, value);
    }
    let search = match &admitted.transfers {
        Some(pair) => pair.search(control)?,
        None => super::TransferSearch::Open,
    };
    producer.finish(&values, search).map_err(Refused::Internal)
}

impl<'a> Producer<'a> {
    fn new(source: &'a bridge::Input, admitted: &'a Admitted) -> Result<Self, String> {
        let mut session = Session::try_new().map_err(session_error)?;
        let truths = [
            session
                .construct(Operator::BoolConst(false), &[])
                .map_err(session_error)?,
            session
                .construct(Operator::BoolConst(true), &[])
                .map_err(session_error)?,
        ];
        let mut constructors = Vec::with_capacity(admitted.shapes.len());
        for (index, shape) in admitted.shapes.iter().enumerate() {
            if *shape != SortShape::Enumeration {
                constructors.push(Vec::new());
                continue;
            }
            let count = source.signature.sorts[index].constructors.len();
            let width = code_width(count);
            constructors.push(
                (0..count)
                    .map(|constructor| {
                        (0..width)
                            .map(|bit| truths[(constructor >> bit) & 1])
                            .collect()
                    })
                    .collect(),
            );
        }
        Ok(Self {
            session,
            source,
            admitted,
            roles: roles(&source.signature),
            constructors,
            constants: FxHashMap::default(),
            empty_heads: FxHashMap::default(),
            empty_tails: FxHashMap::default(),
            wellformed: Vec::new(),
        })
    }

    fn bound(&self) -> usize {
        self.admitted.bound
    }

    fn construct(&mut self, operator: Operator, arguments: &[Term]) -> Result<Term, String> {
        self.session
            .construct(operator, arguments)
            .map_err(session_error)
    }

    fn constant(&mut self, value: bool) -> Result<Term, String> {
        self.construct(Operator::BoolConst(value), &[])
    }

    fn is_constant(&self, term: Term, value: bool) -> bool {
        self.session
            .term(term)
            .is_ok_and(|view| view.operator == Operator::BoolConst(value))
    }

    fn not(&mut self, term: Term) -> Result<Term, String> {
        for value in [true, false] {
            if self.is_constant(term, value) {
                return self.constant(!value);
            }
        }
        self.construct(Operator::Not, &[term])
    }

    fn junction(&mut self, operator: Operator, terms: &[Term]) -> Result<Term, String> {
        let neutral = operator == Operator::And;
        if terms.iter().any(|&term| self.is_constant(term, !neutral)) {
            return self.constant(!neutral);
        }
        let kept: Vec<Term> = terms
            .iter()
            .copied()
            .filter(|&term| !self.is_constant(term, neutral))
            .collect();
        match kept.as_slice() {
            [] => self.constant(neutral),
            [one] => Ok(*one),
            _ => self.construct(operator, &kept),
        }
    }

    fn equal(&mut self, left: Term, right: Term) -> Result<Term, String> {
        if left == right {
            return self.constant(true);
        }
        if self.is_constant(left, true) {
            return Ok(right);
        }
        if self.is_constant(right, true) {
            return Ok(left);
        }
        if self.is_constant(left, false) {
            return self.not(right);
        }
        if self.is_constant(right, false) {
            return self.not(left);
        }
        self.construct(Operator::Equal, &[left, right])
    }

    fn ite(&mut self, condition: Term, then: Term, otherwise: Term) -> Result<Term, String> {
        if self.is_constant(condition, true) {
            return Ok(then);
        }
        if self.is_constant(condition, false) || then == otherwise {
            return Ok(otherwise);
        }
        if self.is_constant(then, true) && self.is_constant(otherwise, false) {
            return Ok(condition);
        }
        if self.is_constant(then, false) && self.is_constant(otherwise, true) {
            return self.not(condition);
        }
        self.construct(Operator::Ite, &[condition, then, otherwise])
    }

    /// The bit equalities of two elements, appended to `parts`.
    fn equal_bits(
        &mut self,
        left: &[Term],
        right: &[Term],
        parts: &mut Vec<Term>,
    ) -> Result<(), String> {
        if left.len() != right.len() {
            return Err("slot equality of two element widths".into());
        }
        for (left, right) in left.iter().zip(right) {
            parts.push(self.equal(*left, *right)?);
        }
        Ok(())
    }

    fn equal_elements(&mut self, left: &[Term], right: &[Term]) -> Result<Term, String> {
        let mut parts = Vec::with_capacity(left.len());
        self.equal_bits(left, right, &mut parts)?;
        self.junction(Operator::And, &parts)
    }

    fn ite_bits(
        &mut self,
        condition: Term,
        then: &[Term],
        otherwise: &[Term],
    ) -> Result<Vec<Term>, String> {
        if then.len() != otherwise.len() {
            return Err("slot ite of two element widths".into());
        }
        then.iter()
            .zip(otherwise)
            .map(|(then, otherwise)| self.ite(condition, *then, *otherwise))
            .collect()
    }

    fn equal_values(&mut self, left: &Value, right: &Value) -> Result<Term, String> {
        match (left, right) {
            (Value::Bool(left), Value::Bool(right)) => self.equal(*left, *right),
            (Value::Element(left), Value::Element(right)) => self.equal_elements(left, right),
            (
                Value::List {
                    occupied: left_occupied,
                    cells: left_cells,
                },
                Value::List {
                    occupied: right_occupied,
                    cells: right_cells,
                },
            ) => {
                let mut parts = Vec::with_capacity(2 * left_cells.len());
                for (left, right) in left_occupied.iter().zip(right_occupied) {
                    parts.push(self.equal(*left, *right)?);
                }
                for (left, right) in left_cells.iter().zip(right_cells) {
                    self.equal_bits(left, right, &mut parts)?;
                }
                self.junction(Operator::And, &parts)
            }
            (Value::Record(left), Value::Record(right)) => {
                let mut parts = Vec::with_capacity(left.len());
                for (left, right) in left.iter().zip(right) {
                    parts.push(self.equal_values(left, right)?);
                }
                self.junction(Operator::And, &parts)
            }
            _ => Err("slot equality of two shapes".into()),
        }
    }

    fn ite_values(
        &mut self,
        condition: Term,
        then: &Value,
        otherwise: &Value,
    ) -> Result<Value, String> {
        Ok(match (then, otherwise) {
            (Value::Bool(then), Value::Bool(otherwise)) => {
                Value::Bool(self.ite(condition, *then, *otherwise)?)
            }
            (Value::Element(then), Value::Element(otherwise)) => {
                Value::Element(self.ite_bits(condition, then, otherwise)?)
            }
            (
                Value::List {
                    occupied: then_occupied,
                    cells: then_cells,
                },
                Value::List {
                    occupied: otherwise_occupied,
                    cells: otherwise_cells,
                },
            ) => {
                let mut occupied = Vec::with_capacity(then_occupied.len());
                for (then, otherwise) in then_occupied.iter().zip(otherwise_occupied) {
                    occupied.push(self.ite(condition, *then, *otherwise)?);
                }
                let mut cells = Vec::with_capacity(then_cells.len());
                for (then, otherwise) in then_cells.iter().zip(otherwise_cells) {
                    cells.push(self.ite_bits(condition, then, otherwise)?);
                }
                Value::List { occupied, cells }
            }
            (Value::Record(then), Value::Record(otherwise)) => {
                let mut fields = Vec::with_capacity(then.len());
                for (then, otherwise) in then.iter().zip(otherwise) {
                    fields.push(self.ite_values(condition, then, otherwise)?);
                }
                Value::Record(fields)
            }
            _ => return Err("slot ite of two shapes".into()),
        })
    }

    /// The fresh Booleans of an element `name` of enumeration `sort`.
    fn element_symbol(&mut self, name: String, sort: usize) -> Result<Vec<Term>, String> {
        if self.admitted.shapes[sort] != SortShape::Enumeration {
            return Err("slot element of a non-enumeration".into());
        }
        let width = code_width(self.constructors[sort].len());
        (0..width)
            .map(|bit| self.fresh_bool(names::bit(&name, bit)))
            .collect()
    }

    /// The index `bits` spell is at most the last constructor of `sort`.
    fn domain(&mut self, bits: &[Term], sort: usize) -> Result<Term, String> {
        let last = self.constructors[sort].len().saturating_sub(1);
        let mut bounded = self.constant(true)?;
        for (index, &bit) in bits.iter().enumerate() {
            let clear = self.not(bit)?;
            let operator = if (last >> index) & 1 == 1 {
                Operator::Or
            } else {
                Operator::And
            };
            bounded = self.junction(operator, &[clear, bounded])?;
        }
        Ok(bounded)
    }

    /// A fresh element `name` of enumeration `sort`, its domain the one constraint of its group
    /// unless the domain holds.
    fn fresh_element(&mut self, name: String, sort: usize) -> Result<Vec<Term>, String> {
        let bits = self.element_symbol(name.clone(), sort)?;
        let domain = self.domain(&bits, sort)?;
        if !self.is_constant(domain, true) {
            self.wellformed.push((name, 0, domain));
        }
        Ok(bits)
    }

    fn fresh_bool(&mut self, name: String) -> Result<Term, String> {
        let boolean = self.session.bool_sort();
        let declaration = self
            .session
            .declare(name, &[], boolean)
            .map_err(session_error)?;
        self.session.apply(declaration, &[]).map_err(session_error)
    }

    /// A fresh list value of list sort `sort` whose symbols `name` spells, with its
    /// wellformedness.
    fn fresh_list(
        &mut self,
        sort: usize,
        name: &dyn Fn(Part) -> String,
        group: &str,
    ) -> Result<Value, String> {
        let SortShape::List { element, .. } = self.admitted.shapes[sort] else {
            return Err("slot list of a non-list".into());
        };
        let padding = self.constructors[element][0].clone();
        let mut occupied = Vec::with_capacity(self.bound());
        let mut cells = Vec::with_capacity(self.bound());
        let mut index = 0;
        for slot in 0..self.bound() {
            let occupancy = self.fresh_bool(name(Part::Occupied(slot)))?;
            let cell = self.element_symbol(name(Part::Cell(slot)), element)?;
            if slot > 0 {
                let empty = self.not(occupancy)?;
                let prefix = self.junction(Operator::Or, &[empty, occupied[slot - 1]])?;
                self.wellformed.push((group.to_owned(), index, prefix));
                index += 1;
            }
            let padded = self.equal_elements(&cell, &padding)?;
            let padding_rule = self.junction(Operator::Or, &[occupancy, padded])?;
            self.wellformed
                .push((group.to_owned(), index, padding_rule));
            index += 1;
            let domain = self.domain(&cell, element)?;
            if !self.is_constant(domain, true) {
                self.wellformed.push((group.to_owned(), index, domain));
                index += 1;
            }
            occupied.push(occupancy);
            cells.push(cell);
        }
        Ok(Value::List { occupied, cells })
    }

    /// The value of a fresh symbol of `sort` for original symbol `symbol`, record field `field`.
    fn fresh(&mut self, sort: Sort, symbol: u32, field: Option<usize>) -> Result<Value, String> {
        if sort == self.source.context.bool_sort() {
            return Ok(Value::Bool(self.fresh_bool(names::symbol(
                symbol,
                field,
                Part::Whole,
            ))?));
        }
        let index = self
            .source
            .signature
            .sort_index(sort)
            .ok_or("slot symbol of another sort")?;
        let group = names::symbol(symbol, field, Part::Whole);
        match self.admitted.shapes[index] {
            SortShape::Enumeration => Ok(Value::Element(self.fresh_element(group, index)?)),
            SortShape::List { .. } => {
                self.fresh_list(index, &|part| names::symbol(symbol, field, part), &group)
            }
            SortShape::Record => {
                if field.is_some() {
                    return Err("slot nested record".into());
                }
                let fields = self.source.signature.sorts[index].constructors[0]
                    .fields
                    .clone();
                let mut values = Vec::with_capacity(fields.len());
                for (field, field_sort) in fields.into_iter().enumerate() {
                    values.push(self.fresh(field_sort, symbol, Some(field))?);
                }
                Ok(Value::Record(values))
            }
        }
    }

    fn empty_head(&mut self, sort: usize) -> Result<Vec<Term>, String> {
        if let Some(bits) = self.empty_heads.get(&sort) {
            return Ok(bits.clone());
        }
        let SortShape::List { element, .. } = self.admitted.shapes[sort] else {
            return Err("slot head of a non-list".into());
        };
        let bits = self.fresh_element(names::empty_head(sort), element)?;
        self.empty_heads.insert(sort, bits.clone());
        Ok(bits)
    }

    fn empty_tail(&mut self, sort: usize) -> Result<Value, String> {
        if let Some(value) = self.empty_tails.get(&sort) {
            return Ok(value.clone());
        }
        let group = names::empty_tail(sort, Part::Whole);
        let value = self.fresh_list(sort, &|part| names::empty_tail(sort, part), &group)?;
        self.empty_tails.insert(sort, value.clone());
        Ok(value)
    }

    fn translate(&mut self, term: Term, values: &FxHashMap<Term, Value>) -> Result<Value, String> {
        let view = self.source.context.term(term).map_err(super::term_error)?;
        let operator = view.operator;
        let sort = view.sort;
        let arguments: Vec<Term> = view.arguments().collect();
        let argument = |index: usize| -> &Value { &values[&arguments[index]] };
        let boolean = |value: &Value| -> Result<Term, String> {
            match value {
                Value::Bool(term) => Ok(*term),
                _ => Err("slot connective over a non-Boolean".into()),
            }
        };
        Ok(match operator {
            Operator::BoolConst(value) => Value::Bool(self.constant(value)?),
            Operator::Not => Value::Bool(self.not(boolean(argument(0))?)?),
            Operator::And | Operator::Or => {
                let terms = (0..arguments.len())
                    .map(|index| boolean(argument(index)))
                    .collect::<Result<Vec<_>, _>>()?;
                Value::Bool(self.junction(operator, &terms)?)
            }
            Operator::Implies | Operator::Xor => {
                let terms = [boolean(argument(0))?, boolean(argument(1))?];
                Value::Bool(self.construct(operator, &terms)?)
            }
            Operator::Equal => {
                let (left, right) = (argument(0).clone(), argument(1).clone());
                Value::Bool(self.equal_values(&left, &right)?)
            }
            Operator::Distinct => {
                let mut parts = Vec::new();
                for first in 0..arguments.len() {
                    for second in first + 1..arguments.len() {
                        let (left, right) = (argument(first).clone(), argument(second).clone());
                        let equal = self.equal_values(&left, &right)?;
                        parts.push(self.not(equal)?);
                    }
                }
                Value::Bool(self.junction(Operator::And, &parts)?)
            }
            Operator::Ite => {
                let condition = boolean(argument(0))?;
                let (then, otherwise) = (argument(1).clone(), argument(2).clone());
                self.ite_values(condition, &then, &otherwise)?
            }
            Operator::Apply(declaration) => match self.roles.get(&declaration).copied() {
                None => {
                    if let Some(value) = self.constants.get(&declaration) {
                        return Ok(value.clone());
                    }
                    let value = self.fresh(sort, symbol_index(declaration), None)?;
                    self.constants.insert(declaration, value.clone());
                    value
                }
                Some(Role::Constructor(index, constructor)) => match self.admitted.shapes[index] {
                    SortShape::Enumeration => {
                        Value::Element(self.constructors[index][constructor].clone())
                    }
                    SortShape::List {
                        cons,
                        head,
                        tail,
                        element,
                        ..
                    } => {
                        if constructor != cons {
                            let padding = self.constructors[element][0].clone();
                            let unoccupied = self.constant(false)?;
                            Value::List {
                                occupied: vec![unoccupied; self.bound()],
                                cells: vec![padding; self.bound()],
                            }
                        } else {
                            let Value::Element(first) = argument(head).clone() else {
                                return Err("slot cons of a non-element".into());
                            };
                            let Value::List {
                                occupied: rest_occupied,
                                cells: rest_cells,
                            } = argument(tail).clone()
                            else {
                                return Err("slot cons onto a non-list".into());
                            };
                            let occupancy = self.constant(true)?;
                            let mut occupied = vec![occupancy];
                            occupied.extend_from_slice(&rest_occupied[..self.bound() - 1]);
                            let mut cells = vec![first];
                            cells.extend(rest_cells[..self.bound() - 1].iter().cloned());
                            Value::List { occupied, cells }
                        }
                    }
                    SortShape::Record => {
                        Value::Record((0..arguments.len()).map(|i| argument(i).clone()).collect())
                    }
                },
                Some(Role::Selector(index, _, field)) => match self.admitted.shapes[index] {
                    SortShape::Record => {
                        let Value::Record(fields) = argument(0) else {
                            return Err("slot field of a non-record".into());
                        };
                        fields[field].clone()
                    }
                    SortShape::List { head, element, .. } => {
                        let Value::List { occupied, cells } = argument(0).clone() else {
                            return Err("slot selector of a non-list".into());
                        };
                        if field == head {
                            let empty = self.empty_head(index)?;
                            Value::Element(self.ite_bits(occupied[0], &cells[0], &empty)?)
                        } else {
                            let Value::List {
                                occupied: empty_occupied,
                                cells: empty_cells,
                            } = self.empty_tail(index)?
                            else {
                                return Err("slot empty tail of a non-list".into());
                            };
                            let padding = self.constructors[element][0].clone();
                            let unoccupied = self.constant(false)?;
                            let mut shifted_occupied = Vec::with_capacity(self.bound());
                            let mut shifted_cells = Vec::with_capacity(self.bound());
                            for slot in 0..self.bound() {
                                let next_occupied =
                                    occupied.get(slot + 1).copied().unwrap_or(unoccupied);
                                let next_cell = cells.get(slot + 1).unwrap_or(&padding).clone();
                                shifted_occupied.push(self.ite(
                                    occupied[0],
                                    next_occupied,
                                    empty_occupied[slot],
                                )?);
                                shifted_cells.push(self.ite_bits(
                                    occupied[0],
                                    &next_cell,
                                    &empty_cells[slot],
                                )?);
                            }
                            Value::List {
                                occupied: shifted_occupied,
                                cells: shifted_cells,
                            }
                        }
                    }
                    SortShape::Enumeration => return Err("slot selector of an enumeration".into()),
                },
                Some(Role::Tester(index, constructor)) => match self.admitted.shapes[index] {
                    SortShape::Enumeration => {
                        let Value::Element(element) = argument(0).clone() else {
                            return Err("slot tester of a non-element".into());
                        };
                        let constant = self.constructors[index][constructor].clone();
                        Value::Bool(self.equal_elements(&element, &constant)?)
                    }
                    SortShape::List { cons, .. } => {
                        let Value::List { occupied, .. } = argument(0) else {
                            return Err("slot tester of a non-list".into());
                        };
                        let first = occupied[0];
                        if constructor == cons {
                            Value::Bool(first)
                        } else {
                            Value::Bool(self.not(first)?)
                        }
                    }
                    SortShape::Record => Value::Bool(self.constant(true)?),
                },
            },
            Operator::BitVector(_) => return Err("slot bit-vector term".into()),
        })
    }

    // Occupied slots form a prefix. The last occupied and first empty
    // slots suffice to fix the height without fixing any element values.
    fn guided_query(&mut self, heights: &[[usize; 3]]) -> Option<QuerySnapshot> {
        let records = &self.admitted.transfers.as_ref()?.records;
        if heights.is_empty() || heights.len() + 1 != records.len() {
            return None;
        }
        let mut assumptions = Vec::new();
        for (record, lengths) in records.iter().zip(heights) {
            let Value::Record(fields) = self.constants.get(record)? else {
                return None;
            };
            for (field, &length) in fields.iter().zip(lengths) {
                let Value::List { occupied, .. } = field else {
                    return None;
                };
                if length > 0 {
                    assumptions.push(*occupied.get(length - 1)?);
                }
                if let Some(&empty) = occupied.get(length) {
                    assumptions.push(self.session.construct(Operator::Not, &[empty]).ok()?);
                }
            }
        }
        self.session
            .prepare_query(&assumptions, CheckLimits::default())
            .ok()
    }

    fn finish(
        mut self,
        values: &FxHashMap<Term, Value>,
        search: super::TransferSearch,
    ) -> Result<Reduction, String> {
        let (cut, plan) = match search {
            super::TransferSearch::Open => (None, None),
            super::TransferSearch::Cut(cut) => (Some(cut), None),
            super::TransferSearch::Plan(heights) => (None, Some(heights)),
        };
        let mut translated = Vec::with_capacity(self.source.assertions.len());
        for assertion in &self.source.assertions {
            let Value::Bool(term) = values[assertion] else {
                return Err("slot assertion of a non-Boolean".into());
            };
            translated.push(term);
        }
        let mut wellformed = std::mem::take(&mut self.wellformed);
        wellformed.sort_by(|left, right| (&left.0, left.1).cmp(&(&right.0, right.1)));
        for (_, _, term) in wellformed {
            self.session.assert(term, None).map_err(session_error)?;
        }
        for term in translated {
            self.session.assert(term, None).map_err(session_error)?;
        }
        // A foreign admission may refer to terms outside this translation.
        // Omit the optional exclusion then. Binding still re-derives the
        // admission and the complete expected assertion sequence.
        if let Some(terms) = self
            .admitted
            .transfers
            .as_ref()
            .filter(|pair| cut.is_some() || pair.too_far())
            .and_then(|pair| {
                pair.equalities
                    .iter()
                    .map(|eq| match values.get(eq) {
                        Some(Value::Bool(term)) => Some(*term),
                        _ => None,
                    })
                    .collect::<Option<Vec<_>>>()
            })
        {
            let both = self.junction(Operator::And, &terms)?;
            let exclusion = self.not(both)?;
            self.session
                .assert(exclusion, None)
                .map_err(session_error)?;
        }
        let guided = plan.and_then(|heights| self.guided_query(&heights));
        let snapshot = self
            .session
            .prepare_query(&[], CheckLimits::default())
            .map_err(session_error)?;
        Ok(Reduction {
            snapshot,
            cut,
            guided,
            constants: self.constants,
            empty_heads: self.empty_heads,
            empty_tails: self.empty_tails,
        })
    }
}
