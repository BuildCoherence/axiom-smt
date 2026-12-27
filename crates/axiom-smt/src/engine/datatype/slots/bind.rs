//! The validator's binding of the original script to the solved query: an independent reference
//! translation of every original assertion into the normal form of `reduce`, in a context of its
//! own, compared node for node with the exact snapshot the checking certificate refuted.
//!
//! The snapshot must hold no assumption, no definition and no sort, declare exactly the
//! reference's symbols (each a nullary Boolean, one declaration per name), and assert
//! the reference's wellformedness constraints in order, then the translation of each original
//! assertion in order, then any independently established endpoint exclusion.

use std::collections::HashMap;

use crate::check_control::CheckControl;
use crate::engine::datatype::bridge;
use crate::engine::datatype::prepare::{roles, Role};
use crate::engine::hash::FxHashMap;
use crate::query::QuerySnapshot;
use crate::term::{Context, Declaration, Operator, Sort, Term};

use super::names::{self, Part};
use super::{code_width, post_order, symbol_index, Admitted, Refused, SortShape, Value};

struct Reference<'a> {
    target: Context,
    source: &'a bridge::Input,
    admitted: &'a Admitted,
    roles: HashMap<Declaration, Role>,
    /// Each enumeration's constructor codes; empty for other sorts.
    constructors: Vec<Vec<Vec<Term>>>,
    symbols: FxHashMap<String, Sort>,
    originals: FxHashMap<Declaration, Value>,
    heads: FxHashMap<usize, Vec<Term>>,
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
    cut: Option<&super::TransferCut>,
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
    if let Some(pair) = verified.transfers.as_ref() {
        if let Some(states) = cut {
            check_cut(states, &pair.start, &pair.goal, pair.steps, control)?;
        }
        if cut.is_some() || incompatible(&pair.start, &pair.goal, pair.steps) {
            let mut endpoints = Vec::new();
            for eq in pair.equalities {
                let Some(Value::Bool(term)) = values.get(&eq) else {
                    return Err(unbound("non-Boolean endpoint"));
                };
                endpoints.push(*term);
            }
            let both = reference.all(endpoints).map_err(Refused::Internal)?;
            expected.push(reference.negate(both).map_err(Refused::Internal)?);
        }
    } else if cut.is_some() {
        return Err(unbound("transfer proof without endpoints"));
    }
    reference.compare(snapshot, &expected, control)
}

// Induct on the number of moves left. No recorded state is the goal.
// For any positive budget covered by an entry, stuttering stays covered,
// and each transfer must lead to another covered state or a proved bound.
pub(super) fn check_cut(
    states: &super::TransferCut,
    start: &super::Stacks,
    goal: &super::Stacks,
    steps: usize,
    control: &CheckControl,
) -> Result<(), Refused> {
    // Ignoring guards permits every inverse move too. A cut from
    // either endpoint therefore excludes a path in the original direction.
    let (start, goal) = if states.contains_key(start) {
        (start, goal)
    } else {
        (goal, start)
    };
    if states.len() > super::MAX_CUT_STATES
        || states.get(start) != Some(&steps)
        || states.contains_key(goal)
    {
        return Err(unbound("transfer proof endpoints"));
    }
    for (state, &budget) in states {
        control.poll().map_err(Refused::Stopped)?;
        if budget > steps || state.iter().map(Vec::len).sum::<usize>() > 64 {
            return Err(unbound("transfer proof limits"));
        }
        if budget == 0 {
            continue;
        }
        for i in 0..3 {
            for j in 0..3 {
                if i == j || state[i].is_empty() {
                    continue;
                }
                let mut successor = state.clone();
                let top = successor[i].remove(0);
                successor[j].insert(0, top);
                if states.get(&successor).is_none_or(|&left| left < budget - 1)
                    && !incompatible(&successor, goal, budget - 1)
                {
                    return Err(unbound("uncovered transfer"));
                }
            }
        }
    }
    Ok(())
}

// Check the move bound by a common-subsequence table and all six
// topological orders of direct transfers. The shape pass re-established
// unique identities, literal endpoints, and every step's transfer rule.
pub(super) fn incompatible(
    start: &[Vec<Declaration>; 3],
    goal: &[Vec<Declaration>; 3],
    steps: usize,
) -> bool {
    let mut cost = 0;
    let mut direct = [[0; 3]; 3];
    for (i, stack) in start.iter().enumerate() {
        let mut moved = stack.len();
        let mut end = goal[i].len();
        while moved > 0 && end > 0 && stack[moved - 1] == goal[i][end - 1] {
            moved -= 1;
            end -= 1;
        }
        cost += 2 * moved;
        for (j, target) in goal.iter().enumerate() {
            let mut lengths = vec![0; target.len() + 1];
            for item in &stack[..moved] {
                let mut diagonal = 0;
                for (k, other) in target.iter().rev().enumerate() {
                    let old = lengths[k + 1];
                    lengths[k + 1] = if item == other {
                        diagonal + 1
                    } else {
                        old.max(lengths[k])
                    };
                    diagonal = old;
                }
            }
            direct[i][j] = lengths[target.len()];
        }
    }
    for i in 0..3 {
        for j in 0..3 {
            if i == j {
                continue;
            }
            let k = 3 - i - j;
            if steps + direct[i][j] + direct[i][k] + direct[j][k] >= cost {
                return false;
            }
        }
    }
    true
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
        let truths = [
            target.bool_const(false).map_err(target_error)?,
            target.bool_const(true).map_err(target_error)?,
        ];
        let mut constructors = Vec::new();
        for (index, shape) in admitted.shapes.iter().enumerate() {
            if *shape != SortShape::Enumeration {
                constructors.push(Vec::new());
                continue;
            }
            let count = source.signature.sorts[index].constructors.len();
            let width = code_width(count);
            let codes = (0..count)
                .map(|constructor| {
                    (0..width)
                        .map(|bit| truths[(constructor >> bit) & 1])
                        .collect()
                })
                .collect();
            constructors.push(codes);
        }
        Ok(Self {
            target,
            source,
            admitted,
            roles: roles(&source.signature),
            constructors,
            symbols: FxHashMap::default(),
            originals: FxHashMap::default(),
            heads: FxHashMap::default(),
            tails: FxHashMap::default(),
            wellformed: Vec::new(),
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

    fn same_bits(
        &mut self,
        left: &[Term],
        right: &[Term],
        parts: &mut Vec<Term>,
    ) -> Result<(), String> {
        if left.len() != right.len() {
            return Err("slot reference element widths".into());
        }
        for (l, r) in left.iter().zip(right) {
            parts.push(self.same(*l, *r)?);
        }
        Ok(())
    }

    fn same_elements(&mut self, left: &[Term], right: &[Term]) -> Result<Term, String> {
        let mut parts = Vec::new();
        self.same_bits(left, right, &mut parts)?;
        self.all(parts)
    }

    fn choose_bits(
        &mut self,
        condition: Term,
        then: &[Term],
        otherwise: &[Term],
    ) -> Result<Vec<Term>, String> {
        if then.len() != otherwise.len() {
            return Err("slot reference element widths".into());
        }
        let mut bits = Vec::with_capacity(then.len());
        for (t, o) in then.iter().zip(otherwise) {
            bits.push(self.choose(condition, *t, *o)?);
        }
        Ok(bits)
    }

    fn same_values(&mut self, left: &Value, right: &Value) -> Result<Term, String> {
        let mut parts = Vec::new();
        match (left, right) {
            (Value::Bool(l), Value::Bool(r)) => return self.same(*l, *r),
            (Value::Element(l), Value::Element(r)) => return self.same_elements(l, r),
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
                    self.same_bits(&lc[slot], &rc[slot], &mut parts)?;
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
                Ok(Value::Element(self.choose_bits(condition, t, o)?))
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
                    cells.push(self.choose_bits(condition, &tc[slot], &oc[slot])?);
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

    /// The index `bits` spell is at most the last constructor of `sort`, folded from the least
    /// significant bit.
    fn element_domain(&mut self, bits: &[Term], sort: usize) -> Result<Term, String> {
        let last = self.constructors[sort].len().saturating_sub(1);
        let mut bounded = self.truth(true)?;
        for (index, &bit) in bits.iter().enumerate() {
            let clear = self.negate(bit)?;
            bounded = if (last >> index) & 1 == 1 {
                self.any(vec![clear, bounded])?
            } else {
                self.all(vec![clear, bounded])?
            };
        }
        Ok(bounded)
    }

    fn element_bits(&mut self, name: &str, sort: usize) -> Result<Vec<Term>, String> {
        if self.admitted.shapes[sort] != SortShape::Enumeration {
            return Err("slot reference element sort".into());
        }
        let boolean = self.target.bool_sort();
        (0..code_width(self.constructors[sort].len()))
            .map(|bit| self.symbol(names::bit(name, bit), boolean))
            .collect()
    }

    fn element(&mut self, name: String, sort: usize) -> Result<Vec<Term>, String> {
        let bits = self.element_bits(&name, sort)?;
        let domain = self.element_domain(&bits, sort)?;
        if !self.holds(domain, true) {
            self.wellformed.push((name, 0, domain));
        }
        Ok(bits)
    }

    fn list(&mut self, sort: usize, spell: &dyn Fn(Part) -> String) -> Result<Value, String> {
        let SortShape::List { element, .. } = self.admitted.shapes[sort] else {
            return Err("slot reference list sort".into());
        };
        let group = spell(Part::Whole);
        let padding = self.constructors[element][0].clone();
        let boolean = self.target.bool_sort();
        let mut occupied: Vec<Term> = Vec::new();
        let mut cells = Vec::new();
        let mut rules = Vec::new();
        for slot in 0..self.slots() {
            let occupancy = self.symbol(spell(Part::Occupied(slot)), boolean)?;
            let cell = self.element_bits(&spell(Part::Cell(slot)), element)?;
            if let Some(&before) = occupied.last() {
                let vacant = self.negate(occupancy)?;
                rules.push(self.any(vec![vacant, before])?);
            }
            let padded = self.same_elements(&cell, &padding)?;
            rules.push(self.any(vec![occupancy, padded])?);
            let domain = self.element_domain(&cell, element)?;
            if !self.holds(domain, true) {
                rules.push(domain);
            }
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
                SortShape::Enumeration => Ok(Value::Element(
                    self.constructors[index][constructor].clone(),
                )),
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
                            cells: vec![self.constructors[element][0].clone(); slots],
                        });
                    }
                    let (Value::Element(first), Value::List { occupied, cells }) =
                        (&arguments[head], &arguments[tail])
                    else {
                        return Err("slot reference cons".into());
                    };
                    let occupancy = self.truth(true)?;
                    let mut shifted_occupied = vec![occupancy];
                    let mut shifted_cells = vec![first.clone()];
                    for slot in 0..slots - 1 {
                        shifted_occupied.push(occupied[slot]);
                        shifted_cells.push(cells[slot].clone());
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
                            Some(bits) => bits.clone(),
                            None => {
                                let bits = self.element(names::empty_head(index), element)?;
                                self.heads.insert(index, bits.clone());
                                bits
                            }
                        };
                        return Ok(Value::Element(self.choose_bits(
                            occupied[0],
                            &cells[0],
                            &empty,
                        )?));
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
                    let padding = self.constructors[element][0].clone();
                    let mut next_occupied = Vec::new();
                    let mut next_cells = Vec::new();
                    for slot in 0..slots {
                        let (o, c) = if slot + 1 < slots {
                            (occupied[slot + 1], cells[slot + 1].clone())
                        } else {
                            (unoccupied, padding.clone())
                        };
                        next_occupied.push(self.choose(occupied[0], o, empty_occupied[slot])?);
                        next_cells.push(self.choose_bits(occupied[0], &c, &empty_cells[slot])?);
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
                        let constant = self.constructors[index][constructor].clone();
                        Ok(Value::Bool(self.same_elements(element, &constant)?))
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
        if snapshot.live_sorts().next().is_some() {
            return Err(unbound("a sort the reduction does not declare"));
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
