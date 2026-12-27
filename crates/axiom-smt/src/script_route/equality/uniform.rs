//! Sufficient conditions for a quantified array model. Give every free
//! array a single symbolic word at every leaf, optionally with a different
//! word for one entry or outer row of each array. A ground store can define
//! another array on top of these defaults. Choose witnesses for positive
//! existentials and negative universals. A Boolean has separate sufficient
//! conditions for truth and falsity under *every* assignment to the remaining
//! binders, including arbitrary arrays.
//! A checked ground assignment satisfying the guards and all positive roots
//! therefore extends to a model. An inconsistent restriction proves nothing.

use std::collections::{HashMap, HashSet};

use super::source::{Operator, Snapshot, Sort};
use crate::check_control::CheckControl;
use crate::query::{CheckLimits, Logic, SessionConfig};
use crate::session::{CheckStatus, Session};
use crate::term::{BitVectorOperator as Bv, Operator as Op, Term};

#[derive(Clone, Copy)]
enum Value {
    Unknown,
    Word(Term),
    // The word is one of these two values under every assignment.
    Alternatives(Term, Term),
    Uniform(Term),
    Rows {
        default: Term,
        index: Term,
        item: Term,
    },
    Store(usize),
    Bool {
        yes: Term,
        no: Term,
    },
}

impl Value {
    fn word(self) -> Option<Term> {
        match self {
            Self::Word(x) => Some(x),
            _ => None,
        }
    }

    fn condition(self, positive: bool, never: Term) -> Term {
        match self {
            Self::Bool { yes, no } => {
                if positive {
                    yes
                } else {
                    no
                }
            }
            _ => never,
        }
    }
}

struct Projection<'a> {
    updated_rows: bool,
    source: &'a Snapshot,
    control: &'a CheckControl,
    session: Session,
    witnesses: HashMap<usize, Value>,
    values: Vec<Value>,
    never: Term,
}

impl Projection<'_> {
    fn read(&mut self, mut array: Value, index: usize, sort: &Sort) -> Option<Value> {
        let mut writes = Vec::new();
        let mut result = loop {
            let Value::Store(id) = array else {
                break match array {
                    Value::Rows {
                        default,
                        index: write,
                        item,
                    } => {
                        let Some(read) = self.values[index].word() else {
                            return Some(Value::Unknown);
                        };
                        if matches!(sort, Sort::BitVec(_)) {
                            writes.push((write, read, Value::Word(item)));
                            Value::Word(default)
                        } else {
                            writes.push((write, read, Value::Uniform(item)));
                            Value::Uniform(default)
                        }
                    }
                    Value::Uniform(word) if matches!(sort, Sort::BitVec(_)) => Value::Word(word),
                    Value::Uniform(_) => array,
                    _ => Value::Unknown,
                };
            };
            self.control.poll().ok()?;
            let &[base, write, item] = self.source.terms[id].arguments.as_slice() else {
                return None;
            };
            if write == index {
                break self.values[item];
            }
            let (Some(i), Some(j)) = (self.values[write].word(), self.values[index].word()) else {
                return Some(Value::Unknown);
            };
            // Distinct source reads can name the same index once their
            // array is uniform. In that case the write always hits.
            if i == j {
                break self.values[item];
            }
            writes.push((i, j, self.values[item]));
            array = self.values[base];
        };
        // Fold from oldest to newest. An if-then-else between uniform rows
        // is itself uniform because the outer index selects the whole row.
        for (i, j, item) in writes.into_iter().rev() {
            self.control.poll().ok()?;
            match (item, result) {
                (Value::Word(a), Value::Word(b)) | (Value::Uniform(a), Value::Uniform(b)) => {
                    let hit = self.session.construct(Op::Equal, &[i, j]).ok()?;
                    let word = self.session.construct(Op::Ite, &[hit, a, b]).ok()?;
                    result = if matches!(item, Value::Word(_)) {
                        Value::Word(word)
                    } else {
                        Value::Uniform(word)
                    };
                }
                (Value::Store(_), Value::Uniform(_)) if self.updated_rows => {
                    // Keep the updated row, including its written cells,
                    // only in models where this read hits the update.
                    let hit = self.session.construct(Op::Equal, &[i, j]).ok()?;
                    self.session.assert(hit, None).ok()?;
                    result = item;
                }
                _ => {
                    // An arbitrary write can only be skipped under a
                    // checked, unconditional index disequality.
                    let miss = self.session.construct(Op::Distinct, &[i, j]).ok()?;
                    self.session.assert(miss, None).ok()?;
                }
            }
        }
        Some(result)
    }

    // Reading a cell after a row update can yield either the old cell or
    // the new cell. Both cases must be covered when the row index varies.
    fn cell_alternatives(&mut self, row: usize, column: usize, sort: &Sort) -> Option<Value> {
        let node = &self.source.terms[row];
        let (Operator::Theory(op, _), &[array, index]) =
            (&node.operator, node.arguments.as_slice())
        else {
            return None;
        };
        if op != "select" || !matches!(sort, Sort::BitVec(_)) {
            return None;
        }
        let Value::Store(id) = self.values[array] else {
            return None;
        };
        let &[base, _, item] = self.source.terms[id].arguments.as_slice() else {
            return None;
        };
        let new = match self.values[item] {
            Value::Uniform(word) => word,
            Value::Store(write) => {
                let &[_, at, value] = self.source.terms[write].arguments.as_slice() else {
                    return None;
                };
                let word = self.values[value].word()?;
                let hit = self
                    .session
                    .construct(
                        Op::Equal,
                        &[self.values[at].word()?, self.values[column].word()?],
                    )
                    .ok()?;
                self.session.assert(hit, None).ok()?;
                word
            }
            _ => return None,
        };
        let old_row = self.read(self.values[base], index, &node.sort)?;
        let old = self.read(old_row, column, sort)?.word()?;
        Some(Value::Alternatives(old, new))
    }

    fn base(&self, mut array: Value) -> Option<(Term, usize)> {
        let mut writes = 0;
        while let Value::Store(id) = array {
            self.control.poll().ok()?;
            writes += 1;
            array = self.values[self.source.terms[id].arguments[0]];
        }
        match array {
            Value::Uniform(word) => Some((word, writes)),
            // One additional outer index may differ from the default.
            Value::Rows { default, .. } => Some((default, writes + 1)),
            _ => None,
        }
    }

    fn array_equality(&mut self, x: usize, y: usize, width: u32) -> Option<Value> {
        if let (Value::Store(i), Value::Store(j)) = (self.values[x], self.values[y]) {
            if i == j {
                let yes = self.session.bool_const(true).ok()?;
                return self.exact(yes, &Sort::Bool);
            }
        }
        let (Some((a, m)), Some((b, n))) = (self.base(self.values[x]), self.base(self.values[y]))
        else {
            return Some(Value::Unknown);
        };
        // There must be an outer index untouched by either store chain,
        // even if every write depends on bound variables.
        let mut no = if width < usize::BITS && m + n >= 1usize << width {
            self.never
        } else {
            self.session.construct(Op::Distinct, &[a, b]).ok()?
        };
        // At each dimension the final write wins even at a bound index.
        // Its leaf can witness a difference against a uniform array.
        let (mut left, mut right) = (self.values[x], self.values[y]);
        // Writes to the same index expose their final items directly.
        if let (Value::Store(i), Value::Store(j)) = (left, right) {
            let l = &self.source.terms[i].arguments;
            let r = &self.source.terms[j].arguments;
            if l[1] == r[1] {
                left = self.values[l[2]];
                right = self.values[r[2]];
            }
        }
        if let (mut value, Value::Uniform(other)) | (Value::Uniform(other), mut value) =
            (left, right)
        {
            while let Value::Store(id) = value {
                self.control.poll().ok()?;
                let args = &self.source.terms[id].arguments;
                value = self.values[args[2]];
                // Even an arbitrary final value cannot hide a different
                // cell when the two writes have distinct indices.
                if let (Value::Store(previous), Some(last)) =
                    (self.values[args[0]], self.values[args[1]].word())
                {
                    let earlier = &self.source.terms[previous].arguments;
                    if let (Some(at), Some(word)) = (
                        self.values[earlier[1]].word(),
                        self.values[earlier[2]].word(),
                    ) {
                        let survives = self.session.construct(Op::Distinct, &[last, at]).ok()?;
                        let differs = self.session.construct(Op::Distinct, &[word, other]).ok()?;
                        let witness = self.session.construct(Op::And, &[survives, differs]).ok()?;
                        no = self.session.construct(Op::Or, &[no, witness]).ok()?;
                    }
                }
            }
            if let Value::Word(word) | Value::Uniform(word) = value {
                let different = self.session.construct(Op::Distinct, &[word, other]).ok()?;
                no = self.session.construct(Op::Or, &[no, different]).ok()?;
            }
        }
        // Equality is sufficient when *all* leaves have the same value,
        // including stored rows and their updates, regardless of the indices.
        let mut pending = vec![x, y];
        let mut seen = HashSet::new();
        let mut yes = self.session.bool_const(true).ok()?;
        while let Some(id) = pending.pop() {
            self.control.poll().ok()?;
            if !seen.insert(id) {
                continue;
            }
            match self.values[id] {
                Value::Word(word) | Value::Uniform(word) => {
                    yes = self.require_equal(yes, a, word)?;
                }
                Value::Rows { default, item, .. } => {
                    yes = self.require_equal(yes, a, default)?;
                    yes = self.require_equal(yes, a, item)?;
                }
                Value::Store(write) => {
                    let args = &self.source.terms[write].arguments;
                    pending.extend([args[0], args[2]]);
                }
                _ => {
                    return Some(Value::Bool {
                        yes: self.never,
                        no,
                    })
                }
            }
        }
        Some(Value::Bool { yes, no })
    }

    fn require_equal(&mut self, condition: Term, a: Term, b: Term) -> Option<Term> {
        if a == b {
            return Some(condition);
        }
        let same = self.session.construct(Op::Equal, &[a, b]).ok()?;
        self.session.construct(Op::And, &[condition, same]).ok()
    }

    fn exact(&mut self, term: Term, sort: &Sort) -> Option<Value> {
        Some(match sort {
            Sort::BitVec(_) => Value::Word(term),
            Sort::Bool => Value::Bool {
                yes: term,
                no: self.session.construct(Op::Not, &[term]).ok()?,
            },
            _ => return None,
        })
    }

    // For (or (= x a) (= x b) ...), either value of the *same* read
    // must satisfy some disjunct. This does not establish falsity.
    fn covered(&mut self, args: &[usize]) -> Option<Value> {
        let mut read = None;
        let mut left = Vec::new();
        let mut right = Vec::new();
        for &id in args {
            self.control.poll().ok()?;
            let node = &self.source.terms[id];
            let (Operator::Core(op), &[a, b]) = (&node.operator, node.arguments.as_slice()) else {
                return None;
            };
            if op != "=" {
                return None;
            }
            let (x, other) = if matches!(self.values[a], Value::Alternatives(..)) {
                (a, b)
            } else {
                (b, a)
            };
            let Value::Alternatives(first, second) = self.values[x] else {
                return None;
            };
            if *read.get_or_insert(x) != x {
                return None;
            }
            let word = self.values[other].word()?;
            left.push(self.session.construct(Op::Equal, &[first, word]).ok()?);
            right.push(self.session.construct(Op::Equal, &[second, word]).ok()?);
        }
        let first = self.session.construct(Op::Or, &left).ok()?;
        let second = self.session.construct(Op::Or, &right).ok()?;
        let yes = self.session.construct(Op::And, &[first, second]).ok()?;
        Some(Value::Bool {
            yes,
            no: self.never,
        })
    }

    // If all negated equalities are false, every flag read at a written
    // index has its required value. A different flag at the target then
    // rules out that index. Earlier misses preserve the target flag even
    // when the flag array is updated in parallel with the rows.
    fn guarded_rows(&mut self, args: &[usize]) -> Option<Term> {
        let terms = &self.source.terms;
        let select = |id: usize| match (&terms[id].operator, terms[id].arguments.as_slice()) {
            (Operator::Theory(op, _), &[a, i]) if op == "select" => Some((a, i)),
            _ => None,
        };
        let mut flags = HashMap::new();
        let mut cell = None;
        for &id in args {
            self.control.poll().ok()?;
            let (Operator::Core(not), &[eq]) =
                (&terms[id].operator, terms[id].arguments.as_slice())
            else {
                return None;
            };
            let (Operator::Core(op), &[x, y]) =
                (&terms[eq].operator, terms[eq].arguments.as_slice())
            else {
                return None;
            };
            if not != "not" || op != "=" {
                return None;
            }
            let (read, word) = if let Some(w) = self.values[y].word() {
                (x, w)
            } else {
                (y, self.values[x].word()?)
            };
            let (array, index) = select(read)?;
            if let Some((rows, target)) = select(array) {
                cell = Some((rows, target, array, index, read, word));
            } else {
                flags.insert(index, (array, read, word));
            }
        }
        let (rows, target, row, column, read, word) = cell?;
        let at = self.values[target].word()?;
        let mut writes = Vec::new();
        let mut base = self.values[rows];
        while let Value::Store(id) = base {
            self.control.poll().ok()?;
            let &[prior, index, _] = terms[id].arguments.as_slice() else {
                return None;
            };
            writes.push(index);
            base = self.values[prior];
        }
        if writes.is_empty() || flags.is_empty() {
            return None;
        }
        let mut misses = HashSet::new();
        let mut conditions = Vec::new();
        for index in writes.into_iter().rev() {
            self.control.poll().ok()?;
            let (a, b) = if let Some(write) = self.values[index].word() {
                (at, write)
            } else {
                let &(array, flag, expected) = flags.get(&index)?;
                let mut old = self.values[array];
                while let Value::Store(id) = old {
                    self.control.poll().ok()?;
                    let &[prior, i, _] = terms[id].arguments.as_slice() else {
                        return None;
                    };
                    if !misses.contains(&i) {
                        break;
                    }
                    old = self.values[prior];
                }
                (self.read(old, target, &terms[flag].sort)?.word()?, expected)
            };
            conditions.push(self.session.construct(Op::Distinct, &[a, b]).ok()?);
            misses.insert(index);
        }
        let original = self.read(base, target, &terms[row].sort)?;
        let old = self.read(original, column, &terms[read].sort)?.word()?;
        conditions.push(self.session.construct(Op::Distinct, &[old, word]).ok()?);
        self.session.construct(Op::And, &conditions).ok()
    }

    // To rule out guard(i) AND read(store(a,i,v),j,k) = w, check that
    // guard(j) is false and the old cell differs from w. The guard then
    // forces i != j. Neither fact is assumed outside this conjunction.
    fn guarded_miss(&mut self, guard: usize, equality: usize) -> Option<Term> {
        let terms = &self.source.terms;
        let test = &terms[guard];
        let (Operator::Theory(op, _), &[l, r]) = (&test.operator, test.arguments.as_slice()) else {
            return None;
        };
        if !matches!(op.as_str(), "bvult" | "bvugt" | "bvule" | "bvuge") {
            return None;
        }
        let eq = &terms[equality];
        let (Operator::Core(name), &[a, b]) = (&eq.operator, eq.arguments.as_slice()) else {
            return None;
        };
        if name != "=" {
            return None;
        }
        let (cell, expected) = match (self.values[a].word(), self.values[b].word()) {
            (Some(w), None) => (b, w),
            (None, Some(w)) => (a, w),
            _ => return None,
        };
        let read = |id: usize| {
            let t = &terms[id];
            match (&t.operator, t.arguments.as_slice()) {
                (Operator::Theory(op, _), &[array, index]) if op == "select" => {
                    Some((array, index))
                }
                _ => None,
            }
        };
        let (row, column) = read(cell)?;
        let (array, index) = read(row)?;
        let Value::Store(id) = self.values[array] else {
            return None;
        };
        let &[base, write, _] = terms[id].arguments.as_slice() else {
            return None;
        };
        if write != l && write != r {
            return None;
        }
        let at_read = |x| self.values[if x == write { index } else { x }].word();
        let test = self
            .session
            .bit_vector_apply(Bv::parse(op)?, &[at_read(l)?, at_read(r)?])
            .ok()?;
        let miss = self.session.construct(Op::Not, &[test]).ok()?;
        let old = self.read(self.values[base], index, &terms[row].sort)?;
        let word = self.read(old, column, &terms[cell].sort)?.word()?;
        let different = self
            .session
            .construct(Op::Distinct, &[word, expected])
            .ok()?;
        self.session.construct(Op::And, &[miss, different]).ok()
    }

    fn logical(&mut self, name: &str, args: &[usize]) -> Option<Value> {
        if name == "or" && args.len() >= 2 {
            if let Some(value) = self.covered(args) {
                return Some(value);
            }
        }
        let condition = |i: usize, sign| self.values[i].condition(sign, self.never);
        let (mut yes, no) = match (name, args) {
            ("not", &[x]) => (condition(x, false), condition(x, true)),
            ("and" | "or", _) => {
                let all = name == "and";
                let positive = args.iter().map(|&i| condition(i, true)).collect::<Vec<_>>();
                let negative = args
                    .iter()
                    .map(|&i| condition(i, false))
                    .collect::<Vec<_>>();
                (
                    self.session
                        .construct(if all { Op::And } else { Op::Or }, &positive)
                        .ok()?,
                    self.session
                        .construct(if all { Op::Or } else { Op::And }, &negative)
                        .ok()?,
                )
            }
            ("=", &[x, y]) => {
                if let Sort::Array(index, _) = &self.source.terms[x].sort {
                    let Sort::BitVec(width) = **index else {
                        return None;
                    };
                    return self.array_equality(x, y, width);
                }
                // For a single equality both the old and updated cell
                // must agree on the truth value we claim.
                if let (Value::Alternatives(a, b), Value::Word(w))
                | (Value::Word(w), Value::Alternatives(a, b)) = (self.values[x], self.values[y])
                {
                    let mut both = |op| {
                        let first = self.session.construct(op, &[a, w]).ok()?;
                        let second = self.session.construct(op, &[b, w]).ok()?;
                        self.session.construct(Op::And, &[first, second]).ok()
                    };
                    return Some(Value::Bool {
                        yes: both(Op::Equal)?,
                        no: both(Op::Distinct)?,
                    });
                }
                let (Some(a), Some(b)) = (self.values[x].word(), self.values[y].word()) else {
                    return Some(Value::Unknown);
                };
                let equal = self.session.construct(Op::Equal, &[a, b]).ok()?;
                return self.exact(equal, &Sort::Bool);
            }
            _ => return Some(Value::Unknown),
        };
        if name == "or" && args.len() >= 2 {
            if let Some(misses) = self.guarded_rows(args) {
                yes = self.session.construct(Op::Or, &[yes, misses]).ok()?;
            }
        }
        if let ("and", &[a, b]) = (name, args) {
            if let Some(miss) = self.guarded_miss(a, b).or_else(|| self.guarded_miss(b, a)) {
                let no = self.session.construct(Op::Or, &[no, miss]).ok()?;
                return Some(Value::Bool { yes, no });
            }
        }
        Some(Value::Bool { yes, no })
    }

    // Use asserted A = store(...) as a model choice. A may occur before
    // the store in the source DAG. Evaluate the independent ground terms
    // first, then assign A, then evaluate all dependent terms and roots.
    fn assign_stores(&mut self, variables: &mut [Value]) -> Option<Vec<bool>> {
        let terms = &self.source.terms;
        let mut pending = self
            .source
            .assertions
            .iter()
            .map(|a| a.root)
            .collect::<Vec<_>>();
        let mut seen = HashSet::new();
        let mut stores = HashMap::new();
        while let Some(id) = pending.pop() {
            self.control.poll().ok()?;
            if !seen.insert(id) {
                continue;
            }
            let node = &terms[id];
            if self.updated_rows && matches!(node.operator, Operator::Quantifier(false, _)) {
                pending.extend(&node.arguments);
                continue;
            }
            let Operator::Core(op) = &node.operator else {
                continue;
            };
            if op == "and" {
                pending.extend(&node.arguments);
            } else if op == "=" {
                let &[x, y] = node.arguments.as_slice() else {
                    continue;
                };
                for (lhs, rhs) in [(x, y), (y, x)] {
                    if let (Operator::Declared(i), Operator::Theory(name, _)) =
                        (&terms[lhs].operator, &terms[rhs].operator)
                    {
                        if name == "store" {
                            stores.insert(*i, rhs);
                        }
                    }
                }
            }
        }
        let mut ready = vec![false; terms.len()];
        if stores.is_empty() {
            return Some(ready);
        }
        for (id, term) in terms.iter().enumerate() {
            self.control.poll().ok()?;
            // Chosen witnesses are fixed ground values. Exclude indirect
            // dependencies on any other binder or proposed definition.
            ready[id] = match term.operator {
                Operator::Bound(b) => self.updated_rows && self.witnesses.contains_key(&b),
                Operator::Quantifier(..) => false,
                Operator::Declared(i) => !stores.contains_key(&i),
                _ => term.arguments.iter().all(|&child| ready[child]),
            };
            if ready[id] {
                self.values[id] = self.project(id, variables)?;
            }
        }
        for (i, id) in stores {
            if ready[id] {
                variables[i] = self.values[id];
            }
        }
        Some(ready)
    }

    fn project(&mut self, id: usize, variables: &[Value]) -> Option<Value> {
        let node = &self.source.terms[id];
        let args = node.arguments.as_slice();
        match (&node.operator, args) {
            (Operator::Bound(b), _) => {
                Some(self.witnesses.get(b).copied().unwrap_or(Value::Unknown))
            }
            (Operator::Quantifier(universal, binders), &[body]) => {
                let value = self.values[body];
                // A single instance only proves one direction. This also
                // applies if a shared quantifier occurs with both signs.
                if binders.iter().any(|(b, _)| self.witnesses.contains_key(b)) {
                    let condition = value.condition(!universal, self.never);
                    return Some(if *universal {
                        Value::Bool {
                            yes: self.never,
                            no: condition,
                        }
                    } else {
                        Value::Bool {
                            yes: condition,
                            no: self.never,
                        }
                    });
                }
                Some(value)
            }
            (Operator::Declared(i), []) => variables.get(*i).copied(),
            (Operator::Bool(b), []) => {
                let term = self.session.bool_const(*b).ok()?;
                self.exact(term, &node.sort)
            }
            (Operator::Literal(text), []) => {
                let Sort::BitVec(width) = node.sort else {
                    return None;
                };
                let converted;
                let decimal = if let Some(number) = text.strip_prefix("bv") {
                    number
                } else {
                    let (digits, radix) = if let Some(bits) = text.strip_prefix("#b") {
                        (bits, 2)
                    } else {
                        (text.strip_prefix("#x")?, 16)
                    };
                    converted = rug::Integer::from_str_radix(digits, radix)
                        .ok()?
                        .to_string();
                    &converted
                };
                Some(Value::Word(
                    self.session.bit_vector_literal(decimal, width).ok()?,
                ))
            }
            (Operator::Core(name), _) => self.logical(name, args),
            (Operator::Theory(name, _), [_, _, _]) if name == "store" => Some(Value::Store(id)),
            (Operator::Theory(name, _), &[array, index]) if name == "select" => {
                if matches!(self.values[array], Value::Unknown) {
                    return Some(
                        self.cell_alternatives(array, index, &node.sort)
                            .unwrap_or(Value::Unknown),
                    );
                }
                self.read(self.values[array], index, &node.sort)
            }
            (Operator::Theory(name, indices), _) => {
                let Some(words) = args
                    .iter()
                    .map(|&i| self.values[i].word())
                    .collect::<Option<Vec<_>>>()
                else {
                    return Some(Value::Unknown);
                };
                let op = match (name.as_str(), indices.as_slice()) {
                    ("sign_extend", &[n]) => Bv::SignExtend(n),
                    ("zero_extend", &[n]) => Bv::ZeroExtend(n),
                    ("extract", &[hi, lo]) => Bv::Extract(hi, lo),
                    (_, []) => Bv::parse(name)?,
                    _ => return None,
                };
                let term = self.session.bit_vector_apply(op, &words).ok()?;
                self.exact(term, &node.sort)
            }
            _ => None,
        }
    }
}

fn fresh(session: &mut Session, name: String, sort: &Sort) -> Option<Value> {
    let mut leaf = sort;
    while let Sort::Array(index, element) = leaf {
        if !matches!(**index, Sort::BitVec(_)) {
            return None;
        }
        leaf = element;
    }
    let Sort::BitVec(width) = *leaf else {
        return None;
    };
    let word = session.bit_vector_sort(width).ok()?;
    let decl = session.declare(name, &[], word).ok()?;
    let term = session.apply(decl, &[]).ok()?;
    Some(if matches!(sort, Sort::Array(..)) {
        Value::Uniform(term)
    } else {
        Value::Word(term)
    })
}

fn witnesses(
    source: &Snapshot,
    session: &mut Session,
    control: &CheckControl,
) -> Option<HashMap<usize, Value>> {
    let mut chosen = HashMap::new();
    let mut seen = HashSet::new();
    let mut stack = source
        .assertions
        .iter()
        .map(|a| (a.root, true))
        .collect::<Vec<_>>();
    while let Some((id, positive)) = stack.pop() {
        control.poll().ok()?;
        if !seen.insert((id, positive)) {
            continue;
        }
        let term = &source.terms[id];
        match &term.operator {
            Operator::Core(op) if op == "not" => stack.push((term.arguments[0], !positive)),
            Operator::Core(op) if matches!(op.as_str(), "and" | "or") => {
                stack.extend(term.arguments.iter().map(|&arg| (arg, positive)));
            }
            Operator::Quantifier(universal, binders) => {
                if positive != *universal {
                    for (b, sort) in binders {
                        control.poll().ok()?;
                        chosen.insert(*b, fresh(session, format!("w{b}"), sort)?);
                    }
                }
                stack.push((term.arguments[0], positive));
            }
            _ => {}
        }
    }
    Some(chosen)
}

pub(super) fn satisfies(source: &Snapshot, control: &CheckControl) -> Option<()> {
    if source.terms.len() > 2048
        || !source
            .terms
            .iter()
            .any(|t| matches!(t.operator, Operator::Quantifier(..)))
        || !source
            .declarations
            .iter()
            .any(|d| matches!(d.result, Sort::Array(..)))
    {
        return None;
    }
    check_model(source, control, Model::Uniform)
        .or_else(|| {
            // Different reads of the same array may need distinct values.
            let mut first = HashMap::new();
            for node in &source.terms {
                control.poll().ok()?;
                if let (Operator::Theory(op, _), &[array, index]) =
                    (&node.operator, node.arguments.as_slice())
                {
                    if op == "select" && *first.entry(array).or_insert(index) != index {
                        return check_model(source, control, Model::Exceptional);
                    }
                }
            }
            None
        })
        .or_else(|| {
            // Try a hit instead of a miss only for a read of a stored row.
            for node in &source.terms {
                control.poll().ok()?;
                if let (Operator::Theory(op, _), &[array, _], Sort::Array(..)) =
                    (&node.operator, node.arguments.as_slice(), &node.sort)
                {
                    if op == "select"
                        && matches!(&source.terms[array].operator,
                    Operator::Theory(store, _) if store == "store")
                    {
                        return check_model(source, control, Model::Updated);
                    }
                }
            }
            None
        })
}

enum Model {
    Uniform,
    Exceptional,
    Updated,
}

fn check_model(source: &Snapshot, control: &CheckControl, model: Model) -> Option<()> {
    control.poll().ok()?;
    let config = SessionConfig {
        logic: Logic::QfBv,
        ..SessionConfig::default()
    };
    let mut session = match control.runtime() {
        Some(runtime) => Session::try_with_runtime(config, runtime),
        None => Session::try_with_config(config),
    }
    .ok()?;
    let mut variables = Vec::new();
    for (i, signature) in source.declarations.iter().enumerate() {
        control.poll().ok()?;
        if !signature.arguments.is_empty() {
            return None;
        }
        let value = fresh(&mut session, format!("v{i}"), &signature.result)?;
        variables.push(match (&signature.result, value) {
            (Sort::Array(index, row), Value::Uniform(default))
                if matches!(model, Model::Exceptional) =>
            {
                let index = fresh(&mut session, format!("i{i}"), index)?.word()?;
                let (Value::Uniform(item) | Value::Word(item)) =
                    fresh(&mut session, format!("r{i}"), row)?
                else {
                    return None;
                };
                Value::Rows {
                    default,
                    index,
                    item,
                }
            }
            _ => value,
        });
    }
    let never = session.bool_const(false).ok()?;
    let mut check = Projection {
        updated_rows: matches!(model, Model::Updated),
        source,
        control,
        witnesses: witnesses(source, &mut session, control)?,
        session,
        values: vec![Value::Unknown; source.terms.len()],
        never,
    };
    for (id, ready) in check.assign_stores(&mut variables)?.into_iter().enumerate() {
        control.poll().ok()?;
        if !ready {
            check.values[id] = check.project(id, &variables)?;
        }
    }
    for assertion in &source.assertions {
        control.poll().ok()?;
        let root = check.values[assertion.root].condition(true, never);
        if root == never {
            return None;
        }
        check.session.assert(root, None).ok()?;
    }
    let status = check
        .session
        .check(
            &[],
            CheckLimits {
                timeout: control.remaining(),
                cancellation: control.cancellation(),
            },
        )
        .ok()?;
    control.poll().ok()?;
    (status == CheckStatus::Sat).then_some(())
}
