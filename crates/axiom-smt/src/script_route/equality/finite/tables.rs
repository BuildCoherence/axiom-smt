//! Check finite tables for free sorts and finite products in UFDT. The private UF
//! search suggests sizes and rows only. Evaluate the independently captured
//! source with a total interpretation, including every quantified assertion.

use super::super::binding::Binding;
use super::super::native;
use super::super::source::{Operator, Snapshot, Sort};
use super::{atom, list, CheckControl, HashMap, SExpr};
use crate::certify::candidate::{CompletedCandidate, ExactValue};
use crate::engine::quantified::finite_model;
use crate::term::{Declaration, Sort as NativeSort};

pub(in crate::script_route::equality) fn free_sort_model(
    levels: &[Vec<SExpr>],
    binding: &Binding,
    parent: &CheckControl,
) -> Option<()> {
    let erased = binding.erased();
    if erased.sorts.len() < 2 {
        return None;
    }
    for command in levels.iter().flatten() {
        parent.poll().ok()?;
        let (head, args) = list(command)?.split_first()?;
        match (atom(head)?, args) {
            ("declare-sort" | "declare-fun" | "declare-const" | "assert", _) => {}
            ("declare-datatype", [_, body]) if list(body)?.len() == 1 => {}
            ("declare-datatypes", [_, bodies]) => {
                for body in list(bodies)? {
                    parent.poll().ok()?;
                    if list(body)?.len() != 1 {
                        return None;
                    }
                }
            }
            _ => return None,
        }
    }
    if !erased
        .sorts
        .iter()
        .all(|s| matches!(s, Sort::Bool | Sort::Declared(_)))
    {
        return None;
    }
    let probe = parent.within_work(finite_model::WORK_LIMIT);
    let (_session, query, sorts, functions) = native::lower(erased, &probe).ok()?;
    let checked = finite_model::find_model(&query, &probe, |envelope| {
        let check = parent.within_work(1 << 21);
        let accepted = Model::check(binding, envelope.candidate(), &sorts, &functions, &check);
        parent.propagate_stop(&check)?;
        Ok(accepted)
    });
    parent.propagate_stop(&probe).ok()?;
    parent.poll().ok()?;
    checked.ok()?
}

struct Model<'a> {
    source: &'a Snapshot,
    sizes: HashMap<Sort, u32>,
    proposed_products: HashMap<Sort, u32>,
    rows: HashMap<(usize, Vec<u32>), u32>,
    control: &'a CheckControl,
}

impl<'a> Model<'a> {
    fn check(
        binding: &'a Binding,
        candidate: &CompletedCandidate,
        sorts: &[NativeSort],
        functions: &[Declaration],
        control: &'a CheckControl,
    ) -> Option<()> {
        let erased = binding.erased();
        let mut sizes = HashMap::from([(Sort::Bool, 2)]);
        let domains = candidate
            .domains()
            .iter()
            .map(|d| (d.sort, d.members.len()))
            .collect::<HashMap<_, _>>();
        for (sort, native) in erased.sorts.iter().zip(sorts).skip(1) {
            control.poll().ok()?;
            let size = u32::try_from(*domains.get(native)?).ok()?;
            if size == 0 {
                return None;
            }
            sizes.insert(sort.clone(), size);
        }
        let ordinal = |value| match candidate.exact_value(value)? {
            ExactValue::Bool(b) => Some(u32::from(*b)),
            ExactValue::Uninterpreted { ordinal, .. } => Some(*ordinal),
        };
        let names = functions
            .iter()
            .zip(&erased.functions)
            .collect::<HashMap<_, _>>();
        let mut rows = HashMap::new();
        for table in candidate.interpretations() {
            control.poll().ok()?;
            let key = names.get(&table.declaration)?;
            let Operator::Declared(id) = key.operator else {
                return None;
            };
            let width = sizes.get(&key.signature.result)?;
            for row in &table.rows {
                control.poll().ok()?;
                let args = row
                    .arguments
                    .iter()
                    .copied()
                    .map(ordinal)
                    .collect::<Option<Vec<_>>>()?;
                let result = ordinal(row.result)?;
                if result >= *width || rows.insert((id, args), result).is_some() {
                    return None;
                }
            }
        }
        let mut model = Self {
            source: &erased.source,
            sizes,
            proposed_products: HashMap::new(),
            rows,
            control,
        };
        model.products()?;
        for assertion in &model.source.assertions {
            if model.value(assertion.root, &mut Vec::new(), 0)? != 1 {
                return None;
            }
        }
        control.poll().ok()
    }

    // A product has one element per tuple, even if the UF candidate
    // collapsed its constructor. Replace every reachable constructor and
    // selector row. No guessed cardinality is evidence for a datatype.
    fn products(&mut self) -> Option<()> {
        let mut pending = Vec::new();
        for (id, signature) in self.source.declarations.iter().enumerate() {
            self.control.poll().ok()?;
            if self.source.constructors.contains(&id) {
                if let Some(size) = self.sizes.remove(&signature.result) {
                    self.proposed_products
                        .insert(signature.result.clone(), size);
                }
                pending.push((id, signature));
            }
        }
        let mut cells = 1usize << 16;
        while !pending.is_empty() {
            let before = pending.len();
            let mut next = Vec::new();
            for (id, signature) in pending {
                self.control.poll().ok()?;
                let fields = &signature.arguments;
                if !fields.iter().all(|s| self.sizes.contains_key(s)) {
                    next.push((id, signature));
                    continue;
                }
                let count = fields
                    .iter()
                    .try_fold(1u32, |n, s| n.checked_mul(self.sizes[s]))?;
                cells = cells.checked_sub((count as usize).checked_mul(fields.len() + 1)?)?;
                if self.sizes.insert(signature.result.clone(), count).is_some() {
                    return None;
                }
                // Source capture declares each selector immediately after
                // its constructor, in field order.
                for (i, field) in fields.iter().enumerate() {
                    let selector = self.source.declarations.get(id + 1 + i)?;
                    if selector.arguments.as_slice() != std::slice::from_ref(&signature.result)
                        || &selector.result != field
                    {
                        return None;
                    }
                }
                for value in 0..count {
                    self.control.poll().ok()?;
                    let mut index = value;
                    let mut args = Vec::with_capacity(fields.len());
                    for (i, sort) in fields.iter().enumerate() {
                        self.control.poll().ok()?;
                        let ordinal = index % self.sizes[sort];
                        index /= self.sizes[sort];
                        args.push(ordinal);
                        self.rows.insert((id + 1 + i, vec![value]), ordinal);
                    }
                    self.rows.insert((id, args), value);
                }
            }
            if next.len() == before {
                return None;
            }
            pending = next;
        }
        Some(())
    }

    fn application(&self, id: usize, arguments: Vec<u32>) -> Option<u32> {
        let mut key = (id, arguments);
        // This includes every constructor and selector on the full product.
        if let Some(&value) = self.rows.get(&key) {
            return Some(value);
        }
        // Extend uninterpreted functions to newly introduced tuples by
        // reusing a representative for just the added coordinates. This
        // preserves dependence on the remaining arguments. All quantified
        // assertions still range over the entire reconstructed domain.
        let signature = self.source.declarations.get(id)?;
        for (arg, sort) in key.1.iter_mut().zip(&signature.arguments) {
            self.control.poll().ok()?;
            if self
                .proposed_products
                .get(sort)
                .is_some_and(|size| *arg >= *size)
            {
                *arg = 0;
            }
        }
        Some(*self.rows.get(&key).unwrap_or(&0))
    }

    fn value(&self, id: usize, bound: &mut Vec<(usize, u32)>, depth: usize) -> Option<u32> {
        self.control.poll().ok()?;
        if depth > 128 {
            return None;
        }
        let term = self.source.terms.get(id)?;
        if let Operator::Quantifier(all, vars) = &term.operator {
            let [body] = term.arguments.as_slice() else {
                return None;
            };
            let base = bound.len();
            let mut count = 1usize;
            for (_, sort) in vars {
                count = count.checked_mul(*self.sizes.get(sort)? as usize)?;
            }
            for mut tuple in 0..count {
                for (name, sort) in vars {
                    self.control.poll().ok()?;
                    let size = *self.sizes.get(sort)? as usize;
                    bound.push((*name, (tuple % size) as u32));
                    tuple /= size;
                }
                let value = self.value(*body, bound, depth + 1)?;
                bound.truncate(base);
                if value != u32::from(*all) {
                    return Some(value);
                }
            }
            return Some(u32::from(*all));
        }
        let mut args = term
            .arguments
            .iter()
            .map(|&i| self.value(i, bound, depth + 1))
            .collect::<Option<Vec<_>>>()?;
        let value = match &term.operator {
            Operator::Bool(b) => u32::from(*b),
            Operator::Bound(name) => bound.iter().rev().find(|(k, _)| k == name)?.1,
            Operator::Declared(f) => self.application(*f, args)?,
            Operator::Core(op) => match (op.as_str(), args.as_slice()) {
                ("and", xs) => u32::from(xs.iter().all(|&x| x == 1)),
                ("or", xs) => u32::from(xs.contains(&1)),
                ("not", [x]) => 1 - x,
                ("=>", [a, b]) => u32::from(a <= b),
                ("xor", [a, b]) => a ^ b,
                ("=", [a, b]) => u32::from(a == b),
                ("ite", [c, a, b]) => {
                    if *c == 1 {
                        *a
                    } else {
                        *b
                    }
                }
                ("distinct", _) => {
                    args.sort_unstable();
                    u32::from(args.windows(2).all(|p| p[0] != p[1]))
                }
                _ => return None,
            },
            _ => return None,
        };
        (value < *self.sizes.get(&term.sort)?).then_some(value)
    }
}
