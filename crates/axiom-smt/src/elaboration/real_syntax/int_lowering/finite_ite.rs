use std::collections::{hash_map::DefaultHasher, HashMap, HashSet, VecDeque};
use std::hash::{Hash, Hasher};
use std::rc::Rc;

use super::{original::Originals, Failure, Meter};
use crate::certify::real_eval::{
    RealNode, RealNodeKind as K, RealRational, RealRoot, RealSort as S,
};
use crate::check_control::{ResourceKind, StopReason};
use crate::exact::ExactInteger;

#[cfg(test)]
mod tests;
use crate::certify::real_rewrite::{
    Cases, CheckedRewrite, Mapping, RewriteError, Rewritten, Rule, Step,
};

#[derive(Clone)]
enum Leaves {
    Finite(Option<Rc<[ExactInteger]>>),
    Unknown,
}

const NO_NODE: u32 = u32::MAX;

pub(super) fn check<'a>(
    original: &'a Originals,
    rewritten: Rewritten,
    meter: &mut Meter<'_>,
) -> Result<CheckedRewrite<'a>, Failure> {
    let mut remaining = meter.bound.saturating_sub(meter.used);
    let result = crate::certify::real_rewrite::check(
        original,
        rewritten,
        meter.control,
        &mut remaining,
        meter.bits,
    );
    meter.used = meter.bound - remaining;
    result.map_err(|error| match error {
        RewriteError::Invalid => invalid(),
        RewriteError::Incomplete => Failure::Incomplete {
            stage: "finite-ite-check",
            bound: meter.bound,
        },
        RewriteError::Stopped(reason) => Failure::Stopped(reason),
    })
}

#[cfg(test)]
fn verify(
    original: &Originals,
    rewritten: &Rewritten,
    meter: &mut Meter<'_>,
) -> Result<(), Failure> {
    check(original, rewritten.clone(), meter).map(|_| ())
}

fn memory() -> Failure {
    Failure::Stopped(StopReason::ResourceExhausted(ResourceKind::Memory))
}

fn invalid() -> Failure {
    Failure::Defect("finite integer conditional relation".into())
}

fn index(id: u32) -> Result<usize, Failure> {
    usize::try_from(id).map_err(|_| invalid())
}

fn push<T>(items: &mut Vec<T>, item: T, meter: &mut Meter<'_>) -> Result<(), Failure> {
    meter.take(1)?;
    items.try_reserve(1).map_err(|_| memory())?;
    items.push(item);
    Ok(())
}

fn copy<T: Clone>(items: &[T], meter: &mut Meter<'_>) -> Result<Vec<T>, Failure> {
    let mut result = Vec::new();
    result.try_reserve(items.len()).map_err(|_| memory())?;
    for item in items {
        meter.take(1)?;
        result.push(item.clone());
    }
    Ok(result)
}

fn same_constant(a: &Option<RealRational>, b: &Option<RealRational>) -> bool {
    match (a, b) {
        (None, None) => true,
        (Some(a), Some(b)) => a.numerator() == b.numerator() && a.denominator() == b.denominator(),
        _ => false,
    }
}

fn number(node: &RealNode) -> Option<ExactInteger> {
    if node.kind != K::IntNumeral || node.sort != S::Int || !node.args.is_empty() {
        return None;
    }
    let constant = node.constant.as_ref()?;
    (constant.denominator() == &1).then(|| ExactInteger::from_rug(constant.numerator().clone()))
}

fn pair(a: u32, b: u32) -> (u32, u32) {
    if a <= b {
        (a, b)
    } else {
        (b, a)
    }
}

fn key(node: &RealNode) -> u64 {
    let mut hash = DefaultHasher::new();
    node.kind.hash(&mut hash);
    node.sort.hash(&mut hash);
    node.args.hash(&mut hash);
    if let Some(value) = &node.constant {
        value.numerator().hash(&mut hash);
        value.denominator().hash(&mut hash);
    }
    hash.finish()
}

fn same_node(a: &RealNode, b: &RealNode) -> bool {
    a.kind == b.kind
        && a.sort == b.sort
        && a.args == b.args
        && same_constant(&a.constant, &b.constant)
}

fn sort_leaves(values: &mut Vec<ExactInteger>, meter: &mut Meter<'_>) -> Result<(), Failure> {
    if values.len() < 2 {
        return Ok(());
    }
    let mut scratch = copy(values, meter)?;
    let mut width = 1usize;
    while width < values.len() {
        let stride = width.checked_mul(2).ok_or_else(memory)?;
        for start in (0..values.len()).step_by(stride) {
            let middle = start.saturating_add(width).min(values.len());
            let end = start.saturating_add(stride).min(values.len());
            let (mut a, mut b) = (start, middle);
            for output in &mut scratch[start..end] {
                meter.take(1)?;
                if a < middle && (b == end || values[a] <= values[b]) {
                    *output = values[a].clone();
                    a += 1;
                } else {
                    *output = values[b].clone();
                    b += 1;
                }
            }
        }
        std::mem::swap(values, &mut scratch);
        width = stride;
    }
    let mut unique = 0usize;
    for read in 0..values.len() {
        meter.take(1)?;
        if unique == 0 || values[read] != values[unique - 1] {
            values.swap(unique, read);
            unique += 1;
        }
    }
    values.truncate(unique);
    Ok(())
}

fn intersection(
    a: &[ExactInteger],
    b: &[ExactInteger],
    meter: &mut Meter<'_>,
) -> Result<Vec<ExactInteger>, Failure> {
    let mut values = Vec::new();
    values
        .try_reserve(a.len().min(b.len()))
        .map_err(|_| memory())?;
    let (mut left, mut right) = (a, b);
    while let (Some((a, left_rest)), Some((b, right_rest))) =
        (left.split_first(), right.split_first())
    {
        meter.take(1)?;
        match a.cmp(b) {
            std::cmp::Ordering::Less => left = left_rest,
            std::cmp::Ordering::Greater => right = right_rest,
            std::cmp::Ordering::Equal => {
                values.push(a.clone());
                left = left_rest;
                right = right_rest;
            }
        }
    }
    Ok(values)
}

struct Builder {
    cases: Cases,
    arena: Vec<RealNode>,
    leaves: Vec<Leaves>,
    leaf_values: usize,
    leaf_limit: usize,
    cached_leaves: VecDeque<u32>,
    keys: HashMap<u64, u32>,
    next: Vec<u32>,
    pairs: HashMap<(u32, u32), u32>,
    steps: Vec<Step>,
    changed: bool,
}

impl Builder {
    fn node(&self, id: u32) -> Result<&RealNode, Failure> {
        self.arena.get(index(id)?).ok_or_else(invalid)
    }

    fn literal(&self, id: u32) -> Option<bool> {
        match self.node(id).ok()?.kind {
            K::BoolLiteral(value) => Some(value),
            _ => None,
        }
    }

    fn finite(&self, id: u32) -> Result<bool, Failure> {
        Ok(matches!(
            self.leaves.get(index(id)?).ok_or_else(invalid)?,
            Leaves::Finite(_)
        ))
    }

    fn complete(
        &mut self,
        id: u32,
        meter: &mut Meter<'_>,
    ) -> Result<Option<Rc<[ExactInteger]>>, Failure> {
        meter.take(1)?;
        match self.leaves.get(index(id)?).ok_or_else(invalid)? {
            Leaves::Finite(Some(values)) => return Ok(Some(Rc::clone(values))),
            Leaves::Unknown => return Ok(None),
            Leaves::Finite(None) => {}
        }
        let pending_limit = self.leaf_limit.max(self.arena.len());
        let mut seen = HashSet::new();
        seen.try_reserve(1).map_err(|_| memory())?;
        seen.insert(id);
        let mut work = Vec::new();
        let mut values = Vec::new();
        push(&mut work, id, meter)?;
        while let Some(id) = work.pop() {
            meter.take(1)?;
            let node = self.node(id)?;
            if node.kind == K::IntNumeral {
                if values.len() >= pending_limit {
                    return Err(Failure::Incomplete {
                        stage: "finite-ite-leaf-pending",
                        bound: pending_limit,
                    });
                }
                push(&mut values, number(node).ok_or_else(invalid)?, meter)?;
            } else if let (K::Itte, S::Int, &[_, positive, negative]) =
                (node.kind, node.sort, node.args.as_ref())
            {
                for child in [positive, negative] {
                    meter.take(1)?;
                    if !seen.contains(&child) {
                        if seen.len() >= pending_limit {
                            return Err(Failure::Incomplete {
                                stage: "finite-ite-leaf-pending",
                                bound: pending_limit,
                            });
                        }
                        seen.try_reserve(1).map_err(|_| memory())?;
                        seen.insert(child);
                        push(&mut work, child, meter)?;
                    }
                }
            } else {
                return Err(invalid());
            }
        }
        sort_leaves(&mut values, meter)?;
        let values: Rc<[ExactInteger]> = Rc::from(values);
        if values.len() <= self.leaf_limit {
            while values.len() > self.leaf_limit.saturating_sub(self.leaf_values) {
                meter.take(1)?;
                let previous = self.cached_leaves.pop_front().ok_or_else(invalid)?;
                let Leaves::Finite(cached) =
                    self.leaves.get_mut(index(previous)?).ok_or_else(invalid)?
                else {
                    return Err(invalid());
                };
                let previous = cached.take().ok_or_else(invalid)?;
                self.leaf_values = self
                    .leaf_values
                    .checked_sub(previous.len())
                    .ok_or_else(invalid)?;
            }
            self.cached_leaves.try_reserve(1).map_err(|_| memory())?;
            let Leaves::Finite(cached) = self.leaves.get_mut(index(id)?).ok_or_else(invalid)?
            else {
                return Err(invalid());
            };
            *cached = Some(Rc::clone(&values));
            self.leaf_values = self
                .leaf_values
                .checked_add(values.len())
                .ok_or_else(memory)?;
            self.cached_leaves.push_back(id);
        }
        Ok(Some(values))
    }

    fn intern(&mut self, node: RealNode, meter: &mut Meter<'_>) -> Result<u32, Failure> {
        meter.take(node.args.len().checked_add(1).ok_or_else(memory)?)?;
        let hash = key(&node);
        let head = self.keys.get(&hash).copied().unwrap_or(NO_NODE);
        let mut cursor = head;
        while cursor != NO_NODE {
            meter.take(1)?;
            if same_node(self.node(cursor)?, &node) {
                return Ok(cursor);
            }
            cursor = *self.next.get(index(cursor)?).ok_or_else(invalid)?;
        }
        let leaves = if node.kind == K::IntNumeral {
            number(&node).ok_or_else(invalid)?;
            Leaves::Finite(None)
        } else if node.kind == K::Itte && node.sort == S::Int && node.args.len() == 3 {
            let &[_, positive, negative] = node.args.as_ref() else {
                return Err(invalid());
            };
            if self.finite(positive)? && self.finite(negative)? {
                Leaves::Finite(None)
            } else {
                Leaves::Unknown
            }
        } else {
            Leaves::Unknown
        };
        let id = u32::try_from(self.arena.len())
            .ok()
            .filter(|&id| id != NO_NODE)
            .ok_or_else(memory)?;
        self.arena.try_reserve(1).map_err(|_| memory())?;
        self.keys.try_reserve(1).map_err(|_| memory())?;
        self.next.try_reserve(1).map_err(|_| memory())?;
        self.leaves.try_reserve(1).map_err(|_| memory())?;
        self.arena.push(node);
        self.leaves.push(leaves);
        self.next.push(head);
        self.keys.insert(hash, id);
        Ok(id)
    }

    fn raw(
        &mut self,
        kind: K,
        sort: S,
        args: Vec<u32>,
        meter: &mut Meter<'_>,
    ) -> Result<u32, Failure> {
        self.intern(
            RealNode {
                kind,
                sort,
                args: args.into_boxed_slice(),
                constant: None,
            },
            meter,
        )
    }

    fn boolean(&mut self, value: bool, meter: &mut Meter<'_>) -> Result<u32, Failure> {
        self.raw(K::BoolLiteral(value), S::Boolean, Vec::new(), meter)
    }

    fn integer(&mut self, value: ExactInteger, meter: &mut Meter<'_>) -> Result<u32, Failure> {
        if usize::try_from(value.significant_bits()).map_err(|_| memory())? > meter.bits {
            return Err(Failure::Incomplete {
                stage: "finite-ite-value-bits",
                bound: meter.bits,
            });
        }
        self.intern(
            RealNode {
                kind: K::IntNumeral,
                sort: S::Int,
                args: Box::new([]),
                constant: Some(RealRational::from_parts(
                    value.into_rug(),
                    rug::Integer::from(1),
                )),
            },
            meter,
        )
    }

    fn step(
        &mut self,
        from: u32,
        to: u32,
        rule: Rule,
        meter: &mut Meter<'_>,
    ) -> Result<(), Failure> {
        if from != to {
            push(&mut self.steps, Step { from, to, rule }, meter)?;
        }
        Ok(())
    }

    fn negation(&mut self, a: u32, meter: &mut Meter<'_>) -> Result<u32, Failure> {
        let raw = self.raw(K::Not, S::Boolean, vec![a], meter)?;
        self.simplify_boolean(raw, meter)
    }

    fn junction(&mut self, kind: K, args: Vec<u32>, meter: &mut Meter<'_>) -> Result<u32, Failure> {
        let raw = self.raw(kind, S::Boolean, args, meter)?;
        self.simplify_boolean(raw, meter)
    }

    fn simplify_boolean(&mut self, raw: u32, meter: &mut Meter<'_>) -> Result<u32, Failure> {
        let node = self.node(raw)?;
        let kind = node.kind;
        let sort = node.sort;
        let args = node.args.as_ref();
        let result = match kind {
            K::Not if args.len() == 1 => {
                let &[argument] = args else {
                    return Err(invalid());
                };
                if let Some(value) = self.literal(argument) {
                    self.boolean(!value, meter)?
                } else if self.node(argument)?.kind == K::Not {
                    let &[inner] = self.node(argument)?.args.as_ref() else {
                        return Err(invalid());
                    };
                    inner
                } else {
                    raw
                }
            }
            K::And | K::Or => {
                let conjunction = kind == K::And;
                let mut terms = Vec::new();
                let mut absorbing = false;
                for &a in args {
                    meter.take(1)?;
                    match self.literal(a) {
                        Some(value) if value != conjunction => {
                            absorbing = true;
                            break;
                        }
                        Some(_) => {}
                        None => push(&mut terms, a, meter)?,
                    }
                }
                if !absorbing {
                    terms.sort_unstable();
                    terms.dedup();
                    for &a in &terms {
                        meter.take(1)?;
                        let node = self.node(a)?;
                        if node.kind == K::Not {
                            let &[argument] = node.args.as_ref() else {
                                return Err(invalid());
                            };
                            if terms.binary_search(&argument).is_ok() {
                                absorbing = true;
                                break;
                            }
                        }
                    }
                }
                if absorbing {
                    self.boolean(!conjunction, meter)?
                } else if terms.is_empty() {
                    self.boolean(conjunction, meter)?
                } else if terms.len() == 1 {
                    *terms.first().ok_or_else(invalid)?
                } else {
                    self.raw(kind, S::Boolean, terms, meter)?
                }
            }
            K::Itte if args.len() == 3 => {
                let &[c, t, e] = args else {
                    return Err(invalid());
                };
                if let Some(condition) = self.literal(c) {
                    if condition {
                        t
                    } else {
                        e
                    }
                } else if t == e {
                    t
                } else if sort == S::Boolean {
                    match (self.literal(t), self.literal(e)) {
                        (Some(true), Some(false)) => c,
                        (Some(false), Some(true)) => self.negation(c, meter)?,
                        (_, Some(false)) => self.junction(K::And, vec![c, t], meter)?,
                        (Some(false), _) => {
                            let nc = self.negation(c, meter)?;
                            self.junction(K::And, vec![nc, e], meter)?
                        }
                        (Some(true), _) => self.junction(K::Or, vec![c, e], meter)?,
                        (_, Some(true)) => {
                            let nc = self.negation(c, meter)?;
                            self.junction(K::Or, vec![nc, t], meter)?
                        }
                        _ => raw,
                    }
                } else {
                    raw
                }
            }
            _ => raw,
        };
        self.step(raw, result, Rule::Boolean, meter)?;
        Ok(result)
    }

    fn constant_fold(&mut self, raw: u32, meter: &mut Meter<'_>) -> Result<u32, Failure> {
        let node = self.node(raw)?;
        if node.sort != S::Int
            || !matches!(node.kind, K::Add | K::Sub | K::Mul | K::UnaryMinus)
            || node.args.is_empty()
        {
            return Ok(raw);
        }
        let kind = node.kind;
        let args = copy(&node.args, meter)?;
        let (&first, rest) = args.split_first().ok_or_else(invalid)?;
        let Some(mut value) = number(self.node(first)?) else {
            return Ok(raw);
        };
        if kind == K::UnaryMinus {
            if args.len() != 1 {
                return Err(invalid());
            }
            value = value.neg();
        } else {
            for &arg in rest {
                meter.take(1)?;
                let Some(next) = number(self.node(arg)?) else {
                    return Ok(raw);
                };
                value = match kind {
                    K::Add => value.add(&next),
                    K::Sub => value.sub(&next),
                    K::Mul => value.mul(&next),
                    _ => return Err(invalid()),
                };
                if usize::try_from(value.significant_bits()).map_err(|_| memory())? > meter.bits {
                    return Err(Failure::Incomplete {
                        stage: "finite-ite-value-bits",
                        bound: meter.bits,
                    });
                }
            }
        }
        let result = self.integer(value, meter)?;
        self.step(raw, result, Rule::Constant, meter)?;
        Ok(result)
    }

    fn eq_raw(&mut self, a: u32, b: u32, meter: &mut Meter<'_>) -> Result<u32, Failure> {
        let (a, b) = pair(a, b);
        self.raw(K::Equal, S::Boolean, vec![a, b], meter)
    }

    fn equality(&mut self, a: u32, b: u32, meter: &mut Meter<'_>) -> Result<u32, Failure> {
        enum Frame {
            Visit((u32, u32)),
            Reuse((u32, u32), (u32, u32)),
            Branch {
                pair: (u32, u32),
                raw: u32,
                condition: u32,
                left: (u32, u32),
                right: (u32, u32),
            },
            Trees {
                pair: (u32, u32),
                raw: u32,
                terms: Vec<((u32, u32), (u32, u32))>,
            },
        }
        let root = pair(a, b);
        let mut work = Vec::new();
        push(&mut work, Frame::Visit(root), meter)?;
        while let Some(frame) = work.pop() {
            meter.take(1)?;
            let (current, result) = match frame {
                Frame::Visit(current) => {
                    if self.pairs.contains_key(&current) {
                        continue;
                    }
                    let (a, b) = current;
                    // Intern the comparison before its children. Its arena
                    // ID remains valid when the proof step is emitted.
                    let raw = self.eq_raw(a, b, meter)?;
                    if a == b {
                        let result = self.boolean(true, meter)?;
                        self.step(raw, result, Rule::Equality, meter)?;
                        (current, result)
                    } else if let (Some(a), Some(b)) =
                        (number(self.node(a)?), number(self.node(b)?))
                    {
                        let result = self.boolean(a == b, meter)?;
                        self.step(raw, result, Rule::Equality, meter)?;
                        (current, result)
                    } else {
                        if !self.finite(a)? || !self.finite(b)? {
                            self.pairs.try_reserve(1).map_err(|_| memory())?;
                            self.pairs.insert(current, raw);
                            continue;
                        }
                        let numeral_a = number(self.node(a)?);
                        let numeral_b = number(self.node(b)?);
                        if numeral_a.is_some() || numeral_b.is_some() {
                            let (tree, value) = if numeral_a.is_some() { (b, a) } else { (a, b) };
                            let suffix = self
                                .cases
                                .suffix(&self.arena, tree, value, |n| meter.take(n))?;
                            if suffix != tree {
                                let target = self.eq_raw(suffix, value, meter)?;
                                self.step(raw, target, Rule::Bypass, meter)?;
                                let child = pair(suffix, value);
                                push(&mut work, Frame::Reuse(current, child), meter)?;
                                push(&mut work, Frame::Visit(child), meter)?;
                                continue;
                            }
                            let node = self.node(tree)?;
                            let (K::Itte, &[condition, positive, negative]) =
                                (node.kind, node.args.as_ref())
                            else {
                                return Err(invalid());
                            };
                            let left = pair(positive, value);
                            let right = pair(negative, value);
                            push(
                                &mut work,
                                Frame::Branch {
                                    pair: current,
                                    raw,
                                    condition,
                                    left,
                                    right,
                                },
                                meter,
                            )?;
                            push(&mut work, Frame::Visit(right), meter)?;
                            push(&mut work, Frame::Visit(left), meter)?;
                            continue;
                        } else {
                            let left = self.complete(a, meter)?.ok_or_else(invalid)?;
                            let right = self.complete(b, meter)?.ok_or_else(invalid)?;
                            let common = intersection(&left, &right, meter)?;
                            let mut terms = Vec::new();
                            terms.try_reserve(common.len()).map_err(|_| memory())?;
                            for value in common {
                                meter.take(1)?;
                                let value = self.integer(value, meter)?;
                                terms.push((pair(a, value), pair(b, value)));
                            }
                            for &(left, right) in &terms {
                                self.eq_raw(left.0, left.1, meter)?;
                                self.eq_raw(right.0, right.1, meter)?;
                            }
                            let children = copy(&terms, meter)?;
                            push(
                                &mut work,
                                Frame::Trees {
                                    pair: current,
                                    raw,
                                    terms,
                                },
                                meter,
                            )?;
                            for (left, right) in children {
                                push(&mut work, Frame::Visit(right), meter)?;
                                push(&mut work, Frame::Visit(left), meter)?;
                            }
                            continue;
                        }
                    }
                }
                Frame::Reuse(current, child) => {
                    (current, *self.pairs.get(&child).ok_or_else(invalid)?)
                }
                Frame::Branch {
                    pair: current,
                    raw,
                    condition,
                    left,
                    right,
                } => {
                    let positive = *self.pairs.get(&left).ok_or_else(invalid)?;
                    let negative = *self.pairs.get(&right).ok_or_else(invalid)?;
                    let target = self.raw(
                        K::Itte,
                        S::Boolean,
                        vec![condition, positive, negative],
                        meter,
                    )?;
                    self.changed = true;
                    self.step(raw, target, Rule::TreeValue, meter)?;
                    let result = self.simplify_boolean(target, meter)?;
                    (current, result)
                }
                Frame::Trees {
                    pair: current,
                    raw,
                    terms,
                } => {
                    let mut clauses = Vec::new();
                    let mut conjunctions = Vec::new();
                    clauses.try_reserve(terms.len()).map_err(|_| memory())?;
                    conjunctions
                        .try_reserve(terms.len())
                        .map_err(|_| memory())?;
                    for (left, right) in terms {
                        meter.take(1)?;
                        let left = *self.pairs.get(&left).ok_or_else(invalid)?;
                        let right = *self.pairs.get(&right).ok_or_else(invalid)?;
                        let conjunction = self.raw(K::And, S::Boolean, vec![left, right], meter)?;
                        conjunctions.push(conjunction);
                        clauses.push(self.simplify_boolean(conjunction, meter)?);
                    }
                    let target = self.raw(K::Or, S::Boolean, clauses, meter)?;
                    self.changed = true;
                    self.step(raw, target, Rule::TreeTree { conjunctions }, meter)?;
                    let result = self.simplify_boolean(target, meter)?;
                    (current, result)
                }
            };
            self.pairs.try_reserve(1).map_err(|_| memory())?;
            self.pairs.insert(current, result);
        }
        self.pairs.get(&root).copied().ok_or_else(invalid)
    }

    fn simplify(&mut self, raw: u32, meter: &mut Meter<'_>) -> Result<u32, Failure> {
        let node = self.node(raw)?;
        match node.kind {
            K::Add | K::Sub | K::Mul | K::UnaryMinus => self.constant_fold(raw, meter),
            K::Not | K::And | K::Or | K::Itte => self.simplify_boolean(raw, meter),
            K::Equal if node.args.len() >= 2 => {
                let args = copy(&node.args, meter)?;
                let (&first, rest) = args.split_first().ok_or_else(invalid)?;
                if rest.iter().all(|&a| a == first) {
                    let result = self.boolean(true, meter)?;
                    self.step(raw, result, Rule::Equality, meter)?;
                    return Ok(result);
                }
                if self.node(first)?.sort != S::Int {
                    return Ok(raw);
                }
                if let &[second] = rest {
                    let canonical = self.eq_raw(first, second, meter)?;
                    self.step(raw, canonical, Rule::Equality, meter)?;
                    self.equality(first, second, meter)
                } else {
                    let mut comparisons = Vec::new();
                    comparisons.try_reserve(rest.len()).map_err(|_| memory())?;
                    for &other in rest {
                        comparisons.push(self.equality(first, other, meter)?);
                    }
                    let target = self.raw(K::And, S::Boolean, comparisons, meter)?;
                    self.step(raw, target, Rule::NaryEquality, meter)?;
                    self.simplify_boolean(target, meter)
                }
            }
            _ => Ok(raw),
        }
    }
}

pub(super) fn rewrite(
    original: &Originals,
    meter: &mut Meter<'_>,
) -> Result<Option<Rewritten>, Failure> {
    let mut leaf_limit = original.nodes.len();
    for node in &original.nodes {
        meter.take(1)?;
        leaf_limit = leaf_limit.checked_add(node.args.len()).ok_or_else(memory)?;
    }
    let mut builder = Builder {
        cases: Cases::default(),
        arena: Vec::new(),
        leaves: Vec::new(),
        leaf_values: 0,
        leaf_limit,
        cached_leaves: VecDeque::new(),
        keys: HashMap::new(),
        next: Vec::new(),
        pairs: HashMap::new(),
        steps: Vec::new(),
        changed: false,
    };
    let mut mapped: Vec<Mapping> = Vec::new();
    mapped
        .try_reserve(original.nodes.len())
        .map_err(|_| memory())?;
    let mut finite_trees = Vec::new();
    finite_trees
        .try_reserve(original.nodes.len())
        .map_err(|_| memory())?;
    for node in &original.nodes {
        meter.take(1)?;
        let mut args = Vec::new();
        args.try_reserve(node.args.len()).map_err(|_| memory())?;
        for &arg in &node.args {
            meter.take(1)?;
            args.push(mapped.get(index(arg)?).ok_or_else(invalid)?.result);
        }
        if node.kind == K::Equal && args.len() >= 2 {
            let mut finite_tree = false;
            let mut complete = true;
            for &arg in &node.args {
                meter.take(1)?;
                let mapping = mapped.get(index(arg)?).ok_or_else(invalid)?;
                finite_tree |= *finite_trees.get(index(arg)?).ok_or_else(invalid)?;
                complete &= builder.finite(mapping.result)?;
            }
            if finite_tree && complete {
                builder.changed = true;
            }
        }
        let raw = builder.intern(
            RealNode {
                kind: node.kind,
                sort: node.sort,
                args: args.into_boxed_slice(),
                constant: node.constant.clone(),
            },
            meter,
        )?;
        let result = builder.simplify(raw, meter)?;
        if node.kind == K::Itte && node.sort == S::Int && raw == result {
            let condition = *node.args.first().ok_or_else(invalid)?;
            let guard = mapped.get(index(condition)?).ok_or_else(invalid)?;
            if guard.raw != guard.result
                && builder
                    .cases
                    .record(&builder.arena, raw, guard.result, guard.raw)
                    .is_some()
            {
                builder.step(guard.raw, guard.result, Rule::Guard { tree: raw }, meter)?;
            }
        }
        let finite_tree = node.kind == K::Itte && node.sort == S::Int && builder.finite(result)?;
        mapped.push(Mapping { raw, result });
        finite_trees.push(finite_tree);
    }
    if !builder.changed {
        return Ok(None);
    }
    let mut roots = Vec::new();
    roots
        .try_reserve(original.roots.len())
        .map_err(|_| memory())?;
    let mut work = Vec::new();
    for root in &original.roots {
        let node = mapped.get(index(root.node)?).ok_or_else(invalid)?.result;
        push(&mut work, node, meter)?;
        roots.push(RealRoot {
            node,
            position: root.position,
        });
    }
    for (id, record) in builder.arena.iter().enumerate() {
        meter.take(1)?;
        if matches!(record.kind, K::Variable(_)) {
            push(&mut work, u32::try_from(id).map_err(|_| memory())?, meter)?;
        }
    }
    let mut live = Vec::new();
    live.try_reserve(builder.arena.len())
        .map_err(|_| memory())?;
    live.resize(builder.arena.len(), false);
    while let Some(id) = work.pop() {
        meter.take(1)?;
        if std::mem::replace(live.get_mut(index(id)?).ok_or_else(invalid)?, true) {
            continue;
        }
        let args = &builder.node(id)?.args;
        work.try_reserve(args.len()).map_err(|_| memory())?;
        work.extend(args.iter().copied());
    }
    let mut remap = Vec::new();
    remap
        .try_reserve(builder.arena.len())
        .map_err(|_| memory())?;
    remap.resize(builder.arena.len(), None);
    let mut output_sources = Vec::new();
    let mut nodes = Vec::new();
    for (old, record) in builder.arena.iter().enumerate() {
        meter.take(1)?;
        if !live.get(old).copied().ok_or_else(invalid)? {
            continue;
        }
        let mut args = Vec::new();
        args.try_reserve(record.args.len()).map_err(|_| memory())?;
        for &arg in &record.args {
            meter.take(1)?;
            args.push(
                remap
                    .get(index(arg)?)
                    .copied()
                    .flatten()
                    .ok_or_else(invalid)?,
            );
        }
        let new = u32::try_from(nodes.len()).map_err(|_| memory())?;
        push(
            &mut nodes,
            RealNode {
                kind: record.kind,
                sort: record.sort,
                args: args.into_boxed_slice(),
                constant: record.constant.clone(),
            },
            meter,
        )?;
        push(
            &mut output_sources,
            u32::try_from(old).map_err(|_| memory())?,
            meter,
        )?;
        *remap.get_mut(old).ok_or_else(invalid)? = Some(new);
    }
    for root in &mut roots {
        meter.take(1)?;
        root.node = remap
            .get(index(root.node)?)
            .copied()
            .flatten()
            .ok_or_else(invalid)?;
    }
    let mut symbol_ids = HashMap::new();
    symbol_ids
        .try_reserve(original.symbol_ids.len())
        .map_err(|_| memory())?;
    for (&source, &target) in &original.symbol_ids {
        meter.take(1)?;
        symbol_ids.insert(source, target);
    }
    let symbols = copy(&original.symbols, meter)?;
    let originals = Originals {
        nodes,
        roots,
        symbols,
        symbol_ids,
    };
    Ok(Some(Rewritten {
        originals,
        arena: builder.arena,
        steps: builder.steps,
        mapped,
        output_sources,
    }))
}
