use std::collections::{hash_map::DefaultHasher, HashMap};
use std::hash::{Hash, Hasher};

use crate::certify::real_eval::{
    RealNode, RealNodeKind as K, RealRational, RealRoot, RealSort as S, RealSymbol,
};
use crate::check_control::{CheckControl, ResourceKind, StopReason};
use crate::exact::ExactInteger;

mod cases;
pub(crate) use cases::Cases;

#[derive(Clone)]
pub(crate) struct Originals {
    pub(crate) nodes: Vec<RealNode>,
    pub(crate) roots: Vec<RealRoot>,
    pub(crate) symbols: Vec<RealSymbol>,
    pub(crate) symbol_ids: HashMap<usize, u32>,
}

impl Originals {
    pub(crate) fn new() -> Self {
        Self {
            nodes: Vec::new(),
            roots: Vec::new(),
            symbols: Vec::new(),
            symbol_ids: HashMap::new(),
        }
    }
}

#[derive(Clone)]
pub(crate) enum Rule {
    Constant,
    Boolean,
    Equality,
    NaryEquality,
    Prune,
    TreeValue,
    Guard { tree: u32 },
    Bypass,
    TreeTree { conjunctions: Vec<u32> },
}

#[derive(Clone)]
pub(crate) struct Step {
    pub(crate) from: u32,
    pub(crate) to: u32,
    pub(crate) rule: Rule,
}

#[derive(Clone)]
pub(crate) struct Mapping {
    pub(crate) raw: u32,
    pub(crate) result: u32,
}

#[derive(Clone)]
pub(crate) struct Rewritten {
    pub(crate) originals: Originals,
    pub(crate) arena: Vec<RealNode>,
    pub(crate) steps: Vec<Step>,
    pub(crate) mapped: Vec<Mapping>,
    pub(crate) output_sources: Vec<u32>,
}

pub(crate) struct CheckedRewrite<'a> {
    original: &'a Originals,
    originals: Originals,
}

impl CheckedRewrite<'_> {
    pub(crate) fn originals(&self) -> &Originals {
        &self.originals
    }

    pub(crate) fn original(&self) -> &Originals {
        self.original
    }
}

#[derive(Debug)]
pub(crate) enum RewriteError {
    Invalid,
    Incomplete,
    Stopped(StopReason),
}

struct Meter<'a> {
    control: &'a CheckControl,
    remaining: &'a mut usize,
    bits: usize,
}

impl Meter<'_> {
    fn take(&mut self, amount: usize) -> Result<(), RewriteError> {
        self.control.poll().map_err(RewriteError::Stopped)?;
        *self.remaining = self
            .remaining
            .checked_sub(amount)
            .ok_or(RewriteError::Incomplete)?;
        Ok(())
    }
}

fn memory() -> RewriteError {
    RewriteError::Stopped(StopReason::ResourceExhausted(ResourceKind::Memory))
}

fn invalid() -> RewriteError {
    RewriteError::Invalid
}

fn index(id: u32) -> Result<usize, RewriteError> {
    usize::try_from(id).map_err(|_| invalid())
}

fn push<T>(items: &mut Vec<T>, item: T, meter: &mut Meter<'_>) -> Result<(), RewriteError> {
    meter.take(1)?;
    items.try_reserve(1).map_err(|_| memory())?;
    items.push(item);
    Ok(())
}

fn copy<T: Clone>(items: &[T], meter: &mut Meter<'_>) -> Result<Vec<T>, RewriteError> {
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

fn union(
    a: &[ExactInteger],
    b: &[ExactInteger],
    meter: &mut Meter<'_>,
) -> Result<Vec<ExactInteger>, RewriteError> {
    let capacity = a.len().checked_add(b.len()).ok_or_else(memory)?;
    let mut values = Vec::new();
    values.try_reserve(capacity).map_err(|_| memory())?;
    let (mut left, mut right) = (a, b);
    while !left.is_empty() || !right.is_empty() {
        meter.take(1)?;
        let value = match (left.split_first(), right.split_first()) {
            (Some((a, rest)), Some((b, _))) if a < b => {
                left = rest;
                a
            }
            (Some((a, _)), Some((b, rest))) if b < a => {
                right = rest;
                b
            }
            (Some((a, left_rest)), Some((_, right_rest))) => {
                left = left_rest;
                right = right_rest;
                a
            }
            (Some((a, rest)), None) => {
                left = rest;
                a
            }
            (None, Some((b, rest))) => {
                right = rest;
                b
            }
            (None, None) => return Err(invalid()),
        };
        values.push(value.clone());
    }
    Ok(values)
}

struct Relation<'a> {
    view: &'a Rewritten,
    parents: Vec<u32>,
    ranks: Vec<u8>,
    lookup: HashMap<u64, Vec<u32>>,
    leaf_cache: HashMap<u32, Vec<ExactInteger>>,
    retained_leaves: usize,
    leaf_limit: usize,
}

impl Relation<'_> {
    fn node(&self, id: u32) -> Result<&RealNode, RewriteError> {
        self.view.arena.get(index(id)?).ok_or_else(invalid)
    }

    fn representative(&mut self, id: u32, meter: &mut Meter<'_>) -> Result<u32, RewriteError> {
        let mut root = id;
        loop {
            meter.take(1)?;
            let parent = *self.parents.get(index(root)?).ok_or_else(invalid)?;
            if parent == root {
                break;
            }
            root = parent;
        }
        let mut current = id;
        while current != root {
            meter.take(1)?;
            let parent = self.parents.get_mut(index(current)?).ok_or_else(invalid)?;
            current = std::mem::replace(parent, root);
        }
        Ok(root)
    }

    fn equivalent(&mut self, a: u32, b: u32, meter: &mut Meter<'_>) -> Result<bool, RewriteError> {
        Ok(self.representative(a, meter)? == self.representative(b, meter)?)
    }

    fn join(&mut self, a: u32, b: u32, meter: &mut Meter<'_>) -> Result<(), RewriteError> {
        let mut a = self.representative(a, meter)?;
        let mut b = self.representative(b, meter)?;
        if a == b {
            return Ok(());
        }
        let mut rank_a = *self.ranks.get(index(a)?).ok_or_else(invalid)?;
        let mut rank_b = *self.ranks.get(index(b)?).ok_or_else(invalid)?;
        if rank_a < rank_b {
            std::mem::swap(&mut a, &mut b);
            std::mem::swap(&mut rank_a, &mut rank_b);
        }
        *self.parents.get_mut(index(b)?).ok_or_else(invalid)? = a;
        if rank_a == rank_b {
            *self.ranks.get_mut(index(a)?).ok_or_else(invalid)? =
                rank_a.checked_add(1).ok_or_else(invalid)?;
        }
        Ok(())
    }

    fn leaves(
        &mut self,
        root: u32,
        meter: &mut Meter<'_>,
    ) -> Result<Vec<ExactInteger>, RewriteError> {
        enum Frame {
            Visit(u32),
            Merge(u32),
        }
        let mut work = Vec::new();
        let mut values: Vec<Vec<ExactInteger>> = Vec::new();
        let pending_limit = self.leaf_limit.max(self.view.arena.len());
        let mut pending = 0usize;
        push(&mut work, Frame::Visit(root), meter)?;
        while let Some(frame) = work.pop() {
            meter.take(1)?;
            match frame {
                Frame::Visit(id) => {
                    if let Some(cached) = self.leaf_cache.get(&id) {
                        pending = pending
                            .checked_add(cached.len())
                            .filter(|&entries| entries <= pending_limit)
                            .ok_or(RewriteError::Incomplete)?;
                        let value = copy(cached, meter)?;
                        push(&mut values, value, meter)?;
                        continue;
                    }
                    let node = self.node(id)?;
                    if node.kind == K::IntNumeral {
                        pending = pending
                            .checked_add(1)
                            .filter(|&entries| entries <= pending_limit)
                            .ok_or(RewriteError::Incomplete)?;
                        let value = number(node).ok_or_else(invalid)?;
                        let mut leaves = Vec::new();
                        push(&mut leaves, value, meter)?;
                        push(&mut values, leaves, meter)?;
                    } else if let (K::Itte, S::Int, &[_, positive, negative]) =
                        (node.kind, node.sort, node.args.as_ref())
                    {
                        push(&mut work, Frame::Merge(id), meter)?;
                        push(&mut work, Frame::Visit(negative), meter)?;
                        push(&mut work, Frame::Visit(positive), meter)?;
                    } else {
                        return Err(invalid());
                    }
                }
                Frame::Merge(id) => {
                    let right = values.pop().ok_or_else(invalid)?;
                    let left = values.pop().ok_or_else(invalid)?;
                    pending = pending
                        .checked_sub(right.len())
                        .and_then(|entries| entries.checked_sub(left.len()))
                        .ok_or_else(invalid)?;
                    let merged = union(&left, &right, meter)?;
                    pending = pending
                        .checked_add(merged.len())
                        .filter(|&entries| entries <= pending_limit)
                        .ok_or(RewriteError::Incomplete)?;
                    if merged.len() <= self.leaf_limit.saturating_sub(self.retained_leaves) {
                        let cached = copy(&merged, meter)?;
                        self.leaf_cache.try_reserve(1).map_err(|_| memory())?;
                        self.retained_leaves += cached.len();
                        self.leaf_cache.insert(id, cached);
                    }
                    push(&mut values, merged, meter)?;
                }
            }
        }
        if values.len() != 1 {
            return Err(invalid());
        }
        values.pop().ok_or_else(invalid)
    }

    fn find(
        &self,
        kind: K,
        sort: S,
        args: &[u32],
        meter: &mut Meter<'_>,
    ) -> Result<Option<u32>, RewriteError> {
        let node = RealNode {
            kind,
            sort,
            args: copy(args, meter)?.into_boxed_slice(),
            constant: None,
        };
        if let Some(ids) = self.lookup.get(&key(&node)) {
            for &id in ids {
                meter.take(node.args.len().saturating_add(1))?;
                if same_node(self.node(id)?, &node) {
                    return Ok(Some(id));
                }
            }
        }
        Ok(None)
    }

    fn shape(
        &mut self,
        target: u32,
        kind: K,
        args: &[u32],
        meter: &mut Meter<'_>,
    ) -> Result<bool, RewriteError> {
        let Some(expected) = self.find(kind, S::Boolean, args, meter)? else {
            return Ok(false);
        };
        self.equivalent(target, expected, meter)
    }

    fn boolean(
        &mut self,
        target: u32,
        value: bool,
        meter: &mut Meter<'_>,
    ) -> Result<bool, RewriteError> {
        self.shape(target, K::BoolLiteral(value), &[], meter)
    }

    fn literal(&self, id: u32) -> Result<Option<bool>, RewriteError> {
        Ok(match self.node(id)?.kind {
            K::BoolLiteral(value) => Some(value),
            _ => None,
        })
    }

    fn equality(&self, a: u32, b: u32, meter: &mut Meter<'_>) -> Result<u32, RewriteError> {
        let (a, b) = pair(a, b);
        self.find(K::Equal, S::Boolean, &[a, b], meter)?
            .ok_or_else(invalid)
    }

    fn constant_step(
        &mut self,
        from: u32,
        to: u32,
        meter: &mut Meter<'_>,
    ) -> Result<bool, RewriteError> {
        let source = self.node(from)?;
        if source.sort != S::Int || source.args.is_empty() {
            return Ok(false);
        }
        let kind = source.kind;
        if !matches!(kind, K::Add | K::Sub | K::Mul | K::UnaryMinus) {
            return Ok(false);
        }
        if kind == K::UnaryMinus && source.args.len() != 1 {
            return Ok(false);
        }
        let args = copy(&source.args, meter)?;
        let (first, rest) = args.split_first().ok_or_else(invalid)?;
        let first = self.node(*first)?;
        if first.kind != K::IntNumeral || first.sort != S::Int {
            return Ok(false);
        }
        let Some(first) = &first.constant else {
            return Ok(false);
        };
        if first.denominator() != &1 {
            return Ok(false);
        }
        let mut result = first.numerator().clone();
        if kind == K::UnaryMinus {
            result = -result;
        } else {
            for &arg in rest {
                meter.take(1)?;
                let next = self.node(arg)?;
                if next.kind != K::IntNumeral || next.sort != S::Int {
                    return Ok(false);
                }
                let Some(next) = &next.constant else {
                    return Ok(false);
                };
                if next.denominator() != &1 {
                    return Ok(false);
                }
                match kind {
                    K::Add => result += next.numerator(),
                    K::Sub => result -= next.numerator(),
                    K::Mul => result *= next.numerator(),
                    _ => return Ok(false),
                }
                if usize::try_from(result.significant_bits()).map_err(|_| memory())? > meter.bits {
                    return Err(RewriteError::Incomplete);
                }
            }
        }
        let output = self.node(to)?;
        Ok(output.kind == K::IntNumeral
            && output.sort == S::Int
            && output.args.is_empty()
            && output
                .constant
                .as_ref()
                .is_some_and(|value| value.denominator() == &1 && value.numerator() == &result))
    }

    fn boolean_step(
        &mut self,
        from: u32,
        to: u32,
        meter: &mut Meter<'_>,
    ) -> Result<bool, RewriteError> {
        let source = self.node(from)?;
        let kind = source.kind;
        let sort = source.sort;
        let args = copy(&source.args, meter)?;
        match kind {
            K::Not if sort == S::Boolean && args.len() == 1 => {
                let &[arg] = args.as_slice() else {
                    return Err(invalid());
                };
                if let Some(value) = self.literal(arg)? {
                    return self.boolean(to, !value, meter);
                }
                let inner = self.node(arg)?;
                if let (K::Not, &[arg]) = (inner.kind, inner.args.as_ref()) {
                    return self.equivalent(to, arg, meter);
                }
                Ok(false)
            }
            K::And | K::Or if sort == S::Boolean => {
                let identity = kind == K::And;
                let mut operands = Vec::new();
                for id in args {
                    meter.take(1)?;
                    if let Some(value) = self.literal(id)? {
                        if value != identity {
                            return self.boolean(to, !identity, meter);
                        }
                        continue;
                    }
                    push(&mut operands, id, meter)?;
                }
                sort_ids(&mut operands, meter)?;
                for &id in &operands {
                    meter.take(1)?;
                    let operand = self.node(id)?;
                    match (operand.kind, operand.args.as_ref()) {
                        (K::Not, &[arg]) if operands.binary_search(&arg).is_ok() => {
                            return self.boolean(to, !identity, meter);
                        }
                        _ => {}
                    }
                }
                match operands.as_slice() {
                    [] => self.boolean(to, identity, meter),
                    &[operand] => self.equivalent(to, operand, meter),
                    _ => self.shape(to, kind, &operands, meter),
                }
            }
            K::Itte if args.len() == 3 => {
                let &[c, positive, negative] = args.as_slice() else {
                    return Err(invalid());
                };
                if let Some(condition) = self.literal(c)? {
                    return self.equivalent(to, if condition { positive } else { negative }, meter);
                }
                if positive == negative {
                    return self.equivalent(to, positive, meter);
                }
                if sort != S::Boolean {
                    return Ok(false);
                }
                let p = self.literal(positive)?;
                let n = self.literal(negative)?;
                match (p, n) {
                    (Some(true), Some(false)) => self.equivalent(to, c, meter),
                    (Some(false), Some(true)) => self.shape(to, K::Not, &[c], meter),
                    (_, Some(false)) => self.shape(to, K::And, &[c, positive], meter),
                    (Some(false), _) => {
                        let negated = self.negated(c, meter)?;
                        self.shape(to, K::And, &[negated, negative], meter)
                    }
                    (Some(true), _) => self.shape(to, K::Or, &[c, negative], meter),
                    (_, Some(true)) => {
                        let negated = self.negated(c, meter)?;
                        self.shape(to, K::Or, &[negated, positive], meter)
                    }
                    _ => Ok(false),
                }
            }
            _ => Ok(false),
        }
    }

    fn negated(&self, id: u32, meter: &mut Meter<'_>) -> Result<u32, RewriteError> {
        let node = self.node(id)?;
        if let K::BoolLiteral(value) = node.kind {
            return self
                .find(K::BoolLiteral(!value), S::Boolean, &[], meter)?
                .ok_or_else(invalid);
        }
        if let (K::Not, &[arg]) = (node.kind, node.args.as_ref()) {
            return Ok(arg);
        }
        self.find(K::Not, S::Boolean, &[id], meter)?
            .ok_or_else(invalid)
    }

    fn equality_step(
        &mut self,
        from: u32,
        to: u32,
        meter: &mut Meter<'_>,
    ) -> Result<bool, RewriteError> {
        let node = self.node(from)?;
        if node.kind != K::Equal || node.sort != S::Boolean || node.args.len() < 2 {
            return Ok(false);
        }
        let args = copy(&node.args, meter)?;
        if let &[left, right] = args.as_slice() {
            let output = self.node(to)?;
            match (output.kind, output.sort, output.args.as_ref()) {
                (K::Equal, S::Boolean, &[a, b])
                    if (a == left && b == right) || (a == right && b == left) =>
                {
                    return Ok(true);
                }
                _ => {}
            }
        }
        let (first, rest) = args.split_first().ok_or_else(invalid)?;
        if rest.iter().all(|id| id == first) {
            return self.boolean(to, true, meter);
        }
        let &[left, right] = args.as_slice() else {
            return Ok(false);
        };
        let left = self.node(left)?;
        let right = self.node(right)?;
        if let (Some(a), Some(b)) = (&left.constant, &right.constant) {
            if left.kind == K::IntNumeral
                && right.kind == K::IntNumeral
                && a.denominator() == &1
                && b.denominator() == &1
            {
                return self.boolean(to, a.numerator() == b.numerator(), meter);
            }
        }
        Ok(false)
    }

    fn nary_step(
        &mut self,
        from: u32,
        to: u32,
        meter: &mut Meter<'_>,
    ) -> Result<bool, RewriteError> {
        let original = self.node(from)?;
        if original.kind != K::Equal || original.args.len() < 3 {
            return Ok(false);
        }
        let args = copy(&original.args, meter)?;
        let (&first, rest) = args.split_first().ok_or_else(invalid)?;
        if self.node(first)?.sort != S::Int {
            return Ok(false);
        }
        let target = self.node(to)?;
        if target.kind != K::And || target.args.len() != rest.len() {
            return Ok(false);
        }
        let terms = copy(&target.args, meter)?;
        for (&arg, &term) in rest.iter().zip(&terms) {
            meter.take(1)?;
            let equality = self.equality(first, arg, meter)?;
            if !self.equivalent(equality, term, meter)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn prune_step(
        &mut self,
        from: u32,
        to: u32,
        meter: &mut Meter<'_>,
    ) -> Result<bool, RewriteError> {
        let source = self.node(from)?;
        if source.kind != K::Equal || source.args.len() != 2 {
            return Ok(false);
        }
        let &[a, b] = source.args.as_ref() else {
            return Err(invalid());
        };
        let (tree, value) = if let Some(value) = number(self.node(a)?) {
            (b, value)
        } else if let Some(value) = number(self.node(b)?) {
            (a, value)
        } else {
            return Ok(false);
        };
        let leaves = self.leaves(tree, meter)?;
        let mut found = false;
        for leaf in &leaves {
            meter.take(1)?;
            if leaf == &value {
                found = true;
                break;
            }
        }
        if !found {
            return self.boolean(to, false, meter);
        }
        if leaves.len() == 1 {
            return self.boolean(to, true, meter);
        }
        Ok(false)
    }

    fn tree_value_step(
        &mut self,
        from: u32,
        to: u32,
        meter: &mut Meter<'_>,
    ) -> Result<bool, RewriteError> {
        let source = self.node(from)?;
        if source.kind != K::Equal || source.args.len() != 2 {
            return Ok(false);
        }
        let &[a, b] = source.args.as_ref() else {
            return Err(invalid());
        };
        let (tree, value) = if number(self.node(a)?).is_some() {
            (b, a)
        } else if number(self.node(b)?).is_some() {
            (a, b)
        } else {
            return Ok(false);
        };
        let tree = self.node(tree)?;
        if tree.kind != K::Itte || tree.sort != S::Int || tree.args.len() != 3 {
            return Ok(false);
        }
        let branch = copy(&tree.args, meter)?;
        let &[condition, positive_branch, negative_branch] = branch.as_slice() else {
            return Err(invalid());
        };
        let target = self.node(to)?;
        if target.kind != K::Itte || target.sort != S::Boolean || target.args.len() != 3 {
            return Ok(false);
        }
        let terms = copy(&target.args, meter)?;
        let &[target_condition, positive_term, negative_term] = terms.as_slice() else {
            return Err(invalid());
        };
        if target_condition != condition {
            return Ok(false);
        }
        let positive = self.equality(positive_branch, value, meter)?;
        let negative = self.equality(negative_branch, value, meter)?;
        Ok(self.equivalent(positive, positive_term, meter)?
            && self.equivalent(negative, negative_term, meter)?)
    }

    fn tree_tree_step(
        &mut self,
        from: u32,
        to: u32,
        conjunctions: &[u32],
        meter: &mut Meter<'_>,
    ) -> Result<bool, RewriteError> {
        let source = self.node(from)?;
        if source.kind != K::Equal || source.args.len() != 2 {
            return Ok(false);
        }
        let &[a, b] = source.args.as_ref() else {
            return Err(invalid());
        };
        let left = self.leaves(a, meter)?;
        let right = self.leaves(b, meter)?;
        let target = self.node(to)?;
        if target.kind != K::Or || target.args.len() != conjunctions.len() {
            return Ok(false);
        }
        let terms = copy(&target.args, meter)?;
        let (mut i, mut j, mut term) = (0, 0, 0);
        while let (Some(left_value), Some(right_value)) = (left.get(i), right.get(j)) {
            meter.take(1)?;
            match left_value.cmp(right_value) {
                std::cmp::Ordering::Less => i += 1,
                std::cmp::Ordering::Greater => j += 1,
                std::cmp::Ordering::Equal => {
                    let Some(&conjunction) = conjunctions.get(term) else {
                        return Ok(false);
                    };
                    let node = self.node(conjunction)?;
                    if node.kind != K::And || node.args.len() != 2 {
                        return Ok(false);
                    }
                    let &[left_part, right_part] = node.args.as_ref() else {
                        return Err(invalid());
                    };
                    let value = left_value;
                    let mut value_id = None;
                    let numeral = RealNode {
                        kind: K::IntNumeral,
                        sort: S::Int,
                        args: Box::new([]),
                        constant: Some(RealRational::from_parts(
                            value.to_rug(),
                            rug::Integer::from(1),
                        )),
                    };
                    if let Some(candidates) = self.lookup.get(&key(&numeral)) {
                        for &candidate in candidates {
                            meter.take(1)?;
                            if same_node(self.node(candidate)?, &numeral) {
                                value_id = Some(candidate);
                                break;
                            }
                        }
                    }
                    let Some(value) = value_id else {
                        return Ok(false);
                    };
                    let left_equality = self.equality(a, value, meter)?;
                    let right_equality = self.equality(b, value, meter)?;
                    let target = *terms.get(term).ok_or_else(invalid)?;
                    if !self.equivalent(left_equality, left_part, meter)?
                        || !self.equivalent(right_equality, right_part, meter)?
                        || !self.equivalent(conjunction, target, meter)?
                    {
                        return Ok(false);
                    }
                    i += 1;
                    j += 1;
                    term += 1;
                }
            }
        }
        Ok(term == conjunctions.len())
    }
}

fn sort_ids(values: &mut Vec<u32>, meter: &mut Meter<'_>) -> Result<(), RewriteError> {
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
                    *output = values[a];
                    a += 1;
                } else {
                    *output = values[b];
                    b += 1;
                }
            }
        }
        std::mem::swap(values, &mut scratch);
        width = stride;
    }
    let mut unique = 0;
    for read in 0..values.len() {
        meter.take(1)?;
        if unique == 0 || values[unique - 1] != values[read] {
            values[unique] = values[read];
            unique += 1;
        }
    }
    values.truncate(unique);
    Ok(())
}

fn sorted_nodes(
    nodes: &[RealNode],
    originals: &Originals,
    empty_junctions: bool,
    meter: &mut Meter<'_>,
) -> Result<(), RewriteError> {
    for (position, node) in nodes.iter().enumerate() {
        meter.take(1)?;
        let mut integers = true;
        let mut booleans = true;
        for &arg in &node.args {
            meter.take(1)?;
            let offset = index(arg)?;
            if offset >= position {
                return Err(invalid());
            }
            let child = nodes.get(offset).ok_or_else(invalid)?;
            integers &= child.sort == S::Int;
            booleans &= child.sort == S::Boolean;
        }
        if node.kind != K::IntNumeral && node.constant.is_some() {
            return Err(invalid());
        }
        let count = node.args.len();
        let int = node.sort == S::Int && integers;
        let boolean = node.sort == S::Boolean;
        let valid = match node.kind {
            K::Variable(symbol) => {
                let declaration = originals.symbols.get(index(symbol)?).ok_or_else(invalid)?;
                count == 0
                    && matches!(node.sort, S::Int | S::Boolean)
                    && declaration.result_sort == node.sort
                    && declaration.argument_sorts.is_empty()
            }
            K::IntNumeral => {
                let constant = node.constant.as_ref().ok_or_else(invalid)?;
                if usize::try_from(constant.numerator().significant_bits()).map_err(|_| memory())?
                    > meter.bits
                {
                    return Err(RewriteError::Incomplete);
                }
                node.sort == S::Int && count == 0 && constant.denominator() == &1
            }
            K::BoolLiteral(_) => boolean && count == 0,
            K::UnaryMinus => int && count == 1,
            K::Add => int && count >= 1,
            K::Sub | K::Mul => int && count >= 2,
            K::IntDiv | K::IntMod => int && count == 2,
            K::IntAbs => int && count == 1,
            K::Not => boolean && booleans && count == 1,
            K::And | K::Or => boolean && booleans && (empty_junctions || count >= 1),
            K::Xor | K::Implies => boolean && booleans && count >= 2,
            K::Equal | K::Distinct => boolean && (integers || booleans) && count >= 2,
            K::LessThan | K::LessEqual | K::GreaterThan | K::GreaterEqual => {
                boolean && integers && count >= 2
            }
            K::Itte => {
                if let &[condition, positive, negative] = node.args.as_ref() {
                    nodes[index(condition)?].sort == S::Boolean
                        && matches!(node.sort, S::Int | S::Boolean)
                        && nodes[index(positive)?].sort == node.sort
                        && nodes[index(negative)?].sort == node.sort
                } else {
                    false
                }
            }
            _ => false,
        };
        if !valid {
            return Err(invalid());
        }
    }
    Ok(())
}

fn roots(originals: &Originals, meter: &mut Meter<'_>) -> Result<(), RewriteError> {
    for (position, root) in originals.roots.iter().enumerate() {
        meter.take(1)?;
        if root.position != position
            || originals
                .nodes
                .get(index(root.node)?)
                .ok_or_else(invalid)?
                .sort
                != S::Boolean
        {
            return Err(invalid());
        }
    }
    Ok(())
}

fn verify(
    original: &Originals,
    rewritten: &Rewritten,
    meter: &mut Meter<'_>,
) -> Result<(), RewriteError> {
    if original.nodes.len() != rewritten.mapped.len()
        || original.roots.len() != rewritten.originals.roots.len()
        || rewritten.output_sources.len() != rewritten.originals.nodes.len()
        || original.symbols.len() != rewritten.originals.symbols.len()
        || original.symbol_ids.len() != rewritten.originals.symbol_ids.len()
    {
        return Err(invalid());
    }
    for (source, target) in &original.symbol_ids {
        meter.take(1)?;
        if rewritten.originals.symbol_ids.get(source) != Some(target) {
            return Err(invalid());
        }
    }
    for (a, b) in original.symbols.iter().zip(&rewritten.originals.symbols) {
        meter.take(1)?;
        if a.name != b.name
            || a.result_sort != b.result_sort
            || a.argument_sorts != b.argument_sorts
        {
            return Err(invalid());
        }
    }
    sorted_nodes(&original.nodes, original, false, meter)?;
    sorted_nodes(&rewritten.arena, original, true, meter)?;
    sorted_nodes(&rewritten.originals.nodes, original, false, meter)?;
    roots(original, meter)?;
    roots(&rewritten.originals, meter)?;
    let mut relation = Relation {
        view: rewritten,
        parents: Vec::new(),
        ranks: Vec::new(),
        lookup: HashMap::new(),
        leaf_cache: HashMap::new(),
        retained_leaves: 0,
        leaf_limit: original.nodes.len(),
    };
    relation
        .parents
        .try_reserve(rewritten.arena.len())
        .map_err(|_| memory())?;
    relation
        .ranks
        .try_reserve(rewritten.arena.len())
        .map_err(|_| memory())?;
    for (id, node) in rewritten.arena.iter().enumerate() {
        meter.take(node.args.len().saturating_add(1))?;
        let id = u32::try_from(id).map_err(|_| memory())?;
        relation.parents.push(id);
        relation.ranks.push(0);
        let node_key = key(node);
        let mut identical = None;
        if let Some(bucket) = relation.lookup.get(&node_key) {
            for &candidate in bucket {
                meter.take(node.args.len().saturating_add(1))?;
                if same_node(relation.node(candidate)?, node) {
                    identical = Some(candidate);
                    break;
                }
            }
        }
        if let Some(identical) = identical {
            relation.join(identical, id, meter)?;
        }
        relation.lookup.try_reserve(1).map_err(|_| memory())?;
        let bucket = relation.lookup.entry(node_key).or_default();
        bucket.try_reserve(1).map_err(|_| memory())?;
        bucket.push(id);
    }
    let mut cases = Cases::default();
    for step in &rewritten.steps {
        meter.take(1)?;
        if relation.node(step.from)?.sort != relation.node(step.to)?.sort {
            return Err(invalid());
        }
        let valid = match &step.rule {
            Rule::Constant => relation.constant_step(step.from, step.to, meter)?,
            Rule::Boolean => relation.boolean_step(step.from, step.to, meter)?,
            Rule::Equality => relation.equality_step(step.from, step.to, meter)?,
            Rule::NaryEquality => relation.nary_step(step.from, step.to, meter)?,
            Rule::Prune => relation.prune_step(step.from, step.to, meter)?,
            Rule::TreeValue => relation.tree_value_step(step.from, step.to, meter)?,
            Rule::Guard { tree } => {
                relation.equivalent(step.from, step.to, meter)?
                    && cases
                        .record(&rewritten.arena, *tree, step.to, step.from)
                        .is_some()
            }
            Rule::Bypass => {
                let source = relation.node(step.from)?;
                let (K::Equal, &[a, b]) = (source.kind, source.args.as_ref()) else {
                    return Err(invalid());
                };
                let (tree, value) = if number(relation.node(a)?).is_some() {
                    (b, a)
                } else {
                    (a, b)
                };
                let suffix = cases.suffix(&rewritten.arena, tree, value, |n| meter.take(n))?;
                suffix != tree && relation.equality(suffix, value, meter)? == step.to
            }
            Rule::TreeTree { conjunctions } => {
                relation.tree_tree_step(step.from, step.to, conjunctions, meter)?
            }
        };
        if !valid {
            return Err(invalid());
        }
        relation.join(step.from, step.to, meter)?;
    }
    for (id, (node, mapping)) in original.nodes.iter().zip(&rewritten.mapped).enumerate() {
        meter.take(1)?;
        let raw = relation.node(mapping.raw)?;
        if node.kind != raw.kind
            || node.sort != raw.sort
            || !same_constant(&node.constant, &raw.constant)
            || node.args.len() != raw.args.len()
        {
            return Err(invalid());
        }
        for (&source, &target) in node.args.iter().zip(&raw.args) {
            meter.take(1)?;
            if index(source)? >= id
                || rewritten
                    .mapped
                    .get(index(source)?)
                    .ok_or_else(invalid)?
                    .result
                    != target
            {
                return Err(invalid());
            }
        }
        if !relation.equivalent(mapping.raw, mapping.result, meter)? {
            return Err(invalid());
        }
    }
    let mut compact = Vec::new();
    compact
        .try_reserve(rewritten.arena.len())
        .map_err(|_| memory())?;
    compact.resize(rewritten.arena.len(), None);
    let mut previous = None;
    for (id, (&source, output)) in rewritten
        .output_sources
        .iter()
        .zip(&rewritten.originals.nodes)
        .enumerate()
    {
        meter.take(1)?;
        if previous.is_some_and(|previous| source <= previous) {
            return Err(invalid());
        }
        previous = Some(source);
        let node = relation.node(source)?;
        if node.kind != output.kind
            || node.sort != output.sort
            || !same_constant(&node.constant, &output.constant)
            || node.args.len() != output.args.len()
        {
            return Err(invalid());
        }
        for (&arg, &target) in node.args.iter().zip(&output.args) {
            meter.take(1)?;
            if compact.get(index(arg)?).copied().flatten() != Some(target) {
                return Err(invalid());
            }
        }
        *compact.get_mut(index(source)?).ok_or_else(invalid)? =
            Some(u32::try_from(id).map_err(|_| memory())?);
    }
    for (source, output) in original.roots.iter().zip(&rewritten.originals.roots) {
        meter.take(1)?;
        let mapped = rewritten
            .mapped
            .get(index(source.node)?)
            .ok_or_else(invalid)?;
        if source.position != output.position
            || compact.get(index(mapped.result)?).copied().flatten() != Some(output.node)
        {
            return Err(invalid());
        }
    }
    for record in &original.nodes {
        meter.take(1)?;
        if let K::Variable(symbol) = record.kind {
            let id = relation
                .find(K::Variable(symbol), record.sort, &[], meter)?
                .ok_or_else(invalid)?;
            if compact.get(index(id)?).copied().flatten().is_none() {
                return Err(invalid());
            }
        }
    }
    Ok(())
}

pub(crate) fn check<'a>(
    original: &'a Originals,
    proposal: Rewritten,
    control: &CheckControl,
    remaining_work: &mut usize,
    bits: usize,
) -> Result<CheckedRewrite<'a>, RewriteError> {
    let mut meter = Meter {
        control,
        remaining: remaining_work,
        bits,
    };
    verify(original, &proposal, &mut meter)?;
    control.poll().map_err(RewriteError::Stopped)?;
    Ok(CheckedRewrite {
        original,
        originals: proposal.originals,
    })
}

#[cfg(test)]
mod tests;
