use std::collections::HashMap;

use super::Originals;
use crate::certify::real_eval::{RealNode, RealNodeKind as K, RealSort};
use crate::check_control::{CheckControl, ResourceKind, StopReason};
use crate::elaboration::real_syntax::int_lowering::Failure;

#[derive(Clone, Copy, Eq, PartialEq)]
enum Shape {
    ClosedInteger,
    FiniteTree,
    Other,
}

enum Entry {
    Pending,
    Complete(Shape),
}

enum Task {
    Visit(u32),
    Arithmetic { node: u32, operand: usize },
    Selected { node: u32, branch: u32 },
    Positive { node: u32 },
    Negative { node: u32 },
}

fn memory() -> Failure {
    Failure::Stopped(StopReason::ResourceExhausted(ResourceKind::Memory))
}

fn invalid() -> Failure {
    Failure::Defect("finite integer conditional detector".into())
}

fn offset(id: u32) -> Result<usize, Failure> {
    usize::try_from(id).map_err(|_| invalid())
}

struct Detector<'a> {
    original: &'a Originals,
    control: &'a CheckControl,
    entries: Option<HashMap<u32, Entry>>,
    tasks: Vec<Task>,
}

impl Detector<'_> {
    fn node(&self, id: u32) -> Result<&RealNode, Failure> {
        self.original.nodes.get(offset(id)?).ok_or_else(invalid)
    }

    fn child(&self, parent: u32, child: u32) -> Result<u32, Failure> {
        if child >= parent {
            return Err(invalid());
        }
        self.node(child)?;
        Ok(child)
    }

    fn complete(&mut self, id: u32, shape: Shape) -> Result<(), Failure> {
        let entry = self
            .entries
            .as_mut()
            .and_then(|entries| entries.get_mut(&id))
            .ok_or_else(invalid)?;
        *entry = Entry::Complete(shape);
        Ok(())
    }

    fn shape(&self, id: u32) -> Result<Shape, Failure> {
        self.ready(id)?.ok_or_else(invalid)
    }

    fn terminal(&self, id: u32) -> Result<Option<Shape>, Failure> {
        let node = self.node(id)?;
        Ok(match node.kind {
            K::IntNumeral if node.sort == RealSort::Int && node.args.is_empty() => Some(
                if node
                    .constant
                    .as_ref()
                    .is_some_and(|value| value.denominator() == &1)
                {
                    Shape::ClosedInteger
                } else {
                    Shape::Other
                },
            ),
            K::Add | K::Sub | K::Mul | K::UnaryMinus
                if node.sort == RealSort::Int && !node.args.is_empty() =>
            {
                None
            }
            K::Itte if node.sort == RealSort::Int && node.args.len() == 3 => None,
            _ => Some(Shape::Other),
        })
    }

    fn resolved(&self, id: u32) -> Result<Option<Shape>, Failure> {
        if let Some(shape) = self.terminal(id)? {
            return Ok(Some(shape));
        }
        Ok(
            match self.entries.as_ref().and_then(|entries| entries.get(&id)) {
                Some(Entry::Complete(shape)) => Some(*shape),
                _ => None,
            },
        )
    }

    fn ready(&self, id: u32) -> Result<Option<Shape>, Failure> {
        if let Some(shape) = self.resolved(id)? {
            return Ok(Some(shape));
        }
        let node = self.node(id)?;
        if node.kind != K::Itte || node.sort != RealSort::Int || node.args.len() != 3 {
            return Ok(None);
        }
        let &[condition, positive, negative] = node.args.as_ref() else {
            return Err(invalid());
        };
        let condition = self.child(id, condition)?;
        if self.node(condition)?.sort != RealSort::Boolean {
            return Err(invalid());
        }
        let positive = self.child(id, positive)?;
        let negative = self.child(id, negative)?;
        let selected = match self.node(condition)?.kind {
            K::BoolLiteral(true) => Some(positive),
            K::BoolLiteral(false) => Some(negative),
            _ if positive == negative => Some(positive),
            _ => None,
        };
        if let Some(branch) = selected {
            return self.resolved(branch);
        }
        let positive = self.resolved(positive)?;
        if positive == Some(Shape::Other) {
            return Ok(Some(Shape::Other));
        }
        let negative = self.resolved(negative)?;
        if negative == Some(Shape::Other) {
            return Ok(Some(Shape::Other));
        }
        Ok(if positive.is_some() && negative.is_some() {
            Some(Shape::FiniteTree)
        } else {
            None
        })
    }

    fn push(&mut self, task: Task) -> Result<(), Failure> {
        self.control.poll().map_err(Failure::Stopped)?;
        self.tasks.try_reserve(1).map_err(|_| memory())?;
        self.tasks.push(task);
        Ok(())
    }

    fn classify(&mut self, root: u32) -> Result<Shape, Failure> {
        self.control.poll().map_err(Failure::Stopped)?;
        if let Some(shape) = self.ready(root)? {
            return Ok(shape);
        }
        self.push(Task::Visit(root))?;
        while let Some(task) = self.tasks.pop() {
            self.control.poll().map_err(Failure::Stopped)?;
            match task {
                Task::Visit(id) => {
                    if self.ready(id)?.is_some() {
                        continue;
                    }
                    if let Some(entry) = self.entries.as_ref().and_then(|entries| entries.get(&id))
                    {
                        if matches!(entry, Entry::Pending) {
                            return Err(invalid());
                        }
                        continue;
                    }
                    let entries = self.entries.get_or_insert_with(HashMap::new);
                    entries.try_reserve(1).map_err(|_| memory())?;
                    entries.insert(id, Entry::Pending);
                    let node = self.node(id)?;
                    match node.kind {
                        K::Add | K::Sub | K::Mul | K::UnaryMinus
                            if node.sort == RealSort::Int && !node.args.is_empty() =>
                        {
                            if (node.kind == K::UnaryMinus && node.args.len() != 1)
                                || (matches!(node.kind, K::Sub | K::Mul) && node.args.len() < 2)
                            {
                                return Err(invalid());
                            }
                            let first = self.child(id, *node.args.first().ok_or_else(invalid)?)?;
                            self.push(Task::Arithmetic {
                                node: id,
                                operand: 0,
                            })?;
                            self.push(Task::Visit(first))?;
                        }
                        K::Itte if node.sort == RealSort::Int && node.args.len() == 3 => {
                            let &[condition, positive, negative] = node.args.as_ref() else {
                                return Err(invalid());
                            };
                            let condition = self.child(id, condition)?;
                            if self.node(condition)?.sort != RealSort::Boolean {
                                return Err(invalid());
                            }
                            let positive = self.child(id, positive)?;
                            let negative = self.child(id, negative)?;
                            let selected = match self.node(condition)?.kind {
                                K::BoolLiteral(true) => Some(positive),
                                K::BoolLiteral(false) => Some(negative),
                                _ if positive == negative => Some(positive),
                                _ => None,
                            };
                            if let Some(branch) = selected {
                                self.push(Task::Selected { node: id, branch })?;
                                self.push(Task::Visit(branch))?;
                            } else {
                                self.push(Task::Positive { node: id })?;
                                self.push(Task::Visit(positive))?;
                            }
                        }
                        _ => self.complete(id, Shape::Other)?,
                    }
                }
                Task::Arithmetic { node, operand } => {
                    let input = self.node(node)?;
                    let child = self.child(node, *input.args.get(operand).ok_or_else(invalid)?)?;
                    if self.shape(child)? != Shape::ClosedInteger {
                        self.complete(node, Shape::Other)?;
                    } else {
                        let next = operand.checked_add(1).ok_or_else(invalid)?;
                        if let Some(&child) = input.args.get(next) {
                            let child = self.child(node, child)?;
                            self.push(Task::Arithmetic {
                                node,
                                operand: next,
                            })?;
                            self.push(Task::Visit(child))?;
                        } else {
                            self.complete(node, Shape::ClosedInteger)?;
                        }
                    }
                }
                Task::Selected { node, branch } => self.complete(node, self.shape(branch)?)?,
                Task::Positive { node } => {
                    let input = self.node(node)?;
                    let &[_, positive, negative] = input.args.as_ref() else {
                        return Err(invalid());
                    };
                    if self.shape(positive)? == Shape::Other {
                        self.complete(node, Shape::Other)?;
                    } else {
                        self.push(Task::Negative { node })?;
                        self.push(Task::Visit(negative))?;
                    }
                }
                Task::Negative { node } => {
                    let &[_, _, negative] = self.node(node)?.args.as_ref() else {
                        return Err(invalid());
                    };
                    let shape = if self.shape(negative)? == Shape::Other {
                        Shape::Other
                    } else {
                        Shape::FiniteTree
                    };
                    self.complete(node, shape)?;
                }
            }
        }
        self.shape(root)
    }

    fn eligible(&mut self, candidates: &[u32]) -> Result<bool, Failure> {
        for &candidate in candidates {
            self.control.poll().map_err(Failure::Stopped)?;
            let equality = self.node(candidate)?;
            if equality.kind != K::Equal
                || equality.sort != RealSort::Boolean
                || equality.args.len() < 2
            {
                return Err(invalid());
            }
            if !self.equality_hint(&equality.args)? {
                continue;
            }
            let first = self.child(candidate, *equality.args.first().ok_or_else(invalid)?)?;
            if self.node(first)?.sort != RealSort::Int || self.classify(first)? == Shape::Other {
                continue;
            }
            let first_tree = self.node(first)?.kind == K::Itte;
            let arity = self.node(candidate)?.args.len();
            for position in 1..arity {
                self.control.poll().map_err(Failure::Stopped)?;
                let other = self.child(
                    candidate,
                    *self
                        .node(candidate)?
                        .args
                        .get(position)
                        .ok_or_else(invalid)?,
                )?;
                if self.node(other)?.sort != RealSort::Int {
                    return Err(invalid());
                }
                if !first_tree && self.node(other)?.kind != K::Itte {
                    continue;
                }
                if self.classify(other)? != Shape::Other {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    fn equality_hint(&self, args: &[u32]) -> Result<bool, Failure> {
        self.control.poll().map_err(Failure::Stopped)?;
        let Some((&first, rest)) = args.split_first() else {
            return Ok(false);
        };
        if rest.is_empty()
            || self.node(first)?.sort != RealSort::Int
            || self.ready(first)? == Some(Shape::Other)
        {
            return Ok(false);
        }
        let first_tree = self.node(first)?.kind == K::Itte;
        for &other in rest {
            self.control.poll().map_err(Failure::Stopped)?;
            let node = self.node(other)?;
            if node.sort != RealSort::Int {
                return Err(invalid());
            }
            if !first_tree && node.kind != K::Itte {
                continue;
            }
            if self.ready(other)? != Some(Shape::Other) {
                return Ok(true);
            }
        }
        Ok(false)
    }
}

/// Check-local state, collected only for an owned positive source hint.
/// The common original producer remains uninstrumented.
pub(super) fn candidates(
    original: &Originals,
    control: &CheckControl,
) -> Result<Vec<u32>, Failure> {
    let mut candidates = Vec::new();
    let mut has_int_ite = false;
    for (index, node) in original.nodes.iter().enumerate() {
        control.poll().map_err(Failure::Stopped)?;
        has_int_ite |= node.kind == K::Itte && node.sort == RealSort::Int;
        if has_int_ite
            && node.kind == K::Equal
            && may_rewrite_equality(original, &node.args, control)?
        {
            let id = u32::try_from(index).map_err(|_| invalid())?;
            candidates.try_reserve(1).map_err(|_| invalid())?;
            candidates.push(id);
        }
    }
    Ok(candidates)
}

pub(in super::super) fn may_rewrite_equality(
    original: &Originals,
    args: &[u32],
    control: &CheckControl,
) -> Result<bool, Failure> {
    Detector {
        original,
        control,
        entries: None,
        tasks: Vec::new(),
    }
    .equality_hint(args)
}

pub(super) fn eligible(
    original: &Originals,
    candidates: &[u32],
    control: &CheckControl,
) -> Result<bool, Failure> {
    Detector {
        original,
        control,
        entries: None,
        tasks: Vec::new(),
    }
    .eligible(candidates)
}

#[cfg(test)]
mod tests;
