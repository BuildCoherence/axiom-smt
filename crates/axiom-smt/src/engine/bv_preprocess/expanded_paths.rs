use super::*;
use crate::engine::ir::{BvRootOccurrence, IrKind};
use crate::term::Operator;

pub(in crate::engine::bv_preprocess) fn normalize_expanded(
    original: &BvProblem,
    control: &CheckControl,
    limit: usize,
) -> Result<
    (
        Vec<BvRootOccurrence>,
        Vec<crate::certify::bv_roots::Step<IrId>>,
    ),
    crate::certify::bv_roots::Error,
> {
    use crate::certify::bv_roots::{Action, Error, Root, Rule, Step};

    let mut spent = 0usize;
    let mut visit = || {
        control.poll().map_err(Error::Stopped)?;
        if spent >= limit {
            return Err(Error::WorkLimit { limit });
        }
        spent += 1;
        Ok(())
    };
    let nodes = original.nodes();
    let mut index = FxHashMap::default();
    for (position, node) in nodes.iter().enumerate() {
        visit()?;
        if index.insert(node.id, position).is_some() {
            return Err(Error::InvalidOriginal);
        }
    }
    for (position, node) in nodes.iter().enumerate() {
        visit()?;
        match node.kind {
            IrKind::Ground(Operator::And)
                if node.sort != original.bool_sort()
                    || node.width.is_some()
                    || node.arguments.len() < 2
                    || node.constant.is_some() =>
            {
                return Err(Error::InvalidBoolean);
            }
            IrKind::Ground(Operator::BoolConst(_))
                if node.sort != original.bool_sort()
                    || node.width.is_some()
                    || !node.arguments.is_empty()
                    || node.constant.is_some() =>
            {
                return Err(Error::InvalidBoolean);
            }
            _ => {}
        }
        for argument in &node.arguments {
            visit()?;
            let child = *index.get(argument).ok_or(Error::InvalidOriginal)?;
            if child >= position {
                return Err(Error::InvalidOriginal);
            }
            if node.kind == IrKind::Ground(Operator::And) {
                let child = nodes.get(child).ok_or(Error::InvalidOriginal)?;
                if child.sort != original.bool_sort() || child.width.is_some() {
                    return Err(Error::InvalidBoolean);
                }
            }
        }
    }
    let mut ordinals = FxHashSet::default();
    let mut roots = Vec::new();
    let mut records = Vec::new();
    let mut frames = Vec::new();
    let mut path = Vec::new();
    for source in original.roots() {
        visit()?;
        if !ordinals.insert(source.ordinal) {
            return Err(Error::InvalidOriginal);
        }
        let position = *index.get(&source.node).ok_or(Error::InvalidOriginal)?;
        let source_node = nodes.get(position).ok_or(Error::InvalidOriginal)?;
        if source_node.sort != original.bool_sort() || source_node.width.is_some() {
            return Err(Error::InvalidBoolean);
        }
        frames.push((position, 0usize));
        while let Some(&(position, next)) = frames.last() {
            visit()?;
            let node = nodes.get(position).ok_or(Error::InvalidOriginal)?;
            if node.kind == IrKind::Ground(Operator::And) && next < node.arguments.len() {
                visit()?;
                let child = node.arguments.get(next).ok_or(Error::InvalidOriginal)?;
                let child = *index.get(child).ok_or(Error::InvalidOriginal)?;
                frames.last_mut().ok_or(Error::InvalidOriginal)?.1 =
                    next.checked_add(1).ok_or(Error::InvalidOriginal)?;
                path.push(u32::try_from(next).map_err(|_| Error::InvalidOriginal)?);
                frames.push((child, 0));
                continue;
            }
            if node.kind != IrKind::Ground(Operator::And) {
                let action = if node.kind == IrKind::Ground(Operator::BoolConst(true)) {
                    Action::DropTrue
                } else {
                    Action::Keep
                };
                let mut record_path = Vec::new();
                for &component in &path {
                    visit()?;
                    record_path.push(component);
                }
                visit()?;
                records.push(Step {
                    original: Root {
                        ordinal: source.ordinal,
                        node: source.node,
                    },
                    path: record_path.into(),
                    leaf: node.id,
                    rule: if path.is_empty() {
                        Rule::OriginalRoot
                    } else {
                        Rule::ConjunctElimination
                    },
                    action,
                });
                if action == Action::Keep {
                    visit()?;
                    roots.push(BvRootOccurrence {
                        ordinal: u32::try_from(roots.len()).map_err(|_| Error::InvalidTarget)?,
                        node: node.id,
                    });
                }
            }
            frames.pop();
            if !frames.is_empty() {
                path.pop().ok_or(Error::InvalidOriginal)?;
            }
        }
        if !path.is_empty() {
            return Err(Error::InvalidOriginal);
        }
    }
    visit()?;
    Ok((roots, records))
}
