//! Combine two complementary asserted slices into a word definition.
//! Leave both premises in place. The checker rediscovers them from the source.

use super::*;

#[derive(Default)]
pub(super) struct Slices {
    pub(super) parts: Vec<(usize, [IrId; 2])>,
    pub(super) premises: FxHashSet<u32>,
}

pub(super) fn find(
    source: &BvProblem,
    positions: &FxHashMap<IrId, usize>,
    work: &mut Work<'_>,
) -> Result<Slices, Error> {
    let mut selected = FxHashSet::default();
    let mut pending = FxHashMap::default();
    let mut result = Slices::default();
    for root in source.roots() {
        work.charge(1)?;
        let node = &source.nodes()[*positions.get(&root.node).ok_or(Error::Invalid)?];
        let (IrKind::Ground(Operator::Equal), [left, right]) = (node.kind, node.arguments.as_ref())
        else {
            continue;
        };
        for (part, rhs) in [(left, right), (right, left)] {
            let extract = &source.nodes()[*positions.get(part).ok_or(Error::Invalid)?];
            let (IrKind::BitVector(BvKind::Extract(h, l)), [id]) =
                (extract.kind, extract.arguments.as_ref())
            else {
                continue;
            };
            let index = *positions.get(id).ok_or(Error::Invalid)?;
            let word = &source.nodes()[index];
            if selected.contains(id)
                || !matches!(word.kind, IrKind::Ground(Operator::Apply(_)))
                || !word.arguments.is_empty()
            {
                continue;
            }
            let width = word.width.ok_or(Error::Invalid)?.get();
            let high = h == width - 1;
            let split = if high {
                l
            } else if l == 0 {
                h + 1
            } else {
                continue;
            };
            if split == 0 || split >= width {
                continue;
            }
            let Some(&(other, premise)) = pending.get(&(*id, split, !high)) else {
                pending.try_reserve(1).map_err(|_| Error::Allocation)?;
                pending.insert((*id, split, high), (*rhs, root.ordinal));
                continue;
            };
            let args = if high { [*rhs, other] } else { [other, *rhs] };
            reserve(&mut result.parts, 1)?;
            selected.try_reserve(1).map_err(|_| Error::Allocation)?;
            result
                .premises
                .try_reserve(2)
                .map_err(|_| Error::Allocation)?;
            result.parts.push((index, args));
            selected.insert(*id);
            result.premises.extend([premise, root.ordinal]);
        }
    }
    Ok(result)
}
