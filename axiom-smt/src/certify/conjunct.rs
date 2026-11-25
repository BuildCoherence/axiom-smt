pub(super) struct Hop<N> {
    pub(super) is_and: bool,
    pub(super) arity: usize,
    pub(super) child: Option<N>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum PathError<L, C> {
    Empty,
    Lookup(L),
    Control(C),
    NotConjunction,
    MissingChild,
    WrongTarget,
}

#[inline(always)]
pub(super) fn check<N: Copy + Eq, L, C>(
    root: N,
    path: &[u32],
    expected: N,
    mut hop: impl FnMut(N, u32) -> Result<Hop<N>, L>,
    mut tick: impl FnMut() -> Result<(), C>,
) -> Result<(), PathError<L, C>> {
    if path.is_empty() {
        return Err(PathError::Empty);
    }
    let mut selected = root;
    for &index in path {
        tick().map_err(PathError::Control)?;
        let next = hop(selected, index).map_err(PathError::Lookup)?;
        if !next.is_and || next.arity < 2 {
            return Err(PathError::NotConjunction);
        }
        if usize::try_from(index).map_or(true, |index| index >= next.arity) {
            return Err(PathError::MissingChild);
        }
        selected = next.child.ok_or(PathError::MissingChild)?;
    }
    if selected != expected {
        return Err(PathError::WrongTarget);
    }
    tick().map_err(PathError::Control)
}

#[derive(Clone)]
pub(crate) struct Path(Storage);

#[derive(Clone)]
enum Storage {
    Direct(Vec<u32>),
    Shared(std::sync::Arc<[Prefix]>, Option<usize>),
}

#[derive(Clone, Copy)]
struct Prefix {
    parent: Option<usize>,
    child: u32,
    depth: usize,
}

#[derive(Default)]
pub(crate) struct PathBuilder(Vec<Prefix>);

pub(crate) struct Paths(std::sync::Arc<[Prefix]>);

impl PathBuilder {
    pub(crate) fn push(&mut self, parent: Option<usize>, child: u32) -> usize {
        let depth = parent.map_or(1, |parent| self.0[parent].depth + 1);
        let index = self.0.len();
        self.0.push(Prefix {
            parent,
            child,
            depth,
        });
        index
    }

    pub(crate) fn finish(self) -> Paths {
        Paths(self.0.into())
    }
}

impl Paths {
    pub(crate) fn path(&self, tail: Option<usize>) -> Path {
        Path(Storage::Shared(self.0.clone(), tail))
    }
}

impl Path {
    pub(super) fn valid(&self) -> bool {
        match &self.0 {
            Storage::Direct(_) => true,
            Storage::Shared(prefixes, tail) => tail.is_none_or(|tail| tail < prefixes.len()),
        }
    }

    pub(crate) fn len(&self) -> usize {
        match &self.0 {
            Storage::Direct(path) => path.len(),
            Storage::Shared(prefixes, tail) => tail.map_or(0, |tail| prefixes[tail].depth),
        }
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub(super) fn direct(&self) -> Option<&[u32]> {
        match &self.0 {
            Storage::Direct(path) => Some(path),
            Storage::Shared(..) => None,
        }
    }

    #[cfg(test)]
    pub(crate) fn storage(&self) -> (usize, usize) {
        match &self.0 {
            Storage::Direct(path) => (
                path.as_ptr() as usize,
                path.capacity() * std::mem::size_of::<u32>(),
            ),
            Storage::Shared(prefixes, _) => (
                std::sync::Arc::as_ptr(prefixes) as *const Prefix as usize,
                std::mem::size_of_val(prefixes.as_ref()),
            ),
        }
    }

    pub(crate) fn to_vec(&self) -> Vec<u32> {
        match &self.0 {
            Storage::Direct(path) => path.clone(),
            Storage::Shared(prefixes, tail) => {
                let mut result = Vec::with_capacity(self.len());
                let mut next = *tail;
                while let Some(index) = next {
                    result.push(prefixes[index].child);
                    next = prefixes[index].parent;
                }
                result.reverse();
                result
            }
        }
    }
}

impl From<Vec<u32>> for Path {
    fn from(path: Vec<u32>) -> Self {
        Self(Storage::Direct(path))
    }
}

impl PartialEq for Path {
    fn eq(&self, other: &Self) -> bool {
        if let (Storage::Shared(left, a), Storage::Shared(right, b)) = (&self.0, &other.0) {
            if std::sync::Arc::ptr_eq(left, right) && a == b {
                return true;
            }
        }
        self.len() == other.len() && self.to_vec() == other.to_vec()
    }
}

impl Eq for Path {}

impl PartialEq<Vec<u32>> for Path {
    fn eq(&self, other: &Vec<u32>) -> bool {
        self.to_vec() == *other
    }
}

impl std::fmt::Debug for Path {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Debug::fmt(&self.to_vec(), formatter)
    }
}

pub(super) struct Shared<N> {
    roots: std::collections::HashMap<N, usize>,
    nodes: Vec<N>,
    // Exact parent/ordinal identities share edges checked by the source walk or resolver.
    children: std::collections::HashMap<(usize, u32), usize>,
    prefixes: std::collections::HashMap<(usize, usize, usize), usize>,
}

impl<N: Copy + Eq + std::hash::Hash> Shared<N> {
    pub(super) fn new() -> Self {
        Self {
            roots: Default::default(),
            nodes: Vec::new(),
            children: Default::default(),
            prefixes: Default::default(),
        }
    }

    pub(super) fn root(&mut self, root: N) -> usize {
        *self.roots.entry(root).or_insert_with(|| {
            let index = self.nodes.len();
            self.nodes.push(root);
            index
        })
    }

    pub(super) fn child(&mut self, parent: usize, child: u32, node: N) -> usize {
        *self.children.entry((parent, child)).or_insert_with(|| {
            let index = self.nodes.len();
            self.nodes.push(node);
            index
        })
    }

    pub(super) fn resolve<L, C>(
        &mut self,
        root: N,
        path: &Path,
        expected: N,
        mut hop: impl FnMut(N, u32) -> Result<Hop<N>, L>,
        mut tick: impl FnMut() -> Result<(), C>,
    ) -> Result<usize, PathError<L, C>> {
        let Storage::Shared(prefixes, tail) = &path.0 else {
            unreachable!("shared path resolution requires a shared arena");
        };
        let root = self.root(root);
        let arena = std::sync::Arc::as_ptr(prefixes) as *const Prefix as usize;
        let mut missing = Vec::new();
        let mut next = *tail;
        while let Some(index) = next {
            tick().map_err(PathError::Control)?;
            if self.prefixes.contains_key(&(root, arena, index)) {
                break;
            }
            missing.push(index);
            next = prefixes[index].parent;
        }
        while let Some(index) = missing.pop() {
            tick().map_err(PathError::Control)?;
            let prefix = prefixes[index];
            let parent = prefix
                .parent
                .map_or(root, |parent| self.prefixes[&(root, arena, parent)]);
            let selected = if let Some(&selected) = self.children.get(&(parent, prefix.child)) {
                selected
            } else {
                let next = hop(self.nodes[parent], prefix.child).map_err(PathError::Lookup)?;
                if !next.is_and || next.arity < 2 {
                    return Err(PathError::NotConjunction);
                }
                if usize::try_from(prefix.child).map_or(true, |child| child >= next.arity) {
                    return Err(PathError::MissingChild);
                }
                let node = next.child.ok_or(PathError::MissingChild)?;
                self.child(parent, prefix.child, node)
            };
            self.prefixes.insert((root, arena, index), selected);
        }
        let selected = tail.map_or(root, |tail| self.prefixes[&(root, arena, tail)]);
        if self.nodes[selected] != expected {
            return Err(PathError::WrongTarget);
        }
        tick().map_err(PathError::Control)?;
        Ok(selected)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::convert::Infallible;

    fn no_stop() -> Result<(), Infallible> {
        Ok(())
    }

    fn hop(node: u32, index: u32) -> Result<Hop<u32>, &'static str> {
        let children: &[u32] = match node {
            0 => &[1, 2],
            2 => &[3, 4],
            1 | 3 | 4 => &[],
            _ => return Err("unknown node"),
        };
        Ok(Hop {
            is_and: !children.is_empty(),
            arity: children.len(),
            child: usize::try_from(index)
                .ok()
                .and_then(|index| children.get(index).copied()),
        })
    }

    #[test]
    fn paths_require_conjunction_shape_and_the_selected_leaf() {
        assert_eq!(check(0, &[1, 0], 3, hop, no_stop), Ok(()));
        assert_eq!(check(0, &[], 0, hop, no_stop), Err(PathError::Empty));
        assert_eq!(
            check(0, &[1, 0], 4, hop, no_stop),
            Err(PathError::WrongTarget)
        );
        assert_eq!(
            check(0, &[0, 0], 1, hop, no_stop),
            Err(PathError::NotConjunction)
        );
        for (is_and, arity, index, child, expected) in [
            (false, 2, 0, Some(1), PathError::NotConjunction),
            (true, 1, 0, Some(1), PathError::NotConjunction),
            (true, 2, 2, Some(1), PathError::MissingChild),
            (true, 2, 0, None, PathError::MissingChild),
        ] {
            let lookup = |_, _| {
                Ok::<_, Infallible>(Hop {
                    is_and,
                    arity,
                    child,
                })
            };
            assert_eq!(check(0, &[index], 1, lookup, no_stop), Err(expected));
        }
    }

    #[test]
    fn lookup_failures_retain_their_error() {
        assert_eq!(
            check(5, &[0], 1, hop, no_stop),
            Err(PathError::Lookup("unknown node"))
        );
    }

    #[test]
    fn control_interrupts_before_the_next_lookup() {
        let mut polls = 0;
        let mut lookups = 0;
        let result = check(
            0,
            &[1, 0],
            3,
            |node, index| {
                lookups += 1;
                hop(node, index)
            },
            || {
                polls += 1;
                if polls == 2 {
                    Err("stopped")
                } else {
                    Ok(())
                }
            },
        );
        assert_eq!(result, Err(PathError::Control("stopped")));
        assert_eq!(lookups, 1);
    }

    #[test]
    fn control_interrupts_final_acceptance() {
        let mut polls = 0;
        let result = check(0, &[0], 1, hop, || {
            polls += 1;
            if polls == 2 {
                Err("stopped")
            } else {
                Ok(())
            }
        });
        assert_eq!(result, Err(PathError::Control("stopped")));
    }
}
