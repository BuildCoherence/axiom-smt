//! A switch arm can be ignored in a comparison with k when, assuming
//! its guard, neither branch can give k. Off the guard the else branch
//! is taken anyway. Only previously proved guard equalities are usable.
use super::{number, same_constant, HashMap, RealNode, K, S};

#[derive(Default)]
pub(crate) struct Cases {
    guards: HashMap<u32, (u32, u32)>,
    outcomes: HashMap<u32, Option<Vec<u32>>>,
}

impl Cases {
    /// The caller must establish that guard is equivalent to equality.
    pub(crate) fn record(
        &mut self,
        arena: &[RealNode],
        tree: u32,
        guard: u32,
        equality: u32,
    ) -> Option<()> {
        // Different selector tests can reduce to the same Boolean node.
        // Keep the comparison used by this particular conditional.
        let branch = arena.get(tree as usize)?;
        if branch.kind != K::Itte || branch.sort != S::Int || branch.args.first() != Some(&guard) {
            return None;
        }
        let node = arena.get(equality as usize)?;
        let (K::Equal, &[a, b]) = (node.kind, node.args.as_ref()) else {
            return None;
        };
        let (selector, label) = if number(arena.get(a as usize)?).is_some() {
            (b, a)
        } else {
            number(arena.get(b as usize)?)?;
            (a, b)
        };
        let input = arena.get(selector as usize)?;
        if input.sort != S::Int || input.kind != K::Itte {
            return None;
        }
        self.guards.try_reserve(1).ok()?;
        self.guards.entry(tree).or_insert((selector, label));
        Some(())
    }

    /// With selector fixed to label, collect both arms' possible numeral
    /// results. Follow a single path only through tests of this selector.
    /// Unrecognized leaves and expensive subtrees keep the comparison.
    fn under_guard(&self, arena: &[RealNode], root: u32, work: &mut usize) -> Option<Vec<u32>> {
        let node = arena.get(root as usize)?;
        let (K::Itte, S::Int, &[_, yes, no]) = (node.kind, node.sort, node.args.as_ref()) else {
            return None;
        };
        let &(selector, label) = self.guards.get(&root)?;
        let mut stack = vec![yes, no];
        let mut values = Vec::new();
        while let Some(id) = stack.pop() {
            *work += 1;
            if *work > 512 || values.len() == 8 {
                return None;
            }
            if id == selector {
                values.push(label);
                continue;
            }
            let node = arena.get(id as usize)?;
            if number(node).is_some() {
                values.push(id);
                continue;
            }
            let (K::Itte, S::Int, &[_, t, e]) = (node.kind, node.sort, node.args.as_ref()) else {
                return None;
            };
            if let Some(&(input, other)) = self.guards.get(&id) {
                if input == selector {
                    let equal = same_constant(
                        &arena.get(label as usize)?.constant,
                        &arena.get(other as usize)?.constant,
                    );
                    stack.push(if equal { t } else { e });
                    continue;
                }
            }
            stack.extend([t, e]);
        }
        Some(values)
    }

    pub(crate) fn suffix<E>(
        &mut self,
        arena: &[RealNode],
        mut tree: u32,
        value: u32,
        mut charge: impl FnMut(usize) -> Result<(), E>,
    ) -> Result<u32, E> {
        let Some(target) = arena.get(value as usize) else {
            return Ok(tree);
        };
        if number(target).is_none() || self.guards.is_empty() {
            return Ok(tree);
        }
        loop {
            charge(1)?;
            let Some(node) = arena.get(tree as usize) else {
                break;
            };
            let (K::Itte, S::Int, &[_, _, next]) = (node.kind, node.sort, node.args.as_ref())
            else {
                break;
            };
            if !self.outcomes.contains_key(&tree) {
                let mut work = 0;
                let outcomes = self.under_guard(arena, tree, &mut work);
                charge(work)?;
                if self.outcomes.try_reserve(1).is_err() {
                    break;
                }
                self.outcomes.insert(tree, outcomes);
            }
            let Some(Some(values)) = self.outcomes.get(&tree) else {
                break;
            };
            if values
                .iter()
                .any(|&id| same_constant(&arena[id as usize].constant, &target.constant))
            {
                break;
            }
            tree = next;
        }
        Ok(tree)
    }
}
