//! Checked consequences of nonnegative sums equal to one. All equations,
//! signs and Boolean constraints come from the asserted roots.
use super::*;

struct Groups {
    leaves: Vec<Vec<usize>>,
    // One containing group suffices to bound any subset of its leaves.
    owner: Vec<Option<usize>>,
    forced: Vec<bool>,
}

impl Groups {
    fn propagate(&mut self, context: &RealArithmeticContext) -> Option<bool> {
        let mut zero = vec![false; self.owner.len()];
        for leaves in &self.leaves {
            context.control.poll().ok()?;
            let mut selected = leaves.iter().filter(|&&v| self.forced[v]);
            if let Some(&v) = selected.next() {
                if selected.next().is_some() {
                    return Some(false);
                }
                for &other in leaves {
                    if v != other {
                        zero[other] = true;
                    }
                }
            }
        }
        for leaves in &self.leaves {
            context.control.poll().ok()?;
            let mut remaining = leaves.iter().filter(|&&v| !zero[v]);
            let Some(&v) = remaining.next() else {
                return Some(false);
            };
            if remaining.next().is_none() {
                self.forced[v] = true;
            }
        }
        Some(true)
    }

    // Return false only for an impossible sign. Collect leaves that must
    // reach one if the requested sign holds.
    fn possible(&self, atom: Canonical, positive: bool, required: &mut Vec<usize>) -> bool {
        let one = exact(&one());
        let Some(&(first, _)) = atom.terms.first() else {
            return true;
        };
        if atom.terms.iter().any(|(_, c)| c != &one) {
            return true;
        }
        let group = self.owner[first as usize];
        let bounded = group.is_some()
            && atom
                .terms
                .iter()
                .all(|&(v, _)| self.owner[v as usize] == group);
        let relation = if positive {
            atom.relation
        } else {
            atom.relation.complement()
        };
        match relation {
            RealRelation::GreaterEqual | RealRelation::Greater if bounded => {
                if atom.value > one || (atom.value == one && relation == RealRelation::Greater) {
                    return false;
                }
                if atom.terms.len() == 1 && atom.value == one {
                    required.push(first as usize);
                }
            }
            RealRelation::LessEqual | RealRelation::Less => {
                let mut lower = exact(&zero());
                for &(v, _) in &atom.terms {
                    if self.forced[v as usize] {
                        lower = lower.add(&one);
                    }
                }
                return lower < atom.value
                    || (lower == atom.value && relation == RealRelation::LessEqual);
            }
            _ => (),
        }
        true
    }
}

impl RealArithmeticContext {
    fn possible_sum_goal(
        &self,
        groups: &Groups,
        node: u32,
        sign: bool,
        depth: usize,
        work: &mut usize,
    ) -> Option<Option<Vec<usize>>> {
        self.control.poll().ok()?;
        *work = work.checked_sub(1)?;
        let depth = depth.checked_sub(1)?;
        let term = &self.nodes[node as usize];
        match (term.kind, &*term.args) {
            (RealNodeKind::Not, [child]) => {
                self.possible_sum_goal(groups, *child, !sign, depth, work)
            }
            (RealNodeKind::And | RealNodeKind::Or, [a, b]) => {
                let left = self.possible_sum_goal(groups, *a, sign, depth, work)?;
                let right = self.possible_sum_goal(groups, *b, sign, depth, work)?;
                if (term.kind == RealNodeKind::And) == sign {
                    Some(left.zip(right).map(|(mut l, r)| {
                        l.extend(r);
                        l
                    }))
                } else {
                    // A choice only forces the surviving alternative.
                    Some(match (left, right) {
                        (Some(_), Some(_)) => Some(Vec::new()),
                        (l, r) => l.or(r),
                    })
                }
            }
            _ => {
                let atom = self.source_canonical(RealSource::Original(node)).ok()?;
                *work = work.checked_sub(atom.terms.len())?;
                let mut required = Vec::new();
                Some(
                    groups
                        .possible(atom, sign, &mut required)
                        .then_some(required),
                )
            }
        }
    }

    pub(super) fn sum_conflict(&self) -> Option<BTreeSet<u32>> {
        let n = self.problem_variables as usize;
        if !(3..=500_000).contains(&n)
            || self.roots.assertions.len() <= n
            || self.integer_variables.len() != n
        {
            return None;
        }
        let one = one();
        let mut nonnegative = vec![false; n];
        let mut definitions = vec![None; n];
        let mut totals = Vec::new();
        let mut goals = Vec::new();
        let mut work = 16 * n;
        'roots: for root in &self.roots.assertions {
            self.control.poll().ok()?;
            work = work.checked_sub(1)?;
            let node = &self.nodes[root.node as usize];
            if let [a, b] = *node.args {
                for (left, right, bound) in [
                    (a, b, RealNodeKind::GreaterEqual),
                    (b, a, RealNodeKind::LessEqual),
                ] {
                    let (Some(lhs), Some(rhs)) =
                        (&self.forms[left as usize], &self.forms[right as usize])
                    else {
                        continue;
                    };
                    if !lhs.constant.is_zero() || lhs.terms.len() != 1 {
                        continue;
                    }
                    let (&v, coeff) = lhs.terms.first_key_value()?;
                    if coeff != &one {
                        continue;
                    }
                    let v = v as usize;
                    if node.kind == bound && rhs.terms.is_empty() && rhs.constant.is_zero() {
                        nonnegative[v] = true;
                        continue 'roots;
                    }
                    if node.kind != RealNodeKind::Equal {
                        continue;
                    }
                    if rhs.terms.is_empty() && rhs.constant == one {
                        totals.push(v);
                        continue 'roots;
                    }
                    if rhs.constant.is_zero()
                        && rhs.terms.len() == 2
                        && rhs.terms.values().all(|c| c == &one)
                    {
                        let mut keys = rhs.terms.keys();
                        definitions[v] = Some([*keys.next()? as usize, *keys.next()? as usize]);
                        continue 'roots;
                    }
                }
            }
            goals.push(root.node);
        }
        if totals.is_empty() || !nonnegative.iter().all(|&v| v) {
            return None;
        }
        let mut groups = Groups {
            leaves: Vec::new(),
            owner: vec![None; n],
            forced: vec![false; n],
        };
        for root in totals {
            let mut pending = vec![root];
            let mut leaves = Vec::new();
            while let Some(v) = pending.pop() {
                self.control.poll().ok()?;
                work = work.checked_sub(1)?;
                if let Some(pair) = definitions[v] {
                    pending.extend(pair);
                } else {
                    leaves.push(v);
                }
            }
            groups.leaves.push(leaves);
        }
        groups.leaves.sort_by_key(Vec::len);
        for (i, group) in groups.leaves.iter().enumerate() {
            for &v in group {
                groups.owner[v] = Some(i);
            }
        }
        for _ in 0..3 {
            let mut required = Vec::new();
            let mut possible = groups.propagate(self)?;
            for &goal in &goals {
                let Some(forced) = self.possible_sum_goal(&groups, goal, true, 96, &mut work)?
                else {
                    possible = false;
                    break;
                };
                required.extend(forced);
            }
            if !possible {
                return Some(self.roots.assertions.iter().map(|r| r.node).collect());
            }
            for v in required {
                groups.forced[v] = true;
            }
        }
        None
    }
}
