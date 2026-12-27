//! A conflict from asserted lists of possible values and pairwise exclusions.
//! Only original assertion roots can supply a premise.
use super::*;

struct Domain {
    root: u32,
    values: BTreeSet<ExactRational>,
}

impl RealArithmeticContext {
    fn domain(&self, root: u32) -> Option<(usize, Domain)> {
        let mut pending = vec![root];
        let mut values = BTreeSet::new();
        let mut variable = None;
        // Bound traversal even for a disjunction with shared subgraphs.
        for _ in 0..2048 {
            let Some(node) = pending.pop() else {
                return Some((variable?, Domain { root, values }));
            };
            self.control.poll().ok()?;
            let term = &self.nodes[node as usize];
            if term.kind == RealNodeKind::Or && term.args.len() == 2 {
                pending.extend_from_slice(&term.args);
                continue;
            }
            let atom = self.source_canonical(RealSource::Original(node)).ok()?;
            let [(index, coefficient)] = &*atom.terms else {
                return None;
            };
            if atom.relation != RealRelation::Equal || *coefficient != exact(&one()) {
                return None;
            }
            if variable
                .replace(*index as usize)
                .is_some_and(|old| old != *index as usize)
            {
                return None;
            }
            values.insert(atom.value);
        }
        None
    }

    fn exclusion(&self, root: u32) -> Option<(usize, usize)> {
        let term = &self.nodes[root as usize];
        let atom = match (term.kind, &*term.args) {
            (RealNodeKind::Not, [inner]) => self
                .source_canonical(RealSource::Original(*inner))
                .ok()?
                .complement(),
            (RealNodeKind::Distinct, _) => {
                self.source_canonical(RealSource::Original(root)).ok()?
            }
            _ => return None,
        };
        let [(a, x), (b, y)] = &*atom.terms else {
            return None;
        };
        (atom.relation == RealRelation::Distinct
            && atom.value.is_zero()
            && !x.is_zero()
            && *x == y.neg()
            && a != b)
            .then_some((*a as usize, *b as usize))
    }

    /// Select a clique, then recover a premise for every pair and every
    /// domain. The heuristic order has no authority to establish a conflict.
    fn hall_roots(&self) -> Option<BTreeSet<u32>> {
        let n = self.problem_variables as usize;
        if self.integer_variables.is_empty()
            || !(2..=512).contains(&n)
            || self.roots.assertions.len() <= n
            || self.roots.assertions.len() > 131072
        {
            return None;
        }
        let mut domains: Vec<Option<Domain>> = (0..n).map(|_| None).collect();
        let mut edges = vec![vec![None; n]; n];
        for root in &self.roots.assertions {
            self.control.poll().ok()?;
            if let Some((a, b)) = self.exclusion(root.node) {
                edges.get_mut(a)?.get_mut(b)?.replace(root.node);
                edges[b][a] = Some(root.node);
            } else {
                let (index, domain) = self.domain(root.node)?;
                *domains.get_mut(index)? = Some(domain);
            }
        }
        let mut starts: Vec<_> = (0..n).filter(|&vertex| domains[vertex].is_some()).collect();
        starts.sort_by_key(|&vertex| std::cmp::Reverse(edges[vertex].iter().flatten().count()));
        let mut work = 8_000_000usize;
        for &start in starts.iter().take(40) {
            let mut candidates = starts.clone();
            let mut clique = Vec::new();
            let mut union = BTreeSet::new();
            let mut next = start;
            loop {
                self.control.poll().ok()?;
                clique.push(next);
                union.extend(domains[next].as_ref()?.values.iter());
                if clique.len() > union.len() {
                    let mut roots = BTreeSet::new();
                    for (i, &a) in clique.iter().enumerate() {
                        self.control.poll().ok()?;
                        roots.insert(domains[a].as_ref()?.root);
                        for &b in &clique[..i] {
                            roots.insert(edges[a][b]?);
                        }
                    }
                    return Some(roots);
                }
                candidates.retain(|&v| edges[next][v].is_some());
                if clique.len() + candidates.len() <= union.len() {
                    break;
                }
                work = work.checked_sub(candidates.len() * candidates.len())?;
                next = *candidates.iter().max_by_key(|&&v| {
                    candidates
                        .iter()
                        .filter(|&&u| edges[v][u].is_some())
                        .count()
                })?;
            }
        }
        None
    }

    /// Each returned literal denotes one of the jointly impossible roots.
    /// Negating them yields a valid arithmetic clause.
    pub(crate) fn conflict_premises(&self) -> Option<Vec<SatLiteral>> {
        let mut roots = self.hall_roots().or_else(|| self.sum_conflict())?;
        let mut premises = Vec::new();
        for (&variable, bindings) in &self.boolean_bindings {
            self.control.poll().ok()?;
            for &(node, positive) in bindings {
                if roots.remove(&node) {
                    premises.push(SatLiteral { variable, positive });
                }
            }
        }
        (roots.is_empty() && !premises.is_empty()).then_some(premises)
    }
}
