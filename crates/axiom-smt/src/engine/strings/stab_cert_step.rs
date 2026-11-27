//! Independent one-letter semantics for closure checking, with a complete interval partition.

use crate::regular_language::MAX_STRING_CODE_POINT;

use super::stab_cert::Error;
use super::stab_cert_terms::{Expr, Id, Theory, ONE, TOP, ZERO};

impl Theory<'_> {
    /// Only nullable prefixes expose a concatenation's later character guards.
    pub(super) fn partition(&mut self, roots: &[Id]) -> Result<Vec<u32>, Error> {
        let mut bounds = vec![0, MAX_STRING_CODE_POINT + 1];
        let mut stack = roots.to_vec();
        let mut seen = std::collections::BTreeSet::new();
        while let Some(id) = stack.pop() {
            self.charge(1)?;
            if !seen.insert(id) {
                continue;
            }
            match self.nodes[id].clone() {
                Expr::Char(lo, hi) => {
                    bounds.push(lo);
                    bounds.push(hi + 1);
                }
                Expr::Or(xs) | Expr::And(xs) => {
                    self.charge(xs.len())?;
                    stack.extend(xs);
                }
                Expr::Seq(xs) => {
                    for x in xs {
                        self.charge(1)?;
                        stack.push(x);
                        if !self.epsilon[x] {
                            break;
                        }
                    }
                }
                Expr::Not(x) | Expr::Many(x) | Expr::Count(x, _, _) => stack.push(x),
                _ => {}
            }
        }
        bounds.sort_unstable();
        bounds.dedup();
        Ok(bounds)
    }

    /// Partial derivatives denote a union; complement applies after that union is formed.
    pub(super) fn step(&mut self, root: Id, point: u32) -> Result<Vec<Id>, Error> {
        let mut stack = vec![(root, false)];
        while let Some((id, done)) = stack.pop() {
            self.charge(1)?;
            if self.derivatives.contains_key(&(id, point)) {
                continue;
            }
            if !done {
                stack.push((id, true));
                let children = match self.nodes[id].clone() {
                    Expr::Or(xs) | Expr::And(xs) => xs,
                    Expr::Seq(xs) => {
                        let mut prefix = Vec::new();
                        for x in xs {
                            self.charge(1)?;
                            prefix.push(x);
                            if !self.epsilon[x] {
                                break;
                            }
                        }
                        prefix
                    }
                    Expr::Not(x) | Expr::Many(x) | Expr::Count(x, _, _) => vec![x],
                    _ => vec![],
                };
                self.charge(children.len())?;
                stack.extend(children.into_iter().map(|x| (x, false)));
                continue;
            }
            let mut result = match self.nodes[id].clone() {
                Expr::Zero | Expr::One => Vec::new(),
                Expr::Top => vec![TOP],
                Expr::Char(lo, hi) => {
                    if point >= lo && point <= hi {
                        vec![ONE]
                    } else {
                        vec![]
                    }
                }
                Expr::Or(xs) => {
                    let mut out = Vec::new();
                    for x in xs {
                        out.extend(self.cached(x, point)?);
                    }
                    out
                }
                Expr::And(xs) => {
                    let mut rows = vec![Vec::new()];
                    for x in xs {
                        let choices = self.cached(x, point)?;
                        let mut next = Vec::new();
                        for row in rows {
                            for &choice in &choices {
                                self.charge(row.len() + 1)?;
                                let mut row = row.clone();
                                row.push(choice);
                                next.push(row);
                            }
                        }
                        rows = next;
                    }
                    let mut out = Vec::new();
                    for row in rows {
                        out.push(self.make(Expr::And(row))?);
                    }
                    out
                }
                Expr::Not(x) => {
                    let alternatives = self.cached(x, point)?;
                    let union = self.make(Expr::Or(alternatives))?;
                    vec![self.make(Expr::Not(union))?]
                }
                Expr::Seq(xs) => {
                    let mut out = Vec::new();
                    for (offset, &x) in xs.iter().enumerate() {
                        for derivative in self.cached(x, point)? {
                            self.charge(xs.len() - offset)?;
                            let mut rest = vec![derivative];
                            rest.extend(&xs[offset + 1..]);
                            out.push(self.make(Expr::Seq(rest))?);
                        }
                        if !self.epsilon[x] {
                            break;
                        }
                    }
                    out
                }
                Expr::Many(x) => {
                    let mut out = Vec::new();
                    for derivative in self.cached(x, point)? {
                        out.push(self.make(Expr::Seq(vec![derivative, id]))?);
                    }
                    out
                }
                Expr::Count(x, lo, hi) => {
                    let remainder = self.make(Expr::Count(x, lo.saturating_sub(1), hi - 1))?;
                    let mut out = Vec::new();
                    for derivative in self.cached(x, point)? {
                        out.push(self.make(Expr::Seq(vec![derivative, remainder]))?);
                    }
                    out
                }
            };
            self.charge(result.len())?;
            result.retain(|&x| x != ZERO);
            result.sort_unstable();
            result.dedup();
            self.derivatives.insert((id, point), result);
        }
        self.cached(root, point)
    }

    fn cached(&mut self, root: Id, point: u32) -> Result<Vec<Id>, Error> {
        let result = self.derivatives[&(root, point)].clone();
        self.charge(result.len())?;
        Ok(result)
    }
}
