//! Proof-forest explanations (Nieuwenhuis & Oliveras 2007).
//!
//! The path between two equal nodes in the forest is unique and outlives later merges, so
//! explaining lazily yields the same literals the propagation relied on. Within one request,
//! explained stretches are contracted by a union-find whose representative is the stretch's
//! node nearest the forest root, so they are skipped rather than walked again.
//!
//! A pair whose equality an earlier assigned atom literal states outright is explained by that
//! literal alone (Yices' explanation short-cuts), unless the rest of the explanation already
//! implies it.

use super::{Just, Merge, Terms, EQ_FUNC, FALSE, NONE};
use crate::engine::hash::{FxHashMap, FxHashSet};
use crate::engine::lit::{Lit, Var};

/// Read-only view of the proof forest.
pub(super) struct Forest<'a> {
    pub parent: &'a [u32],
    pub just: &'a [Just],
    pub terms: &'a Terms,
    pub shortcuts: Shortcuts<'a>,
}

/// Read-only view of the atom literals delivered to the theory, in trail order.
pub(super) struct Shortcuts<'a> {
    pub apps: &'a FxHashMap<Box<[u32]>, u32>,
    pub atom_head: &'a [u32],
    pub var_next: &'a [u32],
    pub delivered: &'a [Lit],
    pub delivered_at: &'a [u32],
    /// Only literals delivered before this position qualify, so an explanation never uses a
    /// literal assigned after the one it explains.
    pub limit: u32,
}

impl Shortcuts<'_> {
    /// A qualifying delivered literal that alone states `a = b`.
    fn find(&self, a: u32, b: u32, #[cfg(test)] alias_scans: &mut usize) -> Option<Lit> {
        if self.limit == 0 {
            return None;
        }
        let (node, negated) = if b <= FALSE {
            (a, b == FALSE)
        } else if a <= FALSE {
            (b, a == FALSE)
        } else {
            (*self.apps.get(&[EQ_FUNC, a.min(b), a.max(b)][..])?, false)
        };
        let mut var = self.atom_head[node as usize];
        while var != NONE {
            #[cfg(test)]
            {
                *alias_scans += 1;
            }
            let at = self.delivered_at[var as usize];
            let lit = Var(var).lit(negated);
            if at < self.limit && self.delivered[at as usize] == lit {
                return Some(lit);
            }
            var = self.var_next[var as usize];
        }
        None
    }
}

#[derive(Default)]
pub(super) struct Explainer {
    todo: Vec<(u32, u32)>,
    pub(super) relations: Option<Vec<Merge>>,
    /// Pairs set aside with a short-cut literal until the forest paths are explained.
    deferred: Vec<(u32, u32, Lit)>,
    /// Original endpoint pairs with a deferred shortcut; their paths remain uncontracted.
    shortcut_pairs: FxHashSet<(u32, u32)>,
    /// Contracted-stretch union-find, valid where `up_epoch` equals `epoch`.
    up: Vec<u32>,
    up_epoch: Vec<u32>,
    /// Ancestor-walk marks: `2 * walk` from the first node, `2 * walk + 1` from the second.
    seen: Vec<u32>,
    lit_epoch: Vec<u32>,
    epoch: u32,
    walk: u32,
    #[cfg(test)]
    pub(super) shortcut_alias_scans: usize,
}

impl Explainer {
    pub(super) fn grow_nodes(&mut self, len: usize) {
        self.up.resize(len, 0);
        self.up_epoch.resize(len, 0);
        self.seen.resize(len, 0);
    }

    pub(super) fn grow_vars(&mut self, len: usize) {
        self.lit_epoch.resize(len, 0);
    }

    /// Starts a request; literals are deduplicated until the next `begin`.
    pub(super) fn begin(&mut self) {
        self.todo.clear();
        self.shortcut_pairs.clear();
        #[cfg(test)]
        {
            self.shortcut_alias_scans = 0;
        }
        if let Some(relations) = &mut self.relations {
            relations.clear();
        }
        self.epoch = self.epoch.wrapping_add(1);
        if self.epoch == 0 {
            self.up_epoch.fill(0);
            self.lit_epoch.fill(0);
            self.epoch = 1;
        }
    }

    pub(super) fn add_pair(&mut self, a: u32, b: u32) {
        if a != b {
            self.todo.push((a, b));
        }
    }

    fn emit(&mut self, lit: Lit, out: &mut Vec<Lit>) {
        let var = lit.var().index();
        if self.lit_epoch[var] != self.epoch {
            self.lit_epoch[var] = self.epoch;
            out.push(lit);
        }
    }

    /// Explains a justification between `a` and `b`, emitting literals into `out`.
    pub(super) fn add_just(
        &mut self,
        terms: &Terms,
        a: u32,
        b: u32,
        just: Just,
        out: &mut Vec<Lit>,
    ) {
        if let Some(relations) = &mut self.relations {
            relations.push(Merge { a, b, just });
        }
        match just {
            Just::Axiom => {}
            Just::Lit(lit) => self.emit(lit, out),
            Just::Congruence => {
                for (&x, &y) in terms.args(a).iter().zip(terms.args(b)) {
                    self.add_pair(x, y);
                }
            }
            Just::CongruenceSwapped => {
                let (xs, ys) = (terms.args(a), terms.args(b));
                self.add_pair(xs[0], ys[1]);
                self.add_pair(xs[1], ys[0]);
            }
            Just::EqArgs(eq) => {
                let args = terms.args(eq);
                self.add_pair(args[0], args[1]);
            }
        }
    }

    /// Explains every queued pair, emitting literals into `out`.
    pub(super) fn run(&mut self, forest: &Forest<'_>, out: &mut Vec<Lit>) {
        let mut deferred = std::mem::take(&mut self.deferred);
        while let Some((a, b)) = self.todo.pop() {
            // The original forest dependencies already cover `a = b`.
            if self.highest(a) == self.highest(b) {
                continue;
            }
            let pair = (a.min(b), a.max(b));
            if self.shortcut_pairs.contains(&pair) {
                continue;
            }
            if let Some(lit) = forest.shortcuts.find(
                a,
                b,
                #[cfg(test)]
                &mut self.shortcut_alias_scans,
            ) {
                self.shortcut_pairs.insert(pair);
                deferred.push((a, b, lit));
                continue;
            }
            let top = self.meet(forest.parent, a, b);
            self.explain_path(forest, a, top, out);
            self.explain_path(forest, b, top, out);
        }
        for (a, b, lit) in deferred.drain(..) {
            if self.highest(a) != self.highest(b) {
                self.emit(lit, out);
            }
        }
        self.deferred = deferred;
    }

    fn highest(&mut self, mut x: u32) -> u32 {
        loop {
            if self.up_epoch[x as usize] != self.epoch {
                return x;
            }
            let parent = self.up[x as usize];
            if self.up_epoch[parent as usize] != self.epoch {
                return parent;
            }
            let grandparent = self.up[parent as usize];
            self.up[x as usize] = grandparent;
            x = grandparent;
        }
    }

    /// The first node both contracted ancestor walks reach. It is the nearest common
    /// ancestor or lies above it only across expanded original forest edges.
    fn meet(&mut self, parent: &[u32], a: u32, b: u32) -> u32 {
        self.walk += 1;
        if self.walk >= u32::MAX / 2 {
            self.seen.fill(0);
            self.walk = 1;
        }
        let (mark_a, mark_b) = (2 * self.walk, 2 * self.walk + 1);
        let (mut x, mut y) = (self.highest(a), self.highest(b));
        if x == y {
            return x;
        }
        self.seen[x as usize] = mark_a;
        self.seen[y as usize] = mark_b;
        loop {
            let (px, py) = (parent[x as usize], parent[y as usize]);
            assert!(
                px != NONE || py != NONE,
                "explained nodes lie in different classes"
            );
            if px != NONE {
                x = self.highest(px);
                if self.seen[x as usize] == mark_b {
                    return x;
                }
                self.seen[x as usize] = mark_a;
            }
            if py != NONE {
                y = self.highest(py);
                if self.seen[y as usize] == mark_a {
                    return y;
                }
                self.seen[y as usize] = mark_b;
            }
        }
    }

    /// Expands each original edge from `from` up to `top` before contracting it.
    fn explain_path(&mut self, forest: &Forest<'_>, from: u32, top: u32, out: &mut Vec<Lit>) {
        let mut x = self.highest(from);
        while x != top {
            let parent = forest.parent[x as usize];
            let just = forest.just[x as usize];
            let next = self.highest(parent);
            // axiom-smt-theory-i5: Endpoint congruence can lose support through delivered shortcuts.
            self.add_just(forest.terms, x, parent, just, out);
            self.contract(x, next);
            x = next;
        }
    }

    /// Records that expanded forest dependencies cover `x` equal to its ancestor `top`.
    fn contract(&mut self, x: u32, top: u32) {
        self.up[x as usize] = top;
        self.up_epoch[x as usize] = self.epoch;
    }
}
