use std::collections::HashMap;

use super::*;
use crate::engine::lit::LBool;
use crate::engine::sat::{SolveResult, Solver};
use crate::engine::theory::{FinalCheck, TheoryRequests};
use std::convert::Infallible;

struct Rng(u64);

impl Rng {
    fn new(seed: u64) -> Self {
        Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1)
    }

    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }

    fn chance(&mut self, percent: u64) -> bool {
        self.next() % 100 < percent
    }
}

enum Delivery {
    Consistent,
    Conflict(Vec<Lit>),
}

/// Stand-in for the CDCL core: assigns, delivers in trail order, applies theory
/// propagations and unit lemmas, and checks every explanation's literals are true and
/// assigned earlier.
struct Core {
    euf: Euf,
    values: Vec<LBool>,
    trail: Vec<Lit>,
    position: Vec<usize>,
    by_theory: Vec<bool>,
    level_starts: Vec<usize>,
    requests: TheoryRequests,
    lemmas: Vec<Vec<Lit>>,
    /// Theory propagations applied since the last drain, with their explanations.
    propagated: Vec<(Lit, Vec<Lit>)>,
    /// Lemmas received since the last drain.
    new_lemmas: Vec<Vec<Lit>>,
}

impl Core {
    fn new(euf: Euf, vars: usize) -> Self {
        Core {
            euf,
            values: vec![LBool::Undef; 2 * vars],
            trail: Vec::new(),
            position: vec![usize::MAX; vars],
            by_theory: vec![false; vars],
            level_starts: Vec::new(),
            requests: TheoryRequests::default(),
            lemmas: Vec::new(),
            propagated: Vec::new(),
            new_lemmas: Vec::new(),
        }
    }

    fn value(&self, lit: Lit) -> LBool {
        self.values[lit.index()]
    }

    fn level(&self) -> usize {
        self.level_starts.len()
    }

    fn assign(&mut self, lit: Lit, by_theory: bool) {
        assert!(self.value(lit).is_undef(), "{lit:?} assigned twice");
        self.values[lit.index()] = LBool::True;
        self.values[(!lit).index()] = LBool::False;
        self.position[lit.var().index()] = self.trail.len();
        self.by_theory[lit.var().index()] = by_theory;
        self.trail.push(lit);
    }

    /// Assigns `lits` at level 0 without opening a level.
    fn assert_root(&mut self, lits: &[Lit]) -> Delivery {
        let start = self.trail.len();
        for &lit in lits {
            self.assign(lit, false);
        }
        self.deliver(start, &mut |_| false)
    }

    /// Opens a level holding `lits` (a decision plus simulated Boolean consequences).
    fn decide(&mut self, lits: &[Lit]) -> Delivery {
        self.decide_with(lits, &mut |_| false)
    }

    /// Like `decide`; `flip` may make a theory propagation false first, as Boolean
    /// propagation between two theory propagations would.
    fn decide_with(&mut self, lits: &[Lit], flip: &mut dyn FnMut(Lit) -> bool) -> Delivery {
        self.level_starts.push(self.trail.len());
        self.euf.push_level();
        let start = self.trail.len();
        for &lit in lits {
            self.assign(lit, false);
        }
        self.deliver(start, flip)
    }

    /// Applies lemmas and delivers whatever that assigns.
    fn settle(&mut self) -> Delivery {
        let start = self.trail.len();
        self.deliver(start, &mut |_| false)
    }

    /// Assigns the open literal of every unit lemma; returns a falsified lemma's negation.
    fn propagate_lemmas(&mut self) -> Option<Vec<Lit>> {
        loop {
            let mut assigned = false;
            for i in 0..self.lemmas.len() {
                let lemma = &self.lemmas[i];
                if lemma.iter().any(|&l| self.value(l).is_true()) {
                    continue;
                }
                let open: Vec<Lit> = lemma
                    .iter()
                    .copied()
                    .filter(|&l| self.value(l).is_undef())
                    .collect();
                match open.len() {
                    0 => return Some(lemma.iter().map(|&l| !l).collect()),
                    1 => {
                        self.assign(open[0], false);
                        assigned = true;
                    }
                    _ => {}
                }
            }
            if !assigned {
                return None;
            }
        }
    }

    /// Delivers the trail from `next` on; the theory is called at least once, even with
    /// nothing new.
    fn deliver(&mut self, mut next: usize, flip: &mut dyn FnMut(Lit) -> bool) -> Delivery {
        let mut called = false;
        loop {
            if let Some(conflict) = self.propagate_lemmas() {
                return Delivery::Conflict(conflict);
            }
            if called && next == self.trail.len() {
                return Delivery::Consistent;
            }
            called = true;
            let batch = self.trail[next..].to_vec();
            next = self.trail.len();
            self.requests.clear();
            let mut ctx = TheoryCtx::new(&self.values, self.level() as u32, &mut self.requests);
            self.euf.assert_lits(&batch, &mut ctx);
            if self.requests.has_conflict {
                let conflict = self.requests.conflict.clone();
                self.check_true_and_distinct(&conflict);
                return Delivery::Conflict(conflict);
            }
            for lemma in self.requests.lemmas() {
                self.lemmas.push(lemma.to_vec());
                self.new_lemmas.push(lemma.to_vec());
            }
            let propagations = self.requests.propagations.clone();
            for (i, &lit) in propagations.iter().enumerate() {
                if i > 0 && self.value(lit).is_undef() && flip(lit) {
                    self.assign(!lit, false);
                }
                match self.value(lit) {
                    LBool::Undef => {
                        self.assign(lit, true);
                        let explanation = self.explain(lit);
                        self.propagated.push((lit, explanation));
                    }
                    LBool::False => {
                        let mut conflict = self.explain(lit);
                        conflict.push(!lit);
                        self.check_true_and_distinct(&conflict);
                        return Delivery::Conflict(conflict);
                    }
                    LBool::True => panic!("{lit:?} propagated while already true"),
                }
            }
        }
    }

    /// Explains `lit`, checking that the reason is true and, if `lit` is assigned,
    /// assigned before it.
    fn explain(&mut self, lit: Lit) -> Vec<Lit> {
        let mut out = Vec::new();
        self.euf.explain(lit, &mut out);
        self.check_true_and_distinct(&out);
        let at = self.position[lit.var().index()];
        if self.value(lit).is_true() {
            for reason in &out {
                assert!(
                    self.position[reason.var().index()] < at,
                    "explanation {out:?} of {lit:?} uses a later literal"
                );
            }
        }
        out
    }

    fn check_true_and_distinct(&self, lits: &[Lit]) {
        for (i, lit) in lits.iter().enumerate() {
            assert!(
                self.value(*lit).is_true(),
                "{lit:?} in {lits:?} is not true"
            );
            assert!(!lits[..i].contains(lit), "{lit:?} repeats in {lits:?}");
        }
    }

    fn backtrack(&mut self, levels: usize) {
        let start = self.level_starts[self.level_starts.len() - levels];
        for lit in self.trail.drain(start..) {
            self.values[lit.index()] = LBool::Undef;
            self.values[(!lit).index()] = LBool::Undef;
            self.position[lit.var().index()] = usize::MAX;
        }
        self.level_starts.truncate(self.level_starts.len() - levels);
        self.euf.pop_levels(levels as u32);
    }

    /// Makes room for atoms registered after construction.
    fn grow(&mut self, vars: usize) {
        self.values.resize(2 * vars, LBool::Undef);
        self.position.resize(vars, usize::MAX);
        self.by_theory.resize(vars, false);
    }

    fn final_check(&mut self) -> FinalCheck<Infallible> {
        self.requests.clear();
        let mut ctx = TheoryCtx::new(&self.values, self.level() as u32, &mut self.requests);
        self.euf.final_check(&mut ctx)
    }
}

#[derive(Clone, Copy, Debug)]
enum Atom {
    Eq(u32, u32),
    Bool(u32),
}

/// Naive congruence closure over a mirror of the registered terms and atoms.
#[derive(Default)]
struct Oracle {
    apps: Vec<(u32, u32, Vec<u32>)>,
    user_nodes: Vec<u32>,
    atoms: Vec<Option<Atom>>,
}

fn find(uf: &mut [u32], mut x: u32) -> u32 {
    while uf[x as usize] != x {
        let up = uf[uf[x as usize] as usize];
        uf[x as usize] = up;
        x = up;
    }
    x
}

impl Oracle {
    fn app(&mut self, euf: &mut Euf, func: u32, args: &[u32]) -> u32 {
        let ids: Vec<NodeId> = args.iter().map(|&a| NodeId(a)).collect();
        let node = euf.app(FuncId(func), &ids).0;
        if !self.user_nodes.contains(&node) {
            self.user_nodes.push(node);
            if !args.is_empty() {
                self.apps.push((node, func, args.to_vec()));
            }
        }
        node
    }

    fn atom(&mut self, euf: &mut Euf, atom: Atom) -> Var {
        let var = Var(self.atoms.len() as u32);
        match atom {
            Atom::Eq(a, b) => euf.register_eq(var, NodeId(a), NodeId(b)),
            Atom::Bool(node) => euf.register_bool(var, NodeId(node)),
        }
        self.atoms.push(Some(atom));
        var
    }

    /// Class roots of the closure of `lits` and whether `lits` are consistent.
    fn closure(&self, nodes: u32, lits: &[Lit]) -> (Vec<u32>, bool) {
        let mut uf: Vec<u32> = (0..nodes).collect();
        let union = |uf: &mut Vec<u32>, a: u32, b: u32| {
            let (ra, rb) = (find(uf, a), find(uf, b));
            uf[ra as usize] = rb;
        };
        for lit in lits {
            match self.atoms[lit.var().index()] {
                Some(Atom::Bool(node)) => {
                    union(&mut uf, node, if lit.is_negated() { FALSE } else { TRUE })
                }
                Some(Atom::Eq(a, b)) if !lit.is_negated() => union(&mut uf, a, b),
                _ => {}
            }
        }
        loop {
            let mut changed = false;
            let mut seen: HashMap<(u32, Vec<u32>), u32> = HashMap::new();
            for (node, func, args) in &self.apps {
                let key = (
                    *func,
                    args.iter().map(|&a| find(&mut uf, a)).collect::<Vec<_>>(),
                );
                if let Some(&other) = seen.get(&key) {
                    if find(&mut uf, other) != find(&mut uf, *node) {
                        union(&mut uf, other, *node);
                        changed = true;
                    }
                } else {
                    seen.insert(key, *node);
                }
            }
            if !changed {
                break;
            }
        }
        let mut consistent = find(&mut uf, TRUE) != find(&mut uf, FALSE);
        for lit in lits {
            if let Some(Atom::Eq(a, b)) = self.atoms[lit.var().index()] {
                if lit.is_negated() && find(&mut uf, a) == find(&mut uf, b) {
                    consistent = false;
                }
            }
        }
        for x in 0..nodes {
            find(&mut uf, x);
        }
        (uf, consistent)
    }

    fn consistent(&self, nodes: u32, lits: &[Lit]) -> bool {
        self.closure(nodes, lits).1
    }

    fn entails(&self, nodes: u32, lits: &[Lit], lit: Lit) -> bool {
        let mut with_negation = lits.to_vec();
        with_negation.push(!lit);
        !self.consistent(nodes, &with_negation)
    }
}

/// Checks internal invariants of a quiescent `Euf` (no pending merges).
fn check_invariants(euf: &Euf) {
    let n = euf.num_nodes();
    let terms = &euf.terms;
    assert_eq!(terms.root(TRUE), TRUE);
    assert_eq!(terms.root(FALSE), FALSE);
    let mut class_size: HashMap<u32, u32> = HashMap::new();
    for x in 0..n {
        *class_size.entry(terms.root(x)).or_default() += 1;
    }
    for (&root, &size) in &class_size {
        assert_eq!(terms.root(root), root, "root of a root");
        assert_eq!(euf.size[root as usize], size, "class size of {root}");
        let mut count = 0;
        let mut member = root;
        loop {
            assert_eq!(terms.root(member), root, "class list of {root} leaks");
            count += 1;
            member = euf.next[member as usize];
            if member == root {
                break;
            }
        }
        assert_eq!(count, size, "class list length of {root}");
        let proof_roots = (0..n)
            .filter(|&x| terms.root(x) == root && euf.proof_parent[x as usize] == NONE)
            .count();
        assert_eq!(proof_roots, 1, "class {root} has {proof_roots} proof roots");
    }
    for x in 0..n {
        let mut y = x;
        let mut steps = 0;
        while euf.proof_parent[y as usize] != NONE {
            y = euf.proof_parent[y as usize];
            assert_eq!(terms.root(y), terms.root(x), "proof path leaves the class");
            steps += 1;
            assert!(steps <= n, "proof forest cycle");
        }
    }
    let mut stored = 0;
    for x in 0..n {
        if terms.args(x).is_empty() {
            continue;
        }
        let sig = terms.sig(x);
        if euf.in_table[x as usize] {
            stored += 1;
            assert_eq!(
                euf.table.find(sig, |q, key| q == x && key == sig),
                Some(x),
                "{x} missing from table"
            );
            for &arg in terms.args(x) {
                assert!(
                    euf.parents.get(terms.root(arg)).contains(&x),
                    "{x} not a parent of its argument class"
                );
            }
        }
        let rep = euf
            .table
            .find(sig, |q, _| euf.in_table[q as usize] && terms.same_sig(x, q));
        let rep = rep.unwrap_or_else(|| panic!("signature of {x} has no table entry"));
        assert_eq!(
            terms.root(rep),
            terms.root(x),
            "congruent {x} and {rep} not merged"
        );
        if terms.is_eq(x) {
            let (a, b) = terms.eq_roots(x);
            if a == b {
                assert_eq!(
                    terms.root(x),
                    TRUE,
                    "eq node {x} with equal sides is not true"
                );
            }
        }
    }
    for &x in &euf.collided {
        assert!(!euf.in_table[x as usize], "collided {x} is live");
    }
    let stale = |r: u32| r != NONE && terms.root(r) != r;
    let mut dead = 0;
    for (x, key) in euf.table.entries() {
        if euf.in_table[x as usize] && key == terms.sig(x) {
            continue;
        }
        dead += 1;
        assert!(
            key.is_wide() || stale(key.first) || stale(key.second),
            "dead entry {key:?} of {x} names only current roots"
        );
    }
    let reinserted: usize = euf
        .trail
        .iter()
        .map(|undo| match undo {
            Undo::Merge(merge) => merge.reinserted as usize,
            Undo::Activate(_) => 0,
        })
        .sum();
    assert_eq!(
        dead,
        euf.collided.len() + reinserted,
        "table holds stray entries"
    );
    assert_eq!(euf.table.len(), stored + dead, "table length is off");
}

fn same_set(mut a: Vec<Lit>, mut b: Vec<Lit>) {
    a.sort();
    b.sort();
    assert_eq!(a, b);
}

struct Fixture {
    euf: Euf,
    oracle: Oracle,
}

impl Fixture {
    fn new() -> Self {
        Fixture {
            euf: Euf::new(),
            oracle: Oracle::default(),
        }
    }

    fn constant(&mut self, func: u32) -> u32 {
        self.oracle.app(&mut self.euf, func, &[])
    }

    fn app(&mut self, func: u32, args: &[u32]) -> u32 {
        self.oracle.app(&mut self.euf, func, args)
    }

    fn eq(&mut self, a: u32, b: u32) -> Var {
        self.oracle.atom(&mut self.euf, Atom::Eq(a, b))
    }

    fn boolean(&mut self, node: u32) -> Var {
        self.oracle.atom(&mut self.euf, Atom::Bool(node))
    }

    fn core(self) -> (Core, Oracle) {
        let vars = self.oracle.atoms.len();
        (Core::new(self.euf, vars), self.oracle)
    }
}

fn expect_consistent(delivery: Delivery) {
    if let Delivery::Conflict(conflict) = delivery {
        panic!("unexpected conflict {conflict:?}");
    }
}

fn expect_conflict(delivery: Delivery) -> Vec<Lit> {
    match delivery {
        Delivery::Conflict(conflict) => conflict,
        Delivery::Consistent => panic!("expected a conflict"),
    }
}

#[test]
fn transitivity_and_congruence_propagate_equalities() {
    let mut fx = Fixture::new();
    let (a, b, c) = (fx.constant(0), fx.constant(1), fx.constant(2));
    let (fa, fc) = (fx.app(10, &[a]), fx.app(10, &[c]));
    let (ab, bc, fafc, ac) = (fx.eq(a, b), fx.eq(b, c), fx.eq(fa, fc), fx.eq(c, a));
    let (mut core, _) = fx.core();
    expect_consistent(core.decide(&[ab.pos()]));
    assert!(core.value(fafc.pos()).is_undef());
    expect_consistent(core.decide(&[bc.pos()]));
    assert!(core.value(fafc.pos()).is_true());
    assert!(core.value(ac.pos()).is_true());
    same_set(core.explain(fafc.pos()), vec![ab.pos(), bc.pos()]);
    same_set(core.explain(ac.pos()), vec![ab.pos(), bc.pos()]);
    check_invariants(&core.euf);
}

#[test]
fn merging_disequal_classes_conflicts_with_the_path() {
    let mut fx = Fixture::new();
    let (a, b, c, d) = (
        fx.constant(0),
        fx.constant(1),
        fx.constant(2),
        fx.constant(3),
    );
    let (ab, ac, cd, db) = (fx.eq(a, b), fx.eq(a, c), fx.eq(c, d), fx.eq(d, b));
    let (mut core, _) = fx.core();
    expect_consistent(core.decide(&[ab.neg()]));
    expect_consistent(core.decide(&[ac.pos()]));
    expect_consistent(core.decide(&[cd.pos()]));
    assert!(
        core.value(db.neg()).is_true(),
        "d = b must be propagated false"
    );
    same_set(core.explain(db.neg()), vec![ab.neg(), ac.pos(), cd.pos()]);
    core.backtrack(1);
    expect_consistent(core.decide(&[db.pos()]));
    assert!(core.value(cd.neg()).is_true());
    core.backtrack(1);
    let conflict = expect_conflict(core.decide(&[cd.pos(), db.pos()]));
    same_set(conflict, vec![ab.neg(), ac.pos(), cd.pos(), db.pos()]);
}

#[test]
fn equality_joins_a_false_equality_by_crosswise_congruence() {
    let mut fx = Fixture::new();
    let (a, b, c, d) = (
        fx.constant(0),
        fx.constant(1),
        fx.constant(2),
        fx.constant(3),
    );
    let (ab, cb, da, cd) = (fx.eq(a, b), fx.eq(c, b), fx.eq(d, a), fx.eq(c, d));
    let (mut core, _) = fx.core();
    expect_consistent(core.decide(&[ab.neg(), cb.pos()]));
    assert!(core.value(cd.pos()).is_undef());
    expect_consistent(core.decide(&[da.pos()]));
    assert!(core.value(cd.neg()).is_true());
    same_set(core.explain(cd.neg()), vec![ab.neg(), cb.pos(), da.pos()]);
    check_invariants(&core.euf);
}

#[test]
fn boolean_atoms_follow_their_class() {
    let mut fx = Fixture::new();
    let (a, b) = (fx.constant(0), fx.constant(1));
    let (pa, pb) = (fx.app(20, &[a]), fx.app(20, &[b]));
    let (vpa, vpb, ab) = (fx.boolean(pa), fx.boolean(pb), fx.eq(a, b));
    let (mut core, _) = fx.core();
    expect_consistent(core.decide(&[vpa.pos()]));
    expect_consistent(core.decide(&[ab.pos()]));
    assert!(core.value(vpb.pos()).is_true());
    same_set(core.explain(vpb.pos()), vec![vpa.pos(), ab.pos()]);
    core.backtrack(1);
    expect_consistent(core.decide(&[vpb.neg()]));
    assert!(
        core.value(ab.neg()).is_undef(),
        "p(a) and not p(b) imply a != b only semantically"
    );
    let conflict = expect_conflict(core.decide(&[ab.pos()]));
    same_set(conflict, vec![vpa.pos(), vpb.neg(), ab.pos()]);
}

#[test]
fn equalities_between_boolean_terms_use_true_distinct_from_false() {
    let mut fx = Fixture::new();
    let (a, b) = (fx.constant(0), fx.constant(1));
    let (pa, pb) = (fx.app(20, &[a]), fx.app(20, &[b]));
    let (vpa, vpb, same) = (fx.boolean(pa), fx.boolean(pb), fx.eq(pa, pb));
    let (mut core, _) = fx.core();
    expect_consistent(core.decide(&[vpa.pos()]));
    expect_consistent(core.decide(&[vpb.neg()]));
    assert!(core.value(same.neg()).is_true());
    same_set(core.explain(same.neg()), vec![vpa.pos(), vpb.neg()]);
    core.backtrack(1);
    expect_consistent(core.decide(&[same.pos()]));
    assert!(core.value(vpb.pos()).is_true());
}

#[test]
fn boolean_arguments_take_part_in_congruence() {
    let mut fx = Fixture::new();
    let (p, q) = (fx.constant(100), fx.constant(101));
    let (hp, hq) = (fx.app(12, &[p]), fx.app(12, &[q]));
    let (vp, vq, same) = (fx.boolean(p), fx.boolean(q), fx.eq(hp, hq));
    let (mut core, _) = fx.core();
    expect_consistent(core.decide(&[vp.neg()]));
    expect_consistent(core.decide(&[vq.neg()]));
    assert!(core.value(same.pos()).is_true());
    same_set(core.explain(same.pos()), vec![vp.neg(), vq.neg()]);
}

#[test]
fn nested_congruence_explains_each_edge_once() {
    let mut fx = Fixture::new();
    let (a, b, c) = (fx.constant(0), fx.constant(1), fx.constant(2));
    let fa = fx.app(10, &[a]);
    let ffa = fx.app(10, &[fa]);
    let fb = fx.app(10, &[b]);
    let ffb = fx.app(10, &[fb]);
    let gab = fx.app(11, &[ffa, fa]);
    let gcb = fx.app(11, &[ffb, fb]);
    let (ab, target, bc) = (fx.eq(a, b), fx.eq(gab, gcb), fx.eq(b, c));
    let (mut core, _) = fx.core();
    expect_consistent(core.decide(&[bc.pos()]));
    expect_consistent(core.decide(&[ab.pos()]));
    assert!(core.value(target.pos()).is_true());
    assert_eq!(core.explain(target.pos()), vec![ab.pos()]);
    check_invariants(&core.euf);
}

#[test]
fn backtracking_restores_classes_table_and_forest() {
    let mut fx = Fixture::new();
    let consts: Vec<u32> = (0..6).map(|i| fx.constant(i)).collect();
    let fs: Vec<u32> = consts.iter().map(|&c| fx.app(10, &[c])).collect();
    let gs: Vec<u32> = (0..5)
        .map(|i| fx.app(11, &[fs[i], consts[i + 1]]))
        .collect();
    let chain: Vec<Var> = (0..5).map(|i| fx.eq(consts[i], consts[i + 1])).collect();
    let far = fx.eq(gs[0], gs[4]);
    let (mut core, oracle) = fx.core();
    check_invariants(&core.euf);
    let snapshot: Vec<u32> = (0..core.euf.num_nodes())
        .map(|x| core.euf.root(NodeId(x)).0)
        .collect();
    for var in &chain {
        expect_consistent(core.decide(&[var.pos()]));
        check_invariants(&core.euf);
    }
    assert!(core.value(far.pos()).is_true());
    let nodes = core.euf.num_nodes();
    assert!(oracle.entails(nodes, &core.explain(far.pos()), far.pos()));
    core.backtrack(3);
    core.euf.pop_levels(0);
    check_invariants(&core.euf);
    assert!(core.value(far.pos()).is_undef());
    core.backtrack(2);
    check_invariants(&core.euf);
    let restored: Vec<u32> = (0..nodes).map(|x| core.euf.root(NodeId(x)).0).collect();
    assert_eq!(snapshot, restored);
    for var in chain.iter().rev() {
        expect_consistent(core.decide(&[var.pos()]));
    }
    assert!(core.value(far.pos()).is_true());
    check_invariants(&core.euf);
}

#[test]
fn lazy_explanations_keep_the_propagation_time_path() {
    let mut fx = Fixture::new();
    let (a, b, c, d) = (
        fx.constant(0),
        fx.constant(1),
        fx.constant(2),
        fx.constant(3),
    );
    let (ab, bc, ac, cd, ad) = (
        fx.eq(a, b),
        fx.eq(b, c),
        fx.eq(a, c),
        fx.eq(c, d),
        fx.eq(a, d),
    );
    let (fa, fc, fd) = (fx.app(10, &[a]), fx.app(10, &[c]), fx.app(10, &[d]));
    let (fafc, fcfd) = (fx.eq(fa, fc), fx.eq(fc, fd));
    let (mut core, oracle) = fx.core();
    expect_consistent(core.decide(&[ab.pos()]));
    expect_consistent(core.decide(&[bc.pos()]));
    assert!(core.value(ac.pos()).is_true());
    assert!(core.value(fafc.pos()).is_true());
    expect_consistent(core.decide(&[cd.pos()]));
    assert!(core.value(ad.pos()).is_true());
    assert!(core.value(fcfd.pos()).is_true());
    same_set(core.explain(ac.pos()), vec![ab.pos(), bc.pos()]);
    same_set(core.explain(fafc.pos()), vec![ab.pos(), bc.pos()]);
    same_set(core.explain(ad.pos()), vec![ab.pos(), bc.pos(), cd.pos()]);
    let explanation = core.explain(fcfd.pos());
    let nodes = core.euf.num_nodes();
    assert!(oracle.consistent(nodes, &explanation));
    assert!(oracle.entails(nodes, &explanation, fcfd.pos()));
    same_set(explanation, vec![ab.pos(), bc.pos(), cd.pos()]);
}

#[test]
fn equality_literals_assigned_earlier_short_cut_explanations() {
    let mut fx = Fixture::new();
    let (a, b, c, x, y) = (
        fx.constant(0),
        fx.constant(1),
        fx.constant(2),
        fx.constant(3),
        fx.constant(4),
    );
    let (hax, hcy) = (fx.app(10, &[a, x]), fx.app(10, &[c, y]));
    let (ab, bc, ac, xy, hh) = (
        fx.eq(a, b),
        fx.eq(b, c),
        fx.eq(a, c),
        fx.eq(x, y),
        fx.eq(hax, hcy),
    );
    let (mut core, _) = fx.core();
    expect_consistent(core.decide(&[ab.pos(), bc.pos()]));
    assert!(core.value(ac.pos()).is_true());
    // A literal never explains itself.
    same_set(core.explain(ac.pos()), vec![ab.pos(), bc.pos()]);
    expect_consistent(core.decide(&[xy.pos()]));
    assert!(core.value(hh.pos()).is_true());
    same_set(core.explain(hh.pos()), vec![ac.pos(), xy.pos()]);
    core.backtrack(1);
    let conflict = expect_conflict(core.decide(&[hh.neg(), xy.pos()]));
    same_set(conflict, vec![hh.neg(), ac.pos(), xy.pos()]);
}

#[test]
fn repeated_argument_shortcuts_scan_aliases_linearly() {
    for n in [128, 256, 512] {
        let mut fx = Fixture::new();
        let (x, y) = (fx.constant(0), fx.constant(1));
        let mut layer: Vec<_> = (0..n)
            .map(|i| (fx.app(i + 2, &[x]), fx.app(i + 2, &[y])))
            .collect();
        while layer.len() > 1 {
            layer = layer
                .chunks_exact(2)
                .map(|children| {
                    (
                        fx.app(n + 2, &[children[0].0, children[1].0]),
                        fx.app(n + 2, &[children[0].1, children[1].1]),
                    )
                })
                .collect();
        }
        let aliases: Vec<_> = (0..n).map(|_| fx.eq(x, y)).collect();
        let target = fx.eq(layer[0].0, layer[0].1);
        let mut values = vec![LBool::Undef; 2 * fx.oracle.atoms.len()];
        values[aliases[0].pos().index()] = LBool::True;
        values[aliases[0].neg().index()] = LBool::False;
        let mut requests = TheoryRequests::default();
        fx.euf.push_level();
        fx.euf.assert_lits(
            &[aliases[0].pos()],
            &mut TheoryCtx::new(&values, 1, &mut requests),
        );
        assert!(!requests.has_conflict);
        assert!(requests.propagations.contains(&target.pos()));
        for _ in 0..2 {
            let mut out = Vec::new();
            fx.euf.explain(target.pos(), &mut out);
            assert_eq!(out, vec![aliases[0].pos()]);
            assert!(fx.oracle.entails(fx.euf.num_nodes(), &out, target.pos()));
            assert_eq!(fx.euf.explainer.shortcut_alias_scans, n as usize + 1);
        }
    }
}

#[test]
fn shortcut_pairs_do_not_survive_a_changed_delivery_limit() {
    let mut fx = Fixture::new();
    let (x, y, z) = (fx.constant(0), fx.constant(1), fx.constant(2));
    let (xy, yz, xz) = (fx.eq(x, y), fx.eq(y, z), fx.eq(x, z));
    let (mut core, oracle) = fx.core();
    expect_consistent(core.decide(&[xy.pos(), yz.pos()]));
    let limit = core.euf.delivered_at[xz.index()];
    assert!(limit < core.euf.delivered.len() as u32);
    for (bound, expected) in [
        (limit + 1, vec![xz.pos()]),
        (limit, vec![xy.pos(), yz.pos()]),
    ] {
        core.euf.explainer.begin();
        core.euf.explainer.add_pair(x, z);
        core.euf.explainer.add_pair(z, x);
        let mut out = Vec::new();
        core.euf.run_explainer(bound, &mut out);
        assert!(oracle.entails(core.euf.num_nodes(), &out, xz.pos()));
        assert_eq!(core.euf.explainer.shortcut_alias_scans, 1);
        same_set(out, expected);
    }
}

#[test]
fn congruence_runs_keep_original_support_with_delivered_shortcuts() {
    let mut fx = Fixture::new();
    let q = fx.constant(0);
    let b = fx.app(1, &[q]);
    let p = fx.app(2, &[b]);
    let a = fx.app(1, &[p]);
    let r = fx.app(2, &[a]);
    let c = fx.app(1, &[r]);
    let premise = fx.eq(q, p);
    let shortcut = fx.eq(q, r);
    let target = fx.eq(a, c);
    for (from, to, just) in [
        (a, b, Just::Congruence),
        (b, c, Just::Congruence),
        (r, p, Just::Congruence),
        (p, q, Just::Lit(premise.pos())),
    ] {
        fx.euf.proof_parent[from as usize] = to;
        fx.euf.proof_just[from as usize] = just;
    }
    fx.euf.delivered = vec![premise.pos(), shortcut.pos()];
    fx.euf.delivered_at[premise.index()] = 0;
    fx.euf.delivered_at[shortcut.index()] = 1;
    let nodes = fx.euf.num_nodes();
    assert!(fx.oracle.entails(nodes, &[premise.pos()], shortcut.pos()));
    assert!(!fx.oracle.entails(nodes, &[shortcut.pos()], target.pos()));
    for limit in [0, 1, 2] {
        fx.euf.explainer.begin();
        fx.euf.explainer.add_pair(a, c);
        let mut out = Vec::new();
        fx.euf.run_explainer(limit, &mut out);
        assert!(fx.oracle.consistent(nodes, &out));
        assert!(
            fx.oracle.entails(nodes, &out, target.pos()),
            "limit {limit}: {out:?} does not imply {target:?}"
        );
        assert!(out.contains(&premise.pos()));
        if limit < 2 {
            assert!(!out.contains(&shortcut.pos()));
        }
    }
}

#[test]
fn captured_peq012_size6_explanation_entails_its_equality() {
    let mut lines = include_str!("tests/peq012_size6.explain").lines();
    let request: Vec<u32> = lines
        .next()
        .unwrap()
        .split_whitespace()
        .skip(1)
        .map(|s| s.parse().unwrap())
        .collect();
    let [left, right, limit, target, vars] = request[..] else {
        panic!("invalid request fixture");
    };
    let literal = |value: i64| Var(value.unsigned_abs() as u32 - 1).lit(value < 0);
    let mut terms = Terms::default();
    let mut parent = Vec::new();
    let mut just = Vec::new();
    let mut atom_head = Vec::new();
    let mut var_next = vec![NONE; vars as usize];
    let mut delivered_at = vec![NONE; vars as usize];
    let mut delivered = Vec::new();
    let mut oracle = Oracle {
        atoms: vec![None; vars as usize],
        ..Oracle::default()
    };
    let mut apps = FxHashMap::default();
    for line in lines {
        let mut fields = line.split_whitespace();
        match fields.next().unwrap() {
            "node" => {
                let id: u32 = fields.next().unwrap().parse().unwrap();
                assert_eq!(id as usize, terms.len());
                let func = fields.next().unwrap().parse().unwrap();
                parent.push(fields.next().unwrap().parse().unwrap());
                let kind = fields.next().unwrap();
                let parameter: i64 = fields.next().unwrap().parse().unwrap();
                just.push(match kind {
                    "A" => Just::Axiom,
                    "L" => Just::Lit(literal(parameter)),
                    "C" => Just::Congruence,
                    "S" => Just::CongruenceSwapped,
                    "E" => Just::EqArgs(parameter as u32),
                    _ => panic!("invalid justification fixture"),
                });
                atom_head.push(fields.next().unwrap().parse().unwrap());
                let args: Vec<u32> = fields.map(|s| s.parse().unwrap()).collect();
                terms.push(func, &args);
                if func < EQ_FUNC && !args.is_empty() {
                    oracle.apps.push((id, func, args.clone()));
                }
                if id > FALSE {
                    let mut key = vec![func];
                    key.extend_from_slice(&args);
                    apps.insert(key.into_boxed_slice(), id);
                }
            }
            "var" => {
                let var: usize = fields.next().unwrap().parse().unwrap();
                let node = fields.next().unwrap().parse().unwrap();
                var_next[var] = fields.next().unwrap().parse().unwrap();
                delivered_at[var] = fields.next().unwrap().parse().unwrap();
                oracle.atoms[var] = Some(if terms.is_eq(node) {
                    let args = terms.args(node);
                    Atom::Eq(args[0], args[1])
                } else {
                    Atom::Bool(node)
                });
            }
            "delivered" => {
                delivered.extend(fields.map(|s| literal(s.parse().unwrap())));
            }
            _ => panic!("invalid explanation fixture"),
        }
    }
    let mut explainer = Explainer::default();
    explainer.grow_nodes(terms.len());
    explainer.grow_vars(vars as usize);
    explainer.begin();
    explainer.add_pair(left, right);
    let mut out = Vec::new();
    explainer.run(
        &Forest {
            parent: &parent,
            just: &just,
            terms: &terms,
            shortcuts: Shortcuts {
                apps: &apps,
                atom_head: &atom_head,
                var_next: &var_next,
                delivered: &delivered,
                delivered_at: &delivered_at,
                limit,
            },
        },
        &mut out,
    );
    let nodes = terms.len() as u32;
    assert!(out
        .iter()
        .all(|lit| delivered_at[lit.var().index()] < limit));
    assert!(oracle.consistent(nodes, &out));
    assert!(
        oracle.entails(nodes, &out, Var(target).pos()),
        "{out:?} does not imply {:?}",
        Var(target).pos()
    );
}

#[test]
fn registration_at_level_zero_sees_existing_classes() {
    let mut fx = Fixture::new();
    let (a, b) = (fx.constant(0), fx.constant(1));
    let ab = fx.eq(a, b);
    let (mut core, mut oracle) = fx.core();
    expect_consistent(core.assert_root(&[ab.pos()]));
    let fa = oracle.app(&mut core.euf, 10, &[a]);
    let fb = oracle.app(&mut core.euf, 10, &[b]);
    assert_eq!(core.euf.root(NodeId(fa)), core.euf.root(NodeId(fb)));
    let same = oracle.atom(&mut core.euf, Atom::Eq(fa, fb));
    let trivial = oracle.atom(&mut core.euf, Atom::Eq(a, a));
    core.grow(oracle.atoms.len());
    let pa = oracle.app(&mut core.euf, 20, &[a]);
    let vpa = oracle.atom(&mut core.euf, Atom::Bool(pa));
    core.grow(oracle.atoms.len());
    expect_consistent(core.decide(&[vpa.pos()]));
    assert!(core.value(same.pos()).is_true());
    assert!(core.value(trivial.pos()).is_true());
    same_set(core.explain(same.pos()), vec![ab.pos()]);
    assert_eq!(core.explain(trivial.pos()), vec![]);
    check_invariants(&core.euf);
}

#[test]
fn registration_above_level_zero_is_retracted_and_reentered_on_backtrack() {
    let mut fx = Fixture::new();
    let (a, b) = (fx.constant(0), fx.constant(1));
    let ab = fx.eq(a, b);
    let (mut core, mut oracle) = fx.core();
    expect_consistent(core.decide(&[ab.pos()]));
    let fa = oracle.app(&mut core.euf, 10, &[a]);
    let fb = oracle.app(&mut core.euf, 10, &[b]);
    assert_eq!(core.euf.root(NodeId(fa)), core.euf.root(NodeId(fb)));
    let same = oracle.atom(&mut core.euf, Atom::Eq(fa, fb));
    core.grow(oracle.atoms.len());
    check_invariants(&core.euf);
    expect_consistent(core.settle());
    assert!(core.value(same.pos()).is_true());
    assert_eq!(core.lemmas, vec![vec![ab.neg(), same.pos()]]);
    core.backtrack(1);
    check_invariants(&core.euf);
    assert_ne!(core.euf.root(NodeId(fa)), core.euf.root(NodeId(fb)));
    assert!(core.value(same.pos()).is_undef());
    expect_consistent(core.decide(&[ab.pos()]));
    assert!(core.value(same.pos()).is_true());
    check_invariants(&core.euf);
}

#[test]
fn final_check_snapshots_the_model() {
    let mut fx = Fixture::new();
    let (a, b, c) = (fx.constant(0), fx.constant(1), fx.constant(2));
    let (ab, bc) = (fx.eq(a, b), fx.eq(b, c));
    let (mut core, _) = fx.core();
    expect_consistent(core.decide(&[ab.pos(), bc.neg()]));
    assert_eq!(core.final_check(), FinalCheck::Done);
    assert!(core.requests.is_empty());
    core.backtrack(1);
    let euf = &core.euf;
    assert_eq!(euf.model_root(NodeId(a)), euf.model_root(NodeId(b)));
    assert_ne!(euf.model_root(NodeId(a)), euf.model_root(NodeId(c)));
    assert_ne!(euf.root(NodeId(a)), euf.root(NodeId(b)));
}

#[test]
fn final_check_progress_preserves_the_last_accepted_model() {
    let mut fx = Fixture::new();
    let (a, b) = (fx.constant(0), fx.constant(1));
    let ab = fx.eq(a, b);
    let (mut core, _) = fx.core();
    expect_consistent(core.decide(&[ab.pos()]));
    assert_eq!(core.final_check(), FinalCheck::Done);
    core.backtrack(1);
    assert_eq!(
        core.euf.model_root(NodeId(a)),
        core.euf.model_root(NodeId(b))
    );
    assert_ne!(core.euf.root(NodeId(a)), core.euf.root(NodeId(b)));

    let implied = Var(core.values.len() as u32 / 2);
    core.euf.register_bool(implied, core.euf.true_node());
    core.grow(implied.index() + 1);
    assert_eq!(core.final_check(), FinalCheck::Progress);
    assert_eq!(core.requests.propagations, vec![implied.pos()]);
    assert_eq!(
        core.euf.model_root(NodeId(a)),
        core.euf.model_root(NodeId(b))
    );
}

struct LateAtomEuf {
    euf: Euf,
    a: NodeId,
    b: NodeId,
    implied: Var,
    registered: bool,
}

impl LateAtomEuf {
    fn new(reason: Var, implied: Var) -> Self {
        let mut euf = Euf::new();
        let a = euf.app(FuncId(0), &[]);
        let b = euf.app(FuncId(1), &[]);
        euf.register_eq(reason, a, b);
        Self {
            euf,
            a,
            b,
            implied,
            registered: false,
        }
    }
}

impl Theory for LateAtomEuf {
    type IncompleteReason = Infallible;

    fn push_level(&mut self) {
        self.euf.push_level();
    }

    fn pop_levels(&mut self, levels: u32) {
        self.euf.pop_levels(levels);
    }

    fn assert_lits(&mut self, lits: &[Lit], ctx: &mut TheoryCtx<'_>) {
        self.euf.assert_lits(lits, ctx);
    }

    fn final_check(&mut self, ctx: &mut TheoryCtx<'_>) -> FinalCheck<Self::IncompleteReason> {
        if !self.registered {
            self.euf.register_eq(self.implied, self.a, self.b);
            self.registered = true;
        }
        self.euf.final_check(ctx)
    }

    fn explain(&mut self, lit: Lit, out: &mut Vec<Lit>) {
        self.euf.explain(lit, out);
    }
}

#[test]
fn satisfied_final_check_lemma_accepts_the_consistent_candidate() {
    let (reason, implied) = (Var(0), Var(1));
    let mut solver = Solver::new(LateAtomEuf::new(reason, implied));
    for var in [reason, implied] {
        assert_eq!(solver.new_var(), var);
        solver.set_theory_var(var);
        solver.set_phase(var, true);
    }

    assert_eq!(solver.solve(&[], &mut || false), SolveResult::Sat);
    assert_eq!(solver.stats().theory_lemmas, 1);
    assert_eq!(solver.model_value(reason.pos()), LBool::True);
    assert_eq!(solver.model_value(implied.pos()), LBool::True);
    let theory = solver.theory();
    assert_eq!(
        theory.euf.model_root(theory.a),
        theory.euf.model_root(theory.b)
    );
}

#[test]
fn signature_table_survives_collisions_and_deletions() {
    // Wide signatures carry their hash, so these all start probing at the same few slots.
    let key = |node: u32| Sig {
        func: 7,
        first: NONE,
        second: (node % 5) * 0x1000_0000,
    };
    let mut table = SigTable::default();
    table.reserve(64);
    let mut present = Vec::new();
    let mut rng = Rng::new(7);
    for step in 0..20_000u32 {
        let node = rng.below(64) as u32;
        if let Some(i) = present.iter().position(|&n| n == node) {
            table.remove(node, key(node));
            present.swap_remove(i);
        } else {
            assert_eq!(table.find_or_insert(node, key(node), |_| false).0, node);
            present.push(node);
        }
        if step % 97 == 0 {
            for n in 0..64u32 {
                let found = table.find(key(n), |q, _| q == n);
                assert_eq!(found.is_some(), present.contains(&n));
            }
            assert_eq!(table.len(), present.len());
        }
    }
}

#[test]
fn signature_table_matches_recorded_signatures() {
    let mut table = SigTable::default();
    table.reserve(8);
    let eq = |first, second| Sig {
        func: EQ_FUNC,
        first,
        second,
    };
    let app = |first, second| Sig {
        func: 3,
        first,
        second,
    };
    let mut add = |node, sig| table.find_or_insert(node, sig, |_| false);
    assert_eq!(add(10, eq(4, 5)), (10, eq(4, 5)));
    assert_eq!(add(11, eq(5, 4)), (10, eq(4, 5)));
    assert_eq!(add(12, app(4, 5)), (12, app(4, 5)));
    assert_eq!(add(13, app(5, 4)), (13, app(5, 4)));
    assert_eq!(add(14, app(4, NONE)), (14, app(4, NONE)));
    assert_eq!(add(15, app(4, 5)), (12, app(4, 5)));
    let wide = Sig {
        func: 3,
        first: NONE,
        second: 99,
    };
    assert_eq!(add(16, wide), (16, wide));
    assert_eq!(table.find_or_insert(17, wide, |q| q == 16), (16, wide));
    assert_eq!(table.find_or_insert(18, wide, |_| false), (18, wide));
    assert_eq!(table.len(), 6);
}

#[test]
fn signature_table_grows_past_its_reservation() {
    let key = |node: u32| Sig {
        func: 1,
        first: node,
        second: NONE,
    };
    let mut table = SigTable::default();
    table.reserve(4);
    for node in 0..1_000u32 {
        assert_eq!(table.find_or_insert(node, key(node), |_| false).0, node);
    }
    for node in (0..1_000u32).step_by(3) {
        table.remove(node, key(node));
    }
    for node in 0..1_000u32 {
        let found = table.find(key(node), |q, _| q == node);
        assert_eq!(found.is_some(), node % 3 != 0);
    }
    assert_eq!(table.len(), 666);
}

#[test]
fn use_lists_match_separate_vectors_under_random_edits() {
    let mut lists = UseLists::default();
    let mut model: Vec<Vec<u32>> = Vec::new();
    let mut rng = Rng::new(11);
    for step in 0..50_000u32 {
        if model.len() < 40 && rng.chance(2) {
            lists.add_list();
            model.push(Vec::new());
            continue;
        }
        if model.is_empty() {
            continue;
        }
        let list = rng.below(model.len());
        let id = list as u32;
        match rng.below(10) {
            0..=5 => {
                lists.push(id, step);
                model[list].push(step);
            }
            6 | 7 => assert_eq!(lists.pop(id), model[list].pop()),
            _ => {
                let len = rng.below(model[list].len() + 2);
                lists.truncate(id, len);
                model[list].truncate(len);
            }
        }
        assert_eq!(lists.len(id), model[list].len());
        if step % 101 == 0 {
            for (i, expected) in model.iter().enumerate() {
                assert_eq!(lists.get(i as u32), expected.as_slice());
            }
        }
    }
}

/// Registered nodes by sort, for drawing random arguments.
#[derive(Default)]
struct Pools {
    sorts: Vec<u32>,
    booleans: Vec<u32>,
}

fn pick(rng: &mut Rng, pool: &[u32]) -> u32 {
    pool[rng.below(pool.len())]
}

/// Adds an application over the signature: unary `f`, binary `g`, ternary `k` and a
/// predicate `p` over the uninterpreted sort, and `h` from Booleans to the sort.
fn random_app(euf: &mut Euf, oracle: &mut Oracle, pools: &mut Pools, rng: &mut Rng) {
    match rng.below(6) {
        0 | 1 => {
            let x = pick(rng, &pools.sorts);
            pools.sorts.push(oracle.app(euf, 10, &[x]));
        }
        2 => {
            let (x, y) = (pick(rng, &pools.sorts), pick(rng, &pools.sorts));
            pools.sorts.push(oracle.app(euf, 11, &[x, y]));
        }
        3 => {
            let (x, y, z) = (
                pick(rng, &pools.sorts),
                pick(rng, &pools.sorts),
                pick(rng, &pools.sorts),
            );
            pools.sorts.push(oracle.app(euf, 13, &[x, y, z]));
        }
        4 => {
            let x = pick(rng, &pools.sorts);
            pools.booleans.push(oracle.app(euf, 20, &[x]));
        }
        _ if !pools.booleans.is_empty() => {
            let x = pick(rng, &pools.booleans);
            pools.sorts.push(oracle.app(euf, 12, &[x]));
        }
        _ => {}
    }
}

fn random_eq(euf: &mut Euf, oracle: &mut Oracle, pools: &Pools, rng: &mut Rng) -> Var {
    let (x, y) = (pick(rng, &pools.sorts), pick(rng, &pools.sorts));
    oracle.atom(euf, Atom::Eq(x, y))
}

/// Constants, Boolean proxy constants, random applications, and equality and Boolean atoms
/// over them; a quarter of the problems are several times larger.
fn random_problem(rng: &mut Rng) -> (Euf, Oracle, Pools, Vec<Var>) {
    let (mut euf, mut oracle, mut pools) = (Euf::new(), Oracle::default(), Pools::default());
    for i in 0..2 + rng.below(5) as u32 {
        pools.sorts.push(oracle.app(&mut euf, i, &[]));
    }
    for i in 0..rng.below(3) as u32 {
        pools.booleans.push(oracle.app(&mut euf, 100 + i, &[]));
    }
    let large = rng.chance(25);
    for _ in 0..3 + rng.below(if large { 40 } else { 14 }) {
        random_app(&mut euf, &mut oracle, &mut pools, rng);
    }
    let mut vars = Vec::new();
    for _ in 0..4 + rng.below(if large { 30 } else { 14 }) {
        vars.push(random_eq(&mut euf, &mut oracle, &pools, rng));
    }
    for i in 0..pools.booleans.len() {
        if rng.chance(85) {
            vars.push(oracle.atom(&mut euf, Atom::Bool(pools.booleans[i])));
        }
    }
    if rng.chance(30) && pools.booleans.len() >= 2 {
        let (x, y) = (pools.booleans[0], pools.booleans[1]);
        vars.push(oracle.atom(&mut euf, Atom::Eq(x, y)));
    }
    (euf, oracle, pools, vars)
}

struct Differential {
    core: Core,
    oracle: Oracle,
    pools: Pools,
    nodes: u32,
    vars: Vec<Var>,
}

impl Differential {
    fn check_requests(&mut self) {
        for (lit, explanation) in std::mem::take(&mut self.core.propagated) {
            assert!(
                self.oracle.entails(self.nodes, &explanation, lit),
                "explanation {explanation:?} does not imply {lit:?}"
            );
        }
        for lemma in std::mem::take(&mut self.core.new_lemmas) {
            let negation: Vec<Lit> = lemma.iter().map(|&l| !l).collect();
            assert!(
                !self.oracle.consistent(self.nodes, &negation),
                "lemma {lemma:?} is not valid"
            );
        }
    }

    /// Checks a delivery, backtracking out of conflicts; false once unsatisfiable at level 0.
    fn absorb(&mut self, mut delivery: Delivery, rng: &mut Rng, conflicts: &mut usize) -> bool {
        loop {
            self.check_requests();
            match delivery {
                Delivery::Consistent => {
                    self.check_quiescent();
                    return true;
                }
                Delivery::Conflict(conflict) => {
                    *conflicts += 1;
                    assert!(
                        !self.oracle.consistent(self.nodes, &conflict),
                        "conflict {conflict:?} is consistent"
                    );
                    let level = self.core.level();
                    if level == 0 {
                        return false;
                    }
                    self.core.backtrack(1 + rng.below(level));
                    check_invariants(&self.core.euf);
                    delivery = self.core.settle();
                }
            }
        }
    }

    /// The assignment is consistent, the partition matches the oracle, and every atom the
    /// classes decide is assigned accordingly.
    fn check_quiescent(&mut self) {
        let assigned = self.core.trail.clone();
        let (mut uf, consistent) = self.oracle.closure(self.nodes, &assigned);
        assert!(consistent, "missed conflict among {assigned:?}");
        self.check_partition(&mut uf, |euf, x| euf.root(NodeId(x)).0);
        let mut disequal = Vec::new();
        for lit in &assigned {
            if let Some(Atom::Eq(a, b)) = self.oracle.atoms[lit.var().index()] {
                if lit.is_negated() {
                    let (x, y) = (find(&mut uf, a), find(&mut uf, b));
                    disequal.push((x.min(y), x.max(y)));
                }
            }
        }
        let (t, f) = (find(&mut uf, TRUE), find(&mut uf, FALSE));
        disequal.push((t.min(f), t.max(f)));
        for &var in &self.vars {
            if !self.core.value(var.pos()).is_undef() {
                continue;
            }
            match self.oracle.atoms[var.index()].expect("registered atom") {
                Atom::Bool(node) => {
                    let r = find(&mut uf, node);
                    assert!(
                        r != t && r != f,
                        "{var:?} decided by its class but not propagated"
                    );
                }
                Atom::Eq(a, b) => {
                    let (x, y) = (find(&mut uf, a), find(&mut uf, b));
                    assert_ne!(x, y, "{var:?} has equal sides but was not propagated");
                    let pair = (x.min(y), x.max(y));
                    assert!(
                        !disequal.contains(&pair),
                        "{var:?} has disequal sides but was not propagated"
                    );
                }
            }
        }
        check_invariants(&self.core.euf);
    }

    fn check_partition(&self, uf: &mut [u32], root_of: impl Fn(&Euf, u32) -> u32) {
        let mut forward: HashMap<u32, u32> = HashMap::new();
        let mut backward: HashMap<u32, u32> = HashMap::new();
        for &x in self.oracle.user_nodes.iter().chain(&[TRUE, FALSE]) {
            let (mine, theirs) = (root_of(&self.core.euf, x), find(uf, x));
            assert_eq!(
                *forward.entry(mine).or_insert(theirs),
                theirs,
                "class of {x} differs from the oracle"
            );
            assert_eq!(
                *backward.entry(theirs).or_insert(mine),
                mine,
                "class of {x} differs from the oracle"
            );
        }
    }

    fn recheck_explanations(&mut self) {
        let assigned = self.core.trail.clone();
        for lit in assigned {
            if self.core.by_theory[lit.var().index()] {
                let explanation = self.core.explain(lit);
                assert!(self.oracle.entails(self.nodes, &explanation, lit));
            }
        }
    }
}

/// Random decisions, batches, simulated Boolean propagation, backjumps and registrations
/// at any level against the oracle; returns the numbers of conflicts and full assignments.
fn run_differential(seed: u64, steps: usize) -> (usize, usize) {
    let mut rng = Rng::new(seed);
    let (euf, oracle, pools, vars) = random_problem(&mut rng);
    let nodes = euf.num_nodes();
    let mut run = Differential {
        core: Core::new(euf, oracle.atoms.len()),
        oracle,
        pools,
        nodes,
        vars,
    };
    let (mut conflicts, mut models) = (0, 0);
    // A core may or may not consult the theory before its first decision.
    if rng.chance(50) {
        let first = run.core.settle();
        if !run.absorb(first, &mut rng, &mut conflicts) {
            return (conflicts, models);
        }
    }
    for _ in 0..steps {
        let level = run.core.level();
        let open: Vec<Var> = run
            .vars
            .iter()
            .copied()
            .filter(|v| run.core.value(v.pos()).is_undef())
            .collect();
        let delivery = if level > 0 && (open.is_empty() || rng.chance(12)) {
            if open.is_empty() {
                assert_eq!(run.core.final_check(), FinalCheck::Done);
                let (mut uf, _) = run.oracle.closure(run.nodes, &run.core.trail.clone());
                run.check_partition(&mut uf, |euf, x| euf.model_root(NodeId(x)).0);
                models += 1;
            }
            run.core.backtrack(1 + rng.below(level));
            check_invariants(&run.core.euf);
            run.core.settle()
        } else if open.is_empty() {
            assert_eq!(run.core.final_check(), FinalCheck::Done);
            models += 1;
            break;
        } else if rng.chance(5) {
            let (euf, oracle, pools) = (&mut run.core.euf, &mut run.oracle, &mut run.pools);
            random_app(euf, oracle, pools, &mut rng);
            run.vars.push(random_eq(euf, oracle, pools, &mut rng));
            if !pools.booleans.is_empty() && rng.chance(50) {
                let node = pick(&mut rng, &pools.booleans);
                run.vars.push(oracle.atom(euf, Atom::Bool(node)));
            }
            run.core.grow(run.oracle.atoms.len());
            run.nodes = run.core.euf.num_nodes();
            run.core.settle()
        } else {
            let mut batch: Vec<Lit> = Vec::new();
            for _ in 0..1 + usize::from(rng.chance(25)) + usize::from(rng.chance(10)) {
                let var = open[rng.below(open.len())];
                if !batch.iter().any(|l| l.var() == var) {
                    batch.push(var.lit(rng.chance(50)));
                }
            }
            let flip_rate = if rng.chance(20) { 30 } else { 0 };
            run.core.decide_with(&batch, &mut |_| rng.chance(flip_rate))
        };
        if !run.absorb(delivery, &mut rng, &mut conflicts) {
            break;
        }
        if rng.chance(10) {
            run.recheck_explanations();
        }
    }
    (conflicts, models)
}

#[test]
fn randomized_differential_against_naive_closure() {
    let (mut conflicts, mut models) = (0, 0);
    for seed in 0..600 {
        let (c, m) = run_differential(seed, 250);
        conflicts += c;
        models += m;
    }
    assert!(conflicts > 1_000, "only {conflicts} conflicts exercised");
    assert!(models > 100, "only {models} full assignments exercised");
}

/// Minimal search loop for throughput measurements: decisions, full delivery of theory
/// propagations, and explanation of every theory propagation of the level on conflict.
struct Bench {
    euf: Euf,
    values: Vec<LBool>,
    trail: Vec<Lit>,
    by_theory: Vec<bool>,
    level_starts: Vec<usize>,
    requests: TheoryRequests,
    batch: Vec<Lit>,
    reason: Vec<Lit>,
    explained: u64,
    conflict_lits: u64,
    explain_time: std::time::Duration,
}

impl Bench {
    fn new(euf: Euf, vars: u32) -> Self {
        Bench {
            euf,
            values: vec![LBool::Undef; 2 * vars as usize],
            trail: Vec::new(),
            by_theory: vec![false; vars as usize],
            level_starts: Vec::new(),
            requests: TheoryRequests::default(),
            batch: Vec::new(),
            reason: Vec::new(),
            explained: 0,
            conflict_lits: 0,
            explain_time: std::time::Duration::ZERO,
        }
    }

    fn assign(&mut self, lit: Lit, by_theory: bool) {
        self.values[lit.index()] = LBool::True;
        self.values[(!lit).index()] = LBool::False;
        self.by_theory[lit.var().index()] = by_theory;
        self.trail.push(lit);
    }

    /// Delivers the trail from `next`; false on conflict.
    fn deliver(&mut self, mut next: usize) -> bool {
        while next < self.trail.len() {
            self.batch.clear();
            self.batch.extend_from_slice(&self.trail[next..]);
            next = self.trail.len();
            self.requests.clear();
            let level = self.level_starts.len() as u32;
            let mut ctx = TheoryCtx::new(&self.values, level, &mut self.requests);
            self.euf.assert_lits(&self.batch, &mut ctx);
            if self.requests.has_conflict {
                self.conflict_lits += self.requests.conflict.len() as u64;
                return false;
            }
            for i in 0..self.requests.propagations.len() {
                let lit = self.requests.propagations[i];
                match self.values[lit.index()] {
                    LBool::Undef => self.assign(lit, true),
                    LBool::False => return false,
                    LBool::True => {}
                }
            }
        }
        true
    }

    fn decide(&mut self, lit: Lit) -> bool {
        self.level_starts.push(self.trail.len());
        self.euf.push_level();
        self.assign(lit, false);
        self.deliver(self.trail.len() - 1)
    }

    fn analyze_and_backtrack(&mut self, levels: usize) {
        let start = *self.level_starts.last().expect("conflict above level 0");
        let clock = std::time::Instant::now();
        for i in start..self.trail.len() {
            let lit = self.trail[i];
            if self.by_theory[lit.var().index()] {
                self.reason.clear();
                self.euf.explain(lit, &mut self.reason);
                self.explained += self.reason.len() as u64;
            }
        }
        self.explain_time += clock.elapsed();
        self.backtrack(levels);
    }

    fn backtrack(&mut self, levels: usize) {
        let start = self.level_starts[self.level_starts.len() - levels];
        for lit in self.trail.drain(start..) {
            self.values[lit.index()] = LBool::Undef;
            self.values[(!lit).index()] = LBool::Undef;
        }
        self.level_starts.truncate(self.level_starts.len() - levels);
        self.euf.pop_levels(levels as u32);
    }

    fn report(&self, name: &str, elapsed: std::time::Duration, decisions: u64, conflicts: u64) {
        let s = self.euf.stats();
        let per_sec = |count: u64| count as f64 / elapsed.as_secs_f64();
        eprintln!(
            "{name}: {elapsed:.2?}, {decisions} decisions ({:.0}/s), {conflicts} conflicts, {} merges ({:.0}/s), \
             {} congruences, {} propagations; {} theory conflicts with {} literals; {} explanations with {} \
             literals in {:.2?}",
            per_sec(decisions),
            s.merges,
            per_sec(s.merges),
            s.congruences,
            s.propagations,
            s.conflicts,
            self.conflict_lits,
            s.explanations,
            self.explained,
            self.explain_time
        );
    }
}

/// Random search over a 7-element quasigroup table with Latin-square disequalities and
/// nested products, the shape of QG-classification.
#[test]
#[ignore = "throughput benchmark: cargo test --release -- --ignored --nocapture"]
fn benchmark_quasigroup_search() {
    const N: usize = 7;
    const DECISIONS: u64 = 300_000;
    let mut euf = Euf::new();
    let mut vars = 0u32;
    let mut fresh = || {
        vars += 1;
        Var(vars - 1)
    };
    let op = FuncId(100);
    let e: Vec<NodeId> = (0..N as u32).map(|i| euf.app(FuncId(i), &[])).collect();
    let cell: Vec<Vec<NodeId>> = (0..N)
        .map(|i| (0..N).map(|j| euf.app(op, &[e[i], e[j]])).collect())
        .collect();
    let mut is = vec![vec![Vec::new(); N]; N];
    let mut units = Vec::new();
    for i in 0..N {
        for j in 0..N {
            for &ek in &e {
                let var = fresh();
                euf.register_eq(var, cell[i][j], ek);
                is[i][j].push(var);
            }
            for k in j + 1..N {
                let (row, column) = (fresh(), fresh());
                euf.register_eq(row, cell[i][j], cell[i][k]);
                euf.register_eq(column, cell[j][i], cell[k][i]);
                units.extend([row.neg(), column.neg()]);
            }
            for &ek in &e {
                let nested = euf.app(op, &[cell[i][j], ek]);
                for &el in &e {
                    euf.register_eq(fresh(), nested, el);
                }
            }
        }
        for j in i + 1..N {
            let var = fresh();
            euf.register_eq(var, e[i], e[j]);
            units.push(var.neg());
        }
    }
    let mut bench = Bench::new(euf, vars);
    for &unit in &units {
        bench.assign(unit, false);
    }
    assert!(bench.deliver(0));
    let mut rng = Rng::new(1);
    let (mut decisions, mut conflicts, mut tables) = (0, 0, 0);
    let start = std::time::Instant::now();
    while decisions < DECISIONS {
        let level = bench.level_starts.len();
        let options = |bench: &Bench, i: usize, j: usize| -> Vec<Var> {
            is[i][j]
                .iter()
                .copied()
                .filter(|v| bench.values[v.pos().index()].is_undef())
                .collect()
        };
        let open: Vec<(usize, usize)> = (0..N * N)
            .map(|c| (c / N, c % N))
            .filter(|&(i, j)| {
                is[i][j]
                    .iter()
                    .all(|v| !bench.values[v.pos().index()].is_true())
            })
            .collect();
        if open.is_empty() {
            tables += 1;
            bench.backtrack(1 + rng.below(level.min(4)));
            continue;
        }
        // A cell with every value excluded falsifies its "has a value" clause.
        if open.iter().any(|&(i, j)| options(&bench, i, j).is_empty()) {
            conflicts += 1;
            bench.analyze_and_backtrack(1 + rng.below(level.min(4)));
            continue;
        }
        let (i, j) = open[rng.below(open.len())];
        let choices = options(&bench, i, j);
        decisions += 1;
        if !bench.decide(choices[rng.below(choices.len())].pos()) {
            conflicts += 1;
            bench.analyze_and_backtrack(1 + rng.below((level + 1).min(4)));
        }
    }
    bench.report("quasigroup 7x7", start.elapsed(), decisions, conflicts);
    eprintln!("complete tables: {tables}");
}

/// Random equalities among chain bases propagate equalities between deep chain ends,
/// whose explanations recurse through long congruence runs.
#[test]
#[ignore = "throughput benchmark: cargo test --release -- --ignored --nocapture"]
fn benchmark_deep_congruence_chains() {
    const BASES: u32 = 300;
    const DEPTH: usize = 24;
    const DECISIONS: u64 = 200_000;
    let mut euf = Euf::new();
    let mut rng = Rng::new(2);
    let (f, g) = (FuncId(1_000), FuncId(1_001));
    let bases: Vec<NodeId> = (0..BASES).map(|i| euf.app(FuncId(i), &[])).collect();
    let mut tops = Vec::new();
    for &base in &bases {
        let mut term = base;
        for (depth, &shared) in bases.iter().enumerate().take(DEPTH) {
            term = if depth % 3 == 2 {
                euf.app(g, &[term, shared])
            } else {
                euf.app(f, &[term])
            };
        }
        tops.push(term);
    }
    let mut vars = 0u32;
    let mut pool = Vec::new();
    for _ in 0..4 * BASES {
        let (a, b) = (rng.below(bases.len()), rng.below(bases.len()));
        euf.register_eq(Var(vars), bases[a], bases[b]);
        let (c, d) = (rng.below(tops.len()), rng.below(tops.len()));
        euf.register_eq(Var(vars + 1), tops[c], tops[d]);
        pool.extend([Var(vars).pos(), Var(vars + 1).neg()]);
        vars += 2;
    }
    let mut bench = Bench::new(euf, vars);
    let (mut decisions, mut conflicts) = (0, 0);
    let start = std::time::Instant::now();
    while decisions < DECISIONS {
        let level = bench.level_starts.len();
        if level >= 60 {
            bench.backtrack(1 + rng.below(level));
            continue;
        }
        let lit = pool[rng.below(pool.len())];
        if !bench.values[lit.index()].is_undef() {
            continue;
        }
        decisions += 1;
        if !bench.decide(lit) {
            conflicts += 1;
            bench.analyze_and_backtrack(1 + rng.below(level + 1));
        }
    }
    bench.report("deep chains", start.elapsed(), decisions, conflicts);
}

#[test]
fn one_scan_retirement_matches_the_per_atom_predicate() {
    let mut euf = Euf::new();
    let n0 = euf.app(FuncId(0), &[]);
    let n1 = euf.app(FuncId(1), &[]);
    let n2 = euf.app(FuncId(2), &[]);
    let n3 = euf.app(FuncId(3), &[]);
    let free = Var(0);
    let proof = Var(1);
    let pending = Var(2);
    let delivered = Var(3);
    euf.register_eq(free, n0, n0);
    euf.register_eq(proof, n1, n1);
    euf.register_eq(pending, n2, n2);
    euf.register_eq(delivered, n3, n3);

    euf.inject_atom_retirement_state_for_test(proof, 11);
    euf.inject_atom_retirement_state_for_test(pending, 10);
    euf.inject_atom_retirement_state_for_test(delivered, 19);

    let candidates = [free, proof, pending, delivered];
    let per_atom: Vec<bool> = candidates
        .iter()
        .map(|&variable| euf.can_retire_atom(variable))
        .collect();
    let one_scan = euf.can_retire_atoms(&candidates);
    assert_eq!(one_scan, per_atom);
    assert_eq!(per_atom, vec![true, false, false, false]);
}

#[test]
fn retire_atoms_refuses_the_batch_when_one_candidate_is_kept() {
    let mut euf = Euf::new();
    let n0 = euf.app(FuncId(0), &[]);
    let n1 = euf.app(FuncId(1), &[]);
    let free = Var(0);
    let kept = Var(1);
    euf.register_eq(free, n0, n0);
    euf.register_eq(kept, n1, n1);
    euf.inject_atom_retirement_state_for_test(kept, 19);
    assert!(euf.atom_membership(free));
    assert!(euf.atom_membership(kept));
    assert!(!euf.retire_atoms(&[free, kept]));
    assert!(euf.atom_membership(free));
    assert!(euf.atom_membership(kept));
}
