//! Equalities between uninterpreted-sort terms implied by top-level formulas (Yices2's
//! equality learner).
//!
//! An abstract interpretation over partitions: `abstraction(f, polarity)` groups terms that are
//! equal in every model where `f` takes `polarity`. A disjunction keeps the equalities common to
//! all its operands (intersection of the equivalence relations); a conjunction closes the union
//! of its operands' equalities. Every learned equality follows from the assertions, so adding it
//! preserves equivalence. It is what makes chains of equality diamonds, exponential for plain
//! DPLL(T), collapse before search.

use crate::term::Operator;

use super::artifact::{ArtifactMeta, DeclaredPass, Derived, PassDiscipline, ValidityContext};
use super::dag::Dag;
use super::hash::FxHashMap;

const UNKNOWN: u32 = u32::MAX;
const EMPTY: u32 = 0;
const NEG: u8 = 1;
const POS: u8 = 2;
/// Larger partitions are dropped, which only forgoes equalities.
const MAX_PART: usize = 4_096;
/// Work budget in partition elements touched, per DAG node.
const WORK_PER_NODE: usize = 16;

struct EqualityLearning;

impl DeclaredPass for EqualityLearning {
    const DISCIPLINE: PassDiscipline = PassDiscipline::SingleQuery;
}

struct Learner<'d> {
    dag: &'d Dag,
    /// Index into the lattice's parts for each node and polarity (`[negative, positive]`).
    memo: Vec<[u32; 2]>,
    /// [`POS`]/[`NEG`] per node: polarities whose abstraction may meet a nonempty partition.
    reach: Vec<u8>,
    lattice: Lattice,
    stack: Vec<(u32, bool, bool)>,
    needed: Vec<(u32, bool)>,
}

#[cfg(test)]
thread_local! {
    static RUNS: std::cell::Cell<(usize, usize)> = const { std::cell::Cell::new((0, 0)) };
}

#[cfg(test)]
pub(crate) fn take_runs_for_test() -> (usize, usize) {
    RUNS.with(|runs| runs.replace((0, 0)))
}

/// Pairs of uninterpreted-sort DAG nodes that every model of the assertions makes equal.
pub(crate) fn implied_equalities(dag: &Dag) -> Vec<Derived<(u32, u32)>> {
    #[cfg(test)]
    RUNS.with(|runs| {
        let (full, assertion) = runs.get();
        runs.set((full + 1, assertion));
    });
    let budget = WORK_PER_NODE.saturating_mul(dag.len()).max(1 << 16);
    let mut learner = Learner {
        dag,
        memo: vec![[UNKNOWN; 2]; dag.len()],
        reach: reach(dag),
        lattice: Lattice::new(budget, MAX_PART),
        stack: Vec::new(),
        needed: Vec::new(),
    };
    let mut learned = Vec::new();
    for (index, &root) in dag.assertions.iter().enumerate() {
        if !learner.is_connective(root) {
            continue;
        }
        let part = learner.abstraction(root, true);
        let metadata = ArtifactMeta::new(
            EqualityLearning::DISCIPLINE,
            dag.assertion_provenance(index).clone(),
            ValidityContext::SingleQuery(dag.single_query_key()),
        )
        .expect("equality learning metadata has exact root and query validity");
        learned.extend(
            learner
                .lattice
                .part(part)
                .iter()
                .filter(|&&(term, rep)| term != rep)
                .map(|&(term, rep)| Derived::new((rep, term), metadata.clone())),
        );
    }
    learned
}

#[cfg(any(test, feature = "certify"))]
pub(crate) fn implied_equalities_for_assertion(
    dag: &Dag,
    index: usize,
) -> Vec<Derived<(u32, u32)>> {
    #[cfg(test)]
    RUNS.with(|runs| {
        let (full, assertion) = runs.get();
        runs.set((full, assertion + 1));
    });
    let budget = WORK_PER_NODE.saturating_mul(dag.len()).max(1 << 16);
    let mut learner = Learner {
        dag,
        memo: vec![[UNKNOWN; 2]; dag.len()],
        reach: reach(dag),
        lattice: Lattice::new(budget, MAX_PART),
        stack: Vec::new(),
        needed: Vec::new(),
    };
    let mut learned = Vec::new();
    learner.learn_assertion(index, dag.assertions[index], &mut learned);
    learned
}

/// [`Learner::reach`], bottom-up: only a positive equality or a negated binary `distinct` of
/// uninterpreted terms yields a nonempty partition, and the empty partition absorbs every
/// combination without charging work, so an unset bit lets `abstraction` skip the operand.
fn reach(dag: &Dag) -> Vec<u8> {
    let mut reach = vec![0u8; dag.len()];
    let swap = |bits: u8| ((bits & POS) >> 1) | ((bits & NEG) << 1);
    let both = |bits: u8| if bits == 0 { 0 } else { POS | NEG };
    for id in 0..dag.len() as u32 {
        let args = dag.args(id);
        let bits = |arg: u32| reach[arg as usize];
        let any = |args: &[u32]| args.iter().fold(0, |acc, &arg| acc | bits(arg));
        let boolean_args = || dag.boolean(args[0]);
        reach[id as usize] = match dag.node(id).operator {
            Operator::Not => swap(bits(args[0])),
            Operator::And | Operator::Or => any(args),
            Operator::Implies => {
                let (last, antecedents) = args.split_last().expect("implies arity");
                swap(any(antecedents)) | bits(*last)
            }
            Operator::Equal | Operator::Xor if args.len() == 2 && boolean_args() => both(any(args)),
            Operator::Ite if dag.boolean(id) => both(bits(args[0])) | any(&args[1..]),
            Operator::Equal if !boolean_args() => POS,
            Operator::Distinct if args.len() == 2 && !boolean_args() => NEG,
            _ => 0,
        };
    }
    reach
}

impl Learner<'_> {
    #[cfg(any(test, feature = "certify"))]
    fn learn_assertion(&mut self, index: usize, root: u32, learned: &mut Vec<Derived<(u32, u32)>>) {
        if !self.is_connective(root) {
            return;
        }
        let part = self.abstraction(root, true);
        let metadata = ArtifactMeta::new(
            EqualityLearning::DISCIPLINE,
            self.dag.assertion_provenance(index).clone(),
            ValidityContext::SingleQuery(self.dag.single_query_key()),
        )
        .expect("equality learning metadata has exact root and query validity");
        learned.extend(
            self.lattice
                .part(part)
                .iter()
                .filter(|&&(term, rep)| term != rep)
                .map(|&(term, rep)| Derived::new((rep, term), metadata.clone())),
        );
    }

    fn reaches(&self, id: u32, positive: bool) -> bool {
        let bit = if positive { POS } else { NEG };
        self.reach[id as usize] & bit != 0
    }

    fn is_connective(&self, id: u32) -> bool {
        match self.dag.node(id).operator {
            Operator::Not
            | Operator::And
            | Operator::Or
            | Operator::Implies
            | Operator::Xor
            | Operator::Ite => true,
            Operator::Equal => self.dag.boolean(self.dag.args(id)[0]),
            _ => false,
        }
    }

    fn get(&self, id: u32, positive: bool) -> u32 {
        self.memo[id as usize][positive as usize]
    }

    /// Operands `abstraction` needs before it can combine `(id, positive)`.
    fn needs(&self, id: u32, positive: bool, out: &mut Vec<(u32, bool)>) {
        out.clear();
        let args = self.dag.args(id);
        match self.dag.node(id).operator {
            Operator::Not => out.push((args[0], !positive)),
            Operator::And | Operator::Or => out.extend(args.iter().map(|&arg| (arg, positive))),
            Operator::Implies => {
                let (last, antecedents) = args.split_last().expect("implies arity");
                out.extend(antecedents.iter().map(|&arg| (arg, !positive)));
                out.push((*last, positive));
            }
            Operator::Equal | Operator::Xor if args.len() == 2 && self.dag.boolean(args[0]) => {
                for &arg in args {
                    out.extend([(arg, false), (arg, true)]);
                }
            }
            Operator::Ite if self.dag.boolean(id) => {
                out.extend([(args[0], false), (args[0], true)]);
                out.push((args[1], positive));
                out.push((args[2], positive));
            }
            _ => {}
        }
    }

    fn abstraction(&mut self, root: u32, positive: bool) -> u32 {
        if !self.reaches(root, positive) {
            return EMPTY;
        }
        let mut stack = std::mem::take(&mut self.stack);
        let mut needed = std::mem::take(&mut self.needed);
        stack.clear();
        stack.push((root, positive, false));
        while let Some(&(id, positive, expanded)) = stack.last() {
            if self.get(id, positive) != UNKNOWN {
                stack.pop();
                continue;
            }
            if !expanded {
                stack.last_mut().expect("stack top").2 = true;
                self.needs(id, positive, &mut needed);
                for &(child, polarity) in &needed {
                    if self.get(child, polarity) != UNKNOWN {
                        continue;
                    }
                    if self.reaches(child, polarity) {
                        stack.push((child, polarity, false));
                    } else {
                        self.memo[child as usize][polarity as usize] = EMPTY;
                    }
                }
                continue;
            }
            stack.pop();
            let part = self.combine(id, positive);
            self.memo[id as usize][positive as usize] = part;
        }
        self.stack = stack;
        self.needed = needed;
        self.get(root, positive)
    }

    fn combine(&mut self, id: u32, positive: bool) -> u32 {
        let dag = self.dag;
        let args = dag.args(id);
        let memo = &self.memo;
        let get = |arg: u32, positive: bool| memo[arg as usize][positive as usize];
        let lattice = &mut self.lattice;
        match dag.node(id).operator {
            Operator::Not => get(args[0], !positive),
            Operator::Or if positive => lattice.join_all(args.iter().map(|&arg| get(arg, true))),
            Operator::And if !positive => lattice.join_all(args.iter().map(|&arg| get(arg, false))),
            Operator::And | Operator::Or => {
                lattice.meet_all(args.iter().map(|&arg| get(arg, positive)))
            }
            Operator::Implies => {
                let (last, antecedents) = args.split_last().expect("implies arity");
                let operands = antecedents
                    .iter()
                    .map(|&arg| get(arg, !positive))
                    .chain([get(*last, positive)]);
                if positive {
                    lattice.join_all(operands)
                } else {
                    lattice.meet_all(operands)
                }
            }
            Operator::Equal | Operator::Xor if args.len() == 2 && dag.boolean(args[0]) => {
                // `a = b` is `ite(a, b, ¬b)`; its negation and `xor` replace `b` by `¬b`.
                let same = (dag.node(id).operator == Operator::Equal) == positive;
                let (a, b) = (args[0], args[1]);
                lattice.case_split((get(a, true), get(a, false)), get(b, same), get(b, !same))
            }
            Operator::Ite if dag.boolean(id) => lattice.case_split(
                (get(args[0], true), get(args[0], false)),
                get(args[1], positive),
                get(args[2], positive),
            ),
            Operator::Equal if positive && !dag.boolean(args[0]) => lattice.class(args),
            Operator::Distinct if !positive && args.len() == 2 && !dag.boolean(args[0]) => {
                lattice.class(args)
            }
            _ => EMPTY,
        }
    }
}

/// Stored partitions and the budgeted lattice operations on them. Part `i` is
/// `data[offsets[i]..offsets[i + 1]]`: `(term, class representative)` sorted by term, for
/// classes of two or more terms, whose representative is the smallest term. Part [`EMPTY`] has
/// no classes.
struct Lattice {
    data: Vec<(u32, u32)>,
    offsets: Vec<u32>,
    work: usize,
    budget: usize,
    max_part: usize,
    classes: Classes,
    common: Vec<(u32, (u32, u32))>,
    groups: FxHashMap<(u32, u32), (u32, u32)>,
    merged: Vec<(u32, u32)>,
}

impl Lattice {
    fn new(budget: usize, max_part: usize) -> Self {
        Lattice {
            data: Vec::new(),
            offsets: vec![0, 0],
            work: 0,
            budget,
            max_part,
            classes: Classes::default(),
            common: Vec::new(),
            groups: FxHashMap::default(),
            merged: Vec::new(),
        }
    }

    fn part(&self, part: u32) -> &[(u32, u32)] {
        Self::slice(&self.data, &self.offsets, part)
    }

    fn len(&self, part: u32) -> usize {
        self.part(part).len()
    }

    /// Stores `self.merged`; an empty or oversized partition becomes [`EMPTY`].
    fn store_merged(&mut self) -> u32 {
        if self.merged.is_empty() || self.merged.len() > self.max_part {
            return EMPTY;
        }
        self.data.extend_from_slice(&self.merged);
        self.offsets.push(self.data.len() as u32);
        (self.offsets.len() - 2) as u32
    }

    fn charge(&mut self, a: usize, b: usize) -> bool {
        self.work += a + b;
        self.work <= self.budget
    }

    /// One class holding `terms`.
    fn class(&mut self, terms: &[u32]) -> u32 {
        self.merged.clear();
        self.merged.extend(terms.iter().map(|&term| (term, term)));
        self.merged.sort_unstable();
        self.merged.dedup();
        if self.merged.len() < 2 {
            return EMPTY;
        }
        let rep = self.merged[0].0;
        for entry in &mut self.merged {
            entry.1 = rep;
        }
        self.store_merged()
    }

    /// `ite(c, then, other)` from its parts. The clausal reading `(¬c ∨ then) ∧ (c ∨ other)` and
    /// the case reading `(c ∧ then) ∨ (¬c ∧ other)` are equivalent but abstract differently: an
    /// atomic `c` teaches nothing to the first, so both are taken.
    fn case_split(&mut self, (condition, negated): (u32, u32), then: u32, other: u32) -> u32 {
        let first = self.join(negated, then);
        let second = self.join(condition, other);
        let clauses = self.meet(first, second);
        let first = self.meet(condition, then);
        let second = self.meet(negated, other);
        let cases = self.join(first, second);
        self.meet(clauses, cases)
    }

    fn join_all(&mut self, parts: impl Iterator<Item = u32>) -> u32 {
        let mut result = UNKNOWN;
        for part in parts {
            result = if result == UNKNOWN {
                part
            } else {
                self.join(result, part)
            };
            if result == EMPTY {
                break;
            }
        }
        if result == UNKNOWN {
            EMPTY
        } else {
            result
        }
    }

    /// Folds [`Self::meet`] over `parts`, keeping the running closure in `self.classes` instead
    /// of storing each intermediate partition; the result and the work charged are the fold's.
    fn meet_all(&mut self, parts: impl Iterator<Item = u32>) -> u32 {
        let mut result = EMPTY;
        let mut pending = false;
        for part in parts {
            if part == EMPTY || (!pending && result == part) {
                continue;
            }
            if !pending && result == EMPTY {
                result = part;
                continue;
            }
            let size = if pending {
                self.classes.len()
            } else {
                self.len(result)
            };
            if !self.charge(size, self.len(part)) {
                (result, pending) = (EMPTY, false);
                continue;
            }
            if !pending {
                self.classes.reset();
                self.classes
                    .add(Self::slice(&self.data, &self.offsets, result));
            }
            self.classes
                .add(Self::slice(&self.data, &self.offsets, part));
            pending = self.classes.len() <= self.max_part;
            if !pending {
                result = EMPTY;
            }
        }
        if pending {
            self.store_classes()
        } else {
            result
        }
    }

    /// Equalities common to both partitions.
    fn join(&mut self, a: u32, b: u32) -> u32 {
        if a == EMPTY || b == EMPTY || !self.charge(self.len(a), self.len(b)) {
            return EMPTY;
        }
        if a == b {
            return a;
        }
        let (p, q) = (
            Self::slice(&self.data, &self.offsets, a),
            Self::slice(&self.data, &self.offsets, b),
        );
        self.common.clear();
        let (mut i, mut j) = (0, 0);
        while i < p.len() && j < q.len() {
            match p[i].0.cmp(&q[j].0) {
                std::cmp::Ordering::Less => i += 1,
                std::cmp::Ordering::Greater => j += 1,
                std::cmp::Ordering::Equal => {
                    self.common.push((p[i].0, (p[i].1, q[j].1)));
                    i += 1;
                    j += 1;
                }
            }
        }
        // Terms visit in increasing order, so the first term of each group is its smallest.
        self.groups.clear();
        for &(term, key) in &self.common {
            self.groups.entry(key).or_insert((term, 0)).1 += 1;
        }
        self.merged.clear();
        for &(term, key) in &self.common {
            let (rep, size) = self.groups[&key];
            if size >= 2 {
                self.merged.push((term, rep));
            }
        }
        self.store_merged()
    }

    /// Transitive closure of both partitions' equalities.
    fn meet(&mut self, a: u32, b: u32) -> u32 {
        if a == EMPTY || a == b {
            return b;
        }
        if b == EMPTY {
            return a;
        }
        if !self.charge(self.len(a), self.len(b)) {
            return EMPTY;
        }
        self.classes.reset();
        self.classes.add(Self::slice(&self.data, &self.offsets, a));
        self.classes.add(Self::slice(&self.data, &self.offsets, b));
        self.store_classes()
    }

    fn store_classes(&mut self) -> u32 {
        self.classes.write(&mut self.merged);
        self.store_merged()
    }

    /// [`Self::part`] from fields, so a borrow of the parts leaves the scratch fields free.
    fn slice<'a>(data: &'a [(u32, u32)], offsets: &[u32], part: u32) -> &'a [(u32, u32)] {
        let part = part as usize;
        &data[offsets[part] as usize..offsets[part + 1] as usize]
    }
}

/// Union-find over DAG nodes whose roots are their classes' smallest members.
#[derive(Default)]
struct Classes {
    parent: Vec<u32>,
    stamp: Vec<u32>,
    epoch: u32,
    /// Nodes seen since the last reset.
    members: Vec<u32>,
}

impl Classes {
    fn reset(&mut self) {
        self.epoch = self.epoch.wrapping_add(1);
        if self.epoch == 0 {
            self.stamp.fill(0);
            self.epoch = 1;
        }
        self.members.clear();
    }

    fn len(&self) -> usize {
        self.members.len()
    }

    fn find(&mut self, mut x: u32) -> u32 {
        let index = x as usize;
        if index >= self.stamp.len() {
            self.stamp.resize(index + 1, 0);
            self.parent.resize(index + 1, 0);
        }
        if self.stamp[index] != self.epoch {
            self.stamp[index] = self.epoch;
            self.parent[index] = x;
            self.members.push(x);
        }
        while self.parent[x as usize] != x {
            let up = self.parent[self.parent[x as usize] as usize];
            self.parent[x as usize] = up;
            x = up;
        }
        x
    }

    fn add(&mut self, part: &[(u32, u32)]) {
        for &(term, rep) in part {
            let (x, y) = (self.find(term), self.find(rep));
            let (low, high) = if x < y { (x, y) } else { (y, x) };
            self.parent[high as usize] = low;
        }
    }

    /// The partition of the members, as [`Lattice`] stores one.
    fn write(&mut self, out: &mut Vec<(u32, u32)>) {
        self.members.sort_unstable();
        out.clear();
        for index in 0..self.members.len() {
            let term = self.members[index];
            out.push((term, self.find(term)));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::engine::dag::tests::dag_of;
    use crate::engine::normal::tests::Rng;

    fn learned(script: &str) -> Vec<(String, String)> {
        let dag = dag_of(script);
        let name = |id: u32| format!("{:?}", dag.node(id).term);
        let mut pairs: Vec<_> = implied_equalities(&dag)
            .into_iter()
            .map(|pair| {
                let (a, b) = pair.into_parts().0;
                (name(a), name(b))
            })
            .collect();
        pairs.sort();
        pairs
    }

    const DECLS: &str =
        "(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)\
                         (declare-const y U)(declare-const z U)(declare-const p Bool)";

    #[test]
    fn a_diamond_implies_its_end_points_equal() {
        let pairs = learned(&format!(
            "{DECLS}(assert (or (and (= a y) (= y b)) (and (= a z) (= z b))))"
        ));
        assert_eq!(pairs.len(), 1);
    }

    #[test]
    fn implied_equalities_carry_exact_root_provenance() {
        let dag = dag_of(&format!(
            "{DECLS}(assert (or (and (= a y) (= y b)) (and (= a z) (= z b))))\
             (assert (= b c))"
        ));
        let learned = implied_equalities(&dag);
        assert!(!learned.is_empty());
        for equality in learned {
            assert_eq!(
                equality.metadata().discipline(),
                PassDiscipline::SingleQuery
            );
            assert_eq!(
                equality.metadata().provenance(),
                dag.assertion_provenance(0)
            );
            assert!(equality
                .metadata()
                .single_query_key()
                .is_some_and(|query| query.assumptions().is_empty()));
        }
    }

    #[test]
    fn disjuncts_without_common_equalities_teach_nothing() {
        assert!(learned(&format!("{DECLS}(assert (or (= a b) (= a c)))")).is_empty());
        assert!(learned(&format!("{DECLS}(assert (or (= a b) p))")).is_empty());
    }

    #[test]
    fn conjunctions_close_transitively_and_negations_flip() {
        // Both disjuncts put a, b and c in one class: two equalities.
        let pairs = learned(&format!(
            "{DECLS}(assert (or (and (= a b) (= b c)) (not (or (not (= c a)) (not (= b a))))))"
        ));
        assert_eq!(pairs.len(), 2);
    }

    #[test]
    fn boolean_ite_and_implication_combine_their_operands() {
        let ite = learned(&format!(
            "{DECLS}(assert (ite p (and (= a y) (= y b)) (and (= a z) (= z b))))"
        ));
        assert_eq!(ite.len(), 1);
        // If a and b differ, a = c = b: contradiction, so a = b.
        let implies = learned(&format!(
            "{DECLS}(assert (=> (not (= a b)) (and (= a c) (= c b))))"
        ));
        assert_eq!(implies.len(), 1);
    }

    #[test]
    fn negated_conjunctions_of_equalities_teach_nothing() {
        assert!(learned(&format!("{DECLS}(assert (not (and (= a b) (= b c))))")).is_empty());
        assert!(learned(&format!("{DECLS}(assert (or (not (= a b)) (not (= a c))))")).is_empty());
    }

    const TERMS: u32 = 10;

    /// Whether `x` and `y` share a class of `part`; every term shares its own.
    fn related(part: &[(u32, u32)], x: u32, y: u32) -> bool {
        let rep = |term: u32| {
            part.iter()
                .find(|&&(member, _)| member == term)
                .map_or(term, |&(_, rep)| rep)
        };
        rep(x) == rep(y)
    }

    fn random_part(lattice: &mut Lattice, rng: &mut Rng) -> u32 {
        let mut part = EMPTY;
        for _ in 0..rng.below(4) {
            let terms: Vec<u32> = (0..2 + rng.below(3))
                .map(|_| rng.below(TERMS as usize) as u32)
                .collect();
            let class = lattice.class(&terms);
            part = lattice.meet(part, class);
        }
        part
    }

    #[test]
    fn meet_and_join_are_closure_and_intersection() {
        let mut rng = Rng::new(0xe9);
        let mut lattice = Lattice::new(usize::MAX, MAX_PART);
        for _ in 0..500 {
            let (a, b) = (
                random_part(&mut lattice, &mut rng),
                random_part(&mut lattice, &mut rng),
            );
            let meet = lattice.meet(a, b);
            let join = lattice.join(a, b);
            let (p, q) = (lattice.part(a).to_vec(), lattice.part(b).to_vec());
            let (m, j) = (lattice.part(meet).to_vec(), lattice.part(join).to_vec());
            for part in [&m, &j] {
                assert!(part.windows(2).all(|pair| pair[0].0 < pair[1].0));
                for &(term, rep) in part.iter() {
                    let members = part.iter().filter(|&&(_, other)| other == rep).count();
                    assert!(rep <= term && part.contains(&(rep, rep)) && members >= 2);
                }
            }
            for x in 0..TERMS {
                for y in 0..TERMS {
                    assert_eq!(
                        related(&j, x, y),
                        related(&p, x, y) && related(&q, x, y),
                        "join {p:?} {q:?}"
                    );
                }
            }
            // Closure: related in the meet exactly when a path of related pairs joins them.
            let mut reach: Vec<Vec<bool>> = (0..TERMS)
                .map(|x| {
                    (0..TERMS)
                        .map(|y| related(&p, x, y) || related(&q, x, y))
                        .collect()
                })
                .collect();
            for k in 0..TERMS as usize {
                for x in 0..TERMS as usize {
                    for y in 0..TERMS as usize {
                        reach[x][y] |= reach[x][k] && reach[k][y];
                    }
                }
            }
            for x in 0..TERMS {
                for y in 0..TERMS {
                    assert_eq!(
                        related(&m, x, y),
                        reach[x as usize][y as usize],
                        "meet {p:?} {q:?}"
                    );
                }
            }
        }
    }

    /// The folded meet with tight work budgets and part sizes, where results reset to empty.
    #[test]
    fn meet_all_equals_folded_meets_under_tight_limits() {
        let mut rng = Rng::new(0x7a1);
        for trial in 0..400 {
            let seed = rng.next();
            let budget = rng.below(80);
            let max_part = 2 + rng.below(8);
            let build = || {
                let mut rng = Rng::new(seed);
                let mut lattice = Lattice::new(usize::MAX, max_part);
                let parts: Vec<u32> = (0..2 + rng.below(6))
                    .map(|_| {
                        if rng.chance(20) {
                            EMPTY
                        } else {
                            random_part(&mut lattice, &mut rng)
                        }
                    })
                    .collect();
                lattice.budget = budget;
                lattice.work = 0;
                (lattice, parts)
            };
            let (mut folded, parts) = build();
            let mut expected = EMPTY;
            for &part in &parts {
                expected = folded.meet(expected, part);
            }
            let (mut incremental, parts) = build();
            let actual = incremental.meet_all(parts.iter().copied());
            assert_eq!(
                folded.part(expected),
                incremental.part(actual),
                "trial {trial}"
            );
            assert_eq!(folded.work, incremental.work, "trial {trial}");
            assert_eq!(expected == EMPTY, actual == EMPTY, "trial {trial}");
        }
    }
}
