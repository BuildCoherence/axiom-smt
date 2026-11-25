//! Symmetry breaking for QF_UF (Déharbe, Fontaine, Merz, Woltzenlogel Paleo, CADE 2011),
//! following Yices2's candidate selection and clause shape.

use std::cmp::Reverse;

use crate::term::Operator;

use super::artifact::{
    ArtifactMeta, DeclaredPass, Derived, PassDiscipline, SingleQueryKey, ValidityContext,
};
use super::dag::Dag;
use super::hash::FxHashMap;
use super::normal::{ConeMasks, Conjuncts, Exhausted, NId, NOp, Normal, Renaming};

/// Work limits; arena growth is in multiples of the DAG's node count.
#[derive(Clone, Copy, Debug)]
pub(crate) struct SymmetryBudget {
    /// Records whose invariance is checked.
    pub(crate) max_records: usize,
    pub(crate) record_growth: usize,
    pub(crate) total_growth: usize,
}

impl Default for SymmetryBudget {
    fn default() -> Self {
        SymmetryBudget {
            max_records: 64,
            record_growth: 8,
            total_growth: 32,
        }
    }
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(crate) struct SymmetryStats {
    /// Distinct constant sets of top-level range constraints.
    pub(crate) records: usize,
    pub(crate) checked: usize,
    pub(crate) invariant: usize,
    /// Records skipped for having more than [`ConeMasks::CAPACITY`] constants.
    pub(crate) oversized: usize,
    pub(crate) clauses: usize,
    pub(crate) exhausted: bool,
}

/// Clauses implied up to satisfiability; each lists `(term, constant)` DAG node pairs whose
/// equalities form a disjunction.
#[derive(Debug, Default)]
pub(crate) struct SymmetryBreaking {
    pub(crate) clauses: Vec<Derived<Vec<(u32, u32)>>>,
    pub(crate) stats: SymmetryStats,
}

impl DeclaredPass for SymmetryBreaking {
    const DISCIPLINE: PassDiscipline = PassDiscipline::SingleQuery;
}

/// Sound only if the DAG holds everything that constrains the solve: every derived clause
/// must be discarded with it, and unsat cores or proofs taken from it are invalid.
#[cfg(test)]
pub(crate) fn symmetry_breaking(dag: &Dag, budget: &SymmetryBudget) -> SymmetryBreaking {
    if !has_disjunction(dag) {
        return SymmetryBreaking::default();
    }
    let mut normal = Normal::build(dag);
    let mut conjuncts = normal.conjuncts(dag);
    break_symmetries(
        &mut normal,
        &mut conjuncts,
        dag.single_query_key(),
        dag.len(),
        budget,
    )
}

#[derive(Debug)]
#[cfg_attr(
    not(test),
    allow(
        dead_code,
        reason = "Planned consumer: the production checking certificate sink."
    )
)]
pub(crate) struct OrbitRestriction {
    pub(crate) position: u32,
    pub(crate) members: Vec<u32>,
    pub(crate) range: u32,
    pub(crate) fresh: u32,
}

fn restrictions<const DESCENDING: bool>(
    dag: &Dag,
    budget: &SymmetryBudget,
) -> (SymmetryBreaking, Vec<Option<OrbitRestriction>>) {
    if !has_disjunction(dag) {
        return (SymmetryBreaking::default(), Vec::new());
    }
    let mut normal = Normal::build(dag);
    let mut conjuncts = normal.conjuncts(dag);
    let mut witnesses = Vec::new();
    let mut previous_record = None;
    let mut position = 0;
    let breaking = break_symmetries_with::<DESCENDING>(
        &mut normal,
        &mut conjuncts,
        dag.single_query_key(),
        dag.len(),
        budget,
        &mut |normal: &Normal, conjuncts: &Conjuncts, constants: &[NId], term, fresh, record| {
            if previous_record != Some(record) {
                previous_record = Some(record);
                position = 0;
            }
            let witness = (|| {
                let range = conjuncts.as_slice().iter().find_map(|&formula| {
                    let (candidate, members) = range_constraint(normal, formula)?;
                    (candidate == term && members.iter().all(|member| constants.contains(member)))
                        .then(|| normal.rep(formula))
                        .flatten()
                })?;
                Some(OrbitRestriction {
                    position,
                    members: constants
                        .iter()
                        .map(|&member| normal.rep(member))
                        .collect::<Option<_>>()?,
                    range,
                    fresh: normal.rep(fresh)?,
                })
            })();
            witnesses.push(witness);
            position += 1;
        },
    );
    (breaking, witnesses)
}

/// As [`symmetry_breaking`] on prepared normal forms; adds the clauses to `conjuncts`.
#[cfg(test)]
pub(crate) fn break_symmetries(
    normal: &mut Normal,
    conjuncts: &mut Conjuncts,
    query_key: std::sync::Arc<SingleQueryKey>,
    dag_len: usize,
    budget: &SymmetryBudget,
) -> SymmetryBreaking {
    break_symmetries_with::<false>(
        normal,
        conjuncts,
        query_key,
        dag_len,
        budget,
        &mut |_, _, _, _, _, _| {},
    )
}

fn break_symmetries_with<const DESCENDING: bool>(
    normal: &mut Normal,
    conjuncts: &mut Conjuncts,
    query_key: std::sync::Arc<SingleQueryKey>,
    dag_len: usize,
    budget: &SymmetryBudget,
    emit: &mut impl FnMut(&Normal, &Conjuncts, &[NId], NId, NId, usize),
) -> SymmetryBreaking {
    let records = in_order::<DESCENDING>(collect_records(normal, conjuncts));
    let mut out = SymmetryBreaking::default();
    out.stats.records = records.len();
    if records.is_empty() {
        return out;
    }
    let consulted = conjuncts
        .composed_metadata()
        .expect("captured conjunct metadata is compatible")
        .expect("a symmetry record has a supporting conjunct");
    let metadata = ArtifactMeta::new(
        SymmetryBreaking::DISCIPLINE,
        consulted.provenance().clone(),
        ValidityContext::SingleQuery(query_key),
    )
    .expect("symmetry metadata has exact query validity");
    conjuncts.register_source(&metadata);
    let scale = dag_len.max(1);
    let total_limit = normal.len() + budget.total_growth * scale;
    let mut masks = ConeMasks::new();
    let mut renaming = Renaming::new();
    for (index, record) in records.iter().enumerate() {
        if record.constants.len() > ConeMasks::CAPACITY {
            out.stats.oversized += 1;
            continue;
        }
        if out.stats.checked == budget.max_records {
            break;
        }
        out.stats.checked += 1;
        let limit = total_limit.min(normal.len() + budget.record_growth * scale);
        masks.reset(&record.constants);
        match invariant(
            normal,
            conjuncts,
            &record.constants,
            &mut masks,
            &mut renaming,
            limit,
        ) {
            Ok(true) => {}
            Ok(false) => continue,
            Err(Exhausted) => {
                out.stats.exhausted = true;
                break;
            }
        }
        out.stats.invariant += 1;
        let mut candidates = record.terms.clone();
        for smaller in &records[index + 1..] {
            if subset::<DESCENDING>(&smaller.constants, &record.constants) {
                candidates.extend_from_slice(&smaller.terms);
            }
        }
        let broken = break_record(
            normal,
            conjuncts,
            &record.constants,
            candidates,
            &mut masks,
            limit,
            &metadata,
            &mut out.clauses,
            index,
            emit,
        );
        if broken.is_err() {
            out.stats.exhausted = true;
            break;
        }
    }
    out.stats.clauses = out.clauses.len();
    out
}

/// Only `or`, `=>` and a Boolean `ite` normalize to a disjunction; without one, no conjunct is a
/// range constraint.
fn has_disjunction(dag: &Dag) -> bool {
    (0..dag.len() as u32).any(|id| {
        let node = dag.node(id);
        match node.operator {
            Operator::Or | Operator::Implies => true,
            Operator::Ite => dag.boolean(id),
            _ => false,
        }
    })
}

struct Record {
    constants: Vec<NId>,
    terms: Vec<NId>,
}

/// One record per constant set, in first-occurrence order, stably sorted by size descending.
fn collect_records(normal: &Normal, conjuncts: &Conjuncts) -> Vec<Record> {
    let mut index: FxHashMap<Vec<NId>, usize> = FxHashMap::default();
    let mut records: Vec<Record> = Vec::new();
    for &formula in conjuncts.as_slice() {
        let Some((term, constants)) = range_constraint(normal, formula) else {
            continue;
        };
        let position = match index.get(&constants) {
            Some(&position) => position,
            None => {
                index.insert(constants.clone(), records.len());
                records.push(Record {
                    constants,
                    terms: Vec::new(),
                });
                records.len() - 1
            }
        };
        records[position].terms.push(term);
    }
    records.sort_by_key(|record| Reverse(record.constants.len()));
    records
}

/// `(or (= t c1) ... (= t ck))` with `k >= 2` distinct uninterpreted constants `ci`.
fn range_constraint(normal: &Normal, formula: NId) -> Option<(NId, Vec<NId>)> {
    if normal.op(formula) != NOp::Or {
        return None;
    }
    let mut pairs = Vec::with_capacity(normal.args(formula).len());
    for &disjunct in normal.args(formula) {
        if normal.op(disjunct) != NOp::Eq {
            return None;
        }
        let &[left, right] = normal.args(disjunct) else {
            return None;
        };
        if normal.boolean(left) {
            return None;
        }
        pairs.push((left, right));
    }
    let (first, second) = pairs[0];
    for term in [first, second] {
        if !pairs
            .iter()
            .all(|&(left, right)| left == term || right == term)
        {
            continue;
        }
        let mut constants: Vec<NId> = pairs
            .iter()
            .map(|&(left, right)| if left == term { right } else { left })
            .collect();
        constants.sort_unstable();
        constants.dedup();
        if constants.len() >= 2 && constants.iter().all(|&constant| normal.is_uconst(constant)) {
            return Some((term, constants));
        }
    }
    None
}

fn strict_subset(small: &[NId], large: &[NId]) -> bool {
    small.len() < large.len()
        && small
            .iter()
            .all(|member| large.binary_search(member).is_ok())
}

/// Invariance of all conjuncts under a transposition and a cycle, which generate every
/// permutation of `constants`.
fn invariant(
    normal: &mut Normal,
    conjuncts: &Conjuncts,
    constants: &[NId],
    masks: &mut ConeMasks,
    renaming: &mut Renaming,
    limit: usize,
) -> Result<bool, Exhausted> {
    let count = constants.len();
    let mut swap = constants.to_vec();
    swap.swap(0, 1);
    let cycle: Vec<NId> = (0..count)
        .map(|position| constants[(position + count - 1) % count])
        .collect();
    let permutations = if count == 2 {
        vec![swap]
    } else {
        vec![swap, cycle]
    };
    for images in &permutations {
        renaming.reset(images);
        for index in 0..conjuncts.len() {
            let formula = conjuncts.as_slice()[index];
            let image = normal.subst(formula, renaming, masks, limit)?;
            if !conjuncts.contains(image) {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

/// Yices2's greedy loop: each clause bounds one candidate term to the constants already used
/// plus one fresh constant absent from the term.
#[allow(
    clippy::too_many_arguments,
    reason = "Borrows independent normalization, budget, and artifact state for one greedy pass."
)]
fn break_record(
    normal: &mut Normal,
    conjuncts: &mut Conjuncts,
    constants: &[NId],
    mut candidates: Vec<NId>,
    masks: &mut ConeMasks,
    limit: usize,
    metadata: &ArtifactMeta,
    out: &mut Vec<Derived<Vec<(u32, u32)>>>,
    record: usize,
    emit: &mut impl FnMut(&Normal, &Conjuncts, &[NId], NId, NId, usize),
) -> Result<(), Exhausted> {
    let count = constants.len();
    let full = if count == 64 {
        u64::MAX
    } else {
        (1u64 << count) - 1
    };
    let mut available = full;
    let mut used: Vec<usize> = Vec::with_capacity(count);
    let mut cones: Vec<u64> = candidates
        .iter()
        .map(|&candidate| masks.mask(normal, candidate))
        .collect();
    let mut costs: Vec<u32> = cones
        .iter()
        .map(|cone| (cone & available).count_ones())
        .collect();
    while available != 0 && !candidates.is_empty() {
        let chosen = select(normal, &candidates, &costs);
        let term = candidates.swap_remove(chosen);
        let cone = cones.swap_remove(chosen);
        costs.swap_remove(chosen);
        let mut removed = cone & available;
        let fresh = (0..count).find(|&position| {
            (available & !removed) >> position & 1 == 1
                && !asserted_distinct(normal, conjuncts, term, constants[position])
        });
        let Some(fresh) = fresh else {
            continue;
        };
        removed |= 1 << fresh;
        available &= !removed;
        used.extend((0..count).filter(|&position| removed >> position & 1 == 1));
        if used.len() < count {
            let literals: Vec<NId> = used
                .iter()
                .map(|&position| normal.mk(NOp::Eq, &[term, constants[position]]))
                .collect();
            let clause = normal.mk(NOp::Or, &literals);
            if normal.len() > limit {
                return Err(Exhausted);
            }
            let pairs: Option<Vec<(u32, u32)>> = used
                .iter()
                .map(|&position| Some((normal.rep(term)?, normal.rep(constants[position])?)))
                .collect();
            if let Some(pairs) = pairs {
                if clause != NId::TRUE && conjuncts.insert(clause) {
                    emit(normal, conjuncts, constants, term, constants[fresh], record);
                    out.push(Derived::new(pairs, metadata.clone()));
                }
            }
        }
        for (cost, cone) in costs.iter_mut().zip(&cones) {
            *cost = (cone & available).count_ones();
        }
    }
    Ok(())
}

/// The first constant with minimum cost wins at once; otherwise the first term of minimum cost.
fn select(normal: &Normal, candidates: &[NId], costs: &[u32]) -> usize {
    let mut best = 0;
    let mut minimum = u32::MAX;
    for (index, (&candidate, &cost)) in candidates.iter().zip(costs).enumerate() {
        if cost <= minimum {
            if normal.is_uconst(candidate) {
                return index;
            }
            if cost < minimum {
                minimum = cost;
                best = index;
            }
        }
    }
    best
}

fn asserted_distinct(normal: &Normal, conjuncts: &Conjuncts, term: NId, constant: NId) -> bool {
    normal
        .find(NOp::Eq, &[term.min(constant), term.max(constant)])
        .and_then(|equality| normal.find(NOp::Not, &[equality]))
        .is_some_and(|negation| conjuncts.contains(negation))
}

/// The order in which a check takes the members of an orbit. Either order restricts the orbits
/// soundly; the restrictions of the two orders do not hold together. The pass takes the order as
/// a constant parameter, so that the ascending pass is compiled as the one pass was.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(crate) enum MemberOrder {
    #[default]
    Ascending,
    #[cfg_attr(
        not(test),
        allow(
            dead_code,
            reason = "The descending order is exercised before parallel session dispatch."
        )
    )]
    Descending,
}

impl MemberOrder {
    /// As [`symmetry_breaking`], with the members of each orbit in this order and with the
    /// witness of each clause: the orbit, the range constraint of the clause's term and the
    /// member the clause takes.
    pub(crate) fn orbit_restrictions(
        self,
        dag: &Dag,
        budget: &SymmetryBudget,
    ) -> (SymmetryBreaking, Vec<Option<OrbitRestriction>>) {
        match self {
            Self::Ascending => restrictions::<false>(dag, budget),
            Self::Descending => restrictions::<true>(dag, budget),
        }
    }
}

/// [`MemberOrder::orbit_restrictions`] in ascending order.
#[cfg(test)]
pub(crate) fn symmetry_breaking_with_witnesses(
    dag: &Dag,
    budget: &SymmetryBudget,
) -> (SymmetryBreaking, Vec<Option<OrbitRestriction>>) {
    MemberOrder::Ascending.orbit_restrictions(dag, budget)
}

/// The records with their sorted constants in the order of the check: descending when
/// `DESCENDING`.
fn in_order<const DESCENDING: bool>(mut records: Vec<Record>) -> Vec<Record> {
    if DESCENDING {
        for record in &mut records {
            record.constants.reverse();
        }
    }
    records
}

/// [`strict_subset`] for constants in the order of [`in_order`].
fn subset<const DESCENDING: bool>(small: &[NId], large: &[NId]) -> bool {
    if DESCENDING {
        small.len() < large.len() && small.iter().all(|member| large.contains(member))
    } else {
        strict_subset(small, large)
    }
}

#[cfg(test)]
mod tests {
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::sync::Mutex;
    use std::time::Instant;

    use super::*;
    use crate::engine::normal::tests::{
        connective, dag_of, names, prelude, random_formula, random_term, session_dags, Formula,
        Printer, Rng, UTerm,
    };
    use crate::term::{Declaration, Operator, Sort};

    enum Constraint {
        Holds,
        Literal { negated: bool },
        Clause(Vec<(u32, u32)>),
    }

    /// Depth-first enumeration of the values of the DAG's terms, sharing one table entry per
    /// function application and numbering values of each sort in order of first use.
    struct Search<'a> {
        dag: &'a Dag,
        domain: u32,
        values: Vec<u32>,
        tables: FxHashMap<(Declaration, Vec<u32>), u32>,
        checks: Vec<Vec<Constraint>>,
        sorts: Vec<Sort>,
        used: Vec<u32>,
    }

    impl Search<'_> {
        fn slot(&mut self, sort: Sort) -> usize {
            if let Some(slot) = self.sorts.iter().position(|&known| known == sort) {
                return slot;
            }
            self.sorts.push(sort);
            self.used.push(0);
            self.sorts.len() - 1
        }

        fn holds(&self, id: usize) -> bool {
            self.checks[id].iter().all(|check| match check {
                Constraint::Holds => self.values[id] == 1,
                Constraint::Literal { negated } => (self.values[id] == 1) != *negated,
                Constraint::Clause(pairs) => pairs.iter().any(|&(term, constant)| {
                    self.values[term as usize] == self.values[constant as usize]
                }),
            })
        }

        fn evaluate(&self, id: u32) -> u32 {
            let args: Vec<u32> = self
                .dag
                .args(id)
                .iter()
                .map(|&arg| self.values[arg as usize])
                .collect();
            connective(self.dag.node(id).operator, &args)
        }

        fn run(&mut self, id: usize) -> bool {
            if id == self.dag.len() {
                return true;
            }
            let node = self.dag.node(id as u32);
            let Operator::Apply(declaration) = node.operator else {
                self.values[id] = self.evaluate(id as u32);
                return self.holds(id) && self.run(id + 1);
            };
            let key = (
                declaration,
                self.dag
                    .args(id as u32)
                    .iter()
                    .map(|&arg| self.values[arg as usize])
                    .collect::<Vec<_>>(),
            );
            if let Some(&value) = self.tables.get(&key) {
                self.values[id] = value;
                return self.holds(id) && self.run(id + 1);
            }
            let slot = (!self.dag.boolean(id as u32)).then(|| self.slot(node.sort));
            let choices = slot.map_or(2, |slot| (self.used[slot] + 1).min(self.domain));
            for value in 0..choices {
                self.tables.insert(key.clone(), value);
                self.values[id] = value;
                let saved = slot.map(|slot| self.used[slot]);
                if let Some(slot) = slot {
                    self.used[slot] = self.used[slot].max(value + 1);
                }
                if self.holds(id) && self.run(id + 1) {
                    return true;
                }
                if let (Some(slot), Some(saved)) = (slot, saved) {
                    self.used[slot] = saved;
                }
            }
            self.tables.remove(&key);
            false
        }
    }

    /// Whether assertions, assumptions and `clauses` have a model in which every
    /// uninterpreted sort has at most `domain` elements.
    fn satisfiable(dag: &Dag, domain: u32, clauses: &[Vec<(u32, u32)>]) -> bool {
        let mut checks: Vec<Vec<Constraint>> = (0..dag.len()).map(|_| Vec::new()).collect();
        for &root in &dag.assertions {
            checks[root as usize].push(Constraint::Holds);
        }
        for &(atom, negated) in &dag.assumptions {
            checks[atom as usize].push(Constraint::Literal { negated });
        }
        for clause in clauses {
            let last = clause
                .iter()
                .map(|&(term, constant)| term.max(constant))
                .max();
            checks[last.expect("clauses are nonempty") as usize]
                .push(Constraint::Clause(clause.clone()));
        }
        Search {
            dag,
            domain,
            values: vec![0; dag.len()],
            tables: FxHashMap::default(),
            checks,
            sorts: Vec::new(),
            used: Vec::new(),
        }
        .run(0)
    }

    fn assert_equisatisfiable(dag: &Dag, clauses: &[Vec<(u32, u32)>], domains: u32, script: &str) {
        for domain in 1..=domains {
            assert_eq!(
                satisfiable(dag, domain, &[]),
                satisfiable(dag, domain, clauses),
                "domain {domain}, clauses {clauses:?}\n{script}"
            );
        }
    }

    fn clause_values(clauses: &[Derived<Vec<(u32, u32)>>]) -> Vec<Vec<(u32, u32)>> {
        clauses
            .iter()
            .map(|clause| clause.value().clone())
            .collect()
    }

    fn permutations(count: usize) -> Vec<Vec<usize>> {
        if count == 0 {
            return vec![Vec::new()];
        }
        let mut out = Vec::new();
        for smaller in permutations(count - 1) {
            for position in 0..count {
                let mut next = smaller.clone();
                next.insert(position, count - 1);
                out.push(next);
            }
        }
        out
    }

    fn range(printer: &mut Printer<'_>, term: &UTerm, members: &[usize]) -> String {
        let disjuncts = members
            .iter()
            .map(|&member| {
                let args = vec![printer.term(term), printer.term(&UTerm::Constant(member))];
                printer.commutative("=", args)
            })
            .collect();
        printer.junction("or", disjuncts)
    }

    fn script(prelude: String, mut assertions: Vec<String>, rng: &mut Rng) -> String {
        rng.shuffle(&mut assertions);
        let mut script = prelude;
        for assertion in assertions {
            script.push_str(&format!("(assert {assertion})\n"));
        }
        script.push_str("(check-sat)\n");
        script
    }

    fn constants_of(term: &UTerm, out: &mut Vec<usize>) {
        match term {
            UTerm::Constant(index) if !out.contains(index) => out.push(*index),
            UTerm::Constant(_) | UTerm::Extra | UTerm::Ite(..) => {}
            UTerm::F(left, right) => {
                constants_of(left, out);
                constants_of(right, out);
            }
            UTerm::G(arg) => constants_of(arg, out),
        }
    }

    /// `q => t != c` for each constant `c` inside `t`; not a top-level disequality.
    fn guard(term: &UTerm) -> Option<Formula> {
        let mut inside = Vec::new();
        constants_of(term, &mut inside);
        let mut disequalities: Vec<Formula> = inside
            .into_iter()
            .map(|index| Formula::Distinct(vec![term.clone(), UTerm::Constant(index)]))
            .collect();
        let body = match disequalities.len() {
            0 => return None,
            1 => disequalities.remove(0),
            _ => Formula::And(disequalities),
        };
        Some(Formula::Implies(Box::new(Formula::Q), Box::new(body)))
    }

    /// `G` and range constraints under every permutation of `c0..`, each image scrambled.
    fn symmetric_problem(rng: &mut Rng, count: usize) -> String {
        let formula = random_formula(rng, count, 2);
        let pair = |left, right| {
            UTerm::F(
                Box::new(UTerm::Constant(left)),
                Box::new(UTerm::Constant(right)),
            )
        };
        let mut ranged = vec![pair(0, count - 1)];
        if rng.chance(50) {
            ranged.push(UTerm::Extra);
        }
        if rng.chance(50) {
            ranged.push(UTerm::G(Box::new(UTerm::Constant(0))));
        }
        if rng.chance(30) {
            ranged.push(random_term(rng, count, 2));
        }
        let guards: Vec<Formula> = if rng.chance(50) {
            ranged.iter().filter_map(guard).collect()
        } else {
            Vec::new()
        };
        let halves = rng.chance(30).then(|| random_term(rng, count, 1));
        let everyone: Vec<usize> = (0..count).collect();
        let mut assertions = Vec::new();
        for permutation in permutations(count) {
            let names: Vec<String> = permutation
                .iter()
                .map(|index| format!("c{index}"))
                .collect();
            let mut scramble = Rng::new(rng.next());
            let mut printer = Printer {
                names: &names,
                scramble: Some(&mut scramble),
            };
            assertions.push(printer.formula(&formula));
            for term in &ranged {
                assertions.push(range(&mut printer, term, &everyone));
            }
            for guard in &guards {
                assertions.push(printer.formula(guard));
            }
            if let Some(term) = &halves {
                assertions.push(range(&mut printer, term, &[0, 1]));
            }
        }
        if !guards.is_empty() && rng.chance(80) {
            assertions.push("q".to_string());
        }
        if rng.chance(50) {
            let mut constants = names(count);
            rng.shuffle(&mut constants);
            assertions.push(format!("(distinct {})", constants.join(" ")));
        }
        script(prelude(count), assertions, rng)
    }

    /// `G`, a range constraint, and a chain through `Q` and `h` that only the identity fixes.
    fn asymmetric_problem(rng: &mut Rng, count: usize) -> String {
        let names = names(count);
        let mut scramble = Rng::new(rng.next());
        let mut printer = Printer {
            names: &names,
            scramble: Some(&mut scramble),
        };
        let everyone: Vec<usize> = (0..count).collect();
        let formula = random_formula(rng, count, 2);
        let ranged = UTerm::F(
            Box::new(UTerm::Constant(0)),
            Box::new(UTerm::Constant(count - 1)),
        );
        let mut assertions = vec![
            printer.formula(&formula),
            range(&mut printer, &ranged, &everyone),
            "(Q c0)".to_string(),
        ];
        for index in 1..count {
            assertions.push(format!("(= (h c{index}) c{})", index - 1));
        }
        script(prelude(count) + "(declare-fun h (U) U)\n", assertions, rng)
    }

    #[test]
    fn symmetric_problems_stay_equisatisfiable() {
        let mut rng = Rng::new(0x5eed);
        let mut broken = 0;
        let trials = 400;
        for trial in 0..trials {
            let count = if trial % 10 == 9 { 4 } else { 2 + trial % 2 };
            let script = symmetric_problem(&mut rng, count);
            let dag = dag_of(&script);
            let result = symmetry_breaking(&dag, &SymmetryBudget::default());
            assert!(result.stats.invariant >= 1, "{:?}\n{script}", result.stats);
            broken += usize::from(!result.clauses.is_empty());
            assert_equisatisfiable(
                &dag,
                &clause_values(&result.clauses),
                count.min(3) as u32,
                &script,
            );
        }
        assert!(
            2 * broken >= trials,
            "only {broken} of {trials} trials broke symmetry"
        );
    }

    #[test]
    fn asymmetric_problems_have_no_invariant_record() {
        let mut rng = Rng::new(0xa5);
        for trial in 0..100 {
            let count = 2 + trial % 3;
            let script = asymmetric_problem(&mut rng, count);
            let dag = dag_of(&script);
            let result = symmetry_breaking(&dag, &SymmetryBudget::default());
            assert!(result.stats.records >= 1, "{script}");
            assert_eq!(result.stats.invariant, 0, "{script}");
            assert!(result.clauses.is_empty());
        }
    }

    #[test]
    fn small_symmetric_problem_gets_one_binary_clause() {
        let script = "(declare-sort U 0)(declare-fun a () U)(declare-fun b () U)\
             (declare-fun c () U)(declare-fun op (U U) U)\
             (assert (distinct a b c))\
             (assert (or (= (op a a) a) (= b (op a a)) (= (op a a) c)))\
             (assert (or (= (op b b) b) (= (op b b) c) (= a (op b b))))\
             (assert (or (= c (op c c)) (= (op c c) a) (= (op c c) b)))\
             (assert (not (= (op a a) a)))(assert (not (= b (op b b))))(assert (not (= (op c c) c)))\
             (check-sat)";
        let dag = dag_of(script);
        let result = symmetry_breaking(&dag, &SymmetryBudget::default());
        assert_eq!(
            (result.stats.records, result.stats.invariant),
            (1, 1),
            "{:?}",
            result.stats
        );
        let sizes: Vec<usize> = result
            .clauses
            .iter()
            .map(|clause| clause.value().len())
            .collect();
        assert_eq!(sizes, [2]);
        assert_equisatisfiable(&dag, &clause_values(&result.clauses), 3, script);
    }

    /// The breaker's only clause for the record is `(= a c1)`, the user's own conjunct; it must
    /// not be re-recorded as a derived clause that is discarded at query end.
    #[test]
    fn asserted_breaking_clause_is_not_recorded_as_derived() {
        let script = "(declare-sort U 0)(declare-fun a () U)(declare-fun c1 () U)\
             (declare-fun c2 () U)\
             (assert (or (= a c1) (= a c2)))\
             (assert (= a c1))(assert (= a c2))\
             (check-sat)";
        let dag = dag_of(script);
        let result = symmetry_breaking(&dag, &SymmetryBudget::default());
        assert_eq!(
            (result.stats.records, result.stats.invariant),
            (1, 1),
            "{:?}",
            result.stats
        );
        assert!(result.clauses.is_empty(), "{:?}", result.stats);
    }

    /// A record's candidates can include one of its own constants, via a strict subset record
    /// named by a range constraint over that constant; the disjunction built over the used
    /// positions then folds to true and must not be emitted or recorded.
    #[test]
    fn true_breaking_clause_is_not_recorded_as_derived() {
        let script = "(declare-sort U 0)(declare-const a U)(declare-const b U)\
             (declare-const c U)(declare-fun f (U) U)\
             (assert (or (= (f a) a) (= (f a) b) (= (f a) c)))\
             (assert (or (= (f b) b) (= (f b) a) (= (f b) c)))\
             (assert (or (= (f c) c) (= (f c) a) (= (f c) b)))\
             (assert (or (= a b) (= a c)))(assert (or (= b a) (= b c)))\
             (assert (or (= c a) (= c b)))(check-sat)";
        let dag = dag_of(script);
        let result = symmetry_breaking(&dag, &SymmetryBudget::default());
        assert_eq!(
            (result.stats.records, result.stats.invariant),
            (4, 3),
            "{:?}",
            result.stats
        );
        assert_eq!(result.clauses.len(), 2, "{:?}", result.stats);
        let mut normal = Normal::build(&dag);
        for clause in &result.clauses {
            let literals: Vec<NId> = clause
                .value()
                .iter()
                .map(|&(term, constant)| {
                    normal.mk(
                        NOp::Eq,
                        &[
                            normal.of(term).expect("a clause node is not inlined"),
                            normal.of(constant).expect("a clause node is not inlined"),
                        ],
                    )
                })
                .collect();
            assert_ne!(normal.mk(NOp::Or, &literals), NId::TRUE, "{script}");
        }
    }

    /// Yices 2.7.0 answers `unsat` here: it breaks the symmetry of the assertions alone and
    /// emits `(= x a)`, which contradicts the assumption `(= x c)`.
    #[test]
    fn assumptions_take_part_in_invariance() {
        let script = "(declare-sort U 0)(declare-fun a () U)(declare-fun b () U)\
             (declare-fun c () U)(declare-fun x () U)(define-fun n1 () Bool (= x c))\
             (assert (distinct a b c))(assert (or (= x a) (= x b) (= x c)))\
             (assert (or n1 (= a a)))\
             (check-sat)(check-sat-assuming (n1))";
        let (_, dags) = session_dags(script.as_bytes(), false).unwrap();
        let [plain, assuming] = &dags[..] else {
            panic!("two checks expected");
        };
        assert_eq!(assuming.assumptions.len(), 1);
        let unassumed = symmetry_breaking(plain, &SymmetryBudget::default());
        let assumed = symmetry_breaking(assuming, &SymmetryBudget::default());
        assert_eq!(unassumed.clauses.len(), 1, "{:?}", unassumed.stats);
        assert_eq!(assumed.stats.invariant, 0, "{:?}", assumed.stats);
        assert!(satisfiable(assuming, 3, &clause_values(&assumed.clauses)));
        let node_of = |id: u32| {
            (0..assuming.len() as u32)
                .find(|&candidate| assuming.node(candidate).term == plain.node(id).term)
                .unwrap()
        };
        let transplanted: Vec<Vec<(u32, u32)>> = unassumed
            .clauses
            .iter()
            .map(|clause| {
                clause
                    .value()
                    .iter()
                    .map(|&(t, c)| (node_of(t), node_of(c)))
                    .collect()
            })
            .collect();
        assert!(!satisfiable(assuming, 3, &transplanted));
    }

    #[test]
    fn exhausted_budget_keeps_emitted_clauses_sound() {
        let mut rng = Rng::new(0xb0d6e7);
        let mut exhausted = 0;
        for trial in 0..20 {
            let script = symmetric_problem(&mut rng, 3);
            let dag = dag_of(&script);
            let budget = SymmetryBudget {
                max_records: 1 + trial % 3,
                record_growth: 0,
                total_growth: 0,
            };
            let result = symmetry_breaking(&dag, &budget);
            exhausted += usize::from(result.stats.exhausted);
            assert_equisatisfiable(&dag, &clause_values(&result.clauses), 3, &script);
        }
        assert!(exhausted > 0);
    }

    #[test]
    fn symmetry_artifacts_carry_all_assertions_and_exact_assumption_context() {
        let script = "(declare-sort U 0)(declare-const a U)(declare-const b U)\
             (declare-const c U)(declare-const x U)(declare-const p Bool)(declare-const q Bool)\
             (assert (distinct a b c))(assert (or (= x a) (= x b) (= x c)))\
             (check-sat-assuming (p (not q)))";
        let (_, mut dags) = session_dags(script.as_bytes(), true).unwrap();
        let dag = dags.remove(0);
        let expected = dag
            .assertion_provenance(0)
            .union(dag.assertion_provenance(1))
            .unwrap();
        let result = symmetry_breaking(&dag, &SymmetryBudget::default());
        assert!(!result.clauses.is_empty(), "{:?}", result.stats);
        for clause in result.clauses {
            let metadata = clause.metadata();
            assert_eq!(metadata.discipline(), PassDiscipline::SingleQuery);
            assert_eq!(metadata.provenance(), &expected);
            let assumptions = metadata.single_query_key().unwrap().assumptions();
            assert_eq!(assumptions.len(), 2);
            assert_eq!(
                assumptions
                    .iter()
                    .map(|assumption| (assumption.ordinal, assumption.negated))
                    .collect::<Vec<_>>(),
                [(0, false), (1, true)]
            );
            for (assumption, &(term, atom)) in assumptions.iter().zip(&dag.assumption_terms) {
                assert_eq!(assumption.term, dag.ir_id(term));
                assert_eq!(assumption.atom, dag.ir_id(atom));
            }
        }
    }

    #[test]
    fn symmetry_metadata_fold_reuses_wide_support_with_logarithmic_membership_work() {
        let count: usize = 1024;
        let mut script = String::from(
            "(declare-sort U 0)(declare-const p Bool)\
             (declare-const a U)(declare-const b U)\
             (declare-const c U)(declare-const d U)",
        );
        for index in 0..count {
            let (left, right) = if index % 2 == 0 {
                ("a", "b")
            } else {
                ("c", "d")
            };
            script.push_str(&format!(
                "(declare-const x{index} U)\
                 (assert (and p (or (= x{index} {left}) (= x{index} {right}))))",
            ));
        }
        script.push_str("(check-sat)");
        let dag = dag_of(&script);
        let mut normal = Normal::build(&dag);
        let mut conjuncts = normal.conjuncts(&dag);
        let wide = conjuncts
            .composed_metadata()
            .unwrap()
            .expect("a conjunct exists")
            .provenance()
            .clone();
        assert_eq!(wide.as_slice().len(), count);
        super::super::artifact::take_composition_work();
        let result = break_symmetries(
            &mut normal,
            &mut conjuncts,
            dag.single_query_key(),
            dag.len(),
            &SymmetryBudget::default(),
        );
        let work = super::super::artifact::take_composition_work();
        assert_eq!(result.stats.records, 2);
        assert_eq!(result.stats.invariant, 2);
        assert_eq!(result.clauses.len(), 2);
        assert_eq!(work.compositions, count - 1);
        assert_eq!(work.merged_ids, 0);
        assert!(work.membership_comparisons > 0);
        assert!(work.membership_comparisons <= count * (count.ilog2() as usize + 2));
        for clause in result.clauses {
            assert_eq!(clause.metadata().provenance(), &wide);
            assert_eq!(clause.metadata().discipline(), PassDiscipline::SingleQuery);
            assert_eq!(
                clause.metadata().single_query_key(),
                Some(dag.single_query_key().as_ref())
            );
        }
    }

    #[test]
    fn symmetry_conjuncts_keep_their_own_source_record() {
        let script = "(declare-sort U 0)(declare-const a U)(declare-const b U)\
             (declare-const c U)(declare-const x U)\
             (assert (distinct a b c))(assert (or (= x a) (= x b) (= x c)))\
             (check-sat)";
        let dag = dag_of(script);
        let mut normal = Normal::build(&dag);
        let mut conjuncts = normal.conjuncts(&dag);
        let before = conjuncts.as_slice().to_vec();
        assert_ne!(
            conjuncts
                .composed_metadata()
                .unwrap()
                .expect("a conjunct exists")
                .discipline(),
            PassDiscipline::SingleQuery,
            "the first source must differ from the symmetry record"
        );
        let result = break_symmetries(
            &mut normal,
            &mut conjuncts,
            dag.single_query_key(),
            dag.len(),
            &SymmetryBudget::default(),
        );
        assert!(!result.clauses.is_empty(), "{:?}", result.stats);
        let symmetry: Vec<NId> = conjuncts
            .as_slice()
            .iter()
            .copied()
            .filter(|id| !before.contains(id))
            .collect();
        assert!(!symmetry.is_empty());
        let folded = conjuncts
            .composed_metadata()
            .unwrap()
            .expect("a conjunct exists");
        assert_eq!(
            folded.discipline(),
            PassDiscipline::SingleQuery,
            "the fold over all conjuncts must reflect the symmetry record"
        );
    }

    struct Survey {
        path: String,
        nodes: usize,
        stats: SymmetryStats,
        parse_ms: f64,
        pass_ms: f64,
        error: Option<String>,
    }

    fn survey(root: &str, path: &str) -> Survey {
        let mut out = Survey {
            path: path.to_string(),
            nodes: 0,
            stats: SymmetryStats::default(),
            parse_ms: 0.0,
            pass_ms: 0.0,
            error: None,
        };
        let started = Instant::now();
        let parsed = std::fs::read(format!("{root}/{path}"))
            .map_err(|error| error.to_string())
            .and_then(|bytes| session_dags(&bytes, true));
        out.parse_ms = started.elapsed().as_secs_f64() * 1e3;
        match parsed {
            Ok((_, dags)) => {
                let started = Instant::now();
                let result = symmetry_breaking(&dags[0], &SymmetryBudget::default());
                out.pass_ms = started.elapsed().as_secs_f64() * 1e3;
                out.nodes = dags[0].len();
                out.stats = result.stats;
            }
            Err(error) => out.error = Some(error),
        }
        out
    }

    fn family(path: &str) -> String {
        let mut parts = path.split('/');
        let first = parts.next().unwrap_or_default();
        match (first, parts.next()) {
            ("QG-classification", Some(second)) => format!("{first}/{second}"),
            _ => first.to_string(),
        }
    }

    /// `x` ranges over four constants and `y` over each three of them: the orbit of the four is
    /// restricted through `x`, then through `y`, whose ranges are strict subsets.
    const NESTED_RANGES: &str = "(declare-sort U 0)(declare-fun a () U)(declare-fun b () U)\
         (declare-fun c () U)(declare-fun d () U)(declare-fun x () U)(declare-fun y () U)\
         (assert (or (= x a) (= x b) (= x c) (= x d)))\
         (assert (or (= y a) (= y b) (= y c)))(assert (or (= y a) (= y b) (= y d)))\
         (assert (or (= y a) (= y c) (= y d)))(assert (or (= y b) (= y c) (= y d)))\
         (check-sat)";

    #[test]
    fn descending_order_restricts_an_orbit_from_its_last_member() {
        let dag = dag_of(NESTED_RANGES);
        let budget = SymmetryBudget::default();
        let (ascending, first) = MemberOrder::Ascending.orbit_restrictions(&dag, &budget);
        let (descending, last) = MemberOrder::Descending.orbit_restrictions(&dag, &budget);
        let members = first[0].as_ref().unwrap().members.clone();
        let &[m0, m1, m2, m3] = &members[..] else {
            panic!("the orbit has four members: {members:?}");
        };
        let clauses = clause_values(&ascending.clauses);
        let (x, y) = (clauses[0][0].0, clauses[1][0].0);
        assert_ne!(x, y);
        assert_eq!(clauses, [vec![(x, m0)], vec![(y, m0), (y, m1)]]);
        assert_eq!(
            clause_values(&descending.clauses),
            [vec![(x, m3)], vec![(y, m3), (y, m2)]]
        );
        for (witnesses, order, fresh) in [
            (&first, [m0, m1, m2, m3], [m0, m1]),
            (&last, [m3, m2, m1, m0], [m3, m2]),
        ] {
            let witnesses: Vec<_> = witnesses.iter().flatten().collect();
            assert_eq!(witnesses.len(), 2);
            for (position, witness) in witnesses.into_iter().enumerate() {
                assert_eq!(witness.position, position as u32);
                assert_eq!(witness.members, order);
                assert_eq!(witness.fresh, fresh[position]);
            }
        }
        for restricted in [&ascending, &descending] {
            assert_equisatisfiable(&dag, &clause_values(&restricted.clauses), 4, NESTED_RANGES);
        }
    }

    #[test]
    fn either_member_order_keeps_symmetric_problems_equisatisfiable() {
        let mut rng = Rng::new(0x5eed);
        let budget = SymmetryBudget::default();
        let (mut broken, mut differing) = (0, 0);
        let trials = 120;
        for trial in 0..trials {
            let count = if trial % 10 == 9 { 4 } else { 2 + trial % 2 };
            let script = symmetric_problem(&mut rng, count);
            let dag = dag_of(&script);
            let plain = clause_values(&symmetry_breaking(&dag, &budget).clauses);
            let (ascending, _) = MemberOrder::Ascending.orbit_restrictions(&dag, &budget);
            assert_eq!(clause_values(&ascending.clauses), plain, "{script}");
            let (descending, witnesses) = MemberOrder::Descending.orbit_restrictions(&dag, &budget);
            assert_eq!(witnesses.len(), descending.clauses.len(), "{script}");
            let descending = clause_values(&descending.clauses);
            broken += usize::from(!descending.is_empty());
            differing += usize::from(descending != plain);
            assert_equisatisfiable(&dag, &descending, count.min(3) as u32, &script);
        }
        assert!(
            2 * broken >= trials,
            "only {broken} of {trials} trials broke symmetry"
        );
        assert!(
            2 * differing >= broken,
            "the orders differ on only {differing} of {broken} trials"
        );
    }

    #[test]
    fn subset_of_descending_constants_is_strict() {
        let dag = dag_of(NESTED_RANGES);
        let mut normal = Normal::build(&dag);
        let conjuncts = normal.conjuncts(&dag);
        let sorted = collect_records(&normal, &conjuncts);
        let reversed = in_order::<true>(collect_records(&normal, &conjuncts));
        assert_eq!(sorted.len(), 5);
        for (sorted, reversed) in sorted.iter().zip(&reversed) {
            assert!(sorted.constants.is_sorted());
            assert!(reversed.constants.iter().rev().eq(&sorted.constants));
        }
        let kept = in_order::<false>(collect_records(&normal, &conjuncts));
        assert!(kept
            .iter()
            .zip(&sorted)
            .all(|(kept, sorted)| kept.constants == sorted.constants));
        let (four, three, other) = (
            &reversed[0].constants,
            &reversed[1].constants,
            &reversed[2].constants,
        );
        assert!(subset::<true>(three, four));
        assert!(!subset::<true>(four, three));
        assert!(!subset::<true>(four, four));
        assert!(!subset::<true>(three, other));
        // A shorter slice with one member outside the longer slice is no subset of it.
        let outside = *other.iter().find(|member| !three.contains(member)).unwrap();
        assert!(!subset::<true>(&[three[0], outside], three));
        // The search of the ascending order does not find the members of a descending slice.
        assert!(!subset::<false>(three, four));
        assert!(subset::<false>(&sorted[1].constants, &sorted[0].constants));
    }

    /// Detection counts and pass times over a benchmark list: `AXIOM_SB_ROOT` is the `QF_UF`
    /// directory; `AXIOM_SB_LIST` defaults to the 2026 competition set; `AXIOM_SB_OUT` names a
    /// TSV report.
    #[test]
    #[ignore = "needs the SMT-LIB QF_UF corpus under AXIOM_SB_ROOT"]
    fn corpus_detection() {
        let Ok(root) = std::env::var("AXIOM_SB_ROOT") else {
            eprintln!("AXIOM_SB_ROOT is unset");
            return;
        };
        let list = std::env::var("AXIOM_SB_LIST")
            .unwrap_or_else(|_| "tools/bench/sets/comp2026.txt".to_string());
        let paths: Vec<String> = std::fs::read_to_string(&list)
            .unwrap()
            .lines()
            .map(str::trim)
            .filter(|path| {
                !path.is_empty() && std::path::Path::new(&format!("{root}/{path}")).exists()
            })
            .map(str::to_string)
            .collect();
        let next = AtomicUsize::new(0);
        let results = Mutex::new(Vec::new());
        let workers = std::thread::available_parallelism().map_or(4, |count| count.get().min(24));
        std::thread::scope(|scope| {
            for _ in 0..workers {
                std::thread::Builder::new()
                    .stack_size(512 << 20)
                    .spawn_scoped(scope, || loop {
                        let index = next.fetch_add(1, Ordering::Relaxed);
                        let Some(path) = paths.get(index) else {
                            break;
                        };
                        let result = survey(&root, path);
                        results.lock().unwrap().push(result);
                    })
                    .unwrap();
            }
        });
        let mut results = results.into_inner().unwrap();
        results.sort_by(|left, right| left.path.cmp(&right.path));
        let mut families: std::collections::BTreeMap<String, [usize; 4]> = Default::default();
        for result in &results {
            let entry = families.entry(family(&result.path)).or_default();
            entry[0] += 1;
            entry[1] += usize::from(result.stats.clauses > 0);
            entry[2] += usize::from(result.error.is_some());
            entry[3] += usize::from(result.stats.exhausted);
        }
        eprintln!("family\tfiles\twith_clauses\terrors\texhausted");
        for (name, [files, broken, errors, exhausted]) in &families {
            eprintln!("{name}\t{files}\t{broken}\t{errors}\t{exhausted}");
        }
        let total: usize = results
            .iter()
            .filter(|result| result.stats.clauses > 0)
            .count();
        eprintln!("total\t{}\t{total}", results.len());
        let mut largest: Vec<&Survey> = results.iter().collect();
        largest.sort_by_key(|result| Reverse(result.nodes));
        eprintln!(
            "largest: path\tdag_nodes\tparse_ms\tpass_ms\trecords\tchecked\tinvariant\tclauses"
        );
        for result in largest.iter().take(10) {
            eprintln!(
                "{}\t{}\t{:.0}\t{:.1}\t{}\t{}\t{}\t{}",
                result.path,
                result.nodes,
                result.parse_ms,
                result.pass_ms,
                result.stats.records,
                result.stats.checked,
                result.stats.invariant,
                result.stats.clauses
            );
        }
        let slowest = results
            .iter()
            .map(|result| result.pass_ms)
            .fold(0.0, f64::max);
        eprintln!("slowest pass ms\t{slowest:.1}");
        if let Ok(out) = std::env::var("AXIOM_SB_OUT") {
            let mut report = String::from(
                "path\tdag_nodes\trecords\tchecked\tinvariant\toversized\tclauses\texhausted\tparse_ms\tpass_ms\terror\n",
            );
            for result in &results {
                let stats = result.stats;
                report.push_str(&format!(
                    "{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{:.1}\t{:.2}\t{}\n",
                    result.path,
                    result.nodes,
                    stats.records,
                    stats.checked,
                    stats.invariant,
                    stats.oversized,
                    stats.clauses,
                    stats.exhausted,
                    result.parse_ms,
                    result.pass_ms,
                    result.error.as_deref().unwrap_or("")
                ));
            }
            std::fs::write(out, report).unwrap();
        }
    }
}
