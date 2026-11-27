use super::*;
use crate::certify::{
    TransientCertificateSink, TransientEvidence, TransientPayload, TransientSite,
};
use crate::engine::lit::LBool;
use crate::engine::sat::{SolveResult, Solver};
use crate::engine::theory::TheoryRequests;

const QUICK_SEEDS: u64 = 32;
const LONG_SEEDS: u64 = 20_000;
const HISTORY_STEPS: usize = 96;
const CONSTANTS: usize = 4;
const APPLICATIONS: usize = 12;
const ATOMS: usize = 32;

struct Rng(u64);

impl Rng {
    fn new(seed: u64) -> Self {
        Self(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1)
    }

    fn pick(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0 as usize % n
    }
}

#[derive(Clone, Debug)]
struct Term {
    func: u32,
    args: Vec<usize>,
}

#[derive(Clone, Debug, Default)]
struct Problem {
    terms: Vec<Term>,
    atoms: Vec<(usize, usize)>,
}

impl Problem {
    fn app(&mut self, func: u32, args: &[usize]) -> usize {
        let id = self.terms.len();
        self.terms.push(Term {
            func,
            args: args.to_vec(),
        });
        id
    }

    fn atom(&mut self, a: usize, b: usize) -> Lit {
        let var = Var(self.atoms.len() as u32);
        self.atoms.push((a, b));
        var.pos()
    }

    fn euf(&self) -> Euf {
        let mut euf = Euf::new();
        let mut nodes = Vec::new();
        for term in &self.terms {
            let args: Vec<_> = term.args.iter().map(|&a| nodes[a]).collect();
            nodes.push(euf.app(FuncId(term.func), &args));
        }
        for (v, &(a, b)) in self.atoms.iter().enumerate() {
            euf.register_eq(Var(v as u32), nodes[a], nodes[b]);
        }
        euf
    }

    // Class labels deliberately avoid the producer's signatures, proof forest, and union-find.
    fn closure(&self, premises: &[Lit]) -> Vec<usize> {
        let mut classes: Vec<_> = (0..self.terms.len()).collect();
        for &lit in premises {
            if !lit.is_negated() {
                let (a, b) = self.atoms[lit.var().index()];
                join(&mut classes, a, b);
            }
        }
        loop {
            let mut changed = false;
            for (a, x) in self.terms.iter().enumerate() {
                for (b, y) in self.terms[..a].iter().enumerate() {
                    if x.func == y.func
                        && x.args.len() == y.args.len()
                        && x.args
                            .iter()
                            .zip(&y.args)
                            .all(|(&i, &j)| classes[i] == classes[j])
                    {
                        changed |= join(&mut classes, a, b);
                    }
                }
            }
            if !changed {
                return classes;
            }
        }
    }

    fn inconsistent(&self, premises: &[Lit]) -> bool {
        let classes = self.closure(premises);
        premises.iter().any(|lit| {
            let (a, b) = self.atoms[lit.var().index()];
            lit.is_negated() && classes[a] == classes[b]
        })
    }

    fn entails(&self, premises: &[Lit], conclusion: Lit) -> bool {
        let mut complement = premises.to_vec();
        complement.push(!conclusion);
        self.inconsistent(&complement)
    }
}

fn join(classes: &mut [usize], a: usize, b: usize) -> bool {
    let (from, to) = (classes[a], classes[b]);
    if from == to {
        return false;
    }
    for label in classes {
        if *label == from {
            *label = to;
        }
    }
    true
}

#[derive(Clone, Debug)]
struct Failure {
    site: &'static str,
    conclusion: Option<Lit>,
    antecedents: Vec<Lit>,
}

impl std::fmt::Display for Failure {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "{}: {:?} from {:?}",
            self.site, self.conclusion, self.antecedents
        )
    }
}

#[derive(Clone, Copy, Debug)]
enum Action {
    Decide(usize, bool, usize),
    Pop(usize),
    Explain(usize),
}

#[derive(Clone, Debug)]
struct History {
    problem: Problem,
    actions: Vec<Action>,
}

#[derive(Default, Debug)]
struct Counts {
    explanations: u64,
    conflicts: u64,
    lemmas: u64,
    delayed: u64,
    retained: u64,
    backtracks: u64,
    cached: u64,
    forest: u64,
}

impl Counts {
    fn requests(&self) -> u64 {
        self.explanations + self.conflicts + self.lemmas + self.cached + self.forest
    }

    fn add(&mut self, other: Self) {
        self.explanations += other.explanations;
        self.conflicts += other.conflicts;
        self.lemmas += other.lemmas;
        self.delayed += other.delayed;
        self.retained += other.retained;
        self.backtracks += other.backtracks;
        self.cached += other.cached;
        self.forest += other.forest;
    }
}

struct Driver<'a> {
    problem: &'a Problem,
    euf: Euf,
    values: Vec<LBool>,
    trail: Vec<Lit>,
    levels: Vec<usize>,
    reasons: Vec<(Lit, Vec<Lit>, usize)>,
    counts: Counts,
}

impl<'a> Driver<'a> {
    fn new(problem: &'a Problem) -> Self {
        Self {
            problem,
            euf: problem.euf(),
            values: vec![LBool::Undef; 2 * problem.atoms.len()],
            trail: Vec::new(),
            levels: Vec::new(),
            reasons: Vec::new(),
            counts: Counts::default(),
        }
    }

    fn assign(&mut self, lit: Lit) {
        self.values[lit.index()] = LBool::True;
        self.values[(!lit).index()] = LBool::False;
        self.trail.push(lit);
    }

    fn explain(&mut self, lit: Lit, position: usize) -> Result<Vec<Lit>, Failure> {
        let mut out = Vec::new();
        self.euf.explain(lit, &mut out);
        self.counts.explanations += 1;
        if !self.problem.entails(&out, lit) {
            return Err(Failure {
                site: "Explain",
                conclusion: Some(lit),
                antecedents: out,
            });
        }
        if out
            .iter()
            .enumerate()
            .any(|(i, l)| out[..i].contains(l) || !self.trail[..position].contains(l))
        {
            return Err(Failure {
                site: "Explain trail prefix",
                conclusion: Some(lit),
                antecedents: out,
            });
        }
        Ok(out)
    }

    fn pop(&mut self, count: usize) {
        let start = self.levels[self.levels.len() - count];
        for lit in self.trail.drain(start..) {
            self.values[lit.index()] = LBool::Undef;
            self.values[(!lit).index()] = LBool::Undef;
        }
        self.levels.truncate(self.levels.len() - count);
        self.reasons.retain(|(_, _, pos)| *pos < start);
        self.euf.pop_levels(count as u32);
        self.counts.backtracks += 1;
    }

    fn deliver(&mut self, mut next: usize) -> Result<(), Failure> {
        loop {
            let mut requests = TheoryRequests::default();
            let mut ctx = TheoryCtx::new(&self.values, self.levels.len() as u32, &mut requests);
            self.euf.assert_lits(&self.trail[next..], &mut ctx);
            next = self.trail.len();
            if requests.has_conflict {
                self.counts.conflicts += 1;
                if !self.problem.inconsistent(&requests.conflict)
                    || requests.conflict.iter().any(|l| !self.trail.contains(l))
                {
                    return Err(Failure {
                        site: "RequestConflict",
                        conclusion: None,
                        antecedents: requests.conflict,
                    });
                }
                assert!(!self.levels.is_empty(), "generated root conflict");
                self.pop(1);
                return self.deliver(self.trail.len());
            }
            for lemma in requests.lemmas() {
                self.counts.lemmas += 1;
                let complement: Vec<_> = lemma.iter().map(|&l| !l).collect();
                if !self.problem.inconsistent(&complement) {
                    return Err(Failure {
                        site: "Lemma",
                        conclusion: None,
                        antecedents: complement,
                    });
                }
            }
            for lit in requests.propagations {
                let position = self.trail.len();
                let reason = self.explain(lit, position)?;
                if self.values[lit.index()].is_undef() {
                    self.assign(lit);
                    self.reasons.push((lit, reason, position));
                } else if self.values[lit.index()].is_false() {
                    let mut conflict = reason;
                    conflict.push(!lit);
                    if !self.problem.inconsistent(&conflict) {
                        return Err(Failure {
                            site: "FalsePropagation",
                            conclusion: None,
                            antecedents: conflict,
                        });
                    }
                    self.pop(1);
                    return self.deliver(self.trail.len());
                }
            }
            if self.trail.len() == next {
                return Ok(());
            }
        }
    }
}

fn replay(history: &History) -> Result<Counts, Failure> {
    let mut driver = Driver::new(&history.problem);
    driver.deliver(0)?;
    for &action in &history.actions {
        match action {
            Action::Decide(pick, negated, width) => {
                let mut open: Vec<_> = (0..history.problem.atoms.len())
                    .filter(|&v| driver.values[Var(v as u32).pos().index()].is_undef())
                    .collect();
                if open.is_empty() {
                    continue;
                }
                driver.levels.push(driver.trail.len());
                driver.euf.push_level();
                let start = driver.trail.len();
                for i in 0..width.min(open.len()) {
                    let v = open.remove((pick.wrapping_add(i)) % open.len());
                    driver.assign(Var(v as u32).lit(negated));
                }
                driver.deliver(start)?;
            }
            Action::Pop(pick) if !driver.levels.is_empty() => {
                driver.pop(1 + pick % driver.levels.len());
                driver.deliver(driver.trail.len())?;
                for &(lit, ref support, _) in &driver.reasons {
                    driver.counts.retained += 1;
                    if !history.problem.entails(support, lit)
                        || support.iter().any(|l| !driver.trail.contains(l))
                    {
                        return Err(Failure {
                            site: "RetainedExplanation",
                            conclusion: Some(lit),
                            antecedents: support.clone(),
                        });
                    }
                }
            }
            Action::Explain(pick) if !driver.reasons.is_empty() => {
                let (lit, _, pos) = driver.reasons[pick % driver.reasons.len()];
                driver.explain(lit, pos)?;
                driver.counts.delayed += 1;
            }
            _ => {}
        }
    }
    Ok(driver.counts)
}

fn history(seed: u64) -> History {
    let mut rng = Rng::new(seed);
    let mut problem = Problem::default();
    for f in 0..CONSTANTS {
        problem.app(f as u32, &[]);
    }
    for _ in 0..APPLICATIONS {
        let func = rng.pick(4);
        let args: Vec<_> = (0..1 + func % 2)
            .map(|_| rng.pick(problem.terms.len()))
            .collect();
        problem.app((CONSTANTS + func) as u32, &args);
    }
    // Dense constant atoms make decisions produce nested congruence, rather than only isolated merges.
    for a in 0..CONSTANTS {
        for b in 0..a {
            problem.atom(a, b);
        }
    }
    while problem.atoms.len() < ATOMS {
        let a = rng.pick(problem.terms.len());
        let b = rng.pick(problem.terms.len());
        if a != b {
            problem.atom(a, b);
        }
    }
    let actions = (0..HISTORY_STEPS)
        .map(|_| {
            let pick = rng.pick(ATOMS);
            match rng.pick(5) {
                0 => Action::Pop(pick),
                1 => Action::Explain(pick),
                _ => Action::Decide(pick, rng.pick(4) == 0, 1 + rng.pick(3)),
            }
        })
        .collect();
    History { problem, actions }
}

fn shrink<T: Clone>(items: &mut Vec<T>, fails: impl Fn(&[T]) -> bool) {
    let mut width = items.len().max(1);
    loop {
        let mut start = 0;
        while start < items.len() {
            let mut candidate = items.clone();
            candidate.drain(start..(start + width).min(candidate.len()));
            if fails(&candidate) {
                *items = candidate;
                start = 0;
            } else {
                start += width;
            }
        }
        if width == 1 {
            break;
        }
        width = width.div_ceil(2);
    }
}

fn check_history(seed: u64) -> Counts {
    let mut input = history(seed);
    match replay(&input) {
        Ok(counts) => counts,
        Err(failure) => {
            let problem = input.problem.clone();
            shrink(&mut input.actions, |actions| {
                replay(&History {
                    problem: problem.clone(),
                    actions: actions.to_vec(),
                })
                .is_err_and(|f| f.site == failure.site)
            });
            panic!(
                "seed={seed}, shrunk history={input:#?}, failure={}",
                replay(&input).unwrap_err()
            );
        }
    }
}

#[derive(Clone, Debug)]
struct ForestCase {
    problem: Problem,
    edges: Vec<(usize, usize, Just)>,
    delivered: Vec<Lit>,
    queries: Vec<(usize, usize)>,
}

fn forest_case(seed: u64) -> ForestCase {
    let mut rng = Rng::new(seed);
    let mut problem = Problem::default();
    let q = problem.app(0, &[]);
    let extra = problem.app(1, &[]);
    let mut f = |problem: &mut Problem, func: u32, arg| {
        let mut args = vec![arg];
        if rng.pick(2) == 0 {
            args.push(extra);
        }
        // Each symbol keeps its arity across all applications.
        let symbol = func * 2 + args.len() as u32;
        problem.app(symbol, &args)
    };
    let b = f(&mut problem, 10, q);
    let f_args = problem.terms[b].args.len();
    let p = f(&mut problem, 20, b);
    let g_args = problem.terms[p].args.len();
    let args = |x, arity| if arity == 1 { vec![x] } else { vec![x, extra] };
    let a = problem.app(problem.terms[b].func, &args(p, f_args));
    let r = problem.app(problem.terms[p].func, &args(a, g_args));
    let c = problem.app(problem.terms[b].func, &args(r, f_args));
    let premise = problem.atom(q, p);
    let shortcut = problem.atom(q, r);
    let junk = problem.atom(extra, extra);
    let mut edges = vec![
        (a, b, Just::Congruence),
        (b, c, Just::Congruence),
        (r, p, Just::Congruence),
        (p, q, Just::Lit(premise)),
    ];
    if rng.pick(2) == 0 {
        edges.swap(0, 1);
    }
    ForestCase {
        problem,
        edges,
        delivered: vec![junk, premise, shortcut],
        queries: vec![(extra, extra), (a, c)],
    }
}

fn forest_valid(case: &ForestCase) -> bool {
    let mut connected: Vec<_> = (0..case.problem.terms.len()).collect();
    let mut parents = vec![None; connected.len()];
    let mut support = Vec::new();
    for &(a, b, just) in &case.edges {
        if parents[a].is_some() || connected[a] == connected[b] {
            return false;
        }
        parents[a] = Some(b);
        join(&mut connected, a, b);
        if let Just::Lit(lit) = just {
            let (x, y) = case.problem.atoms[lit.var().index()];
            if lit.is_negated() || !((x == a && y == b) || (x == b && y == a)) {
                return false;
            }
            support.push(lit);
        }
    }
    for &(a, b, just) in &case.edges {
        if just == Just::Congruence {
            let (x, y) = (&case.problem.terms[a], &case.problem.terms[b]);
            if x.func != y.func
                || x.args.len() != y.args.len()
                || !x
                    .args
                    .iter()
                    .zip(&y.args)
                    .all(|(&i, &j)| connected[i] == connected[j])
            {
                return false;
            }
        }
    }
    if support.iter().any(|lit| !case.delivered.contains(lit)) {
        return false;
    }
    let justified = case.problem.closure(&support);
    if case
        .edges
        .iter()
        .any(|&(a, b, _)| justified[a] != justified[b])
    {
        return false;
    }
    case.queries
        .iter()
        .all(|&(a, b)| connected[a] == connected[b])
        && case
            .delivered
            .iter()
            .all(|&l| case.problem.entails(&support, l))
}

fn forest_replay(case: &ForestCase, limit: usize) -> Result<(), Failure> {
    assert!(forest_valid(case));
    let mut terms = Terms::default();
    terms.push(BOOL_FUNC, &[]);
    terms.push(BOOL_FUNC, &[]);
    for term in &case.problem.terms {
        terms.push(
            term.func,
            &term.args.iter().map(|&x| x as u32 + 2).collect::<Vec<_>>(),
        );
    }
    let mut apps = FxHashMap::default();
    let mut heads = vec![NONE; terms.len()];
    for (v, &(a, b)) in case.problem.atoms.iter().enumerate() {
        let (a, b) = (a as u32 + 2, b as u32 + 2);
        let node = terms.len() as u32;
        terms.push(EQ_FUNC, &[a.min(b), a.max(b)]);
        apps.insert(vec![EQ_FUNC, a.min(b), a.max(b)].into_boxed_slice(), node);
        heads.push(v as u32);
    }
    let mut parent = vec![NONE; terms.len()];
    let mut just = vec![Just::Axiom; terms.len()];
    for &(a, b, reason) in &case.edges {
        parent[a + 2] = b as u32 + 2;
        just[a + 2] = reason;
    }
    let next = vec![NONE; case.problem.atoms.len()];
    let mut at = vec![NONE; next.len()];
    for (i, lit) in case.delivered.iter().enumerate() {
        at[lit.var().index()] = i as u32;
    }
    let mut explainer = Explainer::default();
    explainer.grow_nodes(terms.len());
    explainer.grow_vars(next.len());
    explainer.begin();
    for &(a, b) in &case.queries {
        explainer.add_pair(a as u32 + 2, b as u32 + 2);
    }
    let mut out = Vec::new();
    explainer.run(
        &Forest {
            parent: &parent,
            just: &just,
            terms: &terms,
            shortcuts: Shortcuts {
                apps: &apps,
                atom_head: &heads,
                var_next: &next,
                delivered: &case.delivered,
                delivered_at: &at,
                limit: limit as u32,
            },
        },
        &mut out,
    );
    let classes = case.problem.closure(&out);
    if case.queries.iter().any(|&(a, b)| classes[a] != classes[b]) {
        return Err(Failure {
            site: "Forest Explain",
            conclusion: None,
            antecedents: out,
        });
    }
    Ok(())
}

fn compact_forest(case: &mut ForestCase) {
    let mut atoms = vec![false; case.problem.atoms.len()];
    for &(_, _, just) in &case.edges {
        if let Just::Lit(lit) = just {
            atoms[lit.var().index()] = true;
        }
    }
    for lit in &case.delivered {
        atoms[lit.var().index()] = true;
    }
    let mut atom_map = vec![0; atoms.len()];
    let mut kept_atoms = Vec::new();
    for (v, &keep) in atoms.iter().enumerate() {
        if keep {
            atom_map[v] = kept_atoms.len() as u32;
            kept_atoms.push(case.problem.atoms[v]);
        }
    }
    let map_lit = |lit: Lit| Var(atom_map[lit.var().index()]).lit(lit.is_negated());
    for edge in &mut case.edges {
        if let Just::Lit(lit) = &mut edge.2 {
            *lit = map_lit(*lit);
        }
    }
    for lit in &mut case.delivered {
        *lit = map_lit(*lit);
    }
    case.problem.atoms = kept_atoms;
    let mut needed = vec![false; case.problem.terms.len()];
    for &(a, b) in case.problem.atoms.iter().chain(&case.queries) {
        needed[a] = true;
        needed[b] = true;
    }
    for &(a, b, _) in &case.edges {
        needed[a] = true;
        needed[b] = true;
    }
    for n in (0..needed.len()).rev() {
        if needed[n] {
            for &arg in &case.problem.terms[n].args {
                needed[arg] = true;
            }
        }
    }
    let mut map = vec![0; needed.len()];
    let mut terms = Vec::new();
    for (n, &keep) in needed.iter().enumerate() {
        if keep {
            map[n] = terms.len();
            let term = &case.problem.terms[n];
            terms.push(Term {
                func: term.func,
                args: term.args.iter().map(|&arg| map[arg]).collect(),
            });
        }
    }
    for (a, b) in case.problem.atoms.iter_mut().chain(&mut case.queries) {
        *a = map[*a];
        *b = map[*b];
    }
    for (a, b, _) in &mut case.edges {
        *a = map[*a];
        *b = map[*b];
    }
    case.problem.terms = terms;
}

fn shrink_forest(case: &mut ForestCase, limit: usize) {
    loop {
        let before = format!("{case:?}");
        let snapshot = case.clone();
        shrink(&mut case.queries, |queries| {
            let candidate = ForestCase {
                queries: queries.to_vec(),
                ..snapshot.clone()
            };
            forest_valid(&candidate)
                && forest_replay(&candidate, limit.min(candidate.delivered.len())).is_err()
        });
        let snapshot = case.clone();
        shrink(&mut case.edges, |edges| {
            let candidate = ForestCase {
                edges: edges.to_vec(),
                ..snapshot.clone()
            };
            forest_valid(&candidate)
                && forest_replay(&candidate, limit.min(candidate.delivered.len())).is_err()
        });
        let snapshot = case.clone();
        shrink(&mut case.delivered, |delivered| {
            let candidate = ForestCase {
                delivered: delivered.to_vec(),
                ..snapshot.clone()
            };
            forest_valid(&candidate)
                && forest_replay(&candidate, limit.min(delivered.len())).is_err()
        });
        for n in 0..case.problem.terms.len() {
            for arg in (0..case.problem.terms[n].args.len()).rev() {
                let mut candidate = case.clone();
                let func = candidate.problem.terms[n].func;
                for term in &mut candidate.problem.terms {
                    if term.func == func {
                        term.args.remove(arg);
                    }
                }
                if forest_valid(&candidate)
                    && forest_replay(&candidate, limit.min(candidate.delivered.len())).is_err()
                {
                    *case = candidate;
                }
            }
        }
        compact_forest(case);
        if format!("{case:?}") == before {
            break;
        }
    }
}

fn check_forest(seed: u64) -> Counts {
    let mut case = forest_case(seed);
    for limit in [0, case.delivered.len()] {
        if forest_replay(&case, limit).is_err() {
            shrink_forest(&mut case, limit);
            let failure = forest_replay(&case, limit.min(case.delivered.len())).unwrap_err();
            panic!("seed={seed}, shrunk forest={case:#?}, failure={failure}");
        }
    }
    Counts {
        forest: 2,
        ..Counts::default()
    }
}

struct AuditSink {
    problem: Problem,
    counts: Counts,
    failure: Option<Failure>,
    cached_clauses: Vec<Vec<Lit>>,
}

impl crate::engine::sat::certificate::ProofPolicy for AuditSink {
    type ProofClauses = crate::engine::sat::certificate::NoLrat;
}

impl TransientCertificateSink for AuditSink {
    type Failure = Infallible;
    const CHECK_TRANSIENT: bool = true;

    fn check_transient(&mut self, evidence: TransientEvidence) -> Result<(), Infallible> {
        if matches!(evidence.payload, TransientPayload::Theory(_)) {
            let complement: Vec<_> = evidence
                .clause
                .iter()
                .map(|l| Var(l.variable).lit(l.positive))
                .collect();
            if evidence.site == TransientSite::CachedExplanation {
                let mut key = complement.clone();
                key.sort_unstable();
                if !self.cached_clauses.contains(&key) {
                    self.cached_clauses.push(key);
                    self.counts.cached += 1;
                }
            }
            if !self.problem.inconsistent(&complement) {
                self.failure = Some(Failure {
                    site: "SAT theory consumption",
                    conclusion: None,
                    antecedents: complement,
                });
            }
        }
        Ok(())
    }
}

fn check_sat_cache(seed: u64) -> Counts {
    let mut rng = Rng::new(seed);
    let mut problem = Problem::default();
    let a = problem.app(0, &[]);
    let b = problem.app(1, &[]);
    let fa = problem.app(10, &[a]);
    let fb = problem.app(10, &[b]);
    let ga = problem.app(11, &[a, fa]);
    let gb = problem.app(11, &[b, fb]);
    let ab = problem.atom(a, b);
    let ff = problem.atom(fa, fb);
    let gg = problem.atom(ga, gb);
    let sink = AuditSink {
        problem: problem.clone(),
        counts: Counts::default(),
        failure: None,
        cached_clauses: Vec::new(),
    };
    let mut solver = Solver::new_with_certificate(problem.euf(), sink);
    for v in 0..problem.atoms.len() {
        let var = solver.new_var();
        assert_eq!(var, Var(v as u32));
        solver.set_theory_var(var);
        solver.set_phase(var, true);
    }
    let target = if rng.pick(2) == 0 { ff } else { gg };
    assert!(solver.add_clause(&[!target, if target == ff { !gg } else { !ff }]));
    assert_eq!(solver.solve(&[ab], &mut || false), SolveResult::Unsat);
    assert_eq!(solver.solve(&[!ab], &mut || false), SolveResult::Sat);
    let (sink, disposal) = solver.into_certificate_and_disposal(Euf::new());
    let mut sink = sink.into_consumer();
    drop(disposal);
    assert!(
        sink.failure.is_none(),
        "seed={seed}, problem={problem:#?}, target={target:?}, {:?}",
        sink.failure
    );
    assert!(
        sink.counts.cached > 0,
        "seed={seed}: SAT never requested a cached explanation"
    );
    std::mem::take(&mut sink.counts)
}

#[test]
fn randomized_explanations_are_entailed_by_emitted_antecedents() {
    let mut counts = Counts::default();
    for seed in 0..QUICK_SEEDS {
        counts.add(check_history(seed));
        counts.add(check_sat_cache(seed));
    }
    assert!(counts.conflicts > 0 && counts.delayed > 0 && counts.retained > 0 && counts.cached > 0);
    eprintln!("{counts:?}, requests={}", counts.requests());
}

#[test]
fn randomized_contracted_forests_are_entailed_by_emitted_antecedents() {
    for seed in 0..QUICK_SEEDS {
        check_forest(seed);
    }
}

#[test]
#[ignore = "long-run EUF explanation audit; EUF_EXPLAIN_SEEDS and EUF_EXPLAIN_START select seeds"]
fn randomized_explanations_long_run() {
    let seeds = std::env::var("EUF_EXPLAIN_SEEDS").map_or(LONG_SEEDS, |s| {
        s.parse().expect("EUF_EXPLAIN_SEEDS must be a u64")
    });
    let start: u64 = std::env::var("EUF_EXPLAIN_START")
        .map_or(0, |s| s.parse().expect("EUF_EXPLAIN_START must be a u64"));
    let mut counts = Counts::default();
    for seed in start..start.checked_add(seeds).expect("seed range overflow") {
        counts.add(check_history(seed));
        counts.add(check_forest(seed));
        counts.add(check_sat_cache(seed));
    }
    eprintln!(
        "seeds={seeds}, start={start}, {counts:?}, requests={}",
        counts.requests()
    );
}
