//! End-to-end tests use the shipped CDCL core and its guarded theory callbacks.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::time::{Duration, Instant};

use rug::Rational;

use crate::check_control::CheckControl;
use crate::engine::lit::{Lit, Var};
use crate::engine::sat::{SolveResult, Solver};
use crate::engine::theory::{FinalCheck, Theory, TheoryCtx};
use crate::exact::ExactRational;
use crate::query::CheckLimits;

use super::super::tests::{independent, q};
use super::solver::{AtomSolver, Check, DisequalityTest};
use super::tests::{accepts, holds};
use super::{AtomTable, Expression, Literal, Relation};
use crate::engine::theory::lra::problem::encode_boolean_problem_checked;
pub(crate) use crate::engine::theory::lra::problem::{InputAtom, Node, Problem};

const GROUPS: [&str; 8] = [
    "conjunctions",
    "clauses",
    "equalities",
    "strict_chains",
    "boolean",
    "shared_rows",
    "unbounded",
    "large_rationals",
];
const DEFAULT_PIVOT_BUDGET: usize = 100_000;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Incomplete {
    Stopped,
    Budget,
}

#[derive(Default, Clone, Debug)]
struct Cost {
    problems: usize,
    checks: usize,
    pivots: usize,
    conflicts: usize,
    accepted: usize,
    splits: usize,
    stopped: usize,
    budget: usize,
    sat: usize,
    unsat: usize,
    unsat_clauses: usize,
    seconds: Duration,
}

struct ArithmeticTheory {
    arithmetic: AtomSolver,
    atoms: Vec<Var>,
    inverse: BTreeMap<u32, u32>,
    control: CheckControl,
    model: Option<Vec<ExactRational>>,
    cost: Cost,
    incomplete: Option<Incomplete>,
    emitted_splits: BTreeSet<Vec<Literal>>,
}

impl ArithmeticTheory {
    fn new(table: AtomTable) -> Self {
        Self {
            arithmetic: AtomSolver::new(table),
            atoms: Vec::new(),
            inverse: BTreeMap::new(),
            control: CheckControl::new(&CheckLimits::default()),
            model: None,
            cost: Cost::default(),
            incomplete: None,
            emitted_splits: BTreeSet::new(),
        }
    }

    fn bind(&mut self, variable: Var) {
        let atom = u32::try_from(self.atoms.len()).unwrap();
        assert!(self.inverse.insert(variable.0, atom).is_none());
        self.atoms.push(variable);
    }

    fn physical(&self, literal: Literal) -> Lit {
        self.atoms[usize::try_from(literal.atom()).unwrap()].lit(!literal.positive())
    }

    fn validate_split(&self, clause: &[Literal]) {
        assert_eq!(clause.len(), 3);
        let normalized: Vec<_> = clause
            .iter()
            .map(|lit| self.arithmetic.table().normalized(*lit).unwrap())
            .collect();
        assert_eq!(normalized[0].relation, Relation::Less);
        assert_eq!(normalized[1].relation, Relation::Greater);
        assert_eq!(normalized[2].relation, Relation::Equal);
        for atom in &normalized[1..] {
            assert_eq!(atom.terms, normalized[0].terms);
            assert_eq!(atom.value, normalized[0].value);
        }
    }

    fn drive(&mut self, cx: &mut TheoryCtx<'_>, final_candidate: bool) -> FinalCheck<Incomplete> {
        self.cost.checks += 1;
        let test = if final_candidate {
            DisequalityTest::Model
        } else {
            DisequalityTest::SplitOnly
        };
        let result = self
            .arithmetic
            .check_with(&self.control, DEFAULT_PIVOT_BUDGET, test)
            .unwrap();
        self.cost.pivots += self.arithmetic.pivots();
        match result {
            Check::Feasible => {
                self.model = Some(self.arithmetic.model().unwrap().values);
                FinalCheck::Done
            }
            Check::Conflict { key, explanation } => {
                assert!(
                    accepts(&self.arithmetic, &explanation),
                    "unaccepted theory clause"
                );
                assert_eq!(self.arithmetic.explain(key).unwrap(), &explanation);
                self.cost.conflicts += 1;
                self.cost.accepted += 1;
                let antecedents: Vec<_> = explanation
                    .clause
                    .iter()
                    .map(|lit| self.physical(lit.complement()))
                    .collect();
                for literal in &antecedents {
                    assert!(cx.value(*literal).is_true());
                }
                cx.conflict(&antecedents);
                FinalCheck::Progress
            }
            Check::SplitNeeded { clause } => {
                self.validate_split(&clause);
                if !self.emitted_splits.insert(clause.clone()) {
                    assert!(
                        !final_candidate,
                        "a complete Boolean candidate did not select a strict split branch"
                    );
                    return FinalCheck::Done;
                }
                let guard = cx.global_guard().unwrap();
                while self.atoms.len() < self.arithmetic.table().atom_count() {
                    let variable = cx.new_atom(Some(guard)).unwrap();
                    self.bind(variable);
                }
                let physical: Vec<_> = clause
                    .iter()
                    .map(|literal| self.physical(*literal))
                    .collect();
                cx.add_guarded_clause(Some(guard), &physical).unwrap();
                self.cost.splits += 1;
                FinalCheck::Progress
            }
            Check::DifferenceIncomplete(_) => unreachable!("difference solver is disabled"),
            Check::Stopped(_) => {
                self.cost.stopped += 1;
                self.incomplete = Some(Incomplete::Stopped);
                FinalCheck::Incomplete(Incomplete::Stopped)
            }
            Check::Incomplete { .. } => {
                self.cost.budget += 1;
                self.incomplete = Some(Incomplete::Budget);
                FinalCheck::Incomplete(Incomplete::Budget)
            }
        }
    }
}

impl Theory for ArithmeticTheory {
    type IncompleteReason = Incomplete;

    fn push_level(&mut self) {
        self.arithmetic.push();
    }

    fn pop_levels(&mut self, levels: u32) {
        self.arithmetic.pop(levels).unwrap();
        self.model = None;
    }

    fn assert_lits(&mut self, literals: &[Lit], cx: &mut TheoryCtx<'_>) {
        for literal in literals {
            let atom = self.inverse[&literal.var().0];
            let raw = atom
                .checked_mul(2)
                .unwrap()
                .checked_add(u32::from(literal.is_negated()))
                .unwrap();
            self.arithmetic.assert(Literal(raw)).unwrap();
        }
        if self.incomplete.is_none() {
            let _ = self.drive(cx, false);
        }
    }

    fn final_check(&mut self, cx: &mut TheoryCtx<'_>) -> FinalCheck<Incomplete> {
        if let Some(reason) = self.incomplete {
            return FinalCheck::Incomplete(reason);
        }
        self.drive(cx, true)
    }

    fn explain(&mut self, _literal: Lit, _out: &mut Vec<Lit>) {
        panic!("the arithmetic adapter performs no bound propagation");
    }
}

pub(crate) fn parse_problem(line: &str) -> Problem {
    let cells: Vec<_> = line.split('\t').collect();
    assert_eq!(cells.len(), 7);
    let variables: u32 = cells[2].parse().unwrap();
    let mut atoms = Vec::new();
    for cell in cells[3].split(';') {
        let fields: Vec<_> = cell.split(':').collect();
        assert_eq!(fields.len(), 5);
        let relation = match fields[0] {
            "L" => Relation::LessEqual,
            "l" => Relation::Less,
            "G" => Relation::GreaterEqual,
            "g" => Relation::Greater,
            "E" => Relation::Equal,
            "D" => Relation::Distinct,
            _ => panic!("unknown relation"),
        };
        let expression = |coefficients: &str, constant: &str| {
            let terms: Vec<_> = coefficients
                .split(',')
                .enumerate()
                .map(|(variable, coefficient)| (u32::try_from(variable).unwrap(), q(coefficient)))
                .collect();
            assert_eq!(terms.len(), usize::try_from(variables).unwrap());
            Expression {
                terms,
                constant: q(constant),
            }
        };
        atoms.push(InputAtom {
            left: expression(fields[1], fields[2]),
            relation,
            right: expression(fields[3], fields[4]),
        });
    }
    let mut nodes = Vec::new();
    for cell in cells[4].split(';') {
        let fields: Vec<_> = cell.split(',').collect();
        let a: usize = fields[1].parse().unwrap();
        let node = match fields[0] {
            "a" => {
                assert!(a < atoms.len());
                Node::Atom(a)
            }
            "n" => {
                assert!(a < nodes.len());
                Node::Not(a)
            }
            operator => {
                let b = fields[2].parse().unwrap();
                assert!(a < nodes.len() && b < nodes.len());
                match operator {
                    "&" => Node::And(a, b),
                    "|" => Node::Or(a, b),
                    ">" => Node::Implies(a, b),
                    "^" => Node::Xor(a, b),
                    _ => panic!("unknown Boolean node"),
                }
            }
        };
        nodes.push(node);
    }
    let assertions: Vec<usize> = cells[5].split(',').map(|s| s.parse().unwrap()).collect();
    assert!((2..=40).contains(&assertions.len()));
    assert!(assertions.iter().all(|index| *index < nodes.len()));
    Problem {
        identity: cells[0].to_owned(),
        group: cells[1].to_owned(),
        variables,
        atoms,
        nodes,
        assertions,
        expected: match cells[6] {
            "sat" => SolveResult::Sat,
            "unsat" => SolveResult::Unsat,
            _ => panic!("unconfirmed problem"),
        },
    }
}

pub(crate) fn original_assertions_hold(problem: &Problem, model: &[ExactRational]) -> bool {
    assert_eq!(model.len(), usize::try_from(problem.variables).unwrap());
    let model: Vec<Rational> = model.iter().map(independent).collect();
    let evaluate = |expression: &Expression| {
        expression.terms.iter().fold(
            independent(&expression.constant),
            |sum, (variable, coefficient)| {
                sum + independent(coefficient) * &model[usize::try_from(*variable).unwrap()]
            },
        )
    };
    let atoms: Vec<_> = problem
        .atoms
        .iter()
        .map(|atom| holds(atom.relation, &evaluate(&atom.left), &evaluate(&atom.right)))
        .collect();
    let mut values: Vec<bool> = Vec::new();
    for node in &problem.nodes {
        values.push(match *node {
            Node::Atom(atom) => atoms[atom],
            Node::Not(a) => !values[a],
            Node::And(a, b) => values[a] && values[b],
            Node::Or(a, b) => values[a] || values[b],
            Node::Implies(a, b) => !values[a] || values[b],
            Node::Xor(a, b) => values[a] != values[b],
        });
    }
    problem.assertions.iter().all(|index| values[*index])
}

fn build_solver(problem: &Problem) -> Solver<ArithmeticTheory> {
    let mut table = AtomTable::new(problem.variables).unwrap();
    let input_literals: Vec<_> = problem
        .atoms
        .iter()
        .map(|atom| {
            table
                .intern(&atom.left, atom.relation, &atom.right)
                .unwrap()
        })
        .collect();
    let atom_count = table.atom_count();
    let mut solver = Solver::new(ArithmeticTheory::new(table));
    for _ in 0..atom_count {
        let variable = solver.new_var();
        solver.theory_mut().bind(variable);
        solver.set_theory_var(variable);
    }
    let atoms: Vec<_> = input_literals
        .iter()
        .map(|literal| solver.theory().physical(*literal))
        .collect();
    encode_boolean_problem(problem, &atoms, &mut solver);
    solver
}

pub(crate) fn encode_boolean_problem<T: Theory>(
    problem: &Problem,
    atoms: &[Lit],
    solver: &mut Solver<T>,
) {
    let result = encode_boolean_problem_checked(problem, atoms, solver, |_, _| {
        Ok::<(), std::convert::Infallible>(())
    });
    match result {
        Ok(()) => {}
        Err(error) => match error {},
    }
}

fn duration(duration: Duration) -> String {
    format!("{}.{:09}", duration.as_secs(), duration.subsec_nanos())
}

pub(crate) fn measured_loop(problem: &Problem) -> (SolveResult, [usize; 4]) {
    let mut solver = build_solver(problem);
    let answer = solver.solve(&[], &mut || false);
    if answer == SolveResult::Sat {
        assert!(original_assertions_hold(
            problem,
            solver.theory().model.as_ref().unwrap()
        ));
    }
    let cost = &solver.theory().cost;
    assert_eq!(cost.conflicts, cost.accepted);
    (
        answer,
        [cost.checks, cost.pivots, cost.conflicts, cost.splits],
    )
}

#[test]
fn generated_boolean_problems_match_two_solvers() {
    let path =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/lra/generated-problems.tsv");
    let fixture = std::fs::read_to_string(path).unwrap();
    let mut lines = fixture.lines();
    assert_eq!(lines.next().unwrap(), "# problems=5000 groups=8 counts=conjunctions:625,clauses:625,equalities:625,strict_chains:625,boolean:625,shared_rows:625,unbounded:625,large_rationals:625");
    assert_eq!(
        lines.next().unwrap(),
        "id\tgroup\tvariables\tatoms\tnodes\tassertions\tstatus"
    );
    let mut groups = BTreeMap::<String, Cost>::new();
    let mut identities = BTreeSet::new();
    let mut slowest = (Duration::ZERO, String::new(), 0usize);
    let mut equal = 0usize;
    let mut models = 0usize;
    let mut min_assertions = usize::MAX;
    let mut max_assertions = 0usize;
    for line in lines {
        let problem = parse_problem(line);
        min_assertions = min_assertions.min(problem.assertions.len());
        max_assertions = max_assertions.max(problem.assertions.len());
        assert!(identities.insert(problem.identity.clone()));
        let start = Instant::now();
        let mut solver = build_solver(&problem);
        let answer = solver.solve(&[], &mut || false);
        assert_eq!(
            answer,
            problem.expected,
            "{}: {:?}",
            problem.identity,
            solver.unknown_reason()
        );
        equal += 1;
        if answer == SolveResult::Sat {
            let model = solver.theory().model.as_ref().expect("final theory model");
            assert!(
                original_assertions_hold(&problem, model),
                "original formula false in {}",
                problem.identity
            );
            models += 1;
        }
        let cost = &solver.theory().cost;
        assert_eq!(cost.conflicts, cost.accepted);
        assert_eq!(cost.stopped, 0);
        assert_eq!(cost.budget, 0);
        let elapsed = start.elapsed();
        if elapsed > slowest.0 {
            slowest = (elapsed, problem.identity, cost.pivots);
        }
        let group = groups.entry(problem.group).or_default();
        group.problems += 1;
        group.checks += cost.checks;
        group.pivots += cost.pivots;
        group.conflicts += cost.conflicts;
        group.accepted += cost.accepted;
        group.splits += cost.splits;
        group.seconds += elapsed;
        group.sat += usize::from(answer == SolveResult::Sat);
        group.unsat += usize::from(answer == SolveResult::Unsat);
        if answer == SolveResult::Unsat {
            group.unsat_clauses += cost.conflicts;
        }
    }
    assert_eq!(equal, 5000);
    assert_eq!(min_assertions, 2);
    assert_eq!(max_assertions, 40);
    assert_eq!(groups.len(), 8);
    let mut total = Cost::default();
    for name in GROUPS {
        let cost = &groups[name];
        assert_eq!(cost.problems, 625);
        assert!(cost.sat > 0 && cost.unsat > 0);
        total.checks += cost.checks;
        total.pivots += cost.pivots;
        total.conflicts += cost.conflicts;
        total.accepted += cost.accepted;
        total.splits += cost.splits;
        total.sat += cost.sat;
        total.unsat += cost.unsat;
        total.unsat_clauses += cost.unsat_clauses;
        assert!(
            cost.unsat_clauses > 0,
            "every group requires arithmetic conflicts on unsat problems"
        );
        println!("group={name} problems={} sat={} unsat={} checks={} pivots={} conflicts={} accepted={} unsat_clauses={} splits={} seconds={}", cost.problems, cost.sat, cost.unsat, cost.checks, cost.pivots, cost.conflicts, cost.accepted, cost.unsat_clauses, cost.splits, duration(cost.seconds));
    }
    assert_eq!(models, total.sat);
    assert_eq!(total.conflicts, total.accepted);
    assert!(total.splits > 0);
    println!("loop problems=5000 groups=8 equal={equal} sat={} models={models} unsat={} checks={} pivots={} theory_clauses={} accepted={} unsat_clauses={} unsat_accepted={} splits={} stopped=0 budget=0 slowest={} seconds={} slowest_pivots={}", total.sat, total.unsat, total.checks, total.pivots, total.conflicts, total.accepted, total.unsat_clauses, total.unsat_clauses, total.splits, slowest.1, duration(slowest.0), slowest.2);
}

#[test]
fn guarded_split_survives_repeated_solves_and_assumptions() {
    let problem = parse_problem("reuse\tboolean\t2\tg:1,0:0:0,0:0;l:1,0:0:0,0:1/100;D:1,0:0:0,0:1/200\ta,0;a,1;a,2\t0,1,2\tsat");
    let mut solver = build_solver(&problem);
    for _ in 0..3 {
        assert_eq!(solver.solve(&[], &mut || false), SolveResult::Sat);
        assert!(original_assertions_hold(
            &problem,
            solver.theory().model.as_ref().unwrap()
        ));
    }
    let equal = solver.theory().atoms[2].pos();
    assert_eq!(solver.solve(&[equal], &mut || false), SolveResult::Unsat);
    assert_eq!(solver.solve(&[], &mut || false), SolveResult::Sat);
    assert!(original_assertions_hold(
        &problem,
        solver.theory().model.as_ref().unwrap()
    ));
    assert!(solver.theory().cost.splits > 0);
}

#[test]
fn constant_atoms_are_decided_in_the_sat_callback() {
    for (relation, right, expected) in [
        ("l", "0", "unsat"),
        ("L", "0", "sat"),
        ("E", "1", "unsat"),
        ("D", "0", "unsat"),
        ("D", "1", "sat"),
    ] {
        let line = format!(
            "constant\tconjunctions\t2\t{relation}:0,0:0:0,0:{right}\ta,0\t0,0\t{expected}"
        );
        let problem = parse_problem(&line);
        let mut solver = build_solver(&problem);
        assert_eq!(solver.solve(&[], &mut || false), problem.expected);
        if problem.expected == SolveResult::Sat {
            assert!(original_assertions_hold(
                &problem,
                solver.theory().model.as_ref().unwrap()
            ));
        } else {
            assert_eq!(solver.theory().cost.conflicts, 1);
            assert_eq!(solver.theory().cost.accepted, 1);
        }
    }
    let problem = parse_problem(
        "constants\tconjunctions\t2\tL:0,0:0:0,0:-1;L:0,0:0:0,0:-2\ta,0;a,1\t0,1\tunsat",
    );
    let mut solver = build_solver(&problem);
    assert_eq!(solver.solve(&[], &mut || false), SolveResult::Unsat);
    assert_eq!(solver.theory().cost.conflicts, 1);
    assert_eq!(solver.theory().cost.accepted, 1);
}
