use crate::certify::real_arithmetic::{RealArithmeticEvidence, RealSource};
use crate::certify::real_eval::{RealNode, RealRoot};
#[cfg(test)]
use crate::engine::theory::TheoryWitnessEvidence;
use crate::engine::theory::TheoryWitnessRecord;

use super::OriginalProblem;

struct Budget {
    remaining: usize,
}

impl Budget {
    fn take(&mut self, amount: usize) -> Option<()> {
        self.remaining = self.remaining.checked_sub(amount)?;
        Some(())
    }
}

fn mark(source: RealSource, marked: &mut [bool], budget: &mut Budget) -> Option<()> {
    budget.take(1)?;
    let node = match source {
        RealSource::Original(node) | RealSource::Lemma(node) => node,
        RealSource::Split { origin, .. } => origin,
        RealSource::Definition { ite, .. } => ite,
        RealSource::IntegerSynthetic(_) => return None,
    };
    *marked.get_mut(usize::try_from(node).ok()?)? = true;
    Some(())
}

fn marked_roots(
    nodes: &[RealNode],
    roots: &[RealRoot],
    mut marked: Vec<bool>,
    budget: &mut Budget,
) -> Option<Vec<usize>> {
    for (index, node) in nodes.iter().enumerate() {
        budget.take(node.args.len())?;
        for &child in node.args.iter() {
            let child = usize::try_from(child).ok()?;
            if child >= index {
                return None;
            }
            if marked[child] {
                marked[index] = true;
            }
        }
    }
    budget.take(roots.len())?;
    let mut positions = Vec::new();
    for root in roots {
        if *marked.get(usize::try_from(root.node).ok()?)? {
            positions.push(root.position);
        }
    }
    Some(positions)
}

pub(super) fn candidate_roots(
    originals: &OriginalProblem,
    records: &[TheoryWitnessRecord],
    work_limit: usize,
) -> Option<Vec<usize>> {
    if records.is_empty() || !originals.roots().assumptions.is_empty() {
        return None;
    }
    let mut budget = Budget {
        remaining: work_limit,
    };
    budget.take(originals.nodes().len())?;
    budget.take(records.len())?;
    let mut marked = vec![false; originals.nodes().len()];
    for record in records {
        let evidence = record.evidence.arithmetic()?;
        match evidence {
            RealArithmeticEvidence::Conflict { bounds, .. }
            | RealArithmeticEvidence::CutConflict { bounds, .. } => {
                for bound in bounds.iter() {
                    mark(bound.source, &mut marked, &mut budget)?;
                }
            }
            RealArithmeticEvidence::Split { sources, .. } => {
                for &source in sources.iter() {
                    mark(source, &mut marked, &mut budget)?;
                }
            }
        }
    }
    marked_roots(
        originals.nodes(),
        &originals.roots().assertions,
        marked,
        &mut budget,
    )
}

pub(super) struct ReplayGraph<'a> {
    pub(super) graph: &'a super::graph::BooleanGraph,
    pub(super) atoms: &'a [crate::engine::lit::Lit],
    pub(super) definitions: &'a [crate::engine::lit::Lit],
    pub(super) atom_count: usize,
}

pub(super) fn boolean_roots(
    replay: ReplayGraph<'_>,
    records: &[TheoryWitnessRecord],
    control: &crate::check_control::CheckControl,
    work_limit: usize,
) -> Option<Vec<usize>> {
    use super::graph::{arguments, clauses, Gate};
    use crate::engine::sat::{SolveResult, Solver};
    use crate::engine::theory::NoTheory;

    let mut budget = Budget {
        remaining: work_limit,
    };
    let ReplayGraph {
        graph,
        atoms,
        definitions,
        atom_count,
    } = replay;
    control.poll().ok()?;
    if definitions.len() != graph.definitions.len() {
        return None;
    }
    budget.take(atom_count)?;
    let mut solver =
        Solver::new_with_certificate(NoTheory, crate::engine::sat::certificate::UnplacedSink);
    #[cfg(any(test, feature = "certify"))]
    solver.keep_assumption_levels(true);
    for _ in 0..atom_count {
        solver.new_var();
    }
    let mut literals: Vec<crate::engine::lit::Lit> = Vec::with_capacity(graph.nodes.len());
    for (_, gate) in &graph.nodes {
        control.poll().ok()?;
        let indices = arguments(gate);
        budget.take(1 + indices.len())?;
        let inputs: Option<Vec<_>> = indices
            .iter()
            .map(|&index| literals.get(index).copied())
            .collect();
        let inputs = inputs?;
        let output = match gate {
            Gate::Atom(index) => {
                let literal = *atoms.get(*index)?;
                if literal.var().index() >= atom_count {
                    return None;
                }
                literal
            }
            Gate::Not(_) => !inputs[0],
            _ => solver.new_var().pos(),
        };
        for clause in clauses(gate, output, &inputs) {
            budget.take(clause.len())?;
            solver.add_clause(&clause);
        }
        literals.push(output);
    }
    for (definition, &bound) in graph.definitions.iter().zip(definitions) {
        control.poll().ok()?;
        budget.take(2)?;
        if bound.var().index() >= atom_count {
            return None;
        }
        let condition = *literals.get(definition.condition)?;
        solver.add_clause(&[
            if definition.branch {
                !condition
            } else {
                condition
            },
            bound,
        ]);
    }
    let base_vars = solver.num_vars() as usize;
    let mut required_vars = base_vars;
    for record in records {
        control.poll().ok()?;
        budget.take(record.emitted_clause.len())?;
        for literal in &record.emitted_clause {
            required_vars = required_vars.max(literal.var().index().checked_add(1)?);
        }
    }
    budget.take(required_vars - base_vars)?;
    // Arithmetic splits append variables; preserve their indices before selectors.
    for _ in base_vars..required_vars {
        control.poll().ok()?;
        solver.new_var();
    }
    for record in records {
        control.poll().ok()?;
        solver.add_clause(&record.emitted_clause);
    }
    let mut selectors = Vec::with_capacity(graph.assertions.len());
    for &assertion in &graph.assertions {
        control.poll().ok()?;
        budget.take(3)?;
        let root = *literals.get(assertion)?;
        let selector = solver.new_var();
        solver.freeze_var(selector);
        solver.add_clause(&[selector.neg(), root]);
        selectors.push(selector.pos());
    }
    // The SAT search polls after at most this many propagations.
    const POLL_WORK: usize = 100_000;
    control.poll().ok()?;
    let answer = solver.solve(&selectors, &mut || {
        control.poll().is_err() || budget.take(POLL_WORK).is_none()
    });
    control.poll().ok()?;
    if answer != SolveResult::Unsat {
        return None;
    }
    budget.take(selectors.len())?;
    let assumed: crate::engine::hash::FxHashSet<_> = selectors.iter().copied().collect();
    budget.take(solver.failed_assumptions().len())?;
    let failed: crate::engine::hash::FxHashSet<_> =
        solver.failed_assumptions().iter().copied().collect();
    if !failed.is_subset(&assumed) {
        return None;
    }
    budget.take(selectors.len())?;
    control.poll().ok()?;
    Some(
        selectors
            .iter()
            .enumerate()
            .filter_map(|(position, selector)| failed.contains(selector).then_some(position))
            .collect(),
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::certify::real_eval::{RealNodeKind, RealSort};

    fn node(args: &[u32]) -> RealNode {
        RealNode {
            kind: if args.is_empty() {
                RealNodeKind::BoolLiteral(true)
            } else {
                RealNodeKind::Not
            },
            sort: RealSort::Boolean,
            args: args.into(),
            constant: None,
        }
    }

    #[test]
    fn shared_support_keeps_every_owning_root_occurrence() {
        let nodes = [node(&[]), node(&[0]), node(&[1]), node(&[])];
        let roots = [
            RealRoot {
                node: 1,
                position: 7,
            },
            RealRoot {
                node: 2,
                position: 8,
            },
            RealRoot {
                node: 2,
                position: 9,
            },
            RealRoot {
                node: 3,
                position: 10,
            },
        ];
        assert_eq!(
            marked_roots(
                &nodes,
                &roots,
                vec![true, false, false, false],
                &mut Budget { remaining: 6 },
            ),
            Some(vec![7, 8, 9])
        );
    }

    #[test]
    fn shared_chain_support_fits_a_linear_work_allowance() {
        let count = 4096;
        let mut nodes = vec![node(&[])];
        let mut roots = Vec::new();
        for index in 1..count {
            nodes.push(node(&[u32::try_from(index - 1).unwrap()]));
            roots.push(RealRoot {
                node: u32::try_from(index).unwrap(),
                position: index,
            });
        }
        let mut marked = vec![false; count];
        marked[0] = true;
        let result = marked_roots(
            &nodes,
            &roots,
            marked.clone(),
            &mut Budget {
                remaining: 2 * count,
            },
        )
        .unwrap();
        assert_eq!(result, (1..count).collect::<Vec<_>>());
        assert!(marked_roots(&nodes, &roots, marked, &mut Budget { remaining: 0 }).is_none());
    }

    #[test]
    fn invalid_or_unresolved_sources_make_the_seed_unavailable() {
        let mut marked = [false];
        assert!(mark(
            RealSource::IntegerSynthetic(0),
            &mut marked,
            &mut Budget { remaining: 1 }
        )
        .is_none());
        assert!(mark(
            RealSource::Original(1),
            &mut marked,
            &mut Budget { remaining: 1 }
        )
        .is_none());
        assert!(
            marked_roots(&[node(&[0])], &[], vec![true], &mut Budget { remaining: 1 }).is_none()
        );
    }
    fn source() -> (crate::engine::ir::IrId, crate::engine::ir::AtomId) {
        let mut session = crate::session::Session::new();
        let boolean = session.bool_sort();
        let declaration = session.declare("b", &[], boolean).unwrap();
        let mut arena = crate::engine::ir::IrArena::try_new(boolean).unwrap();
        let node = arena
            .intern_application(declaration, &[], boolean, &[])
            .unwrap();
        let atom = arena.intern_boolean_atom(node).unwrap();
        (node, atom)
    }

    fn graph(
        gates: Vec<super::super::graph::Gate>,
        assertions: Vec<usize>,
    ) -> super::super::graph::BooleanGraph {
        let (node, _) = source();
        super::super::graph::BooleanGraph {
            nodes: gates.into_iter().map(|gate| (node, gate)).collect(),
            assertions,
            definitions: vec![],
        }
    }

    fn record(emitted: Vec<crate::engine::lit::Lit>) -> TheoryWitnessRecord {
        TheoryWitnessRecord {
            owner: super::super::super::ARITHMETIC,
            explanation: None,
            clause: emitted.clone(),
            permutation: (0..emitted.len()).collect(),
            evidence: TheoryWitnessEvidence::Arithmetic(Box::new(RealArithmeticEvidence::Split {
                clause: super::super::super::checked::clause(&emitted),
                sources: Box::new([]),
                literals: Box::new([]),
            })),
            emitted_clause: emitted,
        }
    }

    #[test]
    fn boolean_support_keeps_forcing_roots_and_discards_irrelevant_roots() {
        use super::super::graph::Gate;
        use crate::engine::lit::Var;
        let graph = graph(
            vec![
                Gate::Atom(0),
                Gate::Atom(1),
                Gate::Variable,
                Gate::Or(vec![0, 2]),
                Gate::Not(2),
                Gate::Constant(true),
            ],
            vec![5, 3, 1, 4],
        );
        let atoms = [Var(0).pos(), Var(1).pos()];
        let records = [record(vec![Var(0).neg(), Var(1).neg()])];
        let control =
            crate::check_control::CheckControl::new(&crate::query::CheckLimits::default());
        assert_eq!(
            boolean_roots(
                ReplayGraph {
                    graph: &graph,
                    atoms: &atoms,
                    definitions: &[],
                    atom_count: 2
                },
                &records,
                &control,
                1_000_000
            ),
            Some(vec![1, 2, 3])
        );
        assert_eq!(
            boolean_roots(
                ReplayGraph {
                    graph: &graph,
                    atoms: &atoms,
                    definitions: &[],
                    atom_count: 2
                },
                &[],
                &control,
                1_000_000
            ),
            None
        );
    }

    #[test]
    fn boolean_support_handles_boolean_conflicts_and_empty_background_cores() {
        use super::super::graph::Gate;
        let graph = graph(
            vec![Gate::Variable, Gate::Not(0), Gate::Constant(true)],
            vec![2, 0, 1],
        );
        let control =
            crate::check_control::CheckControl::new(&crate::query::CheckLimits::default());
        assert_eq!(
            boolean_roots(
                ReplayGraph {
                    graph: &graph,
                    atoms: &[],
                    definitions: &[],
                    atom_count: 0
                },
                &[],
                &control,
                1_000_000
            ),
            Some(vec![1, 2])
        );
        assert_eq!(
            boolean_roots(
                ReplayGraph {
                    graph: &graph,
                    atoms: &[],
                    definitions: &[],
                    atom_count: 0
                },
                &[record(vec![])],
                &control,
                1_000_000
            ),
            Some(vec![])
        );
        assert_eq!(
            boolean_roots(
                ReplayGraph {
                    graph: &graph,
                    atoms: &[],
                    definitions: &[],
                    atom_count: 0
                },
                &[],
                &control,
                0
            ),
            None
        );
        assert_eq!(
            boolean_roots(
                ReplayGraph {
                    graph: &graph,
                    atoms: &[],
                    definitions: &[],
                    atom_count: 0
                },
                &[],
                &control,
                1
            ),
            None
        );
        let token = crate::query::CancellationToken::new();
        token.cancel();
        let stopped = crate::check_control::CheckControl::new(&crate::query::CheckLimits {
            cancellation: Some(token),
            timeout: None,
        });
        assert_eq!(
            boolean_roots(
                ReplayGraph {
                    graph: &graph,
                    atoms: &[],
                    definitions: &[],
                    atom_count: 0
                },
                &[],
                &stopped,
                1_000_000
            ),
            None
        );
    }

    #[test]
    fn boolean_support_allocates_fresh_variables_before_creating_selectors() {
        use super::super::graph::Gate;
        use crate::engine::lit::Var;
        let graph = graph(vec![Gate::Variable, Gate::Not(0)], vec![0, 1]);
        let control =
            crate::check_control::CheckControl::new(&crate::query::CheckLimits::default());
        assert_eq!(
            boolean_roots(
                ReplayGraph {
                    graph: &graph,
                    atoms: &[],
                    definitions: &[],
                    atom_count: 0
                },
                &[record(vec![Var(1).pos()])],
                &control,
                1_000_000
            ),
            Some(vec![0, 1])
        );
        assert_eq!(
            boolean_roots(
                ReplayGraph {
                    graph: &graph,
                    atoms: &[],
                    definitions: &[],
                    atom_count: 0
                },
                &[record(vec![Var(1_000_001).pos()])],
                &control,
                1_000_000
            ),
            None
        );
        let chain = self::graph(vec![Gate::Atom(0)], vec![0]);
        assert_eq!(
            boolean_roots(
                ReplayGraph {
                    graph: &chain,
                    atoms: &[Var(0).pos()],
                    definitions: &[],
                    atom_count: 1
                },
                &[
                    record(vec![Var(0).neg(), Var(1).pos()]),
                    record(vec![Var(1).neg()])
                ],
                &control,
                1_000_000
            ),
            Some(vec![0])
        );
        let mut invalid = graph;
        invalid.assertions.push(2);
        assert_eq!(
            boolean_roots(
                ReplayGraph {
                    graph: &invalid,
                    atoms: &[],
                    definitions: &[],
                    atom_count: 0
                },
                &[],
                &control,
                1_000_000
            ),
            None
        );
        for gates in [vec![Gate::Not(1)], vec![Gate::Atom(0)]] {
            let invalid = self::graph(gates, vec![0]);
            assert_eq!(
                boolean_roots(
                    ReplayGraph {
                        graph: &invalid,
                        atoms: &[Var(0).pos()],
                        definitions: &[],
                        atom_count: 0
                    },
                    &[],
                    &control,
                    1_000_000
                ),
                None
            );
        }
    }

    #[test]
    fn boolean_support_replays_real_ite_definition_clauses() {
        use super::super::graph::{Definition, Gate};
        use crate::engine::lit::Var;
        use crate::engine::lra::atoms::Relation;
        let control =
            crate::check_control::CheckControl::new(&crate::query::CheckLimits::default());
        for branch in [true, false] {
            let mut graph = graph(
                vec![Gate::Constant(branch), Gate::Atom(0), Gate::Not(1)],
                vec![2],
            );
            graph.definitions.push(Definition {
                ite: graph.nodes[0].0,
                condition: 0,
                branch,
                relation: Relation::LessEqual,
                atom: source().1,
            });
            let atoms = [Var(0).pos()];
            assert_eq!(
                boolean_roots(
                    ReplayGraph {
                        graph: &graph,
                        atoms: &atoms,
                        definitions: &atoms,
                        atom_count: 1
                    },
                    &[],
                    &control,
                    1_000_000
                ),
                Some(vec![0])
            );
            assert_eq!(
                boolean_roots(
                    ReplayGraph {
                        graph: &graph,
                        atoms: &atoms,
                        definitions: &[],
                        atom_count: 1
                    },
                    &[],
                    &control,
                    1_000_000
                ),
                None
            );
            assert_eq!(
                boolean_roots(
                    ReplayGraph {
                        graph: &graph,
                        atoms: &atoms,
                        definitions: &[Var(1).pos()],
                        atom_count: 1
                    },
                    &[],
                    &control,
                    1_000_000
                ),
                None
            );
            graph.definitions[0].condition = 3;
            assert_eq!(
                boolean_roots(
                    ReplayGraph {
                        graph: &graph,
                        atoms: &atoms,
                        definitions: &atoms,
                        atom_count: 1
                    },
                    &[],
                    &control,
                    1_000_000
                ),
                None
            );
        }
    }
}
