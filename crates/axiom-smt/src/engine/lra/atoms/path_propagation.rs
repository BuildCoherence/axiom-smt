use std::collections::BTreeSet;

use super::*;
use crate::engine::hash::FxHashSet;
use crate::engine::lra::atoms::table::{Literal, Recipe};

const CALLBACK_WORK: usize = 1 << 18;
const EDGE_WORK: usize = 1 << 16;
const MAX_PROPOSALS: usize = 64;

#[derive(Default)]
struct Proposals {
    emitted: BTreeSet<Literal>,
    result: Vec<(Literal, Vec<u32>)>,
    inequalities_only: bool,
}

struct Work<'a> {
    left: usize,
    control: &'a CheckControl,
    spent: Option<&'a Cell<usize>>,
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::engine::lra::atoms::solver::{AtomSolver, Check};
    use crate::engine::lra::atoms::tests::intern;
    use crate::engine::lra::atoms::{AtomTable, Relation};
    use crate::engine::lra::tests::control;

    fn feasible_graph(table: &AtomTable, asserted: &FxHashSet<Literal>) -> Graph {
        let mut graph = Graph::new(table.problem_variables());
        for literal in asserted.iter().copied().collect::<BTreeSet<_>>() {
            if let Recipe::Bounds(tags) = table.recipe_for(literal).unwrap() {
                for &tag in tags {
                    assert!(graph.assert(table.bound(tag).unwrap()));
                }
            }
        }
        assert!(graph.check(&control(), table).unwrap().is_none());
        graph
    }

    #[test]
    fn settled_bounds_skip_target_construction_and_paths_in_both_polarities() {
        let mut table = AtomTable::new(1).unwrap();
        let literal = intern(&mut table, &[(0, "1")], Relation::LessEqual, "1");
        for assigned in [literal, literal.complement()] {
            let asserted = [assigned].into_iter().collect();
            let mut graph = feasible_graph(&table, &asserted);
            assert!(graph
                .propagations(&table, &asserted, &control())
                .unwrap()
                .is_empty());
            assert!(graph.targets.rows.is_empty());
            assert_eq!(graph.path_searches.get(), 0);
        }
    }

    #[test]
    fn disconnected_pending_targets_do_not_start_incident_paths() {
        let mut table = AtomTable::new(3).unwrap();
        let literal = intern(&mut table, &[(0, "1")], Relation::LessEqual, "1");
        intern(&mut table, &[(1, "1"), (2, "-1")], Relation::LessEqual, "2");
        let asserted = [literal].into_iter().collect();
        let mut graph = feasible_graph(&table, &asserted);
        assert!(graph
            .propagations(&table, &asserted, &control())
            .unwrap()
            .is_empty());
        assert_eq!(graph.targets.rows.len(), 4);
        assert_eq!(graph.path_searches.get(), 0);
    }

    #[test]
    fn asserted_disequality_keeps_its_implied_equality_target() {
        let mut table = AtomTable::new(1).unwrap();
        let lower = intern(&mut table, &[(0, "1")], Relation::GreaterEqual, "0");
        let upper = intern(&mut table, &[(0, "1")], Relation::LessEqual, "0");
        let equality = intern(&mut table, &[(0, "1")], Relation::Equal, "0");
        let asserted = [lower, upper, equality.complement()].into_iter().collect();
        let mut graph = feasible_graph(&table, &asserted);
        let proposals = graph.propagations(&table, &asserted, &control()).unwrap();
        let (_, premises) = proposals
            .iter()
            .find(|(literal, _)| *literal == equality)
            .unwrap();
        assert_eq!(
            premises.iter().copied().collect::<BTreeSet<_>>(),
            [lower, upper].into_iter().collect()
        );
        assert!(graph.path_searches.get() > 0);
        let mut conditional = AtomSolver::new(table);
        for &premise in premises {
            conditional.assert(premise).unwrap();
        }
        for relation in [Relation::Less, Relation::Greater] {
            let mut branch = conditional.clone();
            let opposite = branch
                .intern_root(
                    &crate::engine::lra::atoms::tests::expression(&[(0, "1")], "0"),
                    relation,
                    &crate::engine::lra::atoms::Expression::zero(),
                )
                .unwrap();
            branch.assert(opposite).unwrap();
            assert!(matches!(
                branch.check(&control(), 1000).unwrap(),
                Check::Conflict { .. }
            ));
        }
    }

    #[test]
    fn path_targets_reject_non_difference_rows() {
        let mut table = AtomTable::new(3).unwrap();
        let bad = intern(&mut table, &[(0, "1"), (1, "2")], Relation::LessEqual, "0");
        let wide = intern(
            &mut table,
            &[(0, "1"), (1, "-1"), (2, "-1")],
            Relation::LessEqual,
            "0",
        );
        let good = intern(&mut table, &[(0, "1"), (1, "-1")], Relation::LessEqual, "0");
        let mut targets = Targets::default();
        let control = control();
        let mut work = Work {
            left: 1000,
            control: &control,
            spent: None,
        };
        targets.refresh(&table, 4, &mut work).unwrap();
        for literal in [bad, wide] {
            let Recipe::Bounds(tags) = table.recipe_for(literal).unwrap() else {
                panic!("bound");
            };
            for &tag in tags {
                assert!(targets.rows[usize::try_from(tag).unwrap()].is_none());
            }
        }
        let Recipe::Bounds(tags) = table.recipe_for(good).unwrap() else {
            panic!("bound");
        };
        let mut nonunit = table.bound(tags[0]).unwrap().clone();
        assert!(Graph::accepts_bound(&nonunit, 4));
        nonunit.terms[0].1 = rational(2);
        assert!(!Graph::accepts_bound(&nonunit, 4));
    }

    #[test]
    fn path_propagation_empty_round_polls_before_returning() {
        let calls = Rc::new(std::cell::Cell::new(0));
        let clock = calls.clone();
        let control = CheckControl::with_test_clock(
            &crate::query::CheckLimits {
                timeout: Some(std::time::Duration::from_secs(1)),
                ..Default::default()
            },
            move || {
                clock.set(clock.get() + 1);
                if clock.get() == 1 {
                    std::time::Duration::ZERO
                } else {
                    std::time::Duration::from_secs(2)
                }
            },
        );
        let mut graph = Graph::new(0);
        let table = AtomTable::new(0).unwrap();
        assert_eq!(
            graph.propagations(&table, &FxHashSet::default(), &control),
            Err(StopReason::TimedOut)
        );
    }

    #[test]
    fn path_propagation_zero_work_and_cancel_leave_feasibility_usable() {
        let mut table = AtomTable::new(2).unwrap();
        let a = intern(&mut table, &[(0, "1"), (1, "-1")], Relation::LessEqual, "1");
        let mut solver = AtomSolver::new(table);
        solver.enable_difference(&control()).unwrap();
        solver.assert(a).unwrap();
        assert_eq!(solver.check(&control(), 1000).unwrap(), Check::Feasible);
        let mut graph = Graph::new(2);
        let tag = match solver.table().recipe_for(a).unwrap() {
            Recipe::Bounds(tags) => tags[0],
            _ => unreachable!(),
        };
        graph.assert(solver.table().bound(tag).unwrap());
        graph.check(&control(), solver.table()).unwrap();
        let control = control();
        let mut work = Work {
            left: 0,
            control: &control,
            spent: None,
        };
        assert!(graph
            .paths(0, false, &[1], &Delta::zero(), &mut work)
            .unwrap()
            .is_none());
        let token = crate::query::CancellationToken::new();
        token.cancel();
        let limits = crate::query::CheckLimits {
            cancellation: Some(token),
            ..Default::default()
        };
        let stopped = CheckControl::new(&limits);
        let mut work = Work {
            left: 64,
            control: &stopped,
            spent: None,
        };
        assert!(graph
            .paths(0, false, &[1], &Delta::zero(), &mut work)
            .is_err());
        assert_eq!(solver.check(&control, 1000).unwrap(), Check::Feasible);
    }

    /// The edge indices of the path a search recorded to `node`, root last.
    fn parents(paths: &Paths, graph: &Graph, mut node: usize, reverse: bool) -> Vec<usize> {
        let mut chain = Vec::new();
        while let Some(index) = paths.parent[node] {
            chain.push(index);
            let edge = &graph.edges[index];
            node = if reverse { edge.to } else { edge.from };
        }
        chain
    }

    #[test]
    fn goal_bounded_path_search_agrees_with_a_full_search() {
        let mut seed = 0x9e37_79b9_7f4a_7c15_u64;
        let mut next = |bound: u64| {
            seed = seed
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            (seed >> 33) % bound
        };
        let control = control();
        let mut compared = 0;
        for _ in 0..300 {
            let variables = 2 + u32::try_from(next(6)).unwrap();
            let mut table = AtomTable::new(variables).unwrap();
            let mut graph = Graph::new(variables);
            for _ in 0..next(16) {
                let left = u32::try_from(next(u64::from(variables))).unwrap();
                let right = u32::try_from(next(u64::from(variables))).unwrap();
                let constant = (i64::try_from(next(9)).unwrap() - 2).to_string();
                let terms = if left == right {
                    vec![(left, "1")]
                } else {
                    vec![(left, "1"), (right, "-1")]
                };
                let atom = intern(&mut table, &terms, Relation::LessEqual, &constant);
                let literal = if next(3) == 0 {
                    atom.complement()
                } else {
                    atom
                };
                if let Recipe::Bounds(tags) = table.recipe_for(literal).unwrap() {
                    for &tag in tags {
                        graph.assert(table.bound(tag).unwrap());
                    }
                }
            }
            if graph.check(&control, &table).unwrap().is_some() {
                continue;
            }
            let nodes = graph.potential.len();
            let everything: Vec<usize> = (0..nodes).collect();
            let far = Delta::bound(rational(1_000_000), false, false);
            for root in 0..nodes {
                for reverse in [false, true] {
                    let mut work = Work {
                        left: usize::MAX,
                        control: &control,
                        spent: None,
                    };
                    let full = graph
                        .paths(root, reverse, &everything, &far, &mut work)
                        .unwrap()
                        .unwrap();
                    let goals: Vec<usize> = (0..nodes).filter(|_| next(2) == 0).collect();
                    let limit = Delta::bound(
                        rational(i64::try_from(next(12)).unwrap()),
                        false,
                        next(2) == 0,
                    );
                    let pruned = graph
                        .paths(root, reverse, &goals, &limit, &mut work)
                        .unwrap()
                        .unwrap();
                    // The reduced distance a search found to `node`, from its reported distance.
                    let reduced = |distance: &Delta, node: usize| {
                        if reverse {
                            distance
                                .sub(&graph.potential[root])
                                .add(&graph.potential[node])
                        } else {
                            distance
                                .add(&graph.potential[root])
                                .sub(&graph.potential[node])
                        }
                    };
                    for &goal in &goals {
                        let within = full.distance[goal]
                            .as_ref()
                            .is_some_and(|distance| reduced(distance, goal) <= limit);
                        if within {
                            assert_eq!(pruned.distance[goal], full.distance[goal]);
                            assert_eq!(
                                parents(&pruned, &graph, goal, reverse),
                                parents(&full, &graph, goal, reverse)
                            );
                            compared += 1;
                        } else {
                            assert!(pruned.distance[goal]
                                .as_ref()
                                .is_none_or(|distance| reduced(distance, goal) > limit));
                        }
                    }
                    graph.recycle(full);
                    graph.recycle(pruned);
                }
            }
        }
        assert!(compared > 500, "{compared}");
    }

    #[test]
    fn machine_integer_path_search_matches_the_rational_search() {
        let mut seed = 0x2545_f491_4f6c_dd1d_u64;
        let mut next = |bound: u64| {
            seed = seed
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            (seed >> 33) % bound
        };
        let control = control();
        let mut compared = 0;
        for _ in 0..300 {
            let variables = 2 + u32::try_from(next(7)).unwrap();
            let mut table = AtomTable::new(variables).unwrap();
            let mut graph = Graph::new(variables);
            for _ in 0..next(18) {
                let left = u32::try_from(next(u64::from(variables))).unwrap();
                let right = u32::try_from(next(u64::from(variables))).unwrap();
                let constant = (i64::try_from(next(11)).unwrap() - 3).to_string();
                let terms = if left == right {
                    vec![(left, "1")]
                } else {
                    vec![(left, "1"), (right, "-1")]
                };
                let relation = if next(2) == 0 {
                    Relation::LessEqual
                } else {
                    Relation::Less
                };
                let atom = intern(&mut table, &terms, relation, &constant);
                let literal = if next(3) == 0 {
                    atom.complement()
                } else {
                    atom
                };
                if let Recipe::Bounds(tags) = table.recipe_for(literal).unwrap() {
                    for &tag in tags {
                        graph.assert(table.bound(tag).unwrap());
                    }
                }
            }
            if graph.check(&control, &table).unwrap().is_some() {
                continue;
            }
            assert_eq!((graph.inexact_edges, graph.inexact_potentials), (0, 0));
            let nodes = graph.potential.len();
            for root in 0..nodes {
                for reverse in [false, true] {
                    let goals: Vec<usize> = (0..nodes).filter(|_| next(2) == 0).collect();
                    let limit = (
                        i64::try_from(next(14)).unwrap(),
                        i64::try_from(next(3)).unwrap() - 1,
                    );
                    let mut searches = [Search::with_nodes(nodes), Search::with_nodes(nodes)];
                    for search in &mut searches {
                        for &goal in &goals {
                            search.goal[goal] = true;
                        }
                    }
                    let unsettled = goals.len();
                    let mut work = Work {
                        left: usize::MAX,
                        control: &control,
                        spent: None,
                    };
                    let [rational, machine] = &mut searches;
                    let wide = (i128::from(limit.0), i128::from(limit.1));
                    assert!(graph
                        .settle(
                            root,
                            reverse,
                            rational,
                            unsettled,
                            &wide_delta(wide),
                            &mut work
                        )
                        .unwrap());
                    assert!(graph
                        .settle_fixed(root, reverse, machine, unsettled, wide, &mut work)
                        .unwrap());
                    assert_eq!(rational.touched, machine.touched);
                    for &node in &rational.touched {
                        assert_eq!(rational.distance[node], machine.fixed[node].map(wide_delta));
                        assert_eq!(rational.parent[node], machine.parent[node]);
                        compared += 1;
                    }
                }
            }
        }
        assert!(compared > 1000, "{compared}");
    }

    fn accepts_path_conflict(
        table: &AtomTable,
        asserted: &FxHashSet<Literal>,
        target: Literal,
        conflict: &Conflict,
    ) -> bool {
        let mut solver = AtomSolver::new(table.clone());
        for &literal in asserted {
            solver.assert(literal).unwrap();
        }
        solver.assert(target.complement()).unwrap();
        let clause: BTreeSet<_> = conflict
            .premises
            .iter()
            .map(|(tag, _)| table.bound(*tag).unwrap().literal.complement())
            .collect();
        crate::engine::lra::atoms::tests::accepts(
            &solver,
            &crate::engine::lra::atoms::solver::Explanation {
                conflict: conflict.clone(),
                clause: clause.into_iter().collect(),
            },
        )
    }

    #[test]
    fn checked_path_propagation_certificates_preserve_strict_endpoints() {
        for relation in [Relation::LessEqual, Relation::Less] {
            let mut table = AtomTable::new(3).unwrap();
            let a = intern(&mut table, &[(0, "1"), (1, "-1")], relation, "2");
            let b = intern(&mut table, &[(1, "1"), (2, "-1")], Relation::LessEqual, "3");
            let weak = intern(&mut table, &[(0, "1"), (2, "-1")], Relation::LessEqual, "5");
            let strict = intern(&mut table, &[(0, "1"), (2, "-1")], Relation::Less, "5");
            let tighter = intern(&mut table, &[(0, "1"), (2, "-1")], Relation::LessEqual, "4");
            let asserted = [a, b].into_iter().collect();
            let mut graph = feasible_graph(&table, &asserted);
            let mut remaining = CALLBACK_WORK;
            let proposals = graph
                .propagation_conflicts(&table, &asserted, &control(), &mut remaining)
                .unwrap();
            assert!(proposals.iter().any(|(target, _)| *target == weak));
            assert_eq!(
                proposals.iter().any(|(target, _)| *target == strict),
                relation == Relation::Less
            );
            assert!(!proposals.iter().any(|(target, _)| *target == tighter));
            assert!(remaining < CALLBACK_WORK);
            for (target, conflict) in proposals {
                assert!(accepts_path_conflict(&table, &asserted, target, &conflict));
                let mut altered = conflict.clone();
                altered.premises[0].1 = rational(2);
                assert!(!accepts_path_conflict(&table, &asserted, target, &altered));
            }
        }
    }

    #[test]
    fn checked_path_propagation_skips_equalities_and_covers_negative_forms() {
        let mut table = AtomTable::new(3).unwrap();
        let a = intern(&mut table, &[(0, "1"), (1, "-1")], Relation::Equal, "2");
        let b = intern(&mut table, &[(1, "1"), (2, "-1")], Relation::Equal, "3");
        let equal = intern(&mut table, &[(0, "1"), (2, "-1")], Relation::Equal, "5");
        let lower = intern(
            &mut table,
            &[(2, "-2"), (0, "2")],
            Relation::GreaterEqual,
            "10",
        );
        let asserted = [a, b].into_iter().collect();
        let mut graph = feasible_graph(&table, &asserted);
        let mut remaining = CALLBACK_WORK;
        let proposals = graph
            .propagation_conflicts(&table, &asserted, &control(), &mut remaining)
            .unwrap();
        assert!(!proposals.iter().any(|(target, _)| *target == equal));
        assert!(proposals.iter().any(|(target, _)| *target == lower));
        for (target, conflict) in proposals {
            assert!(accepts_path_conflict(&table, &asserted, target, &conflict));
        }
    }

    #[test]
    fn checked_path_propagation_preserves_work_for_publishable_bounds() {
        let mut table = AtomTable::new(35).unwrap();
        let mut asserted = FxHashSet::default();
        for variable in 0..31 {
            asserted.insert(intern(
                &mut table,
                &[(variable, "1"), (variable + 1, "-1")],
                Relation::LessEqual,
                "1",
            ));
            intern(
                &mut table,
                &[(0, "1"), (variable + 1, "-1")],
                Relation::Equal,
                "40",
            );
        }
        let mut graph = feasible_graph(&table, &asserted);
        let mut remaining = 16 * table.bound_count();
        assert!(graph
            .propagation_conflicts(&table, &asserted, &control(), &mut remaining)
            .unwrap()
            .is_empty());
        let a = intern(
            &mut table,
            &[(32, "1"), (33, "-1")],
            Relation::LessEqual,
            "2",
        );
        let b = intern(
            &mut table,
            &[(33, "1"), (34, "-1")],
            Relation::LessEqual,
            "3",
        );
        let target = intern(
            &mut table,
            &[(32, "1"), (34, "-1")],
            Relation::LessEqual,
            "5",
        );
        for literal in [a, b] {
            asserted.insert(literal);
            let Recipe::Bounds(tags) = table.recipe_for(literal).unwrap() else {
                unreachable!()
            };
            for &tag in tags {
                assert!(graph.assert(table.bound(tag).unwrap()));
            }
        }
        assert!(graph.check(&control(), &table).unwrap().is_none());
        let proposals = graph
            .propagation_conflicts(&table, &asserted, &control(), &mut remaining)
            .unwrap();
        let (_, conflict) = proposals
            .iter()
            .find(|(literal, _)| *literal == target)
            .unwrap();
        assert!(accepts_path_conflict(&table, &asserted, target, conflict));
    }

    #[test]
    fn checked_path_propagation_discards_backtracked_paths() {
        let mut table = AtomTable::new(3).unwrap();
        let a = intern(&mut table, &[(0, "1"), (1, "-1")], Relation::LessEqual, "2");
        let b = intern(&mut table, &[(1, "1"), (2, "-1")], Relation::LessEqual, "3");
        let target = intern(&mut table, &[(0, "1"), (2, "-1")], Relation::LessEqual, "5");
        let mut asserted: FxHashSet<_> = [a].into_iter().collect();
        let mut graph = feasible_graph(&table, &asserted);
        let mark = graph.mark();
        let Recipe::Bounds(tags) = table.recipe_for(b).unwrap() else {
            unreachable!()
        };
        for &tag in tags {
            assert!(graph.assert(table.bound(tag).unwrap()));
        }
        asserted.insert(b);
        assert!(graph.check(&control(), &table).unwrap().is_none());
        let mut remaining = CALLBACK_WORK;
        assert!(graph
            .propagation_conflicts(&table, &asserted, &control(), &mut remaining)
            .unwrap()
            .iter()
            .any(|(literal, _)| *literal == target));
        graph.backtrack(mark);
        asserted.remove(&b);
        assert!(graph.check(&control(), &table).unwrap().is_none());
        assert!(!graph
            .propagation_conflicts(&table, &asserted, &control(), &mut remaining)
            .unwrap()
            .iter()
            .any(|(literal, _)| *literal == target));
    }

    #[test]
    fn checked_path_propagation_exhaustion_preserves_feasibility() {
        let mut table = AtomTable::new(2).unwrap();
        let a = intern(&mut table, &[(0, "1"), (1, "-1")], Relation::LessEqual, "1");
        intern(&mut table, &[(0, "1"), (1, "-1")], Relation::LessEqual, "2");
        let asserted = [a].into_iter().collect();
        let mut graph = feasible_graph(&table, &asserted);
        let mut remaining = 1;
        assert!(graph
            .propagation_conflicts(&table, &asserted, &control(), &mut remaining)
            .unwrap()
            .is_empty());
        assert_eq!(remaining, 0);
        assert!(graph.check(&control(), &table).unwrap().is_none());
        assert!(graph.model(&control()).is_ok());
    }

    #[test]
    fn checked_path_propagation_searches_each_endpoint_direction_once() {
        let mut table = AtomTable::new(8).unwrap();
        let mut asserted = FxHashSet::default();
        for variable in 1..8 {
            asserted.insert(intern(
                &mut table,
                &[(0, "1"), (variable, "-1")],
                Relation::LessEqual,
                "1",
            ));
            intern(
                &mut table,
                &[(0, "1"), (variable, "-1")],
                Relation::LessEqual,
                "2",
            );
        }
        let mut graph = feasible_graph(&table, &asserted);
        let mut remaining = CALLBACK_WORK;
        assert!(!graph
            .propagation_conflicts(&table, &asserted, &control(), &mut remaining)
            .unwrap()
            .is_empty());
        assert_eq!(graph.path_searches.get(), 2);
    }
}

impl Work<'_> {
    /// `count` calls of `take` at once: true when every one succeeds; otherwise the allowance is spent.
    fn take_many(&mut self, count: usize) -> Result<bool, StopReason> {
        self.control.poll()?;
        let taken = count.min(self.left);
        self.left -= taken;
        if let Some(spent) = self.spent {
            spent.set(spent.get() + taken);
        }
        Ok(taken == count)
    }

    fn take(&mut self) -> Result<bool, StopReason> {
        if self.left.is_multiple_of(CONTROL_POLL_INTERVAL) {
            self.control.poll()?;
        }
        if self.left == 0 {
            return Ok(false);
        }
        self.left -= 1;
        if let Some(spent) = self.spent {
            spent.set(spent.get() + 1);
        }
        Ok(true)
    }
}

fn pending_target(
    table: &AtomTable,
    literal: Literal,
    asserted: &FxHashSet<Literal>,
    inequalities_only: bool,
) -> bool {
    if asserted.contains(&literal) {
        return false;
    }
    let opposite = literal.complement();
    // The checked publisher cannot emit equalities; reject them before searching paths.
    if inequalities_only
        && !matches!(table.recipe_for(opposite).unwrap(), Recipe::Bounds(tags) if tags.len() == 1)
    {
        return false;
    }
    // Feasibility excludes an asserted bound's opposite; disequalities still need both bounds.
    !(asserted.contains(&opposite)
        && matches!(table.recipe_for(opposite).unwrap(), Recipe::Bounds(_)))
}

#[derive(Clone, Debug)]
struct Target {
    from: usize,
    to: usize,
    weight: Delta,
}

#[derive(Clone, Debug, Default)]
pub(super) struct Targets {
    rows: Vec<Option<Target>>,
    from: Vec<Vec<u32>>,
    to: Vec<Vec<u32>>,
}

impl Targets {
    fn refresh(
        &mut self,
        table: &AtomTable,
        nodes: usize,
        work: &mut Work<'_>,
    ) -> Result<(), StopReason> {
        self.from.resize_with(nodes, Vec::new);
        self.to.resize_with(nodes, Vec::new);
        while self.rows.len() < table.bound_count() && work.take()? {
            let tag = u32::try_from(self.rows.len()).expect("bound capacity");
            let bound = table.bound(tag).unwrap();
            let target = Graph::accepts_bound(bound, nodes).then(|| {
                let positive = usize::try_from(bound.terms[0].0).expect("variable capacity");
                let negative = bound.terms.get(1).map_or(nodes - 1, |term| {
                    usize::try_from(term.0).expect("variable capacity")
                });
                let (from, to) = match bound.side {
                    Side::Upper => (negative, positive),
                    Side::Lower => (positive, negative),
                };
                self.from[from].push(tag);
                self.to[to].push(tag);
                Target {
                    from,
                    to,
                    weight: Graph::weight(bound),
                }
            });
            self.rows.push(target);
        }
        Ok(())
    }
}

type Paths = Search;

impl Graph {
    fn paths(
        &self,
        root: usize,
        reverse: bool,
        goals: &[usize],
        limit: &Delta,
        work: &mut Work<'_>,
    ) -> Result<Option<Paths>, StopReason> {
        work.control.poll()?;
        let result = self.paths_body(root, reverse, goals, limit, work);
        work.control.poll()?;
        result
    }

    /// Shortest paths from `root` over reduced costs, exact at every node of `goals` within reduced distance
    /// `limit` of the root. The search stops once each goal is settled or the nearest unsettled node lies beyond
    /// `limit`: an unsettled goal then holds no distance or one above `limit`, and every settled node keeps the
    /// distance and parent a full search would give it.
    fn paths_body(
        &self,
        root: usize,
        reverse: bool,
        goals: &[usize],
        limit: &Delta,
        work: &mut Work<'_>,
    ) -> Result<Option<Paths>, StopReason> {
        #[cfg(test)]
        self.path_searches.set(self.path_searches.get() + 1);
        let mut paths = self
            .path_scratch
            .borrow_mut()
            .pop()
            .unwrap_or_else(|| Search::with_nodes(self.potential.len()));
        let mut unsettled = 0_usize;
        for &node in goals {
            if !paths.goal[node] {
                paths.goal[node] = true;
                unsettled += 1;
            }
        }
        let fixed_limit = self.fixed_limit(limit);
        let searched = match fixed_limit {
            Some(limit) => self.settle_fixed(root, reverse, &mut paths, unsettled, limit, work),
            None => self.settle(root, reverse, &mut paths, unsettled, limit, work),
        };
        for &node in goals {
            paths.goal[node] = false;
        }
        if !searched? {
            self.recycle(paths);
            return Ok(None);
        }
        // The search is charged one unit per graph node, as a scan of every node is; only the reached nodes
        // hold a distance, and `touched` lists each of them once.
        if !work.take_many(self.potential.len())? {
            self.recycle(paths);
            return Ok(None);
        }
        if fixed_limit.is_some() {
            let start = self.fixed_potential[root].expect("exact potential");
            for position in 0..paths.touched.len() {
                let node = paths.touched[position];
                let (real, infinitesimal) =
                    paths.fixed[node].expect("a touched node has a distance");
                let end = self.fixed_potential[node].expect("exact potential");
                let (from, to) = if reverse { (end, start) } else { (start, end) };
                paths.distance[node] = Some(wide_delta((
                    real - i128::from(from.0) + i128::from(to.0),
                    infinitesimal - i128::from(from.1) + i128::from(to.1),
                )));
            }
            return Ok(Some(paths));
        }
        for position in 0..paths.touched.len() {
            let node = paths.touched[position];
            let distance = paths.distance[node]
                .as_mut()
                .expect("a touched node has a distance");
            *distance = if reverse {
                distance
                    .add(&self.potential[root])
                    .sub(&self.potential[node])
            } else {
                distance
                    .sub(&self.potential[root])
                    .add(&self.potential[node])
            };
        }
        Ok(Some(paths))
    }

    /// Dijkstra's search over reduced costs from `root` until `unsettled` marked goals are settled or the nearest
    /// unsettled node lies beyond `limit`. Returns false when the work runs out.
    fn settle(
        &self,
        root: usize,
        reverse: bool,
        paths: &mut Paths,
        mut unsettled: usize,
        limit: &Delta,
        work: &mut Work<'_>,
    ) -> Result<bool, StopReason> {
        let mut queue = BinaryHeap::new();
        paths.set(root, Delta::zero(), None);
        queue.push(Reverse((Delta::zero(), root)));
        while let Some(Reverse((value, node))) = queue.pop() {
            if !work.take()? {
                return Ok(false);
            }
            if paths.distance[node].as_ref() != Some(&value) {
                continue;
            }
            if value > *limit {
                break;
            }
            if paths.goal[node] {
                unsettled -= 1;
                if unsettled == 0 {
                    break;
                }
            }
            let adjacency = if reverse {
                &self.incoming[node]
            } else {
                &self.outgoing[node]
            };
            for &index in adjacency {
                if !work.take()? {
                    return Ok(false);
                }
                let edge = &self.edges[index];
                if !edge.strong {
                    continue;
                }
                let next_node = if reverse { edge.from } else { edge.to };
                let reduced = edge
                    .weight
                    .add(&self.potential[edge.from])
                    .sub(&self.potential[edge.to]);
                debug_assert!(reduced >= Delta::zero());
                let next = value.add(&reduced);
                if paths.distance[next_node]
                    .as_ref()
                    .is_none_or(|old| next < *old)
                {
                    paths.set(next_node, next.clone(), Some(index));
                    queue.push(Reverse((next, next_node)));
                }
            }
        }
        Ok(true)
    }

    /// `settle` on machine integers, for a graph whose weights and potentials are all integer pairs: the queue
    /// orders entries exactly as `settle` does, so the search settles the same nodes with the same parents.
    fn settle_fixed(
        &self,
        root: usize,
        reverse: bool,
        paths: &mut Paths,
        mut unsettled: usize,
        limit: (i128, i128),
        work: &mut Work<'_>,
    ) -> Result<bool, StopReason> {
        let mut queue = BinaryHeap::new();
        paths.touched.push(root);
        paths.fixed[root] = Some((0, 0));
        paths.parent[root] = None;
        queue.push(Reverse((0_i128, 0_i128, root)));
        while let Some(Reverse((real, infinitesimal, node))) = queue.pop() {
            if !work.take()? {
                return Ok(false);
            }
            let value = (real, infinitesimal);
            if paths.fixed[node] != Some(value) {
                continue;
            }
            if value > limit {
                break;
            }
            if paths.goal[node] {
                unsettled -= 1;
                if unsettled == 0 {
                    break;
                }
            }
            let adjacency = if reverse {
                &self.incoming[node]
            } else {
                &self.outgoing[node]
            };
            for &index in adjacency {
                if !work.take()? {
                    return Ok(false);
                }
                let edge = &self.edges[index];
                if !edge.strong {
                    continue;
                }
                let next_node = if reverse { edge.from } else { edge.to };
                let weight = edge.fixed.expect("exact edge weight");
                let from = self.fixed_potential[edge.from].expect("exact potential");
                let to = self.fixed_potential[edge.to].expect("exact potential");
                let reduced = (
                    i128::from(weight.0) + i128::from(from.0) - i128::from(to.0),
                    i128::from(weight.1) + i128::from(from.1) - i128::from(to.1),
                );
                debug_assert!(reduced >= (0, 0));
                let next = (value.0 + reduced.0, value.1 + reduced.1);
                if paths.fixed[next_node].is_none_or(|old| next < old) {
                    if paths.fixed[next_node].is_none() {
                        paths.touched.push(next_node);
                    }
                    paths.fixed[next_node] = Some(next);
                    paths.parent[next_node] = Some(index);
                    queue.push(Reverse((next.0, next.1, next_node)));
                }
            }
        }
        Ok(true)
    }

    /// Keeps an emptied search for the next path search.
    fn recycle(&self, mut paths: Paths) {
        paths.reset();
        self.path_scratch.borrow_mut().push(paths);
    }

    fn recover(
        &self,
        paths: &Paths,
        mut node: usize,
        reverse: bool,
        tags: &mut Vec<u32>,
        work: &mut Work<'_>,
    ) -> Result<bool, StopReason> {
        while let Some(index) = paths.parent[node] {
            if !work.take()? {
                return Ok(false);
            }
            let edge = &self.edges[index];
            tags.push(edge.tag);
            node = if reverse { edge.to } else { edge.from };
        }
        Ok(true)
    }

    fn short_path(
        &self,
        target: &Target,
        work: &mut Work<'_>,
    ) -> Result<Option<Vec<u32>>, StopReason> {
        if let Some(&index) = self.strongest.get(&(target.from, target.to)) {
            if self.edges[index].weight <= target.weight {
                return Ok(Some(vec![self.edges[index].tag]));
            }
        }
        for &first in &self.outgoing[target.from] {
            if !work.take()? {
                return Ok(None);
            }
            let first = &self.edges[first];
            let Some(&second) = self.strongest.get(&(first.to, target.to)) else {
                continue;
            };
            let second = &self.edges[second];
            if first.weight.add(&second.weight) <= target.weight {
                return Ok(Some(vec![first.tag, second.tag]));
            }
        }
        Ok(None)
    }

    fn propose(
        &self,
        tag: u32,
        mut tags: Vec<u32>,
        table: &AtomTable,
        asserted: &FxHashSet<Literal>,
        proposals: &mut Proposals,
        work: &mut Work<'_>,
    ) -> Result<(), StopReason> {
        let bound = table.bound(tag).unwrap();
        let target = bound.literal;
        if asserted.contains(&target) || proposals.emitted.contains(&target) {
            return Ok(());
        }
        let Recipe::Bounds(required) = table.recipe_for(target).unwrap() else {
            return Ok(());
        };
        if proposals.inequalities_only
            && !matches!(table.recipe_for(target.complement()).unwrap(), Recipe::Bounds(tags) if tags.len() == 1)
        {
            return Ok(());
        }
        for &other in required {
            if other == tag {
                continue;
            }
            let Some(other) = self
                .targets
                .rows
                .get(usize::try_from(other).expect("bound capacity"))
                .and_then(Option::as_ref)
            else {
                return Ok(());
            };
            let Some(path) = self.short_path(other, work)? else {
                return Ok(());
            };
            tags.extend(path);
        }
        assert!(tags.iter().all(|tag| {
            let literal = table.bound(*tag).unwrap().literal;
            asserted.contains(&literal) && literal != target
        }));
        proposals.emitted.insert(target);
        proposals.result.push((target, tags));
        Ok(())
    }

    #[cfg(any(test, not(feature = "certify")))]
    pub(crate) fn propagations(
        &mut self,
        table: &AtomTable,
        asserted: &FxHashSet<Literal>,
        control: &CheckControl,
    ) -> Result<Vec<(Literal, Vec<Literal>)>, StopReason> {
        control.poll()?;
        let result = self.propagations_body(table, asserted, control, CALLBACK_WORK, None, false);
        control.poll()?;
        result.map(|proposals| {
            proposals
                .into_iter()
                .map(|(target, tags)| {
                    let literals: BTreeSet<_> = tags
                        .into_iter()
                        .map(|tag| table.bound(tag).unwrap().literal)
                        .collect();
                    (target, literals.into_iter().collect())
                })
                .collect()
        })
    }

    pub(crate) fn propagation_conflicts(
        &mut self,
        table: &AtomTable,
        asserted: &FxHashSet<Literal>,
        control: &CheckControl,
        remaining: &mut usize,
    ) -> Result<Vec<(Literal, Conflict)>, StopReason> {
        control.poll()?;
        let spent = Cell::new(0);
        let result = self.propagations_body(
            table,
            asserted,
            control,
            CALLBACK_WORK.min(*remaining),
            Some(&spent),
            true,
        );
        *remaining -= spent.get();
        control.account_work(spent.get());
        let mut conflicts = Vec::new();
        for (target, mut tags) in result? {
            let Recipe::Bounds(opposite) = table.recipe_for(target.complement()).unwrap() else {
                unreachable!("inequality target has a bound negation");
            };
            tags.extend_from_slice(opposite);
            conflicts.push((target, merge_premises(&tags, control)?));
        }
        control.poll()?;
        Ok(conflicts)
    }

    fn propagations_body(
        &mut self,
        table: &AtomTable,
        asserted: &FxHashSet<Literal>,
        control: &CheckControl,
        allowance: usize,
        spent: Option<&Cell<usize>>,
        inequalities_only: bool,
    ) -> Result<Vec<(Literal, Vec<u32>)>, StopReason> {
        assert_eq!(self.applied, self.edges.len());
        let start = self.propagated;
        self.propagated = self.applied;
        let mut setup = Work {
            left: allowance,
            control,
            spent,
        };
        let mut settled = true;
        for tag in 0..table.bound_count() {
            if !setup.take()?
                || pending_target(
                    table,
                    table.bound(u32::try_from(tag).unwrap()).unwrap().literal,
                    asserted,
                    inequalities_only,
                )
            {
                settled = false;
                break;
            }
        }
        if settled {
            return Ok(Vec::new());
        }
        self.targets
            .refresh(table, self.potential.len(), &mut setup)?;
        let mut remaining = setup.left;
        let mut proposals = Proposals {
            inequalities_only,
            ..Proposals::default()
        };
        let mut searched = BTreeSet::new();
        for index in start..self.applied {
            if index.is_multiple_of(CONTROL_POLL_INTERVAL) {
                control.poll()?;
            }
            if remaining == 0 || proposals.result.len() >= MAX_PROPOSALS {
                break;
            }
            let edge = &self.edges[index];
            if edge
                .previous
                .is_some_and(|old| self.edges[old].weight <= edge.weight)
            {
                continue;
            }
            let allowance = remaining.min(EDGE_WORK);
            let mut work = Work {
                left: allowance,
                control,
                spent,
            };
            for reverse in [false, true] {
                let root = if reverse { edge.to } else { edge.from };
                if !searched.insert((root, reverse)) {
                    continue;
                }
                let candidates = if reverse {
                    &self.targets.to[root]
                } else {
                    &self.targets.from[root]
                };
                // The pending targets' far endpoints, and the largest reduced distance at which one is implied:
                // a target from `u` to `v` of weight `w` is implied by a path of reduced cost at most
                // `w + potential(u) - potential(v)`.
                let mut goals = Vec::new();
                let mut limit: Option<Delta> = None;
                let mut exhausted = false;
                for &tag in candidates {
                    if !work.take()? {
                        exhausted = true;
                        break;
                    }
                    let literal = table.bound(tag).unwrap().literal;
                    if pending_target(table, literal, asserted, inequalities_only)
                        && !proposals.emitted.contains(&literal)
                    {
                        let target = self.targets.rows
                            [usize::try_from(tag).expect("bound capacity")]
                        .as_ref()
                        .unwrap();
                        let endpoint = if reverse { target.from } else { target.to };
                        let reduced = target
                            .weight
                            .add(&self.potential[target.from])
                            .sub(&self.potential[target.to]);
                        if limit.as_ref().is_none_or(|limit| reduced > *limit) {
                            limit = Some(reduced);
                        }
                        goals.push(endpoint);
                    }
                }
                let Some(limit) = limit.filter(|_| !exhausted) else {
                    continue;
                };
                let Some(paths) = self.paths(root, reverse, &goals, &limit, &mut work)? else {
                    break;
                };
                for &tag in candidates {
                    if proposals.result.len() >= MAX_PROPOSALS || !work.take()? {
                        break;
                    }
                    let bound = table.bound(tag).unwrap();
                    if !pending_target(table, bound.literal, asserted, inequalities_only)
                        || proposals.emitted.contains(&bound.literal)
                    {
                        continue;
                    }
                    let target = self.targets.rows[usize::try_from(tag).expect("bound capacity")]
                        .as_ref()
                        .unwrap();
                    let endpoint = if reverse { target.from } else { target.to };
                    if paths.distance[endpoint]
                        .as_ref()
                        .is_none_or(|distance| *distance > target.weight)
                    {
                        continue;
                    }
                    let mut tags = Vec::new();
                    if !self.recover(&paths, endpoint, reverse, &mut tags, &mut work)? {
                        break;
                    }
                    self.propose(tag, tags, table, asserted, &mut proposals, &mut work)?;
                }
                self.recycle(paths);
            }
            remaining -= allowance - work.left;
        }
        Ok(proposals.result)
    }
}
