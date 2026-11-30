use super::*;
use crate::check_control::{CheckControl, StopReason};
use crate::engine::lra::atoms::AtomTable;

const MAX_DIFFERENCE_VARIABLES: usize = 1000;
const SMALL_DIFFERENCE_VARIABLES: usize = 200;
const INTEGER_ATOM_DENSITY: usize = 10;
#[cfg(feature = "certify")]
const SMALL_CHECKED_INTEGER_VARIABLES: usize = 64;
#[cfg(not(feature = "certify"))]
const PATH_REASON_BIT: u32 = 1 << 31;

#[derive(Debug, Eq, PartialEq)]
struct Profile {
    variables: usize,
    atoms: usize,
    equalities: usize,
}

impl Profile {
    fn read(table: &AtomTable, control: &CheckControl) -> Result<Option<Self>, StopReason> {
        let mut variables = BTreeSet::new();
        let mut atoms = 0;
        let mut equalities = 0;
        for atom in 0..table.atom_count() {
            control.poll()?;
            let literal = Literal(u32::try_from(atom).expect("atom capacity") * 2);
            let (terms, relation, _) = table.normalized_parts(literal).expect("table atom");
            if terms.len() > 2
                || terms
                    .get(1)
                    .is_some_and(|(_, coefficient)| *coefficient != rational(-1))
            {
                return Ok(None);
            }
            if terms.is_empty() {
                continue;
            }
            for &(variable, _) in terms {
                variables.insert(variable);
            }
            if terms.len() == 1 {
                variables.insert(table.problem_variables());
            }
            atoms += 1;
            equalities += usize::from(matches!(relation, Relation::Equal | Relation::Distinct));
        }
        Ok(Some(Self {
            variables: variables.len(),
            atoms,
            equalities,
        }))
    }

    fn selects_difference(&self) -> bool {
        self.variables < MAX_DIFFERENCE_VARIABLES
            && (self.variables <= SMALL_DIFFERENCE_VARIABLES
                || self.equalities == 0
                || self.atoms >= INTEGER_ATOM_DENSITY * self.variables)
    }

    #[cfg(feature = "certify")]
    fn selects_checked_difference(&self, integer: bool) -> bool {
        self.selects_difference()
            && (!integer
                || self.variables <= SMALL_CHECKED_INTEGER_VARIABLES
                || self.equalities != 0)
    }
}

impl LraPlugin {
    #[cfg(not(feature = "certify"))]
    pub(super) fn push_difference_level(&mut self) {
        if self.solver.uses_difference() {
            self.path_marks.push(self.path_reasons.len());
        }
    }

    #[cfg(not(feature = "certify"))]
    pub(super) fn pop_difference_levels(&mut self, count: usize) {
        if self.solver.uses_difference() {
            let keep = self.path_marks.len() - count;
            self.path_reasons.truncate(self.path_marks[keep]);
            self.path_marks.truncate(keep);
        }
    }

    pub(super) fn difference_eligible(&self, control: &CheckControl) -> Result<bool, StopReason> {
        if self.input.integer_vars.is_empty()
            || self.input.integer_vars.len() != self.input.variables.len()
            || self.solver.table().row_count() == 0
        {
            return Ok(false);
        }
        Ok(Profile::read(self.solver.table(), control)?
            .is_some_and(|profile| profile.selects_difference()))
    }

    #[cfg(not(feature = "certify"))]
    pub(super) fn select_integer_difference(
        &mut self,
        control: &CheckControl,
    ) -> Result<(), StopReason> {
        if self.difference_eligible(control)? {
            self.solver.enable_difference(control)?;
        }
        Ok(())
    }

    #[cfg(not(feature = "certify"))]
    pub(super) fn propagate_difference(
        &mut self,
        cx: &mut PluginCtx<'_, '_>,
    ) -> Option<PluginCheck> {
        if self.checked.is_some() || !self.solver.uses_difference() {
            return None;
        }
        self.propagate_difference_active(cx)
    }

    #[cfg(not(feature = "certify"))]
    #[inline(never)]
    fn propagate_difference_active(&mut self, cx: &mut PluginCtx<'_, '_>) -> Option<PluginCheck> {
        let proposals = match self.solver.path_propagations(cx.check_control()) {
            Ok(proposals) => proposals,
            Err(reason) => return Some(self.certificate_stop(reason)),
        };
        let mut progress = false;
        for (target, premises) in proposals {
            #[cfg(test)]
            recheck_proposal(self.solver.table(), target, &premises);
            let Some(&positive) = self.physical.get(&target.atom()) else {
                continue;
            };
            let literal = if target.positive() {
                positive
            } else {
                !positive
            };
            if cx.value(literal).is_true() {
                continue;
            }
            let antecedents: Vec<_> = premises
                .iter()
                .map(|&premise| self.physical(premise))
                .collect();
            assert!(antecedents
                .iter()
                .all(|&premise| cx.value(premise).is_true()));
            let index = u32::try_from(self.path_reasons.len()).expect("path reason capacity");
            assert!(index < PATH_REASON_BIT);
            self.path_reasons.push(antecedents);
            cx.propagate(literal, ExplanationKey(index | PATH_REASON_BIT));
            progress = true;
        }
        progress.then_some(PluginCheck::Progress)
    }

    #[cfg(not(feature = "certify"))]
    pub(super) fn explain_difference(&self, reason: ExplanationKey, out: &mut Vec<Lit>) -> bool {
        if reason.0 & PATH_REASON_BIT == 0 {
            return false;
        }
        out.extend_from_slice(
            &self.path_reasons
                [usize::try_from(reason.0 & !PATH_REASON_BIT).expect("path reason index")],
        );
        true
    }

    #[cfg(feature = "certify")]
    pub(super) fn select_checked_difference(
        &mut self,
        control: &CheckControl,
    ) -> Result<(), StopReason> {
        if (!self.input.integer_vars.is_empty()
            && self.input.integer_vars.len() != self.input.variables.len())
            || self.solver.table().row_count() == 0
        {
            return Ok(());
        }
        if Profile::read(self.solver.table(), control)?.is_some_and(|profile| {
            profile.selects_checked_difference(!self.input.integer_vars.is_empty())
        }) {
            self.solver.enable_difference(control)?;
        }
        Ok(())
    }

    pub(super) fn difference_branch(
        &self,
        control: &CheckControl,
    ) -> Result<
        Option<(
            super::super::lia::IntegerAtom,
            super::super::lia::IntegerAtom,
        )>,
        StopReason,
    > {
        if !self.solver.uses_difference() {
            return Ok(None);
        }
        let point = self.solver.model().expect("feasible graph point");
        for &literal in self.solver.assertion_order() {
            control.poll()?;
            let normalized = self
                .solver
                .table()
                .normalized(literal)
                .expect("asserted literal");
            if !matches!(normalized.relation, Relation::Less | Relation::Greater) {
                continue;
            }
            let value = point
                .evaluate(&Expression {
                    terms: normalized.terms.clone(),
                    constant: rational(0),
                })
                .expect("bound variables");
            if value.denominator() == ExactInteger::from(1) {
                continue;
            }
            let (mut upper, mut lower) = super::super::lia::branch_cut(0, &value);
            let (
                super::super::lia::IntegerAtom::Atom { terms: left, .. },
                super::super::lia::IntegerAtom::Atom { terms: right, .. },
            ) = (&mut upper, &mut lower)
            else {
                unreachable!("branch atoms")
            };
            left.clone_from(&normalized.terms);
            *right = normalized.terms;
            return Ok(Some((upper, lower)));
        }
        Ok(None)
    }
}

#[cfg(all(test, not(feature = "certify")))]
fn recheck_proposal(table: &AtomTable, target: Literal, premises: &[Literal]) {
    fn refuted(mut solver: crate::engine::lra::atoms::solver::AtomSolver) {
        use crate::engine::lra::atoms::solver::Check;
        let control = CheckControl::new(&crate::query::CheckLimits::default());
        match solver.check(&control, usize::MAX).unwrap() {
            Check::Conflict { explanation, .. } => assert!(
                crate::engine::lra::atoms::tests::accepts(&solver, &explanation),
                "difference proposal fails independent Farkas check"
            ),
            Check::SplitNeeded { clause } => {
                let branches: Vec<_> = clause
                    .into_iter()
                    .filter(|literal| !solver.asserted().contains(&literal.complement()))
                    .collect();
                assert!(!branches.is_empty());
                for literal in branches {
                    let mut branch = solver.clone();
                    branch.assert(literal).unwrap();
                    refuted(branch);
                }
            }
            other => panic!("difference proposal does not refute its negation: {other:?}"),
        }
    }
    if crate::engine::recompute_switch::gate_farkas_recheck() {
        let mut solver = crate::engine::lra::atoms::solver::AtomSolver::new(table.clone());
        for &premise in premises {
            solver.assert(premise).unwrap();
        }
        solver.assert(target.complement()).unwrap();
        refuted(solver);
    }
}

#[cfg(all(test, not(feature = "certify")))]
mod tests {
    use super::*;

    #[test]
    fn proposal_recheck_refutes_inequality_and_both_equality_branches() {
        let _recomputes = crate::engine::recompute_switch::set_off_for_test(false);
        for relation in [Relation::Less, Relation::Equal] {
            let mut table = AtomTable::new(3).unwrap();
            let mut atom = |a, b, value| {
                table
                    .intern(
                        &Expression {
                            terms: vec![(a, rational(1)), (b, rational(-1))],
                            constant: rational(0),
                        },
                        relation,
                        &Expression {
                            terms: Vec::new(),
                            constant: rational(value),
                        },
                    )
                    .unwrap()
            };
            let first = atom(0, 1, 1);
            let second = atom(1, 2, 2);
            let target = atom(0, 2, 3);
            recheck_proposal(&table, target, &[first, second]);
        }
    }

    #[test]
    fn selector_preserves_the_fixed_variable_equality_and_density_boundaries() {
        let selected = |variables, atoms, equalities| {
            Profile {
                variables,
                atoms,
                equalities,
            }
            .selects_difference()
        };
        assert!(selected(200, 1, 1));
        assert!(selected(200, 1, 0));
        assert!(!selected(201, 1, 1));
        assert!(selected(999, 1, 0));
        assert!(!selected(1000, 100_000, 0));
        assert!(!selected(201, 2009, 1));
        assert!(selected(201, 2010, 1));
    }

    #[test]
    fn selector_counts_normalized_atoms_endpoints_and_zero_and_refuses_general_rows() {
        fn intern(table: &mut AtomTable, terms: &[(u32, &str)], relation: Relation, value: &str) {
            table
                .intern(
                    &Expression {
                        terms: terms
                            .iter()
                            .map(|(variable, coefficient)| {
                                (*variable, ExactRational::parse(coefficient).unwrap())
                            })
                            .collect(),
                        constant: ExactRational::parse("0").unwrap(),
                    },
                    relation,
                    &Expression {
                        terms: Vec::new(),
                        constant: ExactRational::parse(value).unwrap(),
                    },
                )
                .unwrap();
        }
        let control = CheckControl::new(&crate::query::CheckLimits::default());
        let mut table = AtomTable::new(300).unwrap();
        intern(&mut table, &[(7, "1"), (9, "-1")], Relation::Equal, "0");
        intern(&mut table, &[(7, "1"), (9, "-1")], Relation::Equal, "0");
        intern(
            &mut table,
            &[(9, "1")],
            Relation::LessEqual,
            "100000000000000000000000000000000000",
        );
        intern(&mut table, &[], Relation::LessEqual, "0");
        assert_eq!(
            Profile::read(&table, &control).unwrap(),
            Some(Profile {
                variables: 3,
                atoms: 2,
                equalities: 1
            })
        );
        intern(&mut table, &[(7, "1"), (8, "1")], Relation::LessEqual, "0");
        assert_eq!(Profile::read(&table, &control).unwrap(), None);
        let cancellation = crate::query::CancellationToken::new();
        cancellation.cancel();
        let stopped = CheckControl::new(&crate::query::CheckLimits {
            cancellation: Some(cancellation),
            ..Default::default()
        });
        assert_eq!(Profile::read(&table, &stopped), Err(StopReason::Cancelled));
    }

    #[test]
    fn selector_keeps_real_and_mixed_inputs_on_simplex() {
        use super::super::integer_join::input;
        use super::super::problem::{InputAtom, Node, Problem};
        use crate::engine::sat::SolveResult;
        let problem = Problem {
            identity: "sorts".into(),
            group: "test".into(),
            variables: 2,
            atoms: vec![InputAtom {
                left: Expression {
                    terms: vec![(0, rational(1)), (1, rational(-1))],
                    constant: rational(0),
                },
                relation: Relation::LessEqual,
                right: Expression {
                    terms: Vec::new(),
                    constant: rational(0),
                },
            }],
            nodes: vec![Node::Atom(0)],
            assertions: Vec::new(),
            expected: SolveResult::Sat,
        };
        for integer_variables in [vec![], vec![0], vec![0, 1]] {
            let control = Rc::new(CheckControl::new(&crate::query::CheckLimits::default()));
            let mut prepared =
                input(&problem, &control, false, 1000).unwrap_or_else(|_| panic!("input"));
            Rc::get_mut(&mut prepared).unwrap().integer_vars =
                integer_variables.iter().copied().collect();
            let hub =
                super::super::runtime::controlled_default_integer_hub(prepared, control, 1000)
                    .unwrap();
            assert_eq!(
                hub.arithmetic(ARITHMETIC).solver.uses_difference(),
                integer_variables.len() == 2
            );
        }
    }

    #[test]
    fn selected_default_graph_decides_cycles_and_returns_integral_models() {
        use super::super::integer_join::{check_integer_default, JoinAnswer};
        use super::super::problem::Problem;
        use crate::engine::lra::atoms::loop_tests::{InputAtom, Node};
        use crate::engine::sat::SolveResult;
        for (bound, expected) in [(-1, SolveResult::Unsat), (0, SolveResult::Sat)] {
            let atoms = [(0, 1, 0), (1, 2, 0), (2, 0, bound)]
                .into_iter()
                .map(|(a, b, c)| InputAtom {
                    left: Expression {
                        terms: vec![(a, rational(1)), (b, rational(-1))],
                        constant: rational(0),
                    },
                    relation: Relation::LessEqual,
                    right: Expression {
                        terms: Vec::new(),
                        constant: rational(c),
                    },
                })
                .collect();
            let problem = Problem {
                identity: "cycle".into(),
                group: "test".into(),
                variables: 3,
                atoms,
                nodes: vec![Node::Atom(0), Node::Atom(1), Node::Atom(2)],
                assertions: vec![0, 1, 2],
                expected,
            };
            let run = check_integer_default(
                &problem,
                Rc::new(CheckControl::new(&crate::query::CheckLimits::default())),
                1000,
                1,
            );
            assert_eq!(run.raw, expected, "{run:?}");
            match run.answer {
                JoinAnswer::DefaultSat { values } => {
                    assert!(values
                        .iter()
                        .all(|value| value.denominator() == ExactInteger::from(1)));
                    for atom in &problem.atoms {
                        let point = Model {
                            values: values.clone(),
                        };
                        assert!(
                            point.evaluate(&atom.left).unwrap()
                                <= point.evaluate(&atom.right).unwrap()
                        );
                    }
                }
                JoinAnswer::DefaultUnsat if expected == SolveResult::Unsat => {}
                other => panic!("{other:?}"),
            }
        }
    }

    #[test]
    fn selected_default_graph_branches_on_strict_integer_differences() {
        use super::super::integer_join::{check_integer_default, JoinAnswer};
        use super::super::problem::{InputAtom, Node, Problem};
        use crate::engine::sat::SolveResult;
        for (upper, expected) in [(1, SolveResult::Unsat), (2, SolveResult::Sat)] {
            let atom = |relation, value| InputAtom {
                left: Expression {
                    terms: vec![(0, rational(1)), (1, rational(-1))],
                    constant: rational(0),
                },
                relation,
                right: Expression {
                    terms: Vec::new(),
                    constant: rational(value),
                },
            };
            let problem = Problem {
                identity: "integer-gap".into(),
                group: "test".into(),
                variables: 2,
                atoms: vec![
                    atom(Relation::LessEqual, 0),
                    atom(Relation::GreaterEqual, upper),
                ],
                nodes: vec![Node::Atom(0), Node::Atom(1), Node::Not(0), Node::Not(1)],
                assertions: vec![2, 3],
                expected,
            };
            let run = check_integer_default(
                &problem,
                Rc::new(CheckControl::new(&crate::query::CheckLimits::default())),
                8,
                100_000,
            );
            assert_eq!(run.raw, expected, "{run:?}");
            match run.answer {
                JoinAnswer::DefaultSat { values } => {
                    assert!(values
                        .iter()
                        .all(|value| value.denominator() == ExactInteger::from(1)));
                    assert_eq!(values[0].sub(&values[1]), rational(1));
                }
                JoinAnswer::DefaultUnsat if expected == SolveResult::Unsat => {}
                other => panic!("{other:?}"),
            }
        }
    }

    #[test]
    fn selected_default_graph_anchors_published_integer_values() {
        use super::super::integer_join::{check_integer_default, JoinAnswer};
        use super::super::problem::{InputAtom, Node, Problem};
        use crate::engine::sat::SolveResult;
        let atom = |terms, relation, value| InputAtom {
            left: Expression {
                terms,
                constant: rational(0),
            },
            relation,
            right: Expression {
                terms: Vec::new(),
                constant: rational(value),
            },
        };
        let problem = Problem {
            identity: "anchors".into(),
            group: "test".into(),
            variables: 2,
            atoms: vec![
                atom(vec![(0, rational(1))], Relation::GreaterEqual, 5),
                atom(
                    vec![(0, rational(1)), (1, rational(-1))],
                    Relation::LessEqual,
                    -1,
                ),
                atom(vec![(1, rational(1))], Relation::LessEqual, 6),
            ],
            nodes: vec![Node::Atom(0), Node::Atom(1), Node::Atom(2)],
            assertions: vec![0, 1, 2],
            expected: SolveResult::Sat,
        };
        let run = check_integer_default(
            &problem,
            Rc::new(CheckControl::new(&crate::query::CheckLimits::default())),
            1000,
            100_000,
        );
        let JoinAnswer::DefaultSat { values } = run.answer else {
            panic!("{run:?}")
        };
        assert_eq!(values, vec![rational(5), rational(6)]);
    }
}
