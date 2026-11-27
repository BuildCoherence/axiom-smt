use super::*;
use crate::check_control::ResourceKind;

pub(in crate::engine::theory::lra) struct LemmaSearch {
    prepared: Prepared<Lemma>,
    booleans: Vec<(IrId, Lit)>,
    previous: Rc<CheckControl>,
    pending: Option<SolveResult>,
}

impl LemmaSearch {
    #[cfg(test)]
    pub(in crate::engine::theory::lra) fn reservation_counts(&self) -> (usize, usize) {
        let plugin = self
            .prepared
            .solver
            .theory()
            .arithmetic(super::super::ARITHMETIC);
        (plugin.cost.branches, plugin.cost.disequality)
    }

    pub(in crate::engine::theory::lra) fn new(
        problem: &Problem,
        input: Rc<Input>,
        control: Rc<CheckControl>,
        pivot_budget: usize,
    ) -> Result<Self, Failure> {
        let mut sources = input.boolean_nodes.clone();
        sources.extend(checked::source_nodes(&input, &control)?);
        let assertions: Vec<_> = problem
            .assertions
            .iter()
            .map(|&index| input.boolean_nodes[index])
            .collect();
        let constants: Vec<_> = input
            .variables
            .iter()
            .enumerate()
            .map(|(index, &node)| DeclaredConstant {
                name: format!("x{index}"),
                node,
                sort: input.real,
            })
            .collect();
        let (mut prepared, encoded) = prepare_with_mode(
            Encoding::Problem(problem),
            input,
            &constants,
            OriginalRoots {
                assertions: &assertions,
                assumptions: &[],
                sources: &sources,
                lemmas: &[],
            },
            control.clone(),
            pivot_budget,
            Lemma,
            runtime::Search::LeastFill(None),
            false,
        )?;
        let booleans = match encoded {
            Ok(booleans) => booleans,
            Err(graph::EncodeFailure::Stopped(stop)) => {
                return Err(OriginalError::Stopped(stop).into())
            }
            Err(graph::EncodeFailure::Step(_)) => {
                return Err(match control.poll() {
                    Err(stop) => OriginalError::Stopped(stop).into(),
                    Ok(()) => RealArithmeticRefusal::ClauseMismatch.into(),
                })
            }
        };
        prepared
            .solver
            .theory_mut()
            .arithmetic_mut(super::super::ARITHMETIC)
            .checked
            .as_mut()
            .unwrap()
            .recovery = Some(checked::SplitRecovery::default());
        Ok(Self {
            prepared,
            booleans,
            previous: control,
            pending: None,
        })
    }

    pub(in crate::engine::theory::lra) fn advance(
        &mut self,
        problem: &Problem,
        control: Rc<CheckControl>,
    ) -> Result<Run, Failure> {
        control.poll().map_err(OriginalError::Stopped)?;
        if !Rc::ptr_eq(&self.previous, &control) {
            if !self.previous.work_stopped() {
                return Err(RealArithmeticRefusal::ClauseMismatch.into());
            }
            let captured = self.prepared.stats.borrow();
            if !matches!(
                captured.refusal,
                None | Some(RealArithmeticRefusal::Stopped(
                    StopReason::ResourceExhausted(ResourceKind::Steps)
                ))
            ) {
                return Err(captured.refusal.clone().unwrap().into());
            }
            drop(captured);
            let hub = self.prepared.solver.theory_mut();
            let plugin = hub.arithmetic_mut(super::super::ARITHMETIC);
            if !Rc::ptr_eq(&plugin.input, &self.prepared.input) {
                return Err(RealArithmeticRefusal::ClauseMismatch.into());
            }
            if self.pending.is_none() {
                if !matches!(
                    plugin.interrupted,
                    None | Some(IncompleteKind::LraStopped(StopReason::ResourceExhausted(
                        ResourceKind::Steps
                    )))
                ) {
                    return Err(RealArithmeticRefusal::ClauseMismatch.into());
                }
                plugin.interrupted = None;
                plugin.confirmed = false;
            }
            let mut checked = plugin.checked.take().unwrap();
            checked.begin_solve(control.clone());
            let synchronized = checked.synchronize(plugin);
            plugin.checked = Some(checked);
            plugin.solve_control = Some(control.clone());
            hub.bind_arithmetic(self.prepared.input.clone(), control.clone());
            // Recovery replays all source metadata before another clause or answer is accepted.
            self.previous = control.clone();
            synchronized.map_err(OriginalError::Stopped)?;
            self.prepared
                .solver
                .with_artifacts_and_certificate(|_, sink| sink.drain())
                .map_err(|_| match control.poll() {
                    Err(stop) => RealArithmeticRefusal::Stopped(stop),
                    Ok(()) => RealArithmeticRefusal::ClauseMismatch,
                })?;
        }
        let mut stopped = None;
        if self.pending.is_none() {
            let raw = self
                .prepared
                .solver
                .solve(&[], &mut || match control.poll() {
                    Ok(()) => false,
                    Err(stop) => {
                        stopped = Some(stop);
                        true
                    }
                });
            if !control.work_stopped() {
                self.pending = Some(raw);
            }
            if self.pending.is_none() {
                return read_result(
                    &mut self.prepared,
                    Encoding::Problem(problem),
                    control,
                    &self.booleans,
                    raw,
                    stopped,
                    None,
                    Phase::Solve,
                    false,
                );
            }
        }
        read_result(
            &mut self.prepared,
            Encoding::Problem(problem),
            control,
            &self.booleans,
            self.pending.unwrap(),
            stopped,
            None,
            Phase::Solve,
            false,
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::query::CheckLimits;

    fn problem() -> Problem {
        crate::engine::lra::atoms::loop_tests::parse_problem(
            "fractional\tconjunctions\t4\tE:2,0,0,0:0:0,1,0,0:1;E:0,0,2,0:0:0,0,0,1:1\ta,0;a,1\t0,1\tsat")
    }
    fn parent() -> Rc<CheckControl> {
        Rc::new(CheckControl::new(&CheckLimits::default()))
    }
    fn prepared(problem: &Problem, control: &Rc<CheckControl>, branches: usize) -> LemmaSearch {
        let input = super::super::super::integer_join::input(problem, control, true, branches)
            .unwrap_or_else(|_| panic!("input"));
        LemmaSearch::new(problem, input, control.clone(), 100_000).unwrap()
    }
    fn exhaust(control: &CheckControl) {
        while control.poll().is_ok() {}
    }

    #[test]
    fn checked_resume_requires_a_local_stop_and_the_same_input() {
        let problem = problem();
        let parent = parent();
        let child = Rc::new(parent.within_work(1 << 16));
        let mut search = prepared(&problem, &child, 2);
        assert!(search.advance(&problem, parent.clone()).is_err());
        exhaust(&child);
        search.prepared.input =
            super::super::super::integer_join::input(&problem, &parent, true, 2)
                .unwrap_or_else(|_| panic!("other input"));
        assert!(search.advance(&problem, parent).is_err());
    }

    #[test]
    fn checked_resume_preserves_a_semantic_refusal_and_a_global_interruption() {
        let problem = problem();
        let parent = parent();
        for semantic in [true, false] {
            let child = Rc::new(parent.within_work(1 << 16));
            let mut search = prepared(&problem, &child, 2);
            exhaust(&child);
            if semantic {
                search.prepared.stats.borrow_mut().refusal =
                    Some(RealArithmeticRefusal::ClauseMismatch);
            } else {
                search
                    .prepared
                    .solver
                    .theory_mut()
                    .arithmetic_mut(super::super::super::ARITHMETIC)
                    .interrupted = Some(IncompleteKind::LraStopped(StopReason::Cancelled));
            }
            assert!(search.advance(&problem, parent.clone()).is_err());
            if semantic {
                assert_eq!(
                    search.prepared.stats.borrow().refusal,
                    Some(RealArithmeticRefusal::ClauseMismatch)
                );
            }
        }
    }

    #[test]
    fn checked_pending_model_readout_preserves_the_point_without_another_solve() {
        let problem = problem();
        let parent = parent();
        let child = Rc::new(parent.within_work(1 << 16));
        let mut search = prepared(&problem, &child, 2);
        let first = search.advance(&problem, child.clone()).unwrap();
        assert!(matches!(first.answer, Answer::CheckedSat(_)), "{first:?}");
        let before = first.costs;
        exhaust(&child);
        let next = search.advance(&problem, parent).unwrap();
        assert!(matches!(next.answer, Answer::CheckedSat(_)), "{next:?}");
        assert_eq!(next.costs, before);
        assert_eq!(search.pending, Some(SolveResult::Sat));
    }

    #[test]
    fn checked_pending_branch_refusal_is_not_resumed_as_a_fresh_search() {
        let _patching = crate::engine::theory::lia::patch_test::without_patching();
        let problem = problem();
        let parent = parent();
        let child = Rc::new(parent.within_work(1 << 16));
        let mut search = prepared(&problem, &child, 1);
        let first = search.advance(&problem, child.clone()).unwrap();
        assert!(matches!(first.answer, Answer::Incomplete(_)));
        exhaust(&child);
        let next = search.advance(&problem, parent).unwrap();
        assert!(matches!(next.answer, Answer::Incomplete(_)));
        assert_eq!(next.costs, first.costs);
        assert_eq!(search.pending, Some(SolveResult::Unknown));
    }

    #[test]
    fn checked_root_satisfied_replay_does_not_retire_the_search() {
        let problem = crate::engine::lra::atoms::loop_tests::parse_problem(
            "root_replay\tconjunctions\t1\tL:1:0:0:0\ta,0;a,0\t0,1\tsat",
        );
        let parent = parent();
        let child = Rc::new(parent.within_work(1 << 16));
        let mut search = prepared(&problem, &child, 2);
        let atom = search.prepared.input.atoms[0].0;
        let plugin = search
            .prepared
            .solver
            .theory_mut()
            .arithmetic_mut(super::super::super::ARITHMETIC);
        let local = plugin.prepared[&atom];
        let physical = plugin.physical(local);
        let mut checked = plugin.checked.take().unwrap();
        checked
            .integer_split(plugin, &[local, local.complement()], &[physical, !physical])
            .unwrap();
        plugin.checked = Some(checked);
        let raw = search.prepared.solver.solve(&[], &mut || {
            exhaust(&child);
            true
        });
        assert_eq!(raw, SolveResult::Unknown);
        assert!(child.work_stopped());
        assert_eq!(search.prepared.solver.stats().decisions, 0);
        assert!(search.pending.is_none());
        let next = search.advance(&problem, parent).unwrap();
        assert!(matches!(next.answer, Answer::CheckedSat(_)), "{next:?}");
    }
}
