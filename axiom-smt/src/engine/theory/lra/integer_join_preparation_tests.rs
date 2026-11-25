use super::*;
use crate::engine::lra::atoms::loop_tests::InputAtom;
use crate::query::{CancellationToken, CheckLimits};

fn q(text: &str) -> ExactRational {
    ExactRational::parse(text).unwrap()
}

fn variable(index: u32) -> Expression {
    Expression {
        terms: vec![(index, q("1"))],
        constant: q("0"),
    }
}

fn constant(value: &str) -> Expression {
    Expression {
        terms: Vec::new(),
        constant: q(value),
    }
}

fn source(variables: u32, equalities: &[(u32, &str)]) -> Problem {
    let atoms: Vec<_> = equalities
        .iter()
        .map(|&(index, value)| InputAtom {
            left: variable(index),
            relation: Relation::Equal,
            right: constant(value),
        })
        .collect();
    Problem {
        identity: "source".into(),
        group: "native".into(),
        variables,
        nodes: (0..atoms.len()).map(Node::Atom).collect(),
        assertions: (0..atoms.len()).collect(),
        atoms,
        expected: SolveResult::Unknown,
    }
}

fn control() -> Rc<CheckControl> {
    Rc::new(CheckControl::new(&CheckLimits::default()))
}

fn solve(cache: &mut IntegerPreparation, source: &Problem, default: bool) -> JoinRun {
    cache.check(source, control(), 16, 100_000, default)
}

fn values(run: JoinRun, default: bool) -> Vec<ExactRational> {
    assert_eq!(run.raw, SolveResult::Sat, "{run:?}");
    match (run.answer, default) {
        (JoinAnswer::DefaultSat { values }, true) | (JoinAnswer::CheckedSat { values }, false) => {
            values
        }
        (answer, _) => panic!("{answer:?}"),
    }
}

fn unsat(run: JoinRun, default: bool) {
    assert_eq!(run.raw, SolveResult::Unsat, "{run:?}");
    assert!(matches!(
        (run.answer, default),
        (JoinAnswer::DefaultUnsat, true) | (JoinAnswer::CheckedUnsat, false)
    ));
}

#[test]
fn preparation_reuses_terms_but_rechecks_current_atoms() {
    for default in [true, false] {
        let mut cache = IntegerPreparation::new();
        let first = source(1, &[(0, "3")]);
        assert_eq!(
            values(solve(&mut cache, &first, default), default),
            [q("3")]
        );
        let retained = cache.prepared.as_ref().unwrap();
        let variable = retained.variables[0];
        let nodes = retained.arena.as_ref().unwrap().len();
        assert_eq!(
            values(solve(&mut cache, &first, default), default),
            [q("3")]
        );
        assert_eq!(
            cache
                .prepared
                .as_ref()
                .unwrap()
                .arena
                .as_ref()
                .unwrap()
                .len(),
            nodes
        );
        let changed = source(1, &[(0, "7")]);
        assert_eq!(
            values(solve(&mut cache, &changed, default), default),
            [q("7")]
        );
        assert_eq!(cache.prepared.as_ref().unwrap().variables[0], variable);
        unsat(
            solve(&mut cache, &source(1, &[(0, "3"), (0, "7")]), default),
            default,
        );
        assert_eq!(
            values(solve(&mut cache, &first, default), default),
            [q("3")]
        );
    }
}

#[test]
fn a_compiled_atom_prefix_rechecks_relations_coefficients_and_changed_suffixes() {
    for default in [true, false] {
        let mut cache = IntegerPreparation::new();
        let mut problem = source(2, &[(0, "3"), (1, "4")]);
        assert_eq!(
            values(solve(&mut cache, &problem, default), default),
            [q("3"), q("4")]
        );
        let retained = cache.prepared.as_ref().unwrap().atom_prefix[0].node;
        problem.atoms[1].right = constant("5");
        assert_eq!(
            values(solve(&mut cache, &problem, default), default),
            [q("3"), q("5")]
        );
        assert_eq!(
            cache.prepared.as_ref().unwrap().atom_prefix[0].node,
            retained
        );
        problem.atoms[0].relation = Relation::Distinct;
        let result = values(solve(&mut cache, &problem, default), default);
        assert_ne!(result[0], q("3"));
        problem.atoms.push(InputAtom {
            left: variable(0),
            relation: Relation::Equal,
            right: constant("3"),
        });
        problem.nodes.push(Node::Atom(2));
        problem.assertions.push(2);
        unsat(solve(&mut cache, &problem, default), default);
        let mut changed = source(1, &[(0, "1")]);
        changed.atoms[0].left.terms[0].1 = q("2");
        unsat(solve(&mut cache, &changed, default), default);
        changed.atoms[0].right = constant("2");
        assert_eq!(
            values(solve(&mut cache, &changed, default), default),
            [q("1")]
        );
        let mut sum = source(2, &[(0, "3"), (1, "1")]);
        sum.atoms[0].left.terms.push((1, q("1")));
        assert_eq!(
            values(solve(&mut cache, &sum, default), default),
            [q("2"), q("1")]
        );
        let first = &mut sum.atoms[0];
        std::mem::swap(&mut first.left, &mut first.right);
        assert_eq!(
            values(solve(&mut cache, &sum, default), default),
            [q("2"), q("1")]
        );
    }
}

#[test]
fn compiled_expression_comparison_obeys_work_stops() {
    let expression = Expression {
        terms: (0..100).map(|i| (i, q("1"))).collect(),
        constant: q("0"),
    };
    let stopped = CheckControl::new(&CheckLimits::default()).within_work(3);
    assert!(matches!(
        same_expression(&expression, &expression, &stopped),
        Err(BuildFailure::Stopped(_))
    ));
}

#[test]
fn preparation_rebuilds_assertion_roots_and_boolean_nodes() {
    for default in [true, false] {
        let mut cache = IntegerPreparation::new();
        let mut problem = source(1, &[(0, "3")]);
        problem.nodes.push(Node::Not(0));
        problem.assertions = vec![0, 1];
        unsat(solve(&mut cache, &problem, default), default);
        problem.assertions = vec![0];
        assert_eq!(
            values(solve(&mut cache, &problem, default), default),
            [q("3")]
        );
        problem.nodes = vec![Node::Atom(0), Node::Not(0), Node::Or(0, 1)];
        problem.assertions = vec![2];
        assert_eq!(
            values(solve(&mut cache, &problem, default), default).len(),
            1
        );
    }
}

#[test]
fn preparation_preserves_numeric_columns_through_shrink_and_growth() {
    for default in [true, false] {
        let mut cache = IntegerPreparation::new();
        let large = source(3, &[(0, "1"), (1, "2"), (2, "3")]);
        assert_eq!(
            values(solve(&mut cache, &large, default), default),
            [q("1"), q("2"), q("3")]
        );
        let columns = cache.prepared.as_ref().unwrap().variables.clone();
        let small = source(2, &[(0, "1"), (1, "2")]);
        let result = values(solve(&mut cache, &small, default), default);
        assert_eq!(result.len(), 2);
        assert_eq!(result[1], q("2"));
        assert!(cache.prepared.is_some());
        let grown = source(4, &[(0, "4"), (1, "6"), (2, "8"), (3, "10")]);
        assert_eq!(
            values(solve(&mut cache, &grown, default), default),
            [q("4"), q("6"), q("8"), q("10")]
        );
        assert_eq!(
            &cache.prepared.as_ref().unwrap().variables[..3],
            columns.as_slice()
        );
    }
}

#[test]
fn preparation_uses_current_atom_order_for_fresh_checked_evidence() {
    for default in [true, false] {
        let mut cache = IntegerPreparation::new();
        let first = source(2, &[(0, "1"), (1, "2")]);
        assert_eq!(
            values(solve(&mut cache, &first, default), default),
            [q("1"), q("2")]
        );
        let reordered = source(2, &[(1, "2"), (0, "1")]);
        assert_eq!(
            values(solve(&mut cache, &reordered, default), default),
            [q("1"), q("2")]
        );
        unsat(
            solve(&mut cache, &source(2, &[(1, "2"), (1, "3")]), default),
            default,
        );
    }
}

fn coupled() -> Problem {
    let mut problem = source(4, &[]);
    problem.atoms = [0, 2]
        .into_iter()
        .map(|index| InputAtom {
            left: Expression {
                terms: vec![(index, q("2"))],
                constant: q("0"),
            },
            relation: Relation::Equal,
            right: Expression {
                terms: vec![(index + 1, q("1"))],
                constant: q("1"),
            },
        })
        .collect();
    problem.nodes = vec![Node::Atom(0), Node::Atom(1)];
    problem.assertions = vec![0, 1];
    problem
}

#[test]
fn preparation_keeps_secondary_model_probe_input_exclusive() {
    let _patching = crate::engine::theory::lia::patch_test::without_patching();
    let mut cache = IntegerPreparation::new();
    let problem = coupled();
    for _ in 0..2 {
        let limited = cache.check(&problem, control(), 1, 100_000, true);
        assert_eq!(limited.raw, SolveResult::Unknown);
        assert_eq!(limited.budget, Some(JoinBudget::Branches(1)));
        assert_eq!(limited.costs[3], 2);
        assert!(matches!(limited.answer, JoinAnswer::Incomplete { .. }));
        assert!(!cache
            .prepared
            .as_ref()
            .unwrap()
            .arena
            .as_ref()
            .unwrap()
            .is_empty());
        let result = values(cache.check(&problem, control(), 2, 100_000, true), true);
        for index in [0, 2] {
            assert_eq!(result[index].mul(&q("2")), result[index + 1].add(&q("1")));
        }
    }
}

#[test]
fn preparation_abandoned_during_unwind_recovers_with_the_current_query() {
    for default in [true, false] {
        let mut cache = IntegerPreparation::new();
        assert_eq!(
            values(solve(&mut cache, &source(1, &[(0, "1")]), default), default),
            [q("1")]
        );
        let abandoned = source(1, &[(0, "2")]);
        let unwind = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let (_prepared, _input) = cache
                .prepare(&abandoned, &control(), 16)
                .unwrap_or_else(|_| panic!("arithmetic preparation"));
            assert!(cache.prepared.is_none());
            panic!("abandoned prepared query");
        }));
        assert!(unwind.is_err());
        assert!(cache.prepared.is_none());
        assert_eq!(
            values(solve(&mut cache, &source(1, &[(0, "7")]), default), default),
            [q("7")]
        );
    }
}

#[test]
fn preparation_cancellation_discards_input_and_recovers() {
    for default in [true, false] {
        let mut cache = IntegerPreparation::new();
        let problem = source(1, &[(0, "1")]);
        assert_eq!(
            values(solve(&mut cache, &problem, default), default),
            [q("1")]
        );
        let token = CancellationToken::new();
        token.cancel();
        let stopped = Rc::new(CheckControl::new(&CheckLimits {
            cancellation: Some(token),
            ..CheckLimits::default()
        }));
        assert!(matches!(
            cache.check(&problem, stopped, 16, 100_000, default).answer,
            JoinAnswer::Stopped(StopReason::Cancelled)
        ));
        assert!(cache.prepared.is_none());
        assert_eq!(
            values(solve(&mut cache, &problem, default), default),
            [q("1")]
        );
    }
}

#[test]
fn preparation_partial_work_stop_discards_new_nodes() {
    for default in [true, false] {
        let mut cache = IntegerPreparation::new();
        let problem = source(1, &[(0, "1")]);
        assert_eq!(
            values(solve(&mut cache, &problem, default), default),
            [q("1")]
        );
        let mut large = source(1, &[]);
        for index in 0..100 {
            large.atoms.push(InputAtom {
                left: variable(0),
                relation: Relation::LessEqual,
                right: constant(&index.to_string()),
            });
            large.nodes.push(Node::Atom(index));
            large.assertions.push(index);
        }
        let stopped = Rc::new(CheckControl::new(&CheckLimits::default()).within_work(1024));
        let result = cache.check(&large, stopped.clone(), 16, 100_000, default);
        assert!(
            matches!(result.answer, JoinAnswer::Stopped(_)),
            "{result:?}"
        );
        assert!(stopped.work_stopped());
        assert!(cache.prepared.is_none());
        assert_eq!(
            values(solve(&mut cache, &problem, default), default),
            [q("1")]
        );
    }
}

#[test]
fn preparation_rejects_malformed_current_metadata_and_recovers() {
    for default in [true, false] {
        let mut cache = IntegerPreparation::new();
        let mut problem = source(1, &[(0, "1")]);
        assert_eq!(
            values(solve(&mut cache, &problem, default), default),
            [q("1")]
        );
        problem.assertions.push(1);
        assert!(matches!(
            solve(&mut cache, &problem, default).answer,
            JoinAnswer::Defect(_)
        ));
        assert!(cache.prepared.is_none());
        problem.assertions.pop();
        assert_eq!(
            values(solve(&mut cache, &problem, default), default),
            [q("1")]
        );
    }
}

#[test]
fn preparation_discards_an_arena_larger_than_the_live_query() {
    for default in [true, false] {
        let mut cache = IntegerPreparation::new();
        let equalities: Vec<_> = (0..16).map(|index| (index, "1")).collect();
        let large = source(16, &equalities);
        assert_eq!(
            values(solve(&mut cache, &large, default), default),
            vec![q("1"); 16]
        );
        assert!(cache.prepared.is_some());
        let small = source(1, &[(0, "1")]);
        assert_eq!(
            values(solve(&mut cache, &small, default), default),
            [q("1")]
        );
        assert!(cache.prepared.is_none());
        assert_eq!(
            values(solve(&mut cache, &small, default), default),
            [q("1")]
        );
        assert!(cache.prepared.is_some());
    }
}

#[test]
fn preparation_handles_constant_queries_without_retaining_old_integer_columns() {
    for default in [true, false] {
        let mut cache = IntegerPreparation::new();
        assert_eq!(
            values(solve(&mut cache, &source(1, &[(0, "1")]), default), default),
            [q("1")]
        );
        let mut problem = source(0, &[]);
        problem.atoms.push(InputAtom {
            left: constant("1"),
            relation: Relation::Equal,
            right: constant("1"),
        });
        problem.nodes.push(Node::Atom(0));
        problem.assertions.push(0);
        assert!(values(solve(&mut cache, &problem, default), default).is_empty());
        problem.atoms[0].relation = Relation::Distinct;
        unsat(solve(&mut cache, &problem, default), default);
    }
}

enum Continued<'a> {
    Native(Box<NativeIntegerSearch<&'a Problem>>),
    Checked(Box<CheckedIntegerSearch<'a>>),
}

#[test]
fn native_completion_follows_local_resume_to_a_current_model() {
    let problem = source(1, &[(0, "7")]);
    let mut search =
        NativeIntegerSearch::with_preparation(&problem, 16, 100_000, IntegerPreparation::new());
    assert!(!search.completed());
    let parent = control();
    let stopped = search.advance(Rc::new(parent.within_work(1)));
    assert!(matches!(stopped.answer, JoinAnswer::Stopped(_)));
    assert!(!search.completed());
    assert_eq!(values(search.advance(parent), true), [q("7")]);
    assert!(search.completed());
    assert!(search.into_preparation().epoch_for_test().is_some());
}

impl<'a> Continued<'a> {
    fn new(
        problem: &'a Problem,
        branches: usize,
        cache: IntegerPreparation,
        default: bool,
    ) -> Self {
        if default {
            Self::Native(Box::new(NativeIntegerSearch::with_preparation(
                problem, branches, 100_000, cache,
            )))
        } else {
            Self::Checked(Box::new(CheckedIntegerSearch::with_preparation(
                problem, branches, 100_000, cache,
            )))
        }
    }

    fn advance(&mut self, control: Rc<CheckControl>) -> JoinRun {
        match self {
            Self::Native(search) => search.advance(control),
            Self::Checked(search) => search.advance(control),
        }
    }

    fn finish(self) -> IntegerPreparation {
        match self {
            Self::Native(search) => (*search).into_preparation(),
            Self::Checked(search) => (*search).into_preparation(),
        }
    }
}

fn continued(
    cache: IntegerPreparation,
    problem: &Problem,
    default: bool,
) -> (JoinRun, IntegerPreparation) {
    let mut search = Continued::new(problem, 16, cache, default);
    let result = search.advance(control());
    (result, search.finish())
}

#[test]
fn continuation_preparation_reuses_an_arena_with_fresh_assertions() {
    for default in [true, false] {
        let mut problem = source(1, &[(0, "1"), (0, "2")]);
        problem.assertions = vec![0];
        let (result, cache) = continued(IntegerPreparation::new(), &problem, default);
        assert_eq!(values(result, default), [q("1")]);
        let epoch = cache.epoch_for_test().unwrap();
        problem.assertions = vec![1];
        let (result, cache) = continued(cache, &problem, default);
        assert_eq!(values(result, default), [q("2")]);
        assert_eq!(cache.epoch_for_test(), Some(epoch));
        problem.assertions = vec![0, 1];
        let (result, cache) = continued(cache, &problem, default);
        unsat(result, default);
        assert_eq!(cache.epoch_for_test(), Some(epoch));
        problem.assertions = vec![0];
        let (result, cache) = continued(cache, &problem, default);
        assert_eq!(values(result, default), [q("1")]);
        assert_eq!(cache.epoch_for_test(), Some(epoch));
    }
}

#[test]
fn continuation_preparation_preserves_columns_across_variable_count_changes() {
    for default in [true, false] {
        let large = source(3, &[(0, "1"), (1, "2"), (2, "3")]);
        let (result, cache) = continued(IntegerPreparation::new(), &large, default);
        assert_eq!(values(result, default), [q("1"), q("2"), q("3")]);
        let epoch = cache.epoch_for_test().unwrap();
        let columns = cache.prepared.as_ref().unwrap().variables.clone();
        let small = source(2, &[(0, "1"), (1, "2")]);
        let (result, cache) = continued(cache, &small, default);
        assert_eq!(values(result, default), [q("1"), q("2")]);
        assert_eq!(cache.epoch_for_test(), Some(epoch));
        let grown = source(4, &[(0, "1"), (1, "2"), (2, "3"), (3, "4")]);
        let (result, cache) = continued(cache, &grown, default);
        assert_eq!(values(result, default), [q("1"), q("2"), q("3"), q("4")]);
        assert_eq!(cache.epoch_for_test(), Some(epoch));
        assert_eq!(
            &cache.prepared.as_ref().unwrap().variables[..3],
            columns.as_slice()
        );
    }
}

#[test]
fn continuation_preparation_survives_local_search_stops() {
    let problem = coupled();
    for default in [true, false] {
        let mut retained_after_stop = false;
        for work in [0, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384] {
            let mut cache = IntegerPreparation::new();
            values(solve(&mut cache, &problem, default), default);
            let epoch = cache.epoch_for_test().unwrap();
            let parent = control();
            let child = Rc::new(parent.within_work(work));
            let mut search = Continued::new(&problem, 2, cache, default);
            let first = search.advance(child.clone());
            let stopped = child.work_stopped();
            let result = if stopped {
                assert!(matches!(first.answer, JoinAnswer::Stopped(_)), "{first:?}");
                search.advance(parent)
            } else {
                first
            };
            let result = values(result, default);
            for index in [0, 2] {
                assert_eq!(result[index].mul(&q("2")), result[index + 1].add(&q("1")));
            }
            let cache = search.finish();
            retained_after_stop |= work != 0 && stopped && cache.epoch_for_test() == Some(epoch);
            assert!(cache.epoch_for_test().is_some());
        }
        assert!(retained_after_stop);
    }
}

#[test]
fn continuation_preparation_discards_global_stops_and_recovers() {
    for default in [true, false] {
        let problem = source(1, &[(0, "1")]);
        let mut cache = IntegerPreparation::new();
        values(solve(&mut cache, &problem, default), default);
        let mut search = Continued::new(&problem, 16, cache, default);
        let token = CancellationToken::new();
        token.cancel();
        let stopped = Rc::new(CheckControl::new(&CheckLimits {
            cancellation: Some(token),
            ..CheckLimits::default()
        }));
        assert!(matches!(
            search.advance(stopped).answer,
            JoinAnswer::Stopped(StopReason::Cancelled)
        ));
        let cache = search.finish();
        assert!(cache.epoch_for_test().is_none());
        let (result, _) = continued(cache, &source(1, &[(0, "7")]), default);
        assert_eq!(values(result, default), [q("7")]);
    }
}

#[test]
fn continuation_preparation_discards_current_metadata_errors() {
    for default in [true, false] {
        let mut problem = source(1, &[(0, "1")]);
        let mut cache = IntegerPreparation::new();
        values(solve(&mut cache, &problem, default), default);
        problem.assertions.push(1);
        let (result, cache) = continued(cache, &problem, default);
        assert!(matches!(result.answer, JoinAnswer::Defect(_)));
        assert!(cache.epoch_for_test().is_none());
        problem.assertions.pop();
        let (result, _) = continued(cache, &problem, default);
        assert_eq!(values(result, default), [q("1")]);
    }
}

#[test]
fn continuation_preparation_discards_an_abandoned_partial_search() {
    for default in [true, false] {
        let problem = coupled();
        let mut abandoned = false;
        for work in 0..=4096 {
            let mut cache = IntegerPreparation::new();
            values(solve(&mut cache, &problem, default), default);
            let mut search = Continued::new(&problem, 2, cache, default);
            let child = Rc::new(control().within_work(work));
            let result = search.advance(child.clone());
            let prepared = match &search {
                Continued::Native(search) => search.has_prepared_input(),
                Continued::Checked(search) => search.has_prepared_input(),
            };
            if !child.work_stopped() || !prepared {
                continue;
            }
            assert!(matches!(result.answer, JoinAnswer::Stopped(_)));
            let cache = search.finish();
            assert!(cache.epoch_for_test().is_none());
            let (result, _) = continued(cache, &source(1, &[(0, "7")]), default);
            assert_eq!(values(result, default), [q("7")]);
            abandoned = true;
            break;
        }
        assert!(abandoned);
    }
}

#[test]
fn continuation_preparation_returns_an_untouched_cache_before_the_first_slice() {
    for default in [true, false] {
        let problem = source(1, &[(0, "1")]);
        let mut cache = IntegerPreparation::new();
        values(solve(&mut cache, &problem, default), default);
        let epoch = cache.epoch_for_test().unwrap();
        let cache = Continued::new(&problem, 16, cache, default).finish();
        assert_eq!(cache.epoch_for_test(), Some(epoch));
        let (result, cache) = continued(cache, &problem, default);
        assert_eq!(values(result, default), [q("1")]);
        assert_eq!(cache.epoch_for_test(), Some(epoch));
    }
}

#[test]
fn continuation_preparation_keeps_the_secondary_probe_input_exclusive() {
    let _patching = crate::engine::theory::lia::patch_test::without_patching();
    let problem = coupled();
    let mut cache = IntegerPreparation::new();
    for _ in 0..2 {
        let mut search = Continued::new(&problem, 1, cache, true);
        let limited = search.advance(control());
        assert_eq!(limited.budget, Some(JoinBudget::Branches(1)));
        assert_eq!(limited.costs[3], 2);
        assert!(matches!(limited.answer, JoinAnswer::Incomplete { .. }));
        cache = search.finish();
        assert!(cache.epoch_for_test().is_some());
        let mut search = Continued::new(&problem, 2, cache, true);
        let result = values(search.advance(control()), true);
        for index in [0, 2] {
            assert_eq!(result[index].mul(&q("2")), result[index + 1].add(&q("1")));
        }
        cache = search.finish();
    }
}
