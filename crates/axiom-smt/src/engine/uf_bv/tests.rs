use super::*;
use crate::certify::bv_eval::{BvOccurrence, BvSort};
use crate::query::CheckLimits;

fn control() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

fn bv_value(width: u32, value: u64) -> Value {
    Value::Word(Word::try_from_u64(width, value).unwrap())
}

struct Fixture {
    context: Context,
    arena: IrArena,
    roots: Vec<IrId>,
    declarations: Vec<Declaration>,
    functions: Vec<Declaration>,
    x: IrId,
    y: IrId,
}

fn conflicting_fixture(binary: bool) -> Fixture {
    conflicting_fixture_width(binary, 4)
}

fn conflicting_fixture_width(binary: bool, width: u32) -> Fixture {
    let mut context = Context::new();
    let boolean = context.bool_sort();
    let mut arena = IrArena::try_new(boolean).unwrap();
    let word = arena.intern_bv_sort(&mut context, width).unwrap();
    let x_declaration = context.declare("x", &[], word).unwrap();
    let y_declaration = context.declare("y", &[], word).unwrap();
    let x = arena.intern_bv_variable(&context, x_declaration).unwrap();
    let y = arena.intern_bv_variable(&context, y_declaration).unwrap();
    let signature = if binary { vec![word, word] } else { vec![word] };
    let function = context.declare("f", &signature, word).unwrap();
    let left_args = if binary { vec![x, y] } else { vec![x] };
    let right_args = if binary { vec![y, x] } else { vec![y] };
    let left = arena
        .intern_application(function, &signature, word, &left_args)
        .unwrap();
    let right = arena
        .intern_application(function, &signature, word, &right_args)
        .unwrap();
    let argument_equal = arena.intern_bv_equal(x, y).unwrap();
    let result_equal = arena.intern_bv_equal(left, right).unwrap();
    let result_different = arena
        .intern_ground(Operator::Not, boolean, &[result_equal])
        .unwrap();
    let root = arena
        .intern_ground(Operator::And, boolean, &[argument_equal, result_different])
        .unwrap();
    Fixture {
        context,
        arena,
        roots: vec![root],
        declarations: vec![x_declaration, y_declaration, function],
        functions: vec![function],
        x,
        y,
    }
}

#[test]
fn dropped_conflicting_pair_is_red_at_coverage_and_lift_then_restored_pair_is_unsat() {
    let mut fixture = conflicting_fixture(false);
    let control = control();
    let limits = Limits::default();
    let source = Source::new(
        &fixture.context,
        &fixture.arena,
        &fixture.roots,
        &fixture.functions,
        &control,
        limits.nodes,
    )
    .unwrap();
    let reduced = abstract_query(
        &mut fixture.context,
        &mut fixture.arena,
        &source,
        &fixture.roots,
        &control,
        &limits,
    )
    .unwrap();
    let problem = fixture.arena.freeze_bv_problem(&reduced.roots).unwrap();
    let (outcome, _) = decide_bv_with_limits(
        &problem,
        &limits.aig,
        &ComposeLimits::for_budget(&limits.aig),
        &control,
    )
    .unwrap();
    let BvOutcome::Satisfiable(candidate) = outcome else {
        panic!("the omitted congruence permits a spurious abstract model")
    };
    let decoded = decoded(&candidate, &control).unwrap();
    let values = abstract_values(&source, &reduced, &decoded, &control, usize::MAX).unwrap();
    assert_eq!(
        conflicts(&source, &reduced, &values, &control)
            .unwrap()
            .len(),
        1
    );
    assert!(matches!(
        lift(&source, &values, &control),
        Err(Error::ConflictingTable(0))
    ));
    assert_eq!(
        check_uf_reduction(
            &fixture.context,
            &fixture.arena,
            Reduction {
                original_declarations: &fixture.declarations,
                original_roots: &fixture.roots,
                supplied_mapping: &reduced.mapping,
                reduced_roots: &reduced.roots,
                lemmas: &[],
                coverage: Coverage::Eager,
            },
            CheckBudget::unbounded(),
            &control,
        ),
        Err(CheckError::MissingPairs {
            expected: 1,
            actual: 0
        })
    );
    let lemma = congruence(
        &fixture.context,
        &mut fixture.arena,
        &reduced,
        0,
        1,
        &control,
    )
    .unwrap();
    assert!(check_uf_reduction(
        &fixture.context,
        &fixture.arena,
        Reduction {
            original_declarations: &fixture.declarations,
            original_roots: &fixture.roots,
            supplied_mapping: &reduced.mapping,
            reduced_roots: &reduced.roots,
            lemmas: &[lemma],
            coverage: Coverage::Eager,
        },
        CheckBudget::unbounded(),
        &control,
    )
    .is_ok());
    let mut roots = reduced.roots.clone();
    roots.push(lemma);
    let problem = fixture.arena.freeze_bv_problem(&roots).unwrap();
    let (outcome, _) = decide_bv_with_limits(
        &problem,
        &limits.aig,
        &ComposeLimits::for_budget(&limits.aig),
        &control,
    )
    .unwrap();
    assert!(matches!(outcome, BvOutcome::Unsatisfiable));
}

pub(super) fn default_fixture() -> (Source, UfModel, usize) {
    let mut context = Context::new();
    let boolean = context.bool_sort();
    let mut arena = IrArena::try_new(boolean).unwrap();
    let word = arena.intern_bv_sort(&mut context, 4).unwrap();
    let x_declaration = context.declare("x", &[], word).unwrap();
    let x = arena.intern_bv_variable(&context, x_declaration).unwrap();
    let function = context.declare("f", &[word], word).unwrap();
    let application = arena
        .intern_application(function, &[word], word, &[x])
        .unwrap();
    let zero = arena.intern_bv_constant(word, &[]).unwrap();
    let three = arena.intern_bv_constant(word, &[true, true]).unwrap();
    let variable_fixed = arena.intern_bv_equal(x, three).unwrap();
    let application_zero = arena.intern_bv_equal(application, zero).unwrap();
    let root = arena
        .intern_ground(Operator::And, boolean, &[variable_fixed, application_zero])
        .unwrap();
    let control = control();
    let limits = Limits::default();
    let source = Source::new(
        &context,
        &arena,
        &[root],
        &[function],
        &control,
        limits.nodes,
    )
    .unwrap();
    let reduced = abstract_query(
        &mut context,
        &mut arena,
        &source,
        &[root],
        &control,
        &limits,
    )
    .unwrap();
    let problem = arena.freeze_bv_problem(&reduced.roots).unwrap();
    let (outcome, _) = decide_bv_with_limits(
        &problem,
        &limits.aig,
        &ComposeLimits::for_budget(&limits.aig),
        &control,
    )
    .unwrap();
    let BvOutcome::Satisfiable(candidate) = outcome else {
        panic!("the default-valued query is sat")
    };
    let decoded = decoded(&candidate, &control).unwrap();
    let values = abstract_values(&source, &reduced, &decoded, &control, usize::MAX).unwrap();
    let model = lift(&source, &values, &control).unwrap();
    let variable_position = usize::try_from(source.positions[&x]).unwrap();
    assert!(uf::evaluate_original(&source.query, &model, &control, usize::MAX).is_ok());
    (source, model, variable_position)
}

#[test]
fn constrained_default_bit_flip_is_red_in_original_query() {
    let (source, mut model, _) = default_fixture();
    assert!(model.functions[0].rows.is_empty());
    assert_eq!(model.functions[0].default, bv_value(4, 0));
    model.functions[0].default = bv_value(4, 1);
    assert!(matches!(
        uf::evaluate_original(&source.query, &model, &control(), usize::MAX),
        Err(uf::UfError::False {
            occurrence: BvOccurrence::Assertion(0)
        })
    ));
}

#[test]
fn constrained_scalar_model_bit_flip_is_red_in_original_query() {
    let (source, mut model, variable_position) = default_fixture();
    assert_eq!(model.values[variable_position], Some(bv_value(4, 3)));
    model.values[variable_position] = Some(bv_value(4, 2));
    assert!(matches!(
        uf::evaluate_original(&source.query, &model, &control(), usize::MAX),
        Err(uf::UfError::False {
            occurrence: BvOccurrence::Assertion(0)
        })
    ));
}

#[test]
fn swapped_ordered_argument_pairs_are_red_in_original_instance_matcher() {
    let mut fixture = conflicting_fixture(true);
    let control = control();
    let limits = Limits::default();
    let source = Source::new(
        &fixture.context,
        &fixture.arena,
        &fixture.roots,
        &fixture.functions,
        &control,
        limits.nodes,
    )
    .unwrap();
    let reduced = abstract_query(
        &mut fixture.context,
        &mut fixture.arena,
        &source,
        &fixture.roots,
        &control,
        &limits,
    )
    .unwrap();
    let boolean = fixture.context.bool_sort();
    let x = reduced.map[&fixture.x];
    let y = reduced.map[&fixture.y];
    let wrong_first = equality(&mut fixture.arena, boolean, x, x).unwrap();
    let wrong_second = equality(&mut fixture.arena, boolean, y, y).unwrap();
    let premise = fixture
        .arena
        .intern_ground(Operator::And, boolean, &[wrong_first, wrong_second])
        .unwrap();
    let consequent = equality(
        &mut fixture.arena,
        boolean,
        reduced.applications[0].result,
        reduced.applications[1].result,
    )
    .unwrap();
    let lemma = fixture
        .arena
        .intern_ground(Operator::Implies, boolean, &[premise, consequent])
        .unwrap();
    assert_eq!(
        check_uf_reduction(
            &fixture.context,
            &fixture.arena,
            Reduction {
                original_declarations: &fixture.declarations,
                original_roots: &fixture.roots,
                supplied_mapping: &reduced.mapping,
                reduced_roots: &reduced.roots,
                lemmas: &[lemma],
                coverage: Coverage::Partial,
            },
            CheckBudget::unbounded(),
            &control,
        ),
        Err(CheckError::WrongPremise(0))
    );
    assert_eq!(
        source.query.signatures[0].result,
        BvSort::BitVec { width: 4 }
    );
}

#[test]
fn eager_and_forced_lazy_solve_the_same_original_congruence_conflict() {
    for seed_pairs in [0, EAGER_PAIR_LIMIT] {
        let mut fixture = conflicting_fixture(false);
        let limits = Limits {
            seed_pairs,
            ..Limits::default()
        };
        let mut stats = Stats::default();
        let outcome = solve(
            &mut fixture.context,
            &mut fixture.arena,
            &Original {
                roots: &fixture.roots,
                functions: &fixture.functions,
                declarations: &fixture.declarations,
            },
            &control(),
            &limits,
            &mut stats,
        )
        .unwrap();
        assert!(matches!(outcome, Outcome::Unsat));
        assert_eq!(stats.lemmas, 1);
        if seed_pairs == 0 {
            assert_eq!(stats.mode, "lazy");
            assert_eq!(stats.rounds, 2);
        } else {
            assert_eq!(stats.mode, "eager-seed");
            assert_eq!(stats.rounds, 1);
        }
    }
}

#[test]
fn a_reduction_the_checker_refuses_never_reaches_a_refutation() {
    let mut fixture = conflicting_fixture(false);
    let mut stats = Stats::default();
    let result = solve(
        &mut fixture.context,
        &mut fixture.arena,
        &Original {
            roots: &fixture.roots,
            functions: &fixture.functions,
            declarations: &[],
        },
        &control(),
        &Limits::default(),
        &mut stats,
    );
    assert!(matches!(
        result,
        Err(Error::Check(CheckError::MissingOriginalDeclaration(_)))
    ));
}

#[cfg(feature = "certify")]
#[test]
fn refuting_round_roots_retain_the_originals_and_the_lemmas_that_refute_them() {
    let mut fixture = conflicting_fixture(false);
    let limits = Limits::default();
    let control = control();
    let mut stats = Stats::default();
    let roots = refuting_roots(
        &mut fixture.context,
        &mut fixture.arena,
        &Original {
            roots: &fixture.roots,
            functions: &fixture.functions,
            declarations: &fixture.declarations,
        },
        &[],
        &control,
        &limits,
        &mut stats,
    )
    .unwrap()
    .unwrap();
    assert!(roots.len() > fixture.roots.len());
    for (roots, refuted) in [(&roots[..], true), (&roots[..fixture.roots.len()], false)] {
        let problem = fixture.arena.freeze_bv_problem(roots).unwrap();
        let (answer, _) = decide_bv_with_limits(
            &problem,
            &limits.aig,
            &ComposeLimits::for_budget(&limits.aig),
            &control,
        )
        .unwrap();
        assert_eq!(matches!(answer, BvOutcome::Unsatisfiable), refuted);
    }
}

#[cfg(feature = "certify")]
#[test]
fn refuting_round_roots_are_absent_for_sat_incomplete_and_stopped_queries() {
    let mut fixture = conflicting_fixture(false);
    fixture.roots = vec![fixture.arena.intern_bv_equal(fixture.x, fixture.y).unwrap()];
    let original = Original {
        roots: &fixture.roots,
        functions: &fixture.functions,
        declarations: &fixture.declarations,
    };
    let limits = Limits::default();
    assert!(refuting_roots(
        &mut fixture.context,
        &mut fixture.arena,
        &original,
        &[],
        &control(),
        &limits,
        &mut Stats::default(),
    )
    .unwrap()
    .is_none());
    assert!(matches!(
        refuting_roots(
            &mut fixture.context,
            &mut fixture.arena,
            &original,
            &[],
            &control(),
            &Limits {
                rounds: 0,
                ..limits.clone()
            },
            &mut Stats::default(),
        ),
        Err(Error::Incomplete(Bound::Rounds(0)))
    ));
    let control = CheckControl::new(&CheckLimits {
        timeout: Some(std::time::Duration::ZERO),
        cancellation: None,
    });
    assert!(matches!(
        refuting_roots(
            &mut fixture.context,
            &mut fixture.arena,
            &original,
            &[],
            &control,
            &limits,
            &mut Stats::default(),
        ),
        Err(Error::Stopped(StopReason::TimedOut))
    ));
}

#[cfg(feature = "certify")]
#[test]
fn a_reused_refutation_publishes_only_through_a_fresh_certified_round() {
    for reuse in [true, false] {
        let mut fixture = conflicting_fixture(false);
        let mut limits = Limits {
            seed_pairs: 0,
            ..Limits::default()
        };
        if !reuse {
            limits.reuse = false;
        }
        let mut stats = Stats::default();
        let outcome = solve_certified_with_arrays(
            &mut fixture.context,
            &mut fixture.arena,
            &Original {
                roots: &fixture.roots,
                functions: &fixture.functions,
                declarations: &fixture.declarations,
            },
            &[],
            &control(),
            &limits,
            &mut stats,
        )
        .unwrap();
        let CertifiedOutcome::Unsat(receipt) = outcome else {
            panic!("the congruence conflict is unsat");
        };
        assert!(receipt.validates());
        assert!(receipt.matches(&fixture.roots, &fixture.declarations, fixture.arena.epoch()));
        assert_eq!(stats.rounds, 2);
        if reuse {
            assert_eq!((stats.reused_rounds, stats.fresh_rounds), (1, 2));
        } else {
            assert_eq!((stats.reused_rounds, stats.fresh_rounds), (0, 2));
        }
    }
}

#[test]
fn a_satisfiable_query_refines_on_the_reused_search_after_round_zero() {
    let mut fixture = conflicting_fixture(false);
    let root = fixture.roots[0];
    let IrKind::Ground(Operator::And) = fixture.arena.view(root).unwrap().kind else {
        panic!("the fixture root is a conjunction");
    };
    let different = fixture
        .arena
        .view(root)
        .unwrap()
        .arguments()
        .nth(1)
        .unwrap();
    fixture.roots = vec![different];
    let limits = Limits {
        seed_pairs: 0,
        ..Limits::default()
    };
    let mut stats = Stats::default();
    let outcome = solve(
        &mut fixture.context,
        &mut fixture.arena,
        &Original {
            roots: &fixture.roots,
            functions: &fixture.functions,
            declarations: &fixture.declarations,
        },
        &control(),
        &limits,
        &mut stats,
    )
    .unwrap();
    assert!(matches!(outcome, Outcome::Sat { .. }));
    assert_eq!(stats.fresh_rounds, 1);
    assert_eq!(stats.reused_rounds, stats.rounds - 1);
}

#[test]
fn native_word_function_rounds_keep_model_checks_and_the_wide_fallback() {
    for width in [4, u64::BITS, u64::BITS + 1] {
        let mut fixture = conflicting_fixture_width(false, width);
        let sort = fixture.arena.view(fixture.x).unwrap().sort;
        let application = fixture
            .arena
            .intern_application(fixture.functions[0], &[sort], sort, &[fixture.x])
            .unwrap();
        let one = fixture.arena.intern_bv_constant(sort, &[true]).unwrap();
        fixture.roots = [
            crate::engine::ir::BvComparison::Uge,
            crate::engine::ir::BvComparison::Ule,
        ]
        .into_iter()
        .map(|comparison| {
            fixture
                .arena
                .intern_bv_compare(comparison, application, one)
                .unwrap()
        })
        .collect();
        let limits = Limits::default();
        let mut stats = Stats::default();
        crate::engine::bv_compose::census::start();
        let outcome = solve(
            &mut fixture.context,
            &mut fixture.arena,
            &Original {
                roots: &fixture.roots,
                functions: &fixture.functions,
                declarations: &fixture.declarations,
            },
            &control(),
            &limits,
            &mut stats,
        )
        .unwrap();
        let Outcome::Sat { source, mut model } = outcome else {
            panic!("a function can return one");
        };
        let counters = crate::engine::bv_compose::census::take();
        if width <= u64::BITS {
            assert_eq!(counters.bve_variables, 0);
            assert!(!counters.bve_prefix_checked);
        } else {
            assert!(counters.bve_prefix_checked);
        }
        assert_eq!(
            (stats.rounds, stats.reused_rounds, stats.fresh_rounds),
            (1, 0, 1)
        );
        check_model(&source, &model, &control(), &limits).unwrap();
        for row in &mut model.functions[0].rows {
            row.result = bv_value(width, 0);
        }
        model.functions[0].default = bv_value(width, 0);
        assert!(matches!(
            check_model(&source, &model, &control(), &limits),
            Err(Error::Model(uf::UfError::False { .. }))
        ));
    }
}

#[cfg(feature = "certify")]
#[test]
fn direct_cnf_refutation_cannot_bypass_a_certificate_veto() {
    let mut fixture = conflicting_fixture(false);
    let original = Original {
        roots: &fixture.roots,
        functions: &fixture.functions,
        declarations: &fixture.declarations,
    };
    crate::engine::encode::set_certificate_fault("final-conflict");
    let mut stats = Stats::default();
    let outcome = solve_certified_with_arrays(
        &mut fixture.context,
        &mut fixture.arena,
        &original,
        &[],
        &control(),
        &Limits::default(),
        &mut stats,
    );
    assert!(matches!(
        outcome,
        Err(Error::Certificate(
            crate::engine::encode::bv_terminal::Reason::Certificate(_)
        ))
    ));
    assert_eq!((stats.reused_rounds, stats.fresh_rounds), (0, 1));
    let outcome = solve_certified_with_arrays(
        &mut fixture.context,
        &mut fixture.arena,
        &original,
        &[],
        &control(),
        &Limits::default(),
        &mut Stats::default(),
    )
    .unwrap();
    let CertifiedOutcome::Unsat(receipt) = outcome else {
        panic!("the checked congruence conflict refutes the original query");
    };
    assert!(receipt.matches(&fixture.roots, &fixture.declarations, fixture.arena.epoch()));
}
