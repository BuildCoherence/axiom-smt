use super::*;
use crate::command::{execute, CommandOutcomeKind, CommandRequest};
use crate::reader::{ReadOutcome, SExprReader};

fn capture(source: &str) -> (Session, QuerySnapshot) {
    let mut session = Session::try_with_config(SessionConfig {
        logic: Logic::Bv,
        ..Default::default()
    })
    .unwrap();
    let mut reader = SExprReader::new("symbolic-model");
    reader.feed(source.as_bytes()).unwrap();
    reader.finish();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        let outcome = execute(&mut session, form, CheckLimits::default()).unwrap();
        if let CommandOutcomeKind::Request(CommandRequest::Check(snapshot)) = outcome.kind {
            return (session, snapshot.snapshot().unwrap().clone());
        }
    }
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    (session, snapshot)
}

fn check(source: &str) -> Result<Evaluation, Failure> {
    let (_session, snapshot) = capture(source);
    validate(
        &snapshot,
        &Interpretation::default(),
        &CheckControl::new(&CheckLimits::default()),
        1_000_000,
    )
}

fn partial(source: &str, value: bool) -> Result<Evaluation, Failure> {
    let (_session, snapshot) = capture(&format!("(declare-const p Bool){source}"));
    let declaration = snapshot.live_declarations().next().unwrap().0;
    let interpretation = Interpretation {
        constants: [(declaration, Value::Bool(value))].into_iter().collect(),
        ..Default::default()
    };
    evaluate_interpretation(
        &snapshot,
        &interpretation,
        &CheckControl::new(&CheckLimits::default()),
        100_000,
        &[],
    )
}

#[test]
fn shared_symbolic_subtrees_preserve_original_depth_budget() {
    let (_session, seed) = capture("(assert true)");
    let boolean = seed.bool_sort();
    let mut builder = crate::query::quantified::QuantifiedFixtureBuilder::new(&seed).unwrap();
    let variable = builder.bound(&[boolean], 0).unwrap();
    let mut shared = variable;
    for _ in 0..300 {
        shared = builder.ground(Operator::Not, boolean, &[shared]).unwrap();
    }
    let mut deep = shared;
    for _ in 0..301 {
        deep = builder.ground(Operator::Not, boolean, &[deep]).unwrap();
    }
    let body = builder
        .ground(Operator::Or, boolean, &[shared, deep])
        .unwrap();
    let root = builder
        .quantifier(&[], OriginalKind::Forall, &[boolean], body)
        .unwrap();
    builder.assertion(seed.assertions()[0].id, root).unwrap();
    let control = CheckControl::new(&CheckLimits::default());
    let snapshot = builder.finish(&control).unwrap();
    assert!(matches!(
        validate(&snapshot, &Interpretation::default(), &control, 1_000_000),
        Err(Failure::Budget)
    ));
}

#[test]
fn partial_model_evaluation_proves_boolean_guards_without_assigning_wide_binders() {
    for body in [
        "(or p (= x (_ bv0 32)))",
        "(or (= x (_ bv0 32)) p)",
        "(=> (= x (_ bv0 32)) p)",
        "(=> (not p) (= x (_ bv0 32)))",
        "(= (ite p (_ bv1 32) x) (_ bv1 32))",
        "(exists ((y (_ BitVec 64))) (or (= y (_ bv0 64)) p))",
    ] {
        let source = format!("(assert (forall ((x (_ BitVec 32))) {body}))");
        let result = partial(&source, true).unwrap();
        assert_eq!(result.roots, [true], "{body}");
        assert_eq!(result.assignments, 0, "{body}");
    }
    for body in ["(and p (= x (_ bv0 32)))", "(and (= x (_ bv0 32)) p)"] {
        let source = format!("(assert (exists ((x (_ BitVec 32))) {body}))");
        assert_eq!(partial(&source, false).unwrap().roots, [false], "{body}");
    }
}

#[test]
fn partial_model_evaluation_never_completes_a_remaining_dependency() {
    for (body, value) in [
        ("(or p (= x (_ bv0 32)))", false),
        ("(=> p (= x (_ bv0 32)))", true),
        ("(= (ite p x (_ bv1 32)) (_ bv1 32))", true),
        (
            "(exists ((y (_ BitVec 1))) (= x ((_ zero_extend 31) y)))",
            false,
        ),
        ("(forall ((y (_ BitVec 32))) (= x y))", false),
    ] {
        let source = format!("(assert (forall ((x (_ BitVec 32))) {body}))");
        assert!(
            !partial(&source, value).is_ok_and(|v| v.roots == [true]),
            "{body}, p={value}"
        );
    }
}

#[test]
fn partial_model_evaluation_checks_absorbing_word_values_at_full_width() {
    for width in [13, 32, 65] {
        for (operator, constant) in [
            ("bvmul", format!("(_ bv0 {width})")),
            ("bvand", format!("(_ bv0 {width})")),
            ("bvor", format!("(bvnot (_ bv0 {width}))")),
        ] {
            for expression in [
                format!("({operator} x {constant})"),
                format!("({operator} {constant} x)"),
            ] {
                let source = format!(
                    "(assert (forall ((x (_ BitVec {width}))) (= {expression} {constant})))"
                );
                let result = partial(&source, true).unwrap();
                assert_eq!(result.roots, [true], "{source}");
                assert_eq!(result.assignments, 0);
                let source = format!(
                    "(assert (forall ((x (_ BitVec {width}))) (distinct {expression} {constant})))"
                );
                assert_eq!(partial(&source, true).unwrap().roots, [false], "{source}");
            }
        }
        for expression in [
            format!("(bvand x (_ bv1 {width}))"),
            format!("(bvor x (_ bv1 {width}))"),
            format!("(bvmul x (_ bv1 {width}))"),
        ] {
            let source = format!(
                "(assert (forall ((x (_ BitVec {width}))) (= {expression} (_ bv0 {width}))))"
            );
            assert!(
                matches!(partial(&source, true), Err(Failure::Budget)),
                "{source}"
            );
        }
    }
}

#[test]
fn partial_model_evaluation_preserves_shadowing_roots_and_assumptions() {
    let source = "(assert (forall ((x (_ BitVec 32)))
        (and p (forall ((p Bool)) (or p (not p))))))";
    assert_eq!(partial(source, true).unwrap().roots, [true]);
    assert_eq!(partial(source, false).unwrap().roots, [false]);
    assert_eq!(
        partial(&format!("{source}(assert false)"), true)
            .unwrap()
            .roots,
        [true, false]
    );
    assert_eq!(
        partial(&format!("{source}(check-sat-assuming ((not p)))"), true)
            .unwrap()
            .roots,
        [true, false]
    );
}

#[test]
fn wide_witnesses_keep_the_assignment_allowance_for_nested_quantifiers() {
    for (formula, witness, expected) in [
        (
            "(exists ((x (_ BitVec 32)))
                (and (forall ((y (_ BitVec 11))) (= y y)) (= x (_ bv1 32))))",
            1,
            true,
        ),
        (
            "(exists ((x (_ BitVec 32)))
                (forall ((y (_ BitVec 11)))
                    (or (distinct y (_ bv2047 11)) (= x (_ bv0 32)))))",
            0,
            true,
        ),
        (
            "(forall ((x (_ BitVec 32)))
                (exists ((y (_ BitVec 11)))
                    (and (= y (_ bv2047 11)) (distinct x (_ bv0 32)))))",
            0,
            false,
        ),
    ] {
        let (_session, snapshot) = capture(&format!("(assert {formula})"));
        let result = evaluate_interpretation(
            &snapshot,
            &Interpretation::default(),
            &CheckControl::new(&CheckLimits::default()),
            1_000_000,
            &[vec![Value::Word(Word::from_u64(32, witness))]],
        )
        .unwrap();
        assert_eq!(result.roots, [expected], "{formula}");
        assert_eq!(result.assignments, 2049, "{formula}");
    }
}

#[test]
fn malformed_width_witnesses_leave_valid_witnesses_available() {
    let (_session, snapshot) = capture("(assert (exists ((x (_ BitVec 32))) (= x (_ bv1 32))))");
    let result = evaluate_interpretation(
        &snapshot,
        &Interpretation::default(),
        &CheckControl::new(&CheckLimits::default()),
        100_000,
        &[
            vec![Value::Word(Word::Wide {
                width: u32::MAX,
                value: rug::Integer::from(0),
            })],
            vec![Value::Word(Word::from_u64(32, 1))],
        ],
    )
    .unwrap();
    assert_eq!(result.roots, [true]);
    assert_eq!(result.assignments, 1);
}

#[test]
fn skipped_branches_do_not_hide_malformed_model_words() {
    for (width, word) in [
        (4, Word::Narrow { width: 4, bits: 16 }),
        (65, Word::Narrow { width: 65, bits: 0 }),
        (
            4,
            Word::Wide {
                width: 4,
                value: rug::Integer::from(0),
            },
        ),
        (
            65,
            Word::Wide {
                width: 65,
                value: rug::Integer::from(-1),
            },
        ),
        (
            65,
            Word::Wide {
                width: 65,
                value: rug::Integer::from(1) << 65,
            },
        ),
        (
            32,
            Word::Wide {
                width: u32::MAX,
                value: rug::Integer::from(0),
            },
        ),
    ] {
        let (_session, snapshot) = capture(&format!(
            "(declare-const c (_ BitVec {width}))
            (assert (forall ((x (_ BitVec 32))) (or true (= c (_ bv0 {width})))))"
        ));
        let declaration = snapshot.live_declarations().next().unwrap().0;
        let interpretation = Interpretation {
            constants: [(declaration, Value::Word(word))].into_iter().collect(),
            ..Default::default()
        };
        assert!(matches!(
            evaluate_interpretation(
                &snapshot,
                &interpretation,
                &CheckControl::new(&CheckLimits::default()),
                100_000,
                &[]
            ),
            Err(Failure::Invalid)
        ));
    }
}

#[test]
fn original_binder_order_and_nested_quantifiers_are_preserved() {
    for body in [
        "(forall ((x (_ BitVec 16))) (= x x))",
        "(forall ((x (_ BitVec 16)) (y (_ BitVec 13))) (or (= x x) (= y #b0000000000000)))",
        "(forall ((x (_ BitVec 2))) (exists ((y (_ BitVec 2))) (= y x)))",
        "(forall ((x (_ BitVec 16))) (forall ((x (_ BitVec 13))) (= x x)))",
        "(forall ((x (_ BitVec 2))) (exists ((y (_ BitVec 3))) (= ((_ extract 1 0) y) x)))",
    ] {
        assert!(check(&format!("(assert {body})")).is_ok(), "{body}");
    }
    for body in [
        "(forall ((x (_ BitVec 16))) (= x #x0000))",
        "(forall ((x (_ BitVec 1))) (exists ((y (_ BitVec 1))) (= x #b0)))",
        "(forall ((x (_ BitVec 1))) (exists ((y (_ BitVec 1))) (and (= x y) (not (= x y)))))",
        "(forall ((x (_ BitVec 16))) (not (= ((_ extract 15 8) x) ((_ extract 15 8) x))))",
    ] {
        assert!(check(&format!("(assert {body})")).is_err(), "{body}");
    }
}

#[test]
fn all_original_roots_and_assumption_polarities_are_checked() {
    assert!(check("(assert (forall ((x (_ BitVec 16))) (= x x)))(assert false)").is_err());
    for (assumption, value, accepted) in [
        ("p", false, false),
        ("(not p)", true, false),
        ("(not p)", false, true),
    ] {
        let (_session, snapshot) = capture(&format!("(declare-const p Bool)(assert (forall ((x (_ BitVec 16))) (= x x)))(check-sat-assuming ({assumption}))"));
        let declaration = snapshot.live_declarations().next().unwrap().0;
        let mut interpretation = Interpretation::default();
        interpretation
            .constants
            .insert(declaration, Value::Bool(value));
        assert_eq!(
            validate(
                &snapshot,
                &interpretation,
                &CheckControl::new(&CheckLimits::default()),
                1_000_000
            )
            .is_ok(),
            accepted,
            "{assumption}: {value}"
        );
    }
}

#[test]
fn fixed_constants_keep_full_values_and_symbol_identity() {
    let (_session, snapshot) = capture("(declare-const |0| (_ BitVec 128))(assert (forall ((x (_ BitVec 16))) (= |0| #x80000000000000000000000000000001)))");
    let declaration = snapshot.live_declarations().next().unwrap().0;
    let mut interpretation = Interpretation::default();
    let value = rug::Integer::from_str_radix("80000000000000000000000000000001", 16).unwrap();
    interpretation.constants.insert(
        declaration,
        Value::Word(Word::try_from_int(128, value).unwrap()),
    );
    let control = CheckControl::new(&CheckLimits::default());
    assert!(validate(&snapshot, &interpretation, &control, 1_000_000).is_ok());
    assert!(crate::model::certify_quantified_interpretation(
        snapshot.clone(),
        &interpretation,
        &[],
        &control
    )
    .is_ok());
    interpretation.constants.insert(
        declaration,
        Value::Word(Word::try_from_u64(128, 0).unwrap()),
    );
    assert!(crate::model::certify_quantified_interpretation(
        snapshot.clone(),
        &interpretation,
        &[],
        &control
    )
    .is_err());
    assert!(validate(&snapshot, &interpretation, &control, 1_000_000).is_err());
    interpretation
        .constants
        .insert(declaration, Value::Bool(true));
    assert!(validate(&snapshot, &interpretation, &control, 1_000_000).is_err());
    interpretation.constants.clear();
    assert!(validate(&snapshot, &interpretation, &control, 1_000_000).is_err());
}

#[test]
fn symbolic_validation_obeys_stop_and_node_budgets() {
    let (_session, snapshot) = capture("(assert (forall ((x (_ BitVec 16))) (= x x)))");
    assert!(matches!(
        validate(
            &snapshot,
            &Interpretation::default(),
            &CheckControl::new(&CheckLimits::default()),
            0
        ),
        Err(Failure::Budget)
    ));
    let limits = CheckLimits {
        timeout: Some(std::time::Duration::ZERO),
        ..Default::default()
    };
    assert!(matches!(
        validate(
            &snapshot,
            &Interpretation::default(),
            &CheckControl::new(&limits),
            1_000_000
        ),
        Err(Failure::Stopped(_))
    ));
}

#[test]
fn refutation_only_search_does_not_reenter_symbolic_validation() {
    let (_session, snapshot) = capture("(assert (forall ((x (_ BitVec 16))) (= x x)))");
    assert!(crate::engine::quantified::bit_vector::refute(
        &snapshot,
        &CheckControl::new(&CheckLimits::default())
    )
    .is_none());
}

#[test]
fn symbolic_validation_admits_scalar_uf_and_declines_array_logics() {
    for logic in [Logic::UfBv, Logic::Aufbv] {
        let mut session = Session::try_with_config(SessionConfig {
            logic,
            ..Default::default()
        })
        .unwrap();
        let sort = session.bit_vector_sort(16).unwrap();
        let bound = session.bound_variable(0, sort).unwrap();
        let body = session.construct(Operator::Equal, &[bound, bound]).unwrap();
        let assertion = session.forall(sort, body).unwrap();
        session.assert(assertion, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let result = validate(
            &snapshot,
            &Interpretation::default(),
            &CheckControl::new(&CheckLimits::default()),
            1_000_000,
        );
        if logic == Logic::UfBv {
            assert_eq!(result.unwrap().roots, [true]);
        } else {
            assert!(matches!(result, Err(Failure::Unsupported)));
        }
    }
}

#[test]
fn later_witnesses_can_resolve_an_unassigned_outer_binder() {
    let source = "(assert (forall ((x (_ BitVec 32)))
        (exists ((y (_ BitVec 32))) (or (= y (_ bv1 32)) (= x y)))))";
    let (_session, snapshot) = capture(source);
    let control = CheckControl::new(&CheckLimits::default());
    let tuples = [0, 1].map(|value| vec![Value::Word(Word::from_u64(32, value))]);
    let evaluation = evaluate_interpretation(
        &snapshot,
        &Interpretation::default(),
        &control,
        100_000,
        &tuples,
    )
    .unwrap();
    assert_eq!(evaluation.roots, [true]);
    assert!(evaluation.assignments <= MAX_ASSIGNMENTS);
}

#[test]
fn unresolved_witnesses_do_not_establish_truth_or_erase_later_false_instances() {
    for body in [
        "(exists ((y (_ BitVec 32))) (or (= y (_ bv2 32)) (= x y)))",
        "(exists ((y (_ BitVec 32))) (and (= y (_ bv1 32)) (= x y)))",
        "(forall ((y (_ BitVec 32))) (or (= y (_ bv1 32)) (= x y)))",
    ] {
        let (_session, snapshot) =
            capture(&format!("(assert (forall ((x (_ BitVec 32))) {body}))"));
        let tuples = [0, 1].map(|value| vec![Value::Word(Word::from_u64(32, value))]);
        assert!(
            !evaluate_interpretation(
                &snapshot,
                &Interpretation::default(),
                &CheckControl::new(&CheckLimits::default()),
                100_000,
                &tuples,
            )
            .is_ok_and(|evaluation| evaluation.roots == [true]),
            "{body}"
        );
    }
}

#[test]
fn wide_closed_exists_forall_sat_with_witness_one() {
    for width in [32, 65] {
        let source = format!(
            "(assert (exists ((x (_ BitVec {width})))
                (forall ((y (_ BitVec {width}))) (and (= x (_ bv1 {width})) (= y y)))))"
        );
        let (_session, snapshot) = capture(&source);
        let result = try_closed_points(
            &snapshot,
            &Interpretation::default(),
            &CheckControl::new(&CheckLimits::default()),
            1_000_000,
        )
        .unwrap();
        let evaluation = result.unwrap_or_else(|| panic!("{source}: witness one must be selected"));
        assert_eq!(evaluation.roots, [true], "{source}");
    }
}

#[test]
fn negative_unit_witness_respects_signed_wraparound() {
    for (limit, valid) in [("(_ bv6 8)", true), ("(_ bv127 8)", false)] {
        let source = format!(
            "(assert (exists ((k (_ BitVec 8))) (forall ((x (_ BitVec 8)))
             (=> (bvslt x {limit})
               (bvsgt (bvmul ((_ sign_extend 8) x) ((_ sign_extend 8) k))
                      (bvmul ((_ sign_extend 8) k) ((_ sign_extend 8) (bvadd x (_ bv2 8)))))))))"
        );
        let (_session, snapshot) = capture(&source);
        let outcome = try_closed_points(
            &snapshot,
            &Interpretation::default(),
            &CheckControl::new(&CheckLimits::default()),
            1_000_000,
        )
        .unwrap();
        assert_eq!(outcome.is_some(), valid, "{source}");
    }
}

#[test]
fn closed_exists_forall_zero_only_witness_remains_recoverable() {
    let source = "(assert (exists ((x (_ BitVec 32)))
        (forall ((y (_ BitVec 16))) (= x (_ bv0 32)))))";
    let (_session, snapshot) = capture(source);
    let result = try_closed_points(
        &snapshot,
        &Interpretation::default(),
        &CheckControl::new(&CheckLimits::default()),
        1_000_000,
    )
    .unwrap();
    let evaluation = result.unwrap_or_else(|| panic!("witness zero must be selected"));
    assert_eq!(evaluation.roots, [true]);
}

#[test]
fn mixed_bool_and_wide_closed_exists_forall_keeps_debruijn_indices() {
    let source = "(assert (exists ((flag Bool) (x (_ BitVec 32)))
        (forall ((y (_ BitVec 65)) (z (_ BitVec 16)))
            (and flag (= x (_ bv1 32))
                 (ite flag (= z z) (= y y))))))";
    let (_session, snapshot) = capture(source);
    let result = try_closed_points(
        &snapshot,
        &Interpretation::default(),
        &CheckControl::new(&CheckLimits::default()),
        1_000_000,
    )
    .unwrap();
    let evaluation = result.unwrap_or_else(|| panic!("mixed closed points must be selected"));
    assert_eq!(evaluation.roots, [true]);
}

#[test]
fn false_closed_exists_forall_is_not_validated() {
    let source = "(assert (exists ((x (_ BitVec 1))) (forall ((y (_ BitVec 1))) (= x y))))";
    let (_session, snapshot) = capture(source);
    assert!(
        matches!(
            try_closed_points(
                &snapshot,
                &Interpretation::default(),
                &CheckControl::new(&CheckLimits::default()),
                1_000_000,
            ),
            Ok(None)
        ),
        "{source}"
    );
    assert!(check(source).is_err(), "{source}");
}

#[test]
fn closed_exists_forall_retains_the_side_false_assertion() {
    let source = "(assert (exists ((x (_ BitVec 32)))
        (forall ((y (_ BitVec 16))) (= x (_ bv1 32)))))(assert false)";
    let (_session, snapshot) = capture(source);
    let outcome = try_closed_points(
        &snapshot,
        &Interpretation::default(),
        &CheckControl::new(&CheckLimits::default()),
        1_000_000,
    )
    .unwrap();
    let all_roots_true = outcome
        .as_ref()
        .is_some_and(|evaluation| evaluation.roots.iter().all(|value| *value));
    assert!(!all_roots_true, "{source}");
}

#[test]
fn closed_exists_forall_requiring_a_nonunit_witness_declines_unit_guesses() {
    let source = "(assert (exists ((x (_ BitVec 32)))
        (forall ((y (_ BitVec 16))) (= x (_ bv2 32)))))";
    let (_session, snapshot) = capture(source);
    let outcome = try_closed_points(
        &snapshot,
        &Interpretation::default(),
        &CheckControl::new(&CheckLimits::default()),
        1_000_000,
    )
    .unwrap();
    assert!(
        outcome.is_none(),
        "{source}: all guesses must decline while a later witness exists"
    );
}

#[test]
fn closed_exists_forall_obeys_source_node_budget_and_cancellation() {
    let source = "(assert (exists ((x (_ BitVec 32)))
        (forall ((y (_ BitVec 16))) (= x x))))";
    let (_session, snapshot) = capture(source);
    assert!(matches!(
        try_closed_points(
            &snapshot,
            &Interpretation::default(),
            &CheckControl::new(&CheckLimits::default()),
            0
        ),
        Err(Failure::Budget)
    ));
    let limits = CheckLimits {
        timeout: Some(std::time::Duration::ZERO),
        ..Default::default()
    };
    assert!(matches!(
        try_closed_points(
            &snapshot,
            &Interpretation::default(),
            &CheckControl::new(&limits),
            1_000_000,
        ),
        Err(Failure::Stopped(_))
    ));
}

#[test]
fn projected_witnesses_preserve_polarity_scope_and_all_roots() {
    let valid = "(assert (forall ((x (_ BitVec 32)))
        (or (forall ((y (_ BitVec 32))) (= (bvadd x y) y))
            (exists ((z (_ BitVec 32))) (and (= x z) (distinct z #x00000000))))))";
    let project = |source: &str| {
        let (_session, snapshot) = capture(source);
        validate_projections(
            &snapshot,
            &Interpretation::default(),
            &CheckControl::new(&CheckLimits::default()),
            &mut 4096,
        )
        .unwrap()
    };
    assert_eq!(project(valid).unwrap().roots, [true]);
    assert!(project(&format!("{valid}(assert false)")).is_none());
    for invalid in [
        "(assert (forall ((x (_ BitVec 32)))
            (not (exists ((y (_ BitVec 32))) (distinct x y)))))",
        "(assert (forall ((x (_ BitVec 32)) (y (_ BitVec 32)))
            (exists ((z (_ BitVec 32))) (and (= x z) (= y z)))))",
        "(assert (exists ((x (_ BitVec 32)))
            (forall ((y (_ BitVec 32))) (= x y))))",
        "(assert (forall ((x (_ BitVec 32)))
            (and (exists ((z (_ BitVec 32))) (= x z))
                 (forall ((z (_ BitVec 32))) (= x z)))))",
    ] {
        assert!(project(invalid).is_none(), "{invalid}");
    }
}

#[test]
fn closed_projections_match_definitions_but_check_the_whole_implication() {
    let check = |text: &str| {
        let (_session, snapshot) = capture(text);
        try_closed_points(
            &snapshot,
            &Interpretation::default(),
            &CheckControl::new(&CheckLimits::default()),
            1_000_000,
        )
        .unwrap()
    };
    let formula = "(assert (forall ((x (_ BitVec 4)) (y (_ BitVec 4)) (z (_ BitVec 4)))
        (exists ((a (_ BitVec 4)) (b (_ BitVec 4)) (c (_ BitVec 4)))
          (=> (= z (bvadd x y))
              (and (= c (bvadd b a))
                   (or (or (and (= x a) (= z c) (= y b)) (= y c)) (= x c)))))))";
    assert_eq!(check(formula).unwrap().roots, [true]);
    assert_eq!(
        check(&formula.replace("bvadd", "bvand")).unwrap().roots,
        [true]
    );
    assert!(check(&format!("{formula}(assert false)")).is_none());
    // A guessed substitution for the linked equalities still has to meet
    // the additional output constraint for all x, y, z.
    assert!(check(&formula.replace("(and (= c", "(and (= c #x0) (= c")).is_none());
    assert!(check(
        "(assert (forall ((x Bool)) (exists ((a Bool)) (forall ((y Bool))
        (=> (= x y) (or (= a x) (= a y)))))))"
    )
    .is_none());
}

#[test]
fn closed_points_keep_universal_variables_distinct() {
    let (_, snapshot) = capture(
        "(assert (exists ((e (_ BitVec 2)))
            (forall ((x (_ BitVec 2)) (y (_ BitVec 2))) (= x y))))",
    );
    assert!(matches!(
        try_closed_points(
            &snapshot,
            &Interpretation::default(),
            &CheckControl::new(&CheckLimits::default()),
            1_000_000,
        ),
        Ok(None)
    ));
}

#[test]
fn closed_points_keep_false_quantified_side_assertions() {
    let (_, snapshot) = capture(
        "(assert (exists ((e (_ BitVec 2)))
            (forall ((x (_ BitVec 2))) (= e (_ bv1 2)))))
         (assert (forall ((y (_ BitVec 2))) (= y (_ bv0 2))))",
    );
    assert!(matches!(
        try_closed_points(
            &snapshot,
            &Interpretation::default(),
            &CheckControl::new(&CheckLimits::default()),
            1_000_000,
        ),
        Ok(None)
    ));
}

#[test]
fn closed_points_leave_alternating_witnesses_to_existing_search() {
    let (_, snapshot) = capture(
        "(assert (exists ((e (_ BitVec 2)))
            (forall ((x (_ BitVec 2)))
                (exists ((z (_ BitVec 2))) (= z x)))))",
    );
    assert!(matches!(
        try_closed_points(
            &snapshot,
            &Interpretation::default(),
            &CheckControl::new(&CheckLimits::default()),
            1_000_000,
        ),
        Ok(None)
    ));
}
