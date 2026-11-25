use super::*;
use crate::query::CheckLimits;

fn dense_roots(sort: Ty, boolean: bool) -> Vec<Expression> {
    let a = variable("a", sort);
    let b = variable("b", sort);
    let result = if boolean { Ty::Boolean } else { sort };
    let first = call(0, result, vec![a.clone()]);
    let second = call(0, result, vec![b.clone()]);
    let mut roots = vec![compare(Op::Equal, a, b)];
    if boolean {
        roots.push(first);
        roots.push(op(Op::Not, Ty::Boolean, vec![second]));
    } else {
        roots.push(compare(Op::Distinct, first, second));
    }
    for i in 0..94 {
        let value = call(0, result, vec![variable(&format!("c{i}"), sort)]);
        roots.push(if boolean {
            value
        } else {
            compare(Op::Geq, value, Expression::Number(Rational::from(0), sort))
        });
    }
    roots
}

fn refined_answer(roots: &[Expression], integer: bool) -> (ScriptAnswer, usize) {
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    let (mut prepared, mut refinement) = prepare_refining(roots, &[], integer, &control).unwrap();
    loop {
        prepared.bind(&control).unwrap();
        let (answer, model, _) =
            super::super::decide_ground(&prepared.source, integer, Rc::clone(&control)).unwrap();
        if answer == ScriptAnswer::Sat {
            if let (Some(refinement), Some(model)) = (&mut refinement, &model) {
                if refinement.extend(model, &control).unwrap() {
                    prepared = refinement.prepare(&control).unwrap();
                    continue;
                }
            }
        }
        return (answer, refinement.as_ref().map_or(0, |r| r.records.len()));
    }
}

#[test]
fn selected_congruence_refutes_dense_numeric_and_boolean_roots() {
    for (sort, boolean, integer) in [
        (Ty::Integer, false, true),
        (Ty::Real, false, false),
        (Ty::Integer, true, true),
    ] {
        let mut roots = dense_roots(sort, boolean);
        let a = variable("a", sort);
        let b = variable("b", sort);
        roots[0] = op(
            Op::And,
            Ty::Boolean,
            vec![
                compare(Op::Leq, a.clone(), b.clone()),
                compare(Op::Leq, b, a),
            ],
        );
        let control = CheckControl::new(&CheckLimits::default());
        let (_, plan) = prepare_refining(&roots, &[], integer, &control).unwrap();
        assert!(plan.unwrap().records.is_empty());
        assert!(matches!(prepare_query(&roots, &[], integer, &control),
            Err(reason) if reason == "congruence work budget"));
        let (answer, records) = refined_answer(&roots, integer);
        assert_eq!(answer, ScriptAnswer::Unsat);
        assert!(records > 0 && records <= super::super::super::INSTANCE_LIMIT);
    }
}

#[test]
fn selected_congruence_uses_exact_compound_argument_values() {
    let a = variable("a", Ty::Real);
    let b = variable("b", Ty::Real);
    let sum = op(
        Op::Add,
        Ty::Real,
        vec![a, Expression::Number(Rational::from((1, 2)), Ty::Real)],
    );
    let mut roots = dense_roots(Ty::Real, false);
    roots[0] = op(
        Op::And,
        Ty::Boolean,
        vec![
            compare(Op::Leq, sum.clone(), b.clone()),
            compare(Op::Leq, b.clone(), sum.clone()),
        ],
    );
    roots[1] = compare(
        Op::Distinct,
        call(0, Ty::Real, vec![sum]),
        call(0, Ty::Real, vec![b]),
    );
    assert_eq!(refined_answer(&roots, false).0, ScriptAnswer::Unsat);
}

#[test]
fn selected_congruence_keeps_function_identities_and_satisfiable_roots() {
    let a = variable("a", Ty::Integer);
    let mut roots = dense_roots(Ty::Integer, false);
    roots[1] = compare(
        Op::Distinct,
        call(0, Ty::Integer, vec![a.clone()]),
        call(1, Ty::Integer, vec![a]),
    );
    assert_eq!(refined_answer(&roots, true).0, ScriptAnswer::Sat);
}

#[test]
fn selected_congruence_observes_cancellation_before_model_evaluation() {
    let roots = dense_roots(Ty::Integer, false);
    let control = CheckControl::new(&CheckLimits::default());
    let (_, mut refinement) = prepare_refining(&roots, &[], true, &control).unwrap();
    let token = crate::query::CancellationToken::new();
    token.cancel();
    let stopped = CheckControl::new(&CheckLimits {
        cancellation: Some(token),
        ..CheckLimits::default()
    });
    let model = ScriptModel::from_constants(Vec::new());
    assert!(refinement
        .as_mut()
        .unwrap()
        .extend(&model, &stopped)
        .is_err());
}

#[test]
fn selected_congruence_bounds_materialized_records() {
    let control = CheckControl::new(&CheckLimits::default());
    let (_, plan) =
        prepare_refining(&dense_roots(Ty::Integer, false), &[], true, &control).unwrap();
    let mut plan = plan.unwrap();
    let mut pairs = Vec::new();
    for (i, &first) in plan.applications.iter().enumerate() {
        for &second in &plan.applications[i + 1..] {
            if !plan.seen.contains(&(first, second)) {
                pairs.push((first, second));
            }
        }
    }
    let limit = super::super::super::INSTANCE_LIMIT;
    assert!(pairs.len() > limit);
    assert!(plan.add_pairs(pairs.clone(), &control).unwrap());
    assert_eq!(plan.records.len(), limit);
    assert!(matches!(plan.add_pairs(vec![pairs[limit]], &control),
        Err(reason) if reason == "congruence work budget"));
}

#[test]
fn selected_congruence_refuses_derivation_crossing_node_budget() {
    let control = CheckControl::new(&CheckLimits::default());
    let (_, plan) =
        prepare_refining(&dense_roots(Ty::Integer, false), &[], true, &control).unwrap();
    let mut plan = plan.unwrap();
    let pair = (plan.applications[2], plan.applications[3]);
    let before = plan.records.len();
    plan.dag
        .nodes
        .resize(NODE_BUDGET - 1, plan.dag.nodes[0].clone());
    assert!(matches!(plan.add_pairs(vec![pair], &control),
        Err(reason) if reason == "congruence work budget"));
    assert!(plan.dag.nodes.len() > NODE_BUDGET);
    assert_eq!(plan.records.len(), before);
}

#[test]
fn selected_congruence_rejects_changed_sources_and_lemma_lists() {
    let control = CheckControl::new(&CheckLimits::default());
    let (_, plan) =
        prepare_refining(&dense_roots(Ty::Integer, false), &[], true, &control).unwrap();
    let mut plan = plan.unwrap();
    let pair = (plan.applications[2], plan.applications[3]);
    assert!(plan.add_pairs(vec![pair], &control).unwrap());
    let mut prepared = plan.prepare(&control).unwrap();
    prepared.source.push_str("(assert false)\n");
    assert!(prepared.bind(&control).is_err());
    plan.lemmas[0][0] = plan.roots[0];
    assert!(plan.prepare(&control).is_err());
}

fn prepared_answer(prepared: Prepared, integer: bool) -> ScriptAnswer {
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    prepared.bind(&control).unwrap();
    super::super::decide_ground(&prepared.source, integer, control)
        .unwrap()
        .0
}

#[test]
fn selected_congruence_seeds_transitive_asserted_equalities() {
    let mut roots = dense_roots(Ty::Integer, false);
    let a = variable("a", Ty::Integer);
    let b = variable("b", Ty::Integer);
    let c = variable("c", Ty::Integer);
    roots[0] = op(
        Op::And,
        Ty::Boolean,
        vec![compare(Op::Equal, a, c.clone()), compare(Op::Equal, c, b)],
    );
    let control = CheckControl::new(&CheckLimits::default());
    let (prepared, plan) = prepare_refining(&roots, &[], true, &control).unwrap();
    assert_eq!(plan.unwrap().records.len(), 1);
    assert_eq!(prepared_answer(prepared, true), ScriptAnswer::Unsat);
}

#[test]
fn selected_congruence_reindexes_nested_application_parents() {
    let mut roots = dense_roots(Ty::Integer, false);
    let a = variable("a", Ty::Integer);
    let b = variable("b", Ty::Integer);
    let ga = call(1, Ty::Integer, vec![a]);
    let gb = call(1, Ty::Integer, vec![b]);
    roots[1] = compare(
        Op::Distinct,
        call(0, Ty::Integer, vec![ga]),
        call(0, Ty::Integer, vec![gb.clone()]),
    );
    let c = variable("c", Ty::Integer);
    let d = variable("d", Ty::Integer);
    let e = variable("e", Ty::Integer);
    roots.extend([
        compare(Op::Equal, gb, c.clone()),
        compare(Op::Equal, c, d.clone()),
        compare(Op::Equal, d, e),
    ]);
    let control = CheckControl::new(&CheckLimits::default());
    let (prepared, plan) = prepare_refining(&roots, &[], true, &control).unwrap();
    assert_eq!(plan.unwrap().records.len(), 2);
    assert_eq!(prepared_answer(prepared, true), ScriptAnswer::Unsat);
}

#[test]
fn selected_congruence_does_not_seed_disjunctive_equalities() {
    let mut roots = dense_roots(Ty::Integer, false);
    let a = variable("a", Ty::Integer);
    let b = variable("b", Ty::Integer);
    roots[0] = op(
        Op::Or,
        Ty::Boolean,
        vec![
            compare(Op::Equal, a.clone(), b.clone()),
            compare(Op::Distinct, a, b),
        ],
    );
    let control = CheckControl::new(&CheckLimits::default());
    let (_, plan) = prepare_refining(&roots, &[], true, &control).unwrap();
    assert!(plan.unwrap().records.is_empty());
    assert_eq!(refined_answer(&roots, true).0, ScriptAnswer::Sat);
}

#[test]
fn selected_congruence_preserves_ordered_arguments() {
    let a = variable("a", Ty::Integer);
    let b = variable("b", Ty::Integer);
    let mut roots = vec![
        compare(Op::Distinct, a.clone(), b.clone()),
        compare(
            Op::Distinct,
            call(0, Ty::Integer, vec![a.clone(), b.clone()]),
            call(0, Ty::Integer, vec![b, a]),
        ),
    ];
    for i in 0..94 {
        let value = variable(&format!("c{i}"), Ty::Integer);
        roots.push(compare(
            Op::Geq,
            call(0, Ty::Integer, vec![value.clone(), value]),
            Expression::Number(Rational::from(0), Ty::Integer),
        ));
    }
    let control = CheckControl::new(&CheckLimits::default());
    let (_, plan) = prepare_refining(&roots, &[], true, &control).unwrap();
    assert!(plan.unwrap().records.is_empty());
    assert_eq!(refined_answer(&roots, true).0, ScriptAnswer::Sat);
}

#[test]
fn selected_congruence_keeps_a_checked_prefix_at_the_seed_limit() {
    let limit = super::super::super::INSTANCE_LIMIT;
    let mut roots = Vec::new();
    for i in 0..limit + 2 {
        let argument = variable(&format!("c{i}"), Ty::Integer);
        let zero = Expression::Number(Rational::from(0), Ty::Integer);
        roots.push(compare(Op::Equal, argument.clone(), zero.clone()));
        roots.push(compare(Op::Geq, call(0, Ty::Integer, vec![argument]), zero));
    }
    let control = CheckControl::new(&CheckLimits::default());
    let (prepared, plan) = prepare_refining(&roots, &[], true, &control).unwrap();
    assert_eq!(plan.unwrap().records.len(), limit);
    prepared.bind(&control).unwrap();
}

#[test]
fn selected_congruence_deduplicates_reversed_pairs() {
    let control = CheckControl::new(&CheckLimits::default());
    let (_, plan) =
        prepare_refining(&dense_roots(Ty::Integer, false), &[], true, &control).unwrap();
    let mut plan = plan.unwrap();
    let pair = (plan.applications[1], plan.applications[0]);
    let before = plan.prepare(&control).unwrap().source;
    assert!(!plan.add_pairs(vec![pair], &control).unwrap());
    assert_eq!(plan.records.len(), 1);
    assert_eq!(plan.prepare(&control).unwrap().source, before);
}

fn variable(name: &str, sort: Ty) -> Expression {
    Expression::Variable(name.into(), sort)
}

fn call(function: usize, sort: Ty, arguments: Vec<Expression>) -> Expression {
    Expression::Function(function, sort, arguments)
}

fn op(operator: Op, sort: Ty, arguments: Vec<Expression>) -> Expression {
    application(operator, sort, arguments).unwrap()
}

fn compare(operator: Op, left: Expression, right: Expression) -> Expression {
    op(operator, Ty::Boolean, vec![left, right])
}

fn solve(roots: &[Expression], integer: bool) -> ScriptAnswer {
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    let source = prepare(roots, integer, &control).unwrap();
    let mut script = ArithmeticScript::new(if integer { "QF_LIA" } else { "QF_LRA" }).unwrap();
    let mut reader = SExprReader::new("purification");
    reader.feed(source.as_bytes()).unwrap();
    reader.finish();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        let syntax = Syntax::from_tree(&form);
        script.command(syntax.root());
    }
    script
        .check_refinement(&[], UnsatEvidenceLevel::Lemma, control)
        .0
}

#[test]
fn numeric_codes_allow_equal_distinct_and_independent_source_sorts() {
    for integer in [true, false] {
        let a = variable("a", Ty::Uninterpreted(0));
        let b = variable("b", Ty::Uninterpreted(0));
        assert_eq!(
            solve(&[compare(Op::Equal, a.clone(), b.clone())], integer),
            ScriptAnswer::Sat
        );
        assert_eq!(
            solve(&[compare(Op::Distinct, a, b)], integer),
            ScriptAnswer::Sat
        );
        let first = compare(
            Op::Equal,
            variable("a", Ty::Uninterpreted(0)),
            variable("b", Ty::Uninterpreted(0)),
        );
        let second = compare(
            Op::Distinct,
            variable("a", Ty::Uninterpreted(1)),
            variable("b", Ty::Uninterpreted(1)),
        );
        assert_eq!(solve(&[first, second], integer), ScriptAnswer::Sat);
    }
}

#[test]
fn scalar_congruence_uses_source_function_and_argument_identities() {
    for integer in [true, false] {
        let numeric = if integer { Ty::Integer } else { Ty::Real };
        let a = variable("a", Ty::Uninterpreted(0));
        let b = variable("b", Ty::Uninterpreted(0));
        let same = compare(Op::Equal, a.clone(), b.clone());
        let fa = call(0, numeric, vec![a.clone()]);
        let fb = call(0, numeric, vec![b]);
        assert_eq!(
            solve(&[same, compare(Op::Distinct, fa.clone(), fb)], integer),
            ScriptAnswer::Unsat
        );
        let other = call(1, numeric, vec![a]);
        assert_eq!(
            solve(&[compare(Op::Distinct, fa, other)], integer),
            ScriptAnswer::Sat
        );
    }
}

#[test]
fn arithmetic_equality_drives_boolean_congruence_in_both_directions() {
    for integer in [true, false] {
        for reverse in [false, true] {
            let numeric = if integer { Ty::Integer } else { Ty::Real };
            let a = variable("a", numeric);
            let b = variable("b", numeric);
            let fa = call(0, Ty::Boolean, vec![a.clone()]);
            let fb = call(0, Ty::Boolean, vec![b.clone()]);
            let (positive, negative) = if reverse { (fb, fa) } else { (fa, fb) };
            let roots = [
                compare(Op::Leq, a.clone(), b.clone()),
                compare(Op::Geq, a, b),
                positive,
                op(Op::Not, Ty::Boolean, vec![negative]),
            ];
            assert_eq!(solve(&roots, integer), ScriptAnswer::Unsat);
        }
    }
}

#[test]
fn user_sort_ite_and_nested_applications_preserve_congruence() {
    let user = Ty::Uninterpreted(0);
    let a = variable("a", user);
    let b = variable("b", user);
    let choice = variable("p", Ty::Boolean);
    let selected = op(Op::Ite, user, vec![choice.clone(), a.clone(), b]);
    let fa = call(0, user, vec![a]);
    let fs = call(0, user, vec![selected]);
    let outer_a = call(1, Ty::Integer, vec![fa]);
    let outer_s = call(1, Ty::Integer, vec![fs]);
    assert_eq!(
        solve(&[choice, compare(Op::Distinct, outer_a, outer_s)], true),
        ScriptAnswer::Unsat
    );
}

#[test]
fn purification_refuses_open_ill_sorted_mixed_and_boolean_argument_terms() {
    let control = CheckControl::new(&CheckLimits::default());
    let user = variable("a", Ty::Uninterpreted(0));
    let invalid = [
        Expression::Application(
            Op::Add,
            Ty::Uninterpreted(0),
            vec![user.clone(), user.clone()],
        ),
        Expression::Bound(0, Ty::Boolean),
        Expression::Quantifier(
            true,
            Ty::Integer,
            Box::new(Expression::Bound(0, Ty::Boolean)),
        ),
        call(0, Ty::Boolean, vec![variable("p", Ty::Boolean)]),
        user,
        compare(
            Op::Equal,
            variable("r", Ty::Real),
            number(Rational::from(0), Ty::Real).unwrap(),
        ),
    ];
    for root in invalid {
        assert!(prepare(&[root], true, &control).is_err());
    }
    let fractional = Expression::Number(Rational::from((1, 2)), Ty::Integer);
    assert!(Dag::default().capture(&fractional, &control, 0).is_err());
}

#[test]
fn purification_keeps_shared_nodes_and_exact_numeric_values() {
    let control = CheckControl::new(&CheckLimits::default());
    let mut dag = Dag::default();
    let value = number(Rational::from(1), Ty::Integer).unwrap();
    let first = dag.capture(&value, &control, 0).unwrap();
    assert_eq!(first, dag.capture(&value, &control, 0).unwrap());
    assert_ne!(
        first,
        dag.capture(
            &number(Rational::from(2), Ty::Integer).unwrap(),
            &control,
            0
        )
        .unwrap()
    );
    assert_ne!(
        first,
        dag.capture(&number(Rational::from(1), Ty::Real).unwrap(), &control, 0)
            .unwrap()
    );
}

#[test]
fn purification_observes_stops_and_congruence_budget() {
    let stopped = CheckControl::new(&CheckLimits {
        timeout: Some(std::time::Duration::ZERO),
        ..CheckLimits::default()
    });
    assert!(prepare(&[], true, &stopped).is_err());
    let control = CheckControl::new(&CheckLimits::default());
    let mut dag = Dag::default();
    for index in 0..100 {
        let argument = number(Rational::from(index), Ty::Integer).unwrap();
        dag.capture(&call(0, Ty::Integer, vec![argument]), &control, 0)
            .unwrap();
    }
    assert!(dag.congruence(&control).is_err());
}

#[test]
fn bound_text_refuses_arithmetic_and_fixed_values_for_user_codes() {
    let control = CheckControl::new(&CheckLimits::default());
    for integer in [true, false] {
        let sort = if integer { "Int" } else { "Real" };
        let logic = if integer { "QF_LIA" } else { "QF_LRA" };
        let codes = HashMap::from([
            ("c".into(), Ty::Uninterpreted(0)),
            ("d".into(), Ty::Uninterpreted(0)),
        ]);
        for assertion in [
            "(= (+ c 1) d)",
            "(= c 3)",
            "(< c d)",
            "(= (ite true c 0) d)",
        ] {
            let source = format!("(set-logic {logic})(declare-const c {sort})(declare-const d {sort})(assert {assertion})");
            assert!(
                check_codes(&source, &codes, integer, &control).is_err(),
                "{source}"
            );
        }
        let source = format!("(set-logic {logic})(declare-const c {sort})(declare-const d {sort})(assert (= (ite true c d) d))");
        check_codes(&source, &codes, integer, &control).unwrap();
    }
}
