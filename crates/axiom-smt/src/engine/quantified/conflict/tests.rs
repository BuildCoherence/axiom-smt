use super::*;
use crate::certify::quantified::{ClaimNode, QuantifiedStep, Refusal, Verdict};
use crate::engine::quantified::solve::{
    check_refutation, GroundView, LoopBudget, LoopOutcome, LoopUnknown, QuantifiedSolve,
};
use crate::query::quantified::smtlib_reader::{read, ReadQuery};
use crate::query::CheckLimits;

fn control() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

fn prepare(source: &str) -> (ReadQuery, Lowering, Model) {
    let query = read(source, false).unwrap();
    let lowering = Lowering::of_query(&query.snapshot).unwrap();
    let mut view = GroundView::new(&query.snapshot);
    assert!(matches!(
        view.search(&lowering, &control()).unwrap(),
        crate::engine::encode::EngineAnswer::Sat(_)
    ));
    let model = view.take_model();
    (query, lowering, model)
}

fn narrow_query() -> String {
    let mut source = String::from("(declare-sort U 0)(declare-fun p (U) Bool)");
    for i in 0..48 {
        source.push_str(&format!("(declare-fun a{i} () U)(assert (p a{i}))"));
    }
    source.push_str(
        "(declare-fun b () U)(assert (not (p b)))
        (assert (forall ((x U)(y U)) (or (p x) (distinct x y))))",
    );
    source
}

#[test]
fn shallow_clause_validation_matches_three_valued_truth_tables() {
    let query = read("(declare-fun q () Bool)", false).unwrap();
    let boolean = query.snapshot.bool_sort();
    let model = prepare("").2;
    let make = |operator, args: Vec<Formula>| Formula::Ground {
        operator,
        sort: boolean,
        arguments: args.into_boxed_slice(),
    };
    for count in 0..=4 {
        for encoded in 0..3usize.pow(count) {
            let mut code = encoded;
            let mut values = Vec::new();
            let mut arguments = Vec::new();
            for _ in 0..count {
                let value = code % 3;
                code /= 3;
                values.push(value);
                arguments.push(make(
                    match value {
                        0 => Operator::BoolConst(false),
                        1 => Operator::BoolConst(true),
                        _ => Operator::Apply(query.declarations["q"]),
                    },
                    Vec::new(),
                ));
            }
            let expected = !values.contains(&1) && values.iter().filter(|&&v| v == 2).count() <= 1;
            let disjunction = make(Operator::Or, arguments.clone());
            let negated_conjunction = make(
                Operator::Not,
                vec![make(
                    Operator::And,
                    arguments
                        .iter()
                        .map(|f| make(Operator::Not, vec![f.clone()]))
                        .collect(),
                )],
            );
            let mut bodies = vec![disjunction, negated_conjunction];
            if let Some(first) = arguments.first() {
                bodies.push(make(
                    Operator::Implies,
                    vec![
                        make(Operator::Not, vec![first.clone()]),
                        make(Operator::Or, arguments[1..].to_vec()),
                    ],
                ));
            }
            for body in bodies {
                let literals = search::validation_literals(&body, &control())
                    .unwrap()
                    .unwrap();
                let actual = search::clause_unknowns(&model, &literals, &Vec::new(), &control())
                    .unwrap()
                    .is_some_and(|unknown| unknown <= 1);
                assert_eq!(actual, expected, "count {count}, assignment {encoded}");
            }
        }
    }
}

#[test]
fn shallow_clause_unknowns_require_known_arguments_and_preserve_disequalities() {
    let query = read(
        "(declare-sort U 0)(declare-fun p (U) Bool)(declare-fun q () Bool)",
        false,
    )
    .unwrap();
    let boolean = query.snapshot.bool_sort();
    let sort = query
        .snapshot
        .live_sorts()
        .find(|(sort, _)| *sort != boolean)
        .unwrap()
        .0;
    let mut model = prepare("").2;
    model.witnesses = vec![Some(Value::Class(1)), Some(Value::Class(2))];
    let a = Formula::Witness { symbol: 0, sort };
    let b = Formula::Witness { symbol: 1, sort };
    let equality = Formula::Ground {
        operator: Operator::Equal,
        sort: boolean,
        arguments: vec![a.clone(), b].into_boxed_slice(),
    };
    let classify = |model: &Model, f: &Formula, state: &State| {
        search::clause_unknowns(model, &[(f, true)], state, &control()).unwrap()
    };
    assert_eq!(classify(&model, &equality, &Vec::new()), Some(1));
    model.disequalities.insert((1, 2));
    assert_eq!(classify(&model, &equality, &Vec::new()), Some(0));
    let missing = Formula::Ground {
        operator: Operator::Apply(query.declarations["p"]),
        sort: boolean,
        arguments: vec![Formula::Bound { index: 0, sort }].into_boxed_slice(),
    };
    assert_eq!(classify(&model, &missing, &vec![None]), None);
    assert_eq!(
        classify(&model, &missing, &vec![Some(Value::Class(1))]),
        Some(1)
    );
    let nullary = Formula::Ground {
        operator: Operator::Apply(query.declarations["q"]),
        sort: boolean,
        arguments: Box::new([]),
    };
    assert_eq!(classify(&model, &nullary, &Vec::new()), Some(1));
    assert_eq!(classify(&model, &a, &Vec::new()), None);
    assert_eq!(
        classify(&model, &Formula::Atom(AtomId(0)), &Vec::new()),
        None
    );
}

#[test]
fn shallow_clause_validation_checks_depth_inside_literal_arguments() {
    let query = read("(declare-sort U 0)(declare-fun f (U) U)", false).unwrap();
    let boolean = query.snapshot.bool_sort();
    let sort = query
        .snapshot
        .live_sorts()
        .find(|(s, _)| *s != boolean)
        .unwrap()
        .0;
    let declaration = query.declarations["f"];
    let mut model = prepare("").2;
    model.witnesses = vec![Some(Value::Class(1)), Some(Value::Class(2))];
    model.disequalities.insert((1, 2));
    model
        .insert_application(
            declaration,
            vec![Value::Class(1)],
            Value::Class(1),
            &control(),
        )
        .unwrap();
    let mut term = Formula::Witness { symbol: 0, sort };
    for _ in 0..MAX_DEPTH - 2 {
        term = Formula::Ground {
            operator: Operator::Apply(declaration),
            sort,
            arguments: vec![term].into_boxed_slice(),
        };
    }
    let equality = Formula::Ground {
        operator: Operator::Equal,
        sort: boolean,
        arguments: vec![term, Formula::Witness { symbol: 1, sort }].into_boxed_slice(),
    };
    assert_eq!(
        model.eval(&equality, &Vec::new(), &control()).unwrap(),
        Some(Value::Bool(false))
    );
    let body = Formula::Ground {
        operator: Operator::Or,
        sort: boolean,
        arguments: vec![equality].into_boxed_slice(),
    };
    assert!(search::validation_literals(&body, &control())
        .unwrap()
        .is_none());
    assert_eq!(model.eval(&body, &Vec::new(), &control()).unwrap(), None);
    assert!(!propagating(&model, &body, &Vec::new(), &control()).unwrap());
}

#[test]
fn shallow_clause_validation_preserves_stops_and_unsupported_fallback() {
    let query = read("(declare-fun q () Bool)", false).unwrap();
    let body = Formula::Ground {
        operator: Operator::And,
        sort: query.snapshot.bool_sort(),
        arguments: Box::new([]),
    };
    assert!(search::validation_literals(&body, &control())
        .unwrap()
        .is_none());
    let parent = control();
    let stopped = parent.within_work(0);
    assert!(matches!(
        search::validation_literals(&body, &stopped),
        Err(Incomplete::Stopped(_))
    ));
    assert!(matches!(
        search::clause_unknowns(&prepare("").2, &[], &Vec::new(), &stopped),
        Err(Incomplete::Stopped(_))
    ));
}

#[test]
fn one_clause_scan_reuses_extraction_within_a_work_allowance() {
    let query = read("(declare-fun q () Bool)", false).unwrap();
    let boolean = query.snapshot.bool_sort();
    let mut arguments = vec![
        Formula::Ground {
            operator: Operator::BoolConst(false),
            sort: boolean,
            arguments: Box::new([]),
        };
        64
    ];
    arguments.push(Formula::Ground {
        operator: Operator::Apply(query.declarations["q"]),
        sort: boolean,
        arguments: Box::new([]),
    });
    let body = Formula::Ground {
        operator: Operator::Or,
        sort: boolean,
        arguments: arguments.into_boxed_slice(),
    };
    let model = prepare("").2;
    let parent = control();
    let bounded = parent.within_work(2500);
    let literals = search::validation_literals(&body, &bounded)
        .unwrap()
        .unwrap();
    for _ in 0..8 {
        assert_eq!(
            search::clause_unknowns(&model, &literals, &Vec::new(), &bounded).unwrap(),
            Some(1)
        );
    }
    let old = parent.within_work(2500);
    let repeated = (|| -> Result<(), Incomplete> {
        for _ in 0..8 {
            let conflict = model.eval(&body, &Vec::new(), &old)? == Some(Value::Bool(false));
            assert!(conflict || propagating(&model, &body, &Vec::new(), &old)?);
        }
        Ok(())
    })();
    assert!(matches!(repeated, Err(Incomplete::Stopped(_))));
}

#[test]
fn native_clause_validation_reaches_a_checked_refutation_with_two_instances() {
    let source = "(declare-sort U 0)(declare-fun b () U)(declare-fun a () U)
        (declare-fun p (U) Bool)(declare-fun q (U) Bool)(declare-fun r (U) Bool)
        (assert (distinct b a))(assert (q b))(assert (not (p a)))
        (assert (r a))(assert (not (r b)))
        (assert (forall ((x U)(y U)) (or (p x) (q y))))
        (assert (forall ((z U)) (=> (r z) (not (q z)))))";
    let (query, mut lowering, native) = prepare(source);
    let boolean = query.snapshot.bool_sort();
    let sort = query
        .snapshot
        .live_sorts()
        .find(|(s, _)| *s != boolean)
        .unwrap()
        .0;
    let constant = |name: &str| Formula::Ground {
        operator: Operator::Apply(query.declarations[name]),
        sort,
        arguments: Box::new([]),
    };
    let class = |name: &str| match native
        .eval(&constant(name), &Vec::new(), &control())
        .unwrap()
        .unwrap()
    {
        Value::Class(value) => value,
        _ => panic!("expected an uninterpreted class"),
    };
    let (a, b) = (class("a"), class("b"));
    let renamed = |value| match value {
        Value::Class(v) if v == b => Value::Class(0),
        Value::Class(v) if v == a => Value::Class(1),
        Value::Class(v) => Value::Class(v + 2),
        value => value,
    };
    let mut model = prepare("").2;
    model.atoms = native.atoms.iter().map(|v| v.map(renamed)).collect();
    model.witnesses = native.witnesses.iter().map(|v| v.map(renamed)).collect();
    model.disequalities.insert((0, 1));
    for (&declaration, rows) in &native.apps {
        for row in rows {
            model
                .insert_application(
                    declaration,
                    row.args.iter().copied().map(renamed).collect(),
                    renamed(row.value),
                    &control(),
                )
                .unwrap();
        }
    }
    let added = lowering
        .conflict_instances(&model, 2, 4000, &control())
        .unwrap();
    let steps = lowering
        .certificate_with(&query.snapshot, 1 << 20, &control())
        .unwrap();
    assert!(matches!(
        check_refutation(&query.snapshot, steps, &control()),
        LoopOutcome::Unsat(_)
    ));
    assert_eq!(added, 2);
}

#[test]
fn external_whole_clause_evaluation_retains_the_original_validation_path() {
    #[derive(Debug)]
    struct WholeClause;
    impl Interpretation for WholeClause {
        fn eval(
            &self,
            _: &Model,
            formula: &Formula,
            state: &State,
            _: &CheckControl,
        ) -> Result<Option<Value>, Incomplete> {
            Ok((!state.is_empty()
                && state.iter().all(Option::is_some)
                && matches!(
                    formula,
                    Formula::Ground {
                        operator: Operator::Implies,
                        ..
                    }
                ))
            .then_some(Value::Bool(false)))
        }
        fn handles(&self, _: Declaration) -> bool {
            false
        }
        fn equal(&self, _: Value, _: Value) -> Option<bool> {
            None
        }
    }
    let (_, mut lowering, native) = prepare(
        "(declare-sort U 0)(declare-fun a () U)
        (declare-fun p (U) Bool)(declare-fun q (U) Bool)
        (assert (p a))(assert (q a))
        (assert (forall ((x U)) (=> (p x) (q x))))",
    );
    let mut applications = Vec::new();
    for (&declaration, rows) in &native.apps {
        for row in rows {
            applications.push((declaration, row.args.clone(), row.value));
        }
    }
    let model = Model::observed(
        applications,
        native.witnesses,
        native.atoms,
        Box::new(WholeClause),
        &control(),
    )
    .unwrap();
    assert_eq!(
        lowering
            .conflict_instances(&model, 1, 1000, &control())
            .unwrap(),
        1
    );
}

#[test]
fn fresh_uf_operands_need_complete_native_evidence() {
    let (query, _, model) = prepare(
        "(declare-sort U 0)(declare-fun a () U)(declare-fun p (U) Bool)
         (declare-fun f (U) U)(declare-fun g (U) U)(assert (p a))",
    );
    let sort = query.sorts["U"];
    let apply = |name: &str, arguments: Vec<Formula>| Formula::Ground {
        operator: Operator::Apply(query.declarations[name]),
        sort,
        arguments: arguments.into_boxed_slice(),
    };
    let a = apply("a", vec![]);
    let value = model.eval(&a, &Vec::new(), &control()).unwrap().unwrap();
    let x = Formula::Bound { index: 0, sort };
    let fresh = apply("f", vec![apply("g", vec![x])]);
    let body = Formula::Ground {
        operator: Operator::Equal,
        sort: query.snapshot.bool_sort(),
        arguments: vec![fresh.clone(), a].into_boxed_slice(),
    };
    let literals = search::validation_literals(&body, &control())
        .unwrap()
        .unwrap();
    let state = vec![Some(value)];
    assert_eq!(model.eval(&fresh, &state, &control()).unwrap(), None);
    assert_eq!(
        search::clause_unknowns(&model, &literals, &state, &control()).unwrap(),
        None
    );
    assert_eq!(
        search::clause_unknowns_with_fresh(&model, &literals, &state, true, &control()).unwrap(),
        Some(1)
    );
    assert_eq!(
        search::clause_unknowns_with_fresh(&model, &literals, &vec![None], true, &control())
            .unwrap(),
        None
    );
    let observed =
        Model::observed(vec![], vec![], vec![], Box::new(Uninterpreted), &control()).unwrap();
    assert_eq!(
        search::clause_unknowns_with_fresh(&observed, &literals, &state, true, &control()).unwrap(),
        None
    );
    assert_eq!(model.eval(&fresh, &state, &control()).unwrap(), None);
}

#[test]
fn fresh_uf_operands_reject_unknown_constants_quantifiers_and_depth() {
    let (query, _, model) = prepare(
        "(declare-sort U 0)(declare-fun a () U)(declare-fun p (U) Bool)
         (declare-fun b () U)(declare-fun f (U) U)(declare-fun choose (Bool) U)
         (assert (p a))",
    );
    let sort = query.sorts["U"];
    let a = Formula::Ground {
        operator: Operator::Apply(query.declarations["a"]),
        sort,
        arguments: Box::new([]),
    };
    let value = model.eval(&a, &Vec::new(), &control()).unwrap().unwrap();
    let call = |argument| Formula::Ground {
        operator: Operator::Apply(query.declarations["f"]),
        sort,
        arguments: vec![argument].into_boxed_slice(),
    };
    let unknown = Formula::Ground {
        operator: Operator::Apply(query.declarations["b"]),
        sort,
        arguments: Box::new([]),
    };
    assert_eq!(model.eval(&unknown, &Vec::new(), &control()).unwrap(), None);
    let quantified = Formula::Ground {
        operator: Operator::Apply(query.declarations["choose"]),
        sort,
        arguments: vec![Formula::Forall {
            binders: vec![sort].into_boxed_slice(),
            body: Box::new(Formula::Ground {
                operator: Operator::BoolConst(true),
                sort: query.snapshot.bool_sort(),
                arguments: Box::new([]),
            }),
        }]
        .into_boxed_slice(),
    };
    let mut deep = Formula::Bound { index: 0, sort };
    for _ in 0..MAX_DEPTH {
        deep = call(deep);
    }
    for argument in [call(unknown), quantified, deep] {
        let body = Formula::Ground {
            operator: Operator::Equal,
            sort: query.snapshot.bool_sort(),
            arguments: vec![argument, a.clone()].into_boxed_slice(),
        };
        assert_eq!(
            search::clause_unknowns_with_fresh(
                &model,
                &[(&body, true)],
                &vec![Some(value)],
                true,
                &control()
            )
            .unwrap(),
            None
        );
    }
}

#[test]
fn argument_matches_keep_alternatives_and_join_new_bindings() {
    let (query, _, model) = prepare(
        "(declare-sort U 0)
         (declare-fun a () U)(declare-fun b () U)(declare-fun c () U)(declare-fun d () U)
         (declare-fun f (U) U)(declare-fun g (U) U)(declare-fun h (U) U)
         (declare-fun fresh (U U U) U)
         (assert (distinct a b c d))
         (assert (= (f a) a))(assert (= (g b) b))(assert (= (h c) c))",
    );
    let sort = query.sorts["U"];
    let apply = |name: &str, args: Vec<Formula>| Formula::Ground {
        operator: Operator::Apply(query.declarations[name]),
        sort,
        arguments: args.into_boxed_slice(),
    };
    let value = |name| {
        model
            .eval(&apply(name, vec![]), &Vec::new(), &control())
            .unwrap()
            .unwrap()
    };
    let x = Formula::Bound { index: 1, sort };
    let y = Formula::Bound { index: 0, sort };
    let body = Formula::Ground {
        operator: Operator::Equal,
        sort: query.snapshot.bool_sort(),
        arguments: vec![
            apply(
                "fresh",
                vec![
                    apply("f", vec![x.clone()]),
                    apply("g", vec![x]),
                    apply("h", vec![y]),
                ],
            ),
            apply("d", vec![]),
        ]
        .into_boxed_slice(),
    };
    let domains = HashMap::new();
    let check_control = control();
    let mut search = Search {
        model: &model,
        evaluation: model::Evaluation::new(&model, &check_control),
        domains: &domains,
        remaining: 1000,
        observed: false,
        depth: 0,
        control: &check_control,
    };
    let states = search.propagation_states(&body, vec![None, None]).unwrap();
    assert!(states.contains(&vec![Some(value("c")), Some(value("a"))]));
    assert!(states.contains(&vec![Some(value("c")), Some(value("b"))]));
    assert!(states.contains(&vec![None, None]));
    assert!(search.remaining >= 500);
    let prior = vec![None, Some(value("b"))];
    let states = search.propagation_states(&body, prior.clone()).unwrap();
    assert!(states.contains(&vec![Some(value("c")), Some(value("b"))]));
    assert!(states.iter().all(|state| state[1] == prior[1]));
}

#[test]
fn argument_matches_do_not_enumerate_bare_variables() {
    let (query, _, model) = prepare(
        "(declare-sort U 0)(declare-fun a () U)(declare-fun p (U) Bool)
         (declare-fun f (U) U)(assert (p a))",
    );
    let sort = query.sorts["U"];
    let body = Formula::Ground {
        operator: Operator::Equal,
        sort: query.snapshot.bool_sort(),
        arguments: vec![
            Formula::Ground {
                operator: Operator::Apply(query.declarations["f"]),
                sort,
                arguments: vec![Formula::Bound { index: 0, sort }].into_boxed_slice(),
            },
            Formula::Ground {
                operator: Operator::Apply(query.declarations["a"]),
                sort,
                arguments: Box::new([]),
            },
        ]
        .into_boxed_slice(),
    };
    let domains = HashMap::new();
    let check_control = control();
    let mut search = Search {
        model: &model,
        evaluation: model::Evaluation::new(&model, &check_control),
        domains: &domains,
        remaining: 1,
        observed: false,
        depth: 0,
        control: &check_control,
    };
    assert_eq!(
        search.propagation_states(&body, vec![None]).unwrap(),
        vec![vec![None]]
    );
    assert_eq!(search.remaining, 1);
}

#[test]
fn argument_evidence_keeps_nested_binders_scoped_and_obeys_cancellation() {
    let (query, _, model) = prepare(
        "(declare-sort U 0)(declare-fun a () U)(declare-fun f (U) U)
         (declare-fun choose (Bool) U)(assert (= (f a) a))",
    );
    let sort = query.sorts["U"];
    let a = Formula::Ground {
        operator: Operator::Apply(query.declarations["a"]),
        sort,
        arguments: Box::new([]),
    };
    let nested = Formula::Forall {
        binders: vec![sort].into_boxed_slice(),
        body: Box::new(Formula::Ground {
            operator: Operator::Equal,
            sort: query.snapshot.bool_sort(),
            arguments: vec![
                Formula::Ground {
                    operator: Operator::Apply(query.declarations["f"]),
                    sort,
                    arguments: vec![Formula::Bound { index: 0, sort }].into_boxed_slice(),
                },
                Formula::Bound { index: 1, sort },
            ]
            .into_boxed_slice(),
        }),
    };
    let body = Formula::Ground {
        operator: Operator::Equal,
        sort: query.snapshot.bool_sort(),
        arguments: vec![
            Formula::Ground {
                operator: Operator::Apply(query.declarations["choose"]),
                sort,
                arguments: vec![nested].into_boxed_slice(),
            },
            a,
        ]
        .into_boxed_slice(),
    };
    let token = crate::query::CancellationToken::new();
    let check_control = CheckControl::new(&CheckLimits {
        cancellation: Some(token.clone()),
        ..CheckLimits::default()
    });
    let domains = HashMap::new();
    let mut search = Search {
        model: &model,
        evaluation: model::Evaluation::new(&model, &check_control),
        domains: &domains,
        remaining: 100,
        observed: false,
        depth: 0,
        control: &check_control,
    };
    assert_eq!(
        search.propagation_states(&body, vec![None]).unwrap(),
        vec![vec![None]]
    );
    token.cancel();
    assert!(matches!(
        search.propagation_states(&body, vec![None]),
        Err(Incomplete::Stopped(StopReason::Cancelled))
    ));
    assert!(matches!(
        search::clause_unknowns_with_fresh(
            &model,
            &[(&body, true)],
            &vec![None],
            true,
            &check_control
        ),
        Err(Incomplete::Stopped(StopReason::Cancelled))
    ));
}

#[test]
fn argument_evidence_does_not_invert_unknown_boolean_arguments() {
    let (query, _, model) = prepare(
        "(declare-sort U 0)(declare-fun a () U)(declare-fun b () U)(declare-fun c () U)
         (declare-fun f (Bool) U)(declare-fun g (U) U)
         (assert (distinct a b))(assert (= (f false) c))",
    );
    let sort = query.sorts["U"];
    let atom = |name: &str| Formula::Ground {
        operator: Operator::Apply(query.declarations[name]),
        sort,
        arguments: Box::new([]),
    };
    let a = model
        .eval(&atom("a"), &Vec::new(), &control())
        .unwrap()
        .unwrap();
    let b = model
        .eval(&atom("b"), &Vec::new(), &control())
        .unwrap()
        .unwrap();
    let equality = Formula::Ground {
        operator: Operator::Equal,
        sort: query.snapshot.bool_sort(),
        arguments: vec![Formula::Bound { index: 0, sort }, atom("a")].into_boxed_slice(),
    };
    let body = Formula::Ground {
        operator: Operator::Equal,
        sort: query.snapshot.bool_sort(),
        arguments: vec![
            Formula::Ground {
                operator: Operator::Apply(query.declarations["g"]),
                sort,
                arguments: vec![Formula::Ground {
                    operator: Operator::Apply(query.declarations["f"]),
                    sort,
                    arguments: vec![equality].into_boxed_slice(),
                }]
                .into_boxed_slice(),
            },
            atom("c"),
        ]
        .into_boxed_slice(),
    };
    let mut domains = HashMap::new();
    domains.insert(sort, vec![a, b]);
    domains.insert(
        query.snapshot.bool_sort(),
        vec![Value::Bool(false), Value::Bool(true)],
    );
    let check_control = control();
    let mut search = Search {
        model: &model,
        evaluation: model::Evaluation::new(&model, &check_control),
        domains: &domains,
        remaining: 1000,
        observed: false,
        depth: 0,
        control: &check_control,
    };
    assert_eq!(
        search.propagation_states(&body, vec![None]).unwrap(),
        vec![vec![None]]
    );
    let state = vec![Some(b)];
    let literals = search::validation_literals(&body, &control())
        .unwrap()
        .unwrap();
    assert_eq!(
        search::clause_unknowns_with_fresh(&model, &literals, &state, true, &control()).unwrap(),
        Some(1)
    );
}

#[test]
fn argument_matches_revisit_patterns_after_boolean_inputs_are_bound() {
    let (query, _, model) = prepare(
        "(declare-sort U 0)
         (declare-fun a () U)(declare-fun b () U)(declare-fun c () U)(declare-fun d () U)
         (declare-fun h (U) U)(declare-fun f (Bool U) U)(declare-fun g (U U) U)
         (assert (distinct a b c d))(assert (= (h a) a))(assert (= (f false b) c))",
    );
    let sort = query.sorts["U"];
    let apply = |name: &str, args: Vec<Formula>| Formula::Ground {
        operator: Operator::Apply(query.declarations[name]),
        sort,
        arguments: args.into_boxed_slice(),
    };
    let value = |name| {
        model
            .eval(&apply(name, vec![]), &Vec::new(), &control())
            .unwrap()
            .unwrap()
    };
    let x = Formula::Bound { index: 1, sort };
    let y = Formula::Bound { index: 0, sort };
    let boolean = Formula::Ground {
        operator: Operator::Equal,
        sort: query.snapshot.bool_sort(),
        arguments: vec![x.clone(), apply("d", vec![])].into_boxed_slice(),
    };
    let body = Formula::Ground {
        operator: Operator::Equal,
        sort: query.snapshot.bool_sort(),
        arguments: vec![
            apply("g", vec![apply("f", vec![boolean, y]), apply("h", vec![x])]),
            apply("c", vec![]),
        ]
        .into_boxed_slice(),
    };
    let mut domains = HashMap::new();
    domains.insert(sort, vec![value("a"), value("b"), value("c"), value("d")]);
    domains.insert(
        query.snapshot.bool_sort(),
        vec![Value::Bool(false), Value::Bool(true)],
    );
    let check_control = control();
    let mut search = Search {
        model: &model,
        evaluation: model::Evaluation::new(&model, &check_control),
        domains: &domains,
        remaining: 1000,
        observed: false,
        depth: 0,
        control: &check_control,
    };
    let states = search.propagation_states(&body, vec![None, None]).unwrap();
    assert!(states.contains(&vec![Some(value("b")), Some(value("a"))]));
    assert!(search.remaining >= 500);
}

fn checked_argument_refutation(source: &str) -> LoopOutcome {
    checked_argument_refutation_with_batch(source, 100)
}

fn checked_argument_refutation_with_batch(source: &str, batch: usize) -> LoopOutcome {
    let (query, mut lowering, mut model) = prepare(source);
    let mut view = GroundView::new(&query.snapshot);
    for round in 1..=2 {
        lowering
            .conflict_instances(&model, round * batch, 2000, &control())
            .unwrap();
        match view.search(&lowering, &control()).unwrap() {
            crate::engine::encode::EngineAnswer::Unsat(_) => {
                let steps = lowering
                    .certificate_with(&query.snapshot, GROUND_QUERY_NODES, &control())
                    .unwrap();
                return check_refutation(&query.snapshot, steps, &control());
            }
            crate::engine::encode::EngineAnswer::Sat(_) => model = view.take_model(),
            _ => break,
        }
    }
    LoopOutcome::Unknown(LoopUnknown::IncompleteReasoning)
}

#[test]
fn operand_evidence_reaches_checked_unsat_without_the_enclosing_application() {
    let outcome = checked_argument_refutation(
        "(declare-sort U 0)
         (declare-fun a () U)(declare-fun b () U)(declare-fun c () U)
         (declare-fun p (U) Bool)(declare-fun h (U) U)(declare-fun f (U U) U)
         (assert (p a))(assert (= (h b) c))
         (assert (forall ((x U)(y U)) (=> (p x) (= (f x (h y)) a))))
         (assert (forall ((x U)(y U)) (not (= (f x (h y)) a))))",
    );
    assert!(matches!(outcome, LoopOutcome::Unsat(_)));
}

#[test]
fn recursive_fresh_uf_arguments_reach_checked_unsat() {
    let outcome = checked_argument_refutation(
        "(declare-sort U 0)(declare-fun a () U)
         (declare-fun p (U) Bool)(declare-fun f (U) U)(declare-fun g (U) U)
         (assert (p a))
         (assert (forall ((x U)) (=> (p x) (= (f (g x)) a))))
         (assert (forall ((x U)) (not (= (f (g x)) a))))",
    );
    assert!(matches!(outcome, LoopOutcome::Unsat(_)));
}

#[test]
fn nested_quantified_literals_remain_unknown_for_either_polarity() {
    let query = read("(declare-sort U 0)", false).unwrap();
    let model = prepare("").2;
    for value in [false, true] {
        let nested = Formula::Forall {
            binders: vec![query.sorts["U"]].into_boxed_slice(),
            body: Box::new(Formula::Ground {
                operator: Operator::BoolConst(value),
                sort: query.snapshot.bool_sort(),
                arguments: Box::new([]),
            }),
        };
        assert_eq!(model.eval(&nested, &Vec::new(), &control()).unwrap(), None);
        for positive in [false, true] {
            assert_eq!(
                search::clause_unknowns(&model, &[(&nested, positive)], &Vec::new(), &control())
                    .unwrap(),
                Some(1)
            );
        }
    }
}

#[test]
fn nested_quantified_units_require_complete_native_bindings() {
    let query = read("(declare-sort U 0)", false).unwrap();
    let native = prepare("").2;
    let observed =
        Model::observed(vec![], vec![], vec![], Box::new(Uninterpreted), &control()).unwrap();
    let nested = Formula::Forall {
        binders: vec![query.sorts["U"]].into_boxed_slice(),
        body: Box::new(Formula::Ground {
            operator: Operator::Equal,
            sort: query.snapshot.bool_sort(),
            arguments: vec![
                Formula::Bound {
                    index: 0,
                    sort: query.sorts["U"],
                },
                Formula::Bound {
                    index: 1,
                    sort: query.sorts["U"],
                },
            ]
            .into_boxed_slice(),
        }),
    };
    let state = vec![Some(Value::Class(1))];
    assert_eq!(
        search::clause_unknowns(&native, &[(&nested, true)], &vec![None], &control()).unwrap(),
        None
    );
    assert_eq!(
        search::clause_unknowns(&native, &[(&nested, true)], &state, &control()).unwrap(),
        Some(1)
    );
    assert_eq!(
        search::clause_unknowns(&observed, &[(&nested, true)], &state, &control()).unwrap(),
        None
    );
    let domains = HashMap::new();
    let check_control = control();
    for (model, expected) in [(&native, 1), (&observed, 0)] {
        let mut search = Search {
            model,
            evaluation: model::Evaluation::new(model, &check_control),
            domains: &domains,
            remaining: 100,
            observed: false,
            depth: 0,
            control: &check_control,
        };
        assert_eq!(
            search
                .propagation_states(&nested, state.clone())
                .unwrap()
                .len(),
            expected
        );
        assert!(search
            .propagation_states(&nested, vec![None])
            .unwrap()
            .is_empty());
        assert!(search
            .seek(&nested, false, state.clone())
            .unwrap()
            .is_empty());
        assert!(!propagating(model, &nested, &state, &control()).unwrap());
    }
}

#[test]
fn multiple_nested_unknown_literals_do_not_select_a_unit() {
    let query = read("(declare-sort U 0)", false).unwrap();
    let nested = Formula::Forall {
        binders: vec![query.sorts["U"]].into_boxed_slice(),
        body: Box::new(Formula::Ground {
            operator: Operator::BoolConst(false),
            sort: query.snapshot.bool_sort(),
            arguments: Box::new([]),
        }),
    };
    let body = Formula::Ground {
        operator: Operator::Or,
        sort: query.snapshot.bool_sort(),
        arguments: vec![nested.clone(), nested].into_boxed_slice(),
    };
    let model = prepare("").2;
    let literals = search::validation_literals(&body, &control())
        .unwrap()
        .unwrap();
    assert_eq!(
        search::clause_unknowns(&model, &literals, &Vec::new(), &control()).unwrap(),
        Some(2)
    );
    let domains = HashMap::new();
    let check_control = control();
    let mut search = Search {
        model: &model,
        evaluation: model::Evaluation::new(&model, &check_control),
        domains: &domains,
        remaining: 100,
        observed: false,
        depth: 0,
        control: &check_control,
    };
    assert!(search
        .propagation_states(&body, Vec::new())
        .unwrap()
        .is_empty());
}

#[test]
fn nested_quantifier_context_keeps_the_evaluation_depth_limit() {
    let query = read("(declare-sort U 0)", false).unwrap();
    let mut body = Formula::Forall {
        binders: vec![query.sorts["U"]].into_boxed_slice(),
        body: Box::new(Formula::Ground {
            operator: Operator::BoolConst(false),
            sort: query.snapshot.bool_sort(),
            arguments: Box::new([]),
        }),
    };
    for _ in 0..MAX_DEPTH {
        body = Formula::Ground {
            operator: Operator::Not,
            sort: query.snapshot.bool_sort(),
            arguments: vec![body].into_boxed_slice(),
        };
    }
    assert!(search::validation_literals(&body, &control())
        .unwrap()
        .is_none());
    assert!(!propagating(&prepare("").2, &body, &Vec::new(), &control()).unwrap());
}

#[test]
fn nested_quantified_unit_instances_reach_checked_unsat() {
    let source = "(declare-sort U 0)(declare-fun f (U U) U)
        (declare-fun a () U)(declare-fun b () U)(declare-fun c () U)
        (assert (not (= (f (f a b) c) (f a (f b c)))))
        (assert (forall ((x U)(y U))
          (=> (exists ((u U)(v U)(w U))
                (and (= x (f (f u v) w)) (= y (f u (f v w)))))
              (= x y))))";
    let (query, mut lowering, model) = prepare(source);
    lowering
        .conflict_instances(&model, 100, 2000, &control())
        .unwrap();
    let mut view = GroundView::new(&query.snapshot);
    assert!(matches!(
        view.search(&lowering, &control()).unwrap(),
        crate::engine::encode::EngineAnswer::Sat(_)
    ));
    lowering
        .conflict_instances(&view.take_model(), 100, 2000, &control())
        .unwrap();
    let steps = lowering
        .certificate_with(&query.snapshot, 1 << 20, &control())
        .unwrap();
    assert!(matches!(
        check_refutation(&query.snapshot, steps, &control()),
        LoopOutcome::Unsat(_)
    ));
}

#[test]
fn conflicting_instance_is_selected_and_checked_within_one_round() {
    let query = read(&narrow_query(), false).unwrap();
    let mut old = Lowering::of_query(&query.snapshot).unwrap();
    assert_eq!(old.match_triggers(2000, &control()).unwrap(), 0);
    assert_eq!(old.saturate(1, 2000, &control()), Err(Incomplete::Budget));
    let mut view = GroundView::new(&query.snapshot);
    assert!(matches!(
        view.search(&old, &control()).unwrap(),
        crate::engine::encode::EngineAnswer::Sat(_)
    ));
    let mut solve = QuantifiedSolve::new(
        &query.snapshot,
        LoopBudget {
            rounds: 1,
            lemmas: 4000,
        },
    )
    .unwrap();
    assert!(matches!(solve.run(&control()), LoopOutcome::Unsat(_)));
    assert_eq!(solve.lowering().instances, 1);
}

#[test]
fn propagating_instance_has_one_unknown_literal() {
    let (_, mut lowering, model) = prepare(
        "(declare-sort U 0)(declare-fun a () U)
        (declare-fun p (U) Bool)(declare-fun q (U) Bool)
        (assert (p a))(assert (forall ((x U)) (=> (p x) (q x))))",
    );
    assert_eq!(
        lowering
            .conflict_instances(&model, 100, 100, &control())
            .unwrap(),
        1
    );
    let source = lowering
        .sources
        .iter()
        .find(|source| !source.skolem)
        .unwrap();
    let a = source.tuple[0].clone();
    let mut state = vec![None];
    state[0] = model.eval(&a, &Vec::new(), &control()).unwrap();
    let body = &lowering.atoms[source.atom.0 as usize].body;
    assert_eq!(model.eval(body, &state, &control()).unwrap(), None);
    assert!(propagating(&model, body, &state, &control()).unwrap());
}

#[test]
fn no_useful_instance_leaves_the_old_producer_available() {
    let (query, mut lowering, model) = prepare(
        "(declare-sort U 0)(declare-fun a () U)
        (declare-fun p (U) Bool)(assert (p a))(assert (forall ((x U)) (p x)))",
    );
    assert_eq!(
        lowering
            .conflict_instances(&model, 100, 100, &control())
            .unwrap(),
        0
    );
    assert!(lowering.match_triggers(100, &control()).unwrap() > 0);
    let mut solve = QuantifiedSolve::new(
        &query.snapshot,
        LoopBudget {
            rounds: 1,
            lemmas: 100,
        },
    )
    .unwrap();
    assert!(matches!(solve.run(&control()), LoopOutcome::Unknown(_)));
    assert!(solve.lowering().instances > 0);
}

#[test]
fn mixed_sort_instances_are_closed_current_and_outermost_first() {
    let (_, mut lowering, model) = prepare(
        "(declare-sort U 0)(declare-sort V 0)
        (declare-fun a () U)(declare-fun b () V)(declare-fun p (U) Bool)(declare-fun q (V) Bool)
        (assert (not (p a)))(assert (not (q b)))
        (assert (forall ((x U)(y V)) (or (p x)(q y))))",
    );
    assert_eq!(
        lowering
            .conflict_instances(&model, 100, 100, &control())
            .unwrap(),
        1
    );
    let terms = lowering.ground_terms_with(&control()).unwrap();
    for source in lowering.sources.iter().filter(|source| !source.skolem) {
        for (term, sort) in source
            .tuple
            .iter()
            .zip(lowering.atoms[source.atom.0 as usize].binders.iter())
        {
            assert!(
                matches!(term,Formula::Ground{sort:actual,..}|Formula::Witness{sort:actual,..} if actual==sort)
            );
            assert!(closed_with(term, &control()).unwrap());
            assert!(terms[sort].contains(term));
        }
    }
}

#[test]
fn altered_conflict_substitution_is_refused_by_the_instance_checker() {
    let query = read(&narrow_query(), false).unwrap();
    let mut solve = QuantifiedSolve::new(
        &query.snapshot,
        LoopBudget {
            rounds: 1,
            lemmas: 4000,
        },
    )
    .unwrap();
    solve.search(&control()).unwrap();
    let mut steps = solve.steps().unwrap();
    assert!(matches!(
        check_refutation(&query.snapshot, solve.steps().unwrap(), &control()),
        LoopOutcome::Unsat(_)
    ));
    let instance = steps
        .iter_mut()
        .find_map(|step| match step {
            QuantifiedStep::InstanceLemma(claim) => Some(claim),
            _ => None,
        })
        .unwrap();
    instance.vector[1] = ClaimNode::Ground {
        operator: Operator::Apply(query.declarations["a0"]),
        sort: query.sorts["U"],
        arguments: Box::new([]),
    };
    assert!(matches!(
        check_refutation(&query.snapshot, steps, &control()),
        LoopOutcome::Unknown(LoopUnknown::Unchecked {
            verdict: Verdict::Refused(Refusal::ConclusionDiffers { .. }),
            ..
        })
    ));
}

#[test]
fn unmerged_classes_do_not_establish_disequality() {
    let (_, _, model) = prepare(
        "(declare-sort U 0)(declare-fun a () U)(declare-fun b () U)
        (declare-fun p (U) Bool)(assert (p a))(assert (p b))
        (assert (forall ((x U)) (p x)))",
    );
    assert_eq!(model.equal(Value::Class(1), Value::Class(2)), None);
    assert_eq!(model.equal(Value::Class(1), Value::Class(1)), Some(true));
}

#[test]
fn productive_passes_stop_at_the_round_based_cap() {
    let mut source =
        String::from("(declare-sort U 0)(declare-fun p (U) Bool)(declare-fun f (U) U)");
    for i in 0..16 {
        source.push_str(&format!("(declare-fun a{i} () U)"));
    }
    for i in 0..15 {
        source.push_str(&format!("(assert (= (f a{i}) a{}))", i + 1));
    }
    source.push_str("(assert (p a0))(assert (forall ((x U)) (=> (p x) (p (f x)))))");
    let query = read(&source, false).unwrap();
    let mut solve = QuantifiedSolve::new(
        &query.snapshot,
        LoopBudget {
            rounds: 1,
            lemmas: 4000,
        },
    )
    .unwrap();
    assert!(matches!(
        solve.run(&control()),
        LoopOutcome::Unknown(LoopUnknown::RoundBudget)
    ));
    assert_eq!(solve.lowering().instances, 56);
    assert_eq!(solve.rounds(), 9);
}

#[test]
fn nested_atom_bodies_supply_no_ground_representatives() {
    let (query, mut lowering, mut model) = prepare(
        "(declare-sort U 0)(declare-fun a () U)(declare-fun b () U)
        (declare-fun f (U) U)(declare-fun p (U) Bool)(declare-fun r (U U) Bool)
        (assert (p a))(assert (not (p b)))(assert (forall ((x U))
            (and (p x) (forall ((y U)) (r (f a) y)))))",
    );
    // Supply a saved row for f(a), which occurs only inside an atom body.
    // Its value must not become an eligible representative for x.
    let a = model.apps[&query.declarations["a"]][0].value;
    let hidden = Value::Class(u32::MAX);
    let f = query.declarations["f"];
    let p = query.declarations["p"];
    model
        .insert_application(f, vec![a], hidden, &control())
        .unwrap();
    model
        .insert_application(p, vec![hidden], Value::Bool(false), &control())
        .unwrap();
    assert_eq!(
        lowering
            .conflict_instances(&model, 100, 1000, &control())
            .unwrap(),
        1
    );
    let terms = lowering.ground_terms_with(&control()).unwrap();
    for source in lowering.sources.iter().filter(|source| !source.skolem) {
        for (term, sort) in source
            .tuple
            .iter()
            .zip(lowering.atoms[source.atom.0 as usize].binders.iter())
        {
            assert!(closed_with(term, &control()).unwrap());
            assert!(terms[sort].contains(term));
            assert!(
                matches!(term,Formula::Ground{operator:Operator::Apply(declaration),arguments,..} if *declaration==query.declarations["b"] && arguments.is_empty())
            );
        }
    }
}

#[test]
fn scoped_checks_select_only_current_lowering_terms() {
    use crate::query::quantified::QuantifiedFixtureBuilder;
    use crate::term::quantified::OriginalKind;
    fn check(snapshot: &QuerySnapshot, name: &str) {
        let mut solve = QuantifiedSolve::new(
            snapshot,
            LoopBudget {
                rounds: 1,
                lemmas: 100,
            },
        )
        .unwrap();
        assert!(matches!(solve.run(&control()), LoopOutcome::Unsat(_)));
        let lowering = solve.lowering();
        let current = lowering.ground_terms_with(&control()).unwrap();
        for source in lowering.sources.iter().filter(|source| !source.skolem) {
            for (term, sort) in source
                .tuple
                .iter()
                .zip(lowering.atoms[source.atom.0 as usize].binders.iter())
            {
                assert!(current[sort].contains(term));
                let Formula::Ground {
                    operator: Operator::Apply(declaration),
                    ..
                } = term
                else {
                    panic!("a current source constant is selected");
                };
                assert_eq!(snapshot.declaration(*declaration).unwrap().name, name);
            }
        }
        assert_eq!(lowering.instances, 1);
    }
    let mut query = read(
        "(declare-sort U 0)(declare-fun a () U)(declare-fun b () U)
        (declare-fun p (U) Bool)(assert (forall ((x U)) (p x)))(assert (not (p a)))",
        true,
    )
    .unwrap();
    check(&query.snapshot, "a");
    query.session.pop(1).unwrap();
    query.session.push(1).unwrap();
    let truth = query.session.bool_const(true).unwrap();
    let universal = query.session.assert(truth, None).unwrap();
    let negative = query.session.assert(truth, None).unwrap();
    let seed = query
        .session
        .prepare_query(&[], CheckLimits::default())
        .unwrap();
    let mut builder = QuantifiedFixtureBuilder::new(&seed).unwrap();
    let sort = query.sorts["U"];
    let boolean = query.snapshot.bool_sort();
    let x = builder.bound(&[sort], 0).unwrap();
    let px = builder
        .ground(Operator::Apply(query.declarations["p"]), boolean, &[x])
        .unwrap();
    let all = builder
        .quantifier(&[], OriginalKind::Forall, &[sort], px)
        .unwrap();
    let b = builder
        .ground(Operator::Apply(query.declarations["b"]), sort, &[])
        .unwrap();
    let pb = builder
        .ground(Operator::Apply(query.declarations["p"]), boolean, &[b])
        .unwrap();
    let not_pb = builder.ground(Operator::Not, boolean, &[pb]).unwrap();
    builder.assertion(universal, all).unwrap();
    builder.assertion(negative, not_pb).unwrap();
    let snapshot = builder.finish(&control()).unwrap();
    check(&snapshot, "b");
}

#[test]
fn unavailable_quantified_atom_does_not_select_instances() {
    let (_, mut lowering, mut model) = prepare(
        "(declare-sort U 0)(declare-fun a () U)(declare-fun p (U) Bool)
        (assert (not (p a)))(assert (forall ((x U)) (p x)))",
    );
    model.atoms[0] = None;
    assert_eq!(
        lowering
            .conflict_instances(&model, 100, 100, &control())
            .unwrap(),
        0
    );
}

#[test]
fn evaluation_preserves_a_stop_inside_distinct_pairs() {
    use std::cell::Cell;
    use std::rc::Rc;
    use std::time::Duration;
    let (query, _, model) =
        prepare("(declare-sort U 0)(declare-fun a () U)(declare-fun p (U) Bool)(assert (p a))");
    let boolean = query.snapshot.bool_sort();
    let formula = Formula::Ground {
        operator: Operator::Distinct,
        sort: boolean,
        arguments: (0..100)
            .map(|_| Formula::Ground {
                operator: Operator::BoolConst(false),
                sort: boolean,
                arguments: Box::new([]),
            })
            .collect(),
    };
    let calls = Rc::new(Cell::new(0));
    let observed = Rc::clone(&calls);
    let control = CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(Duration::from_nanos(1)),
            ..CheckLimits::default()
        },
        move || {
            observed.set(observed.get() + 1);
            if observed.get() >= 250 {
                Duration::from_nanos(1)
            } else {
                Duration::ZERO
            }
        },
    );
    assert_eq!(
        model.eval(&formula, &Vec::new(), &control),
        Err(Incomplete::Stopped(StopReason::TimedOut))
    );
    assert!(calls.get() >= 250);
}

#[test]
fn model_evaluation_allocation_failure_stops_for_memory() {
    use crate::check_control::ResourceKind;
    let (query, _, model) =
        prepare("(declare-sort U 0)(declare-fun a () U)(declare-fun p (U) Bool)(assert (p a))");
    let boolean = query.snapshot.bool_sort();
    let formula = Formula::Ground {
        operator: Operator::Apply(query.declarations["p"]),
        sort: boolean,
        arguments: (0..1024)
            .map(|_| Formula::Ground {
                operator: Operator::BoolConst(false),
                sort: boolean,
                arguments: Box::new([]),
            })
            .collect(),
    };
    let control = control();
    let result = crate::engine::sat::tests::refusing_allocations_from(4096, || {
        model.eval(&formula, &Vec::new(), &control)
    });
    assert_eq!(
        result,
        Err(Incomplete::Stopped(StopReason::ResourceExhausted(
            ResourceKind::Memory
        )))
    );
    assert_eq!(
        control.poll(),
        Err(StopReason::ResourceExhausted(ResourceKind::Memory))
    );
}

#[test]
fn completion_handles_wide_binders_without_recursive_calls() {
    let (query, _, model) =
        prepare("(declare-sort U 0)(declare-fun a () U)(declare-fun p (U) Bool)(assert (p a))");
    let control = control();
    let sort = query.sorts["U"];
    let domains = HashMap::from([(sort, vec![Value::Class(1)])]);
    let mut search = Search {
        model: &model,
        evaluation: model::Evaluation::new(&model, &control),
        domains: &domains,
        remaining: 4096,
        observed: false,
        depth: 0,
        control: &control,
    };
    let completed = search
        .complete(vec![None; 2048], &vec![sort; 2048])
        .unwrap();
    assert_eq!(completed.len(), 1);
    assert!(completed[0].iter().all(|v| *v == Some(Value::Class(1))));
}

#[test]
fn boolean_search_agrees_with_each_truth_table() {
    let (query, _, model) =
        prepare("(declare-sort U 0)(declare-fun a () U)(declare-fun p (U) Bool)(assert (p a))");
    let sort = query.snapshot.bool_sort();
    let x = Formula::Bound { index: 0, sort };
    let y = Formula::Bound { index: 1, sort };
    let ground = |operator, arguments: Vec<Formula>| Formula::Ground {
        operator,
        sort,
        arguments: arguments.into_boxed_slice(),
    };
    type Truth = fn(bool, bool) -> bool;
    let cases: Vec<(Formula, Truth)> = vec![
        (ground(Operator::And, vec![x.clone(), y.clone()]), |a, b| {
            a && b
        }),
        (ground(Operator::Or, vec![x.clone(), y.clone()]), |a, b| {
            a || b
        }),
        (
            ground(Operator::Implies, vec![x.clone(), y.clone()]),
            |a, b| !a || b,
        ),
        (
            ground(Operator::Equal, vec![x.clone(), y.clone()]),
            |a, b| a == b,
        ),
        (
            ground(Operator::Distinct, vec![x.clone(), y.clone()]),
            |a, b| a != b,
        ),
        (ground(Operator::Xor, vec![x.clone(), y.clone()]), |a, b| {
            a ^ b
        }),
        (
            ground(
                Operator::Ite,
                vec![x.clone(), y.clone(), ground(Operator::Not, vec![y.clone()])],
            ),
            |a, b| if a { b } else { !b },
        ),
        (ground(Operator::Not, vec![x]), |a, _| !a),
    ];
    let domains = HashMap::from([(sort, vec![Value::Bool(false), Value::Bool(true)])]);
    for (body, truth) in cases {
        for want in [false, true] {
            let control = control();
            let mut search = Search {
                model: &model,
                evaluation: model::Evaluation::new(&model, &control),
                domains: &domains,
                remaining: 2000,
                observed: false,
                depth: 0,
                control: &control,
            };
            let mut actual = HashSet::new();
            for state in search.seek(&body, want, vec![None; 2]).unwrap() {
                actual.extend(search.complete(state, &[sort, sort]).unwrap());
            }
            let mut expected = HashSet::new();
            for a in [false, true] {
                for b in [false, true] {
                    let state = vec![Some(Value::Bool(a)), Some(Value::Bool(b))];
                    assert_eq!(
                        model.eval(&body, &state, &control).unwrap(),
                        Some(Value::Bool(truth(a, b)))
                    );
                    if truth(a, b) == want {
                        expected.insert(state);
                    }
                }
            }
            assert_eq!(actual, expected, "{body:?}, requested {want}");
        }
    }
}

#[test]
fn nested_model_applications_keep_each_argument_slice() {
    let (query, _, model) = prepare(
        "(declare-sort U 0)
        (declare-fun a () U)(declare-fun b () U)(declare-fun c () U)
        (declare-fun f (U) U)(declare-fun g (U U) U)
        (assert (distinct a b c))
        (assert (= (f a) b))(assert (= (g a b) c))(assert (= (g b b) a))",
    );
    let sort = query.sorts["U"];
    let apply = |name: &str, arguments: Vec<Formula>| Formula::Ground {
        operator: Operator::Apply(query.declarations[name]),
        sort,
        arguments: arguments.into_boxed_slice(),
    };
    let a = apply("a", vec![]);
    let b = apply("b", vec![]);
    let c = apply("c", vec![]);
    let fa = apply("f", vec![a.clone()]);
    let empty = Vec::new();
    assert_eq!(
        model.eval(&apply("g", vec![a.clone(), fa.clone()]), &empty, &control()),
        model.eval(&c, &empty, &control()),
    );
    assert_eq!(
        model.eval(&apply("g", vec![fa.clone(), fa]), &empty, &control()),
        model.eval(&a, &empty, &control()),
    );
    assert_ne!(model.eval(&a, &empty, &control()).unwrap(), None);
    assert_ne!(model.eval(&b, &empty, &control()).unwrap(), None);
    assert_ne!(model.eval(&c, &empty, &control()).unwrap(), None);
}

#[test]
fn an_unknown_application_restores_the_surrounding_arguments() {
    let (query, _, model) = prepare(
        "(declare-sort U 0)(declare-fun a () U)(declare-fun b () U)
        (declare-fun f (U) U)(declare-fun p (U) Bool)
        (declare-fun q (Bool Bool) Bool)
        (assert (distinct a b))(assert (= (f a) b))
        (assert (p b))(assert (not (q true true)))",
    );
    let u = query.sorts["U"];
    let boolean = query.snapshot.bool_sort();
    let apply = |name: &str, sort, arguments: Vec<Formula>| Formula::Ground {
        operator: Operator::Apply(query.declarations[name]),
        sort,
        arguments: arguments.into_boxed_slice(),
    };
    let a = apply("a", u, vec![]);
    let b = apply("b", u, vec![]);
    let missing = apply("p", boolean, vec![apply("f", u, vec![b.clone()])]);
    let known = apply("p", boolean, vec![apply("f", u, vec![a])]);
    let disjunction = Formula::Ground {
        operator: Operator::Or,
        sort: boolean,
        arguments: vec![missing.clone(), known.clone()].into_boxed_slice(),
    };
    let formula = apply("q", boolean, vec![known, disjunction]);
    assert_eq!(model.eval(&missing, &Vec::new(), &control()).unwrap(), None);
    assert_eq!(
        model.eval(&formula, &Vec::new(), &control()).unwrap(),
        Some(Value::Bool(false)),
    );
}

#[test]
fn nested_model_application_conflicts_reach_the_checked_answer() {
    let source = "(declare-sort U 0)
        (declare-fun a () U)(declare-fun b () U)(declare-fun c () U)
        (declare-fun f (U) U)(declare-fun g (U U) U)(declare-fun p (U) Bool)
        (assert (distinct a b c))(assert (= (f a) b))(assert (= (g a b) c))
        (assert (not (p c)))
        (assert (forall ((x U)) (p (g x (f x)))))";
    let (query, mut lowering, model) = prepare(source);
    lowering
        .conflict_instances(&model, 1000, 1000, &control())
        .unwrap();
    let steps = lowering
        .certificate_with(&query.snapshot, 1 << 20, &control())
        .unwrap();
    assert!(matches!(
        check_refutation(&query.snapshot, steps, &control()),
        LoopOutcome::Unsat(_)
    ));
}

#[derive(Debug)]
struct Uninterpreted;

impl Interpretation for Uninterpreted {
    fn eval(
        &self,
        _: &Model,
        _: &Formula,
        _: &State,
        _: &CheckControl,
    ) -> Result<Option<Value>, Incomplete> {
        Ok(None)
    }
    fn handles(&self, _: Declaration) -> bool {
        false
    }
    fn equal(&self, _: Value, _: Value) -> Option<bool> {
        None
    }
}

#[test]
fn application_candidates_keep_order_and_ignore_duplicate_rows() {
    let query = read("(declare-sort U 0)(declare-fun p (U U) Bool)", false).unwrap();
    let declaration = query.declarations["p"];
    let c = Value::Class;
    let model = Model::observed(
        vec![
            (declaration, vec![c(1), c(2)], Value::Bool(true)),
            (declaration, vec![c(3), c(4)], Value::Bool(false)),
            (declaration, vec![c(1), c(5)], Value::Bool(false)),
            (declaration, vec![c(1), c(2)], Value::Bool(false)),
            (declaration, vec![c(6), c(4)], Value::Bool(false)),
        ],
        vec![],
        vec![],
        Box::new(Uninterpreted),
        &control(),
    )
    .unwrap();
    assert_eq!(model.apps[&declaration].len(), 4);
    assert_eq!(
        model
            .candidate_rows(declaration, None, &[None, None], &control())
            .unwrap(),
        None
    );
    assert_eq!(
        model
            .candidate_rows(
                declaration,
                Some(Value::Bool(false)),
                &[None, None],
                &control()
            )
            .unwrap(),
        Some(&[1, 2, 3][..])
    );
    assert_eq!(
        model
            .candidate_rows(declaration, None, &[Some(c(1)), None], &control())
            .unwrap(),
        Some(&[0, 2][..])
    );
    assert_eq!(
        model
            .candidate_rows(
                declaration,
                Some(Value::Bool(false)),
                &[Some(c(1)), None],
                &control()
            )
            .unwrap(),
        Some(&[0, 2][..])
    );
    assert_eq!(
        model
            .candidate_rows(declaration, Some(c(90)), &[None, None], &control())
            .unwrap(),
        Some(&[][..])
    );
    assert_eq!(
        model
            .candidate_rows(declaration, None, &[Some(c(90)), None], &control())
            .unwrap(),
        Some(&[][..])
    );
}

#[test]
fn indexed_output_reaches_a_conflict_beyond_the_linear_effort_prefix() {
    let query = read("(declare-sort U 0)(declare-fun p (U) Bool)", false).unwrap();
    let declaration = query.declarations["p"];
    let applications = (0..2048)
        .map(|i| (declaration, vec![Value::Class(i)], Value::Bool(true)))
        .chain([(declaration, vec![Value::Class(2048)], Value::Bool(false))])
        .collect();
    let model = Model::observed(
        applications,
        vec![],
        vec![],
        Box::new(Uninterpreted),
        &control(),
    )
    .unwrap();
    let sort = query.sorts["U"];
    let body = Formula::Ground {
        operator: Operator::Apply(declaration),
        sort: query.snapshot.bool_sort(),
        arguments: vec![Formula::Bound { index: 0, sort }].into_boxed_slice(),
    };
    let control = control();
    let domains = HashMap::new();
    let mut search = Search {
        model: &model,
        evaluation: model::Evaluation::new(&model, &control),
        domains: &domains,
        remaining: 16,
        observed: false,
        depth: 0,
        control: &control,
    };
    assert_eq!(
        search.seek(&body, false, vec![None]).unwrap(),
        vec![vec![Some(Value::Class(2048))]]
    );
}

#[test]
fn indexed_known_argument_uses_the_selective_column_and_checks_the_rest() {
    let query = read("(declare-sort U 0)(declare-fun p (U U) Bool)", false).unwrap();
    let declaration = query.declarations["p"];
    let applications = (0..2048)
        .map(|i| {
            (
                declaration,
                vec![Value::Class(i), Value::Class(i + 2048)],
                Value::Bool(true),
            )
        })
        .collect();
    let model = Model::observed(
        applications,
        vec![],
        vec![],
        Box::new(Uninterpreted),
        &control(),
    )
    .unwrap();
    let sort = query.sorts["U"];
    let body = Formula::Ground {
        operator: Operator::Apply(declaration),
        sort: query.snapshot.bool_sort(),
        arguments: vec![
            Formula::Bound { index: 1, sort },
            Formula::Bound { index: 0, sort },
        ]
        .into_boxed_slice(),
    };
    let control = control();
    let domains = HashMap::new();
    let mut search = Search {
        model: &model,
        evaluation: model::Evaluation::new(&model, &control),
        domains: &domains,
        remaining: 16,
        observed: false,
        depth: 0,
        control: &control,
    };
    assert_eq!(
        search
            .seek(&body, true, vec![None, Some(Value::Class(2047))])
            .unwrap(),
        vec![vec![Some(Value::Class(4095)), Some(Value::Class(2047))]]
    );
    assert!(search
        .seek(&body, false, vec![None, Some(Value::Class(2047))])
        .unwrap()
        .is_empty());
}

#[test]
fn indexed_ground_conflict_reaches_checked_unsat_within_one_round() {
    let mut source = String::from("(declare-sort U 0)(declare-fun p (U) Bool)");
    for i in 0..2048 {
        source.push_str(&format!("(declare-fun a{i} () U)(assert (p a{i}))"));
    }
    source.push_str("(declare-fun b () U)(assert (not (p b)))(assert (forall ((x U)) (p x)))");
    let query = read(&source, false).unwrap();
    let mut solve = QuantifiedSolve::new(
        &query.snapshot,
        LoopBudget {
            rounds: 1,
            lemmas: 1000,
        },
    )
    .unwrap();
    assert!(matches!(solve.run(&control()), LoopOutcome::Unsat(_)));
    assert_eq!(solve.lowering().instances, 1);
}

#[test]
fn observed_application_index_preserves_cancellation_and_memory_stops() {
    use crate::check_control::ResourceKind;
    use crate::query::CancellationToken;
    let query = read("(declare-sort U 0)(declare-fun p (U) Bool)", false).unwrap();
    let declaration = query.declarations["p"];
    let token = CancellationToken::new();
    token.cancel();
    let cancelled = CheckControl::new(&CheckLimits {
        cancellation: Some(token),
        ..CheckLimits::default()
    });
    assert!(matches!(
        Model::observed(vec![], vec![], vec![], Box::new(Uninterpreted), &cancelled),
        Err(Incomplete::Stopped(StopReason::Cancelled))
    ));
    let control = control();
    let rows = vec![(declaration, vec![Value::Class(0)], Value::Bool(false))];
    let result = crate::engine::sat::tests::refusing_allocations_from(0, || {
        Model::observed(rows, vec![], vec![], Box::new(Uninterpreted), &control)
    });
    assert!(matches!(
        result,
        Err(Incomplete::Stopped(StopReason::ResourceExhausted(
            ResourceKind::Memory
        )))
    ));
}

#[test]
fn selective_conjunctive_matching_ignores_closed_observations() {
    let query = read(
        "(declare-sort U 0)(declare-fun a () U)
        (declare-fun p (U) Bool)(declare-fun q (U) Bool)(declare-fun r (U) Bool)",
        false,
    )
    .unwrap();
    let sort = query.sorts["U"];
    let boolean = query.snapshot.bool_sort();
    let apply = |name: &str, sort, arguments: Vec<Formula>| Formula::Ground {
        operator: Operator::Apply(query.declarations[name]),
        sort,
        arguments: arguments.into_boxed_slice(),
    };
    let applications = (0..2049)
        .map(|i| {
            (
                query.declarations["p"],
                vec![Value::Class(i)],
                Value::Bool(true),
            )
        })
        .chain([
            (query.declarations["a"], vec![], Value::Class(0)),
            (
                query.declarations["r"],
                vec![Value::Class(0)],
                Value::Bool(true),
            ),
            (
                query.declarations["q"],
                vec![Value::Class(2048)],
                Value::Bool(false),
            ),
        ])
        .collect();
    let model = Model::observed(
        applications,
        vec![],
        vec![],
        Box::new(Uninterpreted),
        &control(),
    )
    .unwrap();
    let x = Formula::Bound { index: 0, sort };
    let antecedent = Formula::Ground {
        operator: Operator::And,
        sort: boolean,
        arguments: vec![
            apply("p", boolean, vec![x.clone()]),
            apply("r", boolean, vec![apply("a", sort, vec![])]),
        ]
        .into_boxed_slice(),
    };
    let body = Formula::Ground {
        operator: Operator::Implies,
        sort: boolean,
        arguments: vec![antecedent, apply("q", boolean, vec![x])].into_boxed_slice(),
    };
    let control = control();
    let domains = HashMap::new();
    let mut search = Search {
        model: &model,
        evaluation: model::Evaluation::new(&model, &control),
        domains: &domains,
        remaining: 32,
        observed: false,
        depth: 0,
        control: &control,
    };
    assert_eq!(
        search.seek(&body, false, vec![None]).unwrap(),
        vec![vec![Some(Value::Class(2048))]]
    );
}

#[test]
fn selective_conjunctive_matching_reaches_checked_unsat() {
    let mut source = String::from(
        "(declare-sort U 0)(declare-fun p (U) Bool)(declare-fun q (U) Bool)
            (declare-fun r (U) Bool)",
    );
    for i in 0..2048 {
        source.push_str(&format!("(declare-fun a{i} () U)(assert (p a{i}))"));
    }
    source.push_str(
        "(declare-fun b () U)(assert (p b))(assert (not (q b)))
        (assert (forall ((x U)) (r x)))
        (assert (forall ((x U)) (=> (p x) (q x))))",
    );
    let query = read(&source, false).unwrap();
    let mut lowering = Lowering::of_query(&query.snapshot).unwrap();
    let mut applications = Vec::new();
    for i in 0..2049 {
        let name = if i == 2048 {
            "b".to_owned()
        } else {
            format!("a{i}")
        };
        applications.push((query.declarations[&name], vec![], Value::Class(i)));
        applications.push((
            query.declarations["p"],
            vec![Value::Class(i)],
            Value::Bool(true),
        ));
    }
    applications.push((
        query.declarations["q"],
        vec![Value::Class(2048)],
        Value::Bool(false),
    ));
    applications.push((
        query.declarations["r"],
        vec![Value::Class(0)],
        Value::Bool(false),
    ));
    let model = Model::observed(
        applications,
        vec![],
        vec![Some(Value::Bool(true)), Some(Value::Bool(true))],
        Box::new(Uninterpreted),
        &control(),
    )
    .unwrap();
    lowering
        .conflict_instances(&model, 2, 256, &control())
        .unwrap();
    let steps = lowering
        .certificate_with(&query.snapshot, 1 << 20, &control())
        .unwrap();
    assert!(matches!(
        check_refutation(&query.snapshot, steps, &control()),
        LoopOutcome::Unsat(_)
    ));
    assert_eq!(lowering.instances, 2);
}

#[test]
fn known_arguments_are_evaluated_once_under_the_work_allowance() {
    let query = read(
        "(declare-sort U 0)(declare-fun a () U)(declare-fun g (U) U)
        (declare-fun p (U U) Bool)",
        false,
    )
    .unwrap();
    let sort = query.sorts["U"];
    let apply = |name: &str, sort, arguments: Vec<Formula>| Formula::Ground {
        operator: Operator::Apply(query.declarations[name]),
        sort,
        arguments: arguments.into_boxed_slice(),
    };
    let mut applications = vec![
        (query.declarations["a"], vec![], Value::Class(0)),
        (
            query.declarations["g"],
            vec![Value::Class(0)],
            Value::Class(0),
        ),
    ];
    for i in 1..=32 {
        applications.push((
            query.declarations["p"],
            vec![Value::Class(i), Value::Class(0)],
            Value::Bool(false),
        ));
    }
    let parent = control();
    let model = Model::observed(
        applications,
        vec![],
        vec![],
        Box::new(Uninterpreted),
        &parent,
    )
    .unwrap();
    let mut known = apply("a", sort, vec![]);
    for _ in 0..64 {
        known = apply("g", sort, vec![known]);
    }
    let body = apply(
        "p",
        query.snapshot.bool_sort(),
        vec![Formula::Bound { index: 0, sort }, known],
    );
    let bounded = parent.within_work(4000);
    let domains = HashMap::new();
    let mut search = Search {
        model: &model,
        evaluation: model::Evaluation::new(&model, &bounded),
        domains: &domains,
        remaining: 10_000,
        observed: false,
        depth: 0,
        control: &bounded,
    };
    let actual = search.seek(&body, false, vec![None]).unwrap();
    let expected: Vec<_> = (1..=32).map(|i| vec![Some(Value::Class(i))]).collect();
    assert_eq!(actual, expected);
}

#[test]
fn an_unknown_argument_is_evaluated_after_an_earlier_argument_binds() {
    let query = read(
        "(declare-sort U 0)(declare-fun g (U) U)(declare-fun p (U U) Bool)",
        false,
    )
    .unwrap();
    let sort = query.sorts["U"];
    let c = Value::Class;
    let model = Model::observed(
        vec![
            (query.declarations["g"], vec![c(1)], c(2)),
            (
                query.declarations["p"],
                vec![c(1), c(2)],
                Value::Bool(false),
            ),
            (
                query.declarations["p"],
                vec![c(1), c(3)],
                Value::Bool(false),
            ),
        ],
        vec![],
        vec![],
        Box::new(Uninterpreted),
        &control(),
    )
    .unwrap();
    let x = Formula::Bound { index: 0, sort };
    let body = Formula::Ground {
        operator: Operator::Apply(query.declarations["p"]),
        sort: query.snapshot.bool_sort(),
        arguments: vec![
            x.clone(),
            Formula::Ground {
                operator: Operator::Apply(query.declarations["g"]),
                sort,
                arguments: vec![x].into_boxed_slice(),
            },
        ]
        .into_boxed_slice(),
    };
    let control = control();
    let domains = HashMap::new();
    let mut search = Search {
        model: &model,
        evaluation: model::Evaluation::new(&model, &control),
        domains: &domains,
        remaining: 100,
        observed: false,
        depth: 0,
        control: &control,
    };
    assert_eq!(
        search.seek(&body, false, vec![None]).unwrap(),
        vec![vec![Some(c(1))]]
    );
}

#[test]
fn known_boolean_values_survive_binding_extension() {
    let query = read("(declare-fun p (Bool Bool) Bool)", false).unwrap();
    let sort = query.snapshot.bool_sort();
    let model = Model::observed(
        vec![
            (
                query.declarations["p"],
                vec![Value::Bool(true), Value::Bool(false)],
                Value::Bool(false),
            ),
            (
                query.declarations["p"],
                vec![Value::Bool(false), Value::Bool(false)],
                Value::Bool(true),
            ),
        ],
        vec![],
        vec![],
        Box::new(Uninterpreted),
        &control(),
    )
    .unwrap();
    let x = Formula::Bound { index: 0, sort };
    let known = Formula::Ground {
        operator: Operator::And,
        sort,
        arguments: vec![
            Formula::Ground {
                operator: Operator::BoolConst(false),
                sort,
                arguments: Box::new([]),
            },
            x.clone(),
        ]
        .into_boxed_slice(),
    };
    let body = Formula::Ground {
        operator: Operator::Apply(query.declarations["p"]),
        sort,
        arguments: vec![x, known].into_boxed_slice(),
    };
    let control = control();
    let domains = HashMap::new();
    let mut search = Search {
        model: &model,
        evaluation: model::Evaluation::new(&model, &control),
        domains: &domains,
        remaining: 100,
        observed: false,
        depth: 0,
        control: &control,
    };
    assert_eq!(
        search.seek(&body, false, vec![None]).unwrap(),
        vec![vec![Some(Value::Bool(true))]]
    );
}

#[test]
fn productive_guidance_reserves_an_ordinary_matching_pass() {
    let mut end = String::from("a");
    for _ in 0..32 {
        end = format!("(f {end})");
    }
    let source = format!(
        "(declare-sort U 0)(declare-fun a () U)
        (declare-fun f (U) U)(declare-fun p (U) Bool)
        (assert (p a))(assert (not (p {end})))
        (assert (forall ((x U)) (=> (p x) (p (f x)))))"
    );
    let query = read(&source, false).unwrap();
    let mut solve = QuantifiedSolve::new(
        &query.snapshot,
        LoopBudget {
            rounds: 1,
            lemmas: 4000,
        },
    )
    .unwrap();
    assert!(matches!(solve.run(&control()), LoopOutcome::Unsat(_)));
    assert!(solve.rounds() <= 9);
}

#[test]
fn saved_model_evaluation_agrees_across_binding_states_and_unknown_applications() {
    let (query, _, model) = prepare(
        "(declare-sort U 0)(declare-fun a () U)(declare-fun b () U)
        (declare-fun f (U) U)(declare-fun p (U) Bool)
        (assert (distinct a b))(assert (= (f a) b))
        (assert (p a))(assert (not (p b)))",
    );
    let u = query.sorts["U"];
    let boolean = query.snapshot.bool_sort();
    let apply = |name: &str, sort, arguments: Vec<Formula>| Formula::Ground {
        operator: Operator::Apply(query.declarations[name]),
        sort,
        arguments: arguments.into_boxed_slice(),
    };
    let a = apply("a", u, vec![]);
    let b = apply("b", u, vec![]);
    let formulas = [
        apply("p", boolean, vec![Formula::Bound { index: 0, sort: u }]),
        apply("p", boolean, vec![apply("f", u, vec![a.clone()])]),
        apply("p", boolean, vec![apply("f", u, vec![b.clone()])]),
        Formula::Ground {
            operator: Operator::Or,
            sort: boolean,
            arguments: vec![
                Formula::Bound {
                    index: 0,
                    sort: boolean,
                },
                Formula::Ground {
                    operator: Operator::BoolConst(true),
                    sort: boolean,
                    arguments: Box::new([]),
                },
            ]
            .into_boxed_slice(),
        },
    ];
    let control = control();
    let states = [
        vec![None],
        vec![model.eval(&a, &Vec::new(), &control).unwrap()],
        vec![model.eval(&b, &Vec::new(), &control).unwrap()],
        vec![Some(Value::Bool(false))],
        vec![Some(Value::Bool(true))],
    ];
    let mut evaluation = model::Evaluation::new(&model, &control);
    for _ in 0..2 {
        for state in &states {
            for formula in &formulas {
                assert_eq!(
                    evaluation.eval(formula, state),
                    model.eval(formula, state, &control),
                );
            }
        }
    }
}

#[test]
fn saved_model_evaluation_retains_depth_limits_and_warm_cache_cancellation() {
    let (query, _, model) = prepare("(assert true)");
    let boolean = query.snapshot.bool_sort();
    let negate = |formula| Formula::Ground {
        operator: Operator::Not,
        sort: boolean,
        arguments: vec![formula].into_boxed_slice(),
    };
    let inner = negate(negate(Formula::Ground {
        operator: Operator::BoolConst(false),
        sort: boolean,
        arguments: Box::new([]),
    }));
    let mut deep = inner.clone();
    for _ in 0..MAX_DEPTH - 1 {
        deep = negate(deep);
    }
    let token = crate::query::CancellationToken::new();
    let control = CheckControl::new(&CheckLimits {
        timeout: None,
        cancellation: Some(token.clone()),
    });
    let mut evaluation = model::Evaluation::new(&model, &control);
    assert_eq!(
        evaluation.eval(&inner, &Vec::new()),
        Ok(Some(Value::Bool(false)))
    );
    assert_eq!(evaluation.eval(&deep, &Vec::new()), Ok(None));
    token.cancel();
    assert_eq!(
        evaluation.eval(&inner, &Vec::new()),
        Err(Incomplete::Stopped(StopReason::Cancelled)),
    );
}

#[test]
fn saved_model_evaluation_keeps_interpretation_hooks_binding_dependent() {
    #[derive(Debug)]
    struct BindingValue;
    impl Interpretation for BindingValue {
        fn eval(
            &self,
            _: &Model,
            _: &Formula,
            state: &State,
            _: &CheckControl,
        ) -> Result<Option<Value>, Incomplete> {
            Ok(state.first().copied().flatten())
        }
        fn handles(&self, _: Declaration) -> bool {
            true
        }
        fn equal(&self, _: Value, _: Value) -> Option<bool> {
            None
        }
    }
    let (query, _, _) = prepare("(assert true)");
    let control = control();
    let model = Model::observed(vec![], vec![], vec![], Box::new(BindingValue), &control).unwrap();
    let formula = Formula::Ground {
        operator: Operator::Not,
        sort: query.snapshot.bool_sort(),
        arguments: vec![Formula::Ground {
            operator: Operator::BoolConst(false),
            sort: query.snapshot.bool_sort(),
            arguments: Box::new([]),
        }]
        .into_boxed_slice(),
    };
    let mut evaluation = model::Evaluation::new(&model, &control);
    for value in [true, false, true] {
        assert_eq!(
            evaluation.eval(&formula, &vec![Some(Value::Bool(value))]),
            Ok(Some(Value::Bool(value))),
        );
    }
}

#[test]
fn saved_model_evaluation_allocation_failure_stops_for_memory() {
    use crate::check_control::ResourceKind;
    let (query, _, model) = prepare("(assert true)");
    let formula = Formula::Ground {
        operator: Operator::Not,
        sort: query.snapshot.bool_sort(),
        arguments: vec![Formula::Ground {
            operator: Operator::BoolConst(true),
            sort: query.snapshot.bool_sort(),
            arguments: Box::new([]),
        }]
        .into_boxed_slice(),
    };
    let control = control();
    let mut evaluation = model::Evaluation::new(&model, &control);
    let result = crate::engine::sat::tests::refusing_allocations_from(1, || {
        evaluation.eval(&formula, &Vec::new())
    });
    assert_eq!(
        result,
        Err(Incomplete::Stopped(StopReason::ResourceExhausted(
            ResourceKind::Memory
        ))),
    );
}

#[test]
fn fresh_binding_evidence_requires_each_observed_uf_slot() {
    let (query, _, model) = prepare(
        "(declare-sort U 0)(declare-fun a () U)(declare-fun b () U)
         (declare-fun f (U) U)(declare-fun choose (Bool) U)
         (assert (distinct a b))(assert (= (f a) a))(assert (= (choose true) a))",
    );
    let sort = query.sorts["U"];
    let boolean = query.snapshot.bool_sort();
    let apply = |name: &str, arguments: Vec<Formula>| Formula::Ground {
        operator: Operator::Apply(query.declarations[name]),
        sort,
        arguments: arguments.into_boxed_slice(),
    };
    let a = model
        .eval(&apply("a", vec![]), &Vec::new(), &control())
        .unwrap()
        .unwrap();
    let b = model
        .eval(&apply("b", vec![]), &Vec::new(), &control())
        .unwrap()
        .unwrap();
    let x = Formula::Bound { index: 0, sort };
    let y = Formula::Bound { index: 1, sort };
    let fx = apply("f", vec![x.clone()]);
    let fy = apply("f", vec![y.clone()]);
    let both = vec![(&fx, true), (&fy, true)];
    assert!(
        search::evidenced_bindings(&model, &both, &vec![Some(a), Some(a)], &control()).unwrap()
    );
    assert!(!search::evidenced_bindings(
        &model,
        &[(&fx, true)],
        &vec![Some(a), Some(a)],
        &control()
    )
    .unwrap());
    assert!(
        !search::evidenced_bindings(&model, &both, &vec![Some(a), Some(b)], &control()).unwrap()
    );
    let equality = Formula::Ground {
        operator: Operator::Equal,
        sort: boolean,
        arguments: vec![x, apply("a", vec![])].into_boxed_slice(),
    };
    let computed = apply("choose", vec![equality]);
    assert_eq!(
        model.eval(&computed, &vec![Some(a)], &control()).unwrap(),
        Some(a)
    );
    assert!(
        !search::evidenced_bindings(&model, &[(&computed, true)], &vec![Some(a)], &control())
            .unwrap()
    );
    let nested = Formula::Forall {
        binders: vec![sort].into_boxed_slice(),
        body: Box::new(fx.clone()),
    };
    assert!(
        !search::evidenced_bindings(&model, &[(&nested, true)], &vec![Some(a)], &control())
            .unwrap()
    );
    let mut deep = Formula::Ground {
        operator: Operator::BoolConst(true),
        sort: boolean,
        arguments: Box::new([]),
    };
    for _ in 0..MAX_DEPTH {
        deep = Formula::Ground {
            operator: Operator::Not,
            sort: boolean,
            arguments: vec![deep].into_boxed_slice(),
        };
    }
    assert!(
        !search::evidenced_bindings(&model, &[(&deep, true)], &Vec::new(), &control()).unwrap()
    );
    let token = crate::query::CancellationToken::new();
    let check_control = CheckControl::new(&CheckLimits {
        cancellation: Some(token.clone()),
        ..CheckLimits::default()
    });
    token.cancel();
    assert!(matches!(
        search::evidenced_bindings(&model, &both[1..], &vec![Some(a)], &check_control),
        Err(Incomplete::Stopped(StopReason::Cancelled))
    ));
}

#[test]
fn legacy_units_precede_fresh_operands_across_all_quantifiers() {
    let outcome = checked_argument_refutation_with_batch(
        "(declare-sort U 0)(declare-fun a () U)
         (declare-fun p (U) Bool)(declare-fun r (U) Bool)
         (declare-fun f (U) U)(declare-fun g (U) U)
         (assert (p a))
         (assert (forall ((x U)) (=> (p x) (= (f (g x)) a))))
         (assert (forall ((x U)) (=> (p x) (r x))))
         (assert (forall ((x U)) (not (r x))))",
        1,
    );
    assert!(matches!(outcome, LoopOutcome::Unsat(_)));
}

#[test]
fn observed_models_do_not_introduce_fresh_operands() {
    let (query, mut lowering, native) = prepare(
        "(declare-sort U 0)(declare-fun a () U)(declare-fun p (U) Bool)
         (declare-fun f (U) U)(declare-fun g (U) U)
         (assert (p a))
         (assert (forall ((x U)) (=> (p x) (= (f (g x)) a))))",
    );
    let a = native
        .eval(
            &Formula::Ground {
                operator: Operator::Apply(query.declarations["a"]),
                sort: query.sorts["U"],
                arguments: Box::new([]),
            },
            &Vec::new(),
            &control(),
        )
        .unwrap()
        .unwrap();
    let observed = Model::observed(
        vec![
            (query.declarations["a"], vec![], a),
            (query.declarations["p"], vec![a], Value::Bool(true)),
        ],
        native.witnesses.clone(),
        native.atoms.clone(),
        Box::new(Uninterpreted),
        &control(),
    )
    .unwrap();
    assert_eq!(
        lowering
            .conflict_instances(&observed, 8, 128, &control())
            .unwrap(),
        0
    );
    assert_eq!(
        lowering
            .conflict_instances(&native, 8, 128, &control())
            .unwrap(),
        1
    );
}

#[test]
fn observed_candidates_leave_fresh_operand_instances_for_the_full_search() {
    let (_, mut lowering, model) = prepare(
        "(declare-sort U 0)(declare-fun a () U)(declare-fun p (U) Bool)
         (declare-fun f (U) U)(declare-fun g (U) U)
         (assert (p a))
         (assert (forall ((x U)) (=> (p x) (= (f (g x)) a))))",
    );
    lowering.observed_candidates = true;
    assert_eq!(
        lowering
            .conflict_instances(&model, 8, 128, &control())
            .unwrap(),
        0
    );
    lowering.observed_candidates = false;
    assert_eq!(
        lowering
            .conflict_instances(&model, 8, 128, &control())
            .unwrap(),
        1
    );
}

#[test]
fn observed_candidates_do_not_select_nested_quantifier_holes() {
    let query = read("(declare-sort U 0)", false).unwrap();
    let nested = Formula::Forall {
        binders: vec![query.sorts["U"]].into_boxed_slice(),
        body: Box::new(Formula::Ground {
            operator: Operator::BoolConst(false),
            sort: query.snapshot.bool_sort(),
            arguments: Box::new([]),
        }),
    };
    let model = prepare("").2;
    let domains = HashMap::new();
    let check_control = control();
    for (observed, expected) in [(true, Vec::new()), (false, vec![Vec::new()])] {
        let mut search = Search {
            model: &model,
            evaluation: model::Evaluation::new(&model, &check_control),
            domains: &domains,
            remaining: 100,
            observed,
            depth: 0,
            control: &check_control,
        };
        assert_eq!(
            search.propagation_states(&nested, Vec::new()).unwrap(),
            expected
        );
    }
}

#[test]
fn observed_candidates_preserve_goal_order_with_bounded_matching() {
    let query = read(
        "(declare-sort U 0)(declare-fun p (U) Bool)(declare-fun q (U) Bool)",
        false,
    )
    .unwrap();
    let sort = query.sorts["U"];
    let boolean = query.snapshot.bool_sort();
    let applications = (0..65)
        .map(|index| {
            (
                query.declarations["p"],
                vec![Value::Class(index)],
                Value::Bool(true),
            )
        })
        .chain([(
            query.declarations["q"],
            vec![Value::Class(64)],
            Value::Bool(false),
        )])
        .collect();
    let model = Model::observed(
        applications,
        vec![],
        vec![],
        Box::new(Uninterpreted),
        &control(),
    )
    .unwrap();
    let apply = |name: &str| Formula::Ground {
        operator: Operator::Apply(query.declarations[name]),
        sort: boolean,
        arguments: vec![Formula::Bound { index: 0, sort }].into_boxed_slice(),
    };
    let body = Formula::Ground {
        operator: Operator::Implies,
        sort: boolean,
        arguments: vec![apply("p"), apply("q")].into_boxed_slice(),
    };
    let domains = HashMap::new();
    let check_control = control();
    for (observed, expected) in [
        (true, Vec::new()),
        (false, vec![vec![Some(Value::Class(64))]]),
    ] {
        let mut search = Search {
            model: &model,
            evaluation: model::Evaluation::new(&model, &check_control),
            domains: &domains,
            remaining: 32,
            observed,
            depth: 0,
            control: &check_control,
        };
        assert_eq!(search.seek(&body, false, vec![None]).unwrap(), expected);
    }
}

#[test]
fn observed_candidates_still_produce_a_checked_conflicting_instance() {
    let (query, mut lowering, model) = prepare(&narrow_query());
    lowering.observed_candidates = true;
    assert_eq!(
        lowering
            .conflict_instances(&model, 1000, 4000, &control())
            .unwrap(),
        1
    );
    let steps = lowering
        .certificate_with(&query.snapshot, GROUND_QUERY_NODES, &control())
        .unwrap();
    assert!(matches!(
        check_refutation(&query.snapshot, steps, &control()),
        LoopOutcome::Unsat(_)
    ));
}

const EQUAL_ARGUMENTS: &str = "(declare-sort U 0)(declare-fun f (U U) U)
    (declare-fun a () U)(declare-fun b () U)(declare-fun c () U)
    (assert (= a b))(assert (= (f a b) c))";

#[test]
fn ematching_binds_a_repeated_variable_through_equal_classes() {
    let (_, mut lowering, model) = prepare(&format!(
        "{EQUAL_ARGUMENTS}(assert (forall ((x U)) (distinct (f x x) c)))"
    ));
    assert_eq!(lowering.match_closed_triggers(100, &control()).unwrap(), 0);
    assert_eq!(
        lowering
            .ematch_instances(&model, 100, 100, &control())
            .unwrap(),
        1
    );
    let source = lowering
        .sources
        .iter()
        .find(|source| !source.skolem)
        .unwrap();
    let mut state = vec![None];
    state[0] = model
        .eval(&source.tuple[0], &Vec::new(), &control())
        .unwrap();
    let body = &lowering.atoms[source.atom.0 as usize].body;
    assert_eq!(
        model.eval(body, &state, &control()).unwrap(),
        Some(Value::Bool(false))
    );
}

#[test]
fn ematching_skips_an_instance_the_model_already_satisfies() {
    let (_, mut lowering, model) = prepare(&format!(
        "{EQUAL_ARGUMENTS}(assert (forall ((x U)) (= (f x x) c)))"
    ));
    assert_eq!(
        lowering
            .ematch_instances(&model, 100, 100, &control())
            .unwrap(),
        0
    );
}

#[test]
fn ematching_takes_each_atom_in_turn() {
    let (_, mut lowering, model) = prepare(
        "(declare-sort U 0)(declare-fun p (U) Bool)(declare-fun q (U) Bool)
        (declare-fun r (U) Bool)(declare-fun s (U) Bool)
        (declare-fun a1 () U)(declare-fun a2 () U)(declare-fun a3 () U)
        (assert (distinct a1 a2 a3))(assert (p a1))(assert (p a2))(assert (p a3))(assert (q a1))
        (assert (forall ((x U)) (or (not (p x)) (r x))))
        (assert (forall ((y U)) (or (not (q y)) (s y))))",
    );
    assert_eq!(
        lowering
            .ematch_instances(&model, 2, 100, &control())
            .unwrap(),
        2
    );
    let atoms: HashSet<_> = lowering
        .sources
        .iter()
        .filter(|source| !source.skolem)
        .map(|source| source.atom.0)
        .collect();
    assert_eq!(atoms.len(), 2);
}
