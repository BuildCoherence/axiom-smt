use super::*;
use crate::query::CheckLimits;

fn integer(value: i32) -> String {
    if value < 0 {
        format!("(- {})", -value)
    } else {
        value.to_string()
    }
}

fn answer(logic: &str, body: &str) -> Option<ScriptAnswer> {
    let source = format!("(set-logic {logic}){body}");
    check(
        &source,
        logic,
        Rc::new(CheckControl::new(&CheckLimits::default())),
    )
    .map(|result| result.0)
}

#[test]
fn euclidean_quotients_and_remainders_have_both_divisor_signs() {
    for dividend in [-13, -5, -1, 0, 1, 5, 13] {
        for divisor in [-5, -2, 2, 5] {
            let remainder = i32::rem_euclid(dividend, i32::abs(divisor));
            let quotient = (dividend - remainder) / divisor;
            for (operation, value) in [("div", quotient), ("mod", remainder)] {
                let dividend = integer(dividend);
                let divisor = integer(divisor);
                let expected = integer(value);
                let wrong_value = integer(value + 1);
                let body = format!("(assert (forall ((x Int)) (=> (= x {dividend}) (= ({operation} x {divisor}) {expected}))))");
                assert_eq!(answer("QF_NIA", &body), Some(ScriptAnswer::Sat), "{body}");
                let wrong = format!("(assert (exists ((x Int)) (and (= x {dividend}) (= ({operation} x {divisor}) {wrong_value}))))");
                assert_eq!(
                    answer("QF_NIA", &wrong),
                    Some(ScriptAnswer::Unsat),
                    "{wrong}"
                );
            }
        }
    }
}

#[test]
fn bounded_integer_projection_keeps_rounding_and_large_moduli() {
    for body in [
        "(assert (exists ((x Int)) (and (= x 0) (= (mod x 4294967296) 0))))",
        "(assert (forall ((x Int)) (= (+ (* (- 5) (div x (- 5))) (mod x (- 5))) x)))",
        "(assert (exists ((x Int)) (and (> (* 2 x) 3) (< (* 3 x) 7))))",
        "(assert (exists ((x Int)) (and (= x (- 13)) (= (div (+ (* 5 (div x 5)) 3) 5) (div x 5)))))",
        "(assert (exists ((x Int)) (and (= x (- 13)) (= (div (+ (* (- 5) (div x 5)) (- 3)) (- 5)) (+ (div x 5) 1)))))",
    ] {
        assert_eq!(answer("QF_NIA", body), Some(ScriptAnswer::Sat), "{body}");
    }
    for body in [
        "(assert (exists ((x Int)) (and (> (* 2 x) 3) (< (* 3 x) 6))))",
        "(assert (exists ((x Int)) (= (mod x 299993) 299993)))",
        "(assert (forall ((x Int)) (= (mod x 5) 0)))",
    ] {
        assert_eq!(answer("QF_NIA", body), Some(ScriptAnswer::Unsat), "{body}");
    }
}

#[test]
fn real_projection_and_alternation_preserve_open_endpoints() {
    for body in [
        "(assert (forall ((x Real)) (exists ((y Real)) (and (> y x) (< y (+ x 1))))))",
        "(assert (exists ((x Real)) (and (> (* 2 x) 3) (< (* 3 x) 6))))",
        "(assert (forall ((x Real)) (exists ((y Real)) (forall ((z Real)) (or (< z x) (> y x))))))",
    ] {
        assert_eq!(answer("QF_LRA", body), Some(ScriptAnswer::Sat), "{body}");
    }
    for body in [
        "(assert (exists ((x Real)) (and (> (* 2 x) 3) (<= (* 2 x) 3))))",
        "(assert (exists ((y Real)) (forall ((x Real)) (> y x))))",
    ] {
        assert_eq!(answer("QF_LRA", body), Some(ScriptAnswer::Unsat), "{body}");
    }
}

#[test]
fn redundant_disjunctions_do_not_expand_the_quantifier_product() {
    let alternatives = (1..=14)
        .map(|offset| format!("(or (< y (+ x {offset})) (< y (+ x {})))", offset + 1))
        .collect::<Vec<_>>()
        .join(" ");
    for (relation, expected) in [(">", ScriptAnswer::Sat), ("<=", ScriptAnswer::Unsat)] {
        let body = format!("(assert (forall ((x Real)) (exists ((y Real)) (and (> y x) ({relation} y x) {alternatives}))))");
        assert_eq!(answer("QF_LRA", &body), Some(expected));
    }
}

#[test]
fn disjunction_subsumption_preserves_strict_bounds_and_boolean_guards() {
    for (body, expected) in [
        ("(assert (forall ((x Real)) (or (< x 0) (<= x 0) (> x 0))))", ScriptAnswer::Sat),
        ("(assert (exists ((x Real)) (and (= x 0) (or (< x 0) (< x (- 1))))))", ScriptAnswer::Unsat),
        ("(declare-const a Bool)(declare-const b Bool)(assert a)(assert (not b))(assert (exists ((x Real)) (or (and a (< x 0)) (and b (<= x 0)))))", ScriptAnswer::Sat),
        ("(declare-const a Bool)(declare-const b Bool)(assert a)(assert (not b))(assert (exists ((x Real)) (and (= x 0) (or (and a (< x 0)) (and b (<= x 0))))))", ScriptAnswer::Unsat),
    ] {
        assert_eq!(answer("QF_LRA", body), Some(expected), "{body}");
    }
}

#[test]
fn unsupported_terms_and_zero_divisors_cannot_authorize_elimination() {
    for body in [
        "(assert (forall ((x Int)) (= (div x 0) 0)))",
        "(assert (exists ((x Int)) (= (* x x) 2)))",
        "(assert (forall ((x Int)) (= (mod 5 x) 0)))",
    ] {
        assert_eq!(answer("QF_NIA", body), None, "{body}");
    }
}

#[test]
fn original_assertions_reject_a_planted_invalid_model() {
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    let source = "(set-logic QF_NIA)(declare-const c Int)(assert (forall ((x Int)) (=> (= x (- 13)) (= (mod x (- 5)) c))))";
    let parsed =
        pipe::read_integer(&mut source.as_bytes(), &control, RealSyntaxLogic::QfNia).unwrap();
    let originals = parsed
        .forms()
        .iter()
        .map(|form| {
            source::read_elimination(
                form,
                parsed.environment(),
                &|id| Ok(format!("v{id}")),
                &control,
            )
            .unwrap()
        })
        .collect::<Vec<_>>();
    let mut elimination = Elimination {
        control: Rc::clone(&control),
        integer: true,
        divisions: true,
        fresh: 0,
        remaining: NODE_BUDGET,
        terms: BTreeMap::new(),
        quotients: HashMap::new(),
        auxiliary: Vec::new(),
        definitions: Vec::new(),
        division_recipes: HashMap::new(),
    };
    for (value, accepted) in [("2", true), ("3", false), ("(- 1)", false)] {
        let model = ScriptModel::from_constants(vec![("v0".into(), "Int", value.into())]);
        assert_eq!(
            check_model(&originals, &model, &mut elimination, Rc::clone(&control)),
            accepted
        );
    }
    let _guard = faults::Guard::new(faults::Fault::Missing);
    let model = ScriptModel::from_constants(vec![("v0".into(), "Int", "2".into())]);
    assert!(!check_model(
        &originals,
        &model,
        &mut elimination,
        Rc::clone(&control)
    ));
}

#[test]
fn elimination_preserves_let_aliases_and_literal_names() {
    assert_eq!(
        answer(
            "QF_NIA",
            "(declare-const |1| Int)(assert (= |1| 5))(assert (forall ((|1| Int)) (= |1| 1)))"
        ),
        Some(ScriptAnswer::Unsat)
    );
    assert_eq!(
        answer(
            "QF_LRA",
            "(assert (forall ((x Real)) (let ((z x)) (exists ((x Real)) (> x z)))))"
        ),
        Some(ScriptAnswer::Sat)
    );
}

#[test]
fn an_uncertified_ground_refutation_cannot_authorize_elimination() {
    ArithmeticScript::with_uncertified_refinement(|| {
        assert_eq!(
            answer(
                "QF_LRA",
                "(assert (exists ((x Real)) (and (> x 1) (< x 0))))"
            ),
            None
        );
    });
}

#[test]
fn a_local_work_stop_cannot_authorize_elimination() {
    let parent = CheckControl::new(&CheckLimits::default());
    let child = Rc::new(parent.within_work(1));
    assert!(check(
        "(set-logic QF_NIA)(assert (forall ((x Int)) (= (mod x 5) 0)))",
        "QF_NIA",
        child
    )
    .is_none());
    assert!(parent.poll().is_ok());
}

#[test]
fn independently_checked_projection_rejects_widened_and_narrowed_bounds() {
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    let mut elimination = Elimination {
        control,
        integer: true,
        divisions: true,
        fresh: 0,
        remaining: NODE_BUDGET,
        terms: BTreeMap::new(),
        quotients: HashMap::new(),
        auxiliary: Vec::new(),
        definitions: Vec::new(),
        division_recipes: HashMap::new(),
    };
    let x = elimination
        .atom(Expression::Variable("x".into(), Ty::Integer))
        .unwrap();
    let c = elimination
        .atom(Expression::Variable("c".into(), Ty::Integer))
        .unwrap();
    let mut upper = x.clone();
    upper.add(&c, &Rational::from(-1));
    let before = Clause {
        bounds: vec![
            Bound {
                value: x.scaled(&Rational::from(-1)),
                strict: false,
            },
            Bound {
                value: upper,
                strict: false,
            },
        ],
        ..Clause::default()
    };
    let mut correct = c.scaled(&Rational::from(-1));
    let after = Clause {
        bounds: vec![Bound {
            value: correct.clone(),
            strict: false,
        }],
        ..Clause::default()
    };
    assert!(elimination
        .verify_projection(&before, Some(&after), "x")
        .is_ok());
    assert!(elimination
        .verify_projection(&before, Some(&Clause::default()), "x")
        .is_err());
    correct.constant += 1;
    let narrowed = Clause {
        bounds: vec![Bound {
            value: correct,
            strict: false,
        }],
        ..Clause::default()
    };
    assert!(elimination
        .verify_projection(&before, Some(&narrowed), "x")
        .is_err());
    assert!(elimination
        .verify_projection(&before, Some(&before), "x")
        .is_err());
}

#[test]
fn large_distinct_arguments_obey_the_local_work_budget() {
    let parent = CheckControl::new(&CheckLimits::default());
    let control = Rc::new(parent.within_work(512));
    let source = format!(
        "(set-logic QF_NIA)(assert (forall ((x Int)) (distinct {})))",
        vec!["x"; 30_000].join(" ")
    );
    assert!(check(&source, "QF_NIA", control).is_none());
    assert!(parent.poll().is_ok());
    let control = Rc::new(parent.within_work(512));
    let mut elimination = Elimination {
        control,
        integer: true,
        divisions: true,
        fresh: 0,
        remaining: NODE_BUDGET,
        terms: BTreeMap::new(),
        quotients: HashMap::new(),
        auxiliary: Vec::new(),
        definitions: Vec::new(),
        division_recipes: HashMap::new(),
    };
    let expression = application(
        Op::Distinct,
        Ty::Boolean,
        vec![Expression::Variable("x".into(), Ty::Integer); 30_000],
    )
    .unwrap();
    assert!(elimination.dnf(&expression, true, 0).is_err());
    assert!(parent.poll().is_ok());
}

#[test]
fn constant_quotient_projection_keeps_a_symbolic_upper_bound() {
    let control = Rc::new(CheckControl::new(&CheckLimits::default()).within_work(NODE_BUDGET));
    let source = "(set-logic QF_NIA)(declare-const c Int)(assert (exists ((x Int)) (and (> x 218) (>= x 0) (<= (+ (div x 5) 449582) c))))";
    let parsed =
        pipe::read_integer(&mut source.as_bytes(), &control, RealSyntaxLogic::QfNia).unwrap();
    let original = source::read_elimination(
        &parsed.forms()[0],
        parsed.environment(),
        &|id| Ok(format!("v{id}")),
        &control,
    )
    .unwrap();
    let mut elimination = Elimination {
        control: Rc::clone(&control),
        integer: true,
        divisions: true,
        fresh: 0,
        remaining: NODE_BUDGET,
        terms: BTreeMap::new(),
        quotients: HashMap::new(),
        auxiliary: Vec::new(),
        definitions: Vec::new(),
        division_recipes: HashMap::new(),
    };
    elimination
        .eliminate(&original, &mut Vec::new(), 0)
        .unwrap();
}

#[test]
fn euclidean_definition_checker_rejects_changed_divisors_and_remainders() {
    for fault in [0, 1, 2] {
        let control = Rc::new(CheckControl::new(&CheckLimits::default()).within_work(NODE_BUDGET));
        let mut elimination = Elimination {
            control,
            integer: true,
            divisions: true,
            fresh: 0,
            remaining: NODE_BUDGET,
            terms: BTreeMap::new(),
            quotients: HashMap::new(),
            auxiliary: Vec::new(),
            definitions: Vec::new(),
            division_recipes: HashMap::new(),
        };
        let term = application(
            Op::Mod,
            Ty::Integer,
            vec![
                Expression::Variable("x".into(), Ty::Integer),
                number(Rational::from(-5), Ty::Integer).unwrap(),
            ],
        )
        .unwrap();
        let original = application(
            Op::Equal,
            Ty::Boolean,
            vec![
                term.clone(),
                number(Rational::from(2), Ty::Integer).unwrap(),
            ],
        )
        .unwrap();
        let mut clauses = elimination.dnf(&original, true, 0).unwrap();
        for clause in &mut clauses {
            clause.bounds.extend(elimination.definitions.clone());
        }
        let recipe = elimination.division_recipes.get_mut(&term).unwrap();
        if fault == 1 {
            recipe.divisor = Rational::from(5);
        }
        if fault == 2 {
            recipe.remainder = number(Rational::from(-1), Ty::Integer).unwrap();
        }
        assert_eq!(
            elimination.verify_expansion(&original, &clauses).is_ok(),
            fault == 0
        );
    }
}

#[test]
fn definition_materialization_obeys_the_aggregate_work_budget() {
    let parent = CheckControl::new(&CheckLimits::default());
    let control = Rc::new(parent.within_work(NODE_BUDGET));
    let mut elimination = Elimination {
        control,
        integer: true,
        divisions: true,
        fresh: 0,
        remaining: NODE_BUDGET,
        terms: BTreeMap::new(),
        quotients: HashMap::new(),
        auxiliary: Vec::new(),
        definitions: Vec::new(),
        division_recipes: HashMap::new(),
    };
    let count = NODE_BUDGET / super::super::super::INSTANCE_LIMIT + 1;
    elimination.definitions = vec![
        Bound {
            value: Linear::constant(Rational::from(0)),
            strict: false
        };
        count
    ];
    let mut clauses = vec![Clause::default(); super::super::super::INSTANCE_LIMIT];
    assert!(elimination.attach_definitions(&mut clauses).is_err());
    assert!(parent.poll().is_ok());
}

#[test]
fn dense_boolean_products_and_rendering_obey_storage_limits() {
    let parent = CheckControl::new(&CheckLimits::default());
    let mut elimination = Elimination {
        control: Rc::new(parent.within_work(4096)),
        integer: true,
        divisions: true,
        fresh: 0,
        remaining: 4096,
        terms: BTreeMap::new(),
        quotients: HashMap::new(),
        auxiliary: Vec::new(),
        definitions: Vec::new(),
        division_recipes: HashMap::new(),
    };
    let dense = Clause {
        bounds: vec![Bound {
            value: Linear {
                constant: Rational::new(),
                terms: (0..128)
                    .map(|id| (format!("a{id}"), Rational::from(1)))
                    .collect(),
            },
            strict: false,
        }],
        ..Clause::default()
    };
    assert!(elimination
        .join(vec![dense.clone()], vec![Clause::default(); 256])
        .is_err());
    elimination.remaining = 512;
    elimination.control = Rc::new(parent.within_work(512));
    for id in 0..128 {
        elimination.terms.insert(
            format!("a{id}"),
            Expression::Variable(format!("a{id}"), Ty::Integer),
        );
    }
    assert!(elimination.render(&vec![dense; 16]).is_err());
    assert!(parent.poll().is_ok());
}
