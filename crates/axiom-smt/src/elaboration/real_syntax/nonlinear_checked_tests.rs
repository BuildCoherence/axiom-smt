use super::*;
use crate::certify::real_relaxation::{
    refinement::{self as schemas, Claim, Schema},
    RealGraph,
};
use crate::query::CheckLimits;
use rug::Rational;

fn control() -> Rc<CheckControl> {
    Rc::new(CheckControl::new(&CheckLimits::default()))
}
fn capture(script: &str) -> Originals {
    tests::originals_of(
        &script.replace("QF_LRA", "QF_NRA"),
        RealSyntaxLogic::QfNra,
        &control(),
    )
}
fn view(original: &Originals) -> RealGraph<'_> {
    RealGraph {
        nodes: &original.nodes,
        roots: &original.roots,
        symbols: &original.symbols,
    }
}
fn product(original: &Originals) -> u32 {
    original
        .nodes
        .iter()
        .position(|node| node.kind == K::Mul)
        .unwrap() as u32
}
const ORIGINAL: &str =
    "(set-logic QF_NRA)(declare-const x Real)(declare-const y Real)(assert (= (* x y) 1.0))";
const RELAXED: &str = "(set-logic QF_LRA)(declare-const x Real)(declare-const y Real)(declare-const t Real)(assert (= t 1.0))";
const ZERO: &str = "(= (= t 0.0) (or (= x 0.0) (= y 0.0)))";
fn admit(original: &Originals, relaxed: &str, claims: &[Claim]) -> bool {
    let script = relaxed;
    let relaxed = capture(script);
    let accepted = schemas::check(
        &view(original),
        &view(&relaxed),
        claims,
        100_000,
        4096,
        &control(),
    )
    .is_ok();
    if !accepted {
        assert!(matches!(
            decide_checked_refinement(
                &mut script.as_bytes(),
                original,
                claims,
                control(),
                usize::MAX
            ),
            Err((Decision::Refused(_), None))
        ));
    }
    accepted
}
fn zero_claim(original: &Originals) -> Claim {
    Claim {
        node: product(original),
        schema: Schema::ProductZero,
    }
}
fn with_root(prefix: &str, root: &str) -> String {
    format!("{prefix}(assert {root})")
}

#[test]
fn checked_refinement_rejects_changed_original_prefix_and_schema_dispatch() {
    let original = capture(ORIGINAL);
    let claim = zero_claim(&original);
    assert!(admit(
        &original,
        &with_root(RELAXED, ZERO),
        std::slice::from_ref(&claim)
    ));
    assert!(!admit(
        &original,
        &with_root(&RELAXED.replace("t 1.0", "t 2.0"), ZERO),
        std::slice::from_ref(&claim)
    ));
    for source in ["(/ x y)", "(* x y x)"] {
        let original = capture(&ORIGINAL.replace("(* x y)", source));
        let id = original
            .nodes
            .iter()
            .position(|n| matches!(n.kind, K::Div | K::Mul))
            .unwrap() as u32;
        assert!(!admit(
            &original,
            &with_root(RELAXED, ZERO),
            &[Claim {
                node: id,
                schema: Schema::ProductZero
            }]
        ));
    }
    let mut wrong_sort = capture(ORIGINAL);
    let id = product(&wrong_sort);
    wrong_sort.nodes[id as usize].sort = RealSort::Int;
    assert!(!admit(
        &wrong_sort,
        &with_root(RELAXED, ZERO),
        &[Claim {
            node: id,
            schema: Schema::ProductZero
        }]
    ));
    for kind in [K::IntDiv, K::ToReal] {
        let mut changed = capture(ORIGINAL);
        changed.nodes[id as usize].kind = kind;
        assert!(!admit(
            &changed,
            &with_root(RELAXED, ZERO),
            &[Claim {
                node: id,
                schema: Schema::ProductZero
            }]
        ));
    }
}

#[test]
fn checked_refinement_shares_collision_maps_below_products_and_between_claims() {
    let original = capture(ORIGINAL);
    let claim = zero_claim(&original);
    for altered in [
        ZERO.replace("x 0.0", "t 0.0"),
        ZERO.replace("y 0.0", "x 0.0"),
    ] {
        assert!(!admit(
            &original,
            &with_root(RELAXED, &altered),
            std::slice::from_ref(&claim)
        ));
    }
    let original = capture("(set-logic QF_NRA)(declare-const x Real)(declare-const y Real)(declare-const z Real)(assert (= (* (* x y) z) 1.0))(assert (= (* x z) 2.0))");
    let products: Vec<_> = original
        .nodes
        .iter()
        .enumerate()
        .filter_map(|(id, n)| (n.kind == K::Mul).then_some(id as u32))
        .collect();
    let claims = [
        Claim {
            node: products[1],
            schema: Schema::ProductZero,
        },
        Claim {
            node: products[2],
            schema: Schema::ProductZero,
        },
    ];
    let prefix="(set-logic QF_LRA)(declare-const x Real)(declare-const y Real)(declare-const z Real)(declare-const a Real)(declare-const b Real)(declare-const c Real)(assert (= a 1.0))(assert (= b 2.0))";
    let lemmas="(assert (= (= a 0.0) (or (= c 0.0) (= z 0.0))))(assert (= (= b 0.0) (or (= x 0.0) (= z 0.0))))";
    assert!(admit(&original, &format!("{prefix}{lemmas}"), &claims));
    assert!(!admit(
        &original,
        &format!("{prefix}{}", lemmas.replace("(= b 0.0)", "(= c 0.0)")),
        &claims
    ));
}

#[test]
fn checked_refinement_requires_complete_ordered_root_census() {
    let original = capture(ORIGINAL);
    let claims = [
        zero_claim(&original),
        Claim {
            node: product(&original),
            schema: Schema::ProductSign {
                left_positive: true,
                right_positive: true,
            },
        },
    ];
    let sign = "(=> (and (> x 0.0) (> y 0.0)) (> t 0.0))";
    let valid = with_root(&with_root(RELAXED, ZERO), sign);
    assert!(admit(&original, &valid, &claims));
    for changed in [
        with_root(&valid, "false"),
        with_root(RELAXED, ZERO),
        with_root(&with_root(RELAXED, sign), ZERO),
        with_root(&valid, "(= x 0.0)"),
    ] {
        assert!(!admit(&original, &changed, &claims));
    }
}

#[test]
fn checked_refinement_checks_every_sign_guard_and_zero_disjunction() {
    let original = capture(ORIGINAL);
    let t = product(&original);
    for (left, right, sign) in [
        (true, true, ">"),
        (false, false, ">"),
        (true, false, "<"),
        (false, true, "<"),
    ] {
        let l = if left { ">" } else { "<" };
        let r = if right { ">" } else { "<" };
        let lemma = format!("(=> (and ({l} x 0.0) ({r} y 0.0)) ({sign} t 0.0))");
        let claims = [Claim {
            node: t,
            schema: Schema::ProductSign {
                left_positive: left,
                right_positive: right,
            },
        }];
        assert!(admit(&original, &with_root(RELAXED, &lemma), &claims));
        for altered in [
            lemma.replace("(and ", "(or "),
            lemma.replace("t 0.0", "t 1.0"),
            lemma.replace(&format!("({l} x"), "(>= x"),
        ] {
            assert!(!admit(&original, &with_root(RELAXED, &altered), &claims));
        }
    }
    assert!(!admit(
        &original,
        &with_root(RELAXED, &ZERO.replace("or", "and")),
        &[zero_claim(&original)]
    ));
}

#[test]
fn checked_refinement_checks_fractional_negative_planes_and_boundaries() {
    let original = capture(ORIGINAL);
    let t = product(&original);
    for lower in [true, false] {
        let a = Rational::from((-1, 2));
        let b = Rational::from((-3, 2));
        let claims = [Claim {
            node: t,
            schema: Schema::ProductPlane { lower, a, b },
        }];
        let (r, s) = if lower { (">=", "<=") } else { ("<=", ">=") };
        let lemma=format!("(=> (or (and (>= x (- (/ 1.0 2.0))) ({r} y (- (/ 3.0 2.0)))) (and (<= x (- (/ 1.0 2.0))) ({s} y (- (/ 3.0 2.0))))) ({r} t (- (+ (* (- (/ 3.0 2.0)) x) (* (- (/ 1.0 2.0)) y)) (/ 3.0 4.0))))");
        assert!(admit(&original, &with_root(RELAXED, &lemma), &claims));
        for altered in [
            lemma.replace("(/ 3.0 4.0)", "(- (/ 3.0 4.0))"),
            lemma.replace("=>", "="),
            lemma.replace("(>= x", "(> x"),
            lemma.replace("(<= x", "(< x"),
        ] {
            assert!(!admit(&original, &with_root(RELAXED, &altered), &claims));
        }
        let unguarded =
            format!("({r} t (- (+ (* (- (/ 3.0 2.0)) x) (* (- (/ 1.0 2.0)) y)) (/ 3.0 4.0)))");
        assert!(!admit(&original, &with_root(RELAXED, &unguarded), &claims));
        let reverse=format!("(=> {unguarded} (or (and (>= x (- (/ 1.0 2.0))) ({r} y (- (/ 3.0 2.0)))) (and (<= x (- (/ 1.0 2.0))) ({s} y (- (/ 3.0 2.0))))))");
        assert!(!admit(&original, &with_root(RELAXED, &reverse), &claims));
    }
}

#[test]
fn checked_refinement_refuses_sampled_square_and_unrelated_operand_aliases() {
    let original = capture(ORIGINAL);
    for root in [
        "(>= t 0.0)",
        "(and (>= t 0.0) (>= t (- (* 2.0 x) 1.0)))",
        "(= (= t 0.0) (or (= x 0.0) (= x 0.0)))",
    ] {
        assert!(!admit(
            &original,
            &with_root(RELAXED, root),
            &[zero_claim(&original)]
        ));
    }
}

#[test]
fn checked_refinement_fixed_divisor_requires_nonzero_guard_and_negative_quotient() {
    let original = capture(&ORIGINAL.replace("(* x y)", "(/ x y)"));
    let id = original
        .nodes
        .iter()
        .position(|n| n.kind == K::Div)
        .unwrap() as u32;
    let lemma = "(=> (= y (- 2.0)) (= t (/ x (- 2.0))))";
    let claims = [Claim {
        node: id,
        schema: Schema::FixedRealDivisor {
            divisor: Rational::from(-2),
        },
    }];
    assert!(admit(&original, &with_root(RELAXED, lemma), &claims));
    for altered in [
        lemma.replace("(/ x", "(* x"),
        "(= t (/ x (- 2.0)))".into(),
        lemma.replace("y (- 2.0)", "y 2.0"),
    ] {
        assert!(!admit(&original, &with_root(RELAXED, &altered), &claims));
    }
    assert!(!admit(
        &original,
        &with_root(RELAXED, lemma),
        &[Claim {
            node: id,
            schema: Schema::FixedRealDivisor {
                divisor: Rational::new()
            }
        }]
    ));
    let mut zero_graph = capture(&with_root(RELAXED, lemma));
    for node in &mut zero_graph.nodes {
        if node
            .constant
            .as_ref()
            .is_some_and(|v| (*v.numerator() == 2 || *v.numerator() == -2) && *v.denominator() == 1)
        {
            node.constant = Some(RealRational::from_parts(0.into(), 1.into()));
        }
    }
    let zero_claim = [Claim {
        node: id,
        schema: Schema::FixedRealDivisor {
            divisor: Rational::new(),
        },
    }];
    assert!(schemas::check(
        &view(&original),
        &view(&zero_graph),
        &zero_claim,
        100_000,
        4096,
        &control()
    )
    .is_err());
    let zero_script = with_root(RELAXED, "(=> (= y 0.0) (= t (/ x 0.0)))");
    assert!(matches!(
        decide_checked_refinement(
            &mut zero_script.as_bytes(),
            &original,
            &zero_claim,
            control(),
            usize::MAX
        ),
        Err((Decision::Refused(_), None))
    ));
}

#[test]
fn checked_refinement_independently_admits_the_actual_producer_claims() {
    let original = capture(ORIGINAL);
    let held = control();
    let limits = Limits::corpus();
    let mut meter = Meter {
        control: &held,
        used: 0,
        bound: limits.work,
        bits: limits.bits,
    };
    let abstraction = abstraction(&original, false, &mut meter, None).unwrap();
    let (decision, model) =
        decide_model(&mut abstraction.script.as_bytes(), held.clone(), usize::MAX);
    assert!(matches!(decision, Decision::CheckedSat));
    let abstract_model = model.unwrap();
    let lifted = candidate(&original, &abstract_model);
    let generated = refinement_lemmas(
        &original,
        &abstraction,
        &abstract_model,
        &lifted,
        limits.bits,
        false,
    );
    assert_eq!(generated.len(), 7);
    let (texts, claims): (Vec<_>, Vec<_>) = generated
        .into_iter()
        .map(|(text, claim)| (text, claim.unwrap()))
        .unzip();
    assert!(!matches!(
        check(ORIGINAL, RealSyntaxLogic::QfNra, control()).0,
        ScriptAnswer::Unsat
    ));
    assert!(admit(&original, &abstraction.with_lemmas(&texts), &claims));
}

#[test]
fn checked_refinement_model_violated_zero_planes_match_the_original_source() {
    for (extra_symbols, expect_cuts) in [
        (0, false),
        (search::SEARCH_SYMBOLS - 1, false),
        (search::SUBSTITUTION_SOURCE_SYMBOLS - 1, true),
    ] {
        for (target, left, right, expected_lower) in [
            ("1.0", "0.0", "2.0", Some(false)),
            ("1.0", "2.0", "0.0", Some(false)),
            ("(- 1.0)", "0.0", "2.0", Some(true)),
            ("(- 1.0)", "(- 2.0)", "0.0", Some(true)),
            ("1.0", "2.0", "2.0", None),
        ] {
            let mut script = ORIGINAL.replace("1.0", target);
            for id in 0..extra_symbols {
                script.push_str(&format!(
                    "(declare-const extra{id} Real)(assert (>= extra{id} 0.0))"
                ));
            }
            let original = capture(&script);
            assert_eq!(
                original.symbols.len() > search::SUBSTITUTION_SOURCE_SYMBOLS,
                expect_cuts
            );
            let expected_lower = if expect_cuts { expected_lower } else { None };
            let held = control();
            let limits = Limits::corpus();
            let abstraction = abstraction(
                &original,
                false,
                &mut Meter {
                    control: &held,
                    used: 0,
                    bound: limits.work,
                    bits: limits.bits,
                },
                None,
            )
            .unwrap();
            let id = product(&original);
            let args = &original.nodes[id as usize].args;
            let pinned = abstraction.with_lemmas(&[
                format!("(= {} {left})", abstraction.names[args[0] as usize]),
                format!("(= {} {right})", abstraction.names[args[1] as usize]),
            ]);
            let (decision, model) = decide_model(&mut pinned.as_bytes(), held.clone(), usize::MAX);
            assert!(matches!(decision, Decision::CheckedSat));
            let abstract_model = model.unwrap();
            let lifted = candidate(&original, &abstract_model);
            let generated = refinement_lemmas(
                &original,
                &abstraction,
                &abstract_model,
                &lifted,
                limits.bits,
                false,
            );
            let (texts, claims): (Vec<_>, Vec<_>) = generated
                .into_iter()
                .map(|(text, claim)| (text, claim.unwrap()))
                .unzip();
            let zeros: Vec<_> = claims
                .iter()
                .enumerate()
                .filter_map(|(index, claim)| {
                    matches!(&claim.schema, Schema::ProductPlane { a, b, .. } if *a == 0 && *b == 0)
                        .then_some(index)
                })
                .collect();
            assert_eq!(zeros.len(), usize::from(expected_lower.is_some()));
            let refined = abstraction.with_lemmas(&texts);
            assert!(admit(&original, &refined, &claims));
            if let Some(expected) = expected_lower {
                let mut corrupted = claims.clone();
                let Schema::ProductPlane { lower, .. } = &mut corrupted[zeros[0]].schema else {
                    unreachable!()
                };
                assert_eq!(*lower, expected);
                *lower = !*lower;
                assert!(!admit(&original, &refined, &corrupted));
            }
        }
    }
}

#[test]
fn checked_refinement_receipts_refuse_sibling_captures_roots_and_claims() {
    let original = capture(ORIGINAL);
    let relaxed = capture(&with_root(RELAXED, ZERO));
    let claims = [zero_claim(&original)];
    let receipt = schemas::check(
        &view(&original),
        &view(&relaxed),
        &claims,
        100_000,
        4096,
        &control(),
    )
    .unwrap();
    assert!(receipt.matches(&view(&original), &view(&relaxed), &claims));
    let sibling = capture(&with_root(RELAXED, ZERO));
    assert!(!receipt.matches(&view(&original), &view(&sibling), &claims));
    let sibling_original = capture(ORIGINAL);
    assert!(!receipt.matches(&view(&sibling_original), &view(&relaxed), &claims));
    let sibling_claims = claims.clone();
    assert!(!receipt.matches(&view(&original), &view(&relaxed), &sibling_claims));
    let roots = relaxed.roots.clone();
    let mut graph = view(&relaxed);
    graph.roots = &roots;
    assert!(!receipt.matches(&view(&original), &graph, &claims));
}

#[test]
fn checked_refinement_pairs_a_real_schema_with_a_checked_lemma_contradiction() {
    let original=capture("(set-logic QF_NRA)(declare-const x Real)(declare-const y Real)(assert (> x 0.0))(assert (> y 0.0))(assert (< (* x y) 0.0))");
    let claims = [Claim {
        node: product(&original),
        schema: Schema::ProductSign {
            left_positive: true,
            right_positive: true,
        },
    }];
    let prefix="(set-logic QF_LRA)(declare-const x Real)(declare-const y Real)(declare-const t Real)(assert (> x 0.0))(assert (> y 0.0))(assert (< t 0.0))";
    let script = with_root(prefix, "(=> (and (> x 0.0) (> y 0.0)) (> t 0.0))");
    assert!(decide_checked_refinement(
        &mut script.as_bytes(),
        &original,
        &claims,
        control(),
        usize::MAX
    )
    .is_ok());
    assert!(decide_checked_refinement(
        &mut script.as_bytes(),
        &original,
        &[],
        control(),
        usize::MAX
    )
    .is_err());
    assert!(
        decide_checked_refinement(&mut script.as_bytes(), &original, &claims, control(), 0)
            .is_err()
    );
    let sat = capture(ORIGINAL);
    let sat_script = with_root(RELAXED, ZERO);
    assert!(decide_checked_refinement(
        &mut sat_script.as_bytes(),
        &sat,
        &[zero_claim(&sat)],
        control(),
        usize::MAX
    )
    .is_err());
}

#[test]
fn checked_refinement_refuses_stronger_producer_formulas_on_satisfiable_originals() {
    let original = capture(ORIGINAL);
    for malformed in [
        "(>= t 0.0)",
        "false",
        "(= (= t 0.0) (and (= x 0.0) (= y 0.0)))",
        "(= t (* x x))",
    ] {
        assert!(!admit(
            &original,
            &with_root(RELAXED, malformed),
            &[zero_claim(&original)]
        ));
        let (answer, _) = check(ORIGINAL, RealSyntaxLogic::QfNra, control());
        assert!(!matches!(answer, ScriptAnswer::Unsat));
    }
    let sampled = "(set-logic QF_NRA)(declare-const x Real)(declare-const y Real)(assert (or (and (= x 0.0) (= y 0.0) (= (* x y) 1.0)) (and (= x 1.0) (= y (- 1.0)))))";
    assert!(!matches!(
        check(sampled, RealSyntaxLogic::QfNra, control()).0,
        ScriptAnswer::Unsat
    ));
}

#[test]
fn checked_refinement_expands_let_and_definition_arguments_independently() {
    let original = capture("(set-logic QF_NRA)(declare-const x Real)(declare-const y Real)(define-fun mul ((a Real)(b Real)) Real (* a b))(assert (= (mul x y) 2.0))(assert (= (let ((a y)) (mul x a)) 2.0))(assert (= (mul x x) 1.0))");
    let products: Vec<_> = original
        .nodes
        .iter()
        .enumerate()
        .filter_map(|(id, n)| (n.kind == K::Mul).then_some(id as u32))
        .collect();
    let prefix = "(set-logic QF_LRA)(declare-const x Real)(declare-const y Real)(declare-const t Real)(declare-const q Real)(assert (= t 2.0))(assert (= t 2.0))(assert (= q 1.0))";
    let claims = [
        Claim {
            node: products[0],
            schema: Schema::ProductZero,
        },
        Claim {
            node: products[2],
            schema: Schema::ProductZero,
        },
    ];
    let valid = with_root(
        &with_root(prefix, ZERO),
        "(= (= q 0.0) (or (= x 0.0) (= x 0.0)))",
    );
    assert!(admit(&original, &valid, &claims));
    assert!(!admit(
        &original,
        &valid.replace("(= q 0.0)", "(= t 0.0)"),
        &claims
    ));
}

#[test]
fn checked_refinement_bounds_and_stops_never_mint_a_schema_receipt() {
    let original = capture(ORIGINAL);
    let relaxed = capture(&with_root(RELAXED, ZERO));
    let claims = [zero_claim(&original)];
    assert!(schemas::check(
        &view(&original),
        &view(&relaxed),
        &claims,
        0,
        4096,
        &control()
    )
    .is_err());
    let cancellation = crate::query::CancellationToken::new();
    cancellation.cancel();
    let stopped = CheckControl::new(&CheckLimits {
        cancellation: Some(cancellation),
        ..CheckLimits::default()
    });
    assert!(schemas::check(
        &view(&original),
        &view(&relaxed),
        &claims,
        100_000,
        4096,
        &stopped
    )
    .is_err());
    let mut disconnected = capture(ORIGINAL);
    let id = disconnected.nodes.len() as u32;
    disconnected
        .nodes
        .push(disconnected.nodes[product(&original) as usize].clone());
    assert!(!admit(
        &disconnected,
        &with_root(RELAXED, ZERO),
        &[Claim {
            node: id,
            schema: Schema::ProductZero
        }]
    ));
}

#[test]
fn checked_refinement_pop_and_second_check_cannot_reuse_the_previous_receipt() {
    use super::super::script::ArithmeticScript;
    use crate::reader::{FormReader, ReadOutcome};
    fn commands(script: &mut ArithmeticScript, text: &str) {
        let mut reader = FormReader::new("scoped nonlinear script");
        reader.feed(text.as_bytes()).unwrap();
        reader.finish();
        while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
            script.command(form);
        }
    }
    let mut script = ArithmeticScript::new("QF_NRA").unwrap();
    commands(&mut script, "(declare-const x Real)(assert (= x 1.0))");
    script.push(1);
    commands(&mut script, "(assert (< (* x x) 0.0))");
    assert_eq!(script.check(control()), ScriptAnswer::Unsat);
    script.pop(1).unwrap();
    commands(&mut script, "(assert (= (* x x) 1.0))");
    assert_eq!(script.check(control()), ScriptAnswer::Sat);
    assert_eq!(script.check(control()), ScriptAnswer::Sat);
}
