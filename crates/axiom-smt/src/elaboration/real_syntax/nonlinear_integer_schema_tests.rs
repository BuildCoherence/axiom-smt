use super::*;
use crate::certify::real_relaxation::{
    refinement::{self as schemas, Claim, Schema},
    RealGraph, RelaxationRefusal,
};
use crate::query::{CancellationToken, CheckLimits};
use rug::Rational;

fn control() -> Rc<CheckControl> {
    Rc::new(CheckControl::new(&CheckLimits::default()))
}

fn capture(script: &str) -> Originals {
    tests::originals_of(
        &script.replace("QF_LIA", "QF_NIA"),
        RealSyntaxLogic::QfNia,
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

fn products(original: &Originals) -> Vec<u32> {
    original
        .nodes
        .iter()
        .enumerate()
        .filter_map(|(id, node)| (node.kind == K::Mul).then_some(id as u32))
        .collect()
}

fn admit(
    original: &Originals,
    refined: &Originals,
    claims: &[Claim],
) -> Result<(), RelaxationRefusal> {
    schemas::check(
        &view(original),
        &view(refined),
        claims,
        100_000,
        4096,
        &control(),
    )
    .map(|_| ())
}

fn root(prefix: &str, lemma: &str) -> String {
    format!("{prefix}(assert {lemma})")
}

pub(super) fn assert_integer_schema_refused(original: &str, refined: &str, claims: &[Claim]) {
    let originals = capture(original);
    assert!(
        admit(&originals, &capture(refined), claims).is_err(),
        "{refined}"
    );
    assert_integer_publication_refused(original, refined, &originals, claims);
}

fn assert_integer_publication_refused(
    original: &str,
    refined: &str,
    originals: &Originals,
    claims: &[Claim],
) {
    let held = control();
    let mut source = super::super::lowering::NonlinearSource::read(
        original,
        RealSyntaxLogic::QfNia,
        &originals.symbols,
        &held,
    )
    .unwrap();
    let row = int_lowering::run_nonlinear_refinement(
        &mut refined.as_bytes(),
        &mut source,
        originals,
        claims,
        held,
        Limits::corpus(),
    );
    assert!(!matches!(row.outcome, Outcome::Unsat), "{refined}");
}

fn assert_false_lemma_refused(original: &str, refined: &str, claims: &[Claim]) {
    let held = control();
    let token = Rc::new(());
    let (row, receipt, support) = int_lowering::run_refinement_full(
        &mut refined.as_bytes(),
        RealSyntaxLogic::QfLia,
        held.clone(),
        token.clone(),
    );
    assert_eq!(row.outcome, Outcome::Unsat, "{refined}");
    assert!(receipt.unwrap().verifies(&token, &held));
    assert!(support.is_some());
    assert_integer_schema_refused(original, refined, claims);
}

const DECLARATIONS: &str = "(set-logic QF_NIA)(declare-const a Int)(declare-const b Int)(declare-const c Int)(declare-const d Int)";
const ORIGINAL: &str =
    "(set-logic QF_NIA)(declare-const x Int)(declare-const y Int)(assert (= (* x y) 1))";
const PREFIX: &str = "(set-logic QF_LIA)(declare-const x Int)(declare-const y Int)(declare-const t Int)(assert (= t 1))";
const ZERO: &str = "(= (= t 0) (or (= x 0) (= y 0)))";

fn order_claim(original: &Originals, shared_left: u8, shared_right: u8, positive: bool) -> Claim {
    let products = products(original);
    Claim {
        node: products[0],
        schema: Schema::ProductOrder {
            other: products[1],
            shared_left,
            shared_right,
            positive,
        },
    }
}

fn pair(left: &str, right: &str, constraints: &str) -> (String, String) {
    pair_values(left, right, constraints, "0", "0")
}

fn pair_values(
    left: &str,
    right: &str,
    constraints: &str,
    left_value: &str,
    right_value: &str,
) -> (String, String) {
    let original = format!("{DECLARATIONS}{constraints}(assert (= {left} {left_value}))(assert (= {right} {right_value}))");
    let refined = original
        .replace("QF_NIA", "QF_LIA")
        .replacen(
            "(declare-const a Int)",
            "(declare-const t Int)(declare-const u Int)(declare-const a Int)",
            1,
        )
        .replace(left, "t")
        .replace(right, "u");
    (original, refined)
}

fn pair_claim(original: &Originals, left: &str, right: &str, positive: bool) -> Claim {
    let shared_left = u8::from(left.ends_with(" a)"));
    let shared_right = u8::from(right.ends_with(" a)"));
    order_claim(original, shared_left, shared_right, positive)
}

#[test]
fn integer_schema_accepts_every_order_position_and_strict_sign() {
    for left in ["(* a b)", "(* b a)"] {
        for right in ["(* a c)", "(* c a)"] {
            let (original, prefix) = pair(left, right, "");
            let original = capture(&original);
            for positive in [true, false] {
                let sign = if positive { ">" } else { "<" };
                let relation = if positive { "<=" } else { ">=" };
                let lemma = format!("(=> ({sign} a 0) (= (<= b c) ({relation} t u)))");
                let claim = pair_claim(&original, left, right, positive);
                assert!(admit(&original, &capture(&root(&prefix, &lemma)), &[claim]).is_ok());
            }
        }
    }
}

#[test]
fn product_identity_requires_the_same_integer_variables_in_either_order() {
    let (text, prefix) = pair("(* a b)", "(* b a)", "");
    let original = capture(&text);
    let ids = products(&original);
    let claim = Claim {
        node: ids[0],
        schema: Schema::SameProduct { other: ids[1] },
    };
    let refined = capture(&root(&prefix, "(= t u)"));
    assert!(admit(&original, &refined, std::slice::from_ref(&claim)).is_ok());
    for wrong in ["(* b b)", "(* c a)", "(* b (- a))", "(+ b a)"] {
        let (original, prefix) = pair("(* a b)", wrong, "");
        assert_integer_schema_refused(
            &original,
            &root(&prefix, "(= t u)"),
            std::slice::from_ref(&claim),
        );
    }
    assert!(admit(&original, &capture(&root(&prefix, "(= t 0)")), &[claim]).is_err());
}

#[test]
fn product_combination_binds_both_factors_coefficients_and_weak_signs() {
    let (text, prefix) = pair("(* b a)", "(* a c)", "");
    let original = capture(&text);
    let ids = products(&original);
    let claim = Claim {
        node: ids[0],
        schema: Schema::ProductCombination {
            other: ids[1],
            shared_left: 1,
            shared_right: 0,
            scale: -3,
            offset: 1,
        },
    };
    let lemma = "(=> (>= a 0) (and
        (=> (>= (+ b (* (- 3) c) 1) 0) (>= (+ t (* (- 3) u) (* 1 a)) 0))
        (=> (<= (+ b (* (- 3) c) 1) 0) (<= (+ t (* (- 3) u) (* 1 a)) 0))))";
    let accepts = |s: &str| {
        admit(
            &original,
            &capture(&root(&prefix, s)),
            std::slice::from_ref(&claim),
        )
        .is_ok()
    };
    assert!(accepts(lemma));
    for (from, to) in [
        ("(>= a", "(<= a"),
        ("(* 1 a)", "(* 1 b)"),
        ("(- 3) u", "(- 2) u"),
        ("(- 3) c", "(- 3) d"),
        ("(<= (+ t", "(< (+ t"),
        ("c) 1", "c) 0"),
    ] {
        assert!(!accepts(&lemma.replacen(from, to, 1)));
    }
}

#[test]
fn integer_schema_accepts_zero_and_all_sign_rows_and_refuses_strengthening() {
    let original = capture(ORIGINAL);
    let product = products(&original)[0];
    let claim = Claim {
        node: product,
        schema: Schema::ProductZero,
    };
    assert!(admit(
        &original,
        &capture(&root(PREFIX, ZERO)),
        std::slice::from_ref(&claim)
    )
    .is_ok());
    assert_integer_schema_refused(
        ORIGINAL,
        &root(PREFIX, &ZERO.replace("or", "and")),
        &[claim],
    );
    for (left, right, result) in [
        (true, true, ">"),
        (false, false, ">"),
        (true, false, "<"),
        (false, true, "<"),
    ] {
        let l = if left { ">" } else { "<" };
        let r = if right { ">" } else { "<" };
        let lemma = format!("(=> (and ({l} x 0) ({r} y 0)) ({result} t 0))");
        let claim = Claim {
            node: product,
            schema: Schema::ProductSign {
                left_positive: left,
                right_positive: right,
            },
        };
        assert!(admit(
            &original,
            &capture(&root(PREFIX, &lemma)),
            std::slice::from_ref(&claim)
        )
        .is_ok());
        for changed in [
            lemma.replace(
                &format!("({result} t 0)"),
                &format!("({} t 0)", if result == ">" { "<" } else { ">" }),
            ),
            lemma.replace("(and", "(or"),
            lemma.replace("t 0", "t 1"),
        ] {
            assert_integer_schema_refused(
                ORIGINAL,
                &root(PREFIX, &changed),
                std::slice::from_ref(&claim),
            );
        }
    }
}

#[test]
fn integer_schema_refuses_false_sign_zero_and_real_tightening_on_satisfiable_inputs() {
    let original = "(set-logic QF_NIA)(declare-const x Int)(declare-const y Int)(assert (= x 1))(assert (= y (- 1)))(assert (< (* x y) 0))";
    let prefix = "(set-logic QF_LIA)(declare-const x Int)(declare-const y Int)(declare-const t Int)(assert (= x 1))(assert (= y (- 1)))(assert (< t 0))";
    let claim = Claim {
        node: products(&capture(original))[0],
        schema: Schema::ProductSign {
            left_positive: true,
            right_positive: false,
        },
    };
    assert_false_lemma_refused(
        original,
        &root(prefix, "(=> (and (> x 0) (< y 0)) (> t 0))"),
        &[claim],
    );
    let original = "(set-logic QF_NIA)(declare-const x Int)(declare-const y Int)(assert (= x 0))(assert (= y 1))(assert (= (* x y) 0))";
    let prefix = "(set-logic QF_LIA)(declare-const x Int)(declare-const y Int)(declare-const t Int)(assert (= x 0))(assert (= y 1))(assert (= t 0))";
    let claim = Claim {
        node: products(&capture(original))[0],
        schema: Schema::ProductZero,
    };
    assert_false_lemma_refused(
        original,
        &root(prefix, "(= (= t 0) (and (= x 0) (= y 0)))"),
        &[claim],
    );

    let real = "(set-logic QF_NRA)(declare-const x Real)(declare-const y Real)(assert (> x 0))(assert (< x 1))(assert (= (* x y) 0))";
    let original = tests::originals_of(real, RealSyntaxLogic::QfNra, &control());
    let refined_script = "(set-logic QF_NRA)(declare-const x Real)(declare-const y Real)(declare-const t Real)(assert (> x 0))(assert (< x 1))(assert (= t 0))(assert (=> (> x 0) (>= x 1)))";
    let refined = tests::originals_of(refined_script, RealSyntaxLogic::QfNra, &control());
    let claims = [Claim {
        node: products(&original)[0],
        schema: Schema::ProductZero,
    }];
    assert!(admit(&original, &refined, &claims).is_err());
    let held = control();
    let mut source = super::super::lowering::NonlinearSource::read(
        real,
        RealSyntaxLogic::QfNra,
        &original.symbols,
        &held,
    )
    .unwrap();
    let row = int_lowering::run_nonlinear_refinement(
        &mut refined_script.as_bytes(),
        &mut source,
        &original,
        &claims,
        held,
        Limits::corpus(),
    );
    assert!(!matches!(row.outcome, Outcome::Unsat));
}

#[test]
fn integer_schema_keeps_original_polynomial_and_boolean_operations() {
    let original = "(set-logic QF_NIA)(declare-const x Int)(declare-const y Int)(declare-const b Bool)(assert (= (* x y) 0))(assert (and (or b (not b)) (xor b (not b)) (=> b (= (+ x 1) (- 2 y))) (distinct x y) (<= (- x) (ite b x y))))";
    let prefix = original
        .replace("QF_NIA", "QF_LIA")
        .replacen(
            "(declare-const x Int)",
            "(declare-const t Int)(declare-const x Int)",
            1,
        )
        .replace("(* x y)", "t");
    let original = capture(original);
    let claims = [Claim {
        node: products(&original)[0],
        schema: Schema::ProductZero,
    }];
    assert!(admit(&original, &capture(&root(&prefix, ZERO)), &claims).is_ok());
}

#[test]
fn integer_schema_rejects_wrong_order_guards_direction_and_operands() {
    for (left, right, positive, constraints, left_value, right_value, lemma) in [
        (
            "(* a b)",
            "(* a c)",
            true,
            "(assert (= a 0))(assert (= b 2))(assert (= c 1))",
            "0",
            "0",
            "(=> (>= a 0) (= (<= b c) (<= t u)))",
        ),
        (
            "(* a b)",
            "(* a c)",
            true,
            "(assert (= a (- 1)))(assert (= b 1))(assert (= c 2))",
            "(- 1)",
            "(- 2)",
            "(=> (> b 0) (= (<= b c) (<= t u)))",
        ),
        (
            "(* a b)",
            "(* a c)",
            false,
            "(assert (= a (- 1)))(assert (= b 0))(assert (= c 1))",
            "0",
            "(- 1)",
            "(=> (< a 0) (= (<= b c) (<= t u)))",
        ),
        (
            "(* b a)",
            "(* c a)",
            true,
            "(assert (= a 1))(assert (= b 0))(assert (= c 1))",
            "0",
            "1",
            "(=> (> a 0) (= (<= c b) (<= t u)))",
        ),
        (
            "(* a b)",
            "(* d c)",
            true,
            "(assert (= a 1))(assert (= d 2))(assert (= b 2))(assert (= c 1))",
            "2",
            "2",
            "(=> (> a 0) (= (<= b c) (<= t u)))",
        ),
        (
            "(* a b d)",
            "(* a c)",
            true,
            "(assert (= a 1))(assert (= b 1))(assert (= d 5))(assert (= c 2))",
            "5",
            "2",
            "(=> (> a 0) (= (<= b c) (<= t u)))",
        ),
        (
            "(* a b)",
            "(* a c d)",
            true,
            "(assert (= a 1))(assert (= b 2))(assert (= c 1))(assert (= d 5))",
            "2",
            "5",
            "(=> (> a 0) (= (<= b c) (<= t u)))",
        ),
    ] {
        let (original, prefix) = pair_values(left, right, constraints, left_value, right_value);
        let claim = pair_claim(&capture(&original), left, right, positive);
        assert_false_lemma_refused(&original, &root(&prefix, lemma), &[claim]);
    }
    let original = "(set-logic QF_NIA)(declare-const a Int)(declare-const b Int)(declare-const c Int)(assert (= a 1))(assert (= b 2))(assert (= c 1))(assert (= (* a b) 2))(assert (= (+ a c) 2))";
    let prefix = "(set-logic QF_LIA)(declare-const a Int)(declare-const b Int)(declare-const c Int)(declare-const t Int)(assert (= a 1))(assert (= b 2))(assert (= c 1))(assert (= t 2))(assert (= (+ a c) 2))";
    let captured = capture(original);
    let claim = Claim {
        node: products(&captured)[0],
        schema: Schema::ProductOrder {
            other: captured
                .nodes
                .iter()
                .position(|node| node.kind == K::Add)
                .unwrap() as u32,
            shared_left: 0,
            shared_right: 0,
            positive: true,
        },
    };
    assert_false_lemma_refused(
        original,
        &root(prefix, "(=> (> a 0) (= (<= b c) (<= t (+ a c))))"),
        &[claim],
    );
}

#[test]
fn integer_schema_rejects_order_without_an_original_variable_shared_factor() {
    let (script, prefix) = pair("(* (+ a 1) b)", "(* (+ a 1) c)", "");
    let claim = order_claim(&capture(&script), 0, 0, true);
    let lemma = "(=> (> (+ a 1) 0) (= (<= b c) (<= t u)))";
    assert_integer_schema_refused(&script, &root(&prefix, lemma), &[claim]);

    let original = "(set-logic QF_NIA)(declare-const a Int)(declare-const b Int)(declare-const c Int)(define-fun f () Int (+ a 1))(assert (= (* f b) 2))(assert (= (* f c) 3))";
    let prefix = "(set-logic QF_LIA)(declare-const a Int)(declare-const b Int)(declare-const c Int)(declare-const t Int)(declare-const u Int)(define-fun f () Int (+ a 1))(assert (= t 2))(assert (= u 3))";
    let claim = order_claim(&capture(original), 0, 0, true);
    assert_integer_schema_refused(
        original,
        &root(prefix, "(=> (> f 0) (= (<= b c) (<= t u)))"),
        &[claim],
    );
}

#[test]
fn integer_schema_shares_fresh_maps_between_prefix_and_both_order_products() {
    let (original, prefix) = pair_values(
        "(* a b)",
        "(* a c)",
        "(assert (= a 1))(assert (= b 2))(assert (= c 1))",
        "2",
        "1",
    );
    let claim = order_claim(&capture(&original), 0, 0, true);
    let valid = root(&prefix, "(=> (> a 0) (= (<= b c) (<= t u)))");
    let aliased = valid
        .replace("(= u 1)", "(= t 1)")
        .replace("(<= t u)", "(<= t t)");
    assert!(matches!(
        admit(
            &capture(&original),
            &capture(&aliased),
            std::slice::from_ref(&claim)
        ),
        Err(RelaxationRefusal::SharedFresh { .. })
    ));
    assert_false_lemma_refused(&original, &aliased, &[claim]);
}

#[test]
fn integer_schema_rejects_unreachable_invalid_and_identical_order_products() {
    let (script, prefix) = pair("(* a b)", "(* a c)", "");
    let original = capture(&script);
    let claim = order_claim(&original, 0, 0, true);
    let refined = capture(&root(&prefix, "(=> (> a 0) (= (<= b c) (<= t u)))"));
    let refined_text = root(&prefix, "(=> (> a 0) (= (<= b c) (<= t u)))");
    for schema in [
        Schema::ProductOrder {
            other: claim.node,
            shared_left: 0,
            shared_right: 0,
            positive: true,
        },
        Schema::ProductOrder {
            other: u32::MAX,
            shared_left: 0,
            shared_right: 0,
            positive: true,
        },
        Schema::ProductOrder {
            other: products(&original)[1],
            shared_left: 2,
            shared_right: 0,
            positive: true,
        },
        Schema::ProductOrder {
            other: products(&original)[1],
            shared_left: 0,
            shared_right: 2,
            positive: true,
        },
    ] {
        assert_integer_schema_refused(
            &script,
            &refined_text,
            &[Claim {
                node: claim.node,
                schema,
            }],
        );
    }
    assert_integer_schema_refused(
        &script,
        &refined_text,
        &[Claim {
            node: u32::MAX,
            schema: claim.schema.clone(),
        }],
    );
    for change_p in [true, false] {
        let mut disconnected = capture(&script);
        let id = disconnected.nodes.len() as u32;
        disconnected
            .nodes
            .push(disconnected.nodes[claim.node as usize].clone());
        let claim = Claim {
            node: if change_p { id } else { claim.node },
            schema: Schema::ProductOrder {
                other: if change_p { products(&original)[1] } else { id },
                shared_left: 0,
                shared_right: 0,
                positive: true,
            },
        };
        assert!(matches!(
            admit(&disconnected, &refined, std::slice::from_ref(&claim)),
            Err(RelaxationRefusal::Index)
        ));
        assert_integer_publication_refused(
            &script,
            &root(&refined_text, "false"),
            &disconnected,
            &[claim],
        );
    }
}

#[test]
fn integer_schema_enforces_the_polynomial_operator_allowlist_and_sorts() {
    let (script, prefix) = pair("(* a b)", "(* a c)", "");
    let original = capture(&script);
    let claim = order_claim(&original, 0, 0, true);
    let refined = capture(&root(&prefix, "(=> (> a 0) (= (<= b c) (<= t u)))"));
    for kind in [
        K::Div,
        K::IntDiv,
        K::IntMod,
        K::IntAbs,
        K::ToReal,
        K::ToInt,
        K::IsInt,
    ] {
        let mut changed = capture(&script);
        changed.nodes[products(&original)[1] as usize].kind = kind;
        assert!(admit(&changed, &refined, std::slice::from_ref(&claim)).is_err());
        assert_integer_publication_refused(
            &script,
            &root(
                &root(&prefix, "(=> (> a 0) (= (<= b c) (<= t u)))"),
                "false",
            ),
            &changed,
            std::slice::from_ref(&claim),
        );
    }
    for id in [
        claim.node,
        products(&original)[1],
        original.nodes[claim.node as usize].args[0],
        original.nodes[claim.node as usize].args[1],
    ] {
        let mut changed = capture(&script);
        changed.nodes[id as usize].sort = RealSort::Real;
        assert!(admit(&changed, &refined, std::slice::from_ref(&claim)).is_err());
    }
    let mut changed = capture(&script);
    let shared = changed.nodes[claim.node as usize].args[0] as usize;
    changed.nodes[shared].kind = K::Variable(u32::MAX);
    assert!(admit(&changed, &refined, &[claim]).is_err());
}

#[test]
fn integer_schema_accepts_integral_negative_planes_and_checks_every_coefficient() {
    let original = capture(ORIGINAL);
    for lower in [true, false] {
        let (r, s) = if lower { (">=", "<=") } else { ("<=", ">=") };
        let lemma = format!("(=> (or (and (>= x (- 2)) ({r} y (- 3))) (and (<= x (- 2)) ({s} y (- 3)))) ({r} t (- (+ (* (- 3) x) (* (- 2) y)) 6)))");
        let claim = Claim {
            node: products(&original)[0],
            schema: Schema::ProductPlane {
                lower,
                a: Rational::from(-2),
                b: Rational::from(-3),
            },
        };
        assert!(admit(
            &original,
            &capture(&root(PREFIX, &lemma)),
            std::slice::from_ref(&claim)
        )
        .is_ok());
        for changed in [
            lemma.replace(")) 6)", ")) 7)"),
            lemma.replace("(* (- 3) x)", "(* (- 2) x)"),
            lemma.replace("(>= x", "(> x"),
            lemma.replace("(<= x", "(< x"),
            lemma.replace("=>", "="),
        ] {
            assert_integer_schema_refused(
                ORIGINAL,
                &root(PREFIX, &changed),
                std::slice::from_ref(&claim),
            );
        }
        let fractional = Claim {
            node: claim.node,
            schema: Schema::ProductPlane {
                lower,
                a: Rational::from((-1, 2)),
                b: Rational::from(-3),
            },
        };
        assert!(admit(&original, &capture(&root(PREFIX, &lemma)), &[fractional]).is_err());
        assert!(schemas::check(
            &view(&original),
            &view(&capture(&root(PREFIX, &lemma))),
            &[claim],
            100_000,
            1,
            &control()
        )
        .is_err());
    }
}

#[test]
fn integer_schema_refuses_nonliteral_fractional_and_wrong_sort_coefficients() {
    let original = capture(ORIGINAL);
    let claim = Claim {
        node: products(&original)[0],
        schema: Schema::ProductZero,
    };
    for changed in [
        ZERO.replace("t 0", "t (+ 0 0)"),
        ZERO.replace("t 0", "t (- 0)"),
    ] {
        assert_integer_schema_refused(
            ORIGINAL,
            &root(PREFIX, &changed),
            std::slice::from_ref(&claim),
        );
    }
    let valid = root(PREFIX, ZERO);
    let refined = capture(&valid);
    for fractional in [false, true] {
        let mut changed = capture(&valid);
        for node in &mut changed.nodes {
            if node.kind == K::IntNumeral
                && node
                    .constant
                    .as_ref()
                    .is_some_and(|value| *value.numerator() == 0)
            {
                if fractional {
                    node.constant = Some(RealRational::from_parts(0.into(), 2.into()));
                } else {
                    node.sort = RealSort::Real;
                }
            }
        }
        assert!(admit(&original, &changed, std::slice::from_ref(&claim)).is_err());
    }
    let mut changed = capture(ORIGINAL);
    for node in &mut changed.nodes {
        if node.kind == K::IntNumeral {
            node.constant = Some(RealRational::from_parts(1.into(), 2.into()));
        }
    }
    assert!(admit(&changed, &refined, &[claim]).is_err());
}

#[test]
fn integer_schema_never_admits_fixed_real_division_or_real_order() {
    let original = capture(ORIGINAL);
    let claim = Claim {
        node: products(&original)[0],
        schema: Schema::FixedRealDivisor {
            divisor: Rational::from(2),
        },
    };
    assert_integer_schema_refused(
        ORIGINAL,
        &root(PREFIX, "(=> (= y 2) (= t (* 2 x)))"),
        &[claim],
    );
    let (script, prefix) = pair("(* a b)", "(* a c)", "");
    let original = tests::originals_of(
        &script.replace("QF_NIA", "QF_NRA").replace(" Int", " Real"),
        RealSyntaxLogic::QfNra,
        &control(),
    );
    let refined = tests::originals_of(
        &root(&prefix, "(=> (> a 0) (= (<= b c) (<= t u)))")
            .replace("QF_LIA", "QF_NRA")
            .replace(" Int", " Real"),
        RealSyntaxLogic::QfNra,
        &control(),
    );
    assert!(admit(&original, &refined, &[order_claim(&original, 0, 0, true)]).is_err());
}

#[test]
fn integer_schema_requires_the_complete_ordered_root_census() {
    let original = capture(ORIGINAL);
    let claims = [
        Claim {
            node: products(&original)[0],
            schema: Schema::ProductZero,
        },
        Claim {
            node: products(&original)[0],
            schema: Schema::ProductSign {
                left_positive: true,
                right_positive: true,
            },
        },
    ];
    let sign = "(=> (and (> x 0) (> y 0)) (> t 0))";
    let valid = root(&root(PREFIX, ZERO), sign);
    assert!(admit(&original, &capture(&valid), &claims).is_ok());
    for changed in [
        root(&valid, "false"),
        root(PREFIX, ZERO),
        root(&root(PREFIX, sign), ZERO),
    ] {
        assert_integer_schema_refused(ORIGINAL, &changed, &claims);
    }
}

#[test]
fn integer_schema_receipts_bind_captures_claims_and_live_controls() {
    let original = capture(ORIGINAL);
    let refined = capture(&root(PREFIX, ZERO));
    let claims = [Claim {
        node: products(&original)[0],
        schema: Schema::ProductZero,
    }];
    let receipt = schemas::check(
        &view(&original),
        &view(&refined),
        &claims,
        100_000,
        4096,
        &control(),
    )
    .unwrap();
    assert!(receipt.matches(&view(&original), &view(&refined), &claims));
    assert!(!receipt.matches(&view(&capture(ORIGINAL)), &view(&refined), &claims));
    assert!(!receipt.matches(
        &view(&original),
        &view(&capture(&root(PREFIX, ZERO))),
        &claims
    ));
    assert!(!receipt.matches(&view(&original), &view(&refined), &claims.clone()));
    assert!(schemas::check(
        &view(&original),
        &view(&refined),
        &claims,
        0,
        4096,
        &control()
    )
    .is_err());
    let cancellation = CancellationToken::new();
    cancellation.cancel();
    let stopped = CheckControl::new(&CheckLimits {
        cancellation: Some(cancellation),
        ..CheckLimits::default()
    });
    assert!(matches!(
        schemas::check(
            &view(&original),
            &view(&refined),
            &claims,
            100_000,
            4096,
            &stopped
        ),
        Err(RelaxationRefusal::Stopped(_))
    ));
}
