use super::*;
use crate::certify::real_relaxation::{refinement as schemas, RealGraph};
use crate::query::CheckLimits;

fn control() -> Rc<CheckControl> {
    Rc::new(CheckControl::new(&CheckLimits::default()))
}

fn source(body: &str) -> String {
    format!("(set-logic QF_NRA)(declare-const x Real)(declare-const y Real){body}(check-sat)")
}

fn capture(script: &str, control: &CheckControl) -> Originals {
    tests::originals_of(script, RealSyntaxLogic::QfNra, control)
}

fn graph(original: &Originals) -> RealGraph<'_> {
    RealGraph {
        nodes: &original.nodes,
        roots: &original.roots,
        symbols: &original.symbols,
    }
}

fn abstracted(originals: &Originals, control: &CheckControl) -> Abstraction {
    let limits = Limits::corpus();
    abstraction(
        originals,
        false,
        &mut Meter {
            control,
            used: 0,
            bound: limits.work,
            bits: limits.bits,
        },
        None,
    )
    .unwrap()
}

fn eager_refutes(body: &str) -> bool {
    let held = control();
    let original = capture(&source(body), &held);
    eager_refutation(
        &original,
        &abstracted(&original, &held),
        &Limits::corpus(),
        &held,
    )
}

#[test]
fn eager_product_claims_are_admitted_against_the_original_source() {
    let held = control();
    for body in [
        "(assert (= (* x y) 1.0))",
        "(assert (= (* x x) 1.0))",
        "(assert (= (* x y) 1.0))(assert (> (* x y) 0.0))",
        "(assert (= (* (* x y) y) 1.0))",
    ] {
        let original = capture(&source(body), &held);
        let abstraction = abstracted(&original, &held);
        let generated = refinement::eager_products(
            &original.nodes,
            &abstraction.names,
            &abstraction.fresh,
            &held,
        )
        .unwrap();
        assert!(!generated.is_empty());
        let (texts, claims): (Vec<_>, Vec<_>) = generated.into_iter().unzip();
        let relaxed = capture(
            &abstraction.with_lemmas(&texts).replace("QF_LRA", "QF_NRA"),
            &held,
        );
        assert!(schemas::check(
            &graph(&original),
            &graph(&relaxed),
            &claims,
            100_000,
            4096,
            &held,
        )
        .is_ok());
    }
}

#[test]
fn eager_zero_and_sign_facts_refute_linear_relaxations() {
    let mut bodies = vec![
        "(assert (= x 0.0))(assert (distinct (* x y) 0.0))".to_string(),
        "(assert (= (* x y) 0.0))(assert (distinct x 0.0))(assert (distinct y 0.0))".to_string(),
    ];
    for (left, right, wrong) in [
        (">", ">", "<="),
        ("<", "<", "<="),
        (">", "<", ">="),
        ("<", ">", ">="),
    ] {
        bodies.push(format!(
            "(assert ({left} x 0.0))(assert ({right} y 0.0))(assert ({wrong} (* x y) 0.0))"
        ));
    }
    for body in bodies {
        assert!(eager_refutes(&body), "{body}");
        assert_eq!(
            check(&source(&body), RealSyntaxLogic::QfNra, control()).0,
            ScriptAnswer::Unsat,
            "{body}"
        );
    }
}

#[test]
fn eager_closed_planes_refute_both_neutral_factor_orientations() {
    for (fixed, free) in [("x", "y"), ("y", "x")] {
        for (anchor, value) in [
            ("1.0", free.to_string()),
            ("(- 1.0)", format!("(- {free})")),
        ] {
            let body = format!("(assert (= {fixed} {anchor}))(assert (distinct (* x y) {value}))");
            assert!(eager_refutes(&body), "{body}");
            assert_eq!(
                check(&source(&body), RealSyntaxLogic::QfNra, control()).0,
                ScriptAnswer::Unsat,
                "{body}"
            );
        }
    }
}

#[test]
fn eager_guards_preserve_models_away_from_neutral_factors_and_at_zero() {
    for (x, y, product) in [
        ("2.0", "3.0", "6.0"),
        ("(- 2.0)", "3.0", "(- 6.0)"),
        ("1.0", "0.0", "0.0"),
        ("0.0", "(- 1.0)", "0.0"),
    ] {
        let body = format!("(assert (= x {x}))(assert (= y {y}))(assert (= (* x y) {product}))");
        assert!(!eager_refutes(&body), "{body}");
        assert_eq!(
            check(&source(&body), RealSyntaxLogic::QfNra, control()).0,
            ScriptAnswer::Sat,
            "{body}"
        );
    }
}

#[test]
fn eager_linear_model_passes_original_validation_before_publication() {
    let held = control();
    let script = source("(assert (= x 2.0))(assert (= y 3.0))(assert (= (* x y) 6.0))");
    let original = capture(&script, &held);
    let abstraction = abstracted(&original, &held);
    let EagerOutcome::Model(abstract_model) =
        eager_check(&original, &abstraction, &Limits::corpus(), &held)
    else {
        panic!("checked linear model");
    };
    let model = lifted_candidate(
        &original,
        &abstraction,
        &abstract_model,
        Limits::corpus().bits,
    );
    let roots = RealRoots {
        assertions: original.roots.clone().into(),
        assumptions: Box::new([]),
    };
    assert!(satisfies(
        &original,
        &roots,
        &model,
        &Limits::corpus(),
        &held,
    ));
    assert_eq!(
        check(&script, RealSyntaxLogic::QfNra, held).0,
        ScriptAnswer::Sat,
    );
}

#[test]
fn spurious_eager_model_leaves_weak_abstraction_refinement_available() {
    let held = control();
    let script = source("(assert (= x 2.0))(assert (= y 3.0))(assert (= (* x y) 7.0))");
    let original = capture(&script, &held);
    let abstraction = abstracted(&original, &held);
    let EagerOutcome::Model(abstract_model) =
        eager_check(&original, &abstraction, &Limits::corpus(), &held)
    else {
        panic!("spurious linear model");
    };
    let model = lifted_candidate(
        &original,
        &abstraction,
        &abstract_model,
        Limits::corpus().bits,
    );
    let roots = RealRoots {
        assertions: original.roots.clone().into(),
        assumptions: Box::new([]),
    };
    assert!(!satisfies(
        &original,
        &roots,
        &model,
        &Limits::corpus(),
        &held,
    ));
    let (decision, weak_model) =
        decide_model(&mut abstraction.script.as_bytes(), held.clone(), usize::MAX);
    assert!(matches!(decision, Decision::CheckedSat));
    let weak_model = weak_model.expect("weak linear model");
    let weak_point = lifted_candidate(&original, &abstraction, &weak_model, Limits::corpus().bits);
    let next = refinement_lemmas(
        &original,
        &abstraction,
        &weak_model,
        &weak_point,
        Limits::corpus().bits,
        false,
    );
    assert!(!next.is_empty());
    let mut lemmas = Vec::new();
    let mut claims = Vec::new();
    for (text, claim) in next {
        lemmas.push(text);
        claims.push(claim.expect("real product schema"));
    }
    assert!(decide_checked_refinement(
        &mut abstraction.with_lemmas(&lemmas).as_bytes(),
        &original,
        &claims,
        held.clone(),
        usize::MAX,
    )
    .is_ok());
    assert_eq!(
        check(&script, RealSyntaxLogic::QfNra, held).0,
        ScriptAnswer::Unsat,
    );
}

#[test]
fn eager_products_leave_other_operators_and_linear_terms_alone() {
    let held = control();
    for term in ["(/ x y)", "(* x y x)", "(* x 2.0)"] {
        let original = capture(&source(&format!("(assert (= {term} 1.0))")), &held);
        let abstraction = abstracted(&original, &held);
        assert!(refinement::eager_products(
            &original.nodes,
            &abstraction.names,
            &abstraction.fresh,
            &held,
        )
        .unwrap()
        .is_empty());
        assert!(!eager_refutation(
            &original,
            &abstraction,
            &Limits::corpus(),
            &held,
        ));
    }
    let integer = tests::originals_of(
        "(set-logic QF_NIA)(declare-const x Int)(declare-const y Int)(assert (= (* x y) 1))",
        RealSyntaxLogic::QfNia,
        &held,
    );
    let names = vec!["t".to_string(); integer.nodes.len()];
    assert!(refinement::eager_products(
        &integer.nodes,
        &names,
        &vec![true; integer.nodes.len()],
        &held,
    )
    .unwrap()
    .is_empty());
}

#[test]
fn eager_work_exhaustion_preserves_the_parent_control() {
    let held = control();
    let original = capture(&source("(assert (= (* x y) 1.0))"), &held);
    let abstraction = abstracted(&original, &held);
    assert!(matches!(
        eager_check(
            &original,
            &abstraction,
            &Limits {
                work: 0,
                ..Limits::corpus()
            },
            &held,
        ),
        EagerOutcome::Inconclusive
    ));
    assert!(held.poll().is_ok());
}
