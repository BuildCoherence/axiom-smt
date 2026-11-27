use super::*;
use crate::check_control::CheckControl;
use crate::query::CheckLimits;

pub(super) fn originals(script: &str) -> super::super::Originals {
    let control = CheckControl::new(&CheckLimits::default());
    super::super::tests::originals_of(
        &format!("(set-logic QF_NRA){script}(check-sat)"),
        super::super::RealSyntaxLogic::QfNra,
        &control,
    )
}

pub(super) fn real(numerator: i64, denominator: i64) -> RealEvalValue {
    RealEvalValue::Real(crate::certify::real_eval::RealRational::from_parts(
        numerator.into(),
        denominator.into(),
    ))
}

pub(super) fn symbol(script: &super::super::Originals, name: &str) -> usize {
    script
        .symbols
        .iter()
        .position(|symbol| symbol.name == name)
        .unwrap()
}

/// The roots of the script's first equality, restricted to its symbol at zero elsewhere, ascending.
fn roots_of(script: &super::super::Originals) -> Vec<Root> {
    let control = CheckControl::new(&CheckLimits::default());
    let equality = equalities(
        &script.nodes,
        &script.roots,
        &CheckControl::new(&CheckLimits::default()),
    )
    .into_iter()
    .next()
    .expect("an equality");
    roots_at(&equality, &vec![real(0, 1); script.symbols.len()], &control)
}

#[test]
fn each_real_root_of_an_equality_restricted_to_its_symbol_is_isolated() {
    let script = originals("(declare-fun x () Real)(assert (and (= (* x x) 2.0) (> x 0.0)))");
    let roots = roots_of(&script);
    assert_eq!(roots.len(), 2);
    let x = u32::try_from(symbol(&script, "x")).unwrap();
    assert!(roots.iter().all(|root| root.symbol == x));
    // Stand-ins of -sqrt 2 and sqrt 2, in order.
    assert!(roots[0].stand_in < -1.414 && roots[0].stand_in > -1.4143);
    assert!(roots[1].stand_in > 1.414 && roots[1].stand_in < 1.4143);
    // A linear equality is no candidate; x * y = 2 is linear in each symbol, and x * x = y + 1
    // offers x alone, with roots that follow y.
    let script = originals(
        "(declare-fun x () Real)(declare-fun y () Real)\
         (assert (and (= (* 3.0 x) 1.0) (= (* x y) 2.0) (= (* x x) (+ y 1.0))))",
    );
    let found = equalities(
        &script.nodes,
        &script.roots,
        &CheckControl::new(&CheckLimits::default()),
    );
    assert_eq!(found.len(), 1);
    assert_eq!(
        found[0].symbol,
        u32::try_from(symbol(&script, "x")).unwrap()
    );
    assert!(!found[0].univariate());
    let control = CheckControl::new(&CheckLimits::default());
    let mut values = vec![real(0, 1); script.symbols.len()];
    values[symbol(&script, "y")] = real(1, 1);
    let roots = roots_at(&found[0], &values, &control);
    assert_eq!(roots.len(), 2);
    assert!(roots[1].stand_in > 1.414 && roots[1].stand_in < 1.4143);
}

#[test]
fn the_guard_decides_each_comparison_at_the_root_exactly() {
    // sqrt 2 = 1.41421356237...: y = 1.41421356 lies below it, y = 1.41421357 above it.
    let script = originals(
        "(declare-fun x () Real)(declare-fun y () Real)\
         (assert (= (* x x) 2.0))(assert (> x 0.0))(assert (> y x))(assert (< (* y y) 2.0000001))",
    );
    let control = CheckControl::new(&CheckLimits::default());
    let root = roots_of(&script).pop().expect("sqrt 2");
    let (x, y) = (symbol(&script, "x"), symbol(&script, "y"));
    let mut values = vec![real(0, 1); script.symbols.len()];
    values[y] = real(141_421_357, 100_000_000);
    values[x] = real(0, 1);
    assert!(holds(
        &script.nodes,
        &script.roots,
        &values,
        &root,
        &control
    ));
    values[y] = real(141_421_356, 100_000_000);
    assert!(!holds(
        &script.nodes,
        &script.roots,
        &values,
        &root,
        &control
    ));
    // The other root fails x > 0.
    let negative = roots_of(&script).swap_remove(0);
    values[y] = real(141_421_357, 100_000_000);
    assert!(!holds(
        &script.nodes,
        &script.roots,
        &values,
        &negative,
        &control
    ));
}

#[test]
fn the_guard_refuses_a_quotient_by_the_root() {
    let control = CheckControl::new(&CheckLimits::default());
    for body in [
        "(declare-fun x () Real)(declare-fun y () Real)(assert (= (* x x) 2.0))(assert (> (/ 1.0 x) 0.0))",
    ] {
        let script = originals(body);
        let values = vec![real(1, 1); script.symbols.len()];
        for root in roots_of(&script) {
            assert!(
                !holds(&script.nodes, &script.roots, &values, &root, &control),
                "{body}"
            );
        }
    }
}

/// The coefficients, bounds and divisor of a printed root.
fn parsed(text: &str) -> (Vec<Integer>, Integer, Integer, Integer) {
    let number = |token: &str| -> Integer { token.parse().unwrap() };
    let flat = text.replace("(- ", "-").replace(['(', ')'], " ");
    let tokens: Vec<&str> = flat.split_whitespace().collect();
    let start = tokens.iter().position(|t| *t == "coeffs").unwrap() + 1;
    let after = tokens.len() - if text.starts_with("(/ ") { 3 } else { 2 };
    let coefficients = tokens[start..after].iter().map(|t| number(t)).collect();
    let (a, b) = (number(tokens[after]), number(tokens[after + 1]));
    let d = if text.starts_with("(/ ") {
        number(tokens[after + 2])
    } else {
        Integer::from(1)
    };
    (coefficients, a, b, d)
}

#[test]
fn a_root_prints_with_integer_bounds_scaled_apart_from_its_neighbour() {
    let control = CheckControl::new(&CheckLimits::default());
    let script = originals("(declare-fun x () Real)(assert (= (* x x) 2.0))");
    let roots = roots_of(&script);
    assert_eq!(
        printed(&roots[1].value, &control).as_deref(),
        Some("(root-of-with-interval (coeffs (- 2) 0 1) 0 3)")
    );
    // 1.3 -+ sqrt(0.0002): both roots lie in (1, 2), so each prints scaled until its bounds part.
    let script =
        originals("(declare-fun x () Real)(assert (= (* 10000.0 x x) (- (* 26000.0 x) 16898.0)))");
    let roots = roots_of(&script);
    assert_eq!(roots.len(), 2);
    let mut intervals = Vec::new();
    for root in &roots {
        let text = printed(&root.value, &control).expect("printed");
        assert!(
            text.starts_with("(/ (root-of-with-interval (coeffs "),
            "{text}"
        );
        let (q, a, b, d) = parsed(&text);
        let at = |y: &Integer| q.iter().rev().fold(Integer::new(), |sum, c| sum * y + c);
        // q changes sign across the bounds.
        assert!(at(&a).signum() * at(&b).signum() < 0, "{text}");
        // q(y) = d^n p(y / d) for the root's own square-free polynomial p.
        let p = root.value.polynomial();
        let n = p.degree();
        for (i, coefficient) in q.iter().enumerate() {
            let power = u32::try_from(n - i).unwrap();
            assert_eq!(
                *coefficient,
                p.coefficient(i).to_rug() * d.clone().pow(power),
                "{text}"
            );
        }
        intervals.push((Rational::from((a, d.clone())), Rational::from((b, d))));
    }
    // Each interval holds its own root only: the lower root 1.2858... lies below the upper
    // interval, and the upper root 1.3141... above the lower one.
    assert!(
        intervals[0].1 < Rational::from((13_141, 10_000)),
        "{intervals:?}"
    );
    assert!(
        intervals[1].0 > Rational::from((12_859, 10_000)),
        "{intervals:?}"
    );
}

#[test]
fn an_irrational_point_publishes_sat_with_its_printed_root() {
    let (answer, model, printed) = super::super::check_printed(
        "(set-logic QF_NRA)(declare-fun x () Real)(declare-fun y () Real)\
         (assert (= (* x x) 3.0))(assert (> x 0.0))(assert (> y x))(assert (< (* y y) 4.0))(check-sat)",
        super::super::RealSyntaxLogic::QfNra,
        std::rc::Rc::new(CheckControl::new(&CheckLimits::default())),
    );
    assert_eq!(answer, super::super::ScriptAnswer::Sat);
    assert!(model.is_some());
    let printed = printed.expect("a printed root");
    assert_eq!(printed.name, "x");
    assert_eq!(
        printed.text,
        "(root-of-with-interval (coeffs (- 3) 0 1) 1 4)"
    );
}

#[test]
fn the_guard_follows_each_connective_and_term_kind_at_the_root() {
    // x = sqrt 2, y = 2, p = true, q = false.
    let control = CheckControl::new(&CheckLimits::default());
    for (body, expected) in [
        ("(=> p q (> y x))", true),
        ("(=> p (> x y))", false),
        ("(xor p q (> y x))", false),
        ("(xor p (> x y))", true),
        ("(distinct y x 1.0)", true),
        ("(distinct y 2.0 x)", false),
        ("(= p (> y x))", true),
        ("(= q (> y x))", false),
        ("(ite q (> x y) (< x y))", true),
        ("(ite p (> x y) (< x y))", false),
        ("(> (- x) (- y))", true),
        ("(= (/ (/ (* 2.0 x x) 2.0) 2.0) 1.0)", true),
        ("(not (< x 1.4))", true),
        ("(< 1.0 x y 3.0)", true),
        ("(< 1.0 y x 3.0)", false),
    ] {
        let script = originals(&format!(
            "(declare-fun x () Real)(declare-fun y () Real)(declare-fun p () Bool)\
             (declare-fun q () Bool)(assert (and (= (* x x) 2.0) (> x 0.0) {body}))"
        ));
        let root = roots_of(&script).pop().expect("sqrt 2");
        let mut values = vec![real(0, 1); script.symbols.len()];
        for (index, symbol) in script.symbols.iter().enumerate() {
            values[index] = match symbol.name.as_str() {
                "y" => real(2, 1),
                "p" => RealEvalValue::Boolean(true),
                "q" => RealEvalValue::Boolean(false),
                _ => real(0, 1),
            };
        }
        assert_eq!(
            holds(&script.nodes, &script.roots, &values, &root, &control),
            expected,
            "{body}"
        );
    }
}

#[test]
fn correlated_coordinates_print_both_accepted_roots() {
    let (answer, _, printed) = super::super::check_printed(
        "(set-logic QF_NRA)(declare-fun x () Real)(declare-fun y () Real)\
         (assert (= (* x x) 2.0))(assert (> x 0.0))(assert (= y x))(check-sat)",
        super::super::RealSyntaxLogic::QfNra,
        std::rc::Rc::new(CheckControl::new(&CheckLimits::default())),
    );
    assert_eq!(answer, super::super::ScriptAnswer::Sat);
    let printed = printed.unwrap();
    assert!(printed.text.contains("root-of-with-interval"));
    assert_eq!(printed.additional.len(), 1);
    assert!(printed.additional[0].1.contains("root-of-with-interval"));
}

#[test]
fn the_script_model_prints_the_root_for_get_model_and_get_value() {
    use crate::elaboration::real_syntax::script::ArithmeticScript;
    use crate::reader::{FormReader, ReadOutcome};
    let mut script = ArithmeticScript::new("QF_NRA").unwrap();
    let mut reader = FormReader::new("script");
    reader
        .feed(
            b"(declare-fun x () Real)(declare-fun y () Real)\
              (assert (= (* x x) 3.0))(assert (> x 0.0))(assert (> y x))(assert (< (* y y) 4.0))",
        )
        .unwrap();
    reader.finish();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        script.command(form);
    }
    let (answer, model) =
        script.check_model(std::rc::Rc::new(CheckControl::new(&CheckLimits::default())));
    assert_eq!(answer, super::super::ScriptAnswer::Sat);
    let model = model.expect("a model");
    let root = "(root-of-with-interval (coeffs (- 3) 0 1) 1 4)";
    assert_eq!(model.value("x"), Some(root));
    assert!(model
        .text()
        .contains(&format!("(define-fun |x| () Real {root})")));
}

fn assert_algebraic_model(script: &str) {
    let (answer, model, printed) = super::super::check_printed(
        script,
        super::super::RealSyntaxLogic::QfNra,
        std::rc::Rc::new(CheckControl::new(&CheckLimits::default())),
    );
    assert_eq!(answer, super::super::ScriptAnswer::Sat);
    assert!(model.is_some());
    assert!(printed.is_some());
}

#[test]
fn a_pinned_root_satisfies_a_vanishing_inequality() {
    assert_algebraic_model(
        "(set-logic QF_NRA)(declare-fun x () Real)(declare-fun y () Real)\
         (assert (= (* x x) 2.0))(assert (> x 0.0))\
         (assert (>= (- (* x x x) (* 2.0 x)) 0.0))(assert (> y x))(check-sat)",
    );
}

#[test]
fn a_pinned_root_satisfies_two_equalities() {
    assert_algebraic_model(
        "(set-logic QF_NRA)(declare-fun x () Real)(declare-fun y () Real)\
         (assert (= (* x x) 2.0))(assert (= (* x x x x) 4.0))\
         (assert (> y x))(assert (< (* y y) 4.0))(check-sat)",
    );
}

#[test]
fn a_pinned_root_satisfies_a_tight_expanded_definition() {
    assert_algebraic_model(
        "(set-logic QF_NRA)(declare-fun x () Real)(declare-fun y () Real)\
         (define-fun sq ((a Real)) Real (* a a))(assert (= (sq x) 2.0))\
         (assert (let ((t (* x x x))) (> t 2.8284271247461900976)))\
         (assert (> y x))(assert (< (sq y) 4.0))(check-sat)",
    );
}

#[test]
fn relaxing_a_pinned_conjunct_still_requires_its_exact_truth() {
    for condition in [
        "(> (- (* x x x) (* 2.0 x)) 0.0)",
        "(distinct (* x x x x) 4.0)",
    ] {
        let (answer, model, printed) = super::super::check_printed(
            &format!(
                "(set-logic QF_NRA)(declare-fun x () Real)(declare-fun y () Real)\
                 (assert (= (* x x) 2.0))(assert (> x 0.0))\
                 (assert {condition})(assert (> y x))(check-sat)"
            ),
            super::super::RealSyntaxLogic::QfNra,
            std::rc::Rc::new(CheckControl::new(&CheckLimits::default())),
        );
        assert_ne!(answer, super::super::ScriptAnswer::Sat);
        assert!(model.is_none());
        assert!(printed.is_none());
    }
}

#[test]
fn dependency_preparation_observes_interior_cancellation() {
    let script = originals("(declare-const x Real)(declare-const y Real)(assert (and (> x 0.0) (> y 0.0) (= (+ x y) 1.0)))");
    let control = CheckControl::new(&CheckLimits::default());
    let found = dependencies(&script.nodes, symbol(&script, "x") as u32, &control).unwrap();
    assert_eq!(found.len(), script.nodes.len());
    assert_eq!(found[script.roots[0].node as usize], (false, true));
    let (control, token) = super::super::tests::cancel_after_polls(2);
    assert!(dependencies(&script.nodes, symbol(&script, "x") as u32, &control).is_none());
    assert!(token.is_cancelled());
}

#[test]
fn coordinate_replacement_observes_interior_cancellation() {
    let script = originals("(declare-const x Real)(assert (and (= (* x x) 2.0) (> x 0.0)))");
    let root = roots_of(&script).remove(0);
    let control = CheckControl::new(&CheckLimits::default());
    let mut nodes = script.nodes.clone();
    assert!(pin_coordinate(&mut nodes, &root, &control).is_some());
    assert!(nodes
        .iter()
        .all(|node| node.kind != K::Variable(root.symbol)));
    let (control, token) = super::super::tests::cancel_after_polls(2);
    assert!(pin_coordinate(&mut script.nodes.clone(), &root, &control).is_none());
    assert!(token.is_cancelled());
}

#[test]
fn relaxed_copy_observes_interior_cancellation() {
    let script = originals("(declare-const x Real)(assert (= (* x x) 2.0))(assert (> x 0.0))");
    let control = CheckControl::new(&CheckLimits::default());
    let equality = equalities(&script.nodes, &script.roots, &control).remove(0);
    let proposal = relaxed(&script.nodes, &script.roots, &equality, None, &control).unwrap();
    assert_eq!(proposal.len(), script.nodes.len());
    assert_eq!(proposal[equality.clause].kind, K::BoolLiteral(true));
    let (control, token) = super::super::tests::cancel_after_polls(2);
    assert!(relaxed(&script.nodes, &script.roots, &equality, None, &control).is_none());
    assert!(token.is_cancelled());
}
