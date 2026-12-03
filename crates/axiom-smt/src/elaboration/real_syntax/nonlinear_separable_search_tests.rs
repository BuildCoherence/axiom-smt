use super::*;
use crate::query::{CancellationToken, CheckLimits};

fn originals(body: &str) -> Originals {
    crate::elaboration::real_syntax::nonlinear_bounded::read_originals(
        &format!("(set-logic QF_NIA){body}(check-sat)"),
        crate::elaboration::real_syntax::RealSyntaxLogic::QfNia,
        &CheckControl::new(&CheckLimits::default()),
    )
    .unwrap()
}

const SYMBOLS: &str = "(declare-fun x () Int)(declare-fun y () Int)(declare-fun z () Int)";

#[test]
fn bounded_integer_search_publishes_a_checked_separable_model_in_its_slice() {
    let body = format!("{SYMBOLS}(assert (= (+ (* x x x) (* y y y) (* z z z)) 150))");
    let script = format!("(set-logic QF_NIA){body}(check-sat)");
    let parent = CheckControl::new(&CheckLimits::default());
    let active = parent.within(std::time::Duration::from_secs(1));
    let model = crate::elaboration::real_syntax::nonlinear_bounded::search(
        &script,
        crate::elaboration::real_syntax::RealSyntaxLogic::QfNia,
        &active,
    )
    .expect("separable model within the bounded search's time share");
    let original = originals(&body);
    let roots = RealRoots {
        assertions: original.roots.clone().into(),
        assumptions: Box::new([]),
    };
    assert!(satisfies(
        &original,
        &roots,
        &model,
        &Limits::corpus(),
        &parent
    ));
    assert!(parent.poll().is_ok());
}

#[test]
fn separable_integer_models_satisfy_additional_original_constraints() {
    for body in [
        "(assert (= (+ (* x x x) (* y y y) (* z z z)) 150))",
        "(assert (= (+ (* x x) (* 2 y y y) (- z)) 7))(assert (> x 0))(assert (> y 0))(assert (> z 0))",
        "(assert (= (+ (* x x) (* y y) (* z z)) 3))(assert (> x 0))(assert (> y 0))(assert (> z 0))",
    ] {
        let original = originals(&format!("{SYMBOLS}{body}"));
        let parent = CheckControl::new(&CheckLimits::default());
        let model = search(&original, &parent).expect("bounded separable witness");
        let roots = RealRoots { assertions: original.roots.clone().into(), assumptions: Box::new([]) };
        assert!(satisfies(&original, &roots, &model, &Limits::corpus(), &parent));
    }
}

#[test]
fn separable_proposals_decline_mixed_monomials_overflow_and_false_guards() {
    for body in [
        "(assert (= (+ (* x y) (* z z)) 3))",
        "(assert (= (+ (* 170141183460469231731687303715884105728 x x) (* y y) (* z z)) 0))",
        "(assert (= (+ (* x x) (* y y) (* z z)) 0))(assert (> x 0))",
    ] {
        let original = originals(&format!("{SYMBOLS}{body}"));
        let parent = CheckControl::new(&CheckLimits::default());
        assert!(search(&original, &parent).is_none());
        assert!(parent.poll().is_ok());
    }
}

#[test]
fn separable_proposals_observe_local_work_and_cancellation() {
    let original = originals(&format!(
        "{SYMBOLS}(assert (= (+ (* x x x) (* y y y) (* z z z)) 150))"
    ));
    let parent = CheckControl::new(&CheckLimits::default());
    assert!(search(&original, &parent.within_work(0)).is_none());
    assert!(parent.poll().is_ok());
    let token = CancellationToken::new();
    token.cancel();
    let control = CheckControl::new(&CheckLimits {
        cancellation: Some(token),
        ..CheckLimits::default()
    });
    assert!(search(&original, &control).is_none());
}
