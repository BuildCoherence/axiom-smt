//! A refinement round's lemmas: bound to their lowered roots like the original assertions, in every
//! build, so a slip in a lemma's lowering is refused before any check reads the round.

use std::rc::Rc;

use super::driver::{refinement_bound, Route};
use super::pipe::{lower_prepared, prepare, read};
use super::tests::control;
use super::Breakage;
use crate::engine::theory::lra::join::Decision;

/// One original root and one lemma whose premise holds a scale.
const ROUND: &str = "(set-logic QF_LRA)(declare-fun x () Real)(declare-fun y () Real)\
                     (declare-fun a () Real)(declare-fun b () Real)\
                     (assert (> a b))(assert (=> (= (* 2 x) y) (= a b)))";

fn decide(breakage: Breakage) -> Decision {
    let control = control();
    let parsed = read(&mut ROUND.as_bytes(), &control).unwrap();
    let prepared = prepare(&parsed, &control, usize::MAX).unwrap();
    let (context, arena, lowered, problem) =
        lower_prepared(&parsed, &prepared, &control, usize::MAX, breakage).unwrap();
    refinement_bound(
        &parsed,
        context,
        arena,
        &lowered,
        &problem,
        1,
        Rc::new(control),
        usize::MAX,
        Route::BUILD,
    )
    .0
}

#[test]
fn lemma_lowering_exact_in_every_build() {
    assert!(matches!(decide(Breakage::Faithful), Decision::CheckedSat));
    match decide(Breakage::InvertedScale) {
        Decision::Refused(reason) => assert_eq!(reason, "binding: Assertion(1)"),
        other => panic!("a lemma lowered with a slip was decided: {other:?}"),
    }
}
