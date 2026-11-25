//! Temporary assumptions: evaluated after the original assertions, named by position when false.

use super::test_support::{decl, decls, live, model, Fx, Values};
use super::*;

/// A model with `a` red, and the terms `is_red(a)` (true) and `not is_red(a)` (false).
fn red_a() -> (DtModel, TermVocab, Term, Term) {
    let d = decl();
    let control = live();
    let mut m = model(&control);
    let red = m.color(d.red);
    m.constant(d.a, red).unwrap();
    let m = m.finish();
    let mut f = Fx::default();
    let a = f.const_(d.a);
    let is_red = f.test(d.is_red, a);
    let not_red = f.not_(is_red);
    (m, f.vocab(), is_red, not_red)
}

fn run(
    vocab: &TermVocab,
    model: &DtModel,
    assertions: &[Term],
    assumptions: &[Term],
) -> Result<(), DtOutcome> {
    let control = live();
    DtEvaluator::new(decls(), vocab, model, &control, 1_000_000_000)
        .run_with_assumptions(assertions, assumptions)
}

#[test]
fn true_assertions_and_assumptions_pass() {
    let (m, vocab, is_red, _) = red_a();
    assert_eq!(run(&vocab, &m, &[is_red], &[is_red, is_red]), Ok(()));
}

#[test]
fn the_first_false_assumption_is_named_by_its_position() {
    let (m, vocab, is_red, not_red) = red_a();
    assert_eq!(
        run(&vocab, &m, &[is_red], &[is_red, not_red, not_red]),
        Err(DtOutcome::FalseAssumption(1))
    );
}

#[test]
fn a_false_assertion_is_named_before_any_false_assumption() {
    let (m, vocab, is_red, not_red) = red_a();
    assert_eq!(
        run(&vocab, &m, &[is_red, not_red], &[not_red]),
        Err(DtOutcome::FalseAssertion(1))
    );
}

#[test]
fn an_assumption_that_is_not_a_formula_is_refused() {
    let d = decl();
    let (m, _, _, _) = red_a();
    let mut f = Fx::default();
    let a = f.const_(d.a);
    let is_red = f.test(d.is_red, a);
    assert_eq!(
        run(&f.vocab(), &m, &[is_red], &[a]),
        Err(DtOutcome::Refused(Refusal::NotAClosedFormula(a)))
    );
}

#[test]
fn a_corrected_next_run_of_the_same_evaluator_succeeds() {
    let (m, vocab, is_red, not_red) = red_a();
    let control = live();
    let mut evaluator = DtEvaluator::new(decls(), &vocab, &m, &control, 1_000_000_000);
    assert_eq!(
        evaluator.run_with_assumptions(&[is_red], &[not_red]),
        Err(DtOutcome::FalseAssumption(0))
    );
    assert_eq!(evaluator.run_with_assumptions(&[is_red], &[is_red]), Ok(()));
}
