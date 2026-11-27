//! The loops over one term's arguments poll the caller's check control, in the term builder and in
//! the evaluator, and the value-id limit is a typed refusal.

use super::model::test_value_limit;
use super::test_support::{live, stopped_after};
use super::*;

/// Arguments of one wide term in the evaluator tests. Each argument costs three polled steps of a
/// run (its task pushed, its task popped, its value read), more than one poll interval in all,
/// while any two of them stay under one: the stop is seen only when every argument loop polls.
/// A run polls its control once before it evaluates anything, so these runs use a control that
/// stops at the poll after that one.
const WIDE: usize = 2 * POLL_INTERVAL / 5;

/// Trees with a nullary `nil` and a `wide` constructor of `WIDE` tree fields, a function of
/// `arguments` trees, and a tree constant.
struct Wide {
    decls: DtDecls,
    nil: Ctor,
    wide: Ctor,
    is_wide: Tester,
    function: Function,
    c: Constant,
}

fn wide(arguments: usize) -> Wide {
    let mut decls = DtDecls::new();
    let trees = decls.sort(SortKind::Datatype);
    let nil = decls.constructor(trees, &[]).unwrap();
    let wide = decls.constructor(trees, &vec![trees; WIDE]).unwrap();
    let is_wide = decls.tester(wide).unwrap();
    let function = decls.function(&vec![trees; arguments], trees).unwrap();
    let c = decls.constant(trees).unwrap();
    Wide {
        decls,
        nil,
        wide,
        is_wide,
        function,
        c,
    }
}

/// The model c = nil, with the function constant at nil.
fn nil_model(w: &Wide, control: &CheckControl) -> DtModel {
    let mut m = DtModelBuilder::new(&w.decls, control);
    let nil = m.tree(w.nil, &[]).unwrap();
    m.constant(w.c, nil).unwrap();
    m.function(w.function, nil, &[]).unwrap();
    m.finish()
}

#[test]
fn a_stop_while_one_application_is_built_is_stopped() {
    let w = wide(2 * POLL_INTERVAL);
    let control = stopped_after(0);
    let mut t = TermBuilder::new(&w.decls, &control);
    let c = t.constant(w.c).unwrap();
    assert!(matches!(
        t.apply(w.function, &vec![c; 2 * POLL_INTERVAL]),
        Err(BuildError::Stopped(_))
    ));
}

#[test]
fn a_stop_while_one_match_is_built_is_stopped() {
    let w = wide(1);
    let control = stopped_after(0);
    let mut t = TermBuilder::new(&w.decls, &control);
    let c = t.constant(w.c).unwrap();
    let truth = t.bool(true).unwrap();
    let cases = vec![(Pattern::CatchAll, truth); 2 * POLL_INTERVAL];
    assert!(matches!(t.match_(c, &cases), Err(BuildError::Stopped(_))));
}

/// f(c, ..., c) = c over `WIDE` copies of one argument: true on a live control, stopped on one
/// that stops after the run's first poll, although the run takes fewer tasks than one interval.
#[test]
fn a_stop_inside_one_applications_arguments_is_stopped() {
    let w = wide(WIDE);
    let live = live();
    let m = nil_model(&w, &live);
    let mut t = TermBuilder::new(&w.decls, &live);
    let c = t.constant(w.c).unwrap();
    let applied = t.apply(w.function, &vec![c; WIDE]).unwrap();
    let eq = t.eq(applied, c).unwrap();
    let vocab = t.finish();
    let run = |control: &CheckControl| {
        DtEvaluator::new(&w.decls, &vocab, &m, control, usize::MAX).run(&[eq])
    };
    assert_eq!(run(&live), Ok(()));
    assert!(matches!(run(&stopped_after(1)), Err(DtOutcome::Stopped(_))));
}

/// is-wide(wide(c, ..., c)): true on a live control, stopped on one that stops after the run's
/// first poll.
#[test]
fn a_stop_inside_one_constructor_applications_fields_is_stopped() {
    let w = wide(1);
    let live = live();
    let m = nil_model(&w, &live);
    let mut t = TermBuilder::new(&w.decls, &live);
    let c = t.constant(w.c).unwrap();
    let built = t.ctor(w.wide, &vec![c; WIDE]).unwrap();
    let is_wide = t.test(w.is_wide, built).unwrap();
    let vocab = t.finish();
    let run = |control: &CheckControl| {
        DtEvaluator::new(&w.decls, &vocab, &m, control, usize::MAX).run(&[is_wide])
    };
    assert_eq!(run(&live), Ok(()));
    assert!(matches!(run(&stopped_after(1)), Err(DtOutcome::Stopped(_))));
}

/// The run's first new value, wide(nil, ..., nil), is past a limit of one value id (the model's
/// nil holds id 0): refused; with room for it and the Boolean answer the run is true.
#[test]
fn a_run_past_the_value_limit_is_refused() {
    let w = wide(1);
    let control = live();
    let m = nil_model(&w, &control);
    let mut t = TermBuilder::new(&w.decls, &control);
    let c = t.constant(w.c).unwrap();
    let built = t.ctor(w.wide, &vec![c; WIDE]).unwrap();
    let is_wide = t.test(w.is_wide, built).unwrap();
    let vocab = t.finish();
    let run = || DtEvaluator::new(&w.decls, &vocab, &m, &control, usize::MAX).run(&[is_wide]);
    assert_eq!(
        test_value_limit::with(1, run),
        Err(DtOutcome::Refused(Refusal::ValueLimit(built)))
    );
    assert_eq!(test_value_limit::with(3, run), Ok(()));
}

#[test]
fn a_model_value_past_the_value_limit_is_refused() {
    let w = wide(1);
    let control = live();
    test_value_limit::with(1, || {
        let mut m = DtModelBuilder::new(&w.decls, &control);
        let nil = m.tree(w.nil, &[]).unwrap();
        assert_eq!(
            m.tree(w.wide, &vec![nil; WIDE]),
            Err(BuildError::ValueLimit)
        );
    });
}
