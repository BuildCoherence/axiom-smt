//! One test per rule a defect in the evaluator would break: each is named for the defect it
//! catches and passes on the evaluator as written.

use super::test_support::{decl, decls, live, model, run, stopped_after, Fx, Values};
use super::*;

/// The defect: a selector on another constructor is answered with a field. The model's table
/// value must win, so the assertion on the table's value is true for the evaluator as written.
#[test]
fn alteration_selector_on_wrong_ctor_answered_with_the_field() {
    let d = decl();
    let control = live();
    let mut m = model(&control);
    let leaf = m.nil();
    let second = m.cons(leaf, leaf);
    // The model says the head of a nil is `second`. `c` is that nil, so the selector is on
    // another constructor and the table's value must win.
    m.selector(d.hd, second, &[]).unwrap();
    m.constant(d.c, leaf).unwrap();
    m.constant(d.d, second).unwrap();
    let m = m.finish();
    let mut f = Fx::default();
    let c = f.const_(d.c);
    let dd = f.const_(d.d);
    let hd_c = f.select(d.hd, c);
    let eq = f.eq(hd_c, dd);
    assert!(run(&live(), &f.vocab(), &m, &[eq]).is_ok());
}

/// The defect: a missing selector value is answered false. The evaluator as written refuses,
/// never answers, on a selector the model gives no value for.
#[test]
fn alteration_missing_selector_value_answered_false() {
    let d = decl();
    let control = live();
    let mut m = model(&control);
    let leaf = m.nil();
    m.constant(d.c, leaf).unwrap();
    let m = m.finish();
    let mut f = Fx::default();
    let c = f.const_(d.c);
    let hd_c = f.select(d.hd, c);
    let is_nil_hd = f.test(d.is_nil, hd_c);
    match run(&live(), &f.vocab(), &m, &[is_nil_hd]) {
        Err(DtOutcome::Refused(Refusal::MissingSelectorValue { .. })) => {}
        other => panic!("expected a missing-selector refusal, got {other:?}"),
    }
}

/// The defect: a match takes the last matching case. Two cases name the same constructor with
/// different bodies; the first one must win.
#[test]
fn alteration_match_takes_the_last_matching_case() {
    let d = decl();
    let control = live();
    let mut m = model(&control);
    let green = m.color(d.green);
    m.constant(d.a, green).unwrap();
    let m = m.finish();
    let mut f = Fx::default();
    let a = f.const_(d.a);
    let first = f.bool_(true);
    let second = f.bool_(false);
    let mt = f.match_(a, vec![(Some(d.green), first), (Some(d.green), second)]);
    assert!(run(&live(), &f.vocab(), &m, &[mt]).is_ok());
}

/// The defect: a catch-all is bound to the first field. The binder must hold the whole value, so
/// the equality of the binder with the whole value is true.
#[test]
fn alteration_catchall_bound_to_the_first_field() {
    let d = decl();
    let control = live();
    let mut m = model(&control);
    let leaf = m.nil();
    let first = m.cons(leaf, leaf);
    let pair = m.cons(first, leaf);
    m.constant(d.c, pair).unwrap();
    let m = m.finish();
    let mut f = Fx::default();
    let c = f.const_(d.c);
    let v = f.binder(0, 0, d.trees);
    let eq = f.eq(v, c);
    let mt = f.match_(c, vec![(None, eq)]);
    assert!(run(&live(), &f.vocab(), &m, &[mt]).is_ok());
}

/// The defect: a tester is true on any constructor of the same datatype. The tester must be false
/// on another constructor, so asserting it is a false assertion, not an acceptance.
#[test]
fn alteration_tester_true_on_any_ctor_of_the_datatype() {
    let d = decl();
    let control = live();
    let mut m = model(&control);
    let green = m.color(d.green);
    m.constant(d.a, green).unwrap();
    let m = m.finish();
    let mut f = Fx::default();
    let a = f.const_(d.a);
    let is_red = f.test(d.is_red, a);
    assert_eq!(
        run(&live(), &f.vocab(), &m, &[is_red]),
        Err(DtOutcome::FalseAssertion(0))
    );
}

/// The defect: two instantiations of one parametric datatype are treated as one sort. A value of
/// another sort (here: a colors tree standing for a trees constant) is refused, never accepted.
#[test]
fn alteration_two_instantiations_treated_as_one_sort() {
    let d = decl();
    let control = live();
    let mut m = model(&control);
    let red = m.color(d.red);
    assert_eq!(
        m.constant(d.c, red),
        Err(BuildError::WrongSort {
            want: d.trees,
            got: d.colors
        })
    );
}

/// The defect: the cyclic check is dropped. A constant whose equation circles back to itself must
/// be refused, never evaluated to a value.
#[test]
fn alteration_cyclic_check_dropped() {
    let d = decl();
    let mut f = Fx::default();
    let c = f.const_(d.c);
    let leaf_term = f.const_(d.d);
    // c is defined as cons(c, d): following c's equation reaches c again.
    let equation = f.ctor(d.cons, &[c, leaf_term]);
    let is_nil_c = f.test(d.is_nil, c);
    let vocab = f.vocab();
    let control = live();
    let mut m = model(&control);
    let leaf = m.nil();
    m.constant(d.d, leaf).unwrap();
    m.constant_equation(d.c, &vocab, equation).unwrap();
    let m = m.finish();
    match run(&live(), &vocab, &m, &[is_nil_c]) {
        Err(DtOutcome::Refused(Refusal::CyclicValue(_))) => {}
        other => panic!("expected a cyclic-value refusal, got {other:?}"),
    }
}

/// The defect: equality compares only the root constructor. Two pairs with the same head
/// constructor but different heads are unequal, so their disequality is true.
#[test]
fn alteration_equality_compares_only_the_root_ctor() {
    let d = decl();
    let control = live();
    let mut m = model(&control);
    let leaf = m.nil();
    let first = m.cons(leaf, leaf);
    let pair = m.cons(first, leaf);
    let pair2 = m.cons(leaf, leaf);
    m.constant(d.c, pair).unwrap();
    m.constant(d.d, pair2).unwrap();
    let m = m.finish();
    let mut f = Fx::default();
    let c = f.const_(d.c);
    let dd = f.const_(d.d);
    let neq = f.neq(c, dd);
    assert!(run(&live(), &f.vocab(), &m, &[neq]).is_ok());
}

/// The defect: the node budget is ignored. A budget of one over a two-node evaluation must come
/// up incomplete, never an answer.
#[test]
fn alteration_budget_ignored() {
    let d = decl();
    let control = live();
    let mut m = model(&control);
    let red = m.color(d.red);
    m.constant(d.a, red).unwrap();
    let m = m.finish();
    let mut f = Fx::default();
    let a = f.const_(d.a);
    let is_red = f.test(d.is_red, a);
    // Evaluating `is_red` visits the constant and the test: two terms.
    let vocab = f.vocab();
    let mut eval = DtEvaluator::new(decls(), &vocab, &m, &control, 1);
    match eval.run(&[is_red]) {
        Err(DtOutcome::Incomplete(incomplete)) if incomplete.bound == Bound::Nodes => {}
        other => panic!("expected the budget to come up incomplete, got {other:?}"),
    }
}

/// The defect: the stop is ignored. A control already stopped must come up stopped, never an
/// answer.
#[test]
fn alteration_stop_ignored() {
    let d = decl();
    let control = live();
    let mut m = model(&control);
    let red = m.color(d.red);
    m.constant(d.a, red).unwrap();
    let m = m.finish();
    let mut f = Fx::default();
    let a = f.const_(d.a);
    let is_red = f.test(d.is_red, a);
    match run(&stopped_after(0), &f.vocab(), &m, &[is_red]) {
        Err(DtOutcome::Stopped(_)) => {}
        other => panic!("expected a stopped outcome, got {other:?}"),
    }
}

/// The defect: a declared function's table ignores its rows and always answers the default. The
/// row's value must win, so the assertion on the row's value is true for the evaluator as
/// written.
#[test]
fn alteration_function_table_rows_ignored_always_the_default() {
    let d = decl();
    let control = live();
    let mut m = model(&control);
    let leaf = m.nil();
    let first = m.cons(leaf, leaf);
    let second = m.cons(first, leaf);
    m.function(d.f, second, &[(vec![first], leaf)]).unwrap();
    m.constant(d.d, first).unwrap();
    m.constant(d.c, leaf).unwrap();
    let m = m.finish();
    let mut f = Fx::default();
    let d_ = f.const_(d.d);
    let c = f.const_(d.c);
    let f_app = f.func(d.f, &[d_]);
    let eq = f.eq(f_app, c);
    assert!(run(&live(), &f.vocab(), &m, &[eq]).is_ok());
}

/// The defect: a selector's table on the other constructors ignores its rows and always answers
/// the default. The row's value must win, so the assertion on the row's value is true for the
/// evaluator as written.
#[test]
fn alteration_selector_table_rows_ignored_always_the_default() {
    let d = decl();
    let control = live();
    let mut m = model(&control);
    let leaf = m.nil();
    let first = m.cons(leaf, leaf);
    let second = m.cons(first, leaf);
    // `c` is a nil, another constructor for `hd`; the row at `leaf` says `second`, the default
    // says `first`. The row must win.
    m.selector(d.hd, first, &[(leaf, second)]).unwrap();
    m.constant(d.c, leaf).unwrap();
    m.constant(d.d, second).unwrap();
    let m = m.finish();
    let mut f = Fx::default();
    let c = f.const_(d.c);
    let dd = f.const_(d.d);
    let hd_c = f.select(d.hd, c);
    let eq = f.eq(hd_c, dd);
    assert!(run(&live(), &f.vocab(), &m, &[eq]).is_ok());
}
