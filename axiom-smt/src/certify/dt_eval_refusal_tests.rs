//! Every refusal of the independent datatype evaluator and of its checked constructors, and the
//! models it once accepted wrongly.

use super::test_support::{decl, decls, live, model, run, stopped_after, Fx, Values};
use super::*;

/// A match body shared by two matches is evaluated under each match's own binding: model
/// p = cons(nil, nil), q = cons(p, nil); B = (= h nil) with h the binder of `(cons h t)`; the
/// second match binds h to p, so its body is false.
#[test]
fn a_shared_match_body_is_evaluated_under_each_binding() {
    let d = decl();
    let control = live();
    let mut m = model(&control);
    let nil = m.nil();
    let p = m.cons(nil, nil);
    let q = m.cons(p, nil);
    m.constant(d.c, p).unwrap();
    m.constant(d.d, q).unwrap();
    let m = m.finish();
    let mut f = Fx::default();
    let p_t = f.const_(d.c);
    let q_t = f.const_(d.d);
    let h = f.binder(0, 0, d.trees);
    let nil_t = f.ctor(d.nil, &[]);
    let body = f.eq(h, nil_t);
    let first = f.match_(p_t, vec![(Some(d.cons), body)]);
    let second = f.match_(q_t, vec![(Some(d.cons), body)]);
    let vocab = f.vocab();
    assert_eq!(
        run(&live(), &vocab, &m, &[first, second]),
        Err(DtOutcome::FalseAssertion(1))
    );
    // The same evaluator run again, and the matches in the other order, agree.
    let mut eval = DtEvaluator::new(decls(), &vocab, &m, &control, usize::MAX);
    assert_eq!(eval.run(&[first]), Ok(()));
    assert_eq!(eval.run(&[second]), Err(DtOutcome::FalseAssertion(0)));
    assert_eq!(
        run(&live(), &vocab, &m, &[second, first]),
        Err(DtOutcome::FalseAssertion(0))
    );
}

/// A value is checked against its constructor's sort and arity and against the declared sort of
/// what it defines: a colors tree, a Boolean, or a short tree never stands for a trees constant.
#[test]
fn a_model_value_of_another_sort_or_arity_is_refused() {
    let d = decl();
    let control = live();
    let mut m = model(&control);
    let red = m.color(d.red);
    let truth = m.bool(true).unwrap();
    let nil = m.nil();
    let item = m.uninterp(d.items, 0).unwrap();
    let wrong = |want, got| Err(BuildError::WrongSort { want, got });
    let wrong_value = |want, got| Err::<Value, _>(BuildError::WrongSort { want, got });
    assert_eq!(m.constant(d.c, red), wrong(d.trees, d.colors));
    assert_eq!(m.constant(d.c, truth), wrong(d.trees, decls().bool_sort()));
    assert_eq!(m.constant(d.u, nil), wrong(d.items, d.trees));
    assert_eq!(
        m.tree(d.cons, &[nil]),
        Err(BuildError::Arity { want: 2, got: 1 })
    );
    assert_eq!(m.tree(d.cons, &[red, nil]), wrong_value(d.trees, d.colors));
    assert_eq!(m.tree(d.cons, &[item, nil]), wrong_value(d.trees, d.items));
    assert_eq!(m.uninterp(d.trees, 0), Err(BuildError::WrongKind(d.trees)));
    // Table defaults, rows, and results are checked against the declared signature.
    assert_eq!(m.function(d.f, red, &[]), wrong(d.trees, d.colors));
    assert_eq!(
        m.function(d.f, nil, &[(vec![red], nil)]),
        wrong(d.trees, d.colors)
    );
    assert_eq!(
        m.function(d.f, nil, &[(vec![nil], item)]),
        wrong(d.trees, d.items)
    );
    assert_eq!(
        m.function(d.h, red, &[(vec![red], red)]),
        Err(BuildError::Arity { want: 2, got: 1 })
    );
    assert_eq!(m.selector(d.hd, item, &[]), wrong(d.trees, d.items));
    assert_eq!(
        m.selector(d.hd, nil, &[(red, nil)]),
        wrong(d.trees, d.colors)
    );
}

/// A value of another model is refused, so no value can point at itself.
#[test]
fn a_value_of_another_model_is_refused() {
    let d = decl();
    let control = live();
    let mut other = model(&control);
    let other_nil = other.nil();
    let _ = other.cons(other_nil, other_nil);
    let mut m = model(&control);
    let nil = m.nil();
    assert_eq!(m.cons_checked(nil, other_nil), Err(BuildError::Foreign));
    assert_eq!(m.constant(d.c, other_nil), Err(BuildError::Foreign));
    assert_eq!(
        m.function(d.f, nil, &[(vec![other_nil], nil)]),
        Err(BuildError::Foreign)
    );
    assert_eq!(m.selector(d.hd, other_nil, &[]), Err(BuildError::Foreign));
}

trait Checked {
    fn cons_checked(&mut self, head: Value, tail: Value) -> Result<Value, BuildError>;
}

impl Checked for DtModelBuilder<'_> {
    fn cons_checked(&mut self, head: Value, tail: Value) -> Result<Value, BuildError> {
        self.tree(decl().cons, &[head, tail])
    }
}

/// A binder names its case by depth: in (match x ((cons h t) (match y ((cons h2 t2) (= h h2)))))
/// h is the outer case's binder and differs from h2.
#[test]
fn a_nested_match_reads_the_outer_binder_by_depth() {
    let d = decl();
    let control = live();
    let mut m = model(&control);
    let nil = m.nil();
    let pair = m.cons(nil, nil);
    let x = m.cons(nil, nil);
    let y = m.cons(pair, nil);
    m.constant(d.c, x).unwrap();
    m.constant(d.d, y).unwrap();
    let m = m.finish();
    let mut f = Fx::default();
    let x_t = f.const_(d.c);
    let y_t = f.const_(d.d);
    let h = f.binder(1, 0, d.trees);
    let h2 = f.binder(0, 0, d.trees);
    let body = f.eq(h, h2);
    let inner = f.match_(y_t, vec![(Some(d.cons), body)]);
    let outer = f.match_(x_t, vec![(Some(d.cons), inner)]);
    assert_eq!(
        run(&live(), &f.vocab(), &m, &[outer]),
        Err(DtOutcome::FalseAssertion(0))
    );
}

/// Binders are checked when the case that binds them is built, and an open term is never an
/// assertion.
#[test]
fn an_unbound_or_missorted_binder_is_refused() {
    let d = decl();
    let mut f = Fx::default();
    let c = f.const_(d.c);
    let beyond = f.binder(0, 2, d.trees);
    let unbound = |index| Err(BuildError::UnboundBinder { depth: 0, index });
    let tested = f.test(d.is_nil, beyond);
    assert_eq!(
        f.0.match_(c, &[(Pattern::Ctor(d.cons), tested)]),
        unbound(2)
    );
    let colored = f.binder(0, 0, d.colors);
    let is_red = f.test(d.is_red, colored);
    assert_eq!(
        f.0.match_(c, &[(Pattern::Ctor(d.cons), is_red)]),
        unbound(0)
    );
    assert_eq!(f.0.match_(c, &[(Pattern::CatchAll, is_red)]), unbound(0));
    let red = f.ctor(d.red, &[]);
    let wrong_pattern = f.0.match_(c, &[(Pattern::Ctor(d.red), red)]);
    assert_eq!(
        wrong_pattern,
        Err(BuildError::WrongSort {
            want: d.trees,
            got: d.colors
        })
    );
    assert_eq!(f.0.match_(c, &[]), Err(BuildError::NoCases));
    // One binder used at two sorts.
    let as_tree = f.binder(0, 0, d.trees);
    let tree_test = f.test(d.is_nil, as_tree);
    assert_eq!(f.0.and(&[tree_test, is_red]), unbound(0));
    // A binder outside every case is free, so the term cannot be an assertion.
    let control = live();
    let m = model(&control).finish();
    assert_eq!(
        run(&live(), &f.vocab(), &m, &[tree_test]),
        Err(DtOutcome::Refused(Refusal::NotAClosedFormula(tree_test)))
    );
}

#[test]
fn ill_sorted_terms_and_terms_of_another_vocabulary_are_refused() {
    let d = decl();
    let mut f = Fx::default();
    let a = f.const_(d.a);
    let c = f.const_(d.c);
    let wrong = Err(BuildError::WrongSort {
        want: d.trees,
        got: d.colors,
    });
    assert_eq!(f.0.eq(c, a), wrong);
    assert_eq!(f.0.select(d.hd, a), wrong);
    assert_eq!(f.0.ctor(d.cons, &[a, c]), wrong);
    assert_eq!(f.0.apply(d.f, &[a]), wrong);
    assert_eq!(
        f.0.ctor(d.cons, &[c]),
        Err(BuildError::Arity { want: 2, got: 1 })
    );
    let not_boolean = Err(BuildError::WrongSort {
        want: decls().bool_sort(),
        got: d.trees,
    });
    assert_eq!(f.0.not(c), not_boolean);
    assert_eq!(f.0.ite(c, c, c), not_boolean);
    let mut other = Fx::default();
    let foreign = other.const_(d.c);
    assert_eq!(f.0.eq(c, foreign), Err(BuildError::Foreign));
    // A selector beyond the arity and an unknown constructor do not exist.
    assert_eq!(
        decls().selector(d.cons, 2),
        Err(BuildError::FieldOutOfRange {
            ctor: d.cons,
            field: 2
        })
    );
    assert_eq!(decls().tester(Ctor(99)), Err(BuildError::Unknown));
    assert_eq!(f.0.constant(Constant(99)), Err(BuildError::Unknown));
    assert_eq!(f.0.apply(Function(99), &[]), Err(BuildError::Unknown));
    let control = live();
    let m = model(&control).finish();
    assert_eq!(
        run(&live(), &f.vocab(), &m, &[foreign]),
        Err(DtOutcome::Refused(Refusal::Foreign))
    );
    assert_eq!(
        run(&live(), &f.vocab(), &m, &[c]),
        Err(DtOutcome::Refused(Refusal::NotAClosedFormula(c)))
    );
}

/// A vocabulary or a model over another declaration group is refused.
#[test]
fn a_vocabulary_or_model_of_another_declaration_group_is_refused() {
    let d = decl();
    let other = DtDecls::new();
    let control = live();
    let mut f = Fx::default();
    let truth = f.bool_(true);
    let vocab = f.vocab();
    let foreign_model = DtModelBuilder::new(&other, &control).finish();
    let mut eval = DtEvaluator::new(decls(), &vocab, &foreign_model, &control, usize::MAX);
    assert_eq!(
        eval.run(&[truth]),
        Err(DtOutcome::Refused(Refusal::Foreign))
    );
    let m = model(&control).finish();
    let mut eval = DtEvaluator::new(&other, &vocab, &m, &control, usize::MAX);
    assert_eq!(
        eval.run(&[truth]),
        Err(DtOutcome::Refused(Refusal::Foreign))
    );
    let mut m = model(&control);
    let mut other_terms = TermBuilder::new(&other, &control);
    let other_truth = other_terms.bool(true).unwrap();
    assert_eq!(
        m.constant_equation(d.c, &other_terms.finish(), other_truth),
        Err(BuildError::Foreign)
    );
}

/// Two rows with one argument and different results are refused; the same row twice is one row.
#[test]
fn conflicting_duplicate_rows_are_refused() {
    let d = decl();
    let control = live();
    let mut m = model(&control);
    let red = m.color(d.red);
    let green = m.color(d.green);
    let nil = m.nil();
    let pair = m.cons(nil, nil);
    assert_eq!(
        m.function(d.g, red, &[(vec![red], red), (vec![red], green)]),
        Err(BuildError::ConflictingRow)
    );
    assert_eq!(
        m.selector(d.tl, nil, &[(nil, nil), (nil, pair)]),
        Err(BuildError::ConflictingRow)
    );
    m.function(d.g, red, &[(vec![green], red), (vec![green], red)])
        .unwrap();
    assert_eq!(
        m.function(d.g, red, &[]),
        Err(BuildError::DuplicateDefinition)
    );
    m.constant(d.a, red).unwrap();
    assert_eq!(m.constant(d.a, green), Err(BuildError::DuplicateDefinition));
    // A selector row on its own constructor must agree with the field.
    assert_eq!(
        m.selector(d.hd, nil, &[(pair, pair)]),
        Err(BuildError::RowOnOwnConstructor)
    );
}

#[test]
fn selector_on_another_constructor_with_no_table_is_a_refusal() {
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
    let outcome = run(&live(), &f.vocab(), &m, &[is_nil_hd]);
    match outcome {
        Err(DtOutcome::Refused(Refusal::MissingSelectorValue { .. })) => {}
        other => panic!("expected a missing-selector refusal, got {other:?}"),
    }
}

#[test]
fn refusal_when_a_constant_has_no_value() {
    let d = decl();
    let control = live();
    let m = model(&control).finish(); // no constants
    let mut f = Fx::default();
    let a = f.const_(d.a);
    let is_red = f.test(d.is_red, a);
    match run(&live(), &f.vocab(), &m, &[is_red]) {
        Err(DtOutcome::Refused(Refusal::MissingConstantValue(_))) => {}
        other => panic!("expected a missing-constant refusal, got {other:?}"),
    }
}

#[test]
fn refusal_when_a_function_has_no_table() {
    let d = decl();
    let control = live();
    let mut m = model(&control);
    let nil = m.nil();
    m.constant(d.c, nil).unwrap();
    let m = m.finish();
    let mut f = Fx::default();
    let c = f.const_(d.c);
    let fc = f.func(d.f, &[c]);
    let eq = f.eq(fc, c);
    match run(&live(), &f.vocab(), &m, &[eq]) {
        Err(DtOutcome::Refused(Refusal::MissingFunctionTable(_))) => {}
        other => panic!("expected a missing-function refusal, got {other:?}"),
    }
}

#[test]
fn refusal_when_a_value_is_the_wrong_sort() {
    let d = decl();
    let control = live();
    let mut m = model(&control);
    // Constant a is declared a color, but the model gives it a tree value.
    let nil = m.nil();
    assert_eq!(
        m.constant(d.a, nil),
        Err(BuildError::WrongSort {
            want: d.colors,
            got: d.trees
        })
    );
}

#[test]
fn refusal_when_a_constant_equation_is_cyclic() {
    let d = decl();
    // d = cons(c, d): a tree constant defined by a term containing itself.
    let mut f = Fx::default();
    let c = f.const_(d.c);
    let dd = f.const_(d.d);
    let eq_term = f.ctor(d.cons, &[c, dd]);
    let is_nil = f.test(d.is_nil, dd);
    let vocab = f.vocab();
    let control = live();
    let mut m = model(&control);
    let nil = m.nil();
    m.constant(d.c, nil).unwrap();
    m.constant_equation(d.d, &vocab, eq_term).unwrap();
    let m = m.finish();
    match run(&live(), &vocab, &m, &[is_nil]) {
        Err(DtOutcome::Refused(Refusal::CyclicValue(_))) => {}
        other => panic!("expected a cyclic-value refusal, got {other:?}"),
    }
}

#[test]
fn refusal_when_a_constant_equation_is_cyclic_through_two_steps() {
    let d = decl();
    // c = d, d = cons(c, nil): the cycle runs through two constants.
    let mut f = Fx::default();
    let c = f.const_(d.c);
    let c_eq = f.const_(d.d); // c = d
    let nil_t = f.ctor(d.nil, &[]);
    let d_eq = f.ctor(d.cons, &[c, nil_t]); // d = cons(c, nil)
    let is_nil = f.test(d.is_nil, c);
    let vocab = f.vocab();
    let control = live();
    let mut m = model(&control);
    m.constant_equation(d.c, &vocab, c_eq).unwrap();
    m.constant_equation(d.d, &vocab, d_eq).unwrap();
    let m = m.finish();
    match run(&live(), &vocab, &m, &[is_nil]) {
        Err(DtOutcome::Refused(Refusal::CyclicValue(_))) => {}
        other => panic!("expected a cyclic-value refusal, got {other:?}"),
    }
}

/// An equation is a closed term of the constant's sort.
#[test]
fn an_open_or_missorted_equation_is_refused() {
    let d = decl();
    let mut f = Fx::default();
    let red = f.ctor(d.red, &[]);
    let open = f.binder(0, 0, d.trees);
    let vocab = f.vocab();
    let control = live();
    let mut m = model(&control);
    assert_eq!(
        m.constant_equation(d.c, &vocab, red),
        Err(BuildError::WrongSort {
            want: d.trees,
            got: d.colors
        })
    );
    assert_eq!(
        m.constant_equation(d.c, &vocab, open),
        Err(BuildError::OpenTerm)
    );
}

#[test]
fn refusal_when_a_match_has_no_matching_case() {
    let d = decl();
    let control = live();
    let mut m = model(&control);
    // c is nil; the match names only the cons constructor, so no case matches.
    let nil = m.nil();
    m.constant(d.c, nil).unwrap();
    let m = m.finish();
    let mut f = Fx::default();
    let c = f.const_(d.c);
    let body = f.bool_(true);
    let mt = f.match_(c, vec![(Some(d.cons), body)]);
    match run(&live(), &f.vocab(), &m, &[mt]) {
        Err(DtOutcome::Refused(Refusal::NoMatchCase(_))) => {}
        other => panic!("expected a no-match-case refusal, got {other:?}"),
    }
}

#[test]
fn a_node_budget_is_incomplete_and_never_an_answer() {
    let d = decl();
    let control = live();
    let mut m = model(&control);
    let red = m.color(d.red);
    m.constant(d.a, red).unwrap();
    let m = m.finish();
    let mut f = Fx::default();
    let a = f.const_(d.a);
    let ta = f.test(d.is_red, a);
    let vocab = f.vocab();
    let mut eval = DtEvaluator::new(decls(), &vocab, &m, &control, 1);
    match eval.run(&[ta]) {
        Err(DtOutcome::Incomplete(_)) => {}
        other => panic!("expected an incomplete budget outcome, got {other:?}"),
    }
}

#[test]
fn a_stop_before_any_evaluation_is_stopped_and_partial() {
    // A control already past its timeout stops on the very first poll.
    let d = decl();
    let control = live();
    let mut m = model(&control);
    let red = m.color(d.red);
    m.constant(d.a, red).unwrap();
    let m = m.finish();
    let mut f = Fx::default();
    let a = f.const_(d.a);
    let ta = f.test(d.is_red, a);
    let control = stopped_after(0);
    assert!(matches!(
        run(&control, &f.vocab(), &m, &[ta]),
        Err(DtOutcome::Stopped(_))
    ));
}

#[test]
fn a_stop_mid_evaluation_is_stopped_and_partial() {
    let d = decl();
    let control = live();
    let mut m = model(&control);
    let red = m.color(d.red);
    m.constant(d.a, red).unwrap();
    let m = m.finish();
    let mut f = Fx::default();
    // A conjunction of 4000 testers is more than a poll interval of evaluated terms.
    let a = f.const_(d.a);
    let mut conj = Vec::new();
    for _ in 0..4000 {
        conj.push(f.test(d.is_red, a));
    }
    let and = f.and(conj);
    let control = stopped_after(1); // stops after the first real poll
    assert!(matches!(
        run(&control, &f.vocab(), &m, &[and]),
        Err(DtOutcome::Stopped(_))
    ));
}

/// Building a model polls the caller's control.
#[test]
fn a_stop_while_a_model_is_built_is_stopped() {
    let d = decl();
    let control = stopped_after(0);
    let mut m = model(&control);
    let mut outcome = Ok(());
    for _ in 0..2 * POLL_INTERVAL {
        if let Err(error) = m.tree(d.nil, &[]) {
            outcome = Err(error);
            break;
        }
    }
    assert!(matches!(outcome, Err(BuildError::Stopped(_))));
}

/// A run after a run that ended in an error starts clean: the second run's answer is the answer
/// of a fresh evaluator.
#[test]
fn a_run_after_an_error_starts_clean() {
    let d = decl();
    let control = live();
    let mut m = model(&control);
    let nil = m.nil();
    let pair = m.cons(nil, nil);
    m.constant(d.c, pair).unwrap();
    let m = m.finish();
    let mut f = Fx::default();
    let c = f.const_(d.c);
    let h = f.binder(0, 0, d.trees);
    let nil_t = f.ctor(d.nil, &[]);
    let body = f.eq(h, nil_t);
    let tail = f.select(d.tl, c);
    let tail_head = f.select(d.hd, tail);
    let missing = f.test(d.is_nil, tail_head);
    let refused = f.and(vec![body, missing]);
    let failing = f.match_(c, vec![(Some(d.cons), refused)]);
    let holding = f.match_(c, vec![(Some(d.cons), body)]);
    let vocab = f.vocab();
    let mut eval = DtEvaluator::new(decls(), &vocab, &m, &control, usize::MAX);
    assert!(matches!(
        eval.run(&[failing]),
        Err(DtOutcome::Refused(Refusal::MissingSelectorValue { .. }))
    ));
    assert_eq!(eval.run(&[holding]), Ok(()));
    let mut budgeted = DtEvaluator::new(decls(), &vocab, &m, &control, 2);
    assert!(matches!(
        budgeted.run(&[holding]),
        Err(DtOutcome::Incomplete(_))
    ));
    assert!(matches!(
        budgeted.run(&[holding]),
        Err(DtOutcome::Incomplete(_))
    ));
}

/// A constructor of a sort that is not a datatype, and a `distinct` of no operand, are refused.
#[test]
fn a_constructor_of_a_non_datatype_sort_and_an_empty_distinct_are_refused() {
    let mut decls = DtDecls::new();
    let items = decls.sort(SortKind::Uninterpreted);
    let bool_sort = decls.bool_sort();
    assert_eq!(
        decls.constructor(items, &[]),
        Err(BuildError::WrongKind(items))
    );
    assert_eq!(
        decls.constructor(bool_sort, &[]),
        Err(BuildError::WrongKind(bool_sort))
    );
    assert_eq!(decls.constructor(Sort(99), &[]), Err(BuildError::Unknown));
    let control = live();
    let mut f = TermBuilder::new(&decls, &control);
    assert_eq!(f.distinct(&[]), Err(BuildError::Arity { want: 1, got: 0 }));
}

/// An equation built over one vocabulary is refused when the run uses another.
#[test]
fn an_equation_of_another_vocabulary_is_refused_at_the_run() {
    let d = decl();
    let mut first = Fx::default();
    let nil = first.ctor(d.nil, &[]);
    let first_vocab = first.vocab();
    let control = live();
    let mut m = model(&control);
    m.constant_equation(d.c, &first_vocab, nil).unwrap();
    let m = m.finish();
    let mut second = Fx::default();
    let c = second.const_(d.c);
    let is_nil = second.test(d.is_nil, c);
    assert_eq!(
        run(&live(), &second.vocab(), &m, &[is_nil]),
        Err(DtOutcome::Refused(Refusal::Foreign))
    );
    assert_eq!(run(&live(), &first_vocab, &m, &[]), Ok(()));
}
