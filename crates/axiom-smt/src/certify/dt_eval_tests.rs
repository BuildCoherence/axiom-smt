//! Hand-checked truth values of the independent datatype evaluator.

use super::test_support::{decl, live, model, run, Fx, Values};
use super::*;

#[test]
fn tester_is_true_on_its_constructor() {
    let d = decl();
    let control = live();
    let mut m = model(&control);
    let red = m.color(d.red);
    m.constant(d.a, red).unwrap();
    let m = m.finish();
    let mut f = Fx::default();
    let a = f.const_(d.a);
    let is_red = f.test(d.is_red, a);
    assert!(run(&live(), &f.vocab(), &m, &[is_red]).is_ok());
}

/// Also catches the defect of a tester that is true on any constructor of the same datatype.
#[test]
fn tester_is_false_on_another_constructor() {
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

#[test]
fn selector_on_its_own_constructor_gives_the_field() {
    let d = decl();
    let control = live();
    let mut m = model(&control);
    let leaf = m.nil();
    let pair = m.cons(leaf, leaf);
    m.constant(d.c, pair).unwrap();
    m.constant(d.d, leaf).unwrap();
    let m = m.finish();
    let mut f = Fx::default();
    let c = f.const_(d.c);
    let dd = f.const_(d.d);
    let hd_c = f.select(d.hd, c);
    let eq = f.eq(hd_c, dd);
    assert!(run(&live(), &f.vocab(), &m, &[eq]).is_ok());
}

#[test]
fn selector_on_another_constructor_reads_the_model_table() {
    let d = decl();
    let control = live();
    let mut m = model(&control);
    let leaf = m.nil();
    m.selector(d.hd, leaf, &[]).unwrap();
    m.constant(d.c, leaf).unwrap();
    m.constant(d.d, leaf).unwrap();
    let m = m.finish();
    let mut f = Fx::default();
    let c = f.const_(d.c);
    let dd = f.const_(d.d);
    let hd_c = f.select(d.hd, c);
    let eq = f.eq(hd_c, dd);
    assert!(run(&live(), &f.vocab(), &m, &[eq]).is_ok());
}

#[test]
fn match_takes_the_first_matching_case() {
    let d = decl();
    let control = live();
    let mut m = model(&control);
    let red = m.color(d.red);
    let green = m.color(d.green);
    m.constant(d.a, green).unwrap();
    m.constant(d.b, red).unwrap();
    let m = m.finish();
    let mut f = Fx::default();
    let a = f.const_(d.a);
    let b = f.const_(d.b);
    let first = f.bool_(true);
    let second = f.bool_(false);
    // a is green, so the green case (listed second) matches and the value is false.
    let mt = f.match_(a, vec![(Some(d.red), first), (Some(d.green), second)]);
    assert_eq!(
        run(&live(), &f.vocab(), &m, &[mt]),
        Err(DtOutcome::FalseAssertion(0))
    );
    // b is red; with red listed second, the red case matches and the value is false.
    let mt2 = f.match_(b, vec![(Some(d.green), first), (Some(d.red), second)]);
    assert_eq!(
        run(&live(), &f.vocab(), &m, &[mt2]),
        Err(DtOutcome::FalseAssertion(0))
    );
}

#[test]
fn match_catchall_binds_the_whole_value() {
    let d = decl();
    let control = live();
    let mut m = model(&control);
    let green = m.color(d.green);
    let red = m.color(d.red);
    m.constant(d.a, green).unwrap();
    m.constant(d.b, red).unwrap();
    let m = m.finish();
    let mut f = Fx::default();
    let a = f.const_(d.a);
    let b = f.const_(d.b);
    let binder0 = f.binder(0, 0, d.colors);
    // The catch-all binds the whole value; equating it to a's own value is true.
    let body = f.eq(binder0, a);
    let mt = f.match_(a, vec![(None, body)]);
    assert!(run(&live(), &f.vocab(), &m, &[mt]).is_ok());
    // Equating the bound whole value to a different value is false.
    let body2 = f.eq(binder0, b);
    let mt2 = f.match_(a, vec![(None, body2)]);
    assert_eq!(
        run(&live(), &f.vocab(), &m, &[mt2]),
        Err(DtOutcome::FalseAssertion(0))
    );
}

#[test]
fn structural_equality_of_two_trees() {
    let d = decl();
    let control = live();
    let mut m = model(&control);
    let nil = m.nil();
    let other = m.cons(nil, nil);
    m.constant(d.c, nil).unwrap();
    m.constant(d.d, other).unwrap();
    let m = m.finish();
    let mut f = Fx::default();
    let c = f.const_(d.c);
    let dd = f.const_(d.d);
    let nil_t = f.ctor(d.nil, &[]);
    let t1 = f.ctor(d.cons, &[c, nil_t]);
    let t2 = f.ctor(d.cons, &[c, nil_t]);
    let eq_true = f.eq(t1, t2);
    assert!(run(&live(), &f.vocab(), &m, &[eq_true]).is_ok());
    let t3 = f.ctor(d.cons, &[dd, nil_t]);
    let eq_false = f.eq(t1, t3);
    assert_eq!(
        run(&live(), &f.vocab(), &m, &[eq_false]),
        Err(DtOutcome::FalseAssertion(0))
    );
}

#[test]
fn constructor_injectivity() {
    let d = decl();
    let control = live();
    let mut m = model(&control);
    let nil = m.nil();
    let other = m.cons(nil, nil);
    m.constant(d.c, nil).unwrap();
    m.constant(d.d, other).unwrap();
    let m = m.finish();
    let mut f = Fx::default();
    let c = f.const_(d.c);
    let dd = f.const_(d.d);
    // cons(c,d) = cons(c,d) holds; cons(c,d) = cons(d,c) does not, since the first fields differ.
    let lhs = f.ctor(d.cons, &[c, dd]);
    let rhs = f.ctor(d.cons, &[c, dd]);
    let eq_same = f.eq(lhs, rhs);
    assert!(run(&live(), &f.vocab(), &m, &[eq_same]).is_ok());
    let rhs2 = f.ctor(d.cons, &[dd, c]);
    let eq_diff = f.eq(lhs, rhs2);
    assert_eq!(
        run(&live(), &f.vocab(), &m, &[eq_diff]),
        Err(DtOutcome::FalseAssertion(0))
    );
}

#[test]
fn ite_selects_by_its_condition() {
    let d = decl();
    let control = live();
    let mut m = model(&control);
    let red = m.color(d.red);
    let green = m.color(d.green);
    m.constant(d.a, red).unwrap();
    m.constant(d.b, green).unwrap();
    let m = m.finish();
    let mut f = Fx::default();
    let a = f.const_(d.a);
    let b = f.const_(d.b);
    let cond = f.test(d.is_red, a);
    let ite_true = f.ite(cond, a, b);
    let eq_true = f.eq(ite_true, a);
    // cond is true, so the result is a (= red); equating it to a is true.
    assert!(run(&live(), &f.vocab(), &m, &[eq_true]).is_ok());
    let cond2 = f.test(d.is_red, b);
    let ite_false = f.ite(cond2, a, b);
    let eq_false = f.eq(ite_false, a);
    // cond2 is false, so the result is b (= green); equating it to a is false.
    assert_eq!(
        run(&live(), &f.vocab(), &m, &[eq_false]),
        Err(DtOutcome::FalseAssertion(0))
    );
}

#[test]
fn boolean_connectives() {
    let d = decl();
    let control = live();
    let mut m = model(&control);
    let red = m.color(d.red);
    let green = m.color(d.green);
    m.constant(d.a, red).unwrap();
    m.constant(d.b, green).unwrap();
    let m = m.finish();
    let mut f = Fx::default();
    let a = f.const_(d.a);
    let b = f.const_(d.b);
    let ta = f.test(d.is_red, a); // true
    let tb = f.test(d.is_red, b); // false
    let and_tt = f.and(vec![ta, ta]);
    let and_tf = f.and(vec![ta, tb]);
    let or_tf = f.or(vec![ta, tb]);
    let or_ff = f.or(vec![tb, tb]);
    let not_f = f.not_(tb);
    let not_t = f.not_(ta);
    let imp_ft = f.implies(tb, ta);
    let imp_tf = f.implies(ta, tb);
    let imp_tt = f.implies(ta, ta);
    let xor_tf = f.xor(ta, tb);
    let xor_tt = f.xor(ta, ta);
    let and_empty = f.and(vec![]);
    let or_empty = f.or(vec![]);
    let vocab = f.vocab();
    let false_ = Err(DtOutcome::FalseAssertion(0));
    assert!(run(&live(), &vocab, &m, &[and_tt]).is_ok());
    assert_eq!(run(&live(), &vocab, &m, &[and_tf]), false_);
    assert!(run(&live(), &vocab, &m, &[or_tf]).is_ok());
    assert_eq!(run(&live(), &vocab, &m, &[or_ff]), false_);
    assert!(run(&live(), &vocab, &m, &[not_f]).is_ok());
    assert_eq!(run(&live(), &vocab, &m, &[not_t]), false_);
    assert!(run(&live(), &vocab, &m, &[imp_ft]).is_ok());
    assert_eq!(run(&live(), &vocab, &m, &[imp_tf]), false_);
    assert!(run(&live(), &vocab, &m, &[imp_tt]).is_ok());
    assert!(run(&live(), &vocab, &m, &[xor_tf]).is_ok());
    assert_eq!(run(&live(), &vocab, &m, &[xor_tt]), false_);
    assert!(run(&live(), &vocab, &m, &[and_empty]).is_ok());
    assert_eq!(run(&live(), &vocab, &m, &[or_empty]), false_);
}

#[test]
fn distinct_of_equal_values_is_false() {
    let d = decl();
    let control = live();
    let mut f = Fx::default();
    let a = f.const_(d.a);
    let b = f.const_(d.b);
    let distinct2 = f.distinct(vec![a, b]);
    // a and b are both red, so the pair is not distinct.
    let mut m = model(&control);
    let red = m.color(d.red);
    m.constant(d.a, red).unwrap();
    m.constant(d.b, red).unwrap();
    let m_dup = m.finish();
    assert_eq!(
        run(&live(), &f.vocab(), &m_dup, &[distinct2]),
        Err(DtOutcome::FalseAssertion(0))
    );
    // a red and a green are distinct.
    let mut m = model(&control);
    let red = m.color(d.red);
    let green = m.color(d.green);
    m.constant(d.a, red).unwrap();
    m.constant(d.b, green).unwrap();
    let m_two = m.finish();
    assert!(run(&live(), &f.vocab(), &m_two, &[distinct2]).is_ok());
}

#[test]
fn a_function_over_datatypes_reads_its_table() {
    let d = decl();
    let control = live();
    let mut m = model(&control);
    let nil = m.nil();
    let other = m.cons(nil, nil);
    m.constant(d.c, nil).unwrap();
    m.constant(d.d, other).unwrap();
    // f maps c's value (nil) to d's value; f(c) = d.
    m.function(d.f, other, &[(vec![nil], other)]).unwrap();
    let m = m.finish();
    let mut f = Fx::default();
    let c = f.const_(d.c);
    let dd = f.const_(d.d);
    let fc = f.func(d.f, &[c]);
    let eq = f.eq(fc, dd);
    assert!(run(&live(), &f.vocab(), &m, &[eq]).is_ok());
}

/// The model behind the row-hit tests: `g` over the colors, default green, the row red to red.
fn row_hit_model(control: &CheckControl) -> DtModel {
    let d = decl();
    let mut m = model(control);
    let red = m.color(d.red);
    let green = m.color(d.green);
    m.function(d.g, green, &[(vec![red], red)]).unwrap();
    m.constant(d.a, red).unwrap();
    m.constant(d.b, green).unwrap();
    m.finish()
}

#[test]
fn a_function_table_row_hits_a_constructed_argument() {
    let d = decl();
    let control = live();
    let m = row_hit_model(&control);
    let mut f = Fx::default();
    // (g (red)) = (red): the argument is a freshly built value, structurally equal to the row's
    // argument, so the row, not the default, decides.
    let arg = f.ctor(d.red, &[]);
    let rhs = f.ctor(d.red, &[]);
    let g_app = f.func(d.g, &[arg]);
    let eq = f.eq(g_app, rhs);
    assert!(run(&live(), &f.vocab(), &m, &[eq]).is_ok());
}

#[test]
fn a_function_table_miss_keeps_the_default_on_a_constructed_argument() {
    let d = decl();
    let control = live();
    let m = row_hit_model(&control);
    let mut f = Fx::default();
    // (g (red)) = (green) is false in that model: the row gives red, so the default must not be
    // reached.
    let arg = f.ctor(d.red, &[]);
    let rhs = f.ctor(d.green, &[]);
    let g_app = f.func(d.g, &[arg]);
    let eq = f.eq(g_app, rhs);
    assert_eq!(
        run(&live(), &f.vocab(), &m, &[eq]),
        Err(DtOutcome::FalseAssertion(0))
    );
}

#[test]
fn a_function_table_row_hits_a_two_level_constructed_argument() {
    let d = decl();
    let control = live();
    let mut m = model(&control);
    let nil = m.nil();
    let pair = m.cons(nil, nil);
    let deep = m.cons(pair, nil);
    m.function(d.f, pair, &[(vec![deep], nil)]).unwrap();
    m.constant(d.c, nil).unwrap();
    m.constant(d.d, pair).unwrap();
    let m = m.finish();
    let mut f = Fx::default();
    let c = f.const_(d.c);
    let inner = f.ctor(d.cons, &[c, c]);
    let arg = f.ctor(d.cons, &[inner, c]);
    let f_app = f.func(d.f, &[arg]);
    let eq = f.eq(f_app, c);
    assert!(run(&live(), &f.vocab(), &m, &[eq]).is_ok());
}

#[test]
fn a_selector_table_row_hits_a_constructed_argument() {
    let d = decl();
    let control = live();
    let mut m = model(&control);
    let nil = m.nil();
    let pair = m.cons(nil, nil);
    // `hd` on a value of another constructor (the nil): the row nil to pair, default nil.
    m.selector(d.hd, nil, &[(nil, pair)]).unwrap();
    m.constant(d.c, nil).unwrap();
    m.constant(d.d, pair).unwrap();
    let m = m.finish();
    let mut f = Fx::default();
    let c = f.const_(d.c);
    let arg = f.ctor(d.nil, &[]);
    let rhs = f.ctor(d.cons, &[c, c]);
    let hd_arg = f.select(d.hd, arg);
    let eq = f.eq(hd_arg, rhs);
    assert!(run(&live(), &f.vocab(), &m, &[eq]).is_ok());
}

#[test]
fn checked_constructors_build_a_runnable_model() {
    let mut decls = DtDecls::new();
    let colors = decls.sort(SortKind::Datatype);
    let trees = decls.sort(SortKind::Datatype);
    let red = decls.constructor(colors, &[]).unwrap();
    let nil = decls.constructor(trees, &[]).unwrap();
    let cons = decls.constructor(trees, &[colors, trees]).unwrap();
    let hd = decls.selector(cons, 0).unwrap();
    let is_red = decls.tester(red).unwrap();
    let a = decls.constant(colors).unwrap();
    let b = decls.constant(trees).unwrap();
    let control = live();
    let mut m = DtModelBuilder::new(&decls, &control);
    let v_red = m.tree(red, &[]).unwrap();
    let v_nil = m.tree(nil, &[]).unwrap();
    m.constant(a, v_red).unwrap();
    m.constant(b, v_nil).unwrap();
    m.selector(hd, v_red, &[(v_nil, v_red)]).unwrap();
    let m = m.finish();
    let mut f = TermBuilder::new(&decls, &control);
    let a = f.constant(a).unwrap();
    let b = f.constant(b).unwrap();
    let test_a = f.test(is_red, a).unwrap();
    let sel_b = f.select(hd, b).unwrap();
    let eq = f.eq(sel_b, a).unwrap();
    let vocab = f.finish();
    let mut eval = DtEvaluator::new(&decls, &vocab, &m, &control, 1_000_000_000);
    assert!(eval.run(&[test_a]).is_ok());
    assert!(eval.run(&[eq]).is_ok());
}

/// The selector guard idiom on a model without a table for the selector on other constructors:
/// the branch the condition does not take is never evaluated.
#[test]
fn the_selector_guard_idiom_needs_no_wrong_constructor_table() {
    let d = decl();
    let control = live();
    let mut m = model(&control);
    let nil = m.nil();
    m.constant(d.c, nil).unwrap();
    m.constant(d.d, nil).unwrap();
    let m = m.finish();
    let mut f = Fx::default();
    let l = f.const_(d.c);
    let x = f.const_(d.d);
    let guard = f.test(d.is_cons, l);
    let head = f.select(d.hd, l);
    let nil_t = f.ctor(d.nil, &[]);
    // (= (ite ((_ is cons) l) (hd l) nil) x), (and ((_ is cons) l) ...) under not,
    // (or (not ((_ is cons) l)) ...), and (=> ((_ is cons) l) ...).
    let ite = f.ite(guard, head, nil_t);
    let ite_eq = f.eq(ite, x);
    let head_eq = f.eq(head, x);
    let and = f.and(vec![guard, head_eq]);
    let not_and = f.not_(and);
    let unguarded = f.not_(guard);
    let or = f.or(vec![unguarded, head_eq]);
    let implies = f.implies(guard, head_eq);
    let vocab = f.vocab();
    assert!(run(&live(), &vocab, &m, &[ite_eq, not_and, or, implies]).is_ok());
    // Without the guard the selector is evaluated and the missing table is a refusal.
    assert!(matches!(
        run(&live(), &vocab, &m, &[head_eq]),
        Err(DtOutcome::Refused(Refusal::MissingSelectorValue { .. }))
    ));
}

/// D = A | B; f has default B and the row A -> A; (= (f A) A) holds: the constructed A is the
/// row's argument by structure, whatever node built it.
#[test]
fn a_function_row_matches_a_constructed_argument_by_value() {
    let mut decls = DtDecls::new();
    let sort = decls.sort(SortKind::Datatype);
    let a = decls.constructor(sort, &[]).unwrap();
    let b = decls.constructor(sort, &[]).unwrap();
    let f = decls.function(&[sort], sort).unwrap();
    let control = live();
    let mut m = DtModelBuilder::new(&decls, &control);
    let value_a = m.tree(a, &[]).unwrap();
    let value_b = m.tree(b, &[]).unwrap();
    m.function(f, value_b, &[(vec![value_a], value_a)]).unwrap();
    let m = m.finish();
    let mut t = TermBuilder::new(&decls, &control);
    let term_a = t.ctor(a, &[]).unwrap();
    let applied = t.apply(f, &[term_a]).unwrap();
    let again = t.ctor(a, &[]).unwrap();
    let eq = t.eq(applied, again).unwrap();
    let vocab = t.finish();
    let mut eval = DtEvaluator::new(&decls, &vocab, &m, &control, usize::MAX);
    assert_eq!(eval.run(&[eq]), Ok(()));
}

/// A function of two arguments matches its rows on the ordered argument values.
#[test]
fn a_function_of_two_arguments_matches_rows_in_order() {
    let d = decl();
    let control = live();
    let mut m = model(&control);
    let red = m.color(d.red);
    let green = m.color(d.green);
    let blue = m.color(d.blue);
    let nil = m.nil();
    let pair = m.cons(nil, nil);
    m.function(
        d.h,
        blue,
        &[(vec![red, nil], green), (vec![green, pair], red)],
    )
    .unwrap();
    m.constant(d.a, red).unwrap();
    m.constant(d.c, nil).unwrap();
    let m = m.finish();
    let mut f = Fx::default();
    let a = f.const_(d.a);
    let c = f.const_(d.c);
    let green_t = f.ctor(d.green, &[]);
    let blue_t = f.ctor(d.blue, &[]);
    let hit = f.func(d.h, &[a, c]);
    let hit_eq = f.eq(hit, green_t);
    let pair_t = f.ctor(d.cons, &[c, c]);
    let swapped = f.func(d.h, &[a, pair_t]);
    let miss_eq = f.eq(swapped, blue_t);
    assert!(run(&live(), &f.vocab(), &m, &[hit_eq, miss_eq]).is_ok());
}

/// Declared-sort values are equal exactly when their ordinals are.
#[test]
fn declared_sort_values_compare_by_ordinal() {
    let d = decl();
    let control = live();
    let mut m = model(&control);
    let first = m.uninterp(d.items, 0).unwrap();
    m.constant(d.u, first).unwrap();
    let m = m.finish();
    let mut f = Fx::default();
    let u = f.const_(d.u);
    let zero = f.0.uninterp(d.items, 0).unwrap();
    let one = f.0.uninterp(d.items, 1).unwrap();
    let same = f.eq(u, zero);
    let other = f.neq(u, one);
    assert!(run(&live(), &f.vocab(), &m, &[same, other]).is_ok());
}
