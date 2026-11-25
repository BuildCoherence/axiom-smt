//! Deep and shared values, long equation chains, and wide terms: every one runs on the default
//! test stack in time linear in its size.

use super::test_support::{decl, decls, live, model, run, Fx, Values};
use super::*;

#[test]
fn a_value_two_hundred_thousand_deep_runs_on_a_small_stack() {
    let d = decl();
    let control = live();
    // Build a tree 200,000 constructors deep, as a single model value: a spine of cons, each with
    // a nil head and the previous tree as its tail.
    let mut m = model(&control);
    let nil = m.nil();
    let mut current = nil;
    for _ in 0..200_000 {
        current = m.cons(nil, current);
    }
    m.constant(d.c, current).unwrap();
    let m = m.finish();
    let mut f = Fx::default();
    let c = f.const_(d.c);
    let eq = f.eq(c, c);
    assert!(run(&live(), &f.vocab(), &m, &[eq]).is_ok());
    // The deep value is a cons, so the tester is true and the nil test is false.
    let is_cons = f.test(d.is_cons, c);
    let is_nil = f.test(d.is_nil, c);
    assert!(run(&live(), &f.vocab(), &m, &[is_cons]).is_ok());
    assert_eq!(
        run(&live(), &f.vocab(), &m, &[is_nil]),
        Err(DtOutcome::FalseAssertion(0))
    );
}

/// A 250,000-deep value as the argument of a declared function: the row is found by the value's
/// canonical id, and the value is built, compared, and dropped without recursion.
#[test]
fn a_function_argument_250000_deep_is_looked_up_and_dropped() {
    let d = decl();
    let control = live();
    let mut m = model(&control);
    let nil = m.nil();
    let mut deep = nil;
    for _ in 0..250_000 {
        deep = m.cons(nil, deep);
    }
    m.function(d.f, deep, &[(vec![deep], nil)]).unwrap();
    m.constant(d.c, deep).unwrap();
    m.constant(d.d, nil).unwrap();
    let m = m.finish();
    let mut f = Fx::default();
    let c = f.const_(d.c);
    let dd = f.const_(d.d);
    let applied = f.func(d.f, &[c]);
    let hit = f.eq(applied, dd);
    // The same value rebuilt one constructor at a time from a 250,000-deep term.
    let nil_t = f.ctor(d.nil, &[]);
    let mut rebuilt = nil_t;
    for _ in 0..250_000 {
        rebuilt = f.ctor(d.cons, &[nil_t, rebuilt]);
    }
    let rebuilt_applied = f.func(d.f, &[rebuilt]);
    let rebuilt_hit = f.eq(rebuilt_applied, dd);
    let same = f.eq(rebuilt, c);
    assert!(run(&live(), &f.vocab(), &m, &[hit, rebuilt_hit, same]).is_ok());
    drop(f);
    drop(m);
}

/// v(0) = nil, v(k+1) = cons(v(k), v(k)) for 64 levels: a value of 2^64 tree nodes stored as 65,
/// compared, used as a table row, and rebuilt from a term, in time linear in the 65.
#[test]
fn a_value_shared_64_levels_deep_is_compared_in_linear_time() {
    let d = decl();
    let control = live();
    let mut m = model(&control);
    let mut levels = vec![m.nil()];
    for level in 0..64 {
        let below = levels[level];
        levels.push(m.cons(below, below));
    }
    let top = levels[64];
    m.function(d.f, levels[0], &[(vec![top], top)]).unwrap();
    m.constant(d.c, top).unwrap();
    m.constant(d.d, levels[63]).unwrap();
    let m = m.finish();
    let mut f = Fx::default();
    let c = f.const_(d.c);
    let dd = f.const_(d.d);
    let mut built = f.ctor(d.nil, &[]);
    for _ in 0..64 {
        built = f.ctor(d.cons, &[built, built]);
    }
    let same = f.eq(built, c);
    let applied = f.func(d.f, &[built]);
    let row = f.eq(applied, c);
    let head = f.select(d.hd, c);
    let below = f.eq(head, dd);
    let differ = f.neq(c, dd);
    let distinct = f.distinct(vec![c, dd, head]);
    let not_distinct = f.not_(distinct);
    assert!(run(
        &live(),
        &f.vocab(),
        &m,
        &[same, row, below, differ, not_distinct]
    )
    .is_ok());
}

/// c(0) = nil and c(i) = cons(nil, c(i+1))... a chain of 100,000 constant equations, each
/// naming the next, is resolved on the work stack.
#[test]
fn an_equation_chain_100000_links_long_runs_on_a_small_stack() {
    const LINKS: usize = 100_000;
    let mut decls = DtDecls::new();
    let trees = decls.sort(SortKind::Datatype);
    let nil = decls.constructor(trees, &[]).unwrap();
    let cons = decls.constructor(trees, &[trees, trees]).unwrap();
    let is_cons = decls.tester(cons).unwrap();
    let constants: Vec<Constant> = (0..=LINKS)
        .map(|_| decls.constant(trees).unwrap())
        .collect();
    let terms_control = live();
    let mut t = TermBuilder::new(&decls, &terms_control);
    let nil_t = t.ctor(nil, &[]).unwrap();
    let terms: Vec<Term> = constants
        .iter()
        .map(|&constant| t.constant(constant).unwrap())
        .collect();
    let equations: Vec<Term> = terms[1..]
        .iter()
        .map(|&next| t.ctor(cons, &[nil_t, next]).unwrap())
        .collect();
    let assertion = t.test(is_cons, terms[0]).unwrap();
    let vocab = t.finish();
    let control = live();
    let mut m = DtModelBuilder::new(&decls, &control);
    for (&constant, &equation) in constants.iter().zip(&equations) {
        m.constant_equation(constant, &vocab, equation).unwrap();
    }
    let leaf = m.tree(nil, &[]).unwrap();
    m.constant(constants[LINKS], leaf).unwrap();
    let m = m.finish();
    let mut eval = DtEvaluator::new(&decls, &vocab, &m, &control, usize::MAX);
    assert_eq!(eval.run(&[assertion]), Ok(()));
}

/// A `distinct` of 100,000 operands is decided with one set of canonical ids.
#[test]
fn a_distinct_of_100000_operands_is_linear() {
    const WIDTH: usize = 100_000;
    let d = decl();
    let control = live();
    let mut m = model(&control);
    let nil = m.nil();
    m.constant(d.c, nil).unwrap();
    let m = m.finish();
    let mut f = Fx::default();
    let mut spine = f.ctor(d.nil, &[]);
    let mut operands = Vec::with_capacity(WIDTH);
    for _ in 0..WIDTH {
        operands.push(spine);
        spine = f.ctor(d.cons, &[spine, spine]);
    }
    let distinct = f.distinct(operands.clone());
    operands.push(f.const_(d.c));
    let repeated = f.distinct(operands);
    let not_repeated = f.not_(repeated);
    assert!(run(&live(), &f.vocab(), &m, &[distinct, not_repeated]).is_ok());
}

/// A term 200,000 connectives deep is walked on the work stack.
#[test]
fn a_term_200000_deep_runs_on_a_small_stack() {
    let d = decl();
    let control = live();
    let mut m = model(&control);
    let red = m.color(d.red);
    m.constant(d.a, red).unwrap();
    let m = m.finish();
    let mut f = Fx::default();
    let a = f.const_(d.a);
    let mut term = f.test(d.is_red, a);
    for _ in 0..100_000 {
        let negated = f.not_(term);
        term = f.not_(negated);
    }
    let vocab = f.vocab();
    let mut eval = DtEvaluator::new(decls(), &vocab, &m, &control, usize::MAX);
    assert_eq!(eval.run(&[term]), Ok(()));
}
