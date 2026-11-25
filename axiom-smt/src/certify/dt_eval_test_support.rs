//! The declaration group and helpers shared by the evaluator's test suites.

use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, OnceLock};
use std::time::Duration;

use crate::check_control::CheckControl;
use crate::query::CheckLimits;

use super::*;

/// The standard declaration group: the colors (an enumeration), the trees (a list of trees), a
/// declared sort, their constants, selectors, testers, and three declared functions.
#[derive(Clone, Copy)]
pub(super) struct Decl {
    pub(super) colors: Sort,
    pub(super) trees: Sort,
    pub(super) items: Sort,
    pub(super) red: Ctor,
    pub(super) green: Ctor,
    pub(super) blue: Ctor,
    pub(super) nil: Ctor,
    pub(super) cons: Ctor,
    pub(super) hd: Selector,
    pub(super) tl: Selector,
    pub(super) is_red: Tester,
    pub(super) is_nil: Tester,
    pub(super) is_cons: Tester,
    /// The color constants.
    pub(super) a: Constant,
    pub(super) b: Constant,
    /// The tree constants.
    pub(super) c: Constant,
    pub(super) d: Constant,
    /// A declared-sort constant.
    pub(super) u: Constant,
    /// A function from trees to trees.
    pub(super) f: Function,
    /// A function from colors to colors.
    pub(super) g: Function,
    /// A function from a color and a tree to a color.
    pub(super) h: Function,
}

fn standard() -> &'static (DtDecls, Decl) {
    static STANDARD: OnceLock<(DtDecls, Decl)> = OnceLock::new();
    STANDARD.get_or_init(|| {
        let mut decls = DtDecls::new();
        let colors = decls.sort(SortKind::Datatype);
        let trees = decls.sort(SortKind::Datatype);
        let items = decls.sort(SortKind::Uninterpreted);
        let red = decls.constructor(colors, &[]).unwrap();
        let green = decls.constructor(colors, &[]).unwrap();
        let blue = decls.constructor(colors, &[]).unwrap();
        let nil = decls.constructor(trees, &[]).unwrap();
        let cons = decls.constructor(trees, &[trees, trees]).unwrap();
        let decl = Decl {
            colors,
            trees,
            items,
            red,
            green,
            blue,
            nil,
            cons,
            hd: decls.selector(cons, 0).unwrap(),
            tl: decls.selector(cons, 1).unwrap(),
            is_red: decls.tester(red).unwrap(),
            is_nil: decls.tester(nil).unwrap(),
            is_cons: decls.tester(cons).unwrap(),
            a: decls.constant(colors).unwrap(),
            b: decls.constant(colors).unwrap(),
            c: decls.constant(trees).unwrap(),
            d: decls.constant(trees).unwrap(),
            u: decls.constant(items).unwrap(),
            f: decls.function(&[trees], trees).unwrap(),
            g: decls.function(&[colors], colors).unwrap(),
            h: decls.function(&[colors, trees], colors).unwrap(),
        };
        (decls, decl)
    })
}

pub(super) fn decls() -> &'static DtDecls {
    &standard().0
}

pub(super) fn decl() -> Decl {
    standard().1
}

/// A term builder over the standard declaration group, polling this thread's control that is
/// never stopped.
pub(super) fn terms() -> TermBuilder<'static> {
    thread_local! {
        static LIVE: &'static CheckControl = Box::leak(Box::new(live()));
    }
    TermBuilder::new(decls(), LIVE.with(|control| *control))
}

/// A model builder over the standard declaration group.
pub(super) fn model(control: &CheckControl) -> DtModelBuilder<'_> {
    DtModelBuilder::new(decls(), control)
}

/// Value shorthands over a model builder.
pub(super) trait Values {
    fn color(&mut self, ctor: Ctor) -> Value;
    fn nil(&mut self) -> Value;
    fn cons(&mut self, head: Value, tail: Value) -> Value;
}

impl Values for DtModelBuilder<'_> {
    fn color(&mut self, ctor: Ctor) -> Value {
        self.tree(ctor, &[]).unwrap()
    }
    fn nil(&mut self) -> Value {
        self.tree(decl().nil, &[]).unwrap()
    }
    fn cons(&mut self, head: Value, tail: Value) -> Value {
        self.tree(decl().cons, &[head, tail]).unwrap()
    }
}

/// A control that never stops.
pub(super) fn live() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

/// A control that stops on the (n+1)-th real poll: the clock reports a time past the timeout only
/// after `n` real polls have read it.
pub(super) fn stopped_after(n: usize) -> CheckControl {
    let count = Arc::new(AtomicUsize::new(0));
    CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(Duration::from_millis(1)),
            ..CheckLimits::default()
        },
        move || {
            let seen = count.fetch_add(1, Ordering::SeqCst);
            if seen >= n {
                Duration::from_secs(2)
            } else {
                Duration::from_secs(0)
            }
        },
    )
}

/// Runs the evaluator over the assertions and returns its outcome.
pub(super) fn run(
    control: &CheckControl,
    vocab: &TermVocab,
    model: &DtModel,
    assertions: &[Term],
) -> Result<(), DtOutcome> {
    DtEvaluator::new(decls(), vocab, model, control, 1_000_000_000).run(assertions)
}

/// The term builder of the suites: each method adds one checked term and returns it.
pub(super) struct Fx(pub(super) TermBuilder<'static>);

impl Default for Fx {
    fn default() -> Self {
        Self(terms())
    }
}

impl Fx {
    pub(super) fn const_(&mut self, constant: Constant) -> Term {
        self.0.constant(constant).unwrap()
    }
    pub(super) fn ctor(&mut self, ctor: Ctor, fields: &[Term]) -> Term {
        self.0.ctor(ctor, fields).unwrap()
    }
    pub(super) fn select(&mut self, selector: Selector, argument: Term) -> Term {
        self.0.select(selector, argument).unwrap()
    }
    pub(super) fn test(&mut self, tester: Tester, argument: Term) -> Term {
        self.0.test(tester, argument).unwrap()
    }
    /// A `match` whose cases are a constructor pattern or, for `None`, a catch-all.
    pub(super) fn match_(&mut self, value: Term, cases: Vec<(Option<Ctor>, Term)>) -> Term {
        let cases: Vec<_> = cases
            .into_iter()
            .map(|(ctor, body)| (ctor.map_or(Pattern::CatchAll, Pattern::Ctor), body))
            .collect();
        self.0.match_(value, &cases).unwrap()
    }
    pub(super) fn func(&mut self, function: Function, arguments: &[Term]) -> Term {
        self.0.apply(function, arguments).unwrap()
    }
    pub(super) fn ite(&mut self, condition: Term, then: Term, otherwise: Term) -> Term {
        self.0.ite(condition, then, otherwise).unwrap()
    }
    pub(super) fn eq(&mut self, left: Term, right: Term) -> Term {
        self.0.eq(left, right).unwrap()
    }
    pub(super) fn neq(&mut self, left: Term, right: Term) -> Term {
        let eq = self.eq(left, right);
        self.not_(eq)
    }
    pub(super) fn distinct(&mut self, terms: Vec<Term>) -> Term {
        self.0.distinct(&terms).unwrap()
    }
    pub(super) fn not_(&mut self, operand: Term) -> Term {
        self.0.not(operand).unwrap()
    }
    pub(super) fn and(&mut self, operands: Vec<Term>) -> Term {
        self.0.and(&operands).unwrap()
    }
    pub(super) fn or(&mut self, operands: Vec<Term>) -> Term {
        self.0.or(&operands).unwrap()
    }
    pub(super) fn implies(&mut self, left: Term, right: Term) -> Term {
        self.0.implies(left, right).unwrap()
    }
    pub(super) fn xor(&mut self, left: Term, right: Term) -> Term {
        self.0.xor(left, right).unwrap()
    }
    pub(super) fn bool_(&mut self, value: bool) -> Term {
        self.0.bool(value).unwrap()
    }
    pub(super) fn binder(&mut self, depth: usize, index: usize, sort: Sort) -> Term {
        self.0.binder(depth, index, sort).unwrap()
    }
    pub(super) fn vocab(&self) -> TermVocab {
        self.0.vocab().clone()
    }
}
