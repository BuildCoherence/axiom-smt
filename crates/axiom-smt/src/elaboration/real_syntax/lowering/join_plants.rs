//! The checked answers the join gives on small scripts, one per form it
//! builds, and the checks that keep a broken join, a changed model, a
//! dropped premise or a violated assumption from a checked answer.

use std::io::Cursor;
use std::rc::Rc;

use crate::check_control::CheckControl;
#[cfg(feature = "certify")]
use crate::engine::ir::IrArena;
#[cfg(feature = "certify")]
use crate::exact::ExactRational;
use crate::query::CheckLimits;
#[cfg(feature = "certify")]
use crate::term::Context;

use super::decide;
#[cfg(feature = "certify")]
use crate::certify::real_eval::RealLimits;
use crate::engine::theory::lra::graph::Gate;
use crate::engine::theory::lra::join::{join, Decision};
#[cfg(feature = "certify")]
use crate::engine::theory::lra::original::{DeclaredConstant, OriginalProblem};
#[cfg(feature = "certify")]
use crate::engine::theory::lra::pipeline::{sat_answer, Answer};

pub(super) const PRELUDE: &str = "(set-logic QF_LRA)(declare-const x Real)(declare-const y Real)\
    (declare-const z Real)(declare-const p Bool)(declare-const q Bool)";

/// One script per form, with the answer both reference solvers give it.
pub(super) const KNOWN: &[(&str, bool)] = &[
    ("(assert (distinct x y z))", true),
    ("(assert (not (distinct x y z)))", true),
    ("(assert (= x 0))(assert (= y 1))(assert (= z 2))(assert (not (distinct x y z)))", false),
    ("(declare-const w Real)(assert (distinct x y z w))", true),
    ("(declare-const w Real)(assert (not (distinct x y z w)))", true),
    ("(declare-const w Real)(assert (= x w))(assert (distinct x y z w))", false),
    ("(assert (distinct x y x))", false),
    ("(assert (distinct x 1 1.0))", false),
    ("(assert (distinct 1 2 3))", true),
    ("(assert (not (distinct x y x)))", true),
    ("(assert (ite (distinct x y z 3) p (not p)))", true),
    ("(assert (ite p (distinct x y z 3) (distinct x y z 4 5)))", true),
    ("(assert (! (distinct x y z 3 4) :named d))", true),
    ("(assert (= x z))(assert (let ((a x) (b y)) (distinct a b z 3 4)))", false),
    ("(define-fun d ((a Real) (b Real) (c Real) (e Real)) Bool (distinct a b c e))(assert (d x y z 3))(assert (d x z y 4))", true),

    // An n-ary conjunction keeps every conjunct.
    ("(assert (and (> x 0) (< x 5) (> x 10)))", false),
    ("(assert (and (> x 0) (< x 5) (> x 3)))", true),
    // An n-ary disjunction keeps every disjunct.
    (
        "(assert (or (< x 0) (> x 10) (= x 5)))(assert (> x 0))(assert (< x 10))",
        true,
    ),
    (
        "(assert (or (< x 0) (> x 10) (= x 5)))(assert (> x 0))(assert (< x 4))",
        false,
    ),
    // Each relation, both ways.
    (
        "(assert (<= x 1))(assert (>= x 1))(assert (distinct x 1))",
        false,
    ),
    ("(assert (< x 1))(assert (> x 0))", true),
    ("(assert (< x 1))(assert (> x 1))", false),
    ("(assert (<= x 1))(assert (>= x 1))", true),
    // A chain is every adjacent pair.
    ("(assert (< x y z))(assert (> x z))", false),
    ("(assert (< x y z))(assert (> z x))", true),
    // Arithmetic: subtraction, negation, scales, division.
    (
        "(assert (= (- x y) 3))(assert (= y 2))(assert (distinct x 5))",
        false,
    ),
    ("(assert (= (- x) 3))(assert (> x (- 2)))", false),
    ("(assert (= (- x) 3))(assert (> x (- 4)))", true),
    (
        "(assert (= (* 2 x) 3))(assert (= (/ y 2) x))(assert (= y 3))",
        true,
    ),
    (
        "(assert (= (* 2 x) 3))(assert (= (/ y 2) x))(assert (> y 3))",
        false,
    ),
    (
        "(assert (> (+ x y z) 6))(assert (<= x 1))(assert (<= y 2))(assert (<= z 3))",
        false,
    ),
    // Boolean structure: constants, =, distinct, xor, =>, ite.
    ("(assert (= p (> x 1)))(assert p)(assert (< x 1))", false),
    (
        "(assert (= p (> x 1)))(assert (not p))(assert (< x 1))",
        true,
    ),
    ("(assert (distinct p q))(assert (= p q))", false),
    (
        "(assert (xor p q))(assert p)(assert (=> q (> x 0)))(assert (< x 0))",
        true,
    ),
    ("(assert (=> p (> x 2)))(assert p)(assert (< x 2))", false),
    // `=>` associates to the right.
    (
        "(assert (=> p q (> x 2)))(assert p)(assert q)(assert (< x 2))",
        false,
    ),
    (
        "(assert (=> p q (> x 2)))(assert p)(assert (not q))(assert (< x 2))",
        true,
    ),
    ("(assert (ite p (> x 2) (< x 0)))(assert (= x 1))", false),
    ("(assert (ite p (> x 2) (< x 0)))(assert (= x 3))", true),
    (
        "(assert (ite (> x 0) p q))(assert (not p))(assert (not q))",
        false,
    ),
    // One equality in both orders, a shared atom, Boolean literals.
    ("(assert (= x y))(assert (not (= y x)))", false),
    ("(assert (= x y))(assert (= y x))(assert (> x 1))", true),
    (
        "(assert (< x 1))(assert (or (< x 1) p))(assert (not p))(assert (> x 2))",
        false,
    ),
    (
        "(assert (or (< x 1) false))(assert (and true (> x 0)))",
        true,
    ),
    (
        "(assert (or (< x 1) false))(assert (and false (> x 0)))",
        false,
    ),
    // A real `ite` under a Boolean literal is its selected branch.
    ("(assert (= (ite true x y) 3))(assert (= x 2))", false),
    ("(assert (= (ite false x y) 3))(assert (= x 2))", true),
    // Definitions and lets.
    (
        "(define-fun m ((a Real) (b Real)) Real (+ a b))(assert (= (m x y) 4))\
      (assert (= x y))(assert (distinct x 2))",
        false,
    ),
    ("(assert (let ((w (+ x 1))) (and (> w 2) (< w 3))))", true),
];

fn decision(body: &str) -> Decision {
    let script = format!("{PRELUDE}{body}(check-sat)");
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    decide(&mut Cursor::new(script.as_bytes()), control, usize::MAX)
}

#[test]
fn an_unexpanded_nary_real_distinct_is_refused() {
    use crate::engine::hash::FxHashMap;
    use crate::engine::ir::IrArena;
    use crate::engine::theory::lra::join::JoinRefusal;
    use crate::term::Context;
    let mut context = Context::new();
    let mut arena = IrArena::try_new(context.bool_sort()).unwrap();
    let sort = arena.intern_real_sort(&mut context).unwrap();
    let variables: Vec<_> = ["x", "y", "z"]
        .iter()
        .map(|name| {
            let declaration = context.declare(name, &[], sort).unwrap();
            arena.intern_real_variable(&context, declaration).unwrap()
        })
        .collect();
    let root = arena.intern_real_distinct(&variables).unwrap();
    let frozen = arena.freeze_real_problem(&[root]).unwrap();
    let indices: FxHashMap<_, _> = variables.iter().copied().zip(0..).collect();
    assert!(matches!(join(&mut arena, &[root], &indices, &frozen,
        &CheckControl::new(&CheckLimits::default())).unwrap(), Err(JoinRefusal::NaryRealDistinct(found)) if found == root));
}

#[cfg(feature = "certify")]
#[test]
fn every_form_gets_its_checked_answer() {
    for &(body, sat) in KNOWN {
        let decision = decision(body);
        let checked = if sat {
            matches!(decision, Decision::CheckedSat)
        } else {
            matches!(decision, Decision::CheckedUnsat)
        };
        assert!(checked, "{body}: expected sat {sat}, got {decision:?}");
    }
}

/// Every value of the model matters: one changed value fails an equality.
#[test]
fn an_exact_model_is_checked_sat() {
    let decision = decision("(assert (= x 3))(assert (= (+ x y) 7))(assert (= z (- y x)))");
    assert!(matches!(decision, Decision::CheckedSat), "{decision:?}");
}

/// A Boolean constant's value is read from the search's model.
#[test]
fn a_boolean_model_value_is_read_from_the_search() {
    for body in [
        "(assert p)(assert (=> p (> x 1)))",
        "(assert (not p))(assert (=> (not p) (> x 1)))",
    ] {
        let decision = decision(body);
        assert!(
            matches!(decision, Decision::CheckedSat),
            "{body}: {decision:?}"
        );
    }
}

/// A verdict whose assertions all hold and whose assumption is false is not
/// `CheckedSat`, whatever its first false root says.
#[cfg(feature = "certify")]
#[test]
fn a_verdict_with_a_false_assumption_is_not_checked_sat() {
    use crate::certify::real_eval::{RealEvaluation, RealModel, RealVerdict};
    let verdict = RealVerdict {
        assertions: Box::new([true]),
        assumptions: Box::new([false]),
        first_false: None,
    };
    let model = RealModel {
        symbols: Box::new([]),
        values: Box::new([]),
        symbol_values: Box::new([]),
        interpretations: Box::new([]),
        exceptional: Box::new([]),
    };
    let answer = sat_answer(RealEvaluation::Decided(verdict), model);
    assert!(matches!(answer, Answer::Rejected(_)), "{answer:?}");
}

/// A model that satisfies every assertion and violates an assumption is not
/// `CheckedSat`.
#[cfg(feature = "certify")]
#[test]
fn a_model_violating_an_assumption_is_not_checked_sat() {
    let mut context = Context::new();
    let boolean = context.bool_sort();
    let mut arena = IrArena::try_new(boolean).unwrap();
    let real = arena.intern_real_sort(&mut context).unwrap();
    let declaration = context.declare("x", &[], real).unwrap();
    let x = arena.intern_real_variable(&context, declaration).unwrap();
    let zero = arena
        .intern_real_constant(real, ExactRational::parse("0").unwrap())
        .unwrap();
    let five = arena
        .intern_real_constant(real, ExactRational::parse("5").unwrap())
        .unwrap();
    let assertion = arena
        .intern_real_compare(crate::engine::ir::RealComparison::Gt, x, zero)
        .unwrap();
    let assumption = arena
        .intern_real_compare(crate::engine::ir::RealComparison::Gt, x, five)
        .unwrap();
    let control = CheckControl::new(&CheckLimits::default());
    let constants = [DeclaredConstant {
        name: "x".into(),
        node: x,
        sort: real,
    }];
    let originals = OriginalProblem::capture(
        &arena,
        &constants,
        &[assertion],
        &[assumption],
        real,
        boolean,
        &control,
    )
    .unwrap();
    let model = originals
        .model(&[x], &[ExactRational::parse("1").unwrap()], &[], &control)
        .unwrap();
    let evaluation = originals.evaluate(&model, &RealLimits::unbounded(), &control);
    let answer = sat_answer(evaluation, model);
    assert!(matches!(answer, Answer::Rejected(_)), "{answer:?}");
}

/// A formula nested twenty thousand deep, in Boolean structure and in a
/// real sum (the shape of the temporal planning files, thousands deep),
/// decides on a small thread stack: no phase recurses on depth.
#[test]
fn a_deeply_nested_formula_decides_on_a_small_stack() {
    let depth = 20_000;
    let mut body = String::from("(assert ");
    for _ in 0..depth {
        body.push_str("(and (> x 0) (or (< x 7) ");
    }
    body.push_str("(< x 5)");
    body.push_str(&"))".repeat(depth));
    body.push_str(")(assert (< ");
    body.push_str(&"(+ y ".repeat(depth));
    body.push('1');
    body.push_str(&")".repeat(depth));
    body.push_str(" 0))");
    let decision = std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(move || format!("{:?}", decision(&body)))
        .unwrap()
        .join()
        .unwrap();
    assert_eq!(decision, "CheckedSat");
}

/// Boolean `=`, `distinct` and `ite` freeze as one atom each; the checked
/// path's source table reads each as one gate of the graph over its Boolean
/// arguments, admitted by the certifier's gate rule, never as an
/// arithmetic atom of the plugin.
#[test]
fn boolean_equal_distinct_and_ite_are_gates_of_the_source_table() {
    use crate::elaboration::real_syntax::lowering::pipe::{read, run};
    use crate::elaboration::real_syntax::lowering::Breakage;
    use crate::elaboration::real_syntax::RealSyntaxSort;
    use crate::engine::hash::FxHashMap;
    use crate::engine::ir::AtomKind;
    for (body, gate, arithmetic) in [
        ("(= p q)", Gate::Equal(0, 1), 0),
        ("(distinct p q)", Gate::Distinct(0, 1), 0),
        ("(ite p q (> x 0))", Gate::Ite(0, 1, 2), 1),
    ] {
        let script = format!("{PRELUDE}(assert {body})");
        let control = CheckControl::new(&CheckLimits::default());
        let parsed = read(&mut Cursor::new(script.as_bytes()), &control).unwrap();
        let (_context, mut arena, lowered, frozen) =
            run(&parsed, &control, 1_000, Breakage::Faithful).unwrap();
        let root = lowered.roots[0];
        assert_eq!(
            frozen
                .atoms()
                .iter()
                .filter(|&&(_, kind)| kind == AtomKind::Boolean(root))
                .count(),
            1,
            "{body}"
        );
        let indices: FxHashMap<_, _> = lowered
            .variables
            .iter()
            .filter(|variable| variable.sort == RealSyntaxSort::Real)
            .zip(0..)
            .map(|(variable, index)| (variable.node, index))
            .collect();
        let joined = join(&mut arena, &lowered.roots, &indices, &frozen, &control)
            .unwrap()
            .unwrap();
        assert_eq!(joined.graph.nodes.last(), Some(&(root, gate)), "{body}");
        assert_eq!(joined.atoms.len(), arithmetic, "{body}");
        assert!(joined
            .atoms
            .iter()
            .all(|&(_, kind)| kind != AtomKind::Boolean(root)));
    }
}

/// Forty thousand declared reals (the shape of the termination-template
/// files, sixty thousand and more) set up in a time linear in the
/// declarations: the setup shares one real term, not every variable.
#[test]
fn forty_thousand_declarations_set_up_promptly() {
    let mut script = String::from("(set-logic QF_LRA)");
    for index in 0..40_000 {
        script.push_str(&format!("(declare-fun v{index} () Real)"));
    }
    script.push_str("(assert (> (+ v0 v39999) 1))(check-sat)");
    let start = std::time::Instant::now();
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    let decision = decide(&mut Cursor::new(script.as_bytes()), control, usize::MAX);
    assert!(matches!(decision, Decision::CheckedSat), "{decision:?}");
    let seconds = start.elapsed().as_secs();
    assert!(seconds < 10, "{seconds} s");
}

/// An all-integer problem through the certificate setup: every atom and
/// split companion read for its source, and an atom the table cannot read
/// a typed refusal; never a panic.
#[cfg(feature = "certify")]
#[test]
fn an_all_integer_problem_sets_up_its_certificates() {
    use crate::elaboration::real_syntax::lowering::pipe::{read, run};
    use crate::elaboration::real_syntax::lowering::Breakage;
    use crate::elaboration::real_syntax::RealSyntaxSort;
    use crate::engine::hash::FxHashMap;
    use crate::engine::theory::lra::join::{check_lowered_all_integer, Declared};

    let script = "(set-logic QF_LRA)(declare-const x Real)(declare-const y Real)(assert (= (* 2 x) (+ y 1)))(assert (distinct x 3))(assert (> y 0))(assert (< y 4))";
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    let parsed = read(&mut Cursor::new(script.as_bytes()), &control).unwrap();
    // A first lowering shows the join's split companions; the check consumes
    // a second lowering of the same text.
    let (_, mut probe, probe_lowered, probe_frozen) =
        run(&parsed, &control, 1_000, Breakage::Faithful).unwrap();
    let variables: Vec<_> = probe_lowered
        .variables
        .iter()
        .filter(|variable| variable.sort == RealSyntaxSort::Real)
        .map(|variable| variable.node)
        .collect();
    let indices: FxHashMap<_, _> = variables.iter().copied().zip(0..).collect();
    let joined = join(
        &mut probe,
        &probe_lowered.roots,
        &indices,
        &probe_frozen,
        &control,
    )
    .unwrap()
    .unwrap();
    let (context, arena, lowered, frozen) =
        run(&parsed, &control, 1_000, Breakage::Faithful).unwrap();
    assert!(!joined.fresh.is_empty());
    let declared: Vec<_> = lowered
        .variables
        .iter()
        .map(|variable| Declared {
            name: variable.name.clone(),
            node: variable.node,
            real: variable.sort == RealSyntaxSort::Real,
        })
        .collect();
    let decision = check_lowered_all_integer(
        context.bool_sort(),
        arena,
        &lowered.roots,
        &declared,
        &frozen,
        control,
        100_000,
    )
    .unwrap();
    assert!(
        matches!(&decision, Decision::CheckedSat | Decision::Incomplete(_))
            || matches!(&decision, Decision::Refused(reason) if !reason.starts_with("original")),
        "{decision:?}"
    );
}
