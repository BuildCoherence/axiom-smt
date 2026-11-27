//! The binding's tests: every operator of the lane binds faithfully, every planted lowering slip is refused, and a
//! model is judged on the assertions as read.

use std::rc::Rc;

use super::binding::{bind, Unbound};
use super::driver::{decide_model, judged};
use super::pipe::{lower_prepared, prepare, read, Parsed};
use super::tests::control;
use super::Breakage;
use crate::certify::real_eval::{RealEvalValue, RealRational};
use crate::check_control::CheckControl;
use crate::engine::theory::lra::join::Decision;
use crate::query::CheckLimits;

/// Scripts that between them use every operator, literal form, `let`, `define-fun` and annotation the lane admits.
const FAITHFUL: &[&str] = &[
    "(declare-const x Real)(declare-const y Real)(declare-const z Real)(declare-const w Real)(declare-const u Real)(declare-const p Bool)
     (define-fun d ((a Real) (b Real) (c Real) (e Real)) Bool (distinct a b c e))
     (assert (ite (distinct x y z w) (distinct y z w u x) (distinct x y w z)))
     (assert (let ((a x) (b y)) (distinct a b z w u)))
     (assert (and (d x y z w) (d w z y x)))
     (assert (! (distinct x y z w u) :named nd))",

    "(declare-fun x () Real)(declare-fun y () Real)(declare-fun z () Real)
     (assert (< (+ x y z) (- x y z)))(assert (<= (- x) (* 2 y 3)))(assert (> (/ x 2 4) 1.25))
     (assert (>= x y z 0))(assert (= x y 2.5))(assert (distinct x y z))",
    "(declare-fun p () Bool)(declare-fun q () Bool)(declare-fun r () Bool)(declare-fun x () Real)
     (assert (=> p q r))(assert (xor p q r))(assert (= p q r))(assert (distinct p q))
     (assert (or (and p (not q)) (ite r p (< x 1)) true false))",
    "(declare-fun x () Real)(declare-fun y () Real)(declare-fun b () Bool)
     (define-fun h ((a Real) (c Bool)) Real (ite c (/ a 2 4) (- a 1)))
     (define-fun k () Real (* 3 (h x b)))
     (assert (! (let ((u (+ x 1)) (x y)) (< (h u b) (+ x k))) :named n))
     (assert (= (ite b x y) (- (/ 1 3) (* (- 2) x))))",
    "(declare-fun x () Real)(declare-fun y () Real)
     (assert (let ((x (+ x 1))) (let ((y (* 2 x)) (x 0.5)) (<= y x))))
     (assert (< (- 7 (- 3)) (+ x (* 0 y) (- x x) 4)))",
    "(declare-fun p () Bool)(declare-fun q () Bool)(declare-fun x () Real)(declare-fun y () Real)
     (assert (let ((u (and p q)) (w (or q (< x 0)))) (and u (or u w) (and (and p q) u) (or (or p q) w))))
     (assert (< (- (- (- x 1) y) (- (- y))) (+ (+ x (+ y 1)) (- x) (- x (- x y)))))",
];

/// Slips each planted lowering makes, one script per slip.
const PLANTED: &[(Breakage, &str)] = &[
    (
        Breakage::DistinctExtraSelfPair,
        "(declare-const x Real)(declare-const y Real)(declare-const z Real)(assert (distinct x y z))",
    ),
    (
        Breakage::ChainAsFirstPair,
        "(declare-fun x () Real)(declare-fun y () Real)(assert (< x y 0))",
    ),
    (
        Breakage::RightNestedMinus,
        "(declare-fun x () Real)(declare-fun y () Real)(declare-fun z () Real)(assert (= (- x y z) 0))",
    ),
    (
        Breakage::GtAsGe,
        "(declare-fun x () Real)(declare-fun y () Real)(assert (> x y))",
    ),
    (
        Breakage::InvertedScale,
        "(declare-fun x () Real)(assert (= (* 2 x) 1))",
    ),
];

fn parsed(script: &str) -> Parsed {
    read(&mut script.as_bytes(), &control()).unwrap()
}

/// The binding of `script` lowered with `breakage`.
fn bound(script: &str, breakage: Breakage) -> Result<(), Unbound> {
    let control = control();
    let parsed = parsed(script);
    let prepared = prepare(&parsed, &control, usize::MAX).unwrap();
    let (context, arena, lowered, _) =
        lower_prepared(&parsed, &prepared, &control, usize::MAX, breakage).unwrap();
    bind(&parsed, &context, &arena, &lowered.roots, &control).map(|_| ())
}

#[test]
fn symbol_bindings_do_not_capture_literal_tokens() {
    for name in ["1", "1.25", "true", "false", "let", "!"] {
        for script in [
            format!("(define-fun f ((|{name}| Real)) Bool (= |{name}| 1.25))(assert (f 5))"),
            format!("(assert (let ((|{name}| false)) (not |{name}|)))"),
        ] {
            assert_eq!(bound(&script, Breakage::Faithful), Ok(()), "{script}");
        }
    }
    for name in ["let", "!", "as", "_"] {
        let script = format!(
            "(define-fun |{name}| ((x Real) (y Real)) Real (+ x y))(assert (= (|{name}| 1 2) 3))"
        );
        assert_eq!(bound(&script, Breakage::Faithful), Ok(()), "{script}");
    }
    assert_eq!(
        bound("(assert (and |true| (not |false|)))", Breakage::Faithful),
        Ok(())
    );
}

#[test]
fn every_faithfully_lowered_operator_binds_to_its_assertion_as_read() {
    for script in FAITHFUL {
        assert_eq!(bound(script, Breakage::Faithful), Ok(()), "{script}");
    }
}

#[test]
fn every_planted_lowering_slip_is_refused_at_its_assertion() {
    for (breakage, script) in PLANTED {
        assert_eq!(bound(script, Breakage::Faithful), Ok(()), "{script}");
        assert_eq!(
            bound(script, *breakage),
            Err(Unbound::Assertion(0)),
            "{breakage:?}"
        );
    }
}

#[test]
fn a_lowered_root_count_other_than_the_assertions_is_refused() {
    let control = control();
    let parsed = parsed("(declare-fun x () Real)(assert (< x 1))(assert (> x 0))");
    let prepared = prepare(&parsed, &control, usize::MAX).unwrap();
    let (context, arena, lowered, _) =
        lower_prepared(&parsed, &prepared, &control, usize::MAX, Breakage::Faithful).unwrap();
    assert_eq!(
        bind(&parsed, &context, &arena, &lowered.roots[..1], &control).map(|_| ()),
        Err(Unbound::Count {
            read: 2,
            lowered: 1
        })
    );
    let swapped = [lowered.roots[1], lowered.roots[0]];
    assert_eq!(
        bind(&parsed, &context, &arena, &swapped, &control).map(|_| ()),
        Err(Unbound::Assertion(0))
    );
}

#[test]
fn a_model_is_judged_on_the_assertions_as_read() {
    let script = "(declare-fun x () Real)(declare-fun p () Bool)(assert (> (/ x 2 4) 1))(assert (or p (< x 0)))";
    let control = control();
    let parsed = parsed(script);
    let prepared = prepare(&parsed, &control, usize::MAX).unwrap();
    let (context, arena, lowered, _) =
        lower_prepared(&parsed, &prepared, &control, usize::MAX, Breakage::Faithful).unwrap();
    let binding = bind(&parsed, &context, &arena, &lowered.roots, &control).unwrap();
    let (decision, model) = decide_model(
        &mut script.as_bytes(),
        Rc::new(CheckControl::new(&CheckLimits::default())),
        usize::MAX,
    );
    assert!(matches!(decision, Decision::CheckedSat), "{decision:?}");
    let model = model.unwrap();
    assert_eq!(binding.falsified(&parsed, &model), Ok(None));
    let mut wrong = model.clone();
    let slots: Vec<(String, usize)> = wrong
        .symbols
        .iter()
        .zip(wrong.symbol_values.iter())
        .map(|(symbol, value)| (symbol.name.clone(), value.unwrap() as usize))
        .collect();
    for (name, slot) in slots {
        match name.as_str() {
            // x / 8 > 1 fails at x = 8.
            "x" => wrong.values[slot] = RealEvalValue::Real(RealRational::parse("8").unwrap()),
            "p" => wrong.values[slot] = RealEvalValue::Boolean(false),
            _ => {}
        }
    }
    assert_eq!(binding.falsified(&parsed, &wrong), Ok(Some(0)));
    assert!(matches!(
        judged(&binding, &parsed, Decision::CheckedSat, Some(model)),
        (Decision::CheckedSat, Some(_))
    ));
    assert!(matches!(
        judged(&binding, &parsed, Decision::CheckedSat, Some(wrong)),
        (Decision::Rejected(_), None)
    ));
    assert!(matches!(
        judged(&binding, &parsed, Decision::CheckedSat, None),
        (Decision::Rejected(_), None)
    ));
}

/// Assertion pairs that differ in meaning: each lowered side must not bind to the other's reading.
const DIFFERENT: &[(&str, &str)] = &[
    ("(< (- (- x) y) 0)", "(< (- x y) 0)"),
    ("(<= x y)", "(>= x y)"),
    ("(< x y)", "(<= x y)"),
    ("(> x y)", "(>= x y)"),
    ("(= x 1)", "(= x 2)"),
    ("(= (+ x y) 0)", "(= (- x y) 0)"),
    ("(< (* 2 x) 1)", "(< (* 3 x) 1)"),
    ("(< (/ x 2 4) 1)", "(< (/ x 2) 1)"),
    ("(< (+ x y z) 0)", "(< (+ x y) 0)"),
    ("(< (- x y z) 0)", "(< (- x (- y z)) 0)"),
    ("(< x y z)", "(< x y)"),
    ("(distinct x y z)", "(distinct x y)"),
    ("(< x 0)", "(< y 0)"),
    ("(< (- x) 0)", "(< x 0)"),
    ("(and p q)", "(or p q)"),
    ("(=> p q)", "(=> q p)"),
    ("(xor p q)", "(= p q)"),
    ("(ite p (< x 0) (< y 0))", "(ite p (< y 0) (< x 0))"),
    ("(< (ite p x y) 0)", "(< (ite p y x) 0)"),
    ("(not p)", "p"),
];

#[test]
fn assertions_of_another_meaning_never_bind() {
    let declarations =
        "(declare-fun x () Real)(declare-fun y () Real)(declare-fun z () Real)(declare-fun p () Bool)(declare-fun q () Bool)";
    let control = control();
    for (first, second) in DIFFERENT {
        for (lowered_side, read_side) in [(first, second), (second, first)] {
            let lowered_script = format!("{declarations}(assert {lowered_side})");
            let parsed_lowered = parsed(&lowered_script);
            let prepared = prepare(&parsed_lowered, &control, usize::MAX).unwrap();
            let (context, arena, lowered, _) = lower_prepared(
                &parsed_lowered,
                &prepared,
                &control,
                usize::MAX,
                Breakage::Faithful,
            )
            .unwrap();
            let read = parsed(&format!("{declarations}(assert {read_side})"));
            assert_eq!(
                bind(&read, &context, &arena, &lowered.roots, &control).map(|_| ()),
                Err(Unbound::Assertion(0)),
                "{lowered_side} read as {read_side}"
            );
        }
    }
}

#[test]
fn a_lowered_constant_at_another_sort_than_its_declaration_is_refused() {
    let control = control();
    let lowered_script = parsed("(declare-fun p () Bool)(assert p)");
    let prepared = prepare(&lowered_script, &control, usize::MAX).unwrap();
    let (context, arena, lowered, _) = lower_prepared(
        &lowered_script,
        &prepared,
        &control,
        usize::MAX,
        Breakage::Faithful,
    )
    .unwrap();
    let read = parsed("(declare-fun p () Real)(assert (< p 1))");
    assert!(matches!(
        bind(&read, &context, &arena, &lowered.roots, &control).map(|_| ()),
        Err(Unbound::Lowered(_))
    ));
}

#[test]
fn a_long_subtraction_chain_binds_within_the_work_budget() {
    let names: Vec<String> = (0..=20_000).map(|index| format!("x{index}")).collect();
    let declarations: String = names
        .iter()
        .map(|name| format!("(declare-fun {name} () Real)"))
        .collect();
    let mut nested = names[0].clone();
    for name in &names[1..] {
        nested = format!("(- {nested} {name})");
    }
    for chain in [format!("(- {})", names.join(" ")), nested] {
        assert_eq!(
            bound(
                &format!("{declarations}(assert (< {chain} 1))"),
                Breakage::Faithful
            ),
            Ok(())
        );
    }
}

#[test]
fn real_distinct_expansion_decides_original_positive_and_negative_forms() {
    for (body, expected) in [
        ("(and (= x 0) (= y 1) (= z 0) (distinct x y z))", false),
        ("(and (= x 0) (= y 1) (= z 2) (distinct x y z))", true),
        (
            "(and (= x 0) (= y 1) (= z 2) (not (distinct x y z)))",
            false,
        ),
        ("(and (= x 0) (= y 1) (= z 0) (not (distinct x y z)))", true),
    ] {
        let script = format!(
            "(declare-const x Real)(declare-const y Real)(declare-const z Real)(assert {body})"
        );
        let (answer, model) = decide_model(&mut script.as_bytes(), Rc::new(control()), usize::MAX);
        if expected {
            assert!(matches!(answer, Decision::CheckedSat), "{answer:?}");
            assert!(model.is_some());
        } else {
            assert!(
                matches!(answer, Decision::CheckedUnsat | Decision::UncertifiedUnsat),
                "{answer:?}"
            );
            let checked = super::driver::decide_on(
                &mut script.as_bytes(),
                Rc::new(control()),
                usize::MAX,
                super::driver::Route::Certified,
            );
            assert!(matches!(checked, Decision::CheckedUnsat), "{checked:?}");
        }
    }
}

#[test]
fn distinct_expansion_binding_rejects_changed_pairs_operands_and_polarity() {
    use crate::term::Operator;
    let control = control();
    let source = parsed("(declare-const x Real)(declare-const y Real)(declare-const z Real)(declare-const w Real)(assert (distinct x y z))");
    let prepared = prepare(&source, &control, usize::MAX).unwrap();
    let (context, mut arena, lowered, _) =
        lower_prepared(&source, &prepared, &control, usize::MAX, Breakage::Faithful).unwrap();
    assert!(bind(&source, &context, &arena, &lowered.roots, &control).is_ok());
    let vars: Vec<_> = lowered.variables.iter().map(|v| v.node).collect();
    let xy = arena.intern_real_distinct(&[vars[0], vars[1]]).unwrap();
    let xz = arena.intern_real_distinct(&[vars[0], vars[2]]).unwrap();
    let yz = arena.intern_real_distinct(&[vars[1], vars[2]]).unwrap();
    let xw = arena.intern_real_distinct(&[vars[0], vars[3]]).unwrap();
    let xx = arena.intern_real_distinct(&[vars[0], vars[0]]).unwrap();
    let boolean = context.bool_sort();
    let adjacent = arena
        .intern_ground(Operator::And, boolean, &[xy, yz])
        .unwrap();
    let duplicate = arena
        .intern_ground(Operator::And, boolean, &[xy, xy])
        .unwrap();
    let changed = arena
        .intern_ground(Operator::And, boolean, &[xy, xw])
        .unwrap();
    let extra = arena
        .intern_ground(Operator::And, boolean, &[lowered.roots[0], xx])
        .unwrap();
    let flipped = arena
        .intern_ground(Operator::Not, boolean, &[lowered.roots[0]])
        .unwrap();
    let either = arena
        .intern_ground(Operator::Or, boolean, &[xy, xz, yz])
        .unwrap();
    for root in [adjacent, duplicate, changed, extra, flipped, either] {
        assert!(bind(&source, &context, &arena, &[root], &control).is_err());
    }
}

#[test]
fn distinct_expansion_consumes_one_shared_lowering_budget() {
    let control = control();
    let source = parsed("(declare-const x Real)(declare-const y Real)(declare-const z Real)(assert (distinct x y z))");
    let prepared = prepare(&source, &control, usize::MAX).unwrap();
    assert!(matches!(
        lower_prepared(&source, &prepared, &control, 10, Breakage::Faithful),
        Err(super::pipe::PipeFailure::Lowering(
            super::Failure::Incomplete { .. }
        ))
    ));
    assert!(lower_prepared(&source, &prepared, &control, 11, Breakage::Faithful).is_ok());
}

#[test]
fn distinct_expansion_preserves_repeated_operands_and_scoped_terms() {
    for assertion in [
        "(distinct x y x)",
        "(let ((a x) (b y)) (ite p (distinct a b z) false))",
        "(different x y z)",
    ] {
        let source = format!(
            "(declare-const x Real)(declare-const y Real)(declare-const z Real)(declare-const p Bool)\
             (define-fun different ((a Real) (b Real) (c Real)) Bool (distinct a b c))\
             (assert p)(assert (= x z))(assert {assertion})"
        );
        let checked = super::driver::decide_on(
            &mut source.as_bytes(),
            Rc::new(control()),
            usize::MAX,
            super::driver::Route::Certified,
        );
        assert!(
            matches!(checked, Decision::CheckedUnsat),
            "{assertion}: {checked:?}"
        );
    }
}

#[test]
fn distinct_expansion_budget_is_shared_across_assertions() {
    let control = control();
    let source = parsed("(declare-const x Real)(declare-const y Real)(declare-const z Real)(assert (distinct x y z))(assert (distinct x y z))");
    let prepared = prepare(&source, &control, usize::MAX).unwrap();
    assert!(matches!(
        lower_prepared(&source, &prepared, &control, 18, Breakage::Faithful),
        Err(super::pipe::PipeFailure::Lowering(
            super::Failure::Incomplete { .. }
        ))
    ));
    assert!(lower_prepared(&source, &prepared, &control, 19, Breakage::Faithful).is_ok());
}

#[test]
fn distinct_expansion_degenerate_atoms_are_judged_on_both_routes() {
    for (body, sat) in [
        ("(distinct x y x)", false),
        ("(distinct x 1 1.0)", false),
        ("(distinct 1 2 3)", true),
        ("(not (distinct x y x))", true),
    ] {
        let text = format!("(declare-const x Real)(declare-const y Real)(assert {body})");
        for route in [
            super::driver::Route::Certified,
            super::driver::Route::Uncertified,
        ] {
            let answer = super::driver::decide_on(
                &mut text.as_bytes(),
                Rc::new(control()),
                usize::MAX,
                route,
            );
            assert!(
                if sat {
                    matches!(answer, Decision::CheckedSat)
                } else {
                    match route {
                        super::driver::Route::Certified => matches!(answer, Decision::CheckedUnsat),
                        super::driver::Route::Uncertified => {
                            matches!(answer, Decision::UncertifiedUnsat)
                        }
                    }
                },
                "{body}: {route:?}: {answer:?}"
            );
        }
        let (answer, model) = decide_model(&mut text.as_bytes(), Rc::new(control()), usize::MAX);
        if sat {
            assert!(matches!(answer, Decision::CheckedSat), "{answer:?}");
            assert!(model.is_some());
        }
    }
}

#[cfg(feature = "certify")]
#[test]
fn distinct_expansion_core_keeps_its_original_assertion_ordinal() {
    let text = "(declare-const x Real)(declare-const y Real)(declare-const z Real)\
        (assert (= x x))(assert (distinct x y z))(assert (= x z))(assert (> y 0))";
    let (answer, model, support) = super::driver::decide_for_core(
        &mut text.as_bytes(),
        Rc::new(control()),
        usize::MAX,
        true,
        false,
    );
    assert!(matches!(answer, Decision::CheckedUnsat), "{answer:?}");
    assert!(model.is_none());
    let support = support.expect("checked core support");
    assert!(support.contains(&1), "{support:?}");
    assert!(support.contains(&2), "{support:?}");
}

#[test]
fn cancelled_equalities_keep_source_atoms_and_other_equalities_share() {
    use crate::engine::hash::FxHashMap;
    use crate::engine::ir::AtomKind;
    let control = control();
    let source = parsed(
        "(declare-const x Real)(declare-const y Real)\
         (assert (= (+ x 1) x))(assert (= x (+ x 1)))\
         (assert (= x y))(assert (= y x))",
    );
    let prepared = prepare(&source, &control, usize::MAX).unwrap();
    let (_, mut arena, lowered, _) =
        lower_prepared(&source, &prepared, &control, usize::MAX, Breakage::Faithful).unwrap();
    let frozen = arena.freeze_real_problem(&lowered.roots).unwrap();
    let indices: FxHashMap<_, _> = lowered
        .variables
        .iter()
        .enumerate()
        .map(|(index, variable)| (variable.node, index as u32))
        .collect();
    let joined = crate::engine::theory::lra::join::join(
        &mut arena,
        &lowered.roots,
        &indices,
        &frozen,
        &control,
    )
    .unwrap()
    .unwrap();
    assert_eq!(joined.atoms.len(), 3);
    for &root in &lowered.roots[..2] {
        assert!(joined
            .atoms
            .iter()
            .any(|(_, kind)| matches!(kind, AtomKind::Boolean(node) if *node == root)));
    }
    assert_eq!(
        joined
            .atoms
            .iter()
            .filter(|(_, kind)| matches!(kind, AtomKind::Equality(..)))
            .count(),
        1
    );
}

#[test]
fn cancelled_and_reversed_arithmetic_atoms_get_checked_answers() {
    use super::driver::{decide_on, Route};
    for (body, sat) in [
        ("(assert (or (= x (+ x 1)) (= (+ x 1) x)))", false),
        (
            "(assert (not (= x (+ x 1))))(assert (not (= (+ x 1) x)))",
            true,
        ),
        (
            "(assert (or (= (+ (* 2 x) y 1) (+ (* 2 x) y)) (= (+ (* 2 x) y) (+ (* 2 x) y 1))))",
            false,
        ),
        ("(assert (= x (+ x 0)))(assert (= (+ x 0) x))", true),
        ("(assert (= (- x y) 3))(assert (= (- y x) (- 3)))", true),
        (
            "(assert (= (- x y) 3))(assert (= (- y x) (- 3)))(assert (distinct (- x y) 3))",
            false,
        ),
        ("(assert (<= (- x y) 3))(assert (< (- y x) (- 3)))", false),
        ("(assert (< (- x y) 3))(assert (<= (- y x) (- 3)))", false),
        ("(assert (<= (- x y) 3))(assert (<= (- y x) (- 3)))", true),
        ("(assert (< (- x y) 3))(assert (< (- y x) (- 3)))", false),
        ("(assert (<= (+ x 1) x))(assert (< x (+ x 1)))", false),
    ] {
        let script = format!(
            "(set-logic QF_LRA)(declare-const x Real)(declare-const y Real){body}(check-sat)"
        );
        for route in [Route::Certified, Route::Uncertified] {
            let decision = decide_on(
                &mut script.as_bytes(),
                Rc::new(control()),
                usize::MAX,
                route,
            );
            assert!(
                matches!(
                    (sat, route, &decision),
                    (true, _, Decision::CheckedSat)
                        | (false, Route::Certified, Decision::CheckedUnsat)
                        | (false, Route::Uncertified, Decision::UncertifiedUnsat)
                ),
                "{body}, {route:?}: {decision:?}"
            );
        }
    }
}
