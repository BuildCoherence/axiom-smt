use std::rc::Rc;

use super::super::model::RealSyntaxLogic;
use super::*;
use crate::certify::real_eval::{evaluate_originals, RealEvaluation, RealLimits, RealRoots};
use crate::query::{CancellationToken, CheckLimits};

pub(super) fn script(body: &str) -> String {
    format!("(set-logic QF_LIA)(declare-const x Int)(declare-const y Int)(declare-const z Int)(declare-const b Bool)(declare-const c Bool)(declare-const d Bool){body}(check-sat)")
}

pub(super) fn prepare(body: &str) -> pipe::Prepared {
    let source = script(body);
    let control = CheckControl::new(&CheckLimits::default());
    let mut meter = Meter {
        control: &control,
        used: 0,
        bound: 20_000_000,
        bits: 1_048_576,
    };
    match pipe::prepare(
        &mut source.as_bytes(),
        "input.smt2",
        RealSyntaxLogic::QfLia,
        &mut meter,
    ) {
        Ok(prepared) => prepared,
        Err((outcome, _, _)) => panic!("{outcome:?}"),
    }
}

pub(super) fn decide(body: &str) -> Outcome {
    let source = script(body);
    run(
        &mut source.as_bytes(),
        "input.smt2",
        RealSyntaxLogic::QfLia,
        Rc::new(CheckControl::new(&CheckLimits::default())),
        Limits::corpus(),
    )
    .outcome
}

#[test]
fn lowering_unary_minus_and_cached_constants_keep_the_source_value() {
    let prepared = prepare("(assert (= (+ (- 1) 2) 1))");
    let lowered = &prepared.lowered;
    let roots = &prepared.originals.roots;
    assert_eq!(roots.len(), 1);
    assert!(lowered
        .input
        .atoms
        .iter()
        .any(|(left, relation, right)| *relation == Relation::Equal
            && left.constant == q(1)
            && right.constant == q(1)));
}

#[test]
fn lowering_subtraction_is_left_associative() {
    let prepared = prepare("(assert (= (- x y z) 0))");
    let atom = prepared.lowered.input.atoms.last().unwrap();
    assert_eq!(
        atom.0
            .terms
            .iter()
            .map(|(_, c)| c.clone())
            .collect::<Vec<_>>(),
        vec![q(1), q(-1), q(-1)]
    );
}

#[test]
fn lowering_constant_scale_and_exact_wide_literal() {
    let prepared = prepare("(assert (= (* 123456789012345678901234567890 x) 0))");
    assert_eq!(
        prepared.lowered.input.atoms[0].0.terms[0].1.to_string(),
        "123456789012345678901234567890"
    );
}

#[test]
fn lowering_comparison_chains_keep_all_pairs() {
    let prepared = prepare("(assert (< x y z))");
    assert_eq!(prepared.lowered.input.atoms.len(), 2);
    assert!(prepared
        .lowered
        .input
        .atoms
        .iter()
        .all(|(_, r, _)| *r == Relation::Less));
}

#[test]
fn lowering_distinct_keeps_nonadjacent_pairs() {
    let prepared = prepare("(assert (distinct x y z))");
    assert_eq!(prepared.lowered.input.atoms.len(), 3);
    assert_eq!(prepared.lowered.input.atoms[1].0.terms[0].0, 0);
    assert_eq!(prepared.lowered.input.atoms[1].2.terms[0].0, 2);
}

#[test]
fn lowering_nary_implication_is_right_associative() {
    let prepared = prepare("(assert (=> b c d))");
    let root = prepared.lowered.original_roots[0];
    let Boolean::Implies(a, rest) = prepared.lowered.input.nodes[root] else {
        panic!("root")
    };
    assert!(matches!(
        prepared.lowered.input.nodes[a],
        Boolean::Variable(0)
    ));
    assert!(matches!(
        prepared.lowered.input.nodes[rest],
        Boolean::Implies(_, _)
    ));
}

#[test]
fn lowering_integer_ite_uses_both_guarded_equalities() {
    let prepared = prepare("(assert (= (ite b x y) z))");
    assert_eq!(prepared.lowered.input.assertions.len(), 3);
    assert_eq!(prepared.lowered.input.integer_variables, 4);
    assert_eq!(prepared.lowered.input.boolean_variables, 1);
}

#[test]
fn lowering_abs_has_nonnegative_guard_and_negative_branch() {
    let prepared = prepare("(assert (= (abs x) y))");
    assert!(prepared
        .lowered
        .input
        .atoms
        .iter()
        .any(|(_, r, _)| *r == Relation::GreaterEqual));
    assert!(
        prepared
            .lowered
            .input
            .atoms
            .iter()
            .any(|(_, r, right)| *r == Relation::Equal
                && right.terms.iter().any(|(_, c)| *c == q(-1)))
    );
}

#[test]
fn lowering_div_mod_use_integer_quotient_remainder_constraints() {
    let prepared = prepare("(assert (= (div x (- 3)) (mod x (- 3))))");
    assert_eq!(prepared.lowered.input.integer_variables, 5);
    assert_eq!(prepared.lowered.input.assertions.len(), 7);
    assert_eq!(
        prepared
            .lowered
            .input
            .atoms
            .iter()
            .filter(|(_, r, _)| *r == Relation::LessEqual)
            .count(),
        2
    );
    assert!(
        prepared
            .lowered
            .input
            .atoms
            .iter()
            .any(|(_, r, right)| *r == Relation::Equal
                && right.terms.iter().any(|(_, c)| *c == q(-3)))
    );
}

#[test]
fn lowering_nary_division_retains_two_stages() {
    let prepared = prepare("(assert (= (div x 3 (- 2)) y))");
    assert_eq!(prepared.lowered.input.integer_variables, 6);
    assert_eq!(prepared.lowered.input.assertions.len(), 7);
}

#[test]
fn lowering_divisible_is_negatable_exact_mod_equality() {
    let prepared = prepare("(assert (not ((_ divisible 123456789012345678901234567890) x)))");
    assert_eq!(prepared.lowered.input.integer_variables, 3);
    assert!(prepared
        .lowered
        .input
        .atoms
        .iter()
        .any(|(_, r, right)| *r == Relation::LessEqual
            && right.constant.to_string() == "123456789012345678901234567889"));
}

#[test]
fn lowering_boolean_backend_proxy_has_both_bounds() {
    let prepared = prepare("(assert (xor b c))");
    let control = CheckControl::new(&CheckLimits::default());
    let mut meter = Meter {
        control: &control,
        used: 0,
        bound: usize::MAX,
        bits: usize::MAX,
    };
    let problem = backend::problem(&prepared.lowered, &mut meter).unwrap();
    assert_eq!(problem.variables, 2);
    assert_eq!(problem.assertions.len(), 5);
    assert_eq!(
        problem
            .atoms
            .iter()
            .filter(|a| a.relation == Relation::GreaterEqual)
            .count(),
        2
    );
    assert_eq!(
        problem
            .atoms
            .iter()
            .filter(|a| a.relation == Relation::LessEqual)
            .count(),
        2
    );
}

#[test]
fn lowering_define_fun_specializes_actual_arguments() {
    let prepared =
        prepare("(define-fun f ((p Int) (v Int)) Int (* p v))(assert (= (f 3 x) (f 4 y)))");
    let atom = &prepared.lowered.input.atoms[0];
    assert_eq!(atom.0.terms[0].1, q(3));
    assert_eq!(atom.2.terms[0].1, q(4));
}

#[test]
fn lowering_parallel_let_shadowing_and_names() {
    let prepared = prepare("(assert (let ((x y) (y x)) (= x y)))");
    assert_ne!(
        prepared.lowered.input.atoms[0].0.terms[0].0,
        prepared.lowered.input.atoms[0].2.terms[0].0
    );
}

#[test]
fn lowering_annotation_preserves_duplicate_root_occurrences() {
    let prepared = prepare("(assert (! (= x 1) :named a))(assert a)");
    assert_eq!(prepared.originals.roots.len(), 2);
    assert_eq!(prepared.lowered.original_roots.len(), 2);
}

#[test]
fn lowering_unused_uf_metadata_does_not_refuse_pure_terms() {
    let source =
        "(set-logic QF_UFLIA)(declare-sort U 0)(declare-fun f (U) Int)(assert true)(check-sat)";
    let control = CheckControl::new(&CheckLimits::default());
    let mut meter = Meter {
        control: &control,
        used: 0,
        bound: usize::MAX,
        bits: usize::MAX,
    };
    assert!(pipe::prepare(
        &mut source.as_bytes(),
        "input.smt2",
        RealSyntaxLogic::QfUflia,
        &mut meter
    )
    .is_ok());
}

#[test]
fn lowering_uf_result_signatures_are_typed_refusals() {
    for (sort, body) in [("Int", "(= (f x) 0)"), ("Bool", "(f x)")] {
        let source=format!("(set-logic QF_UFLIA)(declare-const x Int)(declare-fun f (Int) {sort})(assert {body})(check-sat)");
        let control = CheckControl::new(&CheckLimits::default());
        let mut meter = Meter {
            control: &control,
            used: 0,
            bound: usize::MAX,
            bits: usize::MAX,
        };
        let Err((
            Outcome::Refused(Refusal::UninterpretedFunction {
                name, arguments, ..
            }),
            _,
            _,
        )) = pipe::prepare(
            &mut source.as_bytes(),
            "input.smt2",
            RealSyntaxLogic::QfUflia,
            &mut meter,
        )
        else {
            panic!("refusal")
        };
        assert_eq!(name, "f");
        assert_eq!(arguments.len(), 1);
    }
}

#[test]
fn lowering_declared_sort_equality_is_refused() {
    let source="(set-logic QF_UFLIA)(declare-sort U 0)(declare-const a U)(declare-const b U)(assert (= a b))(check-sat)";
    let control = CheckControl::new(&CheckLimits::default());
    let mut meter = Meter {
        control: &control,
        used: 0,
        bound: usize::MAX,
        bits: usize::MAX,
    };
    assert!(matches!(
        pipe::prepare(
            &mut source.as_bytes(),
            "input.smt2",
            RealSyntaxLogic::QfUflia,
            &mut meter
        ),
        Err((Outcome::Refused(Refusal::DeclaredSort { .. }), _, _))
    ));
}

#[test]
fn lowering_zero_work_budget_is_incomplete() {
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    let source = script("(assert true)");
    let mut limits = Limits::corpus();
    limits.work = 0;
    assert!(matches!(
        run(
            &mut source.as_bytes(),
            "input.smt2",
            RealSyntaxLogic::QfLia,
            control,
            limits
        )
        .outcome,
        Outcome::Incomplete { .. }
    ));
}

#[test]
fn lowering_cancellation_returns_no_partial_decision() {
    let token = CancellationToken::new();
    token.cancel();
    let control = Rc::new(CheckControl::new(&CheckLimits {
        cancellation: Some(token),
        ..CheckLimits::default()
    }));
    let source = script("(assert (= x 0))");
    assert_eq!(
        run(
            &mut source.as_bytes(),
            "input.smt2",
            RealSyntaxLogic::QfLia,
            control,
            Limits::corpus()
        )
        .outcome,
        Outcome::Stopped(StopReason::Cancelled)
    );
}

#[test]
fn original_model_bridge_uses_source_integer_operations() {
    let prepared = prepare("(assert (= (mod x (- 3)) 1))(assert (= (div x (- 3)) 2))");
    let mut values = vec![q(0); usize::try_from(prepared.lowered.input.integer_variables).unwrap()];
    values[usize::try_from(prepared.lowered.integer_symbols[&0]).unwrap()] = q(-5);
    let control = CheckControl::new(&CheckLimits::default());
    let mut meter = Meter {
        control: &control,
        used: 0,
        bound: usize::MAX,
        bits: usize::MAX,
    };
    let model = pipe::candidate(
        &prepared.originals,
        &prepared.lowered,
        &values,
        &[],
        &mut meter,
    )
    .unwrap();
    let roots = RealRoots {
        assertions: prepared.originals.roots.into(),
        assumptions: Box::new([]),
    };
    let RealEvaluation::Decided(verdict) = evaluate_originals(
        &prepared.originals.nodes,
        &roots,
        &model,
        &RealLimits::unbounded(),
        &control,
    ) else {
        panic!("verdict")
    };
    assert!(verdict.assertions.iter().all(|v| *v));
}

#[test]
fn original_model_bridge_rejects_fractional_integer() {
    let prepared = prepare("(assert (= x x))");
    let control = CheckControl::new(&CheckLimits::default());
    let mut meter = Meter {
        control: &control,
        used: 0,
        bound: usize::MAX,
        bits: usize::MAX,
    };
    assert!(matches!(
        pipe::candidate(
            &prepared.originals,
            &prepared.lowered,
            &[ExactRational::parse("1/2").unwrap()],
            &[],
            &mut meter
        ),
        Err(Failure::Defect(_))
    ));
}

#[test]
fn checked_integer_gate_original_sat_model() {
    assert_eq!(
        decide("(assert (= x (- 5)))(assert (= (mod x (- 3)) 1))(assert (= (div x (- 3)) 2))"),
        Outcome::CheckedSat
    );
}

#[test]
fn checked_integer_gate_all_signed_division_combinations() {
    for (n, d, qv, rv) in [(5, 3, 1, 2), (-5, 3, -2, 1), (5, -3, -1, 2), (-5, -3, 2, 1)] {
        let form = |v: i64| {
            if v < 0 {
                format!("(- {})", -v)
            } else {
                v.to_string()
            }
        };
        assert_eq!(
            decide(&format!(
                "(assert (= x {}))(assert (= (div x {}) {}))(assert (= (mod x {}) {}))",
                form(n),
                form(d),
                form(qv),
                form(d),
                form(rv)
            )),
            Outcome::CheckedSat
        );
    }
}

#[test]
fn checked_boolean_gate_xor_is_not_disjunction() {
    assert_eq!(
        decide("(assert b)(assert c)(assert (xor b c))"),
        Outcome::Unsat,
    );
}

#[test]
fn checked_boolean_gate_ite_keeps_both_guards() {
    for body in [
        "(assert b)(assert (not c))(assert d)(assert (ite b c d))",
        "(assert (not b))(assert c)(assert (not d))(assert (ite b c d))",
    ] {
        assert_eq!(decide(body), Outcome::Unsat);
    }
}

#[test]
fn the_ordinary_integer_route_keeps_its_build_policy() {
    let input =
        "(set-logic QF_LIA)(declare-const x Int)(assert (> x 0))(assert (< x 0))(check-sat)";
    let control = std::rc::Rc::new(CheckControl::new(&crate::query::CheckLimits::default()));
    let (row, checked, _) = pipe::run_for_core(
        &mut input.as_bytes(),
        "test",
        super::super::RealSyntaxLogic::QfLia,
        control,
        pipe::Limits::corpus(),
        false,
    );
    assert_eq!(row.outcome, pipe::Outcome::Unsat);
    assert_eq!(checked, cfg!(feature = "certify"));
}

#[test]
fn the_corpus_limits_refute_a_script_past_a_thousand_branches() {
    // A tight rhombus without an integer point: branch and bound refutes it after about 1,900
    // branches, so only the check's stop control may end the search.
    assert_eq!(
        decide(
            "(assert (and (<= 0 (- (* 273000 x) (* 245001 y))) (<= (- (* 273000 x) (* 245001 y)) 999) (<= 1 (- (* 273001 x) (* 245000 y))) (<= (- (* 273001 x) (* 245000 y)) 1000)))"
        ),
        Outcome::Unsat
    );
}

#[test]
fn a_point_next_to_the_relaxation_is_the_published_model() {
    // 3x + 2y >= 1 has no integral vertex; the integer lane's point is the model the originals
    // are evaluated on.
    assert_eq!(
        decide("(assert (>= (+ (* 3 x) (* 2 y)) 1))"),
        Outcome::CheckedSat
    );
}

#[test]
fn a_script_without_variables_is_decided_by_evaluation() {
    for (body, expected) in [
        ("", Outcome::CheckedSat),
        ("(assert true)", Outcome::CheckedSat),
        ("(assert (<= 1 2))", Outcome::CheckedSat),
        ("(assert false)", Outcome::Unsat),
        ("(assert (not (= true true)))", Outcome::Unsat),
        ("(assert (and (< 3 2) true))", Outcome::Unsat),
    ] {
        let source = format!("(set-logic QF_LIA){body}(check-sat)");
        let row = run(
            &mut source.as_bytes(),
            "input.smt2",
            RealSyntaxLogic::QfLia,
            Rc::new(CheckControl::new(&CheckLimits::default())),
            Limits::corpus(),
        );
        assert_eq!(row.outcome, expected, "{body}");
    }
}

#[test]
fn an_equality_whose_sides_the_arena_reorders_is_decided() {
    for (body, expected) in [
        ("(assert (= 1 0))(assert (not false))", Outcome::Unsat),
        ("(assert (< 1 2))(assert (= 2 1))", Outcome::Unsat),
        (
            "(assert (< 1 2))(assert (not (= 2 1)))",
            Outcome::CheckedSat,
        ),
        ("(assert (= 0 1))(assert (= 1 0))", Outcome::Unsat),
    ] {
        let source = format!("(set-logic QF_LIA){body}(check-sat)");
        let row = run(
            &mut source.as_bytes(),
            "input.smt2",
            RealSyntaxLogic::QfLia,
            Rc::new(CheckControl::new(&CheckLimits::default())),
            Limits::corpus(),
        );
        assert_eq!(row.outcome, expected, "{body}");
    }
}
