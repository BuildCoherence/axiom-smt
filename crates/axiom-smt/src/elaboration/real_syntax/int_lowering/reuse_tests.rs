use super::*;
use crate::certify::real_eval::RealEvalValue;
use crate::check_control::CheckControl;
use crate::query::{CancellationToken, CheckLimits};

fn checked_round(
    cache: &mut IncrementalPreparation,
    source: &str,
    groups: &[&str],
) -> (pipe::ResultRow, Option<crate::certify::UnsatEvidenceLevel>) {
    use crate::reader::{FormReader, ReadOutcome};
    let mut lemmas = Vec::new();
    for group in groups {
        let mut reader = FormReader::new("test");
        reader.feed(group.as_bytes()).unwrap();
        reader.finish();
        let mut clauses = Vec::new();
        while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
            clauses.push(form.to_sexpr());
        }
        lemmas.push(clauses);
    }
    pipe::run_refinement_incremental(
        &mut source.as_bytes(),
        RealSyntaxLogic::QfLia,
        &lemmas,
        control(),
        crate::certify::UnsatEvidenceLevel::Lemma,
        cache,
    )
}

#[test]
fn reused_refinement_rebuilds_current_roots_and_lemma_groups() {
    let mut cache = IncrementalPreparation::new();
    let source = "(set-logic QF_LIA)(declare-const x Int)(assert (= x 0))";
    let (row, level) = checked_round(&mut cache, source, &["(= x 1)"]);
    assert_eq!(row.outcome, Outcome::Unsat);
    assert_eq!(level, Some(crate::certify::UnsatEvidenceLevel::Lemma));
    for groups in [
        vec![],
        vec!["(>= x 0)(<= x 0)", "(= x 0)"],
        vec!["", "(>= x 0)", "(<= x 0)(= x 0)"],
    ] {
        let (row, _) = checked_round(&mut cache, source, &groups);
        assert_eq!(row.outcome, Outcome::CheckedSat);
        assert_eq!(value(&row, "x"), RealEvalValue::Int(0.into()));
    }
    let (row, level) = checked_round(&mut cache, source, &["(>= x 0)", "(< x 0)"]);
    assert_eq!(row.outcome, Outcome::Unsat);
    assert_eq!(level, Some(crate::certify::UnsatEvidenceLevel::Lemma));
}

#[test]
fn reused_refinement_preserves_definition_rows_and_auxiliary_columns() {
    let mut cache = IncrementalPreparation::new();
    let source = "(set-logic QF_LIA)(declare-const x Int)(assert (= x 5))";
    for (lemma, expected) in [
        ("(= (div x 2) 2)", Outcome::CheckedSat),
        ("(= (mod x 2) 0)", Outcome::Unsat),
        ("(= (div x 2) 2)", Outcome::CheckedSat),
    ] {
        let (row, level) = checked_round(&mut cache, source, &[lemma]);
        assert_eq!(row.outcome, expected);
        if expected == Outcome::Unsat {
            assert_eq!(level, Some(crate::certify::UnsatEvidenceLevel::Lemma));
        }
    }
}

#[test]
fn reused_refinement_rebinds_current_names_and_sorts() {
    let mut cache = IncrementalPreparation::new();
    let (row, _) = checked_round(
        &mut cache,
        "(set-logic QF_LIA)(declare-const x Int)(assert (= x 2))",
        &["(>= x 1)"],
    );
    assert_eq!(row.outcome, Outcome::CheckedSat);
    assert_eq!(value(&row, "x"), RealEvalValue::Int(2.into()));
    let (row, _) = checked_round(
        &mut cache,
        "(set-logic QF_LIA)(declare-const y Bool)(assert y)",
        &["true"],
    );
    assert_eq!(row.outcome, Outcome::CheckedSat);
    assert_eq!(value(&row, "y"), RealEvalValue::Boolean(true));
}

#[test]
fn a_stopped_refinement_cannot_publish_a_previous_refutation() {
    let mut cache = IncrementalPreparation::new();
    assert_eq!(
        checked_round(&mut cache, "(set-logic QF_LIA)(assert false)", &[])
            .0
            .outcome,
        Outcome::Unsat
    );
    let stopped = Rc::new(CheckControl::new(&CheckLimits::default()).within_work(0));
    let (row, level) = pipe::run_refinement_incremental(
        &mut "(set-logic QF_LIA)(assert true)".as_bytes(),
        RealSyntaxLogic::QfLia,
        &[],
        stopped,
        crate::certify::UnsatEvidenceLevel::Lemma,
        &mut cache,
    );
    assert!(matches!(row.outcome, Outcome::Stopped(_)));
    assert_eq!(level, None);
    assert_eq!(
        checked_round(&mut cache, "(set-logic QF_LIA)(assert true)", &[])
            .0
            .outcome,
        Outcome::CheckedSat
    );
}

fn control() -> Rc<CheckControl> {
    Rc::new(CheckControl::new(&CheckLimits::default()))
}

fn check(cache: &mut IncrementalPreparation, assertions: &str) -> pipe::ResultRow {
    let source = format!("(set-logic QF_LIA){assertions}(check-sat)");
    pipe::run_incremental(
        &mut source.as_bytes(),
        "test",
        RealSyntaxLogic::QfLia,
        control(),
        pipe::Limits::corpus(),
        None,
        None,
        cache,
    )
}

fn value(row: &pipe::ResultRow, name: &str) -> RealEvalValue {
    let model = row.model.as_ref().unwrap();
    let index = model
        .symbols
        .iter()
        .position(|symbol| symbol.name == name)
        .unwrap();
    model.values[model.symbol_values[index].unwrap() as usize].clone()
}

#[test]
fn reused_lowering_publishes_current_values_after_changed_constants() {
    let mut cache = IncrementalPreparation::new();
    for integer in [3, 7, -2, 0] {
        let term = if integer < 0 {
            format!("(- {})", -integer)
        } else {
            integer.to_string()
        };
        let row = check(
            &mut cache,
            &format!("(declare-const x Int)(assert (= x {term}))"),
        );
        assert_eq!(row.outcome, Outcome::CheckedSat);
        assert_eq!(value(&row, "x"), RealEvalValue::Int(integer.into()));
    }
}

#[test]
fn reused_lowering_drops_the_previous_assertion_roots() {
    let mut cache = IncrementalPreparation::new();
    assert_eq!(check(&mut cache, "(assert false)").outcome, Outcome::Unsat);
    assert_eq!(
        check(&mut cache, "(assert true)").outcome,
        Outcome::CheckedSat
    );
    assert_eq!(check(&mut cache, "(assert false)").outcome, Outcome::Unsat);
}

#[test]
fn reused_lowering_rebinds_dense_symbols_to_current_names() {
    let mut cache = IncrementalPreparation::new();
    for name in ["x", "y", "z"] {
        let row = check(
            &mut cache,
            &format!("(declare-const {name} Int)(assert (= {name} 4))"),
        );
        assert_eq!(row.outcome, Outcome::CheckedSat);
        assert_eq!(value(&row, name), RealEvalValue::Int(4.into()));
        assert_eq!(row.model.unwrap().symbols.len(), 1);
    }
}

#[test]
fn reused_lowering_cannot_keep_a_popped_symbol_sort() {
    let mut cache = IncrementalPreparation::new();
    assert_eq!(
        check(&mut cache, "(declare-const x Bool)(assert x)").outcome,
        Outcome::CheckedSat
    );
    let row = check(&mut cache, "(declare-const x Int)(assert (= x 5))");
    assert_eq!(row.outcome, Outcome::CheckedSat);
    assert_eq!(value(&row, "x"), RealEvalValue::Int(5.into()));
    assert_eq!(
        check(&mut cache, "(declare-const x Bool)(assert (not x))").outcome,
        Outcome::CheckedSat
    );
}

#[test]
fn reused_lowering_rebuilds_boolean_columns_when_integers_are_added() {
    let mut cache = IncrementalPreparation::new();
    let first = "(declare-const b Bool)(declare-const x Int)(assert b)(assert (= x 1))";
    assert_eq!(check(&mut cache, first).outcome, Outcome::CheckedSat);
    let row = check(&mut cache, "(declare-const b Bool)(declare-const x Int)(declare-const y Int)(assert b)(assert (= x 1))(assert (= y 7))");
    assert_eq!(row.outcome, Outcome::CheckedSat);
    assert_eq!(value(&row, "b"), RealEvalValue::Boolean(true));
    assert_eq!(value(&row, "y"), RealEvalValue::Int(7.into()));
    assert_eq!(check(&mut cache, first).outcome, Outcome::CheckedSat);
}

#[test]
fn reused_lowering_restores_auxiliary_variables_and_definition_rows() {
    let mut cache = IncrementalPreparation::new();
    let prefix = "(declare-const b Bool)(declare-const x Int)(assert b)(assert (= x 5))";
    let first = format!("{prefix}(assert (= (div x 2) 2))(assert (= (ite b x 0) 5))");
    assert_eq!(check(&mut cache, &first).outcome, Outcome::CheckedSat);
    assert_eq!(
        check(&mut cache, &format!("{prefix}(assert (= (mod x 2) 0))")).outcome,
        Outcome::Unsat
    );
    assert_eq!(check(&mut cache, &first).outcome, Outcome::CheckedSat);
}

#[test]
fn reused_lowering_preserves_current_original_assertion_positions() {
    let mut cache = IncrementalPreparation::new();
    let prefix = "(declare-const x Int)(assert (>= x 1))";
    assert_eq!(check(&mut cache, prefix).outcome, Outcome::CheckedSat);
    assert_eq!(
        check(&mut cache, &format!("{prefix}(assert (<= x 0))")).outcome,
        Outcome::Unsat
    );
    assert_eq!(check(&mut cache, prefix).outcome, Outcome::CheckedSat);
}

#[test]
fn reused_lowering_rechecks_a_changed_coefficient_bit_limit() {
    let mut cache = IncrementalPreparation::new();
    let source = "(set-logic QF_LIA)(declare-const x Int)(assert (= (+ x x x x) 0))(check-sat)";
    for bits in [64, 2, 64] {
        let control = control();
        let mut meter = Meter {
            control: &control,
            used: 0,
            bound: usize::MAX,
            bits,
        };
        let result = cache.prepare(
            &mut source.as_bytes(),
            "test",
            RealSyntaxLogic::QfLia,
            &mut meter,
        );
        if bits == 2 {
            assert!(matches!(result, Err((Outcome::Incomplete { .. }, _, _))));
        } else {
            assert!(result.is_ok());
        }
    }
}

#[test]
fn reused_preparation_stops_without_a_status_and_recovers() {
    let mut cache = IncrementalPreparation::new();
    let body = "(declare-const x Int)(assert (= x 9))";
    assert_eq!(check(&mut cache, body).outcome, Outcome::CheckedSat);
    let source = format!("(set-logic QF_LIA){body}(check-sat)");
    let token = CancellationToken::new();
    let control = Rc::new(CheckControl::new(&CheckLimits {
        cancellation: Some(token.clone()),
        ..CheckLimits::default()
    }));
    token.cancel();
    let row = pipe::run_incremental(
        &mut source.as_bytes(),
        "test",
        RealSyntaxLogic::QfLia,
        control,
        pipe::Limits::corpus(),
        None,
        None,
        &mut cache,
    );
    assert!(matches!(row.outcome, Outcome::Stopped(_)));
    assert!(row.model.is_none());
    assert_eq!(check(&mut cache, body).outcome, Outcome::CheckedSat);
}

#[test]
fn a_borrowed_prepared_query_cannot_be_mutated_by_the_next_query() {
    let mut cache = IncrementalPreparation::new();
    let control = control();
    let mut meter = Meter {
        control: &control,
        used: 0,
        bound: usize::MAX,
        bits: 64,
    };
    let source = "(set-logic QF_LIA)(assert false)(check-sat)";
    let held = cache
        .prepare(
            &mut source.as_bytes(),
            "test",
            RealSyntaxLogic::QfLia,
            &mut meter,
        )
        .unwrap_or_else(|_| panic!("preparation"));
    assert_eq!(
        check(&mut cache, "(assert true)").outcome,
        Outcome::CheckedSat
    );
    assert_eq!(held.originals.roots.len(), 1);
    assert_eq!(held.lowered.original_roots.len(), 1);
    assert_eq!(check(&mut cache, "(assert false)").outcome, Outcome::Unsat);
}

#[test]
fn reused_lowering_releases_a_large_query_before_a_small_one() {
    let mut cache = IncrementalPreparation::new();
    let sum = std::iter::repeat_n("x", 64).collect::<Vec<_>>().join(" ");
    let large = format!("(declare-const x Int)(assert (= (+ {sum}) 0))");
    assert_eq!(check(&mut cache, &large).outcome, Outcome::CheckedSat);
    assert_eq!(
        check(&mut cache, "(assert true)").outcome,
        Outcome::CheckedSat
    );
    assert_eq!(check(&mut cache, "(assert false)").outcome, Outcome::Unsat);
    let row = check(&mut cache, &large);
    assert_eq!(row.outcome, Outcome::CheckedSat);
    assert_eq!(value(&row, "x"), RealEvalValue::Int(0.into()));
}

#[test]
fn incremental_rewrite_route_reuses_preparation_for_current_queries() {
    let mut cache = IncrementalPreparation::new();
    let session = super::super::RewriteSession::new();
    let mut epoch = None;
    for integer in [6, 8, 6] {
        let source = format!("(set-logic QF_LIA)(declare-const b Bool)(declare-const x Int)(assert (= (ite b 6 8) {integer}))(assert (= x {integer}))(check-sat)");
        let row = pipe::run_incremental(
            &mut source.as_bytes(),
            "test",
            RealSyntaxLogic::QfLia,
            control(),
            pipe::Limits::corpus(),
            Some(&session),
            None,
            &mut cache,
        );
        assert_eq!(row.outcome, Outcome::CheckedSat);
        assert_eq!(value(&row, "x"), RealEvalValue::Int(integer.into()));
        let current = session
            .preparation_epoch_for_test()
            .expect("rewritten preparation");
        assert_eq!(*epoch.get_or_insert(current), current);
    }
}

#[test]
fn an_ineligible_rewrite_preserves_the_fallback_preparation() {
    let mut cache = IncrementalPreparation::new();
    let session = super::super::RewriteSession::new();
    let mut epoch = None;
    for integer in [3, 7, 3] {
        let source =
            format!("(set-logic QF_LIA)(declare-const x Int)(assert (= x {integer}))(check-sat)");
        let row = pipe::run_incremental(
            &mut source.as_bytes(),
            "test",
            RealSyntaxLogic::QfLia,
            control(),
            pipe::Limits::corpus(),
            Some(&session),
            None,
            &mut cache,
        );
        assert_eq!(row.outcome, Outcome::CheckedSat);
        assert_eq!(value(&row, "x"), RealEvalValue::Int(integer.into()));
        let current = cache
            .backend
            .epoch_for_test()
            .expect("fallback preparation");
        assert_eq!(*epoch.get_or_insert(current), current);
    }
}

#[test]
fn a_fresh_status_script_clears_shared_rewrite_preparation() {
    let mut cache = IncrementalPreparation::new();
    let session = Rc::new(super::super::RewriteSession::new());
    let source = "(set-logic QF_LIA)(declare-const b Bool)(assert (= (ite b 6 8) 6))(check-sat)";
    let row = pipe::run_incremental(
        &mut source.as_bytes(),
        "test",
        RealSyntaxLogic::QfLia,
        control(),
        pipe::Limits::corpus(),
        Some(&session),
        None,
        &mut cache,
    );
    assert_eq!(row.outcome, Outcome::CheckedSat);
    assert!(session.preparation_epoch_for_test().is_some());
    let _script = crate::elaboration::real_syntax::script::ArithmeticScript::new_status(
        "QF_LIA",
        Some(session.clone()),
    )
    .unwrap();
    assert!(session.preparation_epoch_for_test().is_none());
}
