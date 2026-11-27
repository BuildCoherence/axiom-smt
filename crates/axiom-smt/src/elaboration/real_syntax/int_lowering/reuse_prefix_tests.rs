use super::*;
use crate::certify::UnsatEvidenceLevel;
use crate::check_control::CheckControl;
use crate::query::CheckLimits;
use crate::reader::{ReadOutcome, SExprReader};

fn check(cache: &mut IncrementalPreparation, source: &str, groups: &[&str]) -> Outcome {
    let mut lemmas = Vec::new();
    for group in groups {
        let mut reader = SExprReader::new("test");
        reader.feed(group.as_bytes()).unwrap();
        reader.finish();
        let mut clauses = Vec::new();
        while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
            clauses.push(form);
        }
        lemmas.push(clauses);
    }
    pipe::run_refinement_incremental(
        &mut source.as_bytes(),
        RealSyntaxLogic::QfLia,
        &lemmas,
        Rc::new(CheckControl::new(&CheckLimits::default())),
        UnsatEvidenceLevel::Lemma,
        cache,
    )
    .0
    .outcome
}

#[test]
fn retained_parent_originals_do_not_retain_child_roots_or_lemma_groups() {
    let mut cache = IncrementalPreparation::new();
    cache.retain_scope(&[Rc::new(())], 1);
    let parent = "(set-logic QF_LIA)(declare-const x Int)(assert (= x 1))";
    assert_eq!(
        check(&mut cache, &format!("{parent}(assert (= x 1))"), &[]),
        Outcome::CheckedSat
    );
    assert!(cache.reader_prefix.is_some());
    assert_eq!(
        check(&mut cache, &format!("{parent}(assert (= x 0))"), &[]),
        Outcome::Unsat
    );
    assert_eq!(check(&mut cache, parent, &["(= x 0)"]), Outcome::Unsat);
    assert_eq!(check(&mut cache, parent, &[]), Outcome::CheckedSat);
}

#[test]
fn retained_parent_originals_compare_forms_definitions_and_symbol_sorts() {
    let mut cache = IncrementalPreparation::new();
    cache.retain_scope(&[Rc::new(())], 1);
    for source in [
        "(set-logic QF_LIA)(declare-const x Int)(assert (= x 1))(assert (= x 1))",
        "(set-logic QF_LIA)(declare-const x Int)(assert (= x 2))(assert (= x 2))",
        "(set-logic QF_LIA)(declare-const x Int)(define-fun f () Int 1)(assert (= x f))(assert (= x 1))",
        "(set-logic QF_LIA)(declare-const x Int)(define-fun f () Int 2)(assert (= x f))(assert (= x 2))",
        "(set-logic QF_LIA)(declare-const x Bool)(assert x)(assert x)",
        "(set-logic QF_LIA)(declare-const x Int)(assert (= x 3))(assert (= x 3))",
        "(set-logic QF_LIA)(declare-const y Int)(declare-const x Int)(assert (= x 4))(assert (= x 4))",
    ] {
        assert_eq!(check(&mut cache, source, &[]), Outcome::CheckedSat);
    }
}

#[test]
fn changing_parent_scope_identity_discards_only_the_reader_prefix() {
    let mut cache = IncrementalPreparation::new();
    let parent = Rc::new(());
    cache.retain_scope(&[Rc::clone(&parent)], 1);
    let source = "(set-logic QF_LIA)(declare-const x Int)(assert (= x 1))";
    assert_eq!(check(&mut cache, source, &[]), Outcome::CheckedSat);
    cache.retain_scope(&[parent], 1);
    assert!(cache.reader_prefix.is_some());
    let lowered = Rc::clone(cache.previous.as_ref().unwrap());
    cache.retain_scope(&[Rc::new(())], 1);
    assert!(cache.reader_prefix.is_none());
    assert!(Rc::ptr_eq(&lowered, cache.previous.as_ref().unwrap()));
    assert_eq!(check(&mut cache, source, &[]), Outcome::CheckedSat);
    cache.retain_scope(&[], 0);
    assert!(cache.reader_prefix.is_none());
    assert_eq!(check(&mut cache, source, &[]), Outcome::CheckedSat);
    assert!(cache.reader_prefix.is_none());
    cache.retain_scope(&[Rc::new(())], 2);
    assert_eq!(check(&mut cache, source, &[]), Outcome::CheckedSat);
    assert!(cache.reader_prefix.is_none());
}

#[test]
fn a_failed_suffix_or_stop_cannot_commit_a_parent_prefix() {
    let mut cache = IncrementalPreparation::new();
    cache.retain_scope(&[Rc::new(())], 1);
    let source = "(set-logic QF_LIA)(declare-const x Int)(assert (= x 1))";
    assert_eq!(check(&mut cache, source, &[]), Outcome::CheckedSat);
    let control = CheckControl::new(&CheckLimits::default());
    let limits = pipe::Limits::corpus();
    let mut meter = Meter {
        control: &control,
        used: 0,
        bound: limits.work,
        bits: limits.bits,
    };
    let failed = format!("{source}(assert (= x true))");
    assert!(cache
        .prepare_refinement(failed.as_bytes(), RealSyntaxLogic::QfLia, &[], &mut meter)
        .is_err());
    assert!(cache.reader_prefix.is_none());
    assert_eq!(check(&mut cache, source, &[]), Outcome::CheckedSat);
    let stopped = CheckControl::new(&CheckLimits::default()).within_work(0);
    meter.control = &stopped;
    assert!(cache
        .prepare_refinement(source.as_bytes(), RealSyntaxLogic::QfLia, &[], &mut meter)
        .is_err());
    assert!(cache.reader_prefix.is_none());
    assert_eq!(check(&mut cache, source, &[]), Outcome::CheckedSat);
}

#[test]
fn retained_parent_originals_keep_work_charges_and_recheck_limits() {
    let source = "(set-logic QF_LIA)(declare-const x Int)(assert (= x 1208925819614629174706176))(assert (= x x))";
    let control = CheckControl::new(&CheckLimits::default());
    let mut meter = Meter {
        control: &control,
        used: 0,
        bound: usize::MAX,
        bits: 128,
    };
    let mut prefix = None;
    super::super::refinement::read_bundle_reusing(
        source.as_bytes(),
        RealSyntaxLogic::QfLia,
        &[],
        &mut meter,
        1,
        &mut prefix,
    )
    .unwrap();
    let cold_work = meter.used;
    meter.used = 0;
    super::super::refinement::read_bundle_reusing(
        source.as_bytes(),
        RealSyntaxLogic::QfLia,
        &[],
        &mut meter,
        1,
        &mut prefix,
    )
    .unwrap();
    assert_eq!(meter.used, cold_work);
    meter.used = 0;
    meter.bits = 32;
    assert!(super::super::refinement::read_bundle_reusing(
        source.as_bytes(),
        RealSyntaxLogic::QfLia,
        &[],
        &mut meter,
        1,
        &mut prefix,
    )
    .is_err());
    assert!(prefix.is_none());
    meter.bits = 128;
    meter.bound = 0;
    meter.used = 0;
    assert!(super::super::refinement::read_bundle_reusing(
        source.as_bytes(),
        RealSyntaxLogic::QfLia,
        &[],
        &mut meter,
        1,
        &mut prefix,
    )
    .is_err());
}

#[test]
fn unused_context_cannot_dominate_a_retained_parent() {
    let mut cache = IncrementalPreparation::new();
    cache.retain_scope(&[Rc::new(())], 1);
    let source = "(set-logic QF_LIA)(declare-const a Int)(declare-const b Int)        (declare-const c Int)(assert true)";
    assert_eq!(check(&mut cache, source, &[]), Outcome::CheckedSat);
    assert!(cache.reader_prefix.is_none());
    assert_eq!(
        check(&mut cache, &format!("{source}(assert false)"), &[]),
        Outcome::Unsat
    );
}

#[test]
fn a_retained_parent_rebinds_symbol_ids_after_unrelated_declarations_change() {
    let mut cache = IncrementalPreparation::new();
    cache.retain_scope(&[Rc::new(())], 1);
    let source = "(set-logic QF_LIA)(declare-const x Int)(assert (= x 1))(assert (= x 1))";
    assert_eq!(check(&mut cache, source, &[]), Outcome::CheckedSat);
    let retained = Rc::clone(&cache.reader_prefix.as_ref().unwrap().environment);
    let source = "(set-logic QF_LIA)(declare-const y Int)(declare-const x Int)
        (assert (= x 1))(assert (= y 2))";
    assert_eq!(check(&mut cache, source, &[]), Outcome::CheckedSat);
    assert!(Rc::ptr_eq(
        &retained,
        &cache.reader_prefix.as_ref().unwrap().environment
    ));
    assert_eq!(
        check(&mut cache, &format!("{source}(assert (= x 3))"), &[]),
        Outcome::Unsat
    );
    let source = "(set-logic QF_LIA)(declare-const x Int)(assert (= x 1))(assert (= x 2))";
    assert_eq!(check(&mut cache, source, &[]), Outcome::Unsat);
}

#[test]
fn a_retained_parent_still_checks_unused_context_and_let_bindings() {
    for parent in [
        "(assert true)",
        "(assert true)(assert (let ((unused (+ x 1))) true))",
    ] {
        let mut cache = IncrementalPreparation::new();
        cache.retain_scope(&[Rc::new(())], if parent.contains("let") { 2 } else { 1 });
        let source = format!("(set-logic QF_LIA)(declare-const x Int){parent}");
        assert_eq!(check(&mut cache, &source, &[]), Outcome::CheckedSat);
        let invalid =
            format!("(set-logic QF_LIA)(declare-const x Bool)(declare-const r Real){parent}");
        assert_ne!(check(&mut cache, &invalid, &[]), Outcome::CheckedSat);
        if parent.contains("let") {
            let invalid = format!("(set-logic QF_LIA)(declare-const x Bool){parent}");
            assert_ne!(check(&mut cache, &invalid, &[]), Outcome::CheckedSat);
        }
    }
}
