use std::cell::Cell;
use std::rc::Rc;

use super::*;
use crate::reader::{FormReader, ReadOutcome};

thread_local! {
    // When set, the self-check's re-solve answers unknown, as a re-solve that cannot refute the
    // shrunk core does.
    static SELF_CHECK_FAILS: Cell<bool> = const { Cell::new(false) };
}

/// The self-check's run, answering unknown while `SELF_CHECK_FAILS` is set.
pub(super) fn self_check_fault(mut run: Run) -> Run {
    if SELF_CHECK_FAILS.get() {
        run.status = "unknown";
    }
    run
}

/// A core-keeping driver that has read `script` and decided it.
fn checked(script: &str) -> (Driver, Decision) {
    let mut reader = FormReader::new("driver.smt2");
    reader.feed(script.as_bytes()).unwrap();
    reader.finish();
    let mut driver = Driver::with_cores();
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        driver.command(form, &control).unwrap();
    }
    let decision = driver.check(control).unwrap();
    (driver, decision)
}

const NAT: &str = "(declare-datatype N ((z) (s (p N))))(declare-const x N)(declare-const y N)";

#[test]
fn the_first_core_is_the_named_assertions_the_checks_refutation_rests_on() {
    let (driver, decision) = checked(&format!(
        "{NAT}(assert (! (= y (s x)) :named a))(assert (! (= x z) :named b))\
         (assert (! (= y y) :named c))(assert (! (= x (s z)) :named d))"
    ));
    assert_eq!(decision, Decision::Unsat);
    let first = driver
        .unsat
        .as_ref()
        .and_then(|checked| checked.first.clone());
    assert_eq!(first, Some(vec![false, true, false, true]));
}

#[test]
fn a_shrunk_core_the_self_check_cannot_refute_is_released_as_the_full_name_list() {
    let script = format!(
        "{NAT}(assert (! (= y y) :named a))(assert (! (= x z) :named b))\
         (assert (! (= x (s z)) :named c))"
    );
    let core = |fails: bool| {
        let (mut driver, decision) = checked(&script);
        assert_eq!(decision, Decision::Unsat);
        SELF_CHECK_FAILS.set(fails);
        let core = driver.core(&CheckLimits::default());
        SELF_CHECK_FAILS.set(false);
        core
    };
    assert_eq!(core(false), Some(Ok(vec!["b".to_owned(), "c".to_owned()])));
    assert_eq!(
        core(true),
        Some(Ok(vec!["a".to_owned(), "b".to_owned(), "c".to_owned()]))
    );
}

#[test]
fn a_core_keeping_driver_keeps_a_sat_model_and_an_unsat_core_each_in_its_own_state() {
    let control = CheckControl::new(&CheckLimits::default());
    let (mut driver, decision) = checked(&format!("{NAT}(assert (! (= x (s y)) :named a))"));
    assert_eq!(decision, Decision::Sat);
    assert!(driver.has_model());
    let model = driver.model(&control).unwrap();
    assert!(model.contains("(define-fun x () N (s "), "{model}");
    assert_eq!(
        driver.core(&CheckLimits::default()),
        Some(Err("no current unsat check".to_owned()))
    );
    let (mut driver, decision) = checked(&format!(
        "{NAT}(assert (! (= x z) :named a))(assert (! (= x (s z)) :named b))"
    ));
    assert_eq!(decision, Decision::Unsat);
    assert!(!driver.has_model());
    assert_eq!(
        driver.core(&CheckLimits::default()),
        Some(Ok(vec!["a".to_owned(), "b".to_owned()]))
    );
}

#[test]
fn a_slot_terminal_carries_the_level_its_reduced_query_was_checked_at() {
    use crate::engine::datatype::slots::SlotBound;
    let mut receipt = Receipt {
        terminal: true,
        ..Receipt::default()
    };
    assert_eq!(unsat_evidence(&receipt), UnsatEvidenceLevel::Full);
    receipt.slots = Some(SlotBound {
        bound: 3,
        steps: 1,
        level: UnsatEvidenceLevel::Lemma,
    });
    assert_eq!(unsat_evidence(&receipt), UnsatEvidenceLevel::Lemma);
    receipt.terminal = false;
    assert_eq!(unsat_evidence(&receipt), UnsatEvidenceLevel::Trusted);
}

/// A single-query driver that has read `script`, with the decision of each of its checks.
fn single_query(script: &str) -> (Driver, Vec<Decision>, Rc<CheckControl>) {
    let mut reader = FormReader::new("driver.smt2");
    reader.feed(script.as_bytes()).unwrap();
    reader.finish();
    let mut driver = Driver::default();
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    let mut decisions = Vec::new();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        let syntax = form.to_sexpr();
        let head = match &syntax.kind {
            SExprKind::List(items) => items
                .first()
                .and_then(atom)
                .map(|(text, _)| text.to_owned()),
            SExprKind::Atom(_) => None,
        };
        match head.as_deref() {
            Some("check-sat") => decisions.push(driver.check(control.clone()).unwrap()),
            Some("set-logic" | "set-info" | "exit") => {}
            _ => driver.command(form, &control).unwrap(),
        }
    }
    (driver, decisions, control)
}

#[test]
fn a_single_query_check_decides_blocksworld_by_its_slot_reduction() {
    let (_, decisions, _) = single_query(include_str!(
        "../../tests/fixtures/dt-slots/blocksworld_from_0_2_1_to_3_0_0_negated_goal_bmc_1.smt2"
    ));
    assert!(matches!(decisions.as_slice(), [Decision::Unsat]));
}

#[test]
fn a_slot_sat_keeps_its_evaluated_model_for_get_model() {
    let (driver, decisions, control) = single_query(include_str!(
        "../../tests/fixtures/dt-slots/blocksworld_from_1_1_0_to_1_0_1_negated_goal_bmc_1.smt2"
    ));
    assert!(matches!(decisions.as_slice(), [Decision::Sat]));
    let input = driver.script.input(&control, usize::MAX).unwrap();
    assert!(matches!(
        slots::solve(input, control.clone()).unwrap(),
        Slotted::Decided(run, Some(_)) if run.status == "sat"
    ));
    assert!(driver.has_model());
    let model = driver.model(&control).unwrap();
    assert!(
        model.starts_with('(') && model.contains("(define-fun "),
        "{model}"
    );
}

/// A check that names its core refutes a clique larger than its sort by search, not by the
/// cardinality lemma, so its core is the one search rests on.
#[test]
fn a_core_keeping_check_refutes_a_clique_by_search() {
    let (driver, decision) = checked(
        "(declare-datatype U ((u0) (u1) (u2)))(declare-const x U)(declare-const y U)\
         (declare-const z U)(declare-const w U)(assert (! (distinct x y z w) :named a))",
    );
    assert_eq!(decision, Decision::Unsat);
    let checked = driver.unsat.as_ref().unwrap();
    assert!(checked.conflicts > 0, "{} conflicts", checked.conflicts);
    assert_eq!(checked.first, Some(vec![true]));
}

/// A clique larger than its sort lies outside the slot shape: the slot stage hands the script
/// back, and the datatype route refutes it with the cardinality lemma, without a conflict.
#[test]
fn a_clique_the_slot_stage_hands_back_is_refuted_by_the_cardinality_lemma() {
    let (driver, decisions, control) = single_query(
        "(declare-datatype U ((u0) (u1)))(declare-const x U)(declare-const y U)\
         (declare-const z U)(assert (distinct x y z))(check-sat)",
    );
    assert!(matches!(decisions.as_slice(), [Decision::Unsat]));
    let input = driver.script.input(&control, usize::MAX).unwrap();
    let Slotted::Fallback(Some(input), _) = slots::solve(input, control.clone()).unwrap() else {
        panic!("the slot stage decided a clique");
    };
    let (run, _) = solve_script(*input, control, usize::MAX).unwrap();
    assert_eq!(run.status, "unsat");
    assert!(run.proof.datatype[8] > 0, "{:?}", run.proof.datatype);
    assert_eq!(run.conflicts, 0);
}
