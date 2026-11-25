use super::*;
use crate::command::execute;
use crate::query::{CheckLimits, SessionConfig};
use crate::reader::{ReadOutcome, SExprReader};
use crate::session::Session;

fn session(logic: Logic, script: &str) -> Session {
    let mut session = Session::try_with_config(SessionConfig {
        logic,
        ..Default::default()
    })
    .unwrap();
    let mut reader = SExprReader::new("quantified-ground.smt2");
    reader.feed(script.as_bytes()).unwrap();
    reader.finish();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        execute(&mut session, form, CheckLimits::default()).unwrap();
    }
    session
}

fn scalar_script() -> &'static str {
    "(declare-const x (_ BitVec 2))(assert (= x #b00))(assert (= x #b01))"
}

fn function_script() -> &'static str {
    "(declare-fun f ((_ BitVec 2)) (_ BitVec 2))
     (declare-const x (_ BitVec 2))(declare-const y (_ BitVec 2))
     (assert (= x y))(assert (distinct (f x) (f y)))"
}

fn array_script() -> &'static str {
    "(declare-const a (Array (_ BitVec 2) (_ BitVec 2)))
     (assert (distinct (select (store a #b00 #b01) #b00) #b01))"
}

#[test]
fn sealed_ground_refutations_bind_each_capture_and_logic_family() {
    let control = CheckControl::new(&CheckLimits::default());
    for (logic, script) in [
        (Logic::QfBv, scalar_script()),
        (Logic::QfUfBv, function_script()),
        (Logic::QfAbv, array_script()),
        (Logic::QfAufbv, array_script()),
    ] {
        let mut source = session(logic, script);
        let snapshot = source.prepare_query(&[], CheckLimits::default()).unwrap();
        let Some(Outcome::Unsat(checked)) = decide(&snapshot, &control) else {
            panic!("the checked ground contradiction must refute");
        };
        assert!(checked.matches(&snapshot));
        assert!(checked.matches(&snapshot.clone()));
        let mut foreign = session(logic, script);
        let foreign_snapshot = foreign.prepare_query(&[], CheckLimits::default()).unwrap();
        assert!(!checked.matches(&foreign_snapshot));
        assert!(CheckedGround::check(&snapshot, &control).is_some());
    }
}

#[test]
fn sealed_ground_does_not_treat_an_array_argument_uf_as_select() {
    let mut source = session(
        Logic::QfAufbv,
        "(declare-fun sel ((Array (_ BitVec 2) (_ BitVec 2)) (_ BitVec 2)) (_ BitVec 2))
         (declare-const a (Array (_ BitVec 2) (_ BitVec 2)))
         (declare-const x (_ BitVec 2))
         (assert (not (= (sel (store a x x) x) x)))",
    );
    let snapshot = source.prepare_query(&[], CheckLimits::default()).unwrap();
    let control = CheckControl::new(&CheckLimits::default());
    assert!(!matches!(
        decide(&snapshot, &control),
        Some(Outcome::Unsat(_))
    ));
    assert!(CheckedGround::check(&snapshot, &control).is_none());
}

#[test]
fn sealed_ground_receipt_rejects_changed_roots_declarations_and_epoch() {
    let mut source = session(Logic::QfUfBv, function_script());
    let snapshot = source.prepare_query(&[], CheckLimits::default()).unwrap();
    let control = CheckControl::new(&CheckLimits::default());
    let Some(Outcome::Unsat(mut checked)) = decide(&snapshot, &control) else {
        panic!("the checked ground contradiction must refute");
    };
    let Evidence::Uf(evidence) = &mut checked.evidence else {
        panic!("the function route retains its own receipt");
    };
    let roots = std::mem::take(&mut evidence.roots);
    assert!(!checked.matches(&snapshot));
    let Evidence::Uf(evidence) = &mut checked.evidence else {
        unreachable!();
    };
    evidence.roots = roots;
    let declarations = std::mem::take(&mut evidence.declarations);
    assert!(!checked.matches(&snapshot));
    let Evidence::Uf(evidence) = &mut checked.evidence else {
        unreachable!();
    };
    evidence.declarations = declarations;
    assert!(checked.matches(&snapshot));
    let mut foreign = session(Logic::QfUfBv, function_script());
    let foreign_snapshot = foreign.prepare_query(&[], CheckLimits::default()).unwrap();
    let foreign_checked = CheckedGround::check(&foreign_snapshot, &control).unwrap();
    let Evidence::Uf(foreign_evidence) = foreign_checked.evidence else {
        unreachable!();
    };
    let Evidence::Uf(evidence) = &mut checked.evidence else {
        unreachable!();
    };
    let receipt = std::mem::replace(&mut evidence.receipt, foreign_evidence.receipt);
    assert!(!checked.matches(&snapshot));
    let Evidence::Uf(evidence) = &mut checked.evidence else {
        unreachable!();
    };
    evidence.receipt = receipt;
    assert!(checked.matches(&snapshot));
    let Evidence::Uf(evidence) = &mut checked.evidence else {
        unreachable!();
    };
    evidence.arena = IrArena::try_new(evidence._context.bool_sort()).unwrap();
    assert!(!checked.matches(&snapshot));
}

#[test]
fn sealed_ground_refuses_unchecked_native_unsat_and_recovers() {
    let control = CheckControl::new(&CheckLimits::default());
    for (logic, script) in [
        (Logic::QfBv, scalar_script()),
        (Logic::QfUfBv, function_script()),
        (Logic::QfAbv, array_script()),
        (Logic::QfAufbv, array_script()),
    ] {
        let mut source = session(logic, script);
        let snapshot = source.prepare_query(&[], CheckLimits::default()).unwrap();
        crate::engine::encode::bv_terminal::plant_unchecked_unsat(true);
        let answer = decide(&snapshot, &control);
        let skipped = crate::engine::encode::bv_terminal::skipped_unsat();
        crate::engine::encode::bv_terminal::plant_unchecked_unsat(false);
        assert!(skipped);
        assert!(!matches!(answer, Some(Outcome::Unsat(_))));
        assert!(matches!(
            decide(&snapshot, &control),
            Some(Outcome::Unsat(_))
        ));
    }
}

fn word(bits: u64) -> Value {
    Value::Word(Word::try_from_u64(2, bits).unwrap())
}

#[test]
fn sealed_ground_decodes_scalar_constants_without_sat_authority() {
    let mut source = session(
        Logic::QfBv,
        "(declare-const x (_ BitVec 2))(declare-const p Bool)
         (assert (= x #b10))(assert p)",
    );
    let x = source.lookup_declaration("x").unwrap();
    let p = source.lookup_declaration("p").unwrap();
    let snapshot = source.prepare_query(&[], CheckLimits::default()).unwrap();
    let control = CheckControl::new(&CheckLimits::default());
    let Some(Outcome::Sat(interpretation)) = decide(&snapshot, &control) else {
        panic!("the ground model must decode");
    };
    assert_eq!(interpretation.constants.get(&x), Some(&word(2)));
    assert_eq!(interpretation.constants.get(&p), Some(&Value::Bool(true)));
    assert!(interpretation.arrays.is_empty());
    assert!(interpretation.functions.is_empty());
    assert!(CheckedGround::check(&snapshot, &control).is_none());
}

#[test]
fn sealed_ground_decodes_uf_array_rows_and_defaults_in_capture_identities() {
    let mut source = session(
        Logic::QfAufbv,
        "(declare-const a (Array (_ BitVec 2) (_ BitVec 2)))
         (declare-const x (_ BitVec 2))(declare-fun f ((_ BitVec 2)) (_ BitVec 2))
         (assert (= x #b01))(assert (= (select a x) #b10))(assert (= (f x) #b11))",
    );
    let a = source.lookup_declaration("a").unwrap();
    let x = source.lookup_declaration("x").unwrap();
    let f = source.lookup_declaration("f").unwrap();
    let snapshot = source.prepare_query(&[], CheckLimits::default()).unwrap();
    let control = CheckControl::new(&CheckLimits::default());
    let Some(Outcome::Sat(interpretation)) = decide(&snapshot, &control) else {
        panic!("the ground model must decode");
    };
    assert_eq!(interpretation.constants.get(&x), Some(&word(1)));
    let array = &interpretation.arrays[&a];
    assert_eq!(array.default, word(0));
    assert_eq!(array.rows.get(&word(1)), Some(&word(2)));
    let function = &interpretation.functions[&f];
    assert_eq!(function.default, word(0));
    assert!(function
        .rows
        .iter()
        .any(|row| row.arguments == [word(1)] && row.result == word(3)));
    assert!(CheckedGround::check(&snapshot, &control).is_none());
}
