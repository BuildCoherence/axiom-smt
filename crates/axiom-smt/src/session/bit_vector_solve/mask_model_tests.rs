use crate::command::execute;
use crate::query::{CheckLimits, Logic, SessionConfig};
use crate::reader::{ReadOutcome, SExprReader};
use crate::session::{CheckStatus, Session};

fn zero(width: usize) -> String {
    format!("#b{}", "0".repeat(width))
}

fn load(source: &str) -> Session {
    let mut session = Session::try_with_config(SessionConfig {
        logic: Logic::QfBv,
        ..Default::default()
    })
    .unwrap();
    let mut reader = SExprReader::new("mask-model");
    reader.feed(source.as_bytes()).unwrap();
    reader.finish();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        execute(&mut session, form, CheckLimits::default()).unwrap();
    }
    session
}

#[test]
fn wide_masks_keep_high_bits_extract_lists_and_distinct_widths() {
    let source = format!(
        "(declare-const x (_ BitVec 65))(declare-const y (_ BitVec 65))
         (declare-const z (_ BitVec 3))(declare-const w (_ BitVec 3))
         (assert (and (distinct #b0 ((_ extract 64 64) x))
                      (not (= ((_ extract 0 0) y) #b0))
                      (= {} (bvand x y))
                      (distinct z #b000) (= (bvand z w) #b000)))",
        zero(65)
    );
    let mut session = load(&source);
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        CheckStatus::Sat
    );
}

#[test]
fn disjoint_extract_lists_can_require_a_multibit_model() {
    let mut session = load(
        "(declare-const x (_ BitVec 2))(declare-const y (_ BitVec 2))
         (assert (distinct #b0 ((_ extract 0 0) x)))
         (assert (distinct #b0 ((_ extract 1 1) x)))
         (assert (= (bvand x y) #b00))",
    );
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        CheckStatus::Sat
    );
}

#[test]
fn self_disjoint_nonzero_word_is_unsat() {
    let mut session = load(
        "(declare-const x (_ BitVec 4))(assert (distinct #b0000 x))
         (assert (= (bvand x x) #b0000))",
    );
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        CheckStatus::Unsat
    );
}

fn satisfiable_masks() -> Session {
    load(
        "(declare-const x (_ BitVec 2))(declare-const y (_ BitVec 2))
          (assert (distinct #b00 x))(assert (distinct #b00 y))
          (assert (= (bvand x y) #b00))",
    )
}

#[test]
fn false_temporary_assumption_vetoes_the_model_and_then_recovers() {
    let mut session = satisfiable_masks();
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        CheckStatus::Sat
    );
    let declaration = session.declare("p", &[], session.bool_sort()).unwrap();
    let literal = session.apply(declaration, &[]).unwrap();
    let negative = session
        .construct(crate::term::Operator::Not, &[literal])
        .unwrap();
    session.assert(negative, None).unwrap();
    assert_eq!(
        session.check(&[literal], CheckLimits::default()).unwrap(),
        CheckStatus::Unsat
    );
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        CheckStatus::Sat
    );
}

#[test]
fn false_side_assertion_is_not_dropped() {
    let mut session = satisfiable_masks();
    let falsehood = session.bool_const(false).unwrap();
    session.assert(falsehood, None).unwrap();
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        CheckStatus::Unsat
    );
}
