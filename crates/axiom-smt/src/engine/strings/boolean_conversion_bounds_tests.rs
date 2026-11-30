use std::rc::Rc;

use super::*;
use crate::engine::strings::driver::{decide_script, ScriptAnswer};
use crate::engine::strings::stab_reader::lowered_text;
use crate::query::CheckLimits;

fn live() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

fn encoded(assertions: &str) -> (Lowered, Skeleton) {
    let lowered = lowered_text(&format!(
        "(declare-const x String)(declare-const y String)(declare-const n Int){assertions}"
    ))
    .unwrap();
    let skeleton = super::super::extended_skeleton(&lowered).unwrap();
    assert_eq!(check(&lowered, &skeleton, &live()), Ok(()));
    (lowered, skeleton)
}

#[test]
fn eager_conversion_bounds_admit_at_substrings_and_large_count_omission() {
    for assertions in [
        "(assert (= n (str.to_int (str.at x 0))))",
        "(assert (= n (str.to_int (str.substr x 0 (- (+ 1 2) 1)))))",
        "(assert (= n (str.to_int (str.substr x 0 (- 1)))))",
        "(assert (= n (str.to_int (str.substr x 0 1000000000))))",
        "(assert (= n (str.to_int x)))",
    ] {
        encoded(assertions);
    }
}

#[test]
fn conversion_bounds_reject_changed_claim_origin_and_missing_bound() {
    let (source, skeleton) = encoded("(assert (= n (str.to_int (str.at x 0))))");
    let position = skeleton
        .evidence
        .reductions
        .iter()
        .position(|reduction| matches!(reduction, Reduction::ToIntBounds { .. }))
        .unwrap();
    for wrong in [ExactInteger::from(8), ExactInteger::from(10)] {
        let mut changed = skeleton.clone();
        let Reduction::ToIntBounds { upper, .. } = &mut changed.evidence.reductions[position]
        else {
            unreachable!()
        };
        *upper = Some(wrong);
        assert!(check(&source, &changed, &live()).is_err());
    }
    let mut changed = skeleton.clone();
    let Reduction::ToIntBounds { result, .. } = &mut changed.evidence.reductions[position] else {
        unreachable!()
    };
    *result = s("n");
    assert!(check(&source, &changed, &live()).is_err());
    let mut missing = skeleton.clone();
    let Reduction::ToIntBounds { result, .. } = &missing.evidence.reductions[position] else {
        unreachable!()
    };
    let lower = missing
        .atoms
        .iter()
        .find(|atom| atom.positive == relation(">=", result.clone(), n(-1)))
        .unwrap()
        .var
        .pos();
    missing.lemmas.retain(|clause| clause.as_slice() != [lower]);
    assert!(check(&source, &missing, &live()).is_err());
}

#[test]
fn observed_digit_ranges_require_exact_guard_source_and_upper() {
    let (source, skeleton) = encoded(
        r#"
        (assert (str.in_re x (re.+ (re.range "0" "1"))))
        (assert (str.in_re y (re.* (re.range "0" "2"))))
        (assert (= n (str.to_int (str.at x 0))))"#,
    );
    let position = skeleton
        .evidence
        .reductions
        .iter()
        .position(|reduction| matches!(reduction, Reduction::DigitRange { .. }))
        .unwrap();
    let (result, guard) = match &skeleton.evidence.reductions[position] {
        Reduction::DigitRange { result, guard, .. } => (result.clone(), *guard),
        _ => unreachable!(),
    };
    let other_guard = skeleton
        .atoms
        .iter()
        .find(|atom| {
            atom.positive.head() == Some("str.in_re")
                && atom
                    .positive
                    .args()
                    .is_some_and(|args| args.first() == Some(&s("y")))
        })
        .unwrap()
        .var
        .pos();
    for wrong in [!guard, other_guard] {
        let mut changed = skeleton.clone();
        let Reduction::DigitRange { guard, .. } = &mut changed.evidence.reductions[position] else {
            unreachable!()
        };
        *guard = wrong;
        assert!(check(&source, &changed, &live()).is_err());
    }
    let mut changed = skeleton.clone();
    let Reduction::DigitRange { upper, .. } = &mut changed.evidence.reductions[position] else {
        unreachable!()
    };
    *upper = 2;
    assert!(check(&source, &changed, &live()).is_err());
    let bound = skeleton
        .atoms
        .iter()
        .find(|atom| atom.positive == relation("<=", result.clone(), n(1)))
        .unwrap()
        .var
        .pos();
    let mut missing = skeleton.clone();
    let clause = missing
        .lemmas
        .iter_mut()
        .find(|clause| clause.as_slice() == [!guard, bound])
        .unwrap();
    *clause = vec![bound];
    assert!(check(&source, &missing, &live()).is_err());
    let mut changed = skeleton;
    let definition = changed
        .evidence
        .definitions
        .iter_mut()
        .find(|definition| Some(definition.name.as_str()) == result.sym_text())
        .unwrap();
    definition.term = app("str.to_int", [app("str.at", [s("y"), n(0)])]);
    assert!(check(&source, &changed, &live()).is_err());
}

#[test]
fn digit_range_guards_preserve_nonmembers_outside_indices_and_unicode() {
    for body in [
        r#"(assert (= x "9"))(assert (not (str.in_re x (re.+ (re.range "0" "1")))))
            (assert (= (str.to_int (str.at x 0)) 9))"#,
        r#"(assert (= x "1"))(assert (str.in_re x (re.+ (re.range "0" "1"))))
            (assert (= (str.to_int (str.at x (- 1))) (- 1)))
            (assert (= (str.to_int (str.at x 1)) (- 1)))"#,
        r#"(assert (= x "\u{660}"))(assert (str.in_re x (re.+ (re.range "\u{660}" "\u{661}"))))
            (assert (= (str.to_int (str.at x 0)) (- 1)))"#,
    ] {
        let text = format!("(declare-const x String){body}");
        let lowered = lowered_text(&text).unwrap();
        let skeleton = super::super::extended_skeleton(&lowered).unwrap();
        assert_eq!(check(&lowered, &skeleton, &live()), Ok(()));
        assert_eq!(
            super::super::search(&lowered, &skeleton, &Rc::new(live())).unwrap(),
            ScriptAnswer::Sat
        );
        assert_eq!(
            decide_script(&text, &Rc::new(live())).unwrap(),
            ScriptAnswer::Sat
        );
    }
}

#[test]
fn guarded_and_universal_bounds_refute_impossible_conversion_values() {
    for body in [
        "(assert (> (str.to_int (str.at x 0)) 9))",
        "(assert (< (str.to_int x) (- 1)))",
        "(assert (> (str.to_int (str.substr x 0 2)) 99))",
        r#"(assert (str.in_re x (re.* (re.range "0" "1"))))
            (assert (> (str.to_int (str.at x n)) 1))"#,
    ] {
        let text = format!("(declare-const x String)(declare-const n Int){body}");
        assert_eq!(
            decide_script(&text, &Rc::new(live())).unwrap(),
            ScriptAnswer::Unsat
        );
    }
}
