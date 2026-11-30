use super::*;
use crate::engine::strings::stab_reader::lowered_text;
use crate::query::CheckLimits;

fn candidate(text: &str, control: &Rc<CheckControl>) -> Option<Vec<ConstantValue>> {
    let lowered = lowered_text(text).unwrap();
    let free: Vec<_> = lowered
        .declarations
        .iter()
        .enumerate()
        .filter(|(_, declaration)| declaration.sort.sym_text() == Some("String"))
        .map(|(index, _)| index)
        .collect();
    let base = lowered
        .declarations
        .iter()
        .map(|declaration| defaults(&declaration.sort))
        .collect::<Option<Vec<_>>>()?;
    let values = model(&lowered, &free, &base, control)?;
    assert_eq!(
        check_values(&lowered, &values, control, ORIGINAL_WORK),
        OriginalVerdict::True
    );
    Some(values)
}

#[test]
fn decimal_positions_satisfy_zero_pins_and_slice_value_bounds() {
    let text = r#"(declare-const x String)
        (assert (= (str.len x) 8))
        (assert (str.in_re x (re.+ (re.range "0" "9"))))
        (assert (not (= (str.at x 0) "0")))
        (assert (= (str.at (str.substr x 1 7) 0) "0"))
        (assert (> (str.to_int (str.substr x (+ 1 1) 3)) 255))
        (assert (< (str.to_int (str.substr x 2 3)) 300))
        (assert (= (str.at x 5) "0"))
        (assert (< (str.to_int (str.substr x 5 3)) 255))
        (assert (not (= (str.to_int x) (- 1))))"#;
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    assert!(candidate(text, &control).is_some());
}

#[test]
fn independent_decimal_positions_supply_mixed_carries() {
    let text = r#"(declare-const x String)(declare-const y String)
        (assert (= (str.len x) 3))(assert (= (str.len y) 3))
        (assert (> (str.to_int x) 0))(assert (> (str.to_int y) 0))
        (assert (>= (+ (str.to_int (str.at x 2)) (str.to_int (str.at y 2))) 10))
        (assert (< (+ 1 (str.to_int (str.at x 1)) (str.to_int (str.at y 1))) 10))
        (assert (>= (+ (str.to_int (str.at x 0)) (str.to_int (str.at y 0))) 10))"#;
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    assert!(candidate(text, &control).is_some());
}

#[test]
fn decimal_substrings_preserve_clipping_empty_and_error_semantics() {
    let text = r#"(declare-const x String)
        (assert (= (str.len x) 2))
        (assert (= (str.to_int (str.substr x (- 1) 4)) (- 1)))
        (assert (= (str.to_int (str.at x 2)) (- 1)))
        (assert (= (str.to_int (str.substr x 1 99)) 7))
        (assert (= (str.at x 0) "0"))
        (assert (= (str.to_int x) 7))"#;
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    assert!(candidate(text, &control).is_some());
}

#[test]
fn decimal_proposals_refuse_inconsistent_digits_and_original_vetoes() {
    for assertions in [
        r#"(assert (= (str.len x) 2))(assert (= (str.at x 1) "0"))
            (assert (> (str.to_int (str.at x 1)) 0))"#,
        r#"(assert (str.in_re x (re.+ (re.range "0" "1"))))
            (assert (= (str.to_int x) 2))"#,
        r#"(assert (= x "\u{660}"))(assert (= (str.to_int x) 0))"#,
        r#"(assert (= (str.len x) 1))(assert (= (str.to_int x) 18446744073709551616))"#,
        r#"(assert (= (str.len x) 1))(assert (str.contains x "a"))"#,
    ] {
        let text = format!("(declare-const x String){assertions}");
        let control = Rc::new(CheckControl::new(&CheckLimits::default()));
        assert!(candidate(&text, &control).is_none());
    }
}

#[test]
fn numeric_candidate_work_stops_without_exhausting_parent() {
    let lowered = lowered_text("(declare-const x String)(assert (= (str.to_int x) 731))").unwrap();
    let parent = Rc::new(CheckControl::new(&CheckLimits::default()));
    let local = Rc::new(parent.within_work(1));
    assert!(model(&lowered, &[0], &[ConstantValue::Word(Vec::new())], &local).is_none());
    assert_eq!(parent.poll(), Ok(()));
}

#[test]
fn punctuated_templates_keep_fixed_characters_and_signed_numeric_fields() {
    let text = r#"(declare-const x String)
        (assert (= (str.len x) 15))
        (assert (= (str.at x 2) ":"))(assert (= (str.at x 8) "."))
        (assert (>= (str.to_int (str.substr x 0 2)) 0))
        (assert (>= (str.to_int (str.substr x 9 6)) 0))
        (assert (< (ite (str.prefixof "-" (str.substr x 6 2))
            (- (str.to_int (str.substr (str.substr x 6 2) 1 1)))
            (str.to_int (str.substr x 6 2))) 0))"#;
    let lowered = lowered_text(text).unwrap();
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    let base = vec![ConstantValue::Word(Vec::new())];
    let values = punctuated(&lowered, &[0], &base, &control).unwrap();
    assert_eq!(
        check_values(&lowered, &values, &control, ORIGINAL_WORK),
        OriginalVerdict::True
    );
    let mut wrong = values;
    let ConstantValue::Word(word) = &mut wrong[0] else {
        panic!()
    };
    word[8] = CodePoint::new(u32::from(b':')).unwrap();
    assert!(matches!(
        check_values(&lowered, &wrong, &control, ORIGINAL_WORK),
        OriginalVerdict::Vetoed(_)
    ));
    assert!(punctuated(&lowered, &[0], &base, &Rc::new(control.within_work(1))).is_none());
}
