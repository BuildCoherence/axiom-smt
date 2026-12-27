use super::*;
use crate::engine::strings::driver::{decide_script, ScriptAnswer};
use crate::engine::strings::script::lower_script;
use crate::query::CheckLimits;
use std::rc::Rc;
fn script(assertions: &str) -> String {
    format!("(set-logic QF_SLIA)(declare-const x String){assertions}(check-sat)")
}
fn live() -> Rc<CheckControl> {
    Rc::new(CheckControl::new(&CheckLimits::default()))
}

#[test]
fn a_leading_zero_limits_the_value_of_a_decimal_slice() {
    let text = script(
        "(assert (= (str.to_int (str.at x 3)) 0))
        (assert (>= (str.to_int (str.substr x 3 2)) 10))",
    );
    let lowered = lower_script(&text, &live()).unwrap();
    assert!(refute(&lowered, &live()).is_some());
    for incomplete in [&[0, 0], &[1, 1], &[0, 2]] {
        assert!(check::verify(&lowered, incomplete, &live()).is_none());
    }
    assert_eq!(decide_script(&text, &live()).unwrap(), ScriptAnswer::Unsat);
}

#[test]
fn decimal_cover_preserves_long_words_invalid_readings_and_truncated_slices() {
    for assertions in [
        "(assert (= (str.to_int (str.at x 3)) 0))(assert (= (str.to_int (str.substr x 3 2)) 9))",
        "(assert (= (str.to_int (str.at x 42)) 7))(assert (> (str.len x) 42))",
        "(assert (= (str.to_int (str.substr x (- 1) 2)) (- 1)))",
        "(assert (= (str.to_int (str.at x 1)) (- 1)))(assert (= (str.len (str.from_int (- 9))) 0))",
        "(assert (= (str.len x) 1))(assert (= (str.to_int (str.substr x 0 4)) 4))",
        r#"(assert (str.prefixof "-" x))(assert (= (str.to_int (str.at x 0)) (- 1)))"#,
    ] {
        let lowered = lower_script(&script(assertions), &live()).unwrap();
        assert!(refute(&lowered, &live()).is_none(), "{assertions}");
    }
}
