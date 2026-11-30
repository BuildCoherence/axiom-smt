use super::*;
use crate::engine::strings::stab_reader::lowered_text;
use crate::query::CheckLimits;

fn live() -> Rc<CheckControl> {
    Rc::new(CheckControl::new(&CheckLimits::default()))
}

#[test]
fn encoded_predicates_supply_checked_delimiter_models() {
    let text = r#"(declare-const header String)(declare-const key String)(declare-const other String)
        (assert (not (= (ite (= key "field") 1 0) 0)))
        (assert (not (= (ite (str.contains header "=") 1 0) 0)))
        (assert (not (= (str.indexof header "=" 0) (- 1))))
        (assert (> (str.indexof header "=" 0) 0))
        (assert (str.contains (str.substr header (+ 1 (str.indexof header "=" 0)) (str.len header)) "H"))
        (assert (str.contains (str.replace header "H" "h") "I"))
        (assert (not (= (str.len other) 0)))
        (assert (not (str.contains other "=")))"#;
    let lowered = lowered_text(text).unwrap();
    assert_eq!(recover(&lowered, &live()), Some(Recovery::Sat));
    assert_eq!(decide_script(text, &live()).unwrap(), ScriptAnswer::Sat);
}

#[test]
fn delimiter_candidates_preserve_required_prefix_and_suffix() {
    let text = r#"(declare-const x String)
        (assert (str.prefixof "scheme://" x))
        (assert (str.suffixof ".end" x))
        (assert (str.contains x "="))
        (assert (> (str.indexof x "=" 0) 0))"#;
    assert_eq!(
        recover(&lowered_text(text).unwrap(), &live()),
        Some(Recovery::Sat)
    );
}

#[test]
fn nested_substrings_keep_pins_and_delimiter_order() {
    let text = r#"(declare-const x String)
        (define-fun after () String (str.substr x 7 (- (str.len x) 7)))
        (define-fun authority () String (str.substr after 0 (str.indexof after "/" 0)))
        (define-fun host () String (str.substr authority 5 (- (str.len authority) 5)))
        (define-fun first () String (str.substr host 0 (str.indexof host "," 0)))
        (assert (str.prefixof "kind://" x))
        (assert (str.prefixof "u:pw@" authority))
        (assert (str.contains after "/"))(assert (str.contains authority "@"))
        (assert (str.contains host ","))(assert (str.contains first "N"))
        (assert (= (str.indexof first ":" 0) (- 1)))
        (assert (= (str.len (str.substr host (+ 1 (str.indexof host "," 0))
                               (str.len host))) 0))"#;
    assert_eq!(
        recover(&lowered_text(text).unwrap(), &live()),
        Some(Recovery::Sat)
    );
    assert_eq!(decide_script(text, &live()).unwrap(), ScriptAnswer::Sat);
    let pinned = text.to_owned() + r#"(assert (= x "wrong"))"#;
    assert_eq!(recover(&lowered_text(&pinned).unwrap(), &live()), None);
}

#[test]
fn conflicting_view_positions_and_impossible_boundaries_supply_no_answer() {
    for body in [
        r#"(assert (str.prefixof "ab" x))(assert (str.prefixof "z" (str.substr x 1 1)))"#,
        r#"(assert (str.contains (str.substr x 0 (str.indexof x "," 0)) ","))"#,
    ] {
        let text = format!("(declare-const x String)(assert (str.contains x \",\")){body}");
        assert_eq!(recover(&lowered_text(&text).unwrap(), &live()), None);
    }
}

#[test]
fn view_candidates_keep_exclusions_replacement_letters_and_nonempty_tails() {
    let text = r#"(declare-const x String)
        (define-fun after () String (str.substr x 7 (- (str.len x) 7)))
        (define-fun authority () String (str.substr after 0 (str.indexof after "/" 0)))
        (define-fun host () String (str.substr authority 5 (- (str.len authority) 5)))
        (define-fun first () String (str.substr host 0 (str.indexof host "," 0)))
        (assert (str.prefixof "kind://" x))
        (assert (not (str.contains (str.substr authority 0 (- 4 0)) "@")))
        (assert (str.contains authority "@"))(assert (str.contains after "/"))
        (assert (str.contains host ","))(assert (str.contains first "N"))
        (assert (str.contains (str.replace first "N" "n") "P"))
        (assert (not (= (str.len (str.substr after (+ 1 (str.indexof after "/" 0))
                                      (str.len after))) 0)))
        (assert (= (str.len (str.substr host (+ 1 (str.indexof host "," 0))
                               (str.len host))) 0))"#;
    assert_eq!(
        recover(&lowered_text(text).unwrap(), &live()),
        Some(Recovery::Sat)
    );
    assert_eq!(decide_script(text, &live()).unwrap(), ScriptAnswer::Sat);
}

#[test]
fn decimal_candidates_cover_carries_and_distinct_inputs() {
    let text = r#"(declare-const x String)(declare-const y String)
        (assert (= (str.len x) 2))(assert (= (str.len y) 2))
        (assert (>= (str.to_int x) 10))(assert (>= (str.to_int y) 10))
        (assert (>= (+ (str.to_int (str.at x 1)) (str.to_int (str.at y 1))) 10))
        (assert (< (+ 1 (str.to_int (str.at x 0)) (str.to_int (str.at y 0))) 10))"#;
    assert_eq!(
        recover(&lowered_text(text).unwrap(), &live()),
        Some(Recovery::Sat)
    );
    assert_eq!(decide_script(text, &live()).unwrap(), ScriptAnswer::Sat);
}

#[test]
fn decimal_candidates_preserve_leading_zero_length_and_unicode() {
    let text = r#"(declare-const x String)(declare-const y String)
        (assert (= y "\u{3bb}"))(assert (= (str.len x) 3))
        (assert (= (str.to_int x) 0))(assert (= (str.len y) 1))"#;
    assert_eq!(
        recover(&lowered_text(text).unwrap(), &live()),
        Some(Recovery::Sat)
    );
}

#[test]
fn unsuccessful_proposals_supply_no_refutation() {
    for assertions in [
        "(assert (str.contains x \"=\"))(assert (not (str.contains x \"=\")))",
        "(assert (= (str.to_int x) 1))(assert (= (str.to_int x) 2))",
        "(assert false)(assert (= (str.indexof x \"=\" 0) 1))",
        "(assert (str.contains x y))",
    ] {
        let text = format!("(declare-const x String)(declare-const y String){assertions}");
        assert_eq!(recover(&lowered_text(&text).unwrap(), &live()), None);
    }
}

#[test]
fn parsed_originals_veto_a_dropped_assertion_and_planted_values() {
    let text = "(declare-const x String)(assert false)(assert (str.contains x \"=\"))\
                (assert (= (str.indexof x \"=\" 0) 1))";
    let mut lowered = lowered_text(text).unwrap();
    lowered.assertions.remove(0);
    assert_eq!(recover(&lowered, &live()), None);
    let good = lowered_text(
        "(declare-const x String)(assert (str.contains x \"=\"))\
                             (assert (> (str.indexof x \"=\" 0) 0))(assert (str.suffixof \"=\" x))",
    )
    .unwrap();
    let previous = PLANTED.with(|plant| plant.replace(true));
    let result = recover(&good, &live());
    PLANTED.with(|plant| plant.set(previous));
    assert_eq!(result, None);
}

#[test]
fn disjunctions_do_not_turn_conditional_pins_into_answers() {
    let text = r#"(declare-const x String)(declare-const y String)
        (assert (or (= y "a") (= y "b")))
        (assert (not (= y "a")))(assert (not (= y "b")))
        (assert (> (str.indexof x "=" 0) 0))"#;
    assert_eq!(recover(&lowered_text(text).unwrap(), &live()), None);
}

#[test]
fn proposal_work_exhaustion_keeps_the_parent_live() {
    let lowered = lowered_text("(declare-const x String)(assert (= (str.to_int x) 1))").unwrap();
    let parent = live();
    let local = Rc::new(parent.within_work(1));
    assert_eq!(recover(&lowered, &local), None);
    assert_eq!(parent.poll(), Ok(()));
}

#[test]
fn parsed_originals_judge_position_specific_decimal_proposals() {
    let text = r#"(declare-const x String)
        (assert (= (str.len x) 8))
        (assert (= (str.at x 0) "1"))(assert (= (str.at x 1) "0"))
        (assert (= (str.at x 5) "0"))
        (assert (> (str.to_int (str.substr x 2 3)) 255))
        (assert (< (str.to_int (str.substr x 2 3)) 300))"#;
    let lowered = lowered_text(text).unwrap();
    assert_eq!(recover(&lowered, &live()), Some(Recovery::Sat));
    assert_eq!(decide_script(text, &live()).unwrap(), ScriptAnswer::Sat);
    let previous = PLANTED.with(|plant| plant.replace(true));
    let result = recover(&lowered, &live());
    PLANTED.with(|plant| plant.set(previous));
    assert_eq!(result, None);
    let mut missing = lowered_text(&format!("{text}(assert false)")).unwrap();
    missing.assertions.pop();
    assert_eq!(recover(&missing, &live()), None);
}

#[test]
fn aliases_reconstruct_delimited_components_before_original_evaluation() {
    let text = r#"(declare-const root String)(declare-const a String)(declare-const b String)
        (assert (= a (str.substr root 0 (str.indexof root ":" 0))))
        (assert (= b (str.substr root (+ 1 (str.indexof root ":" 0)) (str.len root))))
        (assert (= (str.len a) 3))(assert (= (str.len b) 2))
        (assert (= (str.at a 0) "a"))(assert (= (str.at a 2) "b"))
        (assert (= (str.at b 0) "c"))(assert (= (str.at b 1) "1"))
        (assert (str.contains "0123456789abcdef" (str.at a 1)))
        (assert (not (str.contains a ":")))"#;
    let lowered = lowered_text(text).unwrap();
    assert_eq!(recover(&lowered, &live()), Some(Recovery::Sat));
    let previous = PLANTED.with(|flag| flag.replace(true));
    assert_eq!(recover(&lowered, &live()), None);
    PLANTED.with(|flag| flag.set(previous));
}
