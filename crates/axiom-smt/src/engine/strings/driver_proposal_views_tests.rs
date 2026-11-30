use super::*;
use crate::engine::strings::stab_reader::lowered_text;
use crate::query::CheckLimits;

fn live() -> Rc<CheckControl> {
    Rc::new(CheckControl::new(&CheckLimits::default()))
}

fn candidate(text: &str) -> Option<Vec<ConstantValue>> {
    let lowered = lowered_text(text).unwrap();
    let control = live();
    let demanded = super::super::demands(&lowered.assertions, &control)?;
    let names: FxHashMap<_, _> = lowered
        .declarations
        .iter()
        .enumerate()
        .map(|(index, declaration)| (declaration.name.as_str(), index))
        .collect();
    let free: Vec<_> = (0..lowered.declarations.len()).collect();
    let base = lowered
        .declarations
        .iter()
        .map(|declaration| defaults(&declaration.sort))
        .collect::<Option<Vec<_>>>()?;
    let values = model(&demanded, &names, &free, &base, &control)?;
    (check_values(&lowered, &values, &control, ORIGINAL_WORK) == OriginalVerdict::True)
        .then_some(values)
}

#[test]
fn nested_consumed_delimiters_keep_distinct_occurrences() {
    let text = r#"(declare-const x String)
        (define-fun a () String (str.substr x (+ 1 (str.indexof x "C" 0)) (str.len x)))
        (define-fun b () String (str.substr a (+ (str.indexof a "C" 0) 1) (str.len a)))
        (define-fun c () String (str.substr b (+ 1 (str.indexof b "C" 0)) (str.len b)))
        (assert (str.contains x "C"))(assert (str.contains a "C"))
        (assert (str.contains b "C"))(assert (not (str.contains c "C")))
        (assert (str.contains x "H"))"#;
    assert!(candidate(text).is_some());
}

#[test]
fn trimmed_views_preserve_literal_first_and_last_characters() {
    let text = r#"(declare-const x String)
        (define-fun a () String (str.substr x 1 (- (str.len x) 1)))
        (define-fun b () String (str.substr a 0 (- (- (str.len a) 1) 0)))
        (assert (= (str.at x 0) "\u{9}"))
        (assert (= (str.at a (- (str.len a) 1)) "\u{b}"))
        (assert (str.contains b "C"))(assert (str.contains b "I"))
        (assert (str.contains b "K"))"#;
    assert!(candidate(text).is_some());
}

#[test]
fn endpoint_pins_span_dynamic_prefix_and_tail_views() {
    let text = r#"(declare-const x String)
        (define-fun first () String (str.substr x 0 (str.indexof x "=" 0)))
        (define-fun rest () String (str.substr x (+ 1 (str.indexof x "=" 0)) (str.len x)))
        (assert (str.contains first "U"))(assert (str.contains rest "Z"))
        (assert (= (str.at first (- (str.len first) 1)) "\u{d}"))
        (assert (= (str.at rest (- (str.len rest) 1)) "\u{a}"))"#;
    assert!(candidate(text).is_some());
}

#[test]
fn contradictory_endpoint_candidates_supply_no_model() {
    for body in [
        r#"(assert (= (str.at x 0) "a"))(assert (= (str.at x 0) "b"))"#,
        r#"(assert (= (str.at x (- (str.len x) 1)) "a"))
            (assert (= (str.at x (- (str.len x) 1)) "b"))"#,
        r#"(assert (= (str.at x 0) "a"))(assert (not (str.contains x "a")))"#,
    ] {
        assert!(candidate(&format!("(declare-const x String){body}")).is_none());
    }
}

#[test]
fn view_extensions_obey_the_private_work_allowance() {
    let lowered = lowered_text(r#"(declare-const x String)(assert (str.contains x "C"))"#).unwrap();
    let parent = live();
    let limited = parent.within_work(1);
    let demanded = vec![(&lowered.assertions[0], true)];
    let names = FxHashMap::from_iter([("x", 0)]);
    assert!(model(
        &demanded,
        &names,
        &[0],
        &[ConstantValue::Word(Vec::new())],
        &limited
    )
    .is_none());
    assert_eq!(parent.poll(), Ok(()));
}

#[test]
fn unsupported_negative_views_do_not_demand_absent_delimiters() {
    let text = r#"(declare-const x String)
        (define-fun rest () String (str.substr x (+ 1 (str.indexof x "C" 0)) (str.len x)))
        (assert (str.contains x "H"))(assert (not (str.contains x "C")))
        (assert (not (str.contains rest "C")))"#;
    assert!(candidate(text).is_some());
}

#[test]
fn unrepresentable_trim_margins_supply_no_candidate() {
    let text = r#"(declare-const x String)
        (assert (str.contains (str.substr x 0
            (- (- (str.len x) 9223372036854775807) 1)) "C"))"#;
    assert!(candidate(text).is_none());
}
