use super::replay_reader;
use super::stab::Piece;
use super::stab_reader;

fn assert_literal(literal: &str, expected: &[u32]) {
    let source = format!("(declare-const x String) (assert (= x {literal})) (check-sat)");
    let system = stab_reader::read_text(&source).unwrap();
    let [Piece::Lit(word)] = system.equations[0].rhs.as_slice() else {
        panic!("the literal remains on the equation's right side");
    };
    assert_eq!(
        word.iter().map(|c| c.as_u32()).collect::<Vec<_>>(),
        expected,
        "stabilization: {literal}"
    );
    let model = replay_reader::read_text(&source).unwrap();
    assert_eq!(
        model.pins[0]
            .2
            .iter()
            .map(|c| c.as_u32())
            .collect::<Vec<_>>(),
        expected,
        "replay: {literal}"
    );
}

#[test]
fn literal_ascii_a_is_a() {
    assert_literal(r#""A""#, &[0x41]);
}

#[test]
fn literal_fixed_unicode_a_is_a() {
    assert_literal(r#""\u0041""#, &[0x41]);
}

#[test]
fn literal_braced_unicode_a_is_a() {
    assert_literal(r#""\u{41}""#, &[0x41]);
}

#[test]
fn literal_backslashes_remain_two_characters() {
    assert_literal(r#""\\""#, &[0x5c, 0x5c]);
}

#[test]
fn literal_last_alphabet_point_is_one_character() {
    assert_literal(r#""\u{2FFFF}""#, &[0x2ffff]);
}

#[test]
fn literal_out_of_alphabet_escape_remains_literal() {
    assert_literal(r#""\u{30000}""#, &[92, 117, 123, 51, 48, 48, 48, 48, 125]);
}

#[test]
fn literal_empty_braced_escape_remains_literal() {
    assert_literal(r#""\u{}""#, &[92, 117, 123, 125]);
}

#[test]
fn literal_doubled_quote_is_one_character() {
    assert_literal(r#""""""#, &[0x22]);
}

#[test]
fn literal_long_braced_escape_remains_literal() {
    assert_literal(
        r#""\u{000041}""#,
        &[92, 117, 123, 48, 48, 48, 48, 52, 49, 125],
    );
}

#[test]
fn literal_invalid_fixed_escape_remains_literal() {
    assert_literal(r#""\u2CXA""#, &[92, 117, 50, 67, 88, 65]);
}

#[test]
fn literal_fixed_escape_consumes_exactly_four_digits() {
    assert_literal(r#""\u0041B""#, &[0x41, 0x42]);
}

#[test]
fn literal_surrogate_is_a_theory_code_point() {
    assert_literal(r#""\uD800""#, &[0xd800]);
}

#[test]
fn literal_raw_non_ascii_is_refused_by_both_readers() {
    let source = "(declare-const x String) (assert (= x \"é\"))";
    assert!(stab_reader::read_text(source).is_err());
    assert!(replay_reader::read_text(source).is_err());
}

#[test]
fn literal_source_spelling_is_validated() {
    let forms = stab_reader::read_forms(r#""A""#).unwrap();
    assert!(replay_reader::to_form(&forms[0], "").is_err());
    assert!(replay_reader::to_form(&forms[0], r#""B""#).is_err());
}

#[test]
fn literal_raw_control_character_is_refused_by_both_readers() {
    let source = "(declare-const x String) (assert (= x \"\n\"))";
    assert!(stab_reader::read_text(source).is_err());
    assert!(replay_reader::read_text(source).is_err());
}
