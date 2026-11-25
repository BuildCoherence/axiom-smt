use super::reader::read_script;
use super::Formula;
use crate::engine::strings::replay_reader::string_literal;
use crate::reader::{ReadOutcome, SExprReader};

/// The word the reader gives the string literal `literal`, written as SMT-LIB source text.
fn word(literal: &str) -> Vec<u32> {
    let text = format!("(declare-const s String)(assert (= s {literal}))");
    let read = read_script(&text).expect("a word equality");
    let Formula::WordIs { word, .. } = &read.script.assertions[0] else {
        panic!("a word equality: {:?}", read.script.assertions[0]);
    };
    word.iter().map(|point| point.as_u32()).collect()
}
fn letters(text: &str) -> Vec<u32> {
    text.chars().map(u32::from).collect()
}

#[test]
fn a_braced_escape_with_a_sign_is_literal_text() {
    assert_eq!(word(r#""\u{+41}""#), letters(r"\u{+41}"));
}
#[test]
fn a_fixed_width_escape_with_a_sign_is_literal_text() {
    assert_eq!(word(r#""\u+041""#), letters(r"\u+041"));
}
#[test]
fn a_doubled_backslash_is_two_backslashes() {
    assert_eq!(word(r#""\\""#), letters(r"\\"));
    assert_eq!(word(r#""\\u0041""#), letters(r"\A"));
}
#[test]
fn a_doubled_quote_is_one_quote() {
    assert_eq!(word(r#""a""b""#), letters(r#"a"b"#));
}
#[test]
fn escapes_follow_the_smt_lib_rules() {
    assert_eq!(word(r#""A""#), letters("A"));
    assert_eq!(word(r#""\u{41}""#), letters("A"));
    assert_eq!(word(r#""\u{2FFFF}""#), vec![0x2FFFF]);
    assert_eq!(word(r#""\u{30000}""#), letters(r"\u{30000}"));
    assert_eq!(word(r#""\u{}""#), letters(r"\u{}"));
}
#[test]
fn a_character_outside_printable_ascii_is_refused() {
    for literal in ["\"a\tb\"", "\"é\""] {
        let text = format!("(declare-const s String)(assert (= s {literal}))");
        assert!(read_script(&text).is_err(), "{literal:?}");
    }
}
#[test]
fn a_list_is_not_a_string_literal() {
    let text = r#"("A")"#;
    let mut reader = SExprReader::new(text);
    reader.feed(text.as_bytes()).expect("the source");
    reader.finish();
    let ReadOutcome::Item(form) = reader.next_form().expect("a form") else {
        panic!("a form");
    };
    assert!(string_literal(&form, text).is_err());
}
