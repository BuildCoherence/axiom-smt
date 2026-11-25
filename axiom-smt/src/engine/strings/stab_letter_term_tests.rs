//! The original-term evaluator applies a nested replacement chain from the
//! inside out.

use super::*;
use crate::query::CheckLimits;

fn letter(c: char) -> CodePoint {
    CodePoint::new(u32::from(c)).unwrap()
}

fn replace_all(input: Form, from: char, to: char) -> Form {
    Form::List(vec![
        Form::Sym("str.replace_all".to_string()),
        input,
        Form::Str(vec![letter(from)]),
        Form::Str(vec![letter(to)]),
    ])
}

#[test]
fn a_nested_replacement_chain_applies_the_inner_replacement_first() {
    let system = LetterSystem {
        names: vec!["y".to_string()],
        declarations: Vec::new(),
        assertions: Vec::new(),
        source: 0,
        chain: Vec::new(),
        target: Vec::new(),
        needle: Vec::new(),
        pins: Vec::new(),
        rewrite: LetterRewrite {
            source: 0,
            chain: Vec::new(),
            pin: 0,
            containment: 0,
            needle_pin: None,
        },
    };
    let nested = replace_all(replace_all(Form::Sym("y".to_string()), 'a', 'b'), 'b', 'c');
    let control = CheckControl::new(&CheckLimits::default());
    let mut meter = Meter::new(NfaBudget::new(1_000, 1_000, 1_000), &control).unwrap();
    let value = term(&nested, &system, &[vec![letter('a')]], &mut meter).unwrap();
    assert_eq!(value, Some(vec![letter('c')]));
}
