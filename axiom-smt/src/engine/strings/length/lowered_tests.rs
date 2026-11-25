//! The slice's reader of a lowered script: slots per declaration, the
//! integer test that routes a script to the slice, the reading of lengths,
//! numerals and regular expressions, and the refusals.

use super::*;
use crate::engine::strings::script::lower_script;
use crate::engine::strings::RegExpr;
use crate::query::CheckLimits;

fn read(text: &str) -> Result<LengthScript, String> {
    let control = crate::check_control::CheckControl::new(&CheckLimits::default());
    let lowered = lower_script(text, &control).map_err(|_| "not lowered".to_string())?;
    script_of(&lowered)
}

fn word(text: &str) -> Vec<CodePoint> {
    text.chars()
        .map(|c| CodePoint::new(u32::from(c)).unwrap())
        .collect()
}

#[test]
fn each_declaration_has_the_slot_of_its_sort_in_order() {
    let read =
        read("(declare-const x String)(declare-const n Int)(declare-const y String)").unwrap();
    assert_eq!(read.slots, [Slot::String(0), Slot::Int(0), Slot::String(1)]);
    assert_eq!((read.script.string_vars, read.script.int_vars), (2, 1));
}

#[test]
fn a_script_states_integers_by_an_integer_constant_or_a_comparison() {
    let strings = "(declare-const x String)(assert (or (str.in_re x re.all) (= x \"a\")))";
    assert!(!read(strings).unwrap().has_integers());
    assert!(read("(declare-const x String)(declare-const n Int)")
        .unwrap()
        .has_integers());
    let nested = "(declare-const x String)(assert (or (= x \"a\") (not (< (str.len x) 2))))";
    assert!(read(nested).unwrap().has_integers());
}

#[test]
fn lengths_numerals_and_sums_are_read() {
    let read =
        read("(declare-const x String)(declare-const n Int)(assert (<= (str.len x) (+ n 2)))")
            .unwrap();
    assert_eq!(
        read.script.assertions,
        [Formula::Compare(
            IntTerm::Len(0),
            IntRelation::Le,
            IntTerm::Add(vec![IntTerm::Var(0), IntTerm::Const(ExactInteger::from(2))]),
        )]
    );
}

#[test]
fn memberships_read_their_language_and_concatenations_their_pieces() {
    let read = read(
        "(declare-const x String)(declare-const y String)(assert (str.in_re x (re.* (str.to_re \"ab\"))))(assert (str.in_re (str.++ x \"c\" y) re.all))",
    )
    .unwrap();
    assert_eq!(
        read.script.assertions,
        [
            Formula::InRe {
                var: 0,
                language: RegExpr::Star(Box::new(RegExpr::ToRe { word: word("ab") })),
            },
            Formula::InConcat {
                pieces: vec![Piece::Var(0), Piece::Word(word("c")), Piece::Var(1)],
                language: RegExpr::All,
            },
        ]
    );
}

#[test]
fn shapes_outside_the_slice_are_refused() {
    for text in [
        "(declare-const b Bool)",
        "(declare-const x String)(declare-const y String)(assert (= x y))",
        "(declare-const n Int)(assert (= n -2))",
        "(declare-const x String)(assert (= (str.to_int x) 1))",
        "(declare-const x String)(assert (= (str.len (str.++ x x)) 1))",
    ] {
        assert!(read(text).is_err(), "{text}");
    }
}

#[test]
fn a_term_past_the_depth_bound_is_refused() {
    use crate::engine::strings::script::Declaration;
    let nested = |depth: usize| {
        let mut form = Form::List(vec![
            Form::Sym("=".into()),
            Form::Sym("x".into()),
            Form::Str(word("a")),
        ]);
        for _ in 0..depth {
            form = Form::List(vec![Form::Sym("not".into()), form]);
        }
        Lowered {
            originals: None,
            reglan: None,
            declarations: vec![Declaration {
                name: "x".into(),
                sort: Form::Sym("String".into()),
            }],
            assertions: vec![form],
        }
    };
    // The solver thread's stack holds the reader's recursion; a test thread's
    // default stack does not. The literal under the innermost equality sits
    // one level below the last negation, so the bound falls on the negation
    // count one short of it.
    let (deep, shallow) = std::thread::Builder::new()
        .stack_size(256 * 1024 * 1024)
        .spawn(move || {
            (
                script_of(&nested(MAX_DEPTH as usize - 1)).err(),
                script_of(&nested(MAX_DEPTH as usize - 2)).is_ok(),
            )
        })
        .unwrap()
        .join()
        .unwrap();
    assert_eq!(deep.as_deref(), Some("a term beyond the depth bound"));
    assert!(shallow);
}
