use super::*;
use crate::certify::bv_eval::uf::{UfError, UfNode};
use crate::engine::ir::IrId;
use crate::engine::uf_bv::{self, Limits, Original, Outcome, Stats};
use crate::query::CheckLimits;

struct Fixture {
    context: Context,
    arena: IrArena,
    source: Box<Source>,
    model: UfModel,
    declarations: Vec<Declaration>,
}

fn fixture(width: u32, boolean: bool) -> Fixture {
    let mut context = Context::new();
    let mut arena = IrArena::try_new(context.bool_sort()).unwrap();
    let word = arena.intern_bv_sort(&mut context, width).unwrap();
    let result = if boolean { context.bool_sort() } else { word };
    let function = context.declare("f", &[word, word], result).unwrap();
    let one = arena.intern_bv_constant(word, &[true]).unwrap();
    let two = arena.intern_bv_constant(word, &[false, true]).unwrap();
    let three = arena.intern_bv_constant(word, &[true, true]).unwrap();
    let left = arena
        .intern_application(function, &[word, word], result, &[one, two])
        .unwrap();
    let right = arena
        .intern_application(function, &[word, word], result, &[two, one])
        .unwrap();
    let roots: Vec<IrId> = if boolean {
        vec![
            left,
            arena
                .intern_ground(Operator::Not, result, &[right])
                .unwrap(),
        ]
    } else {
        vec![
            arena.intern_bv_equal(left, three).unwrap(),
            arena.intern_bv_equal(right, one).unwrap(),
        ]
    };
    let declarations = vec![function];
    let control = CheckControl::new(&CheckLimits::default());
    let answer = uf_bv::solve(
        &mut context,
        &mut arena,
        &Original {
            roots: &roots,
            functions: &declarations,
            declarations: &declarations,
        },
        &control,
        &Limits::default(),
        &mut Stats::default(),
    )
    .unwrap();
    let Outcome::Sat { source, model } = answer else {
        panic!("satisfiable fixture")
    };
    Fixture {
        context,
        arena,
        source,
        model,
        declarations,
    }
}

fn emitted(fixture: &Fixture) -> String {
    super::super::serialize_model(
        &fixture.context,
        &fixture.arena,
        &fixture.source,
        &fixture.model,
        &fixture.declarations,
        &CheckControl::new(&CheckLimits::default()),
    )
    .unwrap()
}

fn check(fixture: &Fixture, text: &str) -> Result<(), Error> {
    check_text(
        &fixture.context,
        &fixture.arena,
        &fixture.source,
        &fixture.model,
        &fixture.declarations,
        text,
        &CheckControl::new(&CheckLimits::default()),
    )
}

#[test]
fn dropped_serialized_row_is_rejected_against_original_query() {
    let fixture = fixture(4, false);
    let text = emitted(&fixture);
    assert!(check(&fixture, &text).is_ok());
    let dropped = "(model (define-fun |f| ((left (_ BitVec 4)) (right (_ BitVec 4))) (_ BitVec 4) (ite (and (= left (_ bv2 4)) (= right (_ bv1 4))) (_ bv1 4) (_ bv0 4))))";
    assert!(matches!(
        check(&fixture, dropped),
        Err(Error::Model(UfError::False { .. }))
    ));
}

#[test]
fn swapped_serialized_arguments_are_rejected_against_original_query() {
    let fixture = fixture(4, false);
    let text = emitted(&fixture);
    let swapped = text
        .replace("(= model_arg_0 ", "(= temporary ")
        .replace("(= model_arg_1 ", "(= model_arg_0 ")
        .replace("(= temporary ", "(= model_arg_1 ");
    assert_ne!(swapped, text);
    assert!(matches!(
        check(&fixture, &swapped),
        Err(Error::Model(UfError::False { .. }))
    ));
}

#[test]
fn reread_values_equal_in_memory_values_for_bool_and_wide_words() {
    for (width, boolean) in [(4, false), (4, true), (65, false), (128, true)] {
        let fixture = fixture(width, boolean);
        let text = emitted(&fixture);
        check(&fixture, &text).unwrap();
        let reread = parse(
            &fixture.context,
            &fixture.arena,
            &fixture.source,
            &fixture.declarations,
            &text,
            &CheckControl::new(&CheckLimits::default()),
        )
        .unwrap();
        assert_eq!(reread.values.len(), fixture.source.query.nodes.len());
        for (node, value) in fixture.source.query.nodes.iter().zip(&reread.values) {
            if matches!(node, UfNode::Apply { .. }) {
                assert!(value.is_none());
            }
        }
    }
}

#[test]
fn malformed_or_incomplete_model_text_is_rejected() {
    let fixture = fixture(4, false);
    let text = emitted(&fixture);
    for invalid in [
        "",
        "(model)",
        "(model (define-fun |f| () Bool true))",
        "(model)(model)",
    ] {
        assert!(check(&fixture, invalid).is_err(), "{invalid}");
    }
    for invalid in [
        text.replace("(model\n", "(|model|\n"),
        text.replace("(define-fun ", "(|define-fun| "),
        text.replace("(ite ", "(|ite| "),
        text.replace("(and ", "(|and| "),
        text.replace("(= ", "(|=| "),
        text.replace("|f|", "\"f\""),
        text.replace("(_ BitVec 4)", "(_ |BitVec| 4)"),
        text.replace("(_ BitVec 4)", "(_ BitVec +4)"),
        text.replace("(_ bv", "(|_| bv"),
        text.replace("(_ bv3 4)", "(_ |bv3| 4)"),
    ] {
        assert_ne!(invalid, text);
        assert!(check(&fixture, &invalid).is_err(), "{invalid}");
    }
    let quoted_formals = text
        .replace("model_arg_0", "|model_arg_0|")
        .replace("model_arg_1", "|model_arg_1|");
    check(&fixture, &quoted_formals).unwrap();
    let boolean = self::fixture(4, true);
    let boolean_text = emitted(&boolean);
    assert!(check(&boolean, &boolean_text.replace(" true", " |true|")).is_err());
    assert!(check(&boolean, &boolean_text.replace(" true", " \"true\"")).is_err());
    assert!(check(&fixture, &text.replace("(_ BitVec 4)", "(_ BitVec 3)")).is_err());
    assert!(check(
        &fixture,
        &text.replace("(= model_arg_1 ", "(= model_arg_0 ")
    )
    .is_err());
}

#[test]
fn serializer_publication_rechecks_original_query() {
    let mut fixture = fixture(4, false);
    fixture.model.functions[0].rows[0].result = Value::Word(Word::try_from_u64(4, 0).unwrap());
    let error = super::super::serialize_model(
        &fixture.context,
        &fixture.arena,
        &fixture.source,
        &fixture.model,
        &fixture.declarations,
        &CheckControl::new(&CheckLimits::default()),
    )
    .unwrap_err();
    assert!(matches!(error, Error::Model(UfError::False { .. })));
}

#[test]
fn reread_model_values_must_equal_the_in_memory_check() {
    let mut context = Context::new();
    let mut arena = IrArena::try_new(context.bool_sort()).unwrap();
    let word = arena.intern_bv_sort(&mut context, 4).unwrap();
    let function = context.declare("f", &[word, word], word).unwrap();
    let one = arena.intern_bv_constant(word, &[true]).unwrap();
    let two = arena.intern_bv_constant(word, &[false, true]).unwrap();
    let left = arena
        .intern_application(function, &[word, word], word, &[one, two])
        .unwrap();
    let right = arena
        .intern_application(function, &[word, word], word, &[two, one])
        .unwrap();
    let equal = arena.intern_bv_equal(left, right).unwrap();
    let root = arena
        .intern_ground(Operator::Not, context.bool_sort(), &[equal])
        .unwrap();
    let control = CheckControl::new(&CheckLimits::default());
    let source = Box::new(
        Source::new(&context, &arena, &[root], &[function], &control, usize::MAX).unwrap(),
    );
    let word_value = |bits| Value::Word(Word::try_from_u64(4, bits).unwrap());
    let model = UfModel {
        values: vec![None; source.query.nodes.len()],
        functions: vec![UfInterpretation {
            rows: vec![
                UfRow {
                    arguments: vec![word_value(1), word_value(2)],
                    result: word_value(3),
                },
                UfRow {
                    arguments: vec![word_value(2), word_value(1)],
                    result: word_value(1),
                },
            ],
            default: word_value(0),
        }],
    };
    let fixture = Fixture {
        context,
        arena,
        source,
        model,
        declarations: vec![function],
    };
    let text = emitted(&fixture);
    check(&fixture, &text).unwrap();
    let alternate = "(model (define-fun |f| ((a (_ BitVec 4)) (b (_ BitVec 4))) (_ BitVec 4) (ite (and (= a (_ bv1 4)) (= b (_ bv2 4))) (_ bv7 4) (ite (and (= a (_ bv2 4)) (= b (_ bv1 4))) (_ bv5 4) (_ bv0 4)))))";
    let reread = parse(
        &fixture.context,
        &fixture.arena,
        &fixture.source,
        &fixture.declarations,
        alternate,
        &control,
    )
    .unwrap();
    assert!(evaluate_original(&fixture.source.query, &reread, &control, usize::MAX).is_ok());
    assert!(matches!(
        check(&fixture, alternate),
        Err(Error::ModelValuesDiffer)
    ));
}

#[test]
fn model_text_reader_stops_before_the_form_is_complete() {
    let text = format!(
        "(model{})",
        " ".repeat(3 * crate::certify::bv_eval::uf::POLL_INTERVAL)
    );
    let mut reader = FormReader::new("model.smt2");
    let mut position = 0;
    let (control, calls) = crate::engine::uf_bv::poll_tests::clock(2);
    assert!(matches!(
        advance(&mut reader, &text, &mut position, &control),
        Err(Error::Stopped(crate::check_control::StopReason::TimedOut))
    ));
    assert_eq!(calls.get(), 2);
    assert_eq!(position, crate::certify::bv_eval::uf::POLL_INTERVAL);
    assert!(reader.form().is_none());
    let (control, calls) = crate::engine::uf_bv::poll_tests::clock(usize::MAX);
    let mut reader = FormReader::new("model.smt2");
    let mut position = 0;
    assert!(matches!(
        advance(&mut reader, &text, &mut position, &control).unwrap(),
        ReadOutcome::Item(())
    ));
    assert_eq!(calls.get(), 4);
    assert_eq!(position, text.len());
    assert!(matches!(
        advance(&mut reader, &text, &mut position, &control).unwrap(),
        ReadOutcome::Eof
    ));
    assert_eq!(calls.get(), 5);
}

#[test]
fn model_text_reader_checks_the_entire_trailing_input() {
    let text = format!(
        "(model){}(model)",
        " ".repeat(2 * crate::certify::bv_eval::uf::POLL_INTERVAL)
    );
    let control = CheckControl::new(&CheckLimits::default());
    assert!(matches!(
        definitions(&text, &control),
        Err(Error::InvalidModelShape)
    ));
    let text = format!(
        "(model){}; comment at eof",
        " ".repeat(2 * crate::certify::bv_eval::uf::POLL_INTERVAL)
    );
    assert!(definitions(&text, &control).unwrap().is_empty());
}

#[test]
fn decimal_model_value_stops_between_bounded_chunks() {
    let number = format!(
        "{}3",
        "0".repeat(2 * crate::certify::bv_eval::uf::POLL_INTERVAL)
    );
    let text = format!("(_ bv{number} 4)");
    let mut reader = FormReader::new("value.smt2");
    reader.feed(text.as_bytes()).unwrap();
    reader.finish();
    let ReadOutcome::Item(node) = reader.next_form().unwrap() else {
        panic!("value form")
    };
    let sort = BvSort::BitVec { width: 4 };
    let (control, calls) = crate::engine::uf_bv::poll_tests::clock(usize::MAX);
    assert_eq!(
        value(node, sort, &control).unwrap(),
        Value::Word(Word::try_from_u64(4, 3).unwrap())
    );
    assert_eq!(calls.get(), 3);
    let (control, calls) = crate::engine::uf_bv::poll_tests::clock(2);
    assert!(matches!(
        value(node, sort, &control),
        Err(Error::Stopped(crate::check_control::StopReason::TimedOut))
    ));
    assert_eq!(calls.get(), 2);
}

#[test]
fn decimal_model_value_rejects_wrong_width_empty_and_nondigits() {
    let control = CheckControl::new(&CheckLimits::default());
    for text in [
        "(_ bv3 3)",
        "(_ bv 4)",
        "(_ bv1x 4)",
        "(_ bv1_2 4)",
        "(_ bv16 4)",
    ] {
        let mut reader = FormReader::new("value.smt2");
        reader.feed(text.as_bytes()).unwrap();
        reader.finish();
        let ReadOutcome::Item(node) = reader.next_form().unwrap() else {
            panic!("value form")
        };
        assert!(matches!(
            value(node, BvSort::BitVec { width: 4 }, &control),
            Err(Error::InvalidModelValue(BvSort::BitVec { width: 4 }))
        ));
    }
}

#[test]
fn decimal_model_value_preserves_digits_across_chunks() {
    let number = format!(
        "1{}7",
        "0".repeat(crate::certify::bv_eval::uf::POLL_INTERVAL)
    );
    let text = format!("(_ bv{number} 4096)");
    let mut reader = FormReader::new("value.smt2");
    reader.feed(text.as_bytes()).unwrap();
    reader.finish();
    let ReadOutcome::Item(node) = reader.next_form().unwrap() else {
        panic!("value form")
    };
    let expected =
        Word::try_from_int(4096, rug::Integer::from_str_radix(&number, 10).unwrap()).unwrap();
    let (control, calls) = crate::engine::uf_bv::poll_tests::clock(usize::MAX);
    assert_eq!(
        value(node, BvSort::BitVec { width: 4096 }, &control).unwrap(),
        Value::Word(expected)
    );
    assert_eq!(calls.get(), 2);
}

#[test]
fn serialized_rows_use_lexical_condition_order() {
    let mut fixture = fixture(4, false);
    let expected = emitted(&fixture);
    assert!(
        expected.find("(= model_arg_0 (_ bv1 4))").unwrap()
            < expected.find("(= model_arg_0 (_ bv2 4))").unwrap()
    );
    fixture.model.functions[0].rows.reverse();
    assert_eq!(emitted(&fixture), expected);
}

#[test]
fn model_value_mismatch_has_a_distinct_diagnostic() {
    assert_eq!(Error::ModelValuesDiffer.to_string(), "ModelValuesDiffer");
    assert_ne!(
        Error::ModelValuesDiffer.to_string(),
        Error::InvalidModelShape.to_string()
    );
}

#[test]
fn reread_function_arguments_must_match_the_declaration() {
    let fixture = fixture(4, false);
    let text = "(model (define-fun |f| ((only (_ BitVec 4))) (_ BitVec 4) (_ bv0 4)))";
    assert!(matches!(
        parse(
            &fixture.context,
            &fixture.arena,
            &fixture.source,
            &fixture.declarations,
            text,
            &CheckControl::new(&CheckLimits::default()),
        ),
        Err(Error::InvalidModel(declaration)) if declaration == fixture.declarations[0]
    ));
}
