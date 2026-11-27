use super::*;
use crate::certify::bv_eval::{Value, Word};
use crate::certify::quantified_eval::bit_vector as evaluator;
use crate::command::execute;
use crate::query::{CheckLimits, Logic, SessionConfig};
use crate::reader::{ReadOutcome, SExprReader};
use crate::session::Session;
use crate::term::BitVectorOperator;

fn snapshot(body: &str) -> QuerySnapshot {
    let mut session = Session::try_with_config(SessionConfig {
        logic: Logic::Bv,
        ..SessionConfig::default()
    })
    .unwrap();
    let mut reader = SExprReader::new("instance-operations.smt2");
    reader.feed(body.as_bytes()).unwrap();
    reader.finish();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        execute(&mut session, form, CheckLimits::default()).unwrap();
    }
    session.prepare_query(&[], CheckLimits::default()).unwrap()
}

fn captured_sort(snapshot: &QuerySnapshot, width: u32) -> Sort {
    snapshot
        .live_sorts()
        .find(|&(sort, _)| snapshot.bit_vector_width(sort) == Some(width))
        .unwrap()
        .0
}

fn operation(operator: Operator) -> crate::term::BitVectorOperation {
    let Operator::BitVector(operation) = operator else {
        panic!("expected a bit-vector operation");
    };
    operation
}

const TWO_WIDTHS: &str = "(assert (forall ((x (_ BitVec 4))) (= x x)))
    (assert (forall ((y (_ BitVec 8))) (= y y)))";

#[test]
fn generated_logical_shift_has_a_genuine_fixed_width_signature_and_meaning() {
    let mut snapshot = snapshot(TWO_WIDTHS);
    let sort = captured_sort(&snapshot, 8);
    let operator = snapshot
        .extend_bit_vector_logical_shift_right(sort)
        .unwrap();
    let descriptor = snapshot.bit_vector_descriptor(operation(operator)).unwrap();
    assert_eq!(descriptor.operator, Some(BitVectorOperator::Lshr));
    assert_eq!(descriptor.literal, None);
    assert_eq!(descriptor.arguments, [sort, sort]);
    assert_eq!(descriptor.result, sort);
    assert_eq!(descriptor.width, Some(8));
    let value = evaluator::operation(
        &snapshot,
        operator,
        sort,
        &[
            Value::Word(Word::from_u64(8, 128)),
            Value::Word(Word::from_u64(8, 1)),
        ],
        &CheckControl::new(&CheckLimits::default()),
        100,
    )
    .unwrap();
    assert_eq!(value, Value::Word(Word::from_u64(8, 64)));
}

#[test]
fn generated_logical_shifts_deduplicate_captured_and_overlay_descriptors() {
    let mut captured = snapshot(
        "(assert (forall ((x (_ BitVec 8)))
            (= (bvlshr x #x01) (bvlshr x #x01))))",
    );
    let sort = captured_sort(&captured, 8);
    let existing = captured
        .support
        .bit_vectors
        .iter()
        .find(|(_, descriptor)| descriptor.operator == Some(BitVectorOperator::Lshr))
        .map(|(&operation, _)| Operator::BitVector(operation))
        .unwrap();
    assert_eq!(
        captured
            .extend_bit_vector_logical_shift_right(sort)
            .unwrap(),
        existing
    );
    assert!(captured.instance_operations.is_empty());

    let mut extended = snapshot(TWO_WIDTHS);
    let sort = captured_sort(&extended, 8);
    let first = extended
        .extend_bit_vector_logical_shift_right(sort)
        .unwrap();
    assert_eq!(
        extended
            .extend_bit_vector_logical_shift_right(sort)
            .unwrap(),
        first
    );
    assert_eq!(extended.instance_operations.len(), 1);
}

#[test]
fn generated_operation_overlays_preserve_capture_originals_and_existing_handles() {
    let mut extended = snapshot(TWO_WIDTHS);
    let original = extended.clone();
    let original_roots: Vec<_> = original
        .original_view()
        .unwrap()
        .assertions()
        .map(|assertion| (assertion.id, assertion.source))
        .collect();
    let narrow = captured_sort(&extended, 4);
    let wide = captured_sort(&extended, 8);
    let literal = extended.extend_bit_vector_literal(wide, "128").unwrap();
    let literal_descriptor = extended
        .bit_vector_descriptor(operation(literal))
        .unwrap()
        .clone();
    let first = extended
        .extend_bit_vector_logical_shift_right(wide)
        .unwrap();
    let first_descriptor = extended
        .bit_vector_descriptor(operation(first))
        .unwrap()
        .clone();
    let shared = extended.clone();
    let second = extended
        .extend_bit_vector_logical_shift_right(narrow)
        .unwrap();
    assert_ne!(first, second);
    assert_eq!(
        extended.bit_vector_descriptor(operation(first)),
        Some(&first_descriptor)
    );
    assert_eq!(
        extended.bit_vector_descriptor(operation(literal)),
        Some(&literal_descriptor)
    );
    assert_eq!(
        extended.extend_bit_vector_literal(wide, "128").unwrap(),
        literal
    );
    assert!(shared.bit_vector_descriptor(operation(second)).is_none());
    assert!(original.bit_vector_descriptor(operation(first)).is_none());
    assert!(extended.same_capture(&original));
    assert!(std::ptr::eq(
        extended.quantified_originals().unwrap(),
        original.quantified_originals().unwrap()
    ));
    assert_eq!(
        extended
            .original_view()
            .unwrap()
            .assertions()
            .map(|assertion| (assertion.id, assertion.source))
            .collect::<Vec<_>>(),
        original_roots
    );
    let descriptor = extended.bit_vector_descriptor(operation(second)).unwrap();
    assert_eq!(descriptor.arguments, [narrow, narrow]);
    assert_eq!(descriptor.result, narrow);
    assert_eq!(descriptor.width, Some(4));
}

#[test]
fn logical_shift_extensions_refuse_foreign_and_nonword_sorts_without_mutation() {
    let mut snapshot = snapshot(TWO_WIDTHS);
    let mut context = Context::new();
    let foreign = context.bit_vector_sort(8).unwrap();
    let boolean = snapshot.bool_sort();
    for sort in [foreign, boolean] {
        assert_eq!(
            snapshot.extend_bit_vector_logical_shift_right(sort),
            Err(OriginalCaptureError::ForeignSource)
        );
        assert!(snapshot.instance_operations.is_empty());
    }
}

#[test]
fn generated_left_shifts_have_exact_signatures_and_saturating_meaning() {
    let mut snapshot = snapshot(
        "(assert (forall ((x (_ BitVec 1))) (= x x)))
         (assert (forall ((y (_ BitVec 65))) (= y y)))",
    );
    let high: rug::Integer = rug::Integer::from(1) << 64u32;
    for (width, input, amount, expected) in [
        (1, rug::Integer::from(1), 0, rug::Integer::from(1)),
        (1, rug::Integer::from(1), 1, rug::Integer::from(0)),
        (65, rug::Integer::from(1), 64, high.clone()),
        (65, high, 1, rug::Integer::from(0)),
        (65, rug::Integer::from(1), 65, rug::Integer::from(0)),
        (65, rug::Integer::from(1), 66, rug::Integer::from(0)),
    ] {
        let sort = captured_sort(&snapshot, width);
        let operator = snapshot.extend_bit_vector_shift_left(sort).unwrap();
        let descriptor = snapshot.bit_vector_descriptor(operation(operator)).unwrap();
        assert_eq!(descriptor.operator, Some(BitVectorOperator::Shl));
        assert_eq!(descriptor.literal, None);
        assert_eq!(descriptor.arguments, [sort, sort]);
        assert_eq!(descriptor.result, sort);
        assert_eq!(descriptor.width, Some(width));
        let value = evaluator::operation(
            &snapshot,
            operator,
            sort,
            &[
                Value::Word(Word::try_from_int(width, input).unwrap()),
                Value::Word(Word::from_u64(width, amount)),
            ],
            &CheckControl::new(&CheckLimits::default()),
            1_000,
        )
        .unwrap();
        assert_eq!(
            value,
            Value::Word(Word::try_from_int(width, expected).unwrap()),
            "width {width}, amount {amount}"
        );
    }
}

#[test]
fn generated_left_shifts_deduplicate_without_aliasing_right_shifts() {
    let mut captured = snapshot(
        "(assert (forall ((x (_ BitVec 8)))
            (= (bvshl x #x01) (bvshl x #x01))))",
    );
    let sort = captured_sort(&captured, 8);
    let existing = captured
        .support
        .bit_vectors
        .iter()
        .find(|(_, descriptor)| descriptor.operator == Some(BitVectorOperator::Shl))
        .map(|(&operation, _)| Operator::BitVector(operation))
        .unwrap();
    assert_eq!(
        captured.extend_bit_vector_shift_left(sort).unwrap(),
        existing
    );
    assert!(captured.instance_operations.is_empty());

    let mut extended = snapshot(TWO_WIDTHS);
    let sort = captured_sort(&extended, 8);
    let left = extended.extend_bit_vector_shift_left(sort).unwrap();
    assert_eq!(extended.extend_bit_vector_shift_left(sort).unwrap(), left);
    let right = extended
        .extend_bit_vector_logical_shift_right(sort)
        .unwrap();
    assert_ne!(left, right);
    assert_eq!(
        extended
            .bit_vector_descriptor(operation(right))
            .unwrap()
            .operator,
        Some(BitVectorOperator::Lshr)
    );
    assert_eq!(extended.instance_operations.len(), 2);
}

#[test]
fn generated_left_shifts_keep_clones_and_original_capture_isolated() {
    let mut extended = snapshot(TWO_WIDTHS);
    let original = extended.clone();
    let original_roots: Vec<_> = original
        .original_view()
        .unwrap()
        .assertions()
        .map(|assertion| (assertion.id, assertion.source))
        .collect();
    let narrow = captured_sort(&extended, 4);
    let wide = captured_sort(&extended, 8);
    let first = extended.extend_bit_vector_shift_left(wide).unwrap();
    let first_descriptor = extended
        .bit_vector_descriptor(operation(first))
        .unwrap()
        .clone();
    let shared = extended.clone();
    let second = extended.extend_bit_vector_shift_left(narrow).unwrap();
    assert_ne!(first, second);
    assert_eq!(
        extended.bit_vector_descriptor(operation(first)),
        Some(&first_descriptor)
    );
    assert_eq!(
        shared.bit_vector_descriptor(operation(first)),
        Some(&first_descriptor)
    );
    assert!(shared.bit_vector_descriptor(operation(second)).is_none());
    assert!(original.bit_vector_descriptor(operation(first)).is_none());
    assert!(extended.same_capture(&original));
    assert!(std::ptr::eq(
        extended.quantified_originals().unwrap(),
        original.quantified_originals().unwrap()
    ));
    assert_eq!(
        extended
            .original_view()
            .unwrap()
            .assertions()
            .map(|assertion| (assertion.id, assertion.source))
            .collect::<Vec<_>>(),
        original_roots
    );
    let descriptor = extended.bit_vector_descriptor(operation(second)).unwrap();
    assert_eq!(descriptor.arguments, [narrow, narrow]);
    assert_eq!(descriptor.result, narrow);
    assert_eq!(descriptor.width, Some(4));
}

#[test]
fn left_shift_extensions_refuse_foreign_and_nonword_sorts_without_mutation() {
    let mut snapshot = snapshot(TWO_WIDTHS);
    let sort = captured_sort(&snapshot, 8);
    snapshot.extend_bit_vector_shift_left(sort).unwrap();
    let original = snapshot.clone();
    let mut context = Context::new();
    let foreign = context.bit_vector_sort(8).unwrap();
    let boolean = snapshot.bool_sort();
    for sort in [foreign, boolean] {
        assert_eq!(
            snapshot.extend_bit_vector_shift_left(sort),
            Err(OriginalCaptureError::ForeignSource)
        );
        assert_eq!(snapshot.instance_operations, original.instance_operations);
        assert!(snapshot.same_capture(&original));
    }
}

#[test]
fn generated_negations_have_exact_unary_signatures_and_modular_meaning() {
    let mut snapshot = snapshot(
        "(assert (forall ((x (_ BitVec 1))) (= x x)))
         (assert (forall ((y (_ BitVec 65))) (= y y)))",
    );
    let modulus: rug::Integer = rug::Integer::from(1) << 65u32;
    let ones = rug::Integer::from(&modulus - 1);
    let high: rug::Integer = rug::Integer::from(1) << 64u32;
    for (width, input, expected) in [
        (1, rug::Integer::from(0), rug::Integer::from(0)),
        (1, rug::Integer::from(1), rug::Integer::from(1)),
        (65, rug::Integer::from(0), rug::Integer::from(0)),
        (65, rug::Integer::from(1), ones.clone()),
        (65, high.clone(), high),
        (65, ones, rug::Integer::from(1)),
    ] {
        let sort = captured_sort(&snapshot, width);
        let operator = snapshot.extend_bit_vector_negate(sort).unwrap();
        let descriptor = snapshot.bit_vector_descriptor(operation(operator)).unwrap();
        assert_eq!(descriptor.operator, Some(BitVectorOperator::Negate));
        assert_eq!(descriptor.literal, None);
        assert_eq!(descriptor.arguments, [sort]);
        assert_eq!(descriptor.result, sort);
        assert_eq!(descriptor.width, Some(width));
        let value = evaluator::operation(
            &snapshot,
            operator,
            sort,
            &[Value::Word(Word::try_from_int(width, input).unwrap())],
            &CheckControl::new(&CheckLimits::default()),
            1_000,
        )
        .unwrap();
        assert_eq!(
            value,
            Value::Word(Word::try_from_int(width, expected).unwrap()),
            "width {width}"
        );
    }
}

#[test]
fn generated_negations_deduplicate_captured_and_overlay_descriptors() {
    let mut captured = snapshot(
        "(assert (forall ((x (_ BitVec 8)))
            (= (bvneg x) (bvneg x))))",
    );
    let sort = captured_sort(&captured, 8);
    let existing = captured
        .support
        .bit_vectors
        .iter()
        .find(|(_, descriptor)| descriptor.operator == Some(BitVectorOperator::Negate))
        .map(|(&operation, _)| Operator::BitVector(operation))
        .unwrap();
    assert_eq!(captured.extend_bit_vector_negate(sort).unwrap(), existing);
    assert!(captured.instance_operations.is_empty());

    let mut extended = snapshot(TWO_WIDTHS);
    let sort = captured_sort(&extended, 8);
    let first = extended.extend_bit_vector_negate(sort).unwrap();
    assert_eq!(extended.extend_bit_vector_negate(sort).unwrap(), first);
    assert_eq!(extended.instance_operations.len(), 1);
    let shift = extended.extend_bit_vector_shift_left(sort).unwrap();
    assert_ne!(first, shift);
    assert_eq!(extended.instance_operations.len(), 2);
}

#[test]
fn generated_negations_keep_clones_and_original_capture_isolated() {
    let mut extended = snapshot(TWO_WIDTHS);
    let original = extended.clone();
    let original_roots: Vec<_> = original
        .original_view()
        .unwrap()
        .assertions()
        .map(|assertion| (assertion.id, assertion.source))
        .collect();
    let narrow = captured_sort(&extended, 4);
    let wide = captured_sort(&extended, 8);
    let first = extended.extend_bit_vector_negate(wide).unwrap();
    let first_descriptor = extended
        .bit_vector_descriptor(operation(first))
        .unwrap()
        .clone();
    let shared = extended.clone();
    let second = extended.extend_bit_vector_negate(narrow).unwrap();
    assert_ne!(first, second);
    assert_eq!(
        extended.bit_vector_descriptor(operation(first)),
        Some(&first_descriptor)
    );
    assert_eq!(
        shared.bit_vector_descriptor(operation(first)),
        Some(&first_descriptor)
    );
    assert!(shared.bit_vector_descriptor(operation(second)).is_none());
    assert!(original.bit_vector_descriptor(operation(first)).is_none());
    assert!(extended.same_capture(&original));
    assert!(std::ptr::eq(
        extended.quantified_originals().unwrap(),
        original.quantified_originals().unwrap()
    ));
    assert_eq!(
        extended
            .original_view()
            .unwrap()
            .assertions()
            .map(|assertion| (assertion.id, assertion.source))
            .collect::<Vec<_>>(),
        original_roots
    );
    let descriptor = extended.bit_vector_descriptor(operation(second)).unwrap();
    assert_eq!(descriptor.arguments, [narrow]);
    assert_eq!(descriptor.result, narrow);
    assert_eq!(descriptor.width, Some(4));
}

#[test]
fn negate_extensions_refuse_foreign_and_nonword_sorts_without_mutation() {
    let mut snapshot = snapshot(TWO_WIDTHS);
    let sort = captured_sort(&snapshot, 8);
    snapshot.extend_bit_vector_negate(sort).unwrap();
    let original = snapshot.clone();
    let mut context = Context::new();
    let foreign = context.bit_vector_sort(8).unwrap();
    let boolean = snapshot.bool_sort();
    for sort in [foreign, boolean] {
        assert_eq!(
            snapshot.extend_bit_vector_negate(sort),
            Err(OriginalCaptureError::ForeignSource)
        );
        assert_eq!(snapshot.instance_operations, original.instance_operations);
        assert!(snapshot.same_capture(&original));
    }
}
