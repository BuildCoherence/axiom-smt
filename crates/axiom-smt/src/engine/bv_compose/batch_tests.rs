use super::*;
use crate::certify::bitblast_compare::measured_compare;
use crate::engine::ir::IrArena;
use crate::query::CheckLimits;
use crate::term::Context;

#[test]
fn operation_batches_reuse_the_payload_index_without_skipping_records() {
    let control = CheckControl::new(&CheckLimits::default());
    let budget = super::tests::budget();
    let mut context = Context::new();
    let mut arena = IrArena::try_new(context.bool_sort()).unwrap();
    let small = arena.intern_bv_sort(&mut context, 5).unwrap();
    let large = arena.intern_bv_sort(&mut context, 64).unwrap();
    let mut variable = |name, sort| {
        let declaration = context.declare(name, &[], sort).unwrap();
        arena.intern_bv_variable(&context, declaration).unwrap()
    };
    let x = variable("x", small);
    let z = variable("z", small);
    let a = variable("a", large);
    let b = variable("b", large);
    let c = variable("c", large);
    let negated = arena.intern_bv_not(x).unwrap();
    let first = arena.intern_bv_equal(negated, z).unwrap();
    let sum = arena.intern_bv_add(a, b).unwrap();
    let second = arena.intern_bv_equal(sum, c).unwrap();
    let problem = arena.freeze_bv_problem(&[first, second]).unwrap();
    let mut compiled = compile_bv(&problem, &budget, &control).unwrap();
    let accepted = check_bit_blast(&compiled.payload).unwrap();
    let mut largest = (0, 0);
    for (index, operation) in compiled.operations.iter().enumerate() {
        let record = bv_record(operation, &control).unwrap();
        let (_, steps) = measured_compare(&accepted, &record, 100_000, &control).unwrap();
        largest = largest.max((steps, index));
    }
    compiled.limits.compare_work = largest.0 - 1;
    let record = bv_record(&compiled.operations[largest.1], &control).unwrap();
    assert!(matches!(
        check_bv_op_circuit_controlled(&accepted, &record, compiled.limits.compare_work, &control),
        Err(CompareError::Work(_))
    ));
    assert_eq!(
        check_operation_records(&compiled, &accepted, &control),
        Ok(compiled.operations.len())
    );
    assert_eq!(
        compiled.metrics.borrow().compare_accepted,
        compiled.operations.len()
    );
}
