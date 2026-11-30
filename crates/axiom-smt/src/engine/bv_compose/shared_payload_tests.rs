use super::tests::{budget, control};
use super::*;
use crate::engine::ir::IrArena;
use crate::term::Context;

fn compiled() -> CompiledBv {
    let mut context = Context::new();
    let mut arena = IrArena::try_new(context.bool_sort()).unwrap();
    let sort = arena.intern_bv_sort(&mut context, 8).unwrap();
    let words: Vec<_> = ["x", "y"]
        .into_iter()
        .map(|name| {
            let declaration = context.declare(name, &[], sort).unwrap();
            arena.intern_bv_variable(&context, declaration).unwrap()
        })
        .collect();
    let root = arena.intern_bv_equal(words[0], words[1]).unwrap();
    let problem = arena.freeze_bv_problem(&[root]).unwrap();
    compile_bv(&problem, &budget(), &control()).unwrap()
}

#[test]
fn cloning_a_compiled_payload_does_not_allocate() {
    let compiled = compiled();
    let allocations = crate::engine::sat::tests::measured_allocations(|| {
        std::hint::black_box(compiled.payload.clone());
    });
    println!("payload_clone_allocations={allocations}");
    assert_eq!(allocations, 0);
}

#[test]
fn mutations_in_either_payload_leave_the_other_unchanged_and_veto_admission() {
    for mutate_seal in [false, true] {
        let mut compiled = compiled();
        let original = compiled.payload.identities[0];
        if mutate_seal {
            compiled.sealed_payload.identities[0] = u32::MAX;
            assert_eq!(compiled.payload.identities[0], original);
        } else {
            compiled.payload.identities[0] = u32::MAX;
            assert_eq!(compiled.sealed_payload.identities[0], original);
        }
        let accepted = check_bit_blast(&compiled.payload).unwrap();
        let mut solver = Solver::new(NoTheory);
        assert_eq!(
            insert_accepted(&compiled, &accepted, &mut solver, &control()),
            Err(ComposeError::PayloadChanged)
        );
    }
}
