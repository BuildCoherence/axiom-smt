use super::tests::{budget, control};
use super::*;
use crate::engine::ir::IrArena;
use crate::term::Context;

fn fixture(name: &str) -> (BvProblem, IrId) {
    let mut context = Context::new();
    let boolean = context.bool_sort();
    let mut arena = IrArena::try_new(boolean).unwrap();
    let width = if name == "bvsdivo" { 65 } else { 8 };
    let sort = arena.intern_bv_sort(&mut context, width).unwrap();
    let x = context.declare("x", &[], sort).unwrap();
    let y = context.declare("y", &[], sort).unwrap();
    let x = arena.intern_bv_variable(&context, x).unwrap();
    let y = arena.intern_bv_variable(&context, y).unwrap();
    let operation = match name {
        "bvnot" => arena.intern_bv_not(x).unwrap(),
        "bvand" => arena.intern_bv_and(x, y).unwrap(),
        "bvor" => arena.intern_bv_or(x, y).unwrap(),
        "bvxor" => arena.intern_bv_xor(x, y).unwrap(),
        "bvnand" => arena.intern_bv_nand(x, y).unwrap(),
        "bvnor" => arena.intern_bv_nor(x, y).unwrap(),
        "bvxnor" => arena.intern_bv_xnor(x, y).unwrap(),
        "concat" => arena.intern_bv_concat(&mut context, x, y).unwrap(),
        "extract" => arena.intern_bv_extract(&mut context, x, 6, 1).unwrap(),
        "repeat" => arena.intern_bv_repeat(&mut context, x, 2).unwrap(),
        "zero_extend" => arena.intern_bv_zero_extend(&mut context, x, 2).unwrap(),
        "sign_extend" => arena.intern_bv_sign_extend(&mut context, x, 2).unwrap(),
        "rotate_left" => arena.intern_bv_rotate_left(x, 1).unwrap(),
        "rotate_right" => arena.intern_bv_rotate_right(x, 1).unwrap(),
        "bvcomp" => arena.intern_bv_comp(&mut context, x, y).unwrap(),
        "bvneg" => arena.intern_bv_negate(x).unwrap(),
        "bvudiv" => arena.intern_bv_udiv(x, y).unwrap(),
        "bvurem" => arena.intern_bv_urem(x, y).unwrap(),
        "bvsdiv" => arena.intern_bv_sdiv(x, y).unwrap(),
        "bvsrem" => arena.intern_bv_srem(x, y).unwrap(),
        "bvsmod" => arena.intern_bv_smod(x, y).unwrap(),
        "bvshl" => arena.intern_bv_shl(x, y).unwrap(),
        "bvlshr" => arena.intern_bv_lshr(x, y).unwrap(),
        "bvashr" => arena.intern_bv_ashr(x, y).unwrap(),
        "bvsdivo" => arena
            .intern_bv_overflow(BvOverflow::Sdivo, &[x, y])
            .unwrap(),
        "ite" => {
            let declaration = context.declare("p", &[], boolean).unwrap();
            let p = arena
                .intern_application(declaration, &[], boolean, &[])
                .unwrap();
            arena
                .intern_ground(Operator::Ite, sort, &[p, x, y])
                .unwrap()
        }
        _ => panic!("unknown fixture: {name}"),
    };
    let root = if name == "bvsdivo" {
        arena
            .intern_ground(Operator::Equal, boolean, &[operation, operation])
            .unwrap()
    } else {
        arena.intern_bv_equal(operation, operation).unwrap()
    };
    (arena.freeze_bv_problem(&[root]).unwrap(), operation)
}

fn flipped(bit: BitRoot) -> BitRoot {
    match bit {
        BitRoot::True => BitRoot::False,
        BitRoot::False => BitRoot::True,
        BitRoot::Wire(mut literal) => {
            literal.negated = !literal.negated;
            BitRoot::Wire(literal)
        }
    }
}

fn signature(name: &str) {
    let (problem, source) = fixture(name);
    let mut compiled = compile_bv(&problem, &budget(), &control()).unwrap();
    let answer = check_compiled(&compiled, &control()).unwrap();
    let BvOutcome::Satisfiable(mut candidate) = answer else {
        panic!("{name}: expected sat")
    };
    let accepted = check_bit_blast(&compiled.payload).unwrap();
    let index = compiled
        .operations
        .iter()
        .position(|operation| operation.source == source)
        .unwrap();
    assert_eq!(compiled.operations[index].operator, name);
    assert!(compiled.operations[index].check_width() > 4);
    compiled.operations[index].result[0] = flipped(compiled.operations[index].result[0]);
    compiled.sealed_operations = compiled.operations.clone();
    assert!(
        matches!(
            check_operation_records(&compiled, &accepted, &control()),
            Err(ComposeError::Compare(id, CompareError::ResultMismatch { bit: 0 })) if id == source
        ),
        "{name}: inverted circuit output accepted"
    );

    let mut compiled = compile_bv(&problem, &budget(), &control()).unwrap();
    compiled
        .operations
        .retain(|operation| operation.source != source);
    compiled.sealed_operations = compiled.operations.clone();
    assert!(
        matches!(
            check_compiled(&compiled, &control()),
            Err(ComposeError::BindingRejected(_))
        ),
        "{name}: circuit record missing after admission accepted"
    );

    wide::validate_candidate_controlled(&problem, &candidate, &control(), usize::MAX).unwrap();
    candidate
        .nodes
        .iter_mut()
        .find(|node| node.source == source)
        .unwrap()
        .bits[0] ^= true;
    assert_eq!(
        wide::validate_candidate_controlled(&problem, &candidate, &control(), usize::MAX),
        Err(ComposeError::ValueMismatch(source)),
        "{name}: flipped model bit accepted"
    );
}

macro_rules! signatures {
    ($($test:ident => $name:literal),+ $(,)?) => {
        $(
            #[test]
            fn $test() {
                signature($name);
            }
        )+
    };
}

signatures! {
    admitted_not => "bvnot",
    admitted_and => "bvand",
    admitted_or => "bvor",
    admitted_xor => "bvxor",
    admitted_nand => "bvnand",
    admitted_nor => "bvnor",
    admitted_xnor => "bvxnor",
    admitted_concat => "concat",
    admitted_extract => "extract",
    admitted_repeat => "repeat",
    admitted_zero_extend => "zero_extend",
    admitted_sign_extend => "sign_extend",
    admitted_rotate_left => "rotate_left",
    admitted_rotate_right => "rotate_right",
    admitted_comp => "bvcomp",
    admitted_negate => "bvneg",
    admitted_udiv => "bvudiv",
    admitted_urem => "bvurem",
    admitted_sdiv => "bvsdiv",
    admitted_srem => "bvsrem",
    admitted_smod => "bvsmod",
    admitted_shl => "bvshl",
    admitted_lshr => "bvlshr",
    admitted_ashr => "bvashr",
    admitted_word_ite => "ite",
    admitted_wide_sdivo => "bvsdivo",
}

#[test]
fn one_changed_gate_is_rejected() {
    let (problem, _) = fixture("bvnand");
    let mut compiled = compile_bv(&problem, &budget(), &control()).unwrap();
    assert!(check_bit_blast(&compiled.payload).is_ok());
    let gate = compiled
        .payload
        .wires
        .iter_mut()
        .find_map(|wire| {
            if let BitWire::And(_, right) = wire {
                Some(right)
            } else {
                None
            }
        })
        .unwrap();
    gate.negated = !gate.negated;
    assert!(matches!(
        check_compiled(&compiled, &control()),
        Err(ComposeError::GateCheck(_))
    ));
}
