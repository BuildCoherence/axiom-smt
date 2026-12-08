use super::*;

const BINARY: [Op; 21] = [
    Op::Add,
    Op::Sub,
    Op::Mul,
    Op::BvAnd,
    Op::BvOr,
    Op::BvXor,
    Op::Nand,
    Op::Nor,
    Op::Xnor,
    Op::Udiv,
    Op::Urem,
    Op::Shl,
    Op::Lshr,
    Op::Ashr,
    Op::Comp,
    Op::Compare(BvComparison::Ult),
    Op::Compare(BvComparison::Ule),
    Op::Compare(BvComparison::Sgt),
    Op::Compare(BvComparison::Sge),
    Op::Compare(BvComparison::Slt),
    Op::Compare(BvComparison::Ugt),
];

fn graph() -> Graph {
    Graph {
        ops: Vec::new(),
        widths: Vec::new(),
        arg_start: vec![0],
        args: Vec::new(),
        parent_start: vec![0],
        parents: Vec::new(),
        roots: Vec::new(),
    }
}

fn search(graph: &Graph) -> Search<'_> {
    Search {
        graph,
        values: Vec::new(),
        unsatisfied: Vec::new(),
        slot: Vec::new(),
        is_root: Vec::new(),
        queued: Vec::new(),
        heap: std::collections::BinaryHeap::new(),
        scratch: Vec::new(),
        widths_scratch: Vec::new(),
        random: Random(7),
    }
}

fn result_width(op: Op, inner: u32) -> u32 {
    match op {
        Op::Comp | Op::Compare(_) => 1,
        _ => inner,
    }
}

/// Every inverse value reaches its target, and an inverse exists exactly when some operand value
/// reaches the target, for every operation, position, operand and target of up to four bits.
#[test]
fn inverse_values_reach_their_targets_and_exist_whenever_a_value_does() {
    let graph = graph();
    let mut search = search(&graph);
    for inner in 1..=4u32 {
        for op in BINARY {
            let width = result_width(op, inner);
            for position in 0..2 {
                for other in 0..=mask(inner) {
                    for target in 0..=mask(width) {
                        let apply = |x: u64| {
                            let values = if position == 0 {
                                [x, other]
                            } else {
                                [other, x]
                            };
                            evaluate(op, width, &[inner, inner], &values)
                        };
                        let reachable = (0..=mask(inner)).any(|x| apply(x) == target);
                        let probed = search
                            .inverse(op, width, inner, position, other, 0, target, true)
                            .is_some();
                        let exact = !matches!(op, Op::Udiv | Op::Urem) || position == 0;
                        if exact {
                            assert_eq!(
                                probed, reachable,
                                "{op:?} width {inner} position {position} s {other} t {target}"
                            );
                        } else {
                            assert!(!probed || reachable, "{op:?} claims an unreachable target");
                        }
                        for _ in 0..4 {
                            if let Some(x) =
                                search.inverse(op, width, inner, position, other, 0, target, false)
                            {
                                assert_eq!(
                                    apply(x),
                                    target,
                                    "{op:?} width {inner} position {position} s {other} t {target} x {x}"
                                );
                                assert_eq!(x & !mask(inner), 0);
                            }
                        }
                    }
                }
            }
        }
    }
}

/// A concatenation's inverse takes the high or the low part.
#[test]
fn concatenation_inverts_either_part() {
    let graph = graph();
    let mut search = search(&graph);
    // (concat x #b01) = #b1101 gives x = #b11; (concat #b11 x) = #b1101 gives x = #b01.
    assert_eq!(
        search.inverse(Op::Concat, 4, 2, 0, 0b01, 0, 0b1101, false),
        Some(0b11)
    );
    assert_eq!(
        search.inverse(Op::Concat, 4, 2, 1, 0b11, 0, 0b1101, false),
        Some(0b01)
    );
    assert_eq!(
        search.inverse(Op::Concat, 4, 2, 0, 0b10, 0, 0b1101, false),
        None
    );
}

/// Division and remainder follow SMT-LIB at zero, and signed division rounds toward zero.
#[test]
fn evaluation_follows_the_smt_lib_division_conventions() {
    assert_eq!(evaluate(Op::Udiv, 8, &[8, 8], &[7, 0]), 0xff);
    assert_eq!(evaluate(Op::Urem, 8, &[8, 8], &[7, 0]), 7);
    // -7 / 2 = -3, -7 rem 2 = -1, -7 mod 2 = 1.
    assert_eq!(evaluate(Op::Sdiv, 8, &[8, 8], &[0xf9, 2]), 0xfd);
    assert_eq!(evaluate(Op::Srem, 8, &[8, 8], &[0xf9, 2]), 0xff);
    assert_eq!(evaluate(Op::Smod, 8, &[8, 8], &[0xf9, 2]), 1);
    // 7 mod -2 = -1.
    assert_eq!(evaluate(Op::Smod, 8, &[8, 8], &[7, 0xfe]), 0xff);
    assert_eq!(evaluate(Op::Ashr, 8, &[8, 8], &[0x80, 9]), 0xff);
    assert_eq!(evaluate(Op::SignExtend, 8, &[4], &[0b1000]), 0xf8);
    assert_eq!(evaluate(Op::Repeat(2), 8, &[4], &[0b1010]), 0xaa);
    assert_eq!(evaluate(Op::RotateLeft(1), 4, &[4], &[0b1001]), 0b0011);
}
