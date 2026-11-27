use super::*;
use crate::query::CheckLimits;
use crate::session::CheckStatus;

fn compare(blast: &Blast, roots: &mut Vec<Id>, op: Op, args: &[Id]) {
    blast.skip_constant_folding.set(true);
    let reference = blast.op(op, args);
    blast.skip_constant_folding.set(false);
    let folded = blast.op(op, args);
    roots.push(blast.op(Op::Equal, &[reference, folded]));
}

#[test]
fn constant_operations_match_unfolded_native_bv_values() {
    let blast = Blast::default();
    let mut roots = Vec::new();
    for a in 0..8 {
        let a = blast.literal(a, 3);
        for b in 0..8 {
            let b = blast.literal(b, 3);
            for op in [
                Op::Add,
                Op::Subtract,
                Op::Multiply,
                Op::Udiv,
                Op::Urem,
                Op::Sdiv,
                Op::Srem,
                Op::Smod,
                Op::AndBits,
                Op::OrBits,
                Op::XorBits,
                Op::Shl,
                Op::Lshr,
                Op::Ashr,
                Op::Equal,
                Op::Distinct,
                Op::Ult,
                Op::Ule,
                Op::Ugt,
                Op::Uge,
                Op::Slt,
                Op::Sle,
                Op::Sgt,
                Op::Sge,
                Op::Comp,
                Op::Concat,
            ] {
                compare(&blast, &mut roots, op, &[a, b]);
            }
        }
        for op in [
            Op::NotBits,
            Op::Negate,
            Op::Extract(2, 1),
            Op::ZeroExtend(3),
            Op::SignExtend(3),
        ] {
            compare(&blast, &mut roots, op, &[a]);
        }
    }
    for a in [false, true] {
        let a = blast.boolean(a);
        compare(&blast, &mut roots, Op::Not, &[a]);
        for b in [false, true] {
            let b = blast.boolean(b);
            for op in [
                Op::And,
                Op::Or,
                Op::Xor,
                Op::Implies,
                Op::Equal,
                Op::Distinct,
            ] {
                compare(&blast, &mut roots, op, &[a, b]);
            }
            for c in [false, true] {
                compare(&blast, &mut roots, Op::Ite, &[a, b, blast.boolean(c)]);
            }
        }
    }
    let control = CheckControl::new(&CheckLimits::default());
    let (mut session, _) = blast.lower(&roots, &control).unwrap();
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        CheckStatus::Sat
    );
}

#[test]
fn constant_shortcuts_preserve_symbolic_values_and_refuse_bad_shapes() {
    let blast = Blast::default();
    let x = blast.variable(0, Sort::Bits(132));
    let p = blast.variable(1, Sort::Bool);
    assert_eq!(
        blast.op(Op::Ite, &[blast.boolean(true), x, blast.literal(0, 132)]),
        x
    );
    assert_eq!(blast.op(Op::And, &[p, blast.boolean(true)]), p);
    assert_eq!(
        blast.op(Op::And, &[blast.boolean(false), p]),
        blast.boolean(false)
    );
    assert_eq!(blast.op(Op::Or, &[blast.boolean(false), p]), p);
    assert_eq!(
        blast.op(Op::Or, &[p, blast.boolean(true)]),
        blast.boolean(true)
    );
    assert_eq!(blast.op(Op::Equal, &[x, x]), blast.boolean(true));
    for args in [
        vec![],
        vec![blast.literal(1, 2)],
        vec![blast.literal(1, 2), blast.literal(1, 3)],
    ] {
        assert!(blast.fold_constant(Op::Add, &args).is_none());
    }
    assert!(blast
        .fold_constant(Op::Add, &[blast.literal(4, 2), blast.literal(1, 2)])
        .is_none());
    assert!(blast
        .fold_constant(Op::Negate, &[blast.literal(0, 0)])
        .is_none());
    let array = blast.variable(2, Sort::Array(2, 2));
    assert!(blast
        .fold_constant(Op::And, &[blast.boolean(false), array])
        .is_none());
    assert!(blast
        .fold_constant(Op::Repeat(2), &[blast.literal(1, 2)])
        .is_none());
    assert!(blast
        .fold_constant(Op::Add, &[blast.literal(0, 3); 9])
        .is_none());
    let first = blast.decimal((rug::Integer::from(1) << 128u32).to_string(), 132);
    let last = blast.op(Op::Add, &[first, blast.literal(1, 132)]);
    let expected: rug::Integer = (rug::Integer::from(1) << 128u32) + 1;
    assert!(
        matches!(&blast.nodes.borrow()[last.index], Kind::Literal(value,132) if value == &expected.to_string())
    );
}

#[test]
fn packed_real_metadata_never_aliases_a_literal_fp_pattern() {
    let blast = Blast::default();
    let rational = rug::Rational::from(1u32 << 30);
    let real = blast.real_literal(&rational).unwrap();
    let float = blast.literal(0x4000000000000001, 64);
    assert_ne!(real, float);
    assert_eq!(blast.real_value(real), Some(rational));
    assert_eq!(blast.real_value(float), None);
}

#[test]
fn known_rational_conversion_remains_a_literal_without_losing_metadata() {
    let blast = Blast::default();
    let format = crate::term::floating_point::Format::new(8, 24).unwrap();
    for (numerator, denominator, expected) in [
        (0, 1, 0),
        (3, 2, 0x3fc00000),
        (-3, 2, 0xbfc00000),
        (1, 3, 0x3eaaaaab),
    ] {
        let rational = rug::Rational::from((numerator, denominator));
        let real = blast.real_literal(&rational).unwrap();
        let converted = blast.real_to_fp(format, blast.literal(0, 3), real);
        assert!(blast.is_literal(converted));
        assert_eq!(converted, blast.literal(expected, 32));
        assert_eq!(blast.real_value(real), Some(rational));
        assert_eq!(blast.real_value(converted), None);
    }
}
