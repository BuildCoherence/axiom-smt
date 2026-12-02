use super::*;
use crate::check_control::CheckControl;
use crate::query::CheckLimits;
use crate::reader::{ReadOutcome, SExprReader};
use crate::session::CheckStatus;
use crate::term::floating_point::Format;

#[test]
fn fp_wordblast_commuted_arithmetic_matches_every_rounding_mode() {
    for sort in ["(_ FloatingPoint 3 4)", "Float32", "Float64"] {
        for rm in ["RNE", "RNA", "RTP", "RTN", "RTZ"] {
            let declarations =
                format!("(declare-const a {sort})(declare-const b {sort})(declare-const c {sort})");
            for (first, second) in [
                (format!("(fp.add {rm} a b)"), format!("(fp.add {rm} b a)")),
                (format!("(fp.mul {rm} a b)"), format!("(fp.mul {rm} b a)")),
                (
                    format!("(fp.fma {rm} a b c)"),
                    format!("(fp.fma {rm} b a c)"),
                ),
            ] {
                let script = format!("{declarations}(assert (distinct {first} {second}))");
                assert_eq!(
                    input_for_array_conflict(&script),
                    CheckStatus::Unsat,
                    "{script}"
                );
            }
        }
    }
}

#[test]
fn fp_wordblast_keeps_nan_modes_and_noncommutative_operands_distinct() {
    let declarations = "(declare-const a (_ FloatingPoint 3 4))(declare-const b (_ FloatingPoint 3 4))(declare-const c (_ FloatingPoint 3 4))";
    let values = "(assert (= a ((_ to_fp 3 4) #b0100000)))(assert (= b ((_ to_fp 3 4) #b0011000)))(assert (= c (_ +zero 3 4)))";
    for rm in ["RNE", "RNA", "RTP", "RTN", "RTZ"] {
        for (first, second) in [
            (format!("(fp.sub {rm} a b)"), format!("(fp.sub {rm} b a)")),
            (format!("(fp.div {rm} a b)"), format!("(fp.div {rm} b a)")),
            (
                format!("(fp.fma {rm} a b c)"),
                format!("(fp.fma {rm} a c b)"),
            ),
        ] {
            let script = format!("{declarations}{values}(assert (distinct {first} {second}))");
            assert_eq!(
                input_for_array_conflict(&script),
                CheckStatus::Sat,
                "{script}"
            );
        }
        let nan = format!("{declarations}(assert (fp.isNaN a))(assert (not (fp.eq (fp.add {rm} a b) (fp.add {rm} b a))))");
        assert_eq!(input_for_array_conflict(&nan), CheckStatus::Sat, "{nan}");
    }
    let modes = format!("{declarations}(assert (= a ((_ to_fp 3 4) #b0011000)))(assert (= b ((_ to_fp 3 4) #b0000001)))(assert (distinct (fp.add RNE a b) (fp.add RTP a b)))");
    assert_eq!(input_for_array_conflict(&modes), CheckStatus::Sat);
}

#[test]
fn fp_fma_front_checks_arity_sorts_and_name() {
    for expression in [
        "(fp.fma RNE (_ +zero 8 24) (_ +zero 8 24))",
        "(fp.fma RNE (_ +zero 8 24) (_ +zero 8 24) (_ +zero 8 24) (_ +zero 8 24))",
        "(fp.fma #b000 (_ +zero 8 24) (_ +zero 8 24) (_ +zero 8 24))",
        "(fp.fma RNE (_ +zero 8 24) (_ +zero 5 11) (_ +zero 8 24))",
        "(fp.fma RNE (_ +zero 8 24) (_ +zero 8 24) (_ +zero 5 11))",
        "(fp.fma RNE (_ +zero 8 24) (_ +zero 8 24) true)",
        "(fp.unknown RNE (_ +zero 8 24) (_ +zero 8 24) (_ +zero 8 24))",
    ] {
        assert!(
            input(&format!("(assert (fp.isZero {expression}))")).is_err(),
            "{expression}"
        );
    }
}

#[test]
fn fp_array_lowering_preserves_reads_stores_equality_and_ite() {
    let script = "(define-sort I () (_ BitVec 4))(define-sort A () (Array I (_ BitVec 8)))(declare-const a A)(declare-const b A)(declare-const c Bool)(define-fun update ((m A)) A (store m #x1 #x40))(assert c)(assert (= a b))(assert (= (select a #x1) #x30))(assert (= (select (update b) #x1) #x40))(assert (= (select (ite c a (update b)) #x1) #x30))(assert (distinct a (update b)))";
    let control = CheckControl::new(&CheckLimits::default());
    let input = input(script).unwrap();
    let (mut session, _) = input.blast.lower(&input.roots, &control).unwrap();
    assert_eq!(session.config().logic, crate::query::Logic::QfAbv);
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        CheckStatus::Sat
    );
    let bad = input_for_array_conflict(&format!("{script}(assert (= (select a #x1) #x31))"));
    assert_eq!(bad, CheckStatus::Unsat);
}

fn input_for_array_conflict(script: &str) -> CheckStatus {
    let input = input(script).unwrap();
    let control = CheckControl::new(&CheckLimits::default());
    let (mut session, _) = input.blast.lower(&input.roots, &control).unwrap();
    session.check(&[], CheckLimits::default()).unwrap()
}

#[test]
fn fp_array_front_checks_sorts_and_operation_arguments() {
    for body in [
        "(declare-const a (Array Bool (_ BitVec 8)))",
        "(declare-const a (Array (_ BitVec 4) Float32))(assert (select a #x0))",
        "(declare-const a (Array (_ BitVec 4) Bool))(assert (= (select a #x0) #b1))",
        "(declare-const a (Array (_ BitVec 4) (Array (_ BitVec 4) (_ BitVec 8))))",
        "(declare-const a (Array (_ BitVec 4) (_ BitVec 8)))(assert (= (select a #b0) #x00))",
        "(declare-const a (Array (_ BitVec 4) (_ BitVec 8)))(assert (= (store a #x0 #x0) a))",
        "(declare-const a (Array (_ BitVec 4) (_ BitVec 8)))(assert (= (select a #x0 #x0) #x00))",
        "(assert (= (select #x0 #x0) #x0))",
        "(declare-const a (Array (_ BitVec 4) (_ BitVec 8)))(assert (= a ((as const (Array (_ BitVec 4) (_ BitVec 8))) #x00)))",
    ] {
        assert!(input(body).is_err(), "{body}");
    }
}

#[test]
fn fp_wordblast_unary_all_small_values_and_rounding_modes() {
    let control = CheckControl::new(&CheckLimits::default());
    for (e, p) in [(2, 2), (2, 4), (3, 3), (3, 4)] {
        let f = Format::new(e, p).unwrap();
        for name in ["fp.sqrt", "fp.roundToIntegral"] {
            for rm in 0..5 {
                let blast = blast::Blast::default();
                let mut roots = Vec::new();
                for bits in 0..1 << f.width() {
                    let a = blast.literal(bits, f.width());
                    let mode = blast.literal(rm, 3);
                    let result = if name == "fp.sqrt" {
                        blast.sqrt(f, mode, a)
                    } else {
                        blast.round_integral(f, mode, a)
                    };
                    let expected = crate::certify::fp::unary_value(f, name, rm as u8, bits);
                    roots.push(blast.equal(f, result, blast.literal(expected, f.width()), false));
                }
                let (mut session, _) = blast.lower(&roots, &control).unwrap();
                assert_eq!(
                    session.check(&[], CheckLimits::default()).unwrap(),
                    CheckStatus::Sat,
                    "{e}/{p} {name} {rm}"
                );
            }
        }
    }
}

#[test]
fn fp_wordblast_unary_standard_formats_and_symbolic_rounding() {
    let control = CheckControl::new(&CheckLimits::default());
    for (e, p, two, fraction) in [
        (5, 11, 0x4000, 0xb800),
        (8, 24, 0x40000000, 0xbf000000),
        (11, 53, 0x4000000000000000, 0xbfe0000000000000),
    ] {
        let f = Format::new(e, p).unwrap();
        let blast = blast::Blast::default();
        let mode = blast.variable(0, crate::term::floating_point::Sort::Rounding);
        let mut roots = Vec::new();
        for rm in 0..5 {
            for name in ["fp.sqrt", "fp.roundToIntegral"] {
                for bits in [
                    0,
                    1,
                    (1 << (p - 1)) - 1,
                    two,
                    fraction,
                    1 << (f.width() - 1),
                ] {
                    let a = blast.literal(bits, f.width());
                    let result = if name == "fp.sqrt" {
                        blast.sqrt(f, mode, a)
                    } else {
                        blast.round_integral(f, mode, a)
                    };
                    let expected = crate::certify::fp::unary_value(f, name, rm as u8, bits);
                    roots.push(blast.op(
                        crate::term::BitVectorOperator::Implies,
                        &[
                            blast.op(
                                crate::term::BitVectorOperator::Equal,
                                &[mode, blast.literal(rm, 3)],
                            ),
                            blast.equal(f, result, blast.literal(expected, f.width()), false),
                        ],
                    ));
                }
            }
        }
        for rm in 0..5 {
            let mut selected = roots.clone();
            selected.push(blast.op(
                crate::term::BitVectorOperator::Equal,
                &[mode, blast.literal(rm, 3)],
            ));
            let (mut session, _) = blast.lower(&selected, &control).unwrap();
            assert_eq!(
                session.check(&[], CheckLimits::default()).unwrap(),
                CheckStatus::Sat,
                "{e}/{p} {rm}"
            );
        }
    }
}

#[test]
fn fp_front_refuses_unary_wrong_sorts_arities_and_unknown_names() {
    for expression in [
        "(fp.sqrt RNE)",
        "(fp.roundToIntegral RNE)",
        "(fp.sqrt #b000 (_ +zero 3 3))",
        "(fp.roundToIntegral #b000 (_ +zero 3 3))",
        "(fp.sqrt RNE #b000)",
        "(fp.roundToIntegral RNE #b000)",
        "(fp.sqrt RNE (_ +zero 3 3) (_ +zero 3 3))",
        "(fp.roundToIntegral RNE (_ +zero 3 3) (_ +zero 3 3))",
        "(fp.unknown RNE (_ +zero 3 3))",
    ] {
        assert!(
            input(&format!("(assert (fp.isZero {expression}))")).is_err(),
            "{expression}"
        );
    }
}

fn input(script: &str) -> Result<front::Input, String> {
    let mut reader = SExprReader::new("fp-test");
    reader.feed(script.as_bytes()).unwrap();
    reader.finish();
    let mut commands = Vec::new();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        commands.push(form);
    }
    front::Input::read(
        &commands.iter().collect::<Vec<_>>(),
        &CheckControl::new(&CheckLimits::default()),
    )
}

#[test]
fn fp_wordblast_exhaustive_small_format_arithmetic() {
    let f = Format::new(2, 2).unwrap();
    let control = CheckControl::new(&CheckLimits::default());
    for name in ["fp.add", "fp.sub", "fp.mul", "fp.div"] {
        for rm in 0..5 {
            for a in 0..16 {
                let blast = blast::Blast::default();
                let mut roots = Vec::new();
                for b in 0..16 {
                    let result = blast.arithmetic(
                        f,
                        name,
                        blast.literal(rm, 3),
                        blast.literal(a, 4),
                        blast.literal(b, 4),
                    );
                    let expected = crate::certify::fp::arithmetic_value(f, name, rm as u8, a, b);
                    roots.push(blast.equal(f, result, blast.literal(expected, 4), false));
                }
                let (mut session, _) = blast.lower(&roots, &control).unwrap();
                assert_eq!(
                    session.check(&[], CheckLimits::default()).unwrap(),
                    CheckStatus::Sat,
                    "{name} mode={rm} left={a}"
                );
            }
        }
    }
}

#[test]
fn fp_wordblast_standard_formats_rounding_specials_and_subnormals() {
    for (e, p, a, b) in [
        (5, 11, "3c00", "1000"),
        (8, 24, "3f800000", "33800000"),
        (11, 53, "3ff0000000000000", "3ca0000000000000"),
    ] {
        let f = Format::new(e, p).unwrap();
        let left = u128::from_str_radix(a, 16).unwrap();
        let right = u128::from_str_radix(b, 16).unwrap();
        let control = CheckControl::new(&CheckLimits::default());
        let blast = blast::Blast::default();
        let mut roots = Vec::new();
        for rm in 0..5 {
            for name in ["fp.add", "fp.sub", "fp.mul", "fp.div"] {
                for (a, b) in [
                    (left, right),
                    (1, 1),
                    (0, 1),
                    (1, 0),
                    ((1 << (f.width() - 1)) | left, left),
                ] {
                    let result = blast.arithmetic(
                        f,
                        name,
                        blast.literal(rm, 3),
                        blast.literal(a, f.width()),
                        blast.literal(b, f.width()),
                    );
                    let expected = crate::certify::fp::arithmetic_value(f, name, rm as u8, a, b);
                    roots.push(blast.equal(f, result, blast.literal(expected, f.width()), false));
                }
            }
        }
        let (mut session, _) = blast.lower(&roots, &control).unwrap();
        assert_eq!(
            session.check(&[], CheckLimits::default()).unwrap(),
            CheckStatus::Sat,
            "format={e}/{p}"
        );
    }
}

#[test]
fn fp_front_admits_typed_definitions_aliases_bindings_and_bv_operators() {
    let script = "(define-sort F () (_ FloatingPoint 8 24))(declare-fun x () F)(declare-const r RoundingMode)(define-fun neg ((a F)) F (fp.neg a))(assert (let ((a x)) (= (neg a) (fp.neg x))))(assert (= ((_ to_fp 8 24) (concat #x3f #x800000)) (fp #b0 #x7f #b00000000000000000000000)))";
    let parsed = input(script).unwrap();
    let (mut session, _) = parsed
        .blast
        .lower(&parsed.roots, &CheckControl::new(&CheckLimits::default()))
        .unwrap();
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        CheckStatus::Sat
    );
}

#[test]
fn fp_front_rejects_bad_types_indices_formats_and_recursive_definitions() {
    for script in [
        "(declare-const x (_ FloatingPoint 1 24))",
        "(declare-const x (_ FloatingPoint 2 4294967295))",
        "(declare-const x (_ FloatingPoint 16 114))",
        "(declare-const x (_ BitVec 0))",
        "(declare-fun f (Float32) Float32)",
        "(declare-const x Float32)(declare-const x Float32)",
        "(assert (fp.eq (_ +zero 8 24) (_ +zero 11 53)))",
        "(assert (= ((_ to_fp 8 24) #x00) (_ +zero 8 24)))",
        "(assert (= (fp.add #b000 (_ +zero 8 24) (_ +zero 8 24)) (_ +zero 8 24)))",
        "(assert (bvult #b1))",
        "(assert (= ((_ extract 4 0) #b0) #b00000))",
        "(define-fun f () Float32 f)",
        "(define-fun f () Bool (_ +zero 8 24))",
        "(assert (let ((x true) (x false)) x))",
        "(assert (forall ((x Bool)) x))",
        "(assert (fp.isZero (fp.sqrt #b000 (_ +zero 8 24))))",
        "(assert (_ +zero 8 24))",
    ] {
        assert!(input(script).is_err(), "{script}");
    }
}

#[test]
fn fp_conversion_wordblast_handles_signed_unsigned_and_format_changes() {
    let script = "(assert (= ((_ to_fp 3 3) RNE #xff) (fp #b1 #b011 #b00)))(assert (= ((_ to_fp_unsigned 3 3) RTZ #xff) (fp #b0 #b110 #b11)))(assert (= ((_ to_fp 8 24) RNE (fp #b1 #b011 #b00)) ((_ to_fp 8 24) #xbf800000)))";
    let parsed = input(script).unwrap();
    let (mut session, _) = parsed
        .blast
        .lower(&parsed.roots, &CheckControl::new(&CheckLimits::default()))
        .unwrap();
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        CheckStatus::Sat
    );
}

#[test]
fn fp_front_distinguishes_literals_identifiers_and_structural_tokens() {
    for script in [
        r#"(assert "true")"#,
        r#"(declare-const x (_ FloatingPoint "8" 24))"#,
        "(declare-const x (_ FloatingPoint |8| 24))",
        "(declare-const x (|_| FloatingPoint 8 24))",
        "(assert (= |#b1| #b1))",
        r##"(assert (= "#b1" #b1))"##,
        r#"(assert ("fp.eq" (_ +zero 8 24) (_ +zero 8 24)))"#,
        "(assert (= (|_| +zero 8 24) (_ +zero 8 24)))",
        "(assert (= ((_ to_fp |8| 24) #x00000000) (_ +zero 8 24)))",
    ] {
        assert!(input(script).is_err(), "{script}");
    }
    let parsed = input("(declare-const |#b1| Bool)(define-fun |let| ((p Bool)) Bool p)(assert (|let| |#b1|))(assert (= (concat #b1 #b0) #b10))").unwrap();
    let (mut session, _) = parsed
        .blast
        .lower(&parsed.roots, &CheckControl::new(&CheckLimits::default()))
        .unwrap();
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        CheckStatus::Sat
    );
}

#[test]
fn fp_real_wordblast_rounding_and_finite_conversion() {
    use crate::term::BitVectorOperator as Op;
    use rug::Rational;
    let control = CheckControl::new(&CheckLimits::default());
    for (numerator, denominator, expected) in [
        (9, 8, [12, 13, 13, 12, 12]),
        (-9, 8, [44, 45, 44, 45, 44]),
        (1, 64, [0, 0, 1, 0, 0]),
        (-1, 64, [32, 32, 32, 33, 32]),
        (15, 1, [28, 28, 28, 27, 27]),
        (0, 1, [0, 0, 0, 0, 0]),
    ] {
        let b = blast::Blast::default();
        let f = Format::new(3, 3).unwrap();
        let real = b
            .real_literal(&Rational::from((numerator, denominator)))
            .unwrap();
        let roots = (0..5)
            .map(|rm| {
                b.op(
                    Op::Equal,
                    &[
                        b.real_to_fp(f, b.literal(rm, 3), real),
                        b.literal(expected[rm as usize], f.width()),
                    ],
                )
            })
            .collect::<Vec<_>>();
        let (mut session, _) = b.lower(&roots, &control).unwrap();
        assert_eq!(
            session.check(&[], CheckLimits::default()).unwrap(),
            CheckStatus::Sat,
            "{numerator}/{denominator}"
        );
    }
    for (e, p, bits, numerator, denominator) in [
        (3, 3, 1, "1", "16"),
        (3, 3, 44, "-1", "1"),
        (
            8,
            24,
            1,
            "1",
            "713623846352979940529142984724747568191373312",
        ),
        (11, 53, 0x3ff8000000000000, "3", "2"),
    ] {
        let b = blast::Blast::default();
        let f = Format::new(e, p).unwrap();
        let real = b.fp_to_real(f, b.literal(bits, f.width())).unwrap();
        let expected = b
            .real_literal(&Rational::from((
                rug::Integer::from_str_radix(numerator, 10).unwrap(),
                rug::Integer::from_str_radix(denominator, 10).unwrap(),
            )))
            .unwrap();
        let (mut session, _) = b
            .lower(&[b.real_apply("=", &[real, expected]).unwrap()], &control)
            .unwrap();
        assert_eq!(
            session.check(&[], CheckLimits::default()).unwrap(),
            CheckStatus::Sat,
            "{e}/{p}"
        );
    }
}

#[test]
fn fp_real_wordblast_arithmetic_comparison_and_ite() {
    use rug::Rational;
    let b = blast::Blast::default();
    let a = b.real_literal(&Rational::from((3, 2))).unwrap();
    let c = b.real_literal(&Rational::from((-2, 3))).unwrap();
    let mut roots = Vec::new();
    for (name, numerator, denominator) in [("+", 5, 6), ("-", 13, 6), ("*", -1, 1), ("/", -9, 4)] {
        let result = b.real_apply(name, &[a, c]).unwrap();
        let expected = b
            .real_literal(&Rational::from((numerator, denominator)))
            .unwrap();
        roots.push(b.real_apply("=", &[result, expected]).unwrap());
    }
    let negative = b.real_apply("-", &[a]).unwrap();
    roots.push(b.real_apply("<", &[negative, c]).unwrap());
    roots.push(b.real_apply("<=", &[c, c]).unwrap());
    roots.push(b.real_apply(">", &[a, c]).unwrap());
    roots.push(b.real_apply(">=", &[a, a]).unwrap());
    for (condition, expected) in [(true, a), (false, c)] {
        roots.push(
            b.real_apply("=", &[b.real_ite(b.boolean(condition), a, c), expected])
                .unwrap(),
        );
    }
    let control = CheckControl::new(&CheckLimits::default());
    let (mut session, _) = b.lower(&roots, &control).unwrap();
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        CheckStatus::Sat
    );
}

#[test]
fn fp_real_wordblast_symbolic_values_use_exact_rational_operations() {
    use crate::term::{floating_point::Sort, BitVectorOperator as Op};
    use rug::Rational;
    let b = blast::Blast::default();
    let flag = b.variable(0, Sort::Bool);
    let a = b.real_literal(&Rational::from((3, 2))).unwrap();
    let c = b.real_literal(&Rational::from((-2, 3))).unwrap();
    let a = b.real_ite(flag, a, c);
    let mut roots = vec![flag];
    for (name, n, d) in [("+", 5, 6), ("-", 13, 6), ("*", -1, 1), ("/", -9, 4)] {
        let value = b.real_apply(name, &[a, c]).unwrap();
        let expected = b.real_literal(&Rational::from((n, d))).unwrap();
        roots.push(b.real_apply("=", &[value, expected]).unwrap());
    }
    let negative = b.real_apply("-", &[a]).unwrap();
    roots.push(b.real_apply("<", &[negative, c]).unwrap());
    let f = Format::new(3, 3).unwrap();
    let half = b.real_literal(&Rational::from((9, 8))).unwrap();
    let real = b.real_ite(flag, half, c);
    for (rm, bits) in [(0, 12), (1, 13), (2, 13), (3, 12), (4, 12)] {
        roots.push(b.op(
            Op::Equal,
            &[b.real_to_fp(f, b.literal(rm, 3), real), b.literal(bits, 6)],
        ));
    }
    let float = b.variable(1, Sort::Float(f));
    roots.push(b.op(Op::Equal, &[float, b.literal(1, 6)]));
    let rational = b.fp_to_real(f, float).unwrap();
    let expected = b.real_literal(&Rational::from((1, 16))).unwrap();
    roots.push(b.real_apply("=", &[rational, expected]).unwrap());
    let control = CheckControl::new(&CheckLimits::default());
    let (mut session, _) = b.lower(&roots, &control).unwrap();
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        CheckStatus::Sat
    );
}

#[test]
fn fp_integer_conversion_lowering_matches_independent_integer_values() {
    let control = CheckControl::new(&CheckLimits::default());
    let format = Format::new(2, 3).unwrap();
    for width in [1, 4, 128] {
        for signed in [false, true] {
            for rm in 0..5 {
                let blast = blast::Blast::default();
                let mut roots = Vec::new();
                for bits in 0..32 {
                    let value = blast.to_bits(
                        format,
                        blast.literal(rm, 3),
                        blast.literal(bits, 5),
                        width,
                        signed,
                    );
                    let expected =
                        crate::certify::fp::integer_value(format, rm as u8, bits, width, signed);
                    if let Ok(expected) = expected {
                        roots.push(blast.op(
                            crate::term::BitVectorOperator::Equal,
                            &[value, blast.decimal(expected.to_string(), width)],
                        ));
                    } else {
                        // Exceptional inputs have a false guard, so inspect them separately.
                        blast.requirements.borrow_mut().pop();
                    }
                }
                let (mut session, _) = blast.lower(&roots, &control).unwrap();
                assert_eq!(
                    session.check(&[], CheckLimits::default()).unwrap(),
                    CheckStatus::Sat,
                    "{width}/{signed}/{rm}"
                );
            }
        }
    }
}

#[test]
fn fp_integer_conversion_guards_refuse_out_of_range_and_huge_exponents() {
    for expression in [
        "((_ fp.to_sbv 8) RNE ((_ to_fp 8 24) #x42ff0000))",
        "((_ fp.to_sbv 8) RTZ (_ NaN 8 24))",
        "((_ fp.to_ubv 8) RTZ (_ +oo 8 24))",
        "((_ fp.to_sbv 8) RTZ (_ -oo 8 24))",
        "((_ fp.to_ubv 128) RTZ ((_ to_fp 11 53) #x47f0000000000000))",
        "((_ fp.to_ubv 8) RTN ((_ to_fp 8 24) #xbf000000))",
        "((_ fp.to_sbv 1) RTP ((_ to_fp 8 24) #x3f000000))",
    ] {
        assert_eq!(
            input_for_array_conflict(&format!("(assert (= {expression} {expression}))")),
            CheckStatus::Unsat,
            "{expression}"
        );
    }
    for expression in [
        "((_ fp.to_sbv 0) RNE (_ +zero 8 24))",
        "((_ fp.to_ubv 129) RNE (_ +zero 8 24))",
        "((_ fp.to_sbv 8 1) RNE (_ +zero 8 24))",
        "((_ fp.to_sbv 8) (_ +zero 8 24) RNE)",
        "((_ fp.to_sbv 8) RNE)",
        "((_ fp.to_sbv 8) RNE (_ +zero 8 24) (_ +zero 8 24))",
        "((_ fp.to_sbv 8) #b000 (_ +zero 8 24))",
        "((_ fp.to_sbv 8) RNE #x00)",
    ] {
        assert!(
            input(&format!("(assert (= {expression} #x00))")).is_err(),
            "{expression}"
        );
    }
}

#[test]
fn fp_integer_conversion_standard_formats_and_symbolic_rounding() {
    let control = CheckControl::new(&CheckLimits::default());
    let format = Format::new(8, 24).unwrap();
    for width in [1, 8, 64, 128] {
        for signed in [false, true] {
            let blast = blast::Blast::default();
            let mode = blast.variable(0, crate::term::floating_point::Sort::Rounding);
            let mut roots = Vec::new();
            for bits in [
                0, 0x80000000, 1, 0x80000001, 0x40200000, 0xc0200000, 0x42ff0000, 0xc3008000,
                0x437f8000, 0x5f000000, 0x7e800000,
            ] {
                for rm in 0..5 {
                    let expected =
                        crate::certify::fp::integer_value(format, rm as u8, bits, width, signed);
                    if let Ok(expected) = expected {
                        let value =
                            blast.to_bits(format, mode, blast.literal(bits, 32), width, signed);
                        // Each guard belongs to its selected rounding-mode branch.
                        let guard = blast.requirements.borrow_mut().pop().unwrap();
                        roots.push(blast.op(
                            crate::term::BitVectorOperator::Implies,
                            &[
                                blast.op(
                                    crate::term::BitVectorOperator::Equal,
                                    &[mode, blast.literal(rm, 3)],
                                ),
                                blast.op(
                                    crate::term::BitVectorOperator::And,
                                    &[
                                        guard,
                                        blast.op(
                                            crate::term::BitVectorOperator::Equal,
                                            &[value, blast.decimal(expected.to_string(), width)],
                                        ),
                                    ],
                                ),
                            ],
                        ));
                    }
                }
            }
            for rm in 0..5 {
                let mut selected = roots.clone();
                selected.push(blast.op(
                    crate::term::BitVectorOperator::Equal,
                    &[mode, blast.literal(rm, 3)],
                ));
                let (mut session, _) = blast.lower(&selected, &control).unwrap();
                assert_eq!(
                    session.check(&[], CheckLimits::default()).unwrap(),
                    CheckStatus::Sat,
                    "{width}/{signed}/{rm}"
                );
            }
        }
    }
}

#[test]
fn fp_integer_conversion_wide_boundaries_and_invalid_rounding() {
    let magnitude = 1u128 << 127;
    for (value, signed, expected) in [
        (
            "#x407e0000000000000000000000000000",
            false,
            CheckStatus::Sat,
        ),
        (
            "#x407e0000000000000000000000000000",
            true,
            CheckStatus::Unsat,
        ),
        (
            "#xc07e0000000000000000000000000000",
            false,
            CheckStatus::Unsat,
        ),
        ("#xc07e0000000000000000000000000000", true, CheckStatus::Sat),
    ] {
        for mode in ["RNE", "RNA", "RTP", "RTN", "RTZ"] {
            let operator = if signed { "fp.to_sbv" } else { "fp.to_ubv" };
            let script = format!("(assert (= ((_ {operator} 128) {mode} ((_ to_fp 15 113) {value})) (_ bv{magnitude} 128)))");
            assert_eq!(input_for_array_conflict(&script), expected, "{script}");
        }
    }
    let blast = blast::Blast::default();
    blast.to_bits(
        Format::new(2, 3).unwrap(),
        blast.literal(5, 3),
        blast.literal(0, 5),
        4,
        false,
    );
    let (mut session, _) = blast
        .lower(&[], &CheckControl::new(&CheckLimits::default()))
        .unwrap();
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        CheckStatus::Unsat
    );
}

#[test]
fn fp_wordblast_standard_formats_arithmetic_circuits_match_oracle_boundaries_and_modes() {
    let control = CheckControl::new(&CheckLimits::default());
    for (e, p) in [(8, 24), (11, 53)] {
        let f = Format::new(e, p).unwrap();
        let sign = 1u128 << (f.width() - 1);
        let bias = f.bias() as u128;
        let one = bias << (p - 1);
        let two = (bias + 1) << (p - 1);
        let half = (bias - 1) << (p - 1);
        let min_normal = 1u128 << (p - 1);
        let min_subnormal = 1u128;
        let inf = ((1u128 << e) - 1) << (p - 1);
        let nan = inf | (1u128 << (p - 2));
        let max_finite = inf - 1;
        let pairs = [
            (0u128, 0u128),
            (0u128, one),
            (sign, one),
            (one, sign | one),
            (min_normal, min_subnormal),
            (sign | min_subnormal, min_subnormal),
            (min_normal, min_normal),
            (min_normal, one),
            (two, half),
            (one, one),
            (max_finite, one),
            (max_finite, two),
            (max_finite, max_finite),
            (max_finite, 0u128),
            (sign | max_finite, max_finite),
            (one, inf),
            (inf, inf),
            (nan, one),
            (nan, nan),
            (inf, sign | inf),
        ];
        let blast = blast::Blast::default();
        blast.skip_constant_folding.set(true);
        let mut roots = Vec::new();
        for rm in 0..5u8 {
            for name in ["fp.add", "fp.sub", "fp.mul", "fp.div"] {
                for (a, b) in pairs {
                    let mode = blast.literal(u128::from(rm), 3);
                    let result = blast.arithmetic(
                        f,
                        name,
                        mode,
                        blast.literal(a, f.width()),
                        blast.literal(b, f.width()),
                    );
                    let expected = crate::certify::fp::arithmetic_value(f, name, rm, a, b);
                    roots.push(blast.equal(f, result, blast.literal(expected, f.width()), false));
                }
            }
        }
        blast.skip_constant_folding.set(false);
        let (mut session, _) = blast.lower(&roots, &control).unwrap();
        assert_eq!(
            session.check(&[], CheckLimits::default()).unwrap(),
            CheckStatus::Sat,
            "format={e}/{p}"
        );
    }
}

#[test]
fn fp_wordblast_standard_arithmetic_xorshift_sample_and_boundaries_match_oracle() {
    let control = CheckControl::new(&CheckLimits::default());
    for (e, p) in [(8u32, 24u32), (11u32, 53u32)] {
        let f = Format::new(e, p).unwrap();
        let w = f.width();
        let sign = 1u128 << (w - 1);
        let bias = f.bias() as u128;
        let zero = 0u128;
        let neg_zero = sign;
        let min_sub = 1u128;
        let neg_min_sub = sign | min_sub;
        let max_sub = (1u128 << (p - 1)) - 1;
        let neg_max_sub = sign | max_sub;
        let min_normal = 1u128 << (p - 1);
        let neg_min_normal = sign | min_normal;
        let one = bias << (p - 1);
        let two = (bias + 1) << (p - 1);
        let half = (bias - 1) << (p - 1);
        let exp_hi = ((1u128 << e) - 2) << (p - 1);
        let exp_lo = min_normal;
        let max_finite = (((1u128 << e) - 2) << (p - 1)) | ((1u128 << (p - 1)) - 1);
        let neg_max_finite = sign | max_finite;
        let inf = ((1u128 << e) - 1) << (p - 1);
        let neg_inf = sign | inf;
        let nan = inf | 1;
        let boundary: Vec<(u128, u128)> = vec![
            (zero, zero),
            (zero, neg_zero),
            (neg_zero, zero),
            (neg_zero, neg_zero),
            (min_sub, min_sub),
            (neg_min_sub, min_sub),
            (max_sub, max_sub),
            (neg_max_sub, max_sub),
            (min_sub, max_sub),
            (max_sub, min_sub),
            (min_normal, min_normal),
            (neg_min_normal, min_normal),
            (min_normal, one),
            (one, min_normal),
            (one, one),
            (one, two),
            (two, half),
            (half, one),
            (exp_hi, exp_lo),
            (exp_lo, exp_hi),
            (exp_hi, exp_hi),
            (exp_lo, exp_lo),
            (max_finite, one),
            (max_finite, two),
            (max_finite, max_finite),
            (neg_max_finite, max_finite),
            (max_finite, zero),
            (one, inf),
            (inf, inf),
            (inf, neg_inf),
            (neg_inf, one),
            (min_sub, inf),
            (nan, nan),
            (nan, one),
            (one, nan),
            (nan, inf),
        ];
        let mut state = 0x9E3779B97F4A7C15u64 ^ (e as u64).wrapping_mul(0x9E3779B97F4A7C15);
        let mut sampled: Vec<(u128, u128)> = Vec::new();
        for _ in 0..64 {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            let a = ((state as u128) >> (64 - w)) & ((1u128 << w) - 1);
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            let b = ((state as u128) >> (64 - w)) & ((1u128 << w) - 1);
            sampled.push((a, b));
        }
        let pairs: Vec<(u128, u128)> = boundary
            .iter()
            .copied()
            .chain(sampled.iter().copied())
            .collect();
        let blast = blast::Blast::default();
        blast.skip_constant_folding.set(true);
        let mut roots = Vec::new();
        for rm in 0..5u8 {
            for name in ["fp.add", "fp.sub", "fp.mul", "fp.div"] {
                let mode = blast.literal(u128::from(rm), 3);
                for (a, b) in pairs.iter() {
                    let result =
                        blast.arithmetic(f, name, mode, blast.literal(*a, w), blast.literal(*b, w));
                    let expected = crate::certify::fp::arithmetic_value(f, name, rm, *a, *b);
                    roots.push(blast.equal(f, result, blast.literal(expected, w), false));
                }
            }
        }
        blast.skip_constant_folding.set(false);
        let (mut session, _) = blast.lower(&roots, &control).unwrap();
        assert_eq!(
            session.check(&[], CheckLimits::default()).unwrap(),
            CheckStatus::Sat,
            "format={e}/{p}"
        );
    }
}
