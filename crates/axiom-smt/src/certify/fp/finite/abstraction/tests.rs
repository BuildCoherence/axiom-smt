use super::*;
use crate::certify::fp::Float;

#[test]
fn directed_sums_need_matching_trees_finite_leaves_and_checked_evidence() {
    let refuted = |source: &str| {
        let parsed = parse(source).unwrap();
        let commands = parsed.iter().collect::<Vec<_>>();
        let control = CheckControl::new(&CheckLimits {
            timeout: Some(std::time::Duration::from_secs(10)),
            cancellation: None,
        });
        refute_modes(&commands, &control, &[(true, false)]).unwrap()
    };
    let source = "(declare-const x Float32)(declare-const y Float32)
        (assert (not (fp.isInfinite x)))(assert (not (fp.isNaN x)))
        (assert (not (fp.isInfinite y)))(assert (not (fp.isNaN y)))
        (define-fun a () Float64 ((_ to_fp 11 53) RNE x))
        (define-fun b () Float64 ((_ to_fp 11 53) RNE y))
        (define-fun w () Float64 (fp.add RNE a (fp.add RNE a b)))
        (define-fun u () Float64 ((_ to_fp 11 53) RNE (fp.add RTP (fp.add RTP y x) x)))
        (assert (not (fp.leq w u)))";
    assert!(refuted(source));
    let lower = source
        .replace("RTP", "RTN")
        .replace("(not (fp.leq w u))", "(fp.gt u w)");
    assert!(refuted(&lower));
    EVIDENCE_FAULT.with(|fault| fault.set(Some(UnsatEvidenceLevel::Trusted)));
    assert!(!refuted(source));
    for changed in [
        source.replace("(assert (not (fp.isNaN x)))", ""),
        source.replace("(fp.add RTP y x)", "(fp.add RTN y x)"),
        source.replace("(fp.add RTP y x)", "(fp.add RTP y y)"),
        source.replace("RTP", "RTN"),
    ] {
        assert!(!refuted(&changed), "{changed}");
    }
}

#[test]
fn subtracting_a_difference_from_zero_preserves_ieee_sums_except_nan() {
    let refuted = |source: &str| {
        let parsed = parse(source).unwrap();
        let commands = parsed.iter().collect::<Vec<_>>();
        let control = CheckControl::new(&CheckLimits::default());
        refute_modes(&commands, &control, &[(true, false)]).unwrap()
    };
    for mode in ["RNE", "RNA", "RTP", "RTN", "RTZ"] {
        for zero in ["+zero", "-zero"] {
            let source = format!(
                "(declare-const x Float32)(declare-const y Float32)
                (define-fun a () Float32 (fp.sub {mode} x (fp.sub RTP (_ {zero} 8 24) y)))
                (define-fun b () Float32 (fp.add {mode} y x))
                (assert (not (fp.eq a b)))"
            );
            let ordered = format!("{source}(assert (not (fp.isNaN b)))");
            assert!(refuted(&ordered), "{ordered}");
            EVIDENCE_FAULT.with(|fault| fault.set(Some(UnsatEvidenceLevel::Trusted)));
            assert!(!refuted(&ordered));
            assert!(!refuted(&source));
        }
    }
    // -0 - (+0 - +0) is -0 while -0 + +0 is +0.
    assert!(!refuted(
        "(declare-const x Float32)(declare-const y Float32)
        (assert (= x (_ -zero 8 24)))(assert (= y (_ +zero 8 24)))
        (assert (distinct (fp.sub RNE x (fp.sub RNE (_ +zero 8 24) y)) (fp.add RNE x y)))"
    ));
}

#[test]
fn abstract_fp_commutative_arithmetic_requires_checked_original_refutations() {
    for mode in ["RNE", "RNA", "RTP", "RTN", "RTZ"] {
        for (left, right) in [
            (
                format!("(fp.add {mode} a b)"),
                format!("(fp.add {mode} b a)"),
            ),
            (
                format!("(fp.mul {mode} a b)"),
                format!("(fp.mul {mode} b a)"),
            ),
            (
                format!("(fp.fma {mode} a b c)"),
                format!("(fp.fma {mode} b a c)"),
            ),
        ] {
            let source = format!("(declare-const a Float64)(declare-const b Float64)(declare-const c Float64)(assert (distinct {left} {right}))");
            assert!(check(&source), "{source}");
            EVIDENCE_FAULT.with(|fault| fault.set(Some(UnsatEvidenceLevel::Trusted)));
            assert!(!check(&source), "trusted: {source}");
        }
    }
}

#[test]
fn abstract_fp_commutative_cache_preserves_nan_modes_and_ordered_operations() {
    for (left, right) in [
        ("(fp.add RNE a b)", "(fp.add RTP b a)"),
        ("(fp.mul RNE a b)", "(fp.mul RTZ b a)"),
        ("(fp.sub RNE a b)", "(fp.sub RNE b a)"),
        ("(fp.div RNE a b)", "(fp.div RNE b a)"),
        ("(fp.fma RNE a b c)", "(fp.fma RNE b c a)"),
    ] {
        let source = format!("(declare-const a Float32)(declare-const b Float32)(declare-const c Float32)(assert (distinct {left} {right}))");
        assert!(!check(&source), "{source}");
    }
    for op in ["fp.add", "fp.mul", "fp.fma"] {
        let addend = if op == "fp.fma" { " c" } else { "" };
        let source = format!("(declare-const a Float32)(declare-const b Float32)(declare-const c Float32)(assert (not (fp.eq ({op} RNE a b{addend}) ({op} RNE b a{addend}))))");
        assert!(!check(&source), "{source}");
    }
}

#[test]
fn abstract_fp_candidate_repairs_follow_let_scopes_and_original_constraints() {
    let source = "(declare-const a Float32)(declare-const square Float32)(declare-const coefficient Float32)(declare-const output Float32)(declare-const p Bool)(assert (= a ((_ to_fp 8 24) #x3f400000)))(assert (let ((a a) (b coefficient)) (and (= square (fp.mul RNE a a)) (= output (fp.add RNE square b)))))(assert p)";
    let commands = parse(source).unwrap();
    let refs = commands.iter().collect::<Vec<_>>();
    let control = CheckControl::new(&CheckLimits::default());
    let Some(Outcome::Sat(printed, _)) = super::check(&refs, &control).unwrap() else {
        panic!("missing repaired QF model");
    };
    assert!(super::super::super::judge(&refs, &printed, &control).is_ok());
    let values = super::super::super::model_values(&printed, &control).unwrap();
    assert_eq!(
        values["a"],
        Value::Float(Format::new(8, 24).unwrap(), 0x3f400000)
    );
    assert_eq!(
        values["square"],
        Value::Float(Format::new(8, 24).unwrap(), 0x3f100000)
    );
    let false_source = parse(&format!("{source}(assert (fp.isZero square))")).unwrap();
    assert!(!matches!(
        super::check(&false_source.iter().collect::<Vec<_>>(), &control).unwrap(),
        Some(Outcome::Sat(..))
    ));
}

#[test]
fn abstract_fp_candidate_repairs_follow_boolean_definitions_and_large_dependencies() {
    let mut source = "(declare-const a Float32)(declare-const coefficient Float32)".to_owned();
    for index in 0..36 {
        source.push_str(&format!("(declare-const v{index} Float32)"));
    }
    source.push_str(
        "(define-fun p0 () Bool (and (= a ((_ to_fp 8 24) #x3f400000)) (= v0 (fp.mul RNE a a))))",
    );
    for index in 1..36 {
        let previous = index - 1;
        source.push_str(&format!("(define-fun p{index} () Bool (and p{previous} (= v{index} (fp.add RNE v{previous} coefficient))))"));
    }
    source.push_str("(assert p35)");
    let commands = parse(&source).unwrap();
    let refs = commands.iter().collect::<Vec<_>>();
    let control = CheckControl::new(&CheckLimits {
        timeout: Some(std::time::Duration::from_secs(10)),
        cancellation: None,
    });
    let Some(Outcome::Sat(printed, _)) = super::check(&refs, &control).unwrap() else {
        panic!("missing Boolean-definition repair");
    };
    assert!(super::super::super::judge(&refs, &printed, &control).is_ok());
    let wrong = parse(&format!("{source}(assert (fp.isZero v0))")).unwrap();
    assert!(!matches!(
        super::check(&wrong.iter().collect::<Vec<_>>(), &control).unwrap(),
        Some(Outcome::Sat(..))
    ));
}

#[test]
fn fused_abstraction_admits_every_tiny_fma_result() {
    let f = Format::new(2, 2).unwrap();
    for rm in 0..5 {
        let control = CheckControl::new(&CheckLimits::default());
        let source = Analysis::read(&[], &control).unwrap();
        let mut projection = Projection::new(&source, &control).unwrap();
        let mode = projection.fresh(Sort::Rounding).unwrap();
        agrees(&mut projection, &mode, Value::Rounding(rm));
        for x in 0..1u128 << f.width() {
            for y in 0..1u128 << f.width() {
                for z in 0..1u128 << f.width() {
                    let values = [x, y, z].map(|bits| Value::Float(f, bits));
                    let expected = Float { format: f, bits: x }
                        .fma(
                            rm,
                            Float { format: f, bits: y },
                            Float { format: f, bits: z },
                        )
                        .unwrap();
                    let args = values.map(|value| projection.literal(value).unwrap());
                    let actual = projection.fused(f, &mode, &args).unwrap();
                    agrees(&mut projection, &actual, Value::Float(f, expected.bits));
                }
            }
        }
        satisfiable(&mut projection);
    }
}

#[test]
fn fused_abstraction_uses_unrounded_product_and_checked_evidence() {
    for source in [
        "(declare-const x Float32)(declare-const y Float32)(declare-const z Float32)(assert (fp.isNaN x))(assert (not (fp.isNaN (fp.fma RNE x y z))))",
        "(declare-const x Float32)(declare-const y Float32)(declare-const z Float32)(define-fun r () Float32 (fp.fma RNE x y z))(assert (fp.isInfinite x))(assert (not (fp.isNaN r)))(assert (not (fp.isInfinite r)))",
        "(declare-const x Float32)(declare-const y Float32)(declare-const z Float32)(define-fun r () Float32 (fp.fma RNE x y z))(assert (fp.isZero x))(assert (not (fp.isZero z)))(assert (not (fp.isNaN r)))(assert (distinct r z))",
        "(declare-const m RoundingMode)(declare-const x Float32)(declare-const y Float32)(declare-const z Float32)(assert (= m RTN))(assert (= x (_ +zero 8 24)))(assert (= y (_ -zero 8 24)))(assert (= z (_ +zero 8 24)))(assert (fp.isPositive (fp.fma m x y z)))",
        "(declare-const x Float32)(assert (= x ((_ to_fp 8 24) #x7f7fffff)))(assert (not (fp.isNegative (fp.fma RNE x x (_ -oo 8 24)))))",
    ] {
        assert!(check(source), "{source}");
        force_evidence_for_test(UnsatEvidenceLevel::Trusted);
        assert!(!check(source), "{source}");
    }
    assert!(!check("(declare-const x Float32)(assert (= x ((_ to_fp 8 24) #x7f7fffff)))(assert (not (fp.isNaN (fp.fma RNE x x (_ -oo 8 24)))))"));
}

#[test]
fn remainder_abstraction_admits_every_tiny_ieee_result() {
    let f = Format::new(2, 3).unwrap();
    let control = CheckControl::new(&CheckLimits::default());
    let source = Analysis::read(&[], &control).unwrap();
    for x in 0..1u128 << f.width() {
        for y in 0..1u128 << f.width() {
            let a = Float { format: f, bits: x };
            let b = Float { format: f, bits: y };
            let expected = if a.nan() || b.nan() || a.inf() || b.zero() {
                Float::special(f, "NaN")
            } else if b.inf() {
                a
            } else {
                let quotient = a.rational() / b.rational();
                let (mut nearest, remainder) = quotient
                    .numer()
                    .clone()
                    .div_rem_floor(quotient.denom().clone());
                let twice = remainder << 1u32;
                if twice > *quotient.denom() || (twice == *quotient.denom() && nearest.is_odd()) {
                    nearest += 1;
                }
                Float::round(f, 0, a.rational() - b.rational() * nearest, a.sign()).unwrap()
            };
            assert!(
                a.remainder(b).unwrap().equal(expected, false),
                "x={x} y={y}"
            );
            let mut projection = Projection::new(&source, &control).unwrap();
            let a = projection.literal(Value::Float(f, x)).unwrap();
            let b = projection.literal(Value::Float(f, y)).unwrap();
            let actual = projection.remainder(f, &a, &b).unwrap();
            let expected = projection.literal(Value::Float(f, expected.bits)).unwrap();
            let equal = projection.equal(&actual, &expected, false).unwrap();
            projection.constrain(equal).unwrap();
            assert_eq!(
                projection
                    .session
                    .check(&[], CheckLimits::default())
                    .unwrap(),
                CheckStatus::Sat,
                "x={x} y={y}"
            );
        }
    }
}

#[test]
fn remainder_half_divisor_bounds_keep_subnormals_and_zero_signs() {
    for (exponent, precision) in [(2, 3), (3, 5), (8, 24), (11, 53)] {
        let f = Format::new(exponent, precision).unwrap();
        let literal = |bits| {
            format!(
                "((_ to_fp {exponent} {precision}) #b{bits:0width$b})",
                width = f.width() as usize
            )
        };
        let declarations = format!("(declare-const x (_ FloatingPoint {exponent} {precision}))(declare-const y (_ FloatingPoint {exponent} {precision}))");
        for bits in [1, (1u128 << (f.width() - 1)) | 1] {
            let minimum = literal(bits);
            let source = format!("{declarations}(assert (= y {minimum}))(assert (not (fp.isNaN x)))(assert (not (fp.isInfinite x)))(assert (not (fp.isZero (fp.rem x y))))");
            assert!(check(&source), "{source}");
            let source = format!("{declarations}(assert (= x {minimum}))(assert (not (fp.isNaN y)))(assert (not (fp.isZero y)))(assert (distinct (fp.abs y) {}))(assert (distinct (fp.rem x y) x))", literal(1));
            assert!(check(&source), "{source}");
        }
        let source = format!("{declarations}(assert (= x {}))(assert (= y {}))(assert (= (fp.rem x y) (_ -zero {exponent} {precision})))", literal((1u128 << (f.width() - 1)) | 1), literal(1));
        assert!(!check(&source), "{source}");
        let source = format!(
            "{declarations}(assert (= x {}))(assert (= y {}))(assert (= (fp.rem x y) {}))",
            literal(3),
            literal(2),
            literal((1u128 << (f.width() - 1)) | 1)
        );
        assert!(!check(&source), "{source}");
    }
}

#[test]
fn remainder_refutations_require_checked_evidence_and_keep_signed_zeros() {
    let source =
        "(declare-const x Float32)(declare-const y Float32)(assert (fp.isInfinite (fp.rem x y)))";
    assert!(check(source));
    force_evidence_for_test(UnsatEvidenceLevel::Trusted);
    assert!(!check(source));
    assert!(check("(declare-const x Float32)(assert (fp.isZero x))(assert (not (= (fp.rem x (_ +oo 8 24)) x)))"));
    for source in [
        "(declare-const x Float32)(assert (= x (_ -zero 8 24)))(assert (= (fp.rem x (_ +oo 8 24)) (_ -zero 8 24)))",
        "(declare-const x Float32)(assert (= x ((_ to_fp 8 24) RNE 3)))(assert (fp.isNegative (fp.rem x ((_ to_fp 8 24) RNE 2))))",
        "(declare-const x Float32)(assert (fp.isNaN (fp.rem x (_ +zero 8 24))))",
    ] {
        assert!(!check(source), "{source}");
    }
}

fn check(source: &str) -> bool {
    let commands = parse(source).unwrap();
    let control = CheckControl::new(&CheckLimits {
        timeout: Some(std::time::Duration::from_secs(10)),
        cancellation: None,
    });
    refute_modes(
        &commands.iter().collect::<Vec<_>>(),
        &control,
        &[(false, false), (true, false), (true, true)],
    )
    .unwrap_or(false)
}

#[test]
fn abstract_fp_raw_predicates_signs_nan_equality_and_signed_zeros() {
    for source in [
        "(declare-const x (_ BitVec 32))(assert (= x #x7fc00001))(assert (not (fp.isNaN ((_ to_fp 8 24) x))))",
        "(declare-const x (_ BitVec 32))(assert (= x #x80000000))(assert (not (fp.isZero ((_ to_fp 8 24) x))))",
        "(declare-const x (_ BitVec 32))(assert (= x #x80000000))(assert (not (fp.eq ((_ to_fp 8 24) x) (_ +zero 8 24))))",
        "(declare-const x (_ BitVec 32))(assert (= x #x7fc00001))(assert (fp.eq ((_ to_fp 8 24) x) ((_ to_fp 8 24) x)))",
        "(declare-const x (_ BitVec 32))(assert (= x #xffc00002))(assert (not (= ((_ to_fp 8 24) x) (_ NaN 8 24))))",
        "(declare-const x Float32)(assert (fp.isNegative (fp.abs x)))",
        "(declare-const x Float32)(assert (not (= (fp.neg (fp.neg x)) x)))",
    ] { assert!(check(source), "{source}"); }
    for source in [
        "(declare-const x Float32)(assert (not (fp.eq x x)))",
        "(declare-const x Float32)(assert (= x (_ -zero 8 24)))(assert (not (= x (_ +zero 8 24))))",
        "(declare-const x Float32)(assert (not (= (fp.neg x) x)))",
    ] {
        assert!(!check(source), "{source}");
    }
}

#[test]
fn abstract_fp_exact_integer_templates_match_original_evaluation() {
    for (width, e, p, values) in [
        (4, 5, 8, vec![0u128, 1, 7, 8, 15]),
        (8, 8, 24, vec![0, 1, 127, 128, 255]),
        (32, 11, 53, vec![0, 1, 2147483647, 2147483648, 4294967295]),
    ] {
        for unsigned in [false, true] {
            for bits in &values {
                let operator = if unsigned { "to_fp_unsigned" } else { "to_fp" };
                let conversion = format!("((_ {operator} {e} {p}) RNE (_ bv{bits} {width}))");
                let expr = parse(&conversion).unwrap().remove(0);
                let control = CheckControl::new(&CheckLimits::default());
                let value = Environment::default()
                    .eval(&expr, &HashMap::new(), &control)
                    .unwrap();
                let source=format!("(declare-const x (_ BitVec {width}))(assert (= x (_ bv{bits} {width})))(assert (not (= ((_ {operator} {e} {p}) RNE x) {})))",value.text());
                assert!(check(&source), "{source}");
            }
        }
    }
}

#[test]
fn abstract_fp_classification_matches_every_tiny_format_value() {
    let control = CheckControl::new(&CheckLimits::default());
    for bits in 0..64 {
        for predicate in [
            "fp.isNaN",
            "fp.isZero",
            "fp.isNormal",
            "fp.isSubnormal",
            "fp.isInfinite",
            "fp.isNegative",
            "fp.isPositive",
        ] {
            let expr = parse(&format!("({predicate} ((_ to_fp 3 3) (_ bv{bits} 6)))"))
                .unwrap()
                .remove(0);
            let Value::Boolean(expected) = Environment::default()
                .eval(&expr, &HashMap::new(), &control)
                .unwrap()
            else {
                panic!("predicate")
            };
            let assertion = if expected {
                format!("(not ({predicate} ((_ to_fp 3 3) x)))")
            } else {
                format!("({predicate} ((_ to_fp 3 3) x))")
            };
            let source = format!(
                "(declare-const x (_ BitVec 6))(assert (= x (_ bv{bits} 6)))(assert {assertion})"
            );
            assert!(check(&source), "{source}");
        }
    }
}

#[test]
fn abstract_fp_zero_subtraction_handles_nan_and_zero_polarity() {
    for bits in 0..64 {
        let control = CheckControl::new(&CheckLimits::default());
        let expr = parse(&format!(
            "(fp.sub RNE (_ -zero 3 3) ((_ to_fp 3 3) (_ bv{bits} 6)))"
        ))
        .unwrap()
        .remove(0);
        let expected = Environment::default()
            .eval(&expr, &HashMap::new(), &control)
            .unwrap();
        let source=format!("(declare-const x (_ BitVec 6))(assert (= x (_ bv{bits} 6)))(assert (not (= (fp.sub RNE (_ -zero 3 3) ((_ to_fp 3 3) x)) {})))",expected.text());
        assert!(check(&source), "{source}");
    }
    assert!(!check("(declare-const x Float32)(assert (= x (_ -zero 8 24)))(assert (not (= (fp.sub RTN (_ -zero 8 24) x) (fp.neg x))))"));
}

#[test]
fn abstract_fp_opaque_operations_do_not_restrict_exceptional_conversions() {
    for source in [
        "(declare-const x Float32)(assert (fp.isNaN x))(assert (= ((_ fp.to_sbv 8) RTZ x) #x00))",
        "(declare-const x (_ BitVec 32))(assert (fp.isInfinite ((_ to_fp 3 3) RNE x)))",
        "(declare-const x Float32)(declare-const y Float32)(assert (not (= (fp.add RNE x y) (fp.add RTP x y))))",
        "(declare-const x Float32)(assert (fp.isInfinite (fp.mul RNE x x)))",
    ] {assert!(!check(source),"{source}");}
}

#[test]
fn abstract_fp_arrays_and_definition_arguments_bind_the_original_terms() {
    assert!(check("(declare-const a (Array (_ BitVec 8) (_ BitVec 8)))(assert (= (select a #x00) #x80))(assert (not (fp.isNegative ((_ to_fp 5 3) (select a #x00)))))"));
    assert!(!check("(define-fun f ((x Float32)) Float32 (fp.add RNE x x))(assert (not (= (f (_ +zero 8 24)) (f (_ +oo 8 24)))))"));
}

#[test]
fn abstract_fp_typed_arrays_preserve_nan_zeros_boolean_reads_and_aliases() {
    for bits in 0..64u128 {
        let source = format!("(define-sort F () (_ FloatingPoint 3 3))(declare-const a (Array (_ BitVec 2) F))(declare-const x F)(assert (= x ((_ to_fp 3 3) (_ bv{bits} 6))))(assert (not (= (select (store a #b00 x) #b00) x)))");
        assert!(check(&source), "{source}");
    }
    for source in [
        "(declare-const a (Array (_ BitVec 2) Bool))(assert (select (store a #b00 false) #b00))(assert (fp.isZero (_ +zero 3 3)))",
        "(declare-const a (Array (_ BitVec 2) Bool))(assert (not (select (store a #b00 true) #b00)))(assert (fp.isZero (_ +zero 3 3)))",
        "(declare-const a (Array (_ BitVec 2) Float32))(assert (= a (store a #b00 (_ -zero 8 24))))(assert (= (select a #b00) (_ +zero 8 24)))",
        "(declare-const a (Array (_ BitVec 2) Float32))(declare-const b (Array (_ BitVec 2) Float32))(assert (= a b))(assert (fp.isNaN (select a #b00)))(assert (not (fp.isNaN (select b #b00))))",
        "(declare-const a (Array (_ BitVec 2) Float32))(assert (distinct (store a #b00 ((_ to_fp 8 24) #x7fc00001)) (store a #b00 ((_ to_fp 8 24) #xff800001))))",
    ] {
        assert!(check(source), "{source}");
        EVIDENCE_FAULT.with(|fault| fault.set(Some(UnsatEvidenceLevel::Trusted)));
        assert!(!check(source), "trusted: {source}");
    }
    for source in [
        "(declare-const a (Array (_ BitVec 2) Float32))(assert (= (select (store a #b00 (_ -zero 8 24)) #b00) (_ -zero 8 24)))",
        "(declare-const a (Array (_ BitVec 2) Bool))(assert (select a #b00))(assert (not (select a #b01)))(assert (fp.isZero (_ +zero 3 3)))",
    ] { assert!(!check(source), "{source}"); }
}

#[test]
fn abstract_fp_exact_conversions_exhaustively_match_independent_evaluator() {
    for (e, p) in [(2, 2), (3, 3)] {
        let f = Format::new(e, p).unwrap();
        let control = CheckControl::new(&CheckLimits::default());
        let source = Analysis::read(&[], &control).unwrap();
        let mut projection = Projection::new(&source, &control).unwrap();
        for rm in 0..5 {
            let mode = projection.literal(Value::Rounding(rm)).unwrap();
            for width in 1..=7 {
                for bits in 0..1u128 << width {
                    for name in ["to_fp", "to_fp_unsigned"] {
                        let head = parse(&format!("(_ {name} {e} {p})")).unwrap().remove(0);
                        let input = Value::Bits(width, bits.into());
                        let expected = constant_call(
                            &source.env,
                            &head,
                            vec![Value::Rounding(rm), input.clone()],
                            &control,
                        )
                        .unwrap();
                        let input = projection.literal(input).unwrap();
                        let actual = projection
                            .converted(name, Sort::Float(f), &mode, &input)
                            .unwrap();
                        agrees(&mut projection, &actual, expected);
                    }
                }
            }
            for bits in 0..1u128 << f.width() {
                let input_value = Value::Float(f, bits);
                let input = projection.literal(input_value.clone()).unwrap();
                let to = Format::new(2, 2).unwrap();
                let expected = crate::certify::fp::number::Float { format: f, bits }
                    .convert(to, rm)
                    .unwrap();
                let actual = projection
                    .converted("to_fp", Sort::Float(to), &mode, &input)
                    .unwrap();
                agrees(&mut projection, &actual, Value::Float(to, expected.bits));
                for width in 1..=7 {
                    for name in ["fp.to_sbv", "fp.to_ubv"] {
                        let head = parse(&format!("(_ {name} {width})")).unwrap().remove(0);
                        let actual = projection
                            .converted(name, Sort::Bits(width), &mode, &input)
                            .unwrap();
                        let expected = constant_call(
                            &source.env,
                            &head,
                            vec![Value::Rounding(rm), input_value.clone()],
                            &control,
                        );
                        let blast = crate::engine::fp::blast::Blast::default();
                        let (_, domain) = blast.to_bits_partial(
                            f,
                            blast.literal(rm as u128, 3),
                            blast.literal(bits, f.width()),
                            width,
                            name == "fp.to_sbv",
                        );
                        let domain = projection.bound_term(&blast, domain, &[]).unwrap();
                        let domain = Typed {
                            sort: Sort::Bool,
                            term: Some(domain),
                            value: None,
                        };
                        agrees(&mut projection, &domain, Value::Boolean(expected.is_ok()));
                        if let Ok(expected) = expected {
                            agrees(&mut projection, &actual, expected);
                        }
                    }
                }
            }
        }
        satisfiable(&mut projection);
    }
    for source in [
        "(declare-const x (_ FloatingPoint 3 3))(assert (fp.isNaN x))(assert (= ((_ fp.to_ubv 4) RNE x) #b1010))",
        "(declare-const x (_ FloatingPoint 3 3))(assert (fp.isInfinite x))(assert (= ((_ fp.to_sbv 4) RNE x) #b1010))",
    ] { assert!(!check(source), "{source}"); }
    for source in [
        "(declare-const x (_ BitVec 8))(assert (= x #x07))(assert (not (= ((_ to_fp_unsigned 3 3) RNE x) ((_ to_fp 3 3) #b010111))))",
        "(declare-const x Float32)(assert (fp.isZero x))(assert (distinct ((_ fp.to_sbv 8) RTZ x) #x00))",
        "(declare-const x Float64)(assert (fp.isNaN x))(assert (not (fp.isNaN ((_ to_fp 8 24) RTN x))))",
    ] {
        assert!(check(source), "{source}");
        EVIDENCE_FAULT.with(|fault| fault.set(Some(UnsatEvidenceLevel::Trusted)));
        assert!(!check(source), "trusted: {source}");
    }
}

#[test]
fn abstract_fp_checked_exact_models_and_refutations_keep_original_authority() {
    for source in [
        "(declare-const x Float32)(declare-const r RoundingMode)(assert (= r RNE))(assert (= x (fp.roundToIntegral r ((_ to_fp 8 24) #x40200000))))",
        "(declare-const a (Array (_ BitVec 2) (_ FloatingPoint 3 3)))(assert (= (select a #b01) (_ -zero 3 3)))(assert (fp.isNaN (select a #b10)))(assert (fp.isZero (fp.roundToIntegral RNE (select a #b00))))",
    ] {
        let commands = parse(source).unwrap();
        let refs = commands.iter().collect::<Vec<_>>();
        let control = CheckControl::new(&CheckLimits::default());
        let Some(Outcome::Sat(text, _)) = check_exact(&refs, &control).unwrap() else {
            panic!("missing original-judged exact model: {source}");
        };
        super::super::super::judge(&refs, &text, &control).unwrap();
    }
    let commands = parse("(declare-const x Float32)(assert (fp.isNegative (fp.abs x)))").unwrap();
    let refs = commands.iter().collect::<Vec<_>>();
    let control = CheckControl::new(&CheckLimits::default());
    EVIDENCE_FAULT.with(|fault| fault.set(Some(UnsatEvidenceLevel::Trusted)));
    assert!(!matches!(
        check_exact(&refs, &control).unwrap(),
        Some(Outcome::Unsat)
    ));
    assert!(matches!(
        check_exact(&refs, &control).unwrap(),
        Some(Outcome::Unsat)
    ));
    let commands = parse("(declare-const x Float32)(assert (fp.isZero x))(assert (not (fp.isZero (fp.rem x ((_ to_fp 8 24) #x3f800000)))))").unwrap();
    let refs = commands.iter().collect::<Vec<_>>();
    assert!(!matches!(
        check_exact(&refs, &control).unwrap(),
        Some(Outcome::Sat(..))
    ));
}

#[test]
fn abstract_fp_constant_reals_cover_every_symbolic_rounding_mode() {
    for (e, p) in [(2, 2), (3, 3), (5, 11), (8, 24), (11, 53)] {
        let f = Format::new(e, p).unwrap();
        let underflow = rug::Rational::from((
            Integer::from(1),
            Integer::from(1) << (f.bias() + p as i32 - 1) as u32,
        ));
        let half_ulp_exponent = f.bias() - p as i32;
        let half_ulp = if half_ulp_exponent >= 0 {
            rug::Rational::from(Integer::from(1) << half_ulp_exponent as u32)
        } else {
            rug::Rational::from((
                Integer::from(1),
                Integer::from(1) << (-half_ulp_exponent) as u32,
            ))
        };
        let overflow = rug::Rational::from(Integer::from(1) << (f.bias() + 1) as u32) - half_ulp;
        let values = [
            rug::Rational::from(0),
            rug::Rational::from((1, 2)),
            rug::Rational::from((9, 8)),
            rug::Rational::from((-9, 8)),
            rug::Rational::from((1, 3)),
            underflow.clone(),
            -underflow,
            overflow,
        ];
        let head = parse(&format!("(_ to_fp {e} {p})")).unwrap().remove(0);
        for (rounding, name) in ["RNE", "RNA", "RTP", "RTN", "RTZ"].iter().enumerate() {
            let control = CheckControl::new(&CheckLimits::default());
            let mut equalities = Vec::new();
            for value in &values {
                let value = Value::Real(value.clone());
                let expected = constant_call(
                    &Environment::default(),
                    &head,
                    vec![Value::Rounding(rounding as u8), value.clone()],
                    &control,
                )
                .unwrap();
                equalities.push(format!(
                    "(= ((_ to_fp {e} {p}) rm {}) {})",
                    value.text(),
                    expected.text()
                ));
            }
            let source = format!(
                "(declare-const rm RoundingMode)(assert (= rm {name}))(assert (not (and {})))",
                equalities.join(" ")
            );
            assert!(check(&source), "{source}");
            EVIDENCE_FAULT.with(|fault| fault.set(Some(UnsatEvidenceLevel::Trusted)));
            assert!(!check(&source), "trusted: {source}");
        }
    }
}

#[test]
fn abstract_fp_constant_reals_keep_distinct_modes_and_refuse_unsigned_real() {
    for source in [
        "(declare-const rm RoundingMode)(assert (= rm RTP))(assert (not (= ((_ to_fp 3 3) rm (/ 9 8)) ((_ to_fp 3 3) RNE (/ 9 8)))))",
        "(declare-const rm RoundingMode)(assert (= rm RTN))(assert (not (= ((_ to_fp 3 3) rm (- (/ 9 8))) ((_ to_fp 3 3) RNE (- (/ 9 8))))))",
        "(declare-const rm RoundingMode)(assert (= rm RNA))(assert (not (= ((_ to_fp 3 3) rm (/ 9 8)) ((_ to_fp 3 3) RTZ (/ 9 8)))))",
    ] {
        assert!(!check(source), "satisfiable: {source}");
    }
    let control = CheckControl::new(&CheckLimits::default());
    let commands = parse("(declare-const rm RoundingMode)").unwrap();
    let refs = commands.iter().collect::<Vec<_>>();
    let source = Analysis::read(&refs, &control).unwrap();
    let mut projection = Projection::new(&source, &control).unwrap();
    let invalid = parse("((_ to_fp_unsigned 3 3) rm (/ 1 2))")
        .unwrap()
        .remove(0);
    assert!(projection.term(&invalid, &HashMap::new(), 0).is_err());
}

#[test]
fn abstract_fp_exact_conversions_cover_standard_rounding_and_range_boundaries() {
    for (e, p, te, tp) in [(11, 53, 8, 24), (8, 24, 5, 11)] {
        let from = Format::new(e, p).unwrap();
        let to = Format::new(te, tp).unwrap();
        let sign = 1u128 << (from.width() - 1);
        let inf = ((1u128 << e) - 1) << (p - 1);
        let one = (from.bias() as u128) << (p - 1);
        let mut inputs = vec![
            0,
            1,
            (1u128 << (p - 1)) - 1,
            1u128 << (p - 1),
            one - 1,
            one,
            one + 1,
            inf - 1,
            inf,
            inf + 1,
        ];
        for power in [to.bias(), 1 - to.bias(), 31, 32, 63, 64] {
            let exponent = from.bias() + power;
            if exponent > 0 && exponent < (1 << e) - 1 {
                let boundary = (exponent as u128) << (p - 1);
                inputs.extend([boundary - 1, boundary, boundary + 1]);
            }
        }
        let mut random = 0x915f_62a3_119d_e7c1u128;
        for _ in 0..64 {
            random = random.wrapping_mul(6364136223846793005).wrapping_add(1);
            inputs.push(random & (sign - 1));
        }
        let control = CheckControl::new(&CheckLimits::default());
        let source = Analysis::read(&[], &control).unwrap();
        for magnitude in inputs {
            let mut projection = Projection::new(&source, &control).unwrap();
            for bits in [magnitude, magnitude | sign] {
                for rm in 0..5 {
                    let mode = projection.literal(Value::Rounding(rm)).unwrap();
                    let input_value = Value::Float(from, bits);
                    let input = projection.literal(input_value.clone()).unwrap();
                    let actual = projection
                        .converted("to_fp", Sort::Float(to), &mode, &input)
                        .unwrap();
                    let expected = crate::certify::fp::number::Float { format: from, bits }
                        .convert(to, rm)
                        .unwrap();
                    agrees(&mut projection, &actual, Value::Float(to, expected.bits));
                    for width in [32, 64] {
                        for name in ["fp.to_sbv", "fp.to_ubv"] {
                            let head = parse(&format!("(_ {name} {width})")).unwrap().remove(0);
                            let expected = constant_call(
                                &source.env,
                                &head,
                                vec![Value::Rounding(rm), input_value.clone()],
                                &control,
                            );
                            let actual = projection
                                .converted(name, Sort::Bits(width), &mode, &input)
                                .unwrap();
                            if let Ok(expected) = expected {
                                agrees(&mut projection, &actual, expected);
                            }
                        }
                    }
                }
            }
            satisfiable(&mut projection);
        }
    }
}

#[test]
fn abstract_fp_cancelled_and_unbounded_real_queries_cannot_certify() {
    let commands = parse("(assert (fp.eq (_ NaN 8 24) (_ NaN 8 24)))").unwrap();
    let token = crate::query::CancellationToken::new();
    token.cancel();
    let control = CheckControl::new(&CheckLimits {
        timeout: None,
        cancellation: Some(token),
    });
    assert!(!refute(&commands.iter().collect::<Vec<_>>(), &control).unwrap_or(false));
    assert!(!check(
        "(declare-const x Real)(assert (fp.isInfinite ((_ to_fp 8 24) RNE x)))"
    ));
}

#[test]
fn abstract_fp_trusted_only_evidence_cannot_authorize_unsat() {
    let source = "(declare-const x Float32)(assert (fp.isNegative (fp.abs x)))";
    assert!(check(source));
    EVIDENCE_FAULT.with(|fault| fault.set(Some(UnsatEvidenceLevel::Trusted)));
    assert!(!check(source));
    assert!(EVIDENCE_FAULT.with(|fault| fault.get().is_none()));
}

fn agrees(projection: &mut Projection<'_>, actual: &Typed, expected: Value) {
    let expected = projection.literal(expected).unwrap();
    let equal = projection.equal(actual, &expected, false).unwrap();
    projection.constrain(equal).unwrap();
}

fn satisfiable(projection: &mut Projection<'_>) {
    assert_eq!(
        projection
            .session
            .check(&[], CheckLimits::default())
            .unwrap(),
        CheckStatus::Sat
    );
}

#[test]
fn abstract_fp_ordering_exhaustively_matches_original_tiny_pairs() {
    for (e, p) in [(2, 2), (3, 3)] {
        let f = Format::new(e, p).unwrap();
        for name in ["fp.lt", "fp.leq", "fp.gt", "fp.geq"] {
            let control = CheckControl::new(&CheckLimits::default());
            let source = Analysis::read(&[], &control).unwrap();
            let mut projection = Projection::new(&source, &control).unwrap();
            for x in 0..1 << f.width() {
                for y in 0..1 << f.width() {
                    let values = [Value::Float(f, x), Value::Float(f, y)];
                    let expected = crate::certify::fp::apply(name, &values).unwrap();
                    let args = values.map(|value| projection.literal(value).unwrap());
                    let actual = projection.apply(name, &args).unwrap();
                    agrees(&mut projection, &actual, expected);
                }
            }
            satisfiable(&mut projection);
        }
    }
}

#[test]
fn abstract_fp_arithmetic_nan_invariants_cover_all_tiny_pairs_and_modes() {
    use crate::certify::fp::number::Float;
    for (e, p) in [(2, 2), (3, 3)] {
        let f = Format::new(e, p).unwrap();
        for name in ["fp.add", "fp.sub", "fp.mul", "fp.div", "fp.sqrt"] {
            let control = CheckControl::new(&CheckLimits::default());
            let source = Analysis::read(&[], &control).unwrap();
            let mut projection = Projection::new(&source, &control).unwrap();
            for x in 0..1 << f.width() {
                let limit = if name == "fp.sqrt" { 1 } else { 1 << f.width() };
                for y in 0..limit {
                    let mut args = vec![projection.literal(Value::Float(f, x)).unwrap()];
                    if name != "fp.sqrt" {
                        args.push(projection.literal(Value::Float(f, y)).unwrap());
                    }
                    let actual = projection.arithmetic(name, &args).unwrap();
                    let mut first = None;
                    for rm in 0..5 {
                        let bits = if name == "fp.sqrt" {
                            crate::certify::fp::unary_value(f, name, rm, x)
                        } else {
                            crate::certify::fp::arithmetic_value(f, name, rm, x, y)
                        };
                        let nan = Float { format: f, bits }.nan();
                        if let Some(previous) = first {
                            assert_eq!(nan, previous, "{e}/{p} {name} {rm} {x}/{y}");
                        } else {
                            first = Some(nan);
                            agrees(&mut projection, &actual, Value::Float(f, bits));
                        }
                    }
                }
            }
            satisfiable(&mut projection);
        }
    }
}

#[test]
fn abstract_fp_bounded_arithmetic_exhaustively_admits_original_tiny_results() {
    for (e, p) in [(2, 2), (3, 3)] {
        let f = Format::new(e, p).unwrap();
        for name in [
            "fp.add", "fp.sub", "fp.mul", "fp.div", "fp.sqrt", "fp.min", "fp.max",
        ] {
            for rm in 0..5 {
                let control = CheckControl::new(&CheckLimits::default());
                let source = Analysis::read(&[], &control).unwrap();
                for x in 0..1 << f.width() {
                    let mut projection = Projection::new(&source, &control).unwrap();
                    let mode = projection.literal(Value::Rounding(rm)).unwrap();
                    let limit = if name == "fp.sqrt" { 1 } else { 1 << f.width() };
                    for y in 0..limit {
                        let values = [Value::Float(f, x), Value::Float(f, y)];
                        let expected = if matches!(name, "fp.min" | "fp.max") {
                            match crate::certify::fp::apply(name, &values) {
                                Ok(value) => value,
                                Err(_) => continue,
                            }
                        } else {
                            Value::Float(
                                f,
                                if name == "fp.sqrt" {
                                    crate::certify::fp::unary_value(f, name, rm, x)
                                } else {
                                    crate::certify::fp::arithmetic_value(f, name, rm, x, y)
                                },
                            )
                        };
                        let mut args = vec![projection.literal(values[0].clone()).unwrap()];
                        if name != "fp.sqrt" {
                            args.push(projection.literal(values[1].clone()).unwrap());
                        }
                        let actual = if matches!(name, "fp.min" | "fp.max") {
                            projection.minimum(f, name, &args[0], &args[1]).unwrap()
                        } else {
                            projection.bounded_arithmetic(name, &mode, &args).unwrap()
                        };
                        agrees(&mut projection, &actual, expected);
                    }
                    satisfiable(&mut projection);
                }
            }
        }
    }
}

#[test]
fn abstract_fp_bounded_arithmetic_and_congruence_require_checked_evidence() {
    for body in [
        "(declare-const x Float32)(declare-const y Float32)(assert (fp.gt y (_ +zero 8 24)))(assert (not (fp.isNaN (fp.add RNE x y))))(assert (fp.lt (fp.add RNE x y) x))",
        "(declare-const x Float32)(declare-const y Float32)(assert (fp.geq y ((_ to_fp 8 24) #x3f800000)))(assert (not (fp.isNaN (fp.mul RTN x y))))(assert (fp.lt (fp.abs (fp.mul RTN x y)) (fp.abs x)))",
        "(declare-const x Float32)(declare-const y Float32)(assert (fp.geq y ((_ to_fp 8 24) #x3f800000)))(assert (not (fp.isNaN (fp.div RTP x y))))(assert (fp.gt (fp.abs (fp.div RTP x y)) (fp.abs x)))",
        "(declare-const x Float32)(assert (fp.geq x ((_ to_fp 8 24) #x3f800000)))(assert (fp.lt (fp.sqrt RNA x) ((_ to_fp 8 24) #x3f800000)))",
        "(declare-const x Float32)(assert (fp.isNegative (fp.sqrt RNE (fp.abs x))))",
        "(declare-const x Float32)(assert (fp.isPositive x))(assert (fp.isNegative (fp.mul RTZ x x)))",
        "(declare-const x Float32)(assert (fp.isPositive x))(assert (fp.isNegative (fp.add RTN x x)))",
        "(declare-const x Float32)(assert (fp.isZero x))(assert (not (fp.isZero (fp.mul RNE x x))))",
        "(declare-const x Float32)(assert (fp.gt x (_ +zero 8 24)))(assert (fp.lt (fp.add RNE x x) x))",
        "(declare-const x Float32)(assert (fp.lt x (_ +zero 8 24)))(assert (fp.isPositive (fp.min x (_ +zero 8 24))))",
        "(declare-const x Float32)(declare-const y Float32)(assert (fp.gt (fp.add RNE x y) (_ +zero 8 24)))(assert (fp.lt (fp.add RNE x y) (_ +zero 8 24)))",
    ] {
        assert!(check(body), "{body}");
        EVIDENCE_FAULT.with(|fault| fault.set(Some(UnsatEvidenceLevel::Trusted)));
        assert!(!check(body), "trusted: {body}");
    }
    for mode in ["RNE", "RNA", "RTP", "RTN", "RTZ"] {
        for zero in ["+zero", "-zero"] {
            assert!(!check(&format!("(declare-const x Float32)(assert (= x (_ {zero} 8 24)))(assert (= (fp.min x (_ -zero 8 24)) (_ {zero} 8 24)))(assert (fp.isZero (fp.add {mode} x x)))")));
        }
    }
}

#[test]
fn abstract_fp_exact_arithmetic_matches_tiny_exhaustion_and_standard_samples() {
    for (e, p) in [(2, 2), (3, 3), (5, 11), (8, 24), (11, 53), (15, 64)] {
        let f = Format::new(e, p).unwrap();
        let mask = u128::MAX >> (128 - f.width());
        let sign = 1u128 << (f.width() - 1);
        let infinity = ((1u128 << e) - 1) << (p - 1);
        let edge = [
            0,
            sign,
            1,
            sign | 1,
            (1u128 << (p - 1)) - 1,
            1u128 << (p - 1),
            infinity - 1,
            infinity,
            infinity | sign,
            infinity | 1,
        ];
        for name in ["fp.add", "fp.sub", "fp.mul", "fp.div", "fp.sqrt"] {
            for rm in 0..5 {
                let control = CheckControl::new(&CheckLimits::default());
                let source = Analysis::read(&[], &control).unwrap();
                let pairs = if e == 2 && p == 2 {
                    (0..16)
                        .flat_map(|x| (0..16).map(move |y| (x, y)))
                        .collect::<Vec<_>>()
                } else {
                    let mut pairs = edge
                        .iter()
                        .flat_map(|x| edge.iter().map(move |y| (*x, *y)))
                        .collect::<Vec<_>>();
                    let mut seed = 0x81a7_9b23_e701_5d43u128;
                    // x87 circuits are wide: fewer random pairs keep the test brief.
                    for _ in 0..if p > 53 { 8 } else { 32 } {
                        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
                        let x = seed & mask;
                        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
                        pairs.push((x, seed & mask));
                    }
                    pairs
                };
                for batch in pairs.chunks(16) {
                    let mut projection = Projection::new(&source, &control).unwrap();
                    let mode = projection.literal(Value::Rounding(rm)).unwrap();
                    for &(x, y) in batch {
                        let mut args = vec![projection.literal(Value::Float(f, x)).unwrap()];
                        if name != "fp.sqrt" {
                            args.push(projection.literal(Value::Float(f, y)).unwrap());
                        }
                        let actual = projection.exact_arithmetic(name, &mode, &args).unwrap();
                        let expected = if name == "fp.sqrt" {
                            crate::certify::fp::unary_value(f, name, rm, x)
                        } else {
                            crate::certify::fp::arithmetic_value(f, name, rm, x, y)
                        };
                        agrees(&mut projection, &actual, Value::Float(f, expected));
                    }
                    satisfiable(&mut projection);
                }
            }
        }
    }
    for source in [
        "(declare-const x Float32)(assert (= x ((_ to_fp 8 24) #x40000000)))(assert (not (= (fp.add RNE x x) ((_ to_fp 8 24) #x40800000))))",
        "(declare-const x Float32)(assert (= x ((_ to_fp 8 24) #x40400000)))(assert (not (= (fp.mul RNE x x) ((_ to_fp 8 24) #x41100000))))",
    ] {
        assert!(check(source), "{source}");
        EVIDENCE_FAULT.with(|fault| fault.set(Some(UnsatEvidenceLevel::Trusted)));
        assert!(!check(source), "trusted: {source}");
    }
}

#[test]
fn abstract_fp_exact_integral_rounding_exhaustively_matches_tiny_values() {
    for (e, p) in [(2, 2), (3, 3)] {
        let f = Format::new(e, p).unwrap();
        for rm in 0..5 {
            let control = CheckControl::new(&CheckLimits::default());
            let source = Analysis::read(&[], &control).unwrap();
            let mut projection = Projection::new(&source, &control).unwrap();
            projection.exact = true;
            let mode = projection.literal(Value::Rounding(rm)).unwrap();
            for x in 0..1 << f.width() {
                let input = projection.literal(Value::Float(f, x)).unwrap();
                let actual = projection
                    .apply("fp.roundToIntegral", &[mode.clone(), input])
                    .unwrap();
                let expected = crate::certify::fp::unary_value(f, "fp.roundToIntegral", rm, x);
                agrees(&mut projection, &actual, Value::Float(f, expected));
            }
            satisfiable(&mut projection);
        }
    }
}

#[test]
fn abstract_fp_exact_fma_exhaustively_matches_tiny_triples() {
    let f = Format::new(2, 2).unwrap();
    for rm in 0..5 {
        let control = CheckControl::new(&CheckLimits::default());
        let source = Analysis::read(&[], &control).unwrap();
        for x in 0..16 {
            let mut projection = Projection::new(&source, &control).unwrap();
            projection.exact = true;
            let mode = projection.literal(Value::Rounding(rm)).unwrap();
            let a = projection.literal(Value::Float(f, x)).unwrap();
            for y in 0..16 {
                let b = projection.literal(Value::Float(f, y)).unwrap();
                for z in 0..16 {
                    let c = projection.literal(Value::Float(f, z)).unwrap();
                    let actual = projection
                        .apply("fp.fma", &[mode.clone(), a.clone(), b.clone(), c])
                        .unwrap();
                    let expected = crate::certify::fp::fma_value(f, rm, x, y, z);
                    agrees(&mut projection, &actual, Value::Float(f, expected));
                }
            }
            satisfiable(&mut projection);
        }
    }
}

#[test]
fn abstract_fp_integral_rounding_and_fma_require_checked_refutations() {
    for source in [
        "(declare-const x Float32)(assert (= x ((_ to_fp 8 24) #x3fc00000)))(assert (not (= (fp.roundToIntegral RNE x) ((_ to_fp 8 24) #x40000000))))",
        "(declare-const x Float32)(assert (= x (_ -zero 8 24)))(assert (not (= (fp.roundToIntegral RTP x) (_ -zero 8 24))))",
        "(declare-const x Float32)(assert (fp.isNaN x))(assert (not (fp.isNaN (fp.roundToIntegral RTZ x))))",
        "(declare-const x Float32)(assert (= x (_ +oo 8 24)))(assert (not (= (fp.roundToIntegral RNA x) x)))",
        "(declare-const x Float32)(assert (= x ((_ to_fp 8 24) #x3f800001)))(assert (not (= (fp.fma RNE x ((_ to_fp 8 24) #x3f7ffffe) ((_ to_fp 8 24) #xbf800000)) ((_ to_fp 8 24) #xa8800000))))",
        "(declare-const x (_ FloatingPoint 2 2))(assert (= x (_ +oo 2 2)))(assert (not (fp.isNaN (fp.fma RTN x (_ +zero 2 2) (_ +zero 2 2)))))",
    ] {
        assert!(check(source), "{source}");
        EVIDENCE_FAULT.with(|fault| fault.set(Some(UnsatEvidenceLevel::Trusted)));
        assert!(!check(source), "trusted: {source}");
    }
    for source in [
        "(declare-const x Float32)(assert (not (= (fp.roundToIntegral RNE x) (fp.roundToIntegral RTP x))))",
        "(declare-const x (_ FloatingPoint 2 2))(assert (not (= (fp.fma RNE x x x) (fp.fma RTZ x x x))))",
        "(declare-const x Float32)(assert (= x (_ -zero 8 24)))(assert (not (= (fp.roundToIntegral RNE x) (_ +zero 8 24))))",
    ] {
        assert!(!check(source), "satisfiable: {source}");
    }
}

#[test]
fn abstract_fp_integer_invariants_cover_rounding_overflow_and_zero() {
    for (e, p) in [(2, 2), (3, 3)] {
        let f = Format::new(e, p).unwrap();
        for unsigned in [false, true] {
            let operator = if unsigned { "to_fp_unsigned" } else { "to_fp" };
            let head = parse(&format!("(_ {operator} {e} {p})")).unwrap().remove(0);
            let control = CheckControl::new(&CheckLimits::default());
            let source = Analysis::read(&[], &control).unwrap();
            let mut projection = Projection::new(&source, &control).unwrap();
            for width in 1..=7 {
                for bits in 0..1u128 << width {
                    for rm in 0..5 {
                        let input = Value::Bits(width, bits.into());
                        let expected = constant_call(
                            &source.env,
                            &head,
                            vec![Value::Rounding(rm), input.clone()],
                            &control,
                        )
                        .unwrap();
                        let input = projection.literal(input).unwrap();
                        let actual = projection.integer_conversion(f, &input, unsigned).unwrap();
                        agrees(&mut projection, &actual, expected);
                    }
                }
            }
            satisfiable(&mut projection);
        }
    }
}

#[test]
fn abstract_fp_widening_exhaustively_preserves_values_and_specials() {
    use crate::certify::fp::number::Float;
    for (e, p, target_e, target_p) in [
        (2, 2, 2, 2),
        (2, 3, 2, 5),
        (2, 3, 3, 3),
        (2, 3, 5, 7),
        (2, 9, 3, 9),
        (3, 3, 4, 5),
    ] {
        let from = Format::new(e, p).unwrap();
        let to = Format::new(target_e, target_p).unwrap();
        let control = CheckControl::new(&CheckLimits::default());
        let source = Analysis::read(&[], &control).unwrap();
        let mut projection = Projection::new(&source, &control).unwrap();
        for bits in 0..1 << from.width() {
            let input = projection.bits(bits, from.width()).unwrap();
            let term = projection.widen(from, to, input).unwrap();
            let actual = Typed {
                sort: Sort::Float(to),
                term: Some(term),
                value: None,
            };
            for rm in 0..5 {
                let expected = Float { format: from, bits }.convert(to, rm).unwrap().bits;
                agrees(&mut projection, &actual, Value::Float(to, expected));
            }
        }
        satisfiable(&mut projection);
    }
}

#[test]
fn abstract_fp_widening_covers_standard_and_maximum_width_boundaries() {
    use crate::certify::fp::number::Float;
    for (e, p, target_e, target_p) in [
        (8, 24, 11, 53),
        (2, 125, 3, 125),
        (14, 113, 15, 113),
        (3, 3, 15, 113),
        (2, 125, 2, 126),
    ] {
        let from = Format::new(e, p).unwrap();
        let to = Format::new(target_e, target_p).unwrap();
        let control = CheckControl::new(&CheckLimits::default());
        let source = Analysis::read(&[], &control).unwrap();
        let mut projection = Projection::new(&source, &control).unwrap();
        let ones = (1u128 << e) - 1;
        let sign = 1u128 << (from.width() - 1);
        for magnitude in [
            0,
            1,
            (1u128 << (p - 1)) - 1,
            1u128 << (p - 1),
            ((ones - 1) << (p - 1)) | ((1u128 << (p - 1)) - 1),
            ones << (p - 1),
            (ones << (p - 1)) | 1,
        ] {
            for negative in [0, sign] {
                let bits = magnitude | negative;
                let input = projection.bits(bits, from.width()).unwrap();
                let term = projection.widen(from, to, input).unwrap();
                let actual = Typed {
                    sort: Sort::Float(to),
                    term: Some(term),
                    value: None,
                };
                for rm in 0..5 {
                    let expected = Float { format: from, bits }.convert(to, rm).unwrap().bits;
                    agrees(&mut projection, &actual, Value::Float(to, expected));
                }
            }
        }
        satisfiable(&mut projection);
    }
    assert!(check("(declare-const r RoundingMode)(declare-const x (_ FloatingPoint 3 3))(assert (= x ((_ to_fp 3 3) #b000001)))(assert (not (= ((_ to_fp 4 5) r x) ((_ to_fp 4 5) RNE ((_ to_fp 3 3) #b000001)))))"));
}

#[test]
fn abstract_fp_wide_product_promotion_proves_narrowed_mul_identity() {
    let source = "(declare-const x (_ FloatingPoint 2 3))(declare-const y (_ FloatingPoint 2 3))(declare-const pw RoundingMode)(declare-const qw RoundingMode)(declare-const m RoundingMode)(declare-const n RoundingMode)(assert (let ((wx ((_ to_fp 4 6) pw x)) (wy ((_ to_fp 4 6) qw y))) (not (= ((_ to_fp 2 3) n (fp.mul m wx wy)) (fp.mul n x y)))))";
    assert!(check(source), "{source}");
}

#[test]
fn abstract_fp_wide_product_promotion_with_nullary_alias_proves_identity() {
    let source = "(declare-const x Float32)(declare-const y Float32)(declare-const pw RoundingMode)(declare-const qw RoundingMode)(declare-const m RoundingMode)(declare-const n RoundingMode)(define-fun product () Float64 (fp.mul m ((_ to_fp 11 53) pw x) ((_ to_fp 11 53) qw y)))(assert (not (= ((_ to_fp 8 24) n product) (fp.mul n x y))))";
    assert!(check(source), "{source}");
}

#[test]
fn abstract_fp_wide_product_promotion_with_fp_eq_finite_premises_proves_identity() {
    let source = "(declare-const x Float32)(declare-const y Float32)(declare-const pw RoundingMode)(declare-const qw RoundingMode)(declare-const m RoundingMode)(declare-const n RoundingMode)(assert (not (fp.isNaN x)))(assert (not (fp.isInfinite x)))(assert (not (fp.isNaN y)))(assert (not (fp.isInfinite y)))(assert (not (fp.eq ((_ to_fp 8 24) n (fp.mul m ((_ to_fp 11 53) pw x) ((_ to_fp 11 53) qw y))) (fp.mul n x y))))";
    assert!(check(source), "{source}");
}

#[test]
fn abstract_fp_wide_product_promotion_preserves_signed_zero_product_signs() {
    let source = "(declare-const pw RoundingMode)(declare-const qw RoundingMode)(declare-const m RoundingMode)(declare-const n RoundingMode)(assert (not (= ((_ to_fp 8 24) n (fp.mul m ((_ to_fp 11 53) pw (_ -zero 8 24)) ((_ to_fp 11 53) qw (_ +zero 8 24)))) (fp.mul n (_ -zero 8 24) (_ +zero 8 24)))))";
    assert!(check(source), "{source}");
}

#[test]
fn abstract_fp_wide_product_promotion_rejects_failed_guards() {
    for source in [
        "(declare-const x (_ FloatingPoint 2 3))(declare-const y (_ FloatingPoint 2 3))(assert (= x ((_ to_fp 2 3) #b00111)))(assert (= y ((_ to_fp 2 3) #b00111)))(assert (not (= ((_ to_fp 2 3) RTP (fp.mul RTN ((_ to_fp 4 5) RTN x) ((_ to_fp 4 5) RTN y))) (fp.mul RTP x y))))",
        "(declare-const x (_ FloatingPoint 4 4))(declare-const y (_ FloatingPoint 4 4))(assert (= x ((_ to_fp 4 4) #b00000001)))(assert (= y ((_ to_fp 4 4) #b00110001)))(assert (not (= ((_ to_fp 4 4) RNE (fp.mul RTN ((_ to_fp 3 8) RNE x) ((_ to_fp 3 8) RNE y))) (fp.mul RNE x y))))",
        "(declare-const x (_ FloatingPoint 4 4))(declare-const y (_ FloatingPoint 4 4))(assert (= x ((_ to_fp 4 4) #b00000001)))(assert (= y ((_ to_fp 4 4) #b00000001)))(assert (not (= ((_ to_fp 4 4) RTP (fp.mul RNE ((_ to_fp 4 8) RNE x) ((_ to_fp 4 8) RNE y))) (fp.mul RTP x y))))",
    ] {
        let commands = parse(source).unwrap();
        let refs = commands.iter().collect::<Vec<_>>();
        let control = CheckControl::new(&CheckLimits::default());
        let Some(Outcome::Sat(printed, _)) = super::check(&refs, &control).unwrap() else {
            panic!("missing original SAT model: {source}");
        };
        assert!(
            super::super::super::judge(&refs, &printed, &control).is_ok(),
            "invalid original SAT model: {source}"
        );
        assert!(!check(source), "refuted despite failed guard: {source}");
    }
}

#[test]
fn abstract_fp_new_projections_reject_planted_faults_with_checked_evidence() {
    for body in [
        "(declare-const x Float32)(assert (fp.lt x (_ +zero 8 24)))(assert (fp.geq x (_ -zero 8 24)))",
        "(declare-const x Float32)(assert (fp.gt x (_ -zero 8 24)))(assert (fp.leq x (_ +zero 8 24)))",
        "(declare-const x Float32)(assert (fp.isNaN x))(assert (fp.leq x x))",
        "(declare-const x Float32)(assert (fp.lt x (_ +zero 8 24)))(assert (not (fp.isNaN (fp.sqrt RNE x))))",
        "(declare-const x Float32)(assert (fp.isNaN x))(assert (not (fp.isNaN (fp.add RNE x (_ +zero 8 24)))))",
        "(declare-const x Float32)(assert (fp.isInfinite x))(assert (not (fp.isNaN (fp.sub RTN x x))))",
        "(declare-const x Float32)(assert (fp.isInfinite x))(assert (not (fp.isNaN (fp.mul RTP x (_ -zero 8 24)))))",
        "(declare-const x Float32)(assert (fp.isZero x))(assert (not (fp.isNaN (fp.div RNA x x))))",
        "(declare-const r RoundingMode)(assert (not (fp.isPositive ((_ to_fp 8 24) r (_ bv0 32)))))",
        "(declare-const r RoundingMode)(declare-const x (_ BitVec 8))(assert (fp.isNegative ((_ to_fp_unsigned 2 2) r x)))",
        "(declare-const r RoundingMode)(declare-const x (_ FloatingPoint 2 9))(assert (fp.isZero x))(assert (not (fp.isZero ((_ to_fp 3 9) r x))))",
    ] {
        assert!(check(body), "{body}");
        EVIDENCE_FAULT.with(|fault| fault.set(Some(UnsatEvidenceLevel::Trusted)));
        assert!(!check(body), "trusted evidence: {body}");
    }
    assert!(check("(declare-const a (Array (_ BitVec 8) (_ BitVec 32)))(assert (fp.gt ((_ to_fp 8 24) (select (store a #x00 #x80000000) #x00)) (_ +zero 8 24)))"));
    assert!(!check(
        "(declare-const x Float32)(assert (fp.isNaN x))(assert (not (fp.lt x x)))"
    ));
    assert!(!check("(declare-const x Float32)(assert (fp.isInfinite x))(assert (not (fp.isNaN (fp.add RNE x x))))"));
    assert!(!check("(declare-const x Float32)(assert (fp.isZero x))(assert (= (fp.min x (_ -zero 8 24)) (_ +zero 8 24)))"));
}

#[test]
fn abstract_fp_deep_let_chains_preserve_simultaneous_bindings_and_limits() {
    let mut body = "(fp.lt (fp.abs v623) (_ +zero 8 24))".to_owned();
    for i in (0..624).rev() {
        body = format!("(let ((v{i} x)) {body})");
    }
    let source = format!("(declare-const x Float32)(assert {body})");
    assert!(check(&source));
    assert!(check("(declare-const x Float32)(assert (= x (_ -zero 8 24)))(assert (let ((x (_ +oo 8 24)) (y x)) (fp.isPositive y)))"));
    assert!(!check("(declare-const x Float32)(assert (= x (_ +oo 8 24)))(assert (let ((x (_ -zero 8 24)) (y x)) (fp.isPositive y)))"));
    let commands = parse(&source).unwrap();
    let control = CheckControl::new(&CheckLimits::default()).within_work(32);
    assert!(!refute(&commands.iter().collect::<Vec<_>>(), &control).unwrap_or(false));
    let body = format!(
        "{}x{}",
        "(fp.abs ".repeat(MAX_DEPTH + 1),
        ")".repeat(MAX_DEPTH + 1)
    );
    assert!(!check(&format!(
        "(declare-const x Float32)(assert (fp.lt {body} (_ +zero 8 24)))"
    )));
}

#[test]
fn abstract_fp_coarse_sat_requires_refinement_and_a_fresh_checked_refutation() {
    let commands =
        parse("(declare-const x Float32)(assert (fp.lt (fp.abs x) (_ +zero 8 24)))").unwrap();
    let control = CheckControl::new(&CheckLimits::default());
    let refs = commands.iter().collect::<Vec<_>>();
    let source = Analysis::read(&refs, &control).unwrap();
    for refined in [false, true] {
        let mut projection = Projection::new(&source, &control).unwrap();
        projection.refined = refined;
        for assertion in &source.assertions {
            let root = projection.term(assertion, &HashMap::new(), 0).unwrap();
            projection.constrain(root.term().unwrap()).unwrap();
        }
        let status = projection
            .session
            .check(&[], CheckLimits::default())
            .unwrap();
        assert_eq!(
            status,
            if refined {
                CheckStatus::Unsat
            } else {
                CheckStatus::Sat
            }
        );
        if refined {
            assert!(projection
                .session
                .unsat_evidence_level()
                .unwrap()
                .satisfies(UnsatEvidenceLevel::Lemma));
        } else {
            assert_eq!(projection.session.unsat_evidence_level(), None);
        }
    }
    assert!(check(
        "(declare-const x Float32)(assert (fp.lt (fp.abs x) (_ +zero 8 24)))"
    ));
    EVIDENCE_FAULT.with(|fault| fault.set(Some(UnsatEvidenceLevel::Trusted)));
    assert!(!check(
        "(declare-const x Float32)(assert (fp.lt (fp.abs x) (_ +zero 8 24)))"
    ));
}

#[test]
#[ignore = "Projection diagnosis with an explicit input file."]
fn fp_abstraction_diagnose() {
    let source = std::fs::read_to_string(std::env::var("FP_ABSTRACTION_FILE").unwrap()).unwrap();
    let commands = parse(&source).unwrap();
    let commands = commands
        .iter()
        .filter(|command| {
            items(command)
                .ok()
                .and_then(|xs| xs.first())
                .and_then(atom)
                .is_some_and(|head| {
                    matches!(
                        head,
                        "declare-const" | "declare-fun" | "define-sort" | "define-fun" | "assert"
                    )
                })
        })
        .collect::<Vec<_>>();
    let control = CheckControl::new(&CheckLimits {
        timeout: Some(std::time::Duration::from_secs(5)),
        cancellation: None,
    });
    let result = (|| -> Result<String, String> {
        let preparation = control.within_work(MAX_PREPARATION);
        let source = Analysis::read(&commands, &preparation)?;
        let mut projection = Projection::new(&source, &preparation)?;
        projection.refined = std::env::var("FP_ABSTRACTION_MODE").as_deref() != Ok("coarse");
        projection.exact = std::env::var("FP_ABSTRACTION_MODE").as_deref() == Ok("exact");
        for assertion in &source.assertions {
            let root = projection.term(assertion, &HashMap::new(), 0)?;
            projection.constrain(root.term()?)?;
        }
        let status = projection
            .session
            .check(
                &[],
                CheckLimits {
                    timeout: control.remaining(),
                    cancellation: None,
                },
            )
            .map_err(|e| format!("check: {e:?}"))?;
        Ok(format!(
            "{status:?} {:?}",
            projection.session.unsat_evidence_level()
        ))
    })();
    eprintln!("projection: {result:?}");
}

fn promoted_average_fixture(
    e: u32,
    p: u32,
    wide_e: u32,
    wide_p: u32,
    pinned: Option<(u128, u128)>,
    guarded: bool,
) -> String {
    let width = e + p;
    let source = format!("(_ FloatingPoint {e} {p})");
    let wide = format!("(_ FloatingPoint {wide_e} {wide_p})");
    let two = 1u128 << (width - 2);
    let lower = 2u128 << (p - 1);
    let mut text = format!(
        "(declare-const x {source})(declare-const y {source})\
         (define-fun two () {source} ((_ to_fp {e} {p}) (_ bv{two} {width})))"
    );
    if let Some((x, y)) = pinned {
        text.push_str(&format!(
            "(assert (= x ((_ to_fp {e} {p}) (_ bv{x} {width}))))\
             (assert (= y ((_ to_fp {e} {p}) (_ bv{y} {width}))))"
        ));
    }
    if guarded {
        for name in ["x", "y"] {
            text.push_str(&format!(
                "(assert (not (fp.isNaN {name})))(assert (not (fp.isInfinite {name})))\
                 (assert (fp.geq {name} ((_ to_fp {e} {p}) (_ bv{lower} {width}))))"
            ));
        }
    }
    text.push_str(&format!(
        "(define-fun half_x () {source} (fp.div RNE x two))\
         (define-fun half_y () {source} (fp.div RNE y two))\
         (define-fun average_left () {source} (fp.add RNE half_x half_y))\
         (define-fun wide_sum () {wide} (fp.add RNE ((_ to_fp {wide_e} {wide_p}) RNE x) ((_ to_fp {wide_e} {wide_p}) RNE y)))\
         (define-fun average_right () {source} ((_ to_fp {e} {p}) RNE (fp.div RNE wide_sum ((_ to_fp {wide_e} {wide_p}) RNE two))))\
         (assert (not (fp.eq average_left average_right)))"
    ));
    text
}

fn promoted_average_original_sat(source: &str) {
    let commands = parse(source).unwrap();
    let refs = commands.iter().collect::<Vec<_>>();
    let control = CheckControl::new(&CheckLimits::default());
    let Some(Outcome::Sat(printed, _)) = super::check(&refs, &control).unwrap() else {
        panic!("missing original average SAT model: {source}");
    };
    assert!(super::super::super::judge(&refs, &printed, &control).is_ok());
    assert!(!check(source), "refuted a satisfiable average: {source}");
}

#[test]
fn abstract_fp_promoted_average_requires_checked_guarded_refutations() {
    for (e, p, we, wp) in [(8, 24, 11, 53), (4, 3, 6, 9)] {
        let source = promoted_average_fixture(e, p, we, wp, None, true);
        assert!(check(&source), "{source}");
        EVIDENCE_FAULT.with(|fault| fault.set(Some(UnsatEvidenceLevel::Trusted)));
        assert!(!check(&source), "trusted evidence: {source}");
    }
}

#[test]
fn abstract_fp_promoted_average_keeps_let_and_nullary_aliases() {
    let source = promoted_average_fixture(4, 3, 6, 9, None, true).replace(
        "(assert (not (fp.eq average_left average_right)))",
        "(assert (let ((left average_left) (right average_right)) (not (fp.eq left right))))",
    );
    assert!(check(&source), "{source}");
}

#[test]
fn abstract_fp_promoted_average_failed_precision_and_halving_guards_are_sat() {
    // With only 2p wide bits the first rounding hits a source midpoint:
    // direct average = 1.25; promoted average = 1.5.
    promoted_average_original_sat(&promoted_average_fixture(4, 3, 6, 6, Some((33, 19)), true));
    // RNE halves of two minsubnormals are zero, but their wide average is minsub.
    promoted_average_original_sat(&promoted_average_fixture(3, 3, 6, 9, Some((1, 1)), false));
}

#[test]
fn abstract_fp_promoted_average_admits_nan_and_preserves_signed_zeros() {
    promoted_average_original_sat(&promoted_average_fixture(4, 3, 6, 9, Some((61, 32)), false));
    for (x, y, zero) in [
        (64, 64, "-zero"),
        (64, 0, "+zero"),
        (0, 64, "+zero"),
        (0, 0, "+zero"),
    ] {
        let source = promoted_average_fixture(4, 3, 6, 9, Some((x, y)), false).replace(
            "(assert (not (fp.eq average_left average_right)))",
            &format!(
                "(assert (= average_left (_ {zero} 4 3)))(assert (= average_right (_ {zero} 4 3)))"
            ),
        );
        promoted_average_original_sat(&source);
    }
}
