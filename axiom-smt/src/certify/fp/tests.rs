use super::*;
use crate::query::CheckLimits;

#[test]
fn fp_fma_judge_reads_original_assertions_and_refuses_wrong_values() {
    for (e, p, x, y, z, expected) in super::fma_tests::reference_formats() {
        let f = Format::new(e, p).unwrap();
        let literal = |bits| format!("((_ to_fp {e} {p}) (_ bv{bits} {}))", f.width());
        for mode in ROUNDING_NAMES {
            let expression = format!(
                "(fp.fma {mode} {} {} {})",
                literal(x),
                literal(y),
                literal(z)
            );
            let script = format!("(declare-const r {})(assert (= {expression} r))", f.text());
            assert!(check(
                &script,
                &format!("((define-fun r () {} {}))", f.text(), literal(expected))
            ));
            assert!(!check(
                &script,
                &format!("((define-fun r () {} {}))", f.text(), literal(0))
            ));
        }
    }
    for expression in [
        "(fp.fma RNE (_ +oo 8 24) (_ +zero 8 24) (_ +zero 8 24))",
        "(fp.fma RNE (_ -oo 8 24) ((_ to_fp 8 24) #x3f800000) (_ +oo 8 24))",
    ] {
        assert!(check(&format!("(assert (fp.isNaN {expression}))"), "()"));
        assert!(!check(
            &format!("(assert (not (fp.isNaN {expression})))"),
            "()"
        ));
    }
}

#[test]
fn fp_real_judge_exact_arithmetic_models_and_conversion_modes() {
    for (mode, positive, negative) in [
        ("RNE", 12, 44),
        ("RNA", 13, 45),
        ("RTP", 13, 44),
        ("RTN", 12, 45),
        ("RTZ", 12, 44),
    ] {
        let script = format!("(declare-const r Real)(declare-const f (_ FloatingPoint 3 3))(assert (= r (/ 9 8)))(assert (= f ((_ to_fp 3 3) {mode} r)))(assert (= ((_ to_fp 3 3) {mode} (- r)) ((_ to_fp 3 3) (_ bv{negative} 6))))");
        let model = format!("((define-fun r () Real (/ 9.0 8.0))(define-fun f () (_ FloatingPoint 3 3) ((_ to_fp 3 3) (_ bv{positive} 6))))");
        assert!(check(&script, &model), "{mode}");
        assert!(!check(&script, &model.replace("9.0", "10.0")), "{mode}");
    }
    for assertion in [
        "(= (+ 1.25 0.25 1) 2.5)",
        "(= (- 1.5) (- (/ 3 2)))",
        "(= (- 3 1 0.5) 1.5)",
        "(= (* 2 3 4) 24)",
        "(= (/ 6 (- 2) 3) (- 1))",
        "(< (- 1) 0 1)", "(<= 0 0 1)", "(> 1 0 (- 1))", "(>= 1 1 0)",
        "(distinct (/ 1 3) (/ 1 2))",
        "(= (ite true (/ 2 3) 1) (/ 4 6))",
        "(= (ite false 1 (/ 2 3)) (/ 4 6))",
        "(= (fp.to_real (_ -zero 8 24)) 0)",
        "(= (fp.to_real ((_ to_fp 8 24) #xbf800000)) (- 1))",
        "(= (fp.to_real ((_ to_fp 8 24) #x00000001)) (/ 1 713623846352979940529142984724747568191373312))",
        "(= ((_ to_fp 3 3) RNE 0) (_ +zero 3 3))",
    ] { assert!(check(&format!("(assert {assertion})"),"()"),"{assertion}"); }
    for bad in [
        "(/ 1 0)",
        "(fp.to_real (_ NaN 8 24))",
        "(fp.to_real (_ +oo 8 24))",
        "(fp.to_real (_ -oo 8 24))",
        "(+ 1 true)",
        "(< 1)",
        "(>= 1)",
        "(/ 1)",
        "(* 1)",
        "(+ 1)",
        "((_ to_fp_unsigned 3 3) RNE 1)",
    ] {
        assert!(!check(&format!("(assert (= {bad} {bad}))"), "()"), "{bad}");
    }
    for (n, d, text) in [
        (3, 1, "3.0"),
        (-3, 1, "(- 3.0)"),
        (0, 1, "0.0"),
        (2, 3, "(/ 2.0 3.0)"),
        (-2, 3, "(- (/ 2.0 3.0))"),
    ] {
        let value = Value::Real(Rational::from((n, d)));
        assert_eq!(value.text(), text);
        let expr = parse(text).unwrap();
        assert_eq!(
            Environment::default()
                .eval(&expr[0], &HashMap::new(), &control())
                .unwrap(),
            value
        );
    }
    let packed = (Integer::from(-3) + (Integer::from(1) << 64u32)) << 64u32 | Integer::from(2);
    assert_eq!(
        Value::decoded(Sort::Real, &format!("(_ bv{packed} 128)"), &control()).unwrap(),
        Value::Real(Rational::from((-3, 2)))
    );
    assert!(Value::decoded(Sort::Real, "(_ bv0 128)", &control()).is_err());
}

#[test]
fn fp_array_equality_checks_defaults_and_store_order() {
    let zero = "((as const (Array (_ BitVec 2) (_ BitVec 4))) #x0)";
    let one = "((as const (Array (_ BitVec 2) (_ BitVec 4))) #x1)";
    assert!(check(&format!("(assert (distinct {zero} {one}))"), "()"));
    assert!(!check(&format!("(assert (= {zero} {one}))"), "()"));
    let left = format!("(store (store {zero} #b00 #x7) #b01 #x8)");
    let right = format!("(store (store {zero} #b01 #x8) #b00 #x7)");
    assert!(check(&format!("(assert (= {left} {right}))"), "()"));
    assert!(!check(&format!("(assert (distinct {left} {right}))"), "()"));
    assert!(check(
        &format!("(assert (distinct (store {left} #b00 #x9) {right}))"),
        "()"
    ));
    assert!(check(
        &format!("(assert (= (store {zero} #b00 #x0) {zero}))"),
        "()"
    ));
    assert!(check(
        &format!("(assert (= (store {left} #b00 #x9) (store {right} #b00 #x9)))"),
        "()"
    ));
    let full = (0..4).fold(zero.to_string(), |a, i| {
        format!("(store {a} (_ bv{i} 2) #x1)")
    });
    assert!(check(&format!("(assert (= {full} {one}))"), "()"));
    let partial = (0..3).fold(zero.to_string(), |a, i| {
        format!("(store {a} (_ bv{i} 2) #x1)")
    });
    assert!(!check(&format!("(assert (= {partial} {one}))"), "()"));
    let wide0 = "((as const (Array (_ BitVec 128) (_ BitVec 4))) #x0)";
    let wide1 = "((as const (Array (_ BitVec 128) (_ BitVec 4))) #x1)";
    assert!(!check(&format!("(assert (= {wide0} {wide1}))"), "()"));
}

#[test]
fn fp_array_models_reads_stores_ite_and_roundtrip() {
    let array = "(Array (_ BitVec 4) (_ BitVec 8))";
    let body = format!("(store (store ((as const {array}) #x00) #x1 #x20) #x1 #x30)");
    let model = format!("((define-fun a () {array} {body}))");
    let script = format!("(define-sort A () {array})(declare-const a A)(assert (= (select a #x1) #x30))(assert (= (select a #x2) #x00))(assert (= (select (ite false a (store a #x2 #x40)) #x2) #x40))(assert (= (select (ite true a (store a #x2 #x40)) #x2) #x00))");
    assert!(check(&script, &model));
    assert!(!check(&script, &model.replace("#x30", "#x31")));
    let value = Value::decoded(Sort::Array(4, 8), &body, &control()).unwrap();
    let roundtrip = Value::decoded(Sort::Array(4, 8), &value.text(), &control()).unwrap();
    assert!(equal(&value, &roundtrip, false));
    assert!(Value::decoded(Sort::Array(8, 4), &body, &control()).is_err());
    for term in [
        "(select a #b0)",
        "(select a #x0 #x0)",
        "(store a #x0 #x0)",
        "(store a #x0 #x00 #x00)",
        "((as const (Array (_ BitVec 4) (_ BitVec 8))) #x0)",
    ] {
        let bad = format!("(declare-const a {array})(assert (= {term} {term}))");
        assert!(!check(&bad, &model), "{term}");
    }
    for sort in [
        "(Array Bool (_ BitVec 8))",
        "(Array (_ BitVec 4) Float32)",
        "(Array (_ BitVec 4) (Array (_ BitVec 4) (_ BitVec 8)))",
    ] {
        assert!(!check(&format!("(declare-const a {sort})"), &model));
    }
}

#[test]
fn fp_unary_exact_known_results_and_rejected_rounding_modes() {
    let f = Format::new(3, 4).unwrap();
    for rm in 0..5 {
        let sqrt = Float {
            format: f,
            bits: 32,
        }
        .sqrt(rm)
        .unwrap();
        assert_eq!(sqrt.bits, if rm == 2 { 28 } else { 27 });
        assert_eq!(
            Float {
                format: f,
                bits: 33
            }
            .sqrt(rm)
            .unwrap()
            .bits,
            28
        );
        for bits in [0, 64, 56, 120, 57, 121, 88] {
            let a = Float { format: f, bits };
            let got = a.sqrt(rm).unwrap();
            if a.nan() || (a.sign() && !a.zero()) {
                assert!(got.nan());
            } else {
                assert_eq!(got.bits, bits);
            }
            assert_eq!(a.round_integral(rm).unwrap().bits, bits, "{bits} {rm}");
        }
        let tiny = Float {
            format: Format::new(2, 4).unwrap(),
            bits: 1,
        };
        assert_eq!(tiny.sqrt(rm).unwrap().bits, if rm <= 2 { 3 } else { 2 });
    }
    for rm in [5, 255] {
        for bits in [0, 32, 56, 57] {
            let a = Float { format: f, bits };
            assert!(a.sqrt(rm).is_err());
            assert!(a.round_integral(rm).is_err());
        }
    }
    for (bits, positive, negative) in [
        (16, [0, 24, 24, 0, 0], [64, 88, 64, 88, 64]),
        (28, [32, 32, 32, 24, 24], [96, 96, 88, 96, 88]),
        (34, [32, 36, 36, 32, 32], [96, 100, 96, 100, 96]),
    ] {
        for rm in 0..5 {
            assert_eq!(
                Float { format: f, bits }.round_integral(rm).unwrap().bits,
                positive[rm as usize]
            );
            assert_eq!(
                Float {
                    format: f,
                    bits: bits | 64
                }
                .round_integral(rm)
                .unwrap()
                .bits,
                negative[rm as usize]
            );
        }
    }
}

#[test]
fn fp_judge_unary_checks_wrong_models_specials_ties_and_recovery() {
    for mode in ["RNE", "RNA", "RTP", "RTN", "RTZ"] {
        for (term, expected) in [
            (format!("(fp.sqrt {mode} (_ -zero 3 4))"), "(_ -zero 3 4)"),
            (format!("(fp.sqrt {mode} (_ +zero 3 4))"), "(_ +zero 3 4)"),
            (format!("(fp.sqrt {mode} (_ +oo 3 4))"), "(_ +oo 3 4)"),
            (format!("(fp.sqrt {mode} (_ -oo 3 4))"), "(_ NaN 3 4)"),
            (
                format!("(fp.sqrt {mode} (fp #b1 #b011 #b000))"),
                "(_ NaN 3 4)",
            ),
            (format!("(fp.sqrt {mode} (_ NaN 3 4))"), "(_ NaN 3 4)"),
            (
                format!("(fp.roundToIntegral {mode} (_ NaN 3 4))"),
                "(_ NaN 3 4)",
            ),
            (
                format!("(fp.roundToIntegral {mode} (_ -oo 3 4))"),
                "(_ -oo 3 4)",
            ),
        ] {
            let script = format!("(declare-const x (_ FloatingPoint 3 4))(assert (= x {term}))");
            let good = format!("((define-fun x () (_ FloatingPoint 3 4) {expected}))");
            let wrong = format!(
                "((define-fun x () (_ FloatingPoint 3 4) {}))",
                if expected == "(_ +zero 3 4)" {
                    "(_ -zero 3 4)"
                } else {
                    "(_ +zero 3 4)"
                }
            );
            assert!(check(&script, &good), "{script}");
            assert!(!check(&script, &wrong), "{script}");
            assert!(check(&script, &good));
        }
    }
    for (name, input, mode, good, bad) in [
        ("fp.sqrt", "#x40000000", "RTP", "#x3fb504f4", "#x3fb504f3"),
        ("fp.sqrt", "#x40000000", "RTZ", "#x3fb504f3", "#x3fb504f4"),
        (
            "fp.roundToIntegral",
            "#x40200000",
            "RNE",
            "#x40000000",
            "#x40400000",
        ),
        (
            "fp.roundToIntegral",
            "#x40200000",
            "RNA",
            "#x40400000",
            "#x40000000",
        ),
        (
            "fp.roundToIntegral",
            "#xbf000000",
            "RNE",
            "#x80000000",
            "#x00000000",
        ),
    ] {
        let script = format!(
            "(declare-const x Float32)(assert (= x ({name} {mode} ((_ to_fp 8 24) {input}))))"
        );
        let model = |bits| format!("((define-fun x () Float32 ((_ to_fp 8 24) {bits})))");
        assert!(check(&script, &model(good)), "{script}");
        assert!(!check(&script, &model(bad)), "{script}");
    }
    for expr in [
        "(fp.sqrt RNE)",
        "(fp.sqrt #b000 (_ +zero 3 4))",
        "(fp.roundToIntegral RNE #b000)",
        "(fp.unknown RNE (_ +zero 3 4))",
    ] {
        assert!(!check(&format!("(assert (fp.isZero {expr}))"), "()"));
    }
}

fn control() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

fn check(script: &str, model: &str) -> bool {
    let commands = parse(script).unwrap();
    judge(&commands.iter().collect::<Vec<_>>(), model, &control()).is_ok()
}

#[test]
fn fp_judge_rejects_wrong_rounding_and_recovers() {
    let script = "(declare-const x (_ FloatingPoint 3 3)) (assert (= x (fp.add RNE (fp #b0 #b011 #b00) (fp #b0 #b000 #b10))))";
    let correct = "((define-fun x () (_ FloatingPoint 3 3) (fp #b0 #b011 #b00)))";
    let wrong = "((define-fun x () (_ FloatingPoint 3 3) (fp #b0 #b011 #b01)))";
    assert!(check(script, correct));
    assert!(!check(script, wrong));
    assert!(check(script, correct));
    let away = script.replace("RNE", "RNA");
    assert!(!check(&away, correct));
    assert!(check(&away, wrong));
}

#[test]
fn fp_judge_special_values_nan_equality_and_signed_zero() {
    assert!(check("(assert (= (_ NaN 3 3) (fp #b1 #b111 #b10)))", "()"));
    assert!(!check("(assert (fp.eq (_ NaN 3 3) (_ NaN 3 3)))", "()"));
    assert!(!check("(assert (= (_ -zero 3 3) (_ +zero 3 3)))", "()"));
    assert!(check("(assert (fp.eq (_ -zero 3 3) (_ +zero 3 3)))", "()"));
    assert!(check(
        "(assert (fp.isNaN (fp.mul RNE (_ +zero 3 3) (_ +oo 3 3))))",
        "()"
    ));
    assert!(!check(
        "(assert (fp.isInfinite (fp.mul RNE (_ +zero 3 3) (_ +oo 3 3))))",
        "()"
    ));
    assert!(!check("(assert (fp.isPositive (_ NaN 3 3)))", "()"));
    assert!(!check("(assert (fp.lt (_ NaN 3 3) (_ +oo 3 3)))", "()"));
    assert!(check("(assert (fp.isNegative (_ -zero 3 3)))", "()"));
}

#[test]
fn fp_judge_subnormal_underflow_overflow_and_conversion() {
    assert!(check(
        "(assert (= (fp.add RNE (fp #b0 #b000 #b01) (fp #b0 #b000 #b01)) (fp #b0 #b000 #b10)))",
        "()"
    ));
    assert!(!check(
        "(assert (fp.isZero (fp.add RNE (fp #b0 #b000 #b01) (fp #b0 #b000 #b01))))",
        "()"
    ));
    assert!(check(
        "(assert (= (fp.div RNE (fp #b0 #b000 #b01) (fp #b0 #b100 #b00)) (_ +zero 3 3)))",
        "()"
    ));
    assert!(check(
        "(assert (= (fp.div RTP (fp #b0 #b000 #b01) (fp #b0 #b100 #b00)) (fp #b0 #b000 #b01)))",
        "()"
    ));
    assert!(check(
        "(assert (fp.isInfinite (fp.mul RNE (fp #b0 #b110 #b11) (fp #b0 #b100 #b00))))",
        "()"
    ));
    assert!(check(
        "(assert (= (fp.mul RTZ (fp #b0 #b110 #b11) (fp #b0 #b100 #b00)) (fp #b0 #b110 #b11)))",
        "()"
    ));
    assert!(check(
        "(assert (= ((_ to_fp 3 3) RNE #xff) (fp #b1 #b011 #b00)))",
        "()"
    ));
    assert!(!check(
        "(assert (= ((_ to_fp_unsigned 3 3) RNE #xff) (fp #b1 #b011 #b00)))",
        "()"
    ));
}

#[test]
fn fp_judge_original_bindings_printed_models_and_refusals() {
    let model = "((define-fun |x| () (_ FloatingPoint 3 3) (fp #b0 #b011 #b00))(define-fun |r| () RoundingMode RNE))";
    let script = "(define-sort F () (_ FloatingPoint 3 3))(declare-const x F)(declare-const r RoundingMode)(define-fun twice ((a F)) F (fp.add r a a))(assert (let ((x (_ +zero 3 3)) (y x)) (and (fp.isZero x) (= y (fp #b0 #b011 #b00)))))(assert (= (twice x) (fp #b0 #b100 #b00)))";
    assert!(check(script, model));
    assert!(!check(script, "()"));
    assert!(!check(
        script,
        &model
            .replace("RNE", "RTZ")
            .replace("#b011 #b00", "#b011 #b01")
    ));
    assert!(!check(
        "(assert (fp.isZero (fp.sqrt #b000 (_ +zero 3 3))))",
        "()"
    ));
    assert!(!check(
        "(assert (= (fp.min (_ +zero 3 3) (_ -zero 3 3)) (_ -zero 3 3)))",
        "()"
    ));
    assert!(!check("(assert (forall ((x Bool)) x))", "()"));
    assert!(!check("", model));
    assert!(Value::decoded(Sort::Rounding, "(_ bv5 3)", &control()).is_err());
    assert!(Value::decoded(
        Sort::Float(Format::new(3, 3).unwrap()),
        "(_ bv0 8)",
        &control()
    )
    .is_err());
}

#[test]
fn fp_exact_rounding_matches_known_halfway_and_format_boundaries() {
    let f = Format::new(3, 3).unwrap();
    for (mode, expected) in [(0, 12), (1, 13), (2, 13), (3, 12), (4, 12)] {
        let got = Float::round(f, mode, Rational::from((9, 8)), false).unwrap();
        assert_eq!(got.bits, expected);
    }
    for bits in 0..64u128 {
        let a = Float { format: f, bits };
        if !a.nan() && !a.inf() {
            assert_eq!(
                Float::round(f, 0, a.rational(), a.sign()).unwrap().bits,
                bits
            );
        }
    }
}

#[test]
fn fp_evaluator_refuses_invalid_value_widths_before_arithmetic() {
    for expr in [
        "(_ bv0 0)",
        "(_ bv0 4294967295)",
        "((_ rotate_left 1) (_ bv0 0))",
        "((_ to_fp 8 24) RNE (_ bv0 0))",
        "((_ zero_extend 4294967295) #b0)",
        "((_ sign_extend 4294967295) #b0)",
        "((_ repeat 4294967295) #b0)",
        "(concat (_ bv0 128) #b0)",
    ] {
        let form = parse(expr).unwrap();
        assert!(
            Environment::default()
                .eval(&form[0], &HashMap::new(), &control())
                .is_err(),
            "{expr}"
        );
    }
}

#[test]
fn fp_judge_requires_original_token_kinds() {
    for script in [
        r#"(assert "true")"#,
        "(assert (= |#b1| #b1))",
        r##"(assert (= "#b1" #b1))"##,
        r#"(assert ("fp.eq" (_ +zero 8 24) (_ +zero 8 24)))"#,
        "(assert (= (|_| +zero 8 24) (_ +zero 8 24)))",
    ] {
        assert!(!check(script, "()"), "{script}");
    }
    for index in [r#""8""#, "|8|"] {
        assert!(!check(
            &format!("(declare-const x (_ FloatingPoint {index} 24))(assert (fp.isZero x))"),
            "((define-fun x () Float32 (_ +zero 8 24)))"
        ));
    }
    assert!(check("(declare-const |#b1| Bool)(define-fun |let| ((p Bool)) Bool p)(assert (|let| |#b1|))(assert (= (concat #b1 #b0) #b10))", "((define-fun |#b1| () Bool true))"));
    assert!(!check(
        "(declare-const x Bool)(assert x)",
        r#"((define-fun "x" () Bool true))"#
    ));
}
