use super::*;

fn check(source: &str) -> bool {
    let commands = parse(source).unwrap();
    let control = CheckControl::new(&CheckLimits::default());
    refute(&commands.iter().collect::<Vec<_>>(), &control).unwrap_or(false)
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
        "(declare-const x Float32)(declare-const y Float32)(assert (not (= (fp.add RNE x y) (fp.add RNE y x))))",
        "(declare-const x Float32)(assert (fp.isInfinite (fp.mul RNE x x)))",
    ] {assert!(!check(source),"{source}");}
}

#[test]
fn abstract_fp_arrays_and_definition_arguments_bind_the_original_terms() {
    assert!(check("(declare-const a (Array (_ BitVec 8) (_ BitVec 8)))(assert (= (select a #x00) #x80))(assert (not (fp.isNegative ((_ to_fp 5 3) (select a #x00)))))"));
    assert!(!check("(define-fun f ((x Float32)) Float32 (fp.add RNE x x))(assert (not (= (f (_ +zero 8 24)) (f (_ +oo 8 24)))))"));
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
