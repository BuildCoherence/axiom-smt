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
