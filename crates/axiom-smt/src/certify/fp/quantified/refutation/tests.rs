use super::*;
use crate::certify::UnsatEvidenceLevel;
use crate::query::{CancellationToken, CheckLimits};
use crate::term::floating_point::{Format, ROUNDING_NAMES};

fn check(source: &str, exact: bool) -> bool {
    let commands = parse(source).unwrap();
    let control = CheckControl::new(&CheckLimits {
        timeout: Some(std::time::Duration::from_secs(10)),
        cancellation: None,
    });
    refute(&commands.iter().collect::<Vec<_>>(), &control, exact).unwrap_or(false)
}

#[test]
fn word_blocks_share_ground_instances_without_identifying_witnesses() {
    let guards = "(assert (exists ((a (_ BitVec 32))) (= (bvadd a #x00000001) #x41400001)))
        (assert (not (forall ((a (_ BitVec 32))) (distinct a #x41700000))))";
    let body = "(let ((u ((_ to_fp 8 24) b)) (v ((_ to_fp 8 24) a)))
        (and (= u ((_ to_fp 8 24) #x41400000)) (= v ((_ to_fp 8 24) #x41700000))))";
    for quantifier in ["exists", "forall"] {
        let binders = "((a (_ BitVec 32)) (b (_ BitVec 32)))";
        let exclusion = if quantifier == "exists" {
            format!("(assert (not (exists {binders} {body})))")
        } else {
            format!("(assert (forall {binders} (not {body})))")
        };
        for source in [
            format!("{guards}{exclusion}"),
            format!("{exclusion}{guards}"),
        ] {
            assert!(check(&source, true));
            assert!(!check(&source.replace("41400001", "41400002"), true));
        }
    }
}

#[test]
fn quantified_proxies_refute_both_polarities_with_checked_instances() {
    for source in [
        "(assert (exists ((x Float32)) (fp.isNegative (fp.abs x))))",
        "(assert (not (exists ((x Float32)) (fp.isNaN x))))",
        "(assert (forall ((x Float32)) (not (fp.isNaN x))))",
        "(assert (not (forall ((x Float32)) (= x x))))",
        "(declare-const y Float32)(assert (distinct (exists ((x Float32)) (fp.lt (fp.abs x) y)) (fp.gt y (_ +zero 8 24))))",
        "(define-sort F () (_ FloatingPoint 3 3))(assert (exists ((x F)) (not (= (fp.neg (fp.neg x)) x))))",
        "(declare-const |@fp-quant0| Float32)(assert (not (exists ((x Float32)) (= x |@fp-quant0|))))",
        "(declare-const a Float32)(assert (let ((x a)) (let ((a (_ NaN 8 24)) (b x)) (not (exists ((a Float32)) (= a b))))))",
        "(assert (not (exists ((x Bool) (y Bool)) (and x y))))(assert (fp.isZero (_ +zero 3 3)))",
        "(assert (exists ((x Bool)) (forall ((y Bool)) (= x y))))(assert (fp.isZero (_ +zero 3 3)))",
        "(assert (forall ((x Bool)) (forall ((y Bool)) (= x y))))(assert (fp.isZero (_ +zero 3 3)))",
        "(assert (not (forall ((x Bool)) (exists ((y Bool)) (= x y)))))(assert (fp.isZero (_ +zero 3 3)))",
    ] {
        assert!(check(source, false), "{source}");
    }
}

#[test]
fn quantified_proxies_do_not_refute_satisfiable_originals() {
    for source in [
        "(assert (exists ((x Float32)) (fp.isNaN x)))",
        "(assert (not (exists ((x Float32)) (fp.isNegative (fp.abs x)))))",
        "(assert (forall ((x Float32)) (= x x)))",
        "(assert (not (forall ((x Float32)) (fp.eq x x))))",
        "(declare-const y Float32)(assert (distinct (exists ((x Float32)) (fp.lt (fp.abs x) y)) (fp.geq y (_ +zero 8 24))))",
        "(declare-const x Float32)(assert (= x (_ +oo 8 24)))(assert (let ((x (_ -oo 8 24)) (y x)) (not (exists ((z Float32)) (fp.gt z y)))))",
        "(assert (forall ((x Bool)) (exists ((y Bool)) (= x y))))(assert (fp.isZero (_ +zero 3 3)))",
        "(assert (exists ((x Bool)) (exists ((y Bool)) (= x y))))(assert (fp.isZero (_ +zero 3 3)))",
        "(assert (not (exists ((x Bool)) (forall ((y Bool)) (= x y)))))(assert (fp.isZero (_ +zero 3 3)))",
    ] {
        assert!(!check(source, false), "{source}");
    }
}

#[test]
fn quantified_refutation_harvests_compound_witnesses_with_lexical_scope() {
    for source in [
        "(declare-const a Float32)(declare-const b Float32)(assert (not (exists ((x Float32)) (= x (fp.mul RNE a b)))))",
        "(declare-const a Float32)(define-fun f ((a Float32)) Float32 (fp.add RNE a a))(assert (let ((b (f a))) (not (exists ((x Float32)) (= x b)))))",
        "(declare-const a Float32)(define-fun f ((b Float32)) Float32 (fp.mul RNE a b))(assert (let ((a (_ +zero 8 24))) (not (exists ((x Float32)) (= x (f a))))))",
    ] {
        assert!(check(source, false), "{source}");
    }
    for source in [
        "(declare-const x Float32)(assert (not (exists ((x Float32)) (not (= (fp.mul RNE x x) (fp.mul RNE x x))))))",
        "(declare-const a Float32)(define-fun f ((a Float32)) Float32 (fp.add RNE a a))(assert (let ((a (_ -oo 8 24))) (not (exists ((x Float32)) (fp.lt (fp.abs x) (f a))))))",
        "(declare-const x Float32)(assert (let ((x (_ -oo 8 24)) (a x)) (not (exists ((x Float32)) (fp.lt (fp.abs x) (_ -oo 8 24))))))",
    ] {
        assert!(!check(source, false), "{source}");
    }
}

#[test]
fn quantified_refutation_harvests_literal_arguments_and_ieee_carriers() {
    for source in [
        "(declare-const a Float32)(assert (not (exists ((x Float32)) (= x (fp.add RNE a ((_ to_fp 8 24) #x3f800000))))))",
        "(declare-const a Float32)(assert (not (exists ((x Float32)) (= x (fp.add RNE a ((_ to_fp 8 24) RNE (+ 1.0 1.0)))))))",
        "(declare-const a Float32)(assert (not (exists ((x Float32)) (= x (fp.add RNE a (fp #b0 #b01111111 #b00000000000000000000000))))))",
        "(declare-const y Float32)(assert (= y ((_ to_fp 8 24) #x3fa12345)))(assert (not (exists ((b (_ BitVec 32))) (= ((_ to_fp 8 24) b) y))))",
    ] {
        assert!(check(source, false), "{source}");
    }
}

#[test]
fn harvested_argument_expansion_observes_work_and_cancellation() {
    let mut argument = "a".to_owned();
    for _ in 0..14 {
        argument = format!("(dup {argument})");
    }
    let source = format!("(declare-const a Float32)(define-fun dup ((x Float32)) Float32 (fp.add RNE x x))(assert (fp.eq {argument} a))");
    let commands = parse(&source).unwrap();
    let refs = commands.iter().collect::<Vec<_>>();
    let control = CheckControl::new(&CheckLimits::default()).within_work(8192);
    assert!(terms::collect(&refs, &control).is_err());
    assert!(control.work_stopped());
    let cancellation = CancellationToken::new();
    cancellation.cancel();
    let control = CheckControl::new(&CheckLimits {
        timeout: None,
        cancellation: Some(cancellation),
    });
    assert!(terms::collect(&refs, &control).is_err());
}

#[test]
fn harvested_witness_refutation_rejects_trusted_evidence() {
    let source =
        "(declare-const a Float32)(assert (not (exists ((x Float32)) (= x (fp.mul RNE a a)))))";
    assert!(check(source, false));
    let commands = parse(source).unwrap();
    let refs = commands.iter().collect::<Vec<_>>();
    let control = CheckControl::new(&CheckLimits::default());
    let prepared = prepare_with_carriers(&refs, &control).unwrap().unwrap();
    finite::abstraction::force_evidence_for_test(UnsatEvidenceLevel::Trusted);
    assert!(!finite::abstraction::refute(&prepared.iter().collect::<Vec<_>>(), &control).unwrap());
}

#[test]
fn quantified_carrier_instances_preserve_nan_and_signed_zero_semantics() {
    for source in [
        "(declare-const y Float32)(assert (not (exists ((b (_ BitVec 32))) (= ((_ to_fp 8 24) b) y))))",
        "(declare-const y Float64)(assert (not (exists ((b (_ BitVec 64))) (= (fp ((_ extract 63 63) b) ((_ extract 62 52) b) ((_ extract 51 0) b)) y))))",
    ] {
        assert!(check(source, false), "{source}");
    }
    for source in [
        "(declare-const y Float32)(assert (= y (_ NaN 8 24)))(assert (not (exists ((b (_ BitVec 32))) (fp.eq ((_ to_fp 8 24) b) y))))",
        "(declare-const y Float32)(assert (= y (_ -zero 8 24)))(assert (not (exists ((b (_ BitVec 32))) (and (= ((_ to_fp 8 24) b) y) (= b #x00000000)))))",
    ] {
        assert!(!check(source, false), "{source}");
    }
}

#[test]
fn quantified_proxy_extension_covers_every_tiny_source_model() {
    let f = Format::new(3, 3).unwrap();
    let control = CheckControl::new(&CheckLimits::default());
    for (quantifier, existential) in [("exists", true), ("forall", false)] {
        for body in [
            "(fp.lt (fp.abs x) y)",
            "(= (fp.add RNE x y) (_ +zero 3 3))",
            "(fp.isNaN (fp.div RNA x y))",
            "(let ((y x) (x y)) (fp.eq x y))",
        ] {
            let source = format!(
                "(declare-const y (_ FloatingPoint 3 3))(declare-const b Bool)(assert (= b ({quantifier} ((x (_ FloatingPoint 3 3))) {body})))"
            );
            let commands = parse(&source).unwrap();
            let prepared = prepare(&commands.iter().collect::<Vec<_>>(), &control).unwrap();
            let body = parse(body).unwrap().remove(0);
            for y in 0..64 {
                let mut env = Environment::default();
                env.values.insert("y".into(), Value::Float(f, y));
                let mut values = Vec::new();
                for x in 0..64 {
                    let Value::Boolean(value) = env
                        .eval(
                            &body,
                            &HashMap::from([("x".into(), Value::Float(f, x))]),
                            &control,
                        )
                        .unwrap()
                    else {
                        panic!("Boolean quantifier body")
                    };
                    values.push(value);
                }
                let truth = if existential {
                    values.iter().any(|v| *v)
                } else {
                    values.iter().all(|v| *v)
                };
                let witness = values.iter().position(|v| *v == existential).unwrap_or(0);
                env.values.insert("b".into(), Value::Boolean(truth));
                env.values
                    .insert("@fp-quant0".into(), Value::Boolean(truth));
                env.values
                    .insert("@fp-quant1".into(), Value::Float(f, witness as u128));
                for command in &prepared {
                    let xs = items(command).unwrap();
                    if xs.first().and_then(atom) == Some("assert") {
                        assert_eq!(
                            env.eval(&xs[1], &HashMap::new(), &control).unwrap(),
                            Value::Boolean(true),
                            "{source}, y={y}"
                        );
                    }
                }
            }
        }
    }
}

#[test]
#[cfg(feature = "certify")]
fn computed_arguments_keep_let_sharing_and_require_checked_refutations() {
    let query = parse(
        "(declare-fun f (Float32) Float32)
         (declare-const x Float32)
         (assert (let ((y (f (fp.abs x)))) (distinct y y)))",
    )
    .unwrap();
    let refs = query.iter().collect::<Vec<_>>();
    let control = CheckControl::new(&CheckLimits::default());
    assert!(refute_applications(&refs, &control).unwrap());
    assert!(!refute_applications(&refs, &control.within_work(1)).unwrap_or(false));
}

#[test]
#[cfg(feature = "certify")]
fn applications_keep_distinct_witnesses_and_function_symbols_separate() {
    let control = CheckControl::new(&CheckLimits::default());
    for source in [
        "(assert (exists ((x Float32)) (fp.isZero (f x))))
         (assert (exists ((x Float32)) (fp.isNaN (f x))))",
        "(assert (exists ((x Float32))
            (let ((outer (f x))) (exists ((x Float32)) (distinct (f x) outer)))))",
        "(assert (forall ((x Float32)) (= (f x) x)))
         (assert (exists ((x Float32)) (distinct (f x) (g x))))",
        "(assert (not (forall ((x Float32)) (fp.isZero (f x)))))
         (assert (exists ((x Float32)) (fp.isNaN (f x))))",
    ] {
        let commands = parse(&format!(
            "(declare-const |@fp-quant1| Float32)
             (declare-fun f (Float32) Float32)
             (declare-fun g (Float32) Float32) {source}"
        ))
        .unwrap();
        let refs = commands.iter().collect::<Vec<_>>();
        assert!(!refute_applications(&refs, &control).unwrap(), "{source}");
    }
}

#[test]
#[cfg(feature = "certify")]
fn witness_only_refutation_requires_checked_evidence_and_respects_scope() {
    let control = CheckControl::new(&CheckLimits::default());
    let query = parse("(assert (not (forall ((x Float32)) (= x x))))").unwrap();
    let refs = query.iter().collect::<Vec<_>>();
    assert!(refute_witnesses(&refs, &control).unwrap());
    finite::abstraction::force_evidence_for_test(UnsatEvidenceLevel::Trusted);
    assert!(!refute_witnesses(&refs, &control).unwrap_or(false));
    assert!(!refute_witnesses(&refs, &control.within_work(1)).unwrap_or(false));
    for source in [
        "(assert (exists ((x Float32)) (forall ((y Float32)) (= x x))))",
        "(assert (forall ((x Float32)) (exists ((y Float32)) (= x y))))",
        "(assert (not (forall ((x Float32))
            (let ((t (fp.abs x))) (forall ((x Float32)) (fp.eq t x))))))",
    ] {
        let query = parse(source).unwrap();
        assert!(!refute_witnesses(&query.iter().collect::<Vec<_>>(), &control).unwrap());
    }
}

#[test]
fn quantified_refutation_rejects_trusted_evidence_and_stopped_work() {
    let source = "(assert (not (exists ((x Float32)) (fp.isNaN x))))";
    for exact in [false, true] {
        assert!(check(source, exact));
        finite::abstraction::force_evidence_for_test(UnsatEvidenceLevel::Trusted);
        assert!(!check(source, exact));
    }
    let commands = parse(source).unwrap();
    let refs = commands.iter().collect::<Vec<_>>();
    let cancellation = CancellationToken::new();
    cancellation.cancel();
    let control = CheckControl::new(&CheckLimits {
        timeout: None,
        cancellation: Some(cancellation),
    });
    assert!(!refute(&refs, &control, false).unwrap_or(false));
    let control = CheckControl::new(&CheckLimits::default()).within_work(2);
    assert!(!refute(&refs, &control, false).unwrap_or(false));
}

#[test]
fn quantified_refutation_refuses_unsupported_definitions_and_shadowing() {
    for source in [
        "(define-fun f () Bool (exists ((x Bool)) x))(assert (not f))",
        "(define-fun |=>| ((a Bool) (b Bool)) Bool false)(assert (exists ((x Float32)) (fp.isNaN x)))",
        "(define-fun |not| ((a Bool)) Bool a)(assert (exists ((x Float32)) (fp.isNaN x)))",
        "(define-fun |=| ((a Float32) (b Float32)) Bool false)(declare-const y Float32)(assert (exists ((x Float32)) (fp.isNaN x)))",
        "(define-fun |fp| ((s (_ BitVec 1)) (e (_ BitVec 8)) (m (_ BitVec 23))) Float32 (_ +zero 8 24))(assert (exists ((x Float32)) (fp.isNaN x)))",
        "(declare-const |true| Bool)(assert (exists ((x Bool)) x))",
        "(define-fun |RNE| () RoundingMode RTZ)(assert (exists ((x RoundingMode)) (= x RNA)))",
        "(define-fun f ((a Bool)) Bool a)(assert (exists ((f Bool)) (f true)))",
        "(assert (exists () false))",
        "(assert (exists ((x Bool) (x Bool)) false))",
        "(assert (exists ((x Real)) (< x x)))",
    ] {
        let commands = parse(source).unwrap();
        let control = CheckControl::new(&CheckLimits::default());
        assert!(prepare(&commands.iter().collect::<Vec<_>>(), &control).is_err(), "{source}");
    }
}

fn check_reflected(source: &str) -> bool {
    let commands = parse(source).unwrap();
    let control = CheckControl::new(&CheckLimits {
        timeout: Some(std::time::Duration::from_secs(10)),
        cancellation: None,
    });
    refute_reflected(&commands.iter().collect::<Vec<_>>(), &control, true).unwrap_or(false)
}

#[test]
fn quantified_reflected_witnesses_cover_opposite_square_images() {
    let source = "(define-sort F () (_ FloatingPoint 3 3))(declare-const image F)(assert (exists ((a F)) (and (fp.gt a (_ +zero 3 3)) (fp.lt a (_ +oo 3 3)) (= image (fp.mul RNE a a)))))(assert (not (exists ((b F)) (and (fp.lt b (_ -zero 3 3)) (fp.gt b (_ -oo 3 3)) (= image (fp.mul RNE b b))))))";
    assert!(check_reflected(source));
    for source in [
        "(define-sort F () (_ FloatingPoint 3 3))(assert (or true (exists ((a F)) (fp.gt a (_ +oo 3 3)))))(assert (exists ((b F)) (fp.isNaN b)))",
        "(define-sort F () (_ FloatingPoint 3 3))(declare-const image F)(assert (exists ((a F)) (and (fp.gt a (_ +zero 3 3)) (fp.lt a (_ +oo 3 3)) (= image (fp.mul RNE a a)))))(assert (exists ((b F)) (and (fp.lt b (_ -zero 3 3)) (fp.gt b (_ -oo 3 3)) (distinct image (fp.mul RNE b b)))))",
    ] {
        assert!(!check_reflected(source), "satisfiable independent witnesses");
    }
}

#[test]
fn quantified_reflected_witnesses_cover_reversed_square_images() {
    // Same obligation as the forward case, but with the flat negated
    // existential block first: the positive existential witness must be
    // backfilled into the earlier block's instances rather than missing.
    let source = "(define-sort F () (_ FloatingPoint 3 3))(declare-const image F)(assert (not (exists ((b F)) (and (fp.lt b (_ -zero 3 3)) (fp.gt b (_ -oo 3 3)) (= image (fp.mul RNE b b))))))(assert (exists ((a F)) (and (fp.gt a (_ +zero 3 3)) (fp.lt a (_ +oo 3 3)) (= image (fp.mul RNE a a)))))";
    assert!(check_reflected(source));
}

#[test]
fn quantified_reflected_flat_forall_controls_before_later_exists() {
    // SAT controls for the flat forall registration path with a later Float
    // existential witness that could backfill the forall template.
    let positive = "(define-sort F () (_ FloatingPoint 3 3))(declare-const image F)(assert (forall ((x F)) true))(assert (exists ((a F)) (= image (fp.mul RNE a a))))";
    assert!(!check_reflected(positive), "flat forall true stays SAT");
    let negated = "(define-sort F () (_ FloatingPoint 3 3))(declare-const image F)(assert (not (forall ((x F)) false)))(assert (exists ((a F)) (= image (fp.mul RNE a a))))";
    assert!(!check_reflected(negated), "flat forall false stays SAT");
    let refute = "(define-sort F () (_ FloatingPoint 3 3))(declare-const image F)(assert (forall ((x F)) false))(assert (exists ((a F)) (= image (fp.mul RNE a a))))";
    assert!(check_reflected(refute), "flat forall false refutes");
}

#[test]
fn quantified_reflected_backfill_preserves_mixed_formats_and_captured_locals() {
    let control = CheckControl::new(&CheckLimits::default());
    for (other_exponent, other_precision) in [(2, 2), (3, 3)] {
        let first = "(assert (let ((x (_ NaN 2 2)) (target (_ +zero 2 2))) (exists ((x (_ FloatingPoint 2 2))) (= (fp.add RNE x target) target))))";
        let second = format!("(assert (exists ((x (_ FloatingPoint {other_exponent} {other_precision}))) (fp.isZero x)))");
        for reversed in [false, true] {
            let source = if reversed {
                format!("{second}{first}")
            } else {
                format!("{first}{second}")
            };
            let commands = parse(&source).unwrap();
            let mut env = Environment {
                quantified_models: true,
                ..Environment::default()
            };
            for command in &commands {
                let xs = items(command).unwrap();
                assert_eq!(
                    env.eval(&xs[1], &HashMap::new(), &control).unwrap(),
                    Value::Boolean(true),
                    "the original existential blocks have zero witnesses"
                );
            }
            let prepared = prepare_with_reflected(&commands.iter().collect::<Vec<_>>(), &control)
                .unwrap()
                .unwrap();
            for command in &prepared {
                let xs = items(command).unwrap();
                if xs.len() == 3 && atom(&xs[0]) == Some("declare-const") {
                    let value = match env.read_sort(&xs[2]).unwrap() {
                        Sort::Bool => Value::Boolean(true),
                        Sort::Float(f) => Value::Float(f, 0),
                        _ => panic!("unexpected witness sort"),
                    };
                    env.values.insert(symbol(&xs[1]).unwrap().into(), value);
                } else if xs.len() == 2 && atom(&xs[0]) == Some("assert") {
                    assert_eq!(
                        env.eval(&xs[1], &HashMap::new(), &control).unwrap(),
                        Value::Boolean(true),
                        "reversed={reversed} format=({other_exponent},{other_precision})"
                    );
                }
            }
        }
    }
}

#[test]
fn quantified_reflected_witnesses_extend_all_tiny_square_models() {
    let f = Format::new(2, 2).unwrap();
    let control = CheckControl::new(&CheckLimits::default());
    let bodies = [
        ("a", "(= image (fp.mul RNE a a))"),
        (
            "b",
            "(and (fp.isNegative b) (distinct image (fp.mul RNE b b)))",
        ),
    ];
    // Both assertion orders exercise the reflected flat backfill: the
    // reversed order forces the later positive witness to update the earlier
    // flat template, and must extend every tiny original model.
    for reversed in [false, true] {
        let mut ordered = bodies.to_vec();
        if reversed {
            ordered.swap(0, 1);
        }
        let source = format!("(declare-const image (_ FloatingPoint 2 2))(declare-const left Bool)(declare-const right Bool)(assert (= left (exists (({} (_ FloatingPoint 2 2))) {})))(assert (= right (exists (({} (_ FloatingPoint 2 2))) {})))", ordered[0].0, ordered[0].1, ordered[1].0, ordered[1].1);
        let commands = parse(&source).unwrap();
        let prepared = prepare_with_reflected(&commands.iter().collect::<Vec<_>>(), &control)
            .unwrap()
            .unwrap();
        let sort_env = Environment::default();
        for image in 0..16 {
            let mut env = Environment::default();
            env.values.insert("image".into(), Value::Float(f, image));
            let mut truths = Vec::new();
            let mut witnesses = Vec::new();
            for (variable, text) in &ordered {
                let body = parse(text).unwrap().remove(0);
                let values = (0..16)
                    .map(|bits| {
                        env.eval(
                            &body,
                            &HashMap::from([(variable.to_string(), Value::Float(f, bits))]),
                            &control,
                        )
                        .unwrap()
                    })
                    .collect::<Vec<_>>();
                let witness = values.iter().position(|v| *v == Value::Boolean(true));
                truths.push(witness.is_some());
                witnesses.push(Value::Float(f, witness.unwrap_or(0) as u128));
            }
            env.values.insert("left".into(), Value::Boolean(truths[0]));
            env.values.insert("right".into(), Value::Boolean(truths[1]));
            let mut proxies = truths.into_iter();
            let mut witnesses = witnesses.into_iter();
            for command in &prepared {
                let xs = items(command).unwrap();
                if xs.len() == 3 && atom(&xs[0]) == Some("declare-const") {
                    let name = symbol(&xs[1]).unwrap();
                    if name.starts_with("@fp-quant") {
                        let value = match sort_env.read_sort(&xs[2]).unwrap() {
                            Sort::Bool => Value::Boolean(proxies.next().unwrap()),
                            Sort::Float(_) => witnesses.next().unwrap(),
                            _ => panic!("unexpected witness sort"),
                        };
                        env.values.insert(name.into(), value);
                    }
                }
            }
            for command in &prepared {
                let xs = items(command).unwrap();
                if xs.len() == 2 && atom(&xs[0]) == Some("assert") {
                    assert_eq!(
                        env.eval(&xs[1], &HashMap::new(), &control).unwrap(),
                        Value::Boolean(true),
                        "reversed={reversed} source model image={image} must extend"
                    );
                }
            }
        }
    }
}

#[test]
fn quantified_reflected_instances_cover_finite_cancellation() {
    for (e, p, modes) in [
        (3, 5, &ROUNDING_NAMES[..]),
        (8, 24, &ROUNDING_NAMES[2..3]),
        (11, 53, &ROUNDING_NAMES[3..4]),
    ] {
        for mode in modes {
            let source = format!("(declare-const y (_ FloatingPoint {e} {p}))(assert (distinct (and (not (fp.isNaN y)) (not (fp.isInfinite y))) (exists ((x (_ FloatingPoint {e} {p}))) (fp.isZero (fp.add {mode} y x)))))");
            assert!(check_reflected(&source), "{source}");
        }
    }
}

#[test]
fn quantified_reflected_refutation_preserves_ieee_classifications() {
    for source in [
        "(declare-const y (_ FloatingPoint 3 5))(assert (exists ((x (_ FloatingPoint 3 5))) (fp.isNegative (fp.abs x))))",
        "(declare-const y (_ FloatingPoint 3 5))(assert (exists ((x (_ FloatingPoint 3 5))) (fp.isNegative (fp.abs (fp.rem x y)))))",
        "(declare-const y (_ FloatingPoint 3 5))(assert (not (exists ((x (_ FloatingPoint 3 5))) (fp.isNaN (fp.rem x y)))))",
    ] {
        assert!(check_reflected(source), "refuted: {source}");
    }
    for source in [
        "(declare-const y (_ FloatingPoint 3 5))(assert (exists ((x (_ FloatingPoint 3 5))) (fp.isNaN (fp.rem x y))))",
        "(declare-const y (_ FloatingPoint 3 5))(assert (exists ((x (_ FloatingPoint 3 5))) (= x y)))",
    ] {
        assert!(!check_reflected(source), "refused: {source}");
    }
}

#[test]
fn quantified_reflected_refutation_rejects_trusted_evidence_and_stopped_work() {
    let source = "(declare-const y (_ FloatingPoint 3 5))(assert (not (exists ((x (_ FloatingPoint 3 5))) (fp.isNaN x))))";
    let commands = parse(source).unwrap();
    let refs = commands.iter().collect::<Vec<_>>();
    let cancellation = CancellationToken::new();
    cancellation.cancel();
    let control = CheckControl::new(&CheckLimits {
        timeout: None,
        cancellation: Some(cancellation),
    });
    assert!(!refute_reflected(&refs, &control, true).unwrap_or(false));
    let control = CheckControl::new(&CheckLimits::default()).within_work(2);
    assert!(!refute_reflected(&refs, &control, true).unwrap_or(false));
    assert!(check_reflected(source));
    finite::abstraction::force_evidence_for_test(UnsatEvidenceLevel::Trusted);
    assert!(!check_reflected(source));
}

#[test]
fn quantified_reflected_instances_extend_every_tiny_model() {
    let f = Format::new(3, 3).unwrap();
    let control = CheckControl::new(&CheckLimits::default());
    for (quantifier, body_text) in [
        ("exists", "(fp.lt (fp.abs x) y)"),
        ("forall", "(or (fp.isNaN x) (fp.leq (fp.abs x) (fp.abs y)))"),
    ] {
        let source = format!("(declare-const y (_ FloatingPoint 3 3))(declare-const b Bool)(assert (= b ({quantifier} ((x (_ FloatingPoint 3 3))) {body_text})))");
        let commands = parse(&source).unwrap();
        let prepared = prepare_with_reflected(&commands.iter().collect::<Vec<_>>(), &control)
            .unwrap()
            .unwrap();
        let body = parse(body_text).unwrap().remove(0);
        let sort_env = Environment::default();
        for y in 0..64 {
            let mut env = Environment::default();
            env.values.insert("y".into(), Value::Float(f, y as u128));
            let mut values = Vec::new();
            for x in 0..64 {
                let Value::Boolean(value) = env
                    .eval(
                        &body,
                        &HashMap::from([("x".into(), Value::Float(f, x as u128))]),
                        &control,
                    )
                    .unwrap()
                else {
                    panic!("Boolean quantifier body");
                };
                values.push(value);
            }
            let truth = if quantifier == "exists" {
                values.iter().any(|v| *v)
            } else {
                values.iter().all(|v| *v)
            };
            let witness = values.iter().position(|v| *v == truth).unwrap_or(0);
            env.values.insert("b".into(), Value::Boolean(truth));
            for command in &prepared {
                let xs = items(command).unwrap();
                if xs.first().and_then(atom) == Some("declare-const") && xs.len() == 3 {
                    let name = symbol(&xs[1]).unwrap().to_string();
                    if name.starts_with("@fp-quant") {
                        let sort = sort_env.read_sort(&xs[2]).unwrap();
                        env.values.insert(
                            name,
                            match sort {
                                Sort::Bool => Value::Boolean(truth),
                                Sort::Float(f) => Value::Float(f, witness as u128),
                                _ => panic!("unexpected generated sort"),
                            },
                        );
                    }
                }
            }
            for command in &prepared {
                let xs = items(command).unwrap();
                if xs.first().and_then(atom) == Some("assert") {
                    assert_eq!(
                        env.eval(&xs[1], &HashMap::new(), &control).unwrap(),
                        Value::Boolean(true),
                        "{quantifier}: y={y}"
                    );
                }
            }
        }
    }
}
