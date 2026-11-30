use super::*;
use crate::certify::UnsatEvidenceLevel;
use crate::query::{CancellationToken, CheckLimits};
use crate::term::floating_point::Format;

fn check(source: &str, exact: bool) -> bool {
    let commands = parse(source).unwrap();
    let control = CheckControl::new(&CheckLimits {
        timeout: Some(std::time::Duration::from_secs(10)),
        cancellation: None,
    });
    refute(&commands.iter().collect::<Vec<_>>(), &control, exact).unwrap_or(false)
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
fn quantified_refutation_refuses_unsupported_nesting_and_shadowing() {
    for source in [
        "(assert (exists ((x Bool)) (forall ((y Bool)) (= x y))))",
        "(define-fun f () Bool (exists ((x Bool)) x))(assert (not f))",
        "(define-fun |=>| ((a Bool) (b Bool)) Bool false)(assert (exists ((x Float32)) (fp.isNaN x)))",
        "(define-fun |not| ((a Bool)) Bool a)(assert (exists ((x Float32)) (fp.isNaN x)))",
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
