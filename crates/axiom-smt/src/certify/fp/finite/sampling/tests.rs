use super::*;
use crate::query::{CancellationToken, CheckLimits};

fn answer(source: &str) -> Result<Option<Outcome>, String> {
    let commands = parse(source).unwrap();
    let control = CheckControl::new(&CheckLimits::default());
    check(&commands.iter().collect::<Vec<_>>(), &control)
}

fn pine_commands() -> Vec<SExpr> {
    parse(PINE)
        .unwrap()
        .into_iter()
        .filter(|command| {
            items(command)
                .ok()
                .and_then(|xs| xs.first())
                .and_then(atom)
                .is_some_and(|name| matches!(name, "declare-fun" | "assert"))
        })
        .collect()
}

#[test]
fn finite_fp_sampling_derives_a_checked_pine_recurrence_counterexample() {
    let commands = pine_commands();
    let refs = commands.iter().collect::<Vec<_>>();
    let control = CheckControl::new(&CheckLimits::default());
    let Some(Outcome::Sat(printed, _)) = super::super::check(&refs, &control).unwrap() else {
        panic!("missing checked recurrence witness")
    };
    let env = crate::certify::fp::judge(&refs, &printed, &control).unwrap();
    assert_eq!(env.values.len(), 4);
}

#[test]
fn finite_fp_sampling_preserves_function_globals_and_simultaneous_lets() {
    for source in [
        "(declare-const x Float32)(declare-const y Float32)(define-fun f ((a Float32)) Float32 (fp.add RNE x a))(assert (fp.geq x ((_ to_fp 8 24) RNE 1)))(assert (fp.leq x ((_ to_fp 8 24) RNE 2)))(assert (fp.eq y (f ((_ to_fp 8 24) RNE 0.5))))(assert (fp.eq y ((_ to_fp 8 24) RNE 1.5)))",
        "(declare-const x Float32)(declare-const y Float32)(assert (fp.geq x ((_ to_fp 8 24) RNE 1)))(assert (fp.leq x ((_ to_fp 8 24) RNE 2)))(assert (let ((x (_ +zero 8 24)) (a x)) (fp.eq y (fp.add RNE a ((_ to_fp 8 24) RNE 0.5)))))(assert (fp.eq y ((_ to_fp 8 24) RNE 1.5)))",
    ] {
        let result = answer(source);
        let reason = result.as_ref().err().map(String::as_str).unwrap_or("no model");
        assert!(matches!(&result, Ok(Some(Outcome::Sat(_, _)))), "{source}: {reason}");
    }
}

#[test]
fn finite_fp_sampling_refuses_false_candidates_cycles_and_bad_equations() {
    for source in [
        "(declare-const x Float32)(assert (fp.gt x (_ +zero 8 24)))(assert (fp.lt x (_ +zero 8 24)))",
        "(declare-const x Float32)(declare-const y Float32)(assert (fp.eq x (fp.add RNE y ((_ to_fp 8 24) RNE 1))))(assert (fp.eq y (fp.add RNE x ((_ to_fp 8 24) RNE 1))))",
        "(declare-const x Float32)(assert (fp.eq x #b0))",
        "(declare-const x Float32)(assert (fp.eq x x))(assert (fp.isNaN x))",
        "(declare-const x Float32)(declare-const b (_ BitVec 32))(assert (fp.eq x ((_ to_fp 8 24) b)))",
        "(declare-const x Float32)(declare-const y Float32)(declare-const z Float32)(assert (fp.geq (fp.add RNE x y) z))",
    ] {
        assert!(answer(source).ok().flatten().is_none(), "{source}");
    }
}

#[test]
fn finite_fp_sampling_cannot_publish_a_stopped_candidate() {
    let commands = pine_commands();
    let refs = commands.iter().collect::<Vec<_>>();
    let cancellation = CancellationToken::new();
    cancellation.cancel();
    let control = CheckControl::new(&CheckLimits {
        timeout: None,
        cancellation: Some(cancellation),
    });
    assert!(check(&refs, &control).is_err());
    let control = CheckControl::new(&CheckLimits::default()).within_work(2);
    assert!(check(&refs, &control).is_err());
}

const PINE: &str = r#"(set-option :print-success false)
(set-logic FP)
(declare-fun x26 () (_ FloatingPoint 8 24))
(declare-fun x31 () (_ FloatingPoint 8 24))
(declare-fun x27 () (_ FloatingPoint 8 24))
(declare-fun x8 () (_ FloatingPoint 8 24))
(assert (let ((x7 (fp.mul roundNearestTiesToEven x31 (fp.mul roundNearestTiesToEven (fp #b0 #x7b #b00011110101110000101000) x31)))) (let ((x29 (fp.add roundNearestTiesToEven x7 (fp.mul roundNearestTiesToEven x27 (fp #b1 #x7f #b00000000000000000000000))))) (let ((x1 (fp.mul roundNearestTiesToEven (fp.mul roundNearestTiesToEven x27 (fp #b1 #x7b #b11101011100001010001111)) x31))) (let ((x28 (fp.mul roundNearestTiesToEven x27 (fp.mul roundNearestTiesToEven (fp #b0 #x7e #b10111000010100011110101) x27)))) (let ((x14 (fp.add roundNearestTiesToEven (fp.add roundNearestTiesToEven x1 x29) x28))) (let ((x25 (fp.add roundNearestTiesToEven x14 (fp.mul roundNearestTiesToEven x31 (fp #b0 #x7d #b00000000000000000000000))))) (let ((x17 (fp.leq x25 (fp #b0 #x7f #b01110101110000101000111)))) (let ((x22 (fp.leq x31 (fp #b0 #x80 #b10000000000000000000000)))) (let ((x15 (fp.geq x31 (fp #b1 #x81 #b10010011001100110011001)))) (let ((x30 (fp.geq (fp #b0 #x80 #b00000000000000000000000) x27))) (let ((x4 (fp.geq x27 (fp #b1 #x7e #b01100110011001100110011)))) (let ((x6 (fp.mul roundNearestTiesToEven (fp #b0 #x82 #b00111001111010111000010) x8))) (let ((x13 (fp.sub roundNearestTiesToEven (fp.mul roundNearestTiesToEven (fp.neg (fp #b0 #x7e #b00000000000000000000000)) x26) x6))) (let ((x2 (fp.add roundNearestTiesToEven (fp.mul roundNearestTiesToEven (fp #b0 #x78 #b01000111101011100001010) x13) x26))) (let ((x11 (fp.add roundNearestTiesToEven (fp.mul roundNearestTiesToEven x26 (fp #b0 #x78 #b01000111101011100001010)) x8))) (let ((x3 (fp.eq x11 x27))) (let ((x5 (fp.mul roundNearestTiesToEven (fp.mul roundNearestTiesToEven x26 (fp #b0 #x7b #b00011110101110000101000)) x26))) (let ((x21 (fp.add roundNearestTiesToEven (fp.mul roundNearestTiesToEven x8 (fp #b1 #x7f #b00000000000000000000000)) x5))) (let ((x10 (fp.mul roundNearestTiesToEven x26 (fp.mul roundNearestTiesToEven x8 (fp #b1 #x7b #b11101011100001010001111))))) (let ((x24 (fp.mul roundNearestTiesToEven x8 (fp.mul roundNearestTiesToEven x8 (fp #b0 #x7e #b10111000010100011110101))))) (let ((x9 (fp.add roundNearestTiesToEven x24 (fp.add roundNearestTiesToEven x21 x10)))) (let ((x19 (fp.add roundNearestTiesToEven (fp.mul roundNearestTiesToEven x26 (fp #b0 #x7d #b00000000000000000000000)) x9))) (let ((x12 (fp.leq x19 (fp #b0 #x7f #b01110101110000101000111)))) (let ((x18 (fp.leq x26 (fp #b0 #x80 #b10000000000000000000000)))) (let ((x23 (fp.leq (fp #b1 #x81 #b10010011001100110011001) x26))) (let ((x20 (fp.leq x8 (fp #b0 #x80 #b00000000000000000000000)))) (let ((x16 (fp.geq x8 (fp #b1 #x7e #b01100110011001100110011)))) (and (not (and x17 (and x30 x4 x15 x22))) (and x3 (fp.eq x31 x2)) (and (and x20 x16 x18 x23) x12))))))))))))))))))))))))))))))
(check-sat)
(exit)
"#;
