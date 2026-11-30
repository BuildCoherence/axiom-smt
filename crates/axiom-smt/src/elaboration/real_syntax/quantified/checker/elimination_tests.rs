use super::*;
use crate::query::CheckLimits;

fn integer(value: i32) -> String {
    if value < 0 {
        format!("(- {})", -value)
    } else {
        value.to_string()
    }
}

fn answer(logic: &str, body: &str) -> Option<ScriptAnswer> {
    let source = format!("(set-logic {logic}){body}");
    check(
        &source,
        logic,
        Rc::new(CheckControl::new(&CheckLimits::default())),
    )
    .map(|result| result.0)
}

#[test]
fn euclidean_quotients_and_remainders_have_both_divisor_signs() {
    for dividend in [-13, -5, -1, 0, 1, 5, 13] {
        for divisor in [-5, -2, 2, 5] {
            let remainder = i32::rem_euclid(dividend, i32::abs(divisor));
            let quotient = (dividend - remainder) / divisor;
            for (operation, value) in [("div", quotient), ("mod", remainder)] {
                let dividend = integer(dividend);
                let divisor = integer(divisor);
                let expected = integer(value);
                let wrong_value = integer(value + 1);
                let body = format!("(assert (forall ((x Int)) (=> (= x {dividend}) (= ({operation} x {divisor}) {expected}))))");
                assert_eq!(answer("QF_NIA", &body), Some(ScriptAnswer::Sat), "{body}");
                let wrong = format!("(assert (exists ((x Int)) (and (= x {dividend}) (= ({operation} x {divisor}) {wrong_value}))))");
                assert_eq!(
                    answer("QF_NIA", &wrong),
                    Some(ScriptAnswer::Unsat),
                    "{wrong}"
                );
            }
        }
    }
}

#[test]
fn bounded_integer_projection_keeps_rounding_and_large_moduli() {
    for body in [
        "(assert (forall ((x Int)) (and (>= (mod x 4294967296) 0) (< (mod x 4294967296) 4294967296))))",
        "(assert (forall ((x Int)) (= (+ (* (- 5) (div x (- 5))) (mod x (- 5))) x)))",
        "(assert (exists ((x Int)) (and (> (* 2 x) 3) (< (* 3 x) 7))))",
    ] { assert_eq!(answer("QF_NIA", body), Some(ScriptAnswer::Sat), "{body}"); }
    for body in [
        "(assert (exists ((x Int)) (and (> (* 2 x) 3) (< (* 3 x) 6))))",
        "(assert (exists ((x Int)) (= (mod x 299993) 299993)))",
        "(assert (forall ((x Int)) (= (mod x 5) 0)))",
    ] {
        assert_eq!(answer("QF_NIA", body), Some(ScriptAnswer::Unsat), "{body}");
    }
}

#[test]
fn real_projection_and_alternation_preserve_open_endpoints() {
    for body in [
        "(assert (forall ((x Real)) (exists ((y Real)) (and (> y x) (< y (+ x 1))))))",
        "(assert (exists ((x Real)) (and (> (* 2 x) 3) (< (* 3 x) 6))))",
        "(assert (forall ((x Real)) (exists ((y Real)) (forall ((z Real)) (or (< z x) (> y x))))))",
    ] {
        assert_eq!(answer("QF_LRA", body), Some(ScriptAnswer::Sat), "{body}");
    }
    for body in [
        "(assert (exists ((x Real)) (and (> (* 2 x) 3) (<= (* 2 x) 3))))",
        "(assert (exists ((y Real)) (forall ((x Real)) (> y x))))",
    ] {
        assert_eq!(answer("QF_LRA", body), Some(ScriptAnswer::Unsat), "{body}");
    }
}

#[test]
fn unsupported_terms_and_zero_divisors_cannot_authorize_elimination() {
    for body in [
        "(assert (forall ((x Int)) (= (div x 0) 0)))",
        "(assert (exists ((x Int)) (= (* x x) 2)))",
        "(assert (forall ((x Int)) (= (mod 5 x) 0)))",
    ] {
        assert_eq!(answer("QF_NIA", body), None, "{body}");
    }
}

#[test]
fn original_assertions_reject_a_planted_invalid_model() {
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    let source = "(set-logic QF_NIA)(declare-const c Int)(assert (= c 7))(assert (forall ((x Int)) (>= (+ x c) x)))";
    let parsed =
        pipe::read_integer(&mut source.as_bytes(), &control, RealSyntaxLogic::QfNia).unwrap();
    let originals = parsed
        .forms()
        .iter()
        .map(|form| {
            source::read(
                form,
                parsed.environment(),
                &|id| Ok(format!("v{id}")),
                &control,
            )
            .unwrap()
        })
        .collect::<Vec<_>>();
    let mut elimination = Elimination {
        control: &control,
        integer: true,
        divisions: true,
        fresh: 0,
        remaining: NODE_BUDGET,
        terms: BTreeMap::new(),
        quotients: HashMap::new(),
        auxiliary: Vec::new(),
        definitions: Vec::new(),
    };
    for (value, accepted) in [("7", true), ("8", false), ("(- 1)", false)] {
        let model = ScriptModel::from_constants(vec![("v0".into(), "Int", value.into())]);
        assert_eq!(
            check_model(&originals, &model, &mut elimination, Rc::clone(&control)),
            accepted
        );
    }
}

#[test]
fn elimination_preserves_let_aliases_and_literal_names() {
    assert_eq!(
        answer(
            "QF_NIA",
            "(declare-const |1| Int)(assert (= |1| 5))(assert (forall ((|1| Int)) (= |1| 1)))"
        ),
        Some(ScriptAnswer::Unsat)
    );
    assert_eq!(
        answer(
            "QF_LRA",
            "(assert (forall ((x Real)) (let ((z x)) (exists ((x Real)) (> x z)))))"
        ),
        Some(ScriptAnswer::Sat)
    );
}

#[test]
fn an_uncertified_ground_refutation_cannot_authorize_elimination() {
    ArithmeticScript::with_uncertified_refinement(|| {
        assert_eq!(
            answer(
                "QF_LRA",
                "(assert (exists ((x Real)) (and (> x 1) (< x 0))))"
            ),
            None
        );
    });
}

#[test]
fn a_local_work_stop_cannot_authorize_elimination() {
    let parent = CheckControl::new(&CheckLimits::default());
    let child = Rc::new(parent.within_work(1));
    assert!(check(
        "(set-logic QF_NIA)(assert (forall ((x Int)) (= (mod x 5) 0)))",
        "QF_NIA",
        child
    )
    .is_none());
    assert!(parent.poll().is_ok());
}
