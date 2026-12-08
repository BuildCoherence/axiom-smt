use std::rc::Rc;

use super::*;
use crate::certify::real_eval::RealRational;
use crate::elaboration::real_syntax::script::{ArithmeticScript, ScriptAnswer};
use crate::reader::{FormReader, ReadOutcome};

thread_local! {
    static NEGATE_FIRST_INTEGER: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

struct DecodeFault(bool);

impl DecodeFault {
    fn new() -> Self {
        Self(NEGATE_FIRST_INTEGER.replace(true))
    }
}

impl Drop for DecodeFault {
    fn drop(&mut self) {
        NEGATE_FIRST_INTEGER.set(self.0);
    }
}

pub(super) fn fault_decode(values: &mut [RealEvalValue]) {
    if NEGATE_FIRST_INTEGER.get() {
        if let Some(RealEvalValue::Int(value)) = values
            .iter_mut()
            .find(|value| matches!(value, RealEvalValue::Int(_)))
        {
            *value = -value.clone();
        }
    }
}

/// Integer-unsatisfiable: a nonzero product of nonzero factors; at four bits `4 * 4` wraps to zero.
const WRAPPED_PRODUCT: &str = "(declare-const x Int)(declare-const y Int)\
    (assert (= (* x y) 0))(assert (distinct x 0))(assert (distinct y 0))";

/// Integer-unsatisfiable: a negative sum of positive terms; at four bits `7 + 7` wraps below zero.
const WRAPPED_SUM: &str = "(declare-const x Int)(declare-const y Int)\
    (assert (< (+ x y) 0))(assert (> x 0))(assert (> y 0))";

/// Satisfiable with factors of five bits each, `17` and `23`.
const FACTORS: &str = "(declare-const x Int)(declare-const y Int)\
    (assert (= (* x y) 391))(assert (> x 1))(assert (> y 1))";

/// Satisfiable with factors `3`, `17` and `23`; its degree-three product is outside the factor
/// cover, so only the width encodings propose its models.
const CUBIC_FACTORS: &str = "(declare-const x Int)(declare-const y Int)(declare-const z Int)\
    (assert (= (* x y z) 1173))(assert (> x 1))(assert (> y 1))(assert (> z 1))";

const WIDE_MODULO: &str = "(declare-const x Int)(declare-const y Int)\
    (assert (not (and (>= x 0) (<= x 0))))\
    (assert (and (let ((r (mod x 4294967296)))\
        (or (= (* 256 (mod x 16777216)) r) (= 0 r))) (= y (* 256 x))))";

fn control() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

fn query(body: &str) -> String {
    format!("(set-logic QF_NIA){body}(check-sat)")
}

fn originals(body: &str) -> Originals {
    read_originals(&query(body), RealSyntaxLogic::QfNia, &control()).unwrap()
}

fn integer(model: &RealModel, name: &str) -> rug::Integer {
    let symbol = model.symbols.iter().position(|s| s.name == name).unwrap();
    match &model.values[model.symbol_values[symbol].unwrap() as usize] {
        RealEvalValue::Int(value) => value.clone(),
        value => panic!("{name} is {value:?}"),
    }
}

fn at(body: &str, width: u32, cap: u32) -> Option<RealModel> {
    model_at(&originals(body), width, cap, None, &control())
}

fn found(body: &str) -> RealModel {
    search(&query(body), RealSyntaxLogic::QfNia, &control()).unwrap()
}

fn script(body: &str) -> ArithmeticScript {
    let mut script = ArithmeticScript::new("QF_NIA").unwrap();
    let mut reader = FormReader::new("script");
    reader.feed(body.as_bytes()).unwrap();
    reader.finish();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        script.command(form);
    }
    script
}

#[test]
fn products_are_computed_at_their_exact_width() {
    assert!(at(WRAPPED_PRODUCT, 4, 8).is_none());
    let model = at(FACTORS, 8, 16).expect("391 has factors of eight bits");
    assert_eq!(integer(&model, "x") * integer(&model, "y"), 391);
}

#[test]
fn operations_past_the_cap_assert_their_overflow_absent() {
    let wrapped_difference = "(declare-const x Int)(declare-const y Int)\
        (assert (< (- x y) 0))(assert (>= x 0))(assert (< y 0))";
    let wrapped_negation = "(declare-const x Int)(assert (< (- x) 0))(assert (< x 0))";
    for wrapped in [
        WRAPPED_PRODUCT,
        WRAPPED_SUM,
        wrapped_difference,
        wrapped_negation,
    ] {
        assert!(at(wrapped, 4, 4).is_none(), "{wrapped}");
    }
    let model = at(FACTORS, 8, 10).expect("17 * 23 is computed at ten bits without overflow");
    assert_eq!(integer(&model, "x") * integer(&model, "y"), 391);
}

#[test]
fn numerals_wider_than_the_cap_are_encoded_at_their_own_width() {
    let below = "(declare-const x Int)(assert (< x 1000))";
    assert!(integer(&at(below, 8, 8).unwrap(), "x") < 1000);
    assert!(integer(&at(below, 8, 16).unwrap(), "x") < 1000);
    let wide = "(declare-const x Int)(assert (= x 1000))";
    assert_eq!(integer(&found(wide), "x"), 1000);
}

#[test]
fn numerals_wider_than_sixty_four_bits_give_no_model() {
    let widest = "(declare-const x Int)(assert (< x 9223372036854775807))";
    assert!(integer(&at(widest, 4, 8).unwrap(), "x") < 8);
    let wider = "(declare-const x Int)(assert (< x 9223372036854775808))";
    assert!(at(wider, 4, 8).is_none());
}

#[test]
fn negative_numerals_are_encoded_in_twos_complement() {
    let mut negative = originals("(declare-const x Int)(assert (= x 5))");
    let numeral = negative
        .nodes
        .iter_mut()
        .find(|node| node.kind == K::IntNumeral)
        .unwrap();
    numeral.constant = Some(RealRational::from_parts((-5).into(), 1.into()));
    let model = model_at(&negative, 4, 8, None, &control()).unwrap();
    assert_eq!(integer(&model, "x"), -5);
}

#[test]
fn boolean_structure_comparison_chains_and_ite_are_encoded() {
    let body = "(declare-const x Int)(declare-const y Int)(declare-const z Int)\
        (declare-const p Bool)(declare-const q Bool)\
        (assert (< 1 x y z 9))(assert (distinct x y z 4))\
        (assert (= (* x y) (+ z 1)))(assert (= (+ x y) z 5))\
        (assert (= (ite p x y) 3))(assert (ite (> z 5) p (not p)))\
        (assert (xor p q true))(assert (=> q p (= z 3)))(assert (or (not q) (= x 9)))";
    let model = found(body);
    let value = |name| integer(&model, name);
    assert_eq!([value("x"), value("y"), value("z")], [2, 3, 5]);
}

#[test]
fn forms_outside_the_encoding_answer_nothing() {
    let body = "(declare-const x Int)(assert (= (abs x) 3))";
    assert!(search(&query(body), RealSyntaxLogic::QfNia, &control()).is_none());
}

#[test]
fn negative_and_boolean_values_are_decoded() {
    let body = "(declare-const x Int)(declare-const y Int)(declare-const b Bool)\
        (assert (= (* x y) (- 391)))(assert (< x (- 1)))(assert (> y 1))\
        (assert (= b (> (- x) y)))";
    let model = search(&query(body), RealSyntaxLogic::QfNia, &control()).unwrap();
    let (x, y) = (integer(&model, "x"), integer(&model, "y"));
    assert_eq!(x.clone() * &y, -391);
    let b = model.symbols.iter().position(|s| s.name == "b").unwrap();
    assert!(matches!(
        model.values[model.symbol_values[b].unwrap() as usize],
        RealEvalValue::Boolean(value) if value == (-x > y)
    ));
}

#[test]
fn candidate_readout_judges_values_from_an_inactive_branch() {
    let body = "(declare-const x Int)(declare-const b Bool)\
        (assert (ite true true (and b (= (* x x) 5))))";
    let originals = originals(body);
    let model = model_at(&originals, 4, 8, None, &control()).unwrap();
    let model = published(&originals, model, &control()).unwrap();
    assert!(integer(&model, "x") >= -8 && integer(&model, "x") < 8);
}

#[test]
fn models_the_originals_refuse_are_not_published() {
    let wrapped = originals(WRAPPED_PRODUCT);
    let model = |x: i64, y: i64| RealModel {
        symbols: wrapped.symbols.clone().into(),
        symbol_values: Box::new([Some(0), Some(1)]),
        values: Box::new([RealEvalValue::Int(x.into()), RealEvalValue::Int(y.into())]),
        interpretations: Box::new([None, None]),
        exceptional: Box::new([]),
    };
    assert!(published(&wrapped, model(4, 4), &control()).is_none());
    let factors = originals(FACTORS);
    let model = RealModel {
        symbols: factors.symbols.clone().into(),
        ..model(17, 23)
    };
    assert!(published(&factors, model, &control()).is_some());
}

#[test]
fn widths_after_an_exhausted_one_are_searched() {
    assert!(at(FACTORS, 4, 8).is_none());
    let model = search(&query(FACTORS), RealSyntaxLogic::QfNia, &control()).unwrap();
    assert_eq!(integer(&model, "x") * integer(&model, "y"), 391);
}

#[test]
fn integer_publication_refuses_a_faulty_decode_through_the_real_search() {
    {
        let _fault = DecodeFault::new();
        let model = at(FACTORS, 8, 16).unwrap();
        assert!(integer(&model, "x") < 0);
        assert_eq!(integer(&model, "x") * integer(&model, "y"), -391);
        assert!(published(&originals(FACTORS), model, &control()).is_none());
        assert!(search(&query(CUBIC_FACTORS), RealSyntaxLogic::QfNia, &control()).is_none());
        let (answer, model) = script(FACTORS).check_model(Rc::new(control()));
        assert_eq!(answer, ScriptAnswer::Sat);
        let model = model.unwrap();
        let values: Vec<rug::Integer> = model
            .constants()
            .map(|(_, sort, value)| {
                assert_eq!(sort, "Int");
                value.parse().unwrap()
            })
            .collect();
        assert_eq!(values.len(), 2);
        assert!(values.iter().all(|value| value > &rug::Integer::from(1)));
        assert_eq!(rug::Integer::from(&values[0] * &values[1]), 391);
    }
    let model = found(FACTORS);
    assert_eq!(integer(&model, "x") * integer(&model, "y"), 391);
    let model = found(CUBIC_FACTORS);
    assert_eq!(
        integer(&model, "x") * integer(&model, "y") * integer(&model, "z"),
        1173
    );
}

#[test]
fn numeral_probe_proposes_signed_values_beyond_the_narrow_widths() {
    for (numeral, value) in [("50000", 50000), ("(- 50000)", -50000)] {
        let body = format!(
            "(declare-const x Int)(assert (= x {numeral}))\
             (assert (= (* x x) 2500000000))"
        );
        let originals = originals(&body);
        assert!(model_at(&originals, 16, 32, None, &control()).is_none());
        let model = numeral_probe(&originals, NUMERAL_PROBE_TIME, &control()).unwrap();
        assert_eq!(integer(&model, "x"), value);
        assert!(published(&originals, model, &control()).is_some());
    }
}

#[test]
fn numeral_probe_grows_after_an_exhausted_bound() {
    for (numeral, multiplier) in [("2", 2), ("(- 2)", -2)] {
        let body = format!(
            "(declare-const x Int)(declare-const y Int)\
             (assert (= y {numeral}))(assert (= x (* 100000 y)))"
        );
        let originals = originals(&body);
        assert!(model_at(&originals, 18, 36, None, &control()).is_none());
        let model = numeral_probe(&originals, NUMERAL_PROBE_TIME, &control()).unwrap();
        assert_eq!(integer(&model, "x"), 100000 * multiplier);
        assert!(published(&originals, model, &control()).is_some());
    }
}

#[test]
fn numeral_probe_leaves_small_sources_to_the_ordinary_search() {
    let body = "(declare-const x Int)(assert (= (* x x) 4))";
    assert!(numeral_probe(&originals(body), NUMERAL_PROBE_TIME, &control()).is_none());
    let model = found(body);
    let value = integer(&model, "x");
    assert_eq!(value.clone() * value, 4);
}

#[test]
fn numeral_probe_respects_the_numeral_limit_without_refuting_integers() {
    let body = "(declare-const x Int)(assert (> x 9223372036854775807))";
    let parent = control();
    assert!(numeral_probe(&originals(body), NUMERAL_PROBE_TIME, &parent).is_none());
    assert!(parent.poll().is_ok());
    let wider = "(declare-const x Int)(assert (< x 9223372036854775808))";
    assert!(numeral_probe(&originals(wider), NUMERAL_PROBE_TIME, &parent).is_none());
}

#[test]
fn numeral_probe_deadline_leaves_the_parent_and_narrow_search_available() {
    let originals = originals(FACTORS);
    let parent = control();
    assert!(numeral_probe(&originals, Duration::ZERO, &parent).is_none());
    assert!(parent.poll().is_ok());
    let model = model_at_controlled(&originals, 8, 16, &parent).unwrap();
    assert_eq!(integer(&model, "x") * integer(&model, "y"), 391);
}

#[test]
fn the_search_takes_a_share_of_a_check_timeout() {
    let limits = CheckLimits {
        timeout: Some(Duration::from_secs(10)),
        ..CheckLimits::default()
    };
    let ending = CheckControl::with_test_clock(&limits, || {
        Duration::from_secs(10) - Duration::from_nanos(1)
    });
    assert!(search(&query(FACTORS), RealSyntaxLogic::QfNia, &ending).is_none());
    let starting = CheckControl::with_test_clock(&limits, || Duration::ZERO);
    assert!(search(&query(FACTORS), RealSyntaxLogic::QfNia, &starting).is_some());
}

#[test]
fn only_the_first_check_of_a_script_without_levels_searches() {
    let single = script(FACTORS);
    let (answer, model) = single.check_model(Rc::new(control()));
    assert_eq!(answer, ScriptAnswer::Sat);
    let model = model.unwrap();
    let value = |name| model.value(name).unwrap().parse::<i64>().unwrap();
    assert_eq!(value("x") * value("y"), 391);
    assert_ne!(single.check_model(Rc::new(control())).0, ScriptAnswer::Sat);
    let mut pushed = script(FACTORS);
    pushed.push(1);
    assert_ne!(pushed.check_model(Rc::new(control())).0, ScriptAnswer::Sat);
}

#[test]
fn numeral_sized_search_judges_models_beyond_the_narrow_widths() {
    let wide = "(declare-const y Int)(declare-const z Int)\
        (assert (> y 4294967296))(assert (= z (* 2 y)))";
    let model = search(&query(wide), RealSyntaxLogic::QfNia, &control()).unwrap();
    assert!(integer(&model, "y") > 4294967296_u64);
    assert_eq!(integer(&model, "z"), integer(&model, "y") * 2);
    assert!(published(&originals(wide), model, &control()).is_some());
    assert_eq!(script(wide).check(Rc::new(control())), ScriptAnswer::Sat);
}

#[test]
fn continuation_finds_and_judges_models_beyond_thirty_two_bits() {
    let model = continue_search(&query(WIDE_MODULO), RealSyntaxLogic::QfNia, &control())
        .expect("a nonzero multiple of 2^32, scaled by 256");
    let x = integer(&model, "x");
    let y = integer(&model, "y");
    assert!(!x.is_zero());
    assert_eq!(x.clone() % rug::Integer::from(4294967296_u64), 0);
    assert_eq!(y, x * 256);
    assert!(published(&originals(WIDE_MODULO), model, &control()).is_some());
    assert!(
        continue_search(&query("(assert false)"), RealSyntaxLogic::QfNia, &control()).is_none()
    );
}

#[test]
fn continuation_and_width_search_need_a_fresh_script_without_levels() {
    let mut repeated = script(WIDE_MODULO);
    assert_eq!(repeated.check(Rc::new(control())), ScriptAnswer::Sat);
    repeated.set_nonlinear_continuation(true);
    // Without the continuation, a repeated or scoped script answers only what its integer search finds.
    let without_continuation = |answer: &ScriptAnswer, model: &Option<_>| match answer {
        ScriptAnswer::Unknown(_) => model.is_none(),
        ScriptAnswer::Sat => model.is_some(),
        _ => false,
    };
    let (answer, model) = repeated.check_model(Rc::new(control()));
    assert!(without_continuation(&answer, &model), "{answer:?}");

    let mut single = script(WIDE_MODULO);
    single.set_nonlinear_continuation(true);
    let (answer, model) = single.check_model(Rc::new(control()));
    assert_eq!(answer, ScriptAnswer::Sat);
    assert!(model.is_some());

    for popped in [false, true] {
        let mut scoped = script(WIDE_MODULO);
        scoped.set_nonlinear_continuation(true);
        scoped.push(1);
        if popped {
            scoped.pop(1).unwrap();
        }
        let (answer, model) = scoped.check_model(Rc::new(control()));
        assert!(without_continuation(&answer, &model), "{answer:?}");
    }
}

#[test]
fn a_parent_cancellation_ends_the_continuation_inside_a_width() {
    let token = crate::query::CancellationToken::new();
    let control = CheckControl::new(&CheckLimits {
        cancellation: Some(token.clone()),
        ..CheckLimits::default()
    });
    let stopper = std::thread::spawn(move || {
        std::thread::sleep(Duration::from_millis(500));
        token.cancel();
    });
    let started = Instant::now();
    let model = continue_search(&pigeons(), RealSyntaxLogic::QfNia, &control);
    let elapsed = started.elapsed();
    stopper.join().unwrap();
    assert!(model.is_none());
    assert!(elapsed < Duration::from_secs(4), "{elapsed:?}");
}

/// Seventeen distinct integers: no model at four bits, which a search refutes only slowly, and one
/// at eight.
fn pigeons() -> String {
    let names: Vec<String> = (0..17).map(|index| format!("x{index}")).collect();
    let mut body: String = names
        .iter()
        .map(|name| format!("(declare-const {name} Int)"))
        .collect();
    body.push_str(&format!("(assert (distinct {}))", names.join(" ")));
    query(&body)
}

/// The search under `control` while `stop` runs after half a second, and its wall time.
fn stopped_search(control: &CheckControl, stop: impl FnOnce() + Send + 'static) -> Duration {
    let stopper = std::thread::spawn(move || {
        std::thread::sleep(Duration::from_millis(500));
        stop();
    });
    let started = Instant::now();
    let model = search(&pigeons(), RealSyntaxLogic::QfNia, control);
    let elapsed = started.elapsed();
    stopper.join().unwrap();
    assert!(model.is_none());
    elapsed
}

#[test]
fn a_parent_memory_stop_ends_the_search_inside_a_width() {
    use crate::__runtime::{AccountingScope, MemoryGovernor};
    use std::sync::atomic::{AtomicBool, Ordering};
    use std::sync::Arc;
    let pressure = Arc::new(AtomicBool::new(false));
    let reader = Arc::clone(&pressure);
    let governor = MemoryGovernor::with_pressure_reader(AccountingScope::ProcessOnly, move || {
        Ok(reader.load(Ordering::Relaxed))
    })
    .unwrap();
    let control = CheckControl::with_runtime(&CheckLimits::default(), Some(governor.resources()));
    let elapsed = stopped_search(&control, move || pressure.store(true, Ordering::Relaxed));
    assert!(elapsed < Duration::from_secs(4), "{elapsed:?}");
}

#[test]
fn a_parent_cancellation_ends_the_search_inside_a_width() {
    let token = crate::query::CancellationToken::new();
    let control = CheckControl::new(&CheckLimits {
        cancellation: Some(token.clone()),
        ..CheckLimits::default()
    });
    let elapsed = stopped_search(&control, move || token.cancel());
    assert!(elapsed < Duration::from_secs(4), "{elapsed:?}");
}

#[test]
fn euclidean_division_and_modulus_handle_every_sign() {
    for (a, d, q, r) in [
        (7, 3, 2, 1),
        (-7, 3, -3, 2),
        (7, -3, -2, 1),
        (-7, -3, 3, 2),
        (-8, -1, 8, 0),
    ] {
        let text = |n: i32| {
            if n < 0 {
                format!("(- {})", -n)
            } else {
                n.to_string()
            }
        };
        let (a, d, q, r) = (text(a), text(d), text(q), text(r));
        let body = format!(
            "(declare-const a Int)(declare-const d Int)\
            (assert (= a {a}))(assert (= d {d}))\
            (assert (= (div a d) {q}))(assert (= (mod a d) {r}))"
        );
        let model = at(&body, 4, 8).expect("an exact Euclidean witness");
        assert!(published(&originals(&body), model, &control()).is_some());
    }
}

#[test]
fn division_search_retains_unbounded_integer_witnesses() {
    for assertion in ["(= (div x 2) 35000)", "(= (mod x 2) 0)"] {
        let body = format!("(declare-const x Int)(assert (= x 70000))(assert {assertion})");
        let model = found(&body);
        assert_eq!(integer(&model, "x"), 70000);
        assert!(published(&originals(&body), model, &control()).is_some());
    }
}

#[test]
fn division_search_does_not_publish_a_refutation() {
    let body = "(declare-const x Int)(assert (> x 10))(assert (= (div x 2) 0))";
    let control = control();
    assert!(search(&query(body), RealSyntaxLogic::QfNia, &control).is_none());
    assert!(control.poll().is_ok());
}

#[test]
fn a_division_probe_timeout_leaves_the_width_search_available() {
    use std::cell::Cell;

    let calls = Rc::new(Cell::new(0));
    let clock = Rc::clone(&calls);
    let control = CheckControl::with_test_clock(&CheckLimits::default(), move || {
        let previous = clock.replace(clock.get() + 1);
        if previous == 0 {
            Duration::ZERO
        } else {
            DIVISION_PROBE_TIME
        }
    });
    let body = "(declare-const x Int)(assert (= x 3))(assert (= (div x 2) 1))";
    let model = search(&query(body), RealSyntaxLogic::QfNia, &control).unwrap();
    assert_eq!(integer(&model, "x"), 3);
    assert!(calls.get() >= 2);
    assert!(control.poll().is_ok());
}

#[test]
fn zero_divisor_candidates_retain_separate_total_interpretations() {
    let body = "(declare-const x Int)(declare-const y Int)\
        (assert (= x 3))(assert (= y 4))\
        (assert (= (div x 0) (- 5)))(assert (= (mod x 0) 2))\
        (assert (= (div y 0) 6))(assert (= (mod y 0) (- 1)))";
    let model = at(body, 4, 8).expect("independent div/mod exceptional values");
    assert_eq!(model.exceptional.len(), 2);
    assert!(published(&originals(body), model, &control()).is_some());
}

#[test]
fn zero_divisor_interpretations_respect_equal_numerators() {
    for operator in ["div", "mod"] {
        let body = format!(
            "(declare-const x Int)(declare-const y Int)\
            (assert (= x y))(assert (distinct ({operator} x 0) ({operator} y 0)))"
        );
        assert!(at(&body, 4, 8).is_none());
    }
}

#[test]
fn nested_divmod_and_inactive_zero_branches_are_judged() {
    let body = "(declare-const a Int)(declare-const d Int)\
        (assert (= a (- 7)))(assert (= d (- 3)))\
        (assert (= (div (mod a d) 2) 1))\
        (assert (= (ite (= d 0) (div a 0) (mod a d)) 2))\
        (assert (= (div a 0) 6))";
    let model = at(body, 4, 8).expect("nested and exceptional values");
    assert!(published(&originals(body), model, &control()).is_some());
}

#[test]
fn factor_probe_respects_the_remaining_check_share() {
    let elapsed = Duration::from_secs(45);
    assert_eq!(factor_probe_budget(None, elapsed), FACTOR_PROBE_TIME);
    assert_eq!(
        factor_probe_budget(Some(Duration::from_secs(600)), elapsed),
        FACTOR_PROBE_TIME
    );
    assert_eq!(
        factor_probe_budget(Some(Duration::from_secs(5)), Duration::from_secs(4)),
        Duration::from_secs(1)
    );
    assert_eq!(
        factor_probe_budget(Some(Duration::from_secs(5)), Duration::from_secs(5)),
        Duration::ZERO
    );
    assert_eq!(
        factor_probe_budget(Some(Duration::from_secs(5)), Duration::from_secs(6)),
        Duration::ZERO
    );
}

/// A signed SMT-LIB literal: `N` or `(- N)`.
fn bounded_literal(value: i64) -> String {
    if value < 0 {
        format!("(- {})", -value)
    } else {
        format!("{value}")
    }
}

/// Mixed-width native validation: the table value is enforced only through the product.
#[test]
fn bounded_coefficients_mixed_width_native_model_validation() {
    let rows: [(i64, i64, i64); 10] = [
        (-2, 2, -2),
        (-2, 2, -1),
        (-2, 2, 0),
        (-2, 2, 1),
        (-2, 2, 2),
        (-128, 127, -128),
        (-128, 127, 127),
        (0, 1, 1),
        (-1, 0, -1),
        (0, 0, 0),
    ];
    for (index, (low, high, c_witness)) in rows.iter().enumerate() {
        let bounds = if index % 2 == 1 {
            format!(
                "(assert (>= {} c))(assert (<= {} c))",
                bounded_literal(*high),
                bounded_literal(*low)
            )
        } else {
            format!(
                "(assert (>= c {}))(assert (<= c {}))",
                bounded_literal(*low),
                bounded_literal(*high)
            )
        };
        let body = format!(
            "(declare-const c Int)(declare-const y Int)(declare-const w Int)(declare-const b Bool)\
            {bounds}(assert (= y 1000))(assert (= w (+ y 2)))\
            (assert (= (* c y) (* {} 1000)))(assert b)",
            bounded_literal(*c_witness)
        );
        let originals = originals(&body);
        let model = model_at(&originals, 16, 32, None, &control()).unwrap();
        assert_eq!(integer(&model, "c"), *c_witness);
        assert_eq!(integer(&model, "y"), 1000);
        assert_eq!(integer(&model, "w"), 1002);
        let b = model.symbols.iter().position(|s| s.name == "b").unwrap();
        assert!(matches!(
            model.values[model.symbol_values[b].unwrap() as usize],
            RealEvalValue::Boolean(true)
        ));
        assert!(published(&originals, model, &control()).is_some());
    }
}

/// A disjunctive bound must not restrict `c` globally: `c = 1000` is a legal value.
#[test]
fn bounded_coefficients_disjunctive_bounds_do_not_restrict_c_globally() {
    let body = "(declare-const c Int)\
        (assert (or (<= c 1) (>= c 1000)))(assert (> c 0))\
        (assert (= (* c c) 1000000))";
    let originals = originals(body);
    let model = model_at(&originals, 12, 24, None, &control()).unwrap();
    assert_eq!(integer(&model, "c"), 1000);
    assert!(published(&originals, model, &control()).is_some());
}

#[test]
fn bounded_coefficients_keep_zero_divisor_auxiliary_values() {
    let body = "(declare-const x Int)(assert (= x 0))\
        (assert (= (div x 0) 6))(assert (= (mod x 0) (- 5)))";
    let originals = originals(body);
    let model = model_at(&originals, 4, 8, None, &control()).unwrap();
    assert_eq!(integer(&model, "x"), 0);
    assert!(published(&originals, model, &control()).is_some());
}

/// The bounded unsigned offset encoding decodes both endpoints of a four-value interval exactly.
#[test]
fn offset_interval_decodes_exact_endpoints() {
    for value in [1000, 1003] {
        let body = format!(
            "(declare-const x Int)(assert (>= x 1000))(assert (<= x 1003))(assert (= x {value}))"
        );
        let originals = originals(&body);
        let model = model_at(&originals, 16, 32, None, &control()).unwrap();
        assert_eq!(integer(&model, "x"), value);
        assert!(published(&originals, model, &control()).is_some());
    }
}

/// A derived value on an offset symbol keeps the in-range decode while the result computes exactly.
#[test]
fn offset_interval_decodes_in_range_with_a_derived_value() {
    let body = "(declare-const x Int)(declare-const y Int)\
        (assert (>= x 1000))(assert (<= x 1003))\
        (assert (= y (+ x 1)))";
    let originals = originals(body);
    let model = model_at(&originals, 16, 32, None, &control()).unwrap();
    let xv = integer(&model, "x");
    let yv = integer(&model, "y");
    assert!((1000..=1003).contains(&xv));
    assert_eq!(yv, xv + 1);
    assert!(published(&originals, model, &control()).is_some());
}

/// A negative interval decodes exactly through the bounded unsigned offset term.
#[test]
fn offset_interval_decodes_negative_interval() {
    let body = "(declare-const x Int)(declare-const y Int)\
        (assert (>= x (- 4)))(assert (<= x (- 1)))\
        (assert (= y (+ x 1)))";
    let originals = originals(body);
    let model = model_at(&originals, 16, 32, None, &control()).unwrap();
    let xv = integer(&model, "x");
    let yv = integer(&model, "y");
    assert!((-4..=-1).contains(&xv));
    assert_eq!(yv, xv + 1);
    assert!(published(&originals, model, &control()).is_some());
}

/// A non-power-of-two range constrained by the original roots decodes in range.
#[test]
fn offset_interval_decodes_nonpower_two_range_constrained_by_original_roots() {
    let body = "(declare-const x Int)(declare-const y Int)\
        (assert (>= x 99))(assert (<= x 104))\
        (assert (= y (+ x 1)))";
    let originals = originals(body);
    let model = model_at(&originals, 16, 32, None, &control()).unwrap();
    let xv = integer(&model, "x");
    let yv = integer(&model, "y");
    assert!((99..=104).contains(&xv));
    assert_eq!(yv, xv + 1);
    assert!(published(&originals, model, &control()).is_some());
}

/// A missing or contradictory bound falls back to the legacy encoding; nothing publishes for the
/// contradictory range.
#[test]
fn offset_fallback_when_bounds_are_missing_or_contradictory() {
    let missing = "(declare-const x Int)(assert (= (* x 3) 6))";
    let missing_originals = originals(missing);
    let model = model_at(&missing_originals, 16, 32, None, &control()).unwrap();
    assert_eq!(integer(&model, "x"), 2);
    assert!(published(&missing_originals, model, &control()).is_some());
    let contradictory = "(declare-const x Int)(assert (>= x 1000))(assert (<= x 500))";

    let contradictory_originals = originals(contradictory);
    assert!(model_at(&contradictory_originals, 16, 32, None, &control()).is_none());
}

/// A disjunctive bound must keep the legacy width term; nothing may be published through an
/// offset the originals never constrain.
#[test]
fn offset_never_uses_disjunctive_bounds() {
    let body = "(declare-const c Int)\
        (assert (or (<= c 1) (>= c 1000)))(assert (> c 0))\
        (assert (= (* c c) 1000000))";
    let originals = originals(body);
    let model = model_at(&originals, 16, 32, None, &control()).unwrap();
    assert_eq!(integer(&model, "c"), 1000);
    assert!(published(&originals, model, &control()).is_some());
}

/// A div/mod source keeps the whole legacy encoding even with bounded interval symbols.
#[test]
fn div_mod_source_keeps_whole_legacy_encoding() {
    let body = "(declare-const x Int)\
        (assert (>= x 1000))(assert (<= x 1003))\
        (assert (= (mod x 0) (mod x 0)))";
    let originals = originals(body);
    let model = model_at(&originals, 16, 32, None, &control()).unwrap();
    let xv = integer(&model, "x");
    assert!((1000..=1003).contains(&xv));
    assert!(published(&originals, model, &control()).is_some());
}

/// Seventeen pairwise-distinct integers confined to four values, so no model exists.
fn offset_pigeons() -> String {
    let names: Vec<String> = (0..17).map(|index| format!("x{index}")).collect();
    let mut body: String = names
        .iter()
        .map(|name| format!("(declare-const {name} Int)"))
        .collect();
    body.push_str(&format!("(assert (distinct {}))", names.join(" ")));
    let bounds: String = names
        .iter()
        .map(|name| format!("(assert (>= {name} 1000))(assert (<= {name} 1003))"))
        .collect();
    body.push_str(&bounds);
    query(&body)
}

#[test]
fn a_parent_cancellation_ends_the_offset_search_inside_a_width() {
    let token = crate::query::CancellationToken::new();
    let control = CheckControl::new(&CheckLimits {
        cancellation: Some(token.clone()),
        ..CheckLimits::default()
    });
    let stopper = std::thread::spawn(move || {
        std::thread::sleep(Duration::from_millis(500));
        token.cancel();
    });
    let started = Instant::now();
    let model = search(&offset_pigeons(), RealSyntaxLogic::QfNia, &control);
    let elapsed = started.elapsed();
    stopper.join().unwrap();
    assert!(model.is_none());
    assert!(elapsed < Duration::from_secs(4), "{elapsed:?}");
}

/// The common unsigned offset width helper matches the required ranges.
#[test]
fn unsigned_offset_width_matches_required_ranges() {
    use super::super::nonlinear_abstraction::unsigned_offset_width;

    assert_eq!(unsigned_offset_width(1), 1); // [0,0]
    assert_eq!(unsigned_offset_width(2), 1); // [0,1]
    assert_eq!(unsigned_offset_width(3), 2); // [0,2]
    assert_eq!(unsigned_offset_width(4), 2); // [0,3]
    assert_eq!(unsigned_offset_width(6), 3); // [99,104]
    assert_eq!(unsigned_offset_width(7), 3); // [0,6]
    assert_eq!(unsigned_offset_width(8), 3); // [0,7]
    assert_eq!(unsigned_offset_width(9), 4); // [0,8]
}

/// A fresh bit-vector is declared at exactly the helper width, narrower than the legacy term.
#[test]
fn actual_fresh_bv_width_matches_helper_and_is_narrower() {
    let body = "(declare-const x Int)(assert (>= x 1000))(assert (<= x 1003))";
    let originals = originals(body);
    let symbol = originals
        .symbols
        .iter()
        .position(|s| s.name == "x")
        .expect("x symbol");
    let mut poll = || Some(());
    let mut encoder =
        build_encoder(&originals, 16, 32, &control(), &mut poll).expect("offset encoding");
    let terms = encoder
        .encode_polled(&originals, &mut poll)
        .expect("offset encoding");
    assert!(!terms.is_empty());
    assert_eq!(encoder.fresh_bv_width(symbol), Some(2));
}

/// An offset symbol whose whole range collapses to a single value ([0,0]) still encodes.
#[test]
fn offset_single_value_range_decodes_exactly() {
    let body = "(declare-const x Int)(assert (>= x 7))(assert (<= x 7))(assert (= x 7))";
    let originals = originals(body);
    let model = model_at(&originals, 16, 32, None, &control()).unwrap();
    assert_eq!(integer(&model, "x"), 7);
    assert!(published(&originals, model, &control()).is_some());
}

/// The [0,1] range decodes both endpoints through the one-bit fresh encoding.
#[test]
fn offset_zero_one_range_decodes_both_endpoints() {
    for value in [0, 1] {
        let body = format!(
            "(declare-const x Int)(assert (>= x 0))(assert (<= x 1))(assert (= x {value}))"
        );
        let originals = originals(&body);
        let model = model_at(&originals, 16, 32, None, &control()).unwrap();
        assert_eq!(integer(&model, "x"), value);
        assert!(published(&originals, model, &control()).is_some());
    }
}
