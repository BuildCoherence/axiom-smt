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
fn a_fixed_parameter_witness_must_cover_every_response() {
    let check = |order: &str, sign: &str, endpoint: &str| {
        let source = format!(
            "(declare-const a Real)(declare-const b Real)
             (declare-const c Real)(declare-const d Real)
             (assert (not (exists ((t Real)) (forall ((s Real))
               (=> (and (> a 0) (> d 0) ({order} b d) ({sign} c 0))
                   (and (>= t 0)
                        (=> (and (>= s 0) (<= s t)) (<= s {endpoint}))
                        (>= (+ (* b t) (* c t t)) (* a d))))))))"
        );
        answer("QF_NRA", &source)
    };
    assert_eq!(check(">=", ">=", "a"), Some(ScriptAnswer::Unsat));
    assert_ne!(check("<=", ">=", "a"), Some(ScriptAnswer::Unsat));
    assert_ne!(check(">=", "<=", "a"), Some(ScriptAnswer::Unsat));
    assert_ne!(check(">=", ">=", "(- a 1)"), Some(ScriptAnswer::Unsat));
}

#[test]
fn a_partial_ground_proof_still_checks_every_disjunct() {
    let check = |comparison: &str, connector: &str| {
        let source = format!(
            "(declare-const d Real)(declare-const a Real)(declare-const b Real)
             (declare-const c Real)(declare-const h Real)
             (declare-const u Real)(declare-const v Real)
             (assert (not (exists ((s Real))
               (=> (and (> d 0) (> c 0) ({comparison} b c) (> a 0)
                    ({connector} (< (/ u (+ c 1)) (+ h v))
                       (=> (= s a) (>= h (+ (/ (* v v) d) (* s b (/ 1 d)))))))
                   (>= (* h d) (* v v))))))"
        );
        answer("QF_NRA", &source)
    };
    assert_eq!(check(">=", "and"), Some(ScriptAnswer::Unsat));
    assert_ne!(check("<=", "and"), Some(ScriptAnswer::Unsat));
    assert_ne!(check(">=", "or"), Some(ScriptAnswer::Unsat));
}

#[test]
fn cancelling_a_common_factor_requires_nonzero_and_an_exact_quotient() {
    let check = |sign: &str, endpoint: u8, offset: u8| {
        let source = format!(
            "(declare-const g Real)(declare-const a Real)(declare-const b Real)
             (declare-const v Real)(declare-const r Real)(declare-const d Real)
             (declare-const u Real)
             (assert (not (exists ((s Real))
               (=> (and (> g 0) (>= a 0) (>= b 0) ({sign} (+ a b) 0)
                    (>= r 0) (< r {endpoint})
                    (= u (+ (* g a a) (* v a)))
                    (= u (- (* g b b) (* v b) {offset}))
                    (=> (= s a) (<= (+ v (* 2 g s)) d)))
                   (>= d (* r (- (* 2 g b) v)))))))"
        );
        answer("QF_NRA", &source)
    };
    assert_eq!(check(">", 1, 0), Some(ScriptAnswer::Unsat));
    assert_ne!(check(">=", 1, 0), Some(ScriptAnswer::Unsat));
    assert_ne!(check(">", 2, 0), Some(ScriptAnswer::Unsat));
    assert_ne!(check(">", 1, 1), Some(ScriptAnswer::Unsat));
}

#[test]
fn ordered_quadratics_need_both_the_order_and_the_slope() {
    let check = |order: &str, slope: &str, bound: &str| {
        let source = format!(
            "(declare-const d Real)(declare-const a Real)
             (declare-const b Real)(declare-const c Real)(declare-const h Real)
             (assert (not (exists ((s Real))
               (=> (and (> d 0) ({bound} h (/ (+ (* b b) (* 2 c b)) d))
                    (=> (= s a) (and ({order} s b) ({slope} (+ c s) 0))))
                   (> (* h d) (+ (* a a) (* 2 c a)))))))"
        );
        answer("QF_NRA", &source)
    };
    assert_eq!(check("<=", ">=", ">"), Some(ScriptAnswer::Unsat));
    assert_ne!(check(">=", ">=", ">"), Some(ScriptAnswer::Unsat));
    assert_ne!(check("<=", "<=", ">"), Some(ScriptAnswer::Unsat));
    assert_ne!(check("<=", ">=", ">="), Some(ScriptAnswer::Unsat));
}

#[test]
fn polynomial_witness_never_treats_absolute_value_as_identity() {
    let source = "(declare-const x Real)
        (assert (not (exists ((s Real))
          (=> (< x 0) (< (+ (abs x) (* s s) (* x x x)) (+ (* s s) (* x x x)))))))";
    assert_ne!(answer("QF_NRA", source), Some(ScriptAnswer::Unsat));
}

#[test]
fn variable_denominators_require_independent_strict_guards_in_each_clause() {
    let check = |guard: &str| {
        let source = format!(
            "(declare-const d Real)(declare-const a Real)
             (declare-const b Real)(declare-const h Real)
             (assert (not (exists ((s Real))
               (=> (and {guard} (>= a 0) (>= b 0)
                    (> h (+ (/ (* a a) (* 2 d)) (* a b b (/ 1 d))))
                    (=> (= s b) (>= s 0)))
                   (> (* 2 d h) (* a a))))))"
        );
        answer("QF_NRA", &source)
    };
    assert_eq!(check("(> d 0)"), Some(ScriptAnswer::Unsat));
    for guard in ["(< d 0)", "(= d 0)", "(>= d 0)", "(or (> d 0) (< d 0))"] {
        assert_ne!(check(guard), Some(ScriptAnswer::Unsat), "{guard}");
    }
}

#[test]
fn affine_real_tuple_checks_equations_after_substitution() {
    let check = |sign: &str, extra: &str| {
        let source = format!(
            "(declare-const x Real)(declare-const y Real)
            (declare-const a Real)(declare-const b Real)(declare-const r Real)
            (assert (not (exists ((s Real) (t Real))
                (=> (and (= x (* r a)) (= y (* r b)))
                    (and (= (- x b) s) (= t ({sign} y a)) {extra}
                        (= (+ (* s s) (* t t)) (+ (* x x) (* y y) (* a a) (* b b))))))))"
        );
        answer("QF_NRA", &source)
    };
    assert_eq!(check("+", ""), Some(ScriptAnswer::Unsat));
    assert_ne!(check("-", ""), Some(ScriptAnswer::Unsat));
    assert_ne!(check("+", "(> t 0)"), Some(ScriptAnswer::Unsat));
}

#[test]
fn real_instance_combines_linear_bounds_to_control_a_quadratic() {
    // At x = q the final polynomial is (p + q)(v + p - q).
    let check = |relation: &str, endpoint: &str| {
        let source = format!(
            "(declare-const p Real)(declare-const q Real)
            (declare-const v Real)(declare-const u Real)
            (assert (not (exists ((x Real)) (not (and
              (>= p 0) (>= q 0) ({relation} (+ p q) 3)
              (<= (+ v (* 2 p)) 3) (= u (+ (* p v) (* p p)))
              (=> (and (<= 0 x) (<= x q)) ({endpoint} (- (+ u (* v x)) (* x x)) 0)))))))"
        );
        answer("QF_NRA", &source)
    };
    assert_eq!(check(">=", ">"), Some(ScriptAnswer::Unsat));
    assert_eq!(check(">", ">="), Some(ScriptAnswer::Unsat));
    assert_ne!(check(">=", ">="), Some(ScriptAnswer::Unsat));
    assert_ne!(check("<", ">"), Some(ScriptAnswer::Unsat));
}

#[test]
fn real_boundary_witness_eliminates_the_dependent_response_before_taking_limits() {
    let check = |end: &str, scale: i32| {
        let source = format!(
            "(declare-const g Real)(declare-const w Real)
            (declare-const v Real)(declare-const d Real)
            (assert (not (exists ((t Real)) (forall ((s Real))
                (=> (and (> g 0) (>= v 0) (>= w 0) (>= d 0)
                    (=> (>= t 0)
                        (=> (=> (and (>= s 0) (<= s {end})) (>= (- v (* g s)) 0))
                            (=> (>= (- (* 2 v t) (* g t t)) (* {scale} d))
                                (>= w (- v (* g t)))))))
                    (>= (* 2 g d) (- (* v v) (* w w))))))))"
        );
        answer("QF_NRA", &source)
    };
    assert_eq!(check("t", 2), Some(ScriptAnswer::Unsat));
    // Extending the response interval can invalidate the antecedent.
    // Increasing the distance threshold can put it past the maximum.
    assert_ne!(check("(+ t 1)", 2), Some(ScriptAnswer::Unsat));
    assert_ne!(check("t", 3), Some(ScriptAnswer::Unsat));
    let zero = "(declare-const a Real)
        (assert (not (exists ((t Real)) (forall ((s Real))
            (=> (>= a 0) (> (* a t) 1))))))";
    assert_ne!(answer("QF_NRA", zero), Some(ScriptAnswer::Unsat));
}

#[test]
fn integer_blocks_share_instances_but_keep_independent_witnesses() {
    let contradiction = "(assert (forall ((x Int) (y Int)) (<= (mod (+ x (* 3 y)) 17) 5)))
        (assert (not (forall ((a Int) (b Int)) (<= (mod (+ (* a 3) b) 17) 5))))";
    assert_eq!(answer("QF_NIA", contradiction), Some(ScriptAnswer::Unsat));
    for source in [
        "(assert (not (forall ((x Int)) (distinct (mod x 5) 0))))
         (assert (not (forall ((x Int)) (distinct (mod x 5) 1))))",
        "(assert (exists ((x Int)) (= (mod x 7) 3)))
         (assert (exists ((x Int)) (= (mod x 7) 4)))",
        "(assert (forall ((x Int)) (exists ((y Int)) (= (mod y 5) (mod x 5)))))
         (assert (exists ((z Int)) (= (mod z 5) 4)))",
    ] {
        assert_ne!(
            answer("QF_NIA", source),
            Some(ScriptAnswer::Unsat),
            "{source}"
        );
    }
    let _guard = faults::Guard::new(faults::Fault::Missing);
    assert_ne!(answer("QF_NIA", contradiction), Some(ScriptAnswer::Unsat));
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
        "(assert (exists ((x Int)) (and (= x 0) (= (mod x 4294967296) 0))))",
        "(assert (forall ((x Int)) (= (+ (* (- 5) (div x (- 5))) (mod x (- 5))) x)))",
        "(assert (exists ((x Int)) (and (> (* 2 x) 3) (< (* 3 x) 7))))",
        "(assert (exists ((x Int)) (and (= x (- 13)) (= (div (+ (* 5 (div x 5)) 3) 5) (div x 5)))))",
        "(assert (exists ((x Int)) (and (= x (- 13)) (= (div (+ (* (- 5) (div x 5)) (- 3)) (- 5)) (+ (div x 5) 1)))))",
    ] {
        assert_eq!(answer("QF_NIA", body), Some(ScriptAnswer::Sat), "{body}");
    }
    for body in [
        "(assert (exists ((x Int)) (and (> (* 2 x) 3) (< (* 3 x) 6))))",
        "(assert (exists ((x Int)) (= (mod x 299993) 299993)))",
        "(assert (forall ((x Int)) (= (mod x 5) 0)))",
    ] {
        assert_eq!(answer("QF_NIA", body), Some(ScriptAnswer::Unsat), "{body}");
    }
}

#[test]
fn common_integer_multiples_cancel_before_the_next_projection() {
    for (target, expected) in [
        ("(- 30)", ScriptAnswer::Sat),
        ("(- 31)", ScriptAnswer::Unsat),
        ("0", ScriptAnswer::Sat),
    ] {
        let body = format!(
            "(assert (exists ((x Int) (y Int) (z Int))
            (and (= (+ (* 30 x) (* (- 15) y) (* 15 z)) {target})
                 (< y x))))"
        );
        assert_eq!(answer("QF_LIA", &body), Some(expected), "{body}");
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
fn alternating_real_choices_respect_move_order_and_shared_witnesses() {
    for (body, expected) in [
        (
            "(forall ((x Real)) (exists ((y Real))
              (and (or (< y x) (> y (+ x 1))) (> y x))))",
            ScriptAnswer::Sat,
        ),
        (
            "(exists ((x Real)) (forall ((y Real))
              (or (and (>= y x) (<= y (+ x 1))) (<= y x))))",
            ScriptAnswer::Unsat,
        ),
        (
            "(forall ((x Real)) (exists ((y Real)) (forall ((z Real)) (exists ((w Real))
          (and (or (> z x) (> y x)) (> w y) (> w z) (>= y (+ x 3)))))))",
            ScriptAnswer::Sat,
        ),
        (
            "(exists ((x Real)) (forall ((y Real)) (exists ((z Real)) (forall ((w Real))
          (or (and (<= z x) (<= y x)) (<= w y) (<= w z) (< y (+ x 3)))))))",
            ScriptAnswer::Unsat,
        ),
        (
            "(forall ((x Real)) (exists ((y Real)) (and (> y x) (<= y x))))",
            ScriptAnswer::Unsat,
        ),
        (
            "(exists ((x Real)) (forall ((y Real)) (or (> y x) (<= y x))))",
            ScriptAnswer::Sat,
        ),
        (
            "(forall ((x Real)) (exists ((y Real)) (forall ((z Real)) (> y z))))",
            ScriptAnswer::Unsat,
        ),
        (
            "(exists ((x Real)) (forall ((y Real)) (exists ((z Real)) (> z y))))",
            ScriptAnswer::Sat,
        ),
    ] {
        assert_eq!(
            answer("QF_LRA", &format!("(assert {body})")),
            Some(expected),
            "{body}"
        );
    }
}

#[test]
fn ordered_alternatives_preserve_real_disequalities() {
    for (relation, expected) in [
        ("(and (not (= y x)) (<= y x))", ScriptAnswer::Sat),
        ("(and (distinct y x) (>= y x))", ScriptAnswer::Sat),
        ("(and (not (= y x)) (>= y x) (<= y x))", ScriptAnswer::Unsat),
        ("(and (not (distinct y x)) (> y x))", ScriptAnswer::Unsat),
        ("(and (= y x) (not (< y x)))", ScriptAnswer::Sat),
        ("(forall ((z Real)) (not (= z y)))", ScriptAnswer::Unsat),
    ] {
        let body = format!("(assert (forall ((x Real)) (exists ((y Real)) {relation})))");
        assert_eq!(answer("QF_LRA", &body), Some(expected), "{body}");
    }
}

#[test]
fn paired_real_bounds_propagate_only_to_earlier_moves() {
    for (body, expected) in [
        (
            "(forall ((x Real)) (exists ((y Real)) (forall ((z Real)) (exists ((w Real))
          (and (< (+ z x) w) (<= w (+ z y)))))))",
            ScriptAnswer::Sat,
        ),
        (
            "(forall ((x Real)) (exists ((y Real)) (forall ((z Real)) (exists ((w Real))
          (and (< (+ z x) w) (<= w y))))))",
            ScriptAnswer::Unsat,
        ),
        (
            "(exists ((x Real)) (forall ((y Real)) (exists ((z Real)) (forall ((w Real))
          (or (>= (+ z x) w) (> w (+ z y)))))))",
            ScriptAnswer::Unsat,
        ),
        (
            "(forall ((x Real)) (exists ((y Real))
          (and (>= y x) (<= y x))))",
            ScriptAnswer::Sat,
        ),
        (
            "(forall ((x Real)) (exists ((y Real))
          (and (>= y x) (< y x))))",
            ScriptAnswer::Unsat,
        ),
    ] {
        assert_eq!(
            answer("QF_LRA", &format!("(assert {body})")),
            Some(expected),
            "{body}"
        );
    }
}

#[test]
fn projected_witness_alternatives_respect_the_preceding_universal_move() {
    for (other, expected) in [
        ("(and (<= z w) (< w x))", ScriptAnswer::Unsat),
        ("(and (<= y w) (<= w z))", ScriptAnswer::Sat),
        ("(and (<= y w) (< w z))", ScriptAnswer::Unsat),
    ] {
        let assertion = format!(
            "(assert (forall ((x Real)) (exists ((y Real))
            (forall ((z Real)) (exists ((w Real))
                (or (and (<= z w) (< w y)) {other}))))))"
        );
        assert_eq!(answer("QF_LRA", &assertion), Some(expected), "{other}");
    }
}

#[test]
fn real_moves_can_commute_only_within_their_quantifier_block() {
    // For any z, y can dominate both x + z and x - z. A y chosen
    // before an adversarial z cannot do so.
    for (prefix, expected) in [
        ("(exists ((y Real)) (exists ((z Real))", ScriptAnswer::Sat),
        ("(exists ((z Real)) (exists ((y Real))", ScriptAnswer::Sat),
        ("(forall ((z Real)) (exists ((y Real))", ScriptAnswer::Sat),
        ("(exists ((y Real)) (forall ((z Real))", ScriptAnswer::Unsat),
    ] {
        let body =
            format!("(assert (forall ((x Real)) {prefix} (and (> (+ y z) x) (> (- y z) x))))))");
        assert_eq!(answer("QF_LRA", &body), Some(expected), "{body}");
    }
}

#[test]
fn a_shared_real_move_can_satisfy_a_product_of_distinct_disjunctions() {
    let alternatives = (1..=11)
        .map(|i| format!("(or (> w (+ y (* {i} z))) (< w (+ x (* {i} y))))"))
        .collect::<Vec<_>>()
        .join(" ");
    let body = format!(
        "(assert (forall ((x Real)) (exists ((y Real)) (forall ((z Real))
            (exists ((w Real)) (and (> y x) {alternatives}))))))"
    );
    assert_eq!(answer("QF_LRA", &body), Some(ScriptAnswer::Sat));
}

#[test]
fn a_failed_alternative_releases_its_direction_before_the_next_choice() {
    let body = "(assert (forall ((x Real)) (exists ((y Real))
        (and (or (and (> y x) (< x 0)) (< y x)) (< y (- x 1))))))";
    assert_eq!(answer("QF_LRA", body), Some(ScriptAnswer::Sat));
    ArithmeticScript::with_uncertified_refinement(|| {
        assert_eq!(answer("QF_LRA", body), None);
    });
}

#[test]
fn partial_real_projections_keep_the_shared_witness_and_implication_direction() {
    let guards = (1..=12)
        .map(|i| format!("(or (> y (+ x {i})) (< y (- x {i})))"))
        .collect::<Vec<_>>()
        .join(" ");
    let conjunction = format!(
        "(assert (forall ((x Real)) (exists ((y Real))
        (and (or (< x 0) (> y 0)) (<= y 0) {guards}))))"
    );
    assert_eq!(answer("QF_LRA", &conjunction), Some(ScriptAnswer::Unsat));
    let disjunction = format!(
        "(assert (exists ((x Real)) (forall ((y Real))
        (or (and (>= x 0) (<= y 0)) (> y 0) (not (and {guards}))))))"
    );
    assert_eq!(answer("QF_LRA", &disjunction), Some(ScriptAnswer::Sat));
    for (matrix, expected) in [
        ("(and (< x y) (> y 1) (not (= y 2)))", ScriptAnswer::Sat),
        ("(or (> x 0) (< y x) (= y x))", ScriptAnswer::Sat),
        (
            "(or (> x 0) (and (< y x) (> y x)) (= 1 2))",
            ScriptAnswer::Unsat,
        ),
    ] {
        let source = format!("(assert (forall ((x Real)) (exists ((y Real)) {matrix})))");
        assert_eq!(answer("QF_LRA", &source), Some(expected), "{matrix}");
    }
}

#[test]
fn paired_projections_require_compatible_choices_in_both_clauses() {
    for (matrix, expected) in [
        (
            "(and (or (= y x) (< y 0)) (or (= y x) (> y 1)))",
            ScriptAnswer::Sat,
        ),
        (
            "(and (or (< y x) (< y 0)) (or (> y x) (> y 1)))",
            ScriptAnswer::Unsat,
        ),
        (
            "(or (and (< y x) (> y 0)) (and (> y x) (< y 0)))",
            ScriptAnswer::Unsat,
        ),
        (
            "(or (and (> y x) (> y 0)) (and (< y x) (< y 0)))",
            ScriptAnswer::Sat,
        ),
    ] {
        let body = format!("(assert (forall ((x Real)) (exists ((y Real)) {matrix})))");
        assert_eq!(answer("QF_LRA", &body), Some(expected), "{matrix}");
    }
}

#[test]
fn redundant_disjunctions_do_not_expand_the_quantifier_product() {
    let alternatives = (1..=14)
        .map(|offset| format!("(or (< y (+ x {offset})) (< y (+ x {})))", offset + 1))
        .collect::<Vec<_>>()
        .join(" ");
    for (relation, expected) in [(">", ScriptAnswer::Sat), ("<=", ScriptAnswer::Unsat)] {
        let body = format!("(assert (forall ((x Real)) (exists ((y Real)) (and (> y x) ({relation} y x) {alternatives}))))");
        assert_eq!(answer("QF_LRA", &body), Some(expected));
    }
}

#[test]
fn disjunction_subsumption_preserves_strict_bounds_and_boolean_guards() {
    for (body, expected) in [
        ("(assert (forall ((x Real)) (or (< x 0) (<= x 0) (> x 0))))", ScriptAnswer::Sat),
        ("(assert (exists ((x Real)) (and (= x 0) (or (< x 0) (< x (- 1))))))", ScriptAnswer::Unsat),
        ("(declare-const a Bool)(declare-const b Bool)(assert a)(assert (not b))(assert (exists ((x Real)) (or (and a (< x 0)) (and b (<= x 0)))))", ScriptAnswer::Sat),
        ("(declare-const a Bool)(declare-const b Bool)(assert a)(assert (not b))(assert (exists ((x Real)) (and (= x 0) (or (and a (< x 0)) (and b (<= x 0))))))", ScriptAnswer::Unsat),
    ] {
        assert_eq!(answer("QF_LRA", body), Some(expected), "{body}");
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
    let source = "(set-logic QF_NIA)(declare-const c Int)(assert (forall ((x Int)) (=> (= x (- 13)) (= (mod x (- 5)) c))))";
    let parsed =
        pipe::read_integer(&mut source.as_bytes(), &control, RealSyntaxLogic::QfNia).unwrap();
    let originals = parsed
        .forms()
        .iter()
        .map(|form| {
            source::read_elimination(
                form,
                parsed.environment(),
                &|id| Ok(format!("v{id}")),
                &control,
            )
            .unwrap()
        })
        .collect::<Vec<_>>();
    let mut elimination = Elimination {
        control: Rc::clone(&control),
        integer: true,
        divisions: true,
        fresh: 0,
        remaining: NODE_BUDGET,
        terms: BTreeMap::new(),
        quotients: HashMap::new(),
        auxiliary: Vec::new(),
        definitions: Vec::new(),
        division_recipes: HashMap::new(),
        floors: HashMap::new(),
        refuted: std::collections::HashSet::new(),
    };
    for (value, accepted) in [("2", true), ("3", false), ("(- 1)", false)] {
        let model = ScriptModel::from_constants(vec![("v0".into(), "Int", value.into())]);
        assert_eq!(
            check_model(&originals, &model, &mut elimination, Rc::clone(&control)),
            accepted
        );
    }
    let _guard = faults::Guard::new(faults::Fault::Missing);
    let model = ScriptModel::from_constants(vec![("v0".into(), "Int", "2".into())]);
    assert!(!check_model(
        &originals,
        &model,
        &mut elimination,
        Rc::clone(&control)
    ));
}

#[test]
fn mixed_real_models_require_the_original_counterquery_to_close() {
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    let candidate = |body: &str| {
        let source = format!(
            "(set-logic QF_LRA)(declare-const flag Bool)(declare-const c Real)\
             (assert (forall ((x Real)) (let ((t (+ c (* 0 x)))) {body})))"
        );
        let parsed =
            pipe::read_integer(&mut source.as_bytes(), &control, RealSyntaxLogic::QfLra).unwrap();
        uniform_model(&parsed, &control)
    };
    let covered = "(and (not flag) (>= (* t 1) 1) (or (< x t) (>= x t)))";
    let model = candidate(covered).unwrap();
    assert_eq!(model.value("flag"), Some("false"));
    assert_eq!(model.value("c"), Some("1.0"));
    for hole in [
        "(or flag (< x t) (> x t))",
        "(or (< t 1) (> (* 1 t) 1))",
        "(exists ((c Real)) (and (> c x) (< c t)))",
    ] {
        assert!(candidate(hole).is_none(), "{hole}");
    }
    let _guard = faults::Guard::new(faults::Fault::Missing);
    assert!(candidate(covered).is_none());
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

#[test]
fn independently_checked_projection_rejects_widened_and_narrowed_bounds() {
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    let mut elimination = Elimination {
        control,
        integer: true,
        divisions: true,
        fresh: 0,
        remaining: NODE_BUDGET,
        terms: BTreeMap::new(),
        quotients: HashMap::new(),
        auxiliary: Vec::new(),
        definitions: Vec::new(),
        division_recipes: HashMap::new(),
        floors: HashMap::new(),
        refuted: std::collections::HashSet::new(),
    };
    let x = elimination
        .atom(Expression::Variable("x".into(), Ty::Integer))
        .unwrap();
    let c = elimination
        .atom(Expression::Variable("c".into(), Ty::Integer))
        .unwrap();
    let mut upper = x.clone();
    upper.add(&c, &Rational::from(-1));
    let before = Clause {
        bounds: vec![
            Bound {
                value: x.scaled(&Rational::from(-1)),
                strict: false,
            },
            Bound {
                value: upper,
                strict: false,
            },
        ],
        ..Clause::default()
    };
    let mut correct = c.scaled(&Rational::from(-1));
    let after = Clause {
        bounds: vec![Bound {
            value: correct.clone(),
            strict: false,
        }],
        ..Clause::default()
    };
    assert!(elimination
        .verify_projection(&before, Some(&after), "x")
        .is_ok());
    assert!(elimination
        .verify_projection(&before, Some(&Clause::default()), "x")
        .is_err());
    correct.constant += 1;
    let narrowed = Clause {
        bounds: vec![Bound {
            value: correct,
            strict: false,
        }],
        ..Clause::default()
    };
    assert!(elimination
        .verify_projection(&before, Some(&narrowed), "x")
        .is_err());
    assert!(elimination
        .verify_projection(&before, Some(&before), "x")
        .is_err());
}

#[test]
fn large_distinct_arguments_obey_the_local_work_budget() {
    let parent = CheckControl::new(&CheckLimits::default());
    let control = Rc::new(parent.within_work(512));
    let source = format!(
        "(set-logic QF_NIA)(assert (forall ((x Int)) (distinct {})))",
        vec!["x"; 30_000].join(" ")
    );
    assert!(check(&source, "QF_NIA", control).is_none());
    assert!(parent.poll().is_ok());
    let control = Rc::new(parent.within_work(512));
    let mut elimination = Elimination {
        control,
        integer: true,
        divisions: true,
        fresh: 0,
        remaining: NODE_BUDGET,
        terms: BTreeMap::new(),
        quotients: HashMap::new(),
        auxiliary: Vec::new(),
        definitions: Vec::new(),
        division_recipes: HashMap::new(),
        floors: HashMap::new(),
        refuted: std::collections::HashSet::new(),
    };
    let expression = application(
        Op::Distinct,
        Ty::Boolean,
        vec![Expression::Variable("x".into(), Ty::Integer); 30_000],
    )
    .unwrap();
    assert!(elimination.dnf(&expression, true, 0).is_err());
    assert!(parent.poll().is_ok());
}

#[test]
fn constant_quotient_projection_keeps_a_symbolic_upper_bound() {
    let control = Rc::new(CheckControl::new(&CheckLimits::default()).within_work(NODE_BUDGET));
    let source = "(set-logic QF_NIA)(declare-const c Int)(assert (exists ((x Int)) (and (> x 218) (>= x 0) (<= (+ (div x 5) 449582) c))))";
    let parsed =
        pipe::read_integer(&mut source.as_bytes(), &control, RealSyntaxLogic::QfNia).unwrap();
    let original = source::read_elimination(
        &parsed.forms()[0],
        parsed.environment(),
        &|id| Ok(format!("v{id}")),
        &control,
    )
    .unwrap();
    let mut elimination = Elimination {
        control: Rc::clone(&control),
        integer: true,
        divisions: true,
        fresh: 0,
        remaining: NODE_BUDGET,
        terms: BTreeMap::new(),
        quotients: HashMap::new(),
        auxiliary: Vec::new(),
        definitions: Vec::new(),
        division_recipes: HashMap::new(),
        floors: HashMap::new(),
        refuted: std::collections::HashSet::new(),
    };
    elimination
        .eliminate(&original, &mut Vec::new(), 0)
        .unwrap();
}

#[test]
fn euclidean_definition_checker_rejects_changed_divisors_and_remainders() {
    for fault in [0, 1, 2] {
        let control = Rc::new(CheckControl::new(&CheckLimits::default()).within_work(NODE_BUDGET));
        let mut elimination = Elimination {
            control,
            integer: true,
            divisions: true,
            fresh: 0,
            remaining: NODE_BUDGET,
            terms: BTreeMap::new(),
            quotients: HashMap::new(),
            auxiliary: Vec::new(),
            definitions: Vec::new(),
            division_recipes: HashMap::new(),
            floors: HashMap::new(),
            refuted: std::collections::HashSet::new(),
        };
        let term = application(
            Op::Mod,
            Ty::Integer,
            vec![
                Expression::Variable("x".into(), Ty::Integer),
                number(Rational::from(-5), Ty::Integer).unwrap(),
            ],
        )
        .unwrap();
        let original = application(
            Op::Equal,
            Ty::Boolean,
            vec![
                term.clone(),
                number(Rational::from(2), Ty::Integer).unwrap(),
            ],
        )
        .unwrap();
        let mut clauses = elimination.dnf(&original, true, 0).unwrap();
        for clause in &mut clauses {
            clause.bounds.extend(elimination.definitions.clone());
        }
        let recipe = elimination.division_recipes.get_mut(&term).unwrap();
        if fault == 1 {
            recipe.divisor = Rational::from(5);
        }
        if fault == 2 {
            recipe.remainder = number(Rational::from(-1), Ty::Integer).unwrap();
        }
        assert_eq!(
            elimination.verify_expansion(&original, &clauses).is_ok(),
            fault == 0
        );
    }
}

#[test]
fn definition_materialization_obeys_the_aggregate_work_budget() {
    let parent = CheckControl::new(&CheckLimits::default());
    let control = Rc::new(parent.within_work(NODE_BUDGET));
    let mut elimination = Elimination {
        control,
        integer: true,
        divisions: true,
        fresh: 0,
        remaining: NODE_BUDGET,
        terms: BTreeMap::new(),
        quotients: HashMap::new(),
        auxiliary: Vec::new(),
        definitions: Vec::new(),
        division_recipes: HashMap::new(),
        floors: HashMap::new(),
        refuted: std::collections::HashSet::new(),
    };
    let count = NODE_BUDGET / super::super::super::INSTANCE_LIMIT + 1;
    elimination.definitions = vec![
        Bound {
            value: Linear::constant(Rational::from(0)),
            strict: false
        };
        count
    ];
    let mut clauses = vec![Clause::default(); super::super::super::INSTANCE_LIMIT];
    assert!(elimination.attach_definitions(&mut clauses).is_err());
    assert!(parent.poll().is_ok());
}

#[test]
fn dense_boolean_products_and_rendering_obey_storage_limits() {
    let parent = CheckControl::new(&CheckLimits::default());
    let mut elimination = Elimination {
        control: Rc::new(parent.within_work(4096)),
        integer: true,
        divisions: true,
        fresh: 0,
        remaining: 4096,
        terms: BTreeMap::new(),
        quotients: HashMap::new(),
        auxiliary: Vec::new(),
        definitions: Vec::new(),
        division_recipes: HashMap::new(),
        floors: HashMap::new(),
        refuted: std::collections::HashSet::new(),
    };
    let dense = Clause {
        bounds: vec![Bound {
            value: Linear {
                constant: Rational::new(),
                terms: (0..128)
                    .map(|id| (format!("a{id}"), Rational::from(1)))
                    .collect(),
            },
            strict: false,
        }],
        ..Clause::default()
    };
    assert!(elimination
        .join(vec![dense.clone()], vec![Clause::default(); 256])
        .is_err());
    elimination.remaining = 512;
    elimination.control = Rc::new(parent.within_work(512));
    for id in 0..128 {
        elimination.terms.insert(
            format!("a{id}"),
            Expression::Variable(format!("a{id}"), Ty::Integer),
        );
    }
    assert!(elimination.render(&vec![dense; 16]).is_err());
    assert!(parent.poll().is_ok());
}

fn integer_elimination() -> Elimination {
    Elimination {
        control: Rc::new(CheckControl::new(&CheckLimits::default())),
        integer: true,
        divisions: true,
        fresh: 0,
        remaining: NODE_BUDGET,
        terms: BTreeMap::new(),
        quotients: HashMap::new(),
        auxiliary: Vec::new(),
        definitions: Vec::new(),
        division_recipes: HashMap::new(),
        floors: HashMap::new(),
        refuted: std::collections::HashSet::new(),
    }
}

/// `constant + sum(coefficient * term)`.
fn sum(constant: i32, terms: &[(i32, &Linear)]) -> Linear {
    let mut value = Linear::constant(Rational::from(constant));
    for (coefficient, term) in terms {
        value.add(term, &Rational::from(*coefficient));
    }
    value
}

/// `value <= 0` for each value.
fn at_most_zero(values: Vec<Linear>) -> Clause {
    Clause {
        bounds: values
            .into_iter()
            .map(|value| Bound {
                value,
                strict: false,
            })
            .collect(),
        ..Clause::default()
    }
}

fn holds(elimination: &Elimination, clause: &Clause, values: &BTreeMap<&str, i64>) -> bool {
    fn value(expression: &Expression, values: &BTreeMap<&str, i64>) -> i64 {
        match expression {
            Expression::Number(number, _) => number.numer().to_i64().unwrap(),
            Expression::Variable(name, _) => values[name.as_str()],
            Expression::Application(op, _, args) => {
                let mut args = args.iter().map(|arg| value(arg, values));
                match op {
                    Op::Add => args.sum(),
                    Op::Mul => args.product(),
                    Op::IntegerDiv => args.next().unwrap().div_euclid(args.next().unwrap()),
                    _ => unreachable!(),
                }
            }
            _ => unreachable!(),
        }
    }
    clause.bounds.iter().all(|bound| {
        let total = bound
            .value
            .terms
            .iter()
            .map(|(name, coefficient)| {
                coefficient.clone() * value(&elimination.terms[name], values)
            })
            .fold(bound.value.constant.clone(), |sum, term| sum + term);
        total < 0 || (total == 0 && !bound.strict)
    })
}

#[test]
fn many_distinct_directions_preserve_each_exposed_endpoint() {
    let mut elimination = integer_elimination();
    let mut variable = |name: &str| {
        elimination
            .atom(Expression::Variable(name.into(), Ty::Integer))
            .unwrap()
    };
    let x = variable("x");
    let y = variable("y");
    let mut union = Alternatives::default();
    for k in 0..80 {
        let mut open = at_most_zero(vec![sum(2 * k * k, &[(2, &x), (2 * k, &y)])]);
        open.bounds[0].strict = true;
        elimination.disjoin(&mut union, open).unwrap();
        let closed = at_most_zero(vec![sum(k * k, &[(1, &x), (k, &y)])]);
        elimination.disjoin(&mut union, closed).unwrap();
    }
    let clauses = union.finish();
    // At (i², -2i), direction k evaluates to (i-k)². Only the
    // closed endpoint of direction i can satisfy the disjunction.
    for i in 0..80 {
        for dx in [0, 1] {
            let point = BTreeMap::from([("x", i * i + dx), ("y", -2 * i)]);
            assert_eq!(
                clauses
                    .iter()
                    .any(|clause| holds(&elimination, clause, &point)),
                dx == 0
            );
        }
    }
}

#[test]
fn linear_integer_sources_refuse_quantified_division_and_keep_other_quotients() {
    for body in [
        "(assert (forall ((x Int)) (= (div x 2) 0)))",
        "(assert (forall ((x Int)) (= (mod x 2) 0)))",
        "(declare-const c Int)(assert (= c 1))(assert (or (> c 0) (exists ((x Int)) (= c (+ 1 (mod x 2))))))",
    ] {
        assert_eq!(answer("QF_LIA", body), None, "{body}");
    }
    for (body, expected) in [
        ("(declare-const c Int)(assert (= (div c 2) 3))(assert (forall ((x Int)) (or (< x 0) (> (+ x c) 100))))", ScriptAnswer::Unsat),
        ("(assert (forall ((x Int)) (exists ((y Int)) (and (<= (* 2 y) x) (<= x (+ (* 2 y) 1))))))", ScriptAnswer::Sat),
        ("(assert (forall ((x Int)) (exists ((y Int)) (= (* 2 y) x))))", ScriptAnswer::Unsat),
    ] {
        assert_eq!(answer("QF_LIA", body), Some(expected), "{body}");
    }
}

#[test]
fn an_empty_projection_needs_a_refuted_clause() {
    let mut elimination = integer_elimination();
    let x = elimination
        .atom(Expression::Variable("x".into(), Ty::Integer))
        .unwrap();
    for (constant, empty) in [(-1, false), (0, false), (1, true)] {
        // -x + constant <= 0 and x <= 0
        let before = at_most_zero(vec![sum(constant, &[(-1, &x)]), x.clone()]);
        assert_eq!(
            elimination.verify_projection(&before, None, "x").is_ok(),
            empty
        );
    }
}

#[test]
fn projection_checks_reject_dropped_conditions_and_changed_strictness() {
    let mut elimination = integer_elimination();
    let [x, c] = ["x", "c"].map(|name| {
        elimination
            .atom(Expression::Variable(name.into(), Ty::Integer))
            .unwrap()
    });
    elimination
        .terms
        .insert("p".into(), Expression::Variable("p".into(), Ty::Boolean));
    let guarded = |values, strict| {
        let mut clause = at_most_zero(values);
        clause.bounds[0].strict = strict;
        clause.literals.insert("p".into(), true);
        clause
    };
    // c - 5 (< or <=) 0, 0 <= x <= c, p
    let limit = sum(-5, &[(1, &c)]);
    let lower = sum(0, &[(-1, &c)]);
    for strict in [false, true] {
        let before = guarded(
            vec![
                limit.clone(),
                sum(0, &[(-1, &x)]),
                sum(0, &[(1, &x), (-1, &c)]),
            ],
            strict,
        );
        let mut verify = |after: &Clause| {
            elimination
                .verify_projection(&before, Some(after), "x")
                .is_ok()
        };
        let after = guarded(vec![limit.clone(), lower.clone()], strict);
        assert!(verify(&after));
        assert!(!verify(&guarded(
            vec![limit.clone(), lower.clone()],
            !strict
        )));
        assert!(!verify(&guarded(vec![limit.clone()], strict)));
        assert!(!verify(&guarded(vec![lower.clone()], false)));
        for literals in [BTreeMap::new(), BTreeMap::from([("p".into(), false)])] {
            assert!(!verify(&Clause {
                literals,
                ..after.clone()
            }));
        }
    }
}

#[test]
fn residue_cases_equal_their_clause_at_every_integer() {
    let mut elimination = integer_elimination();
    let [x, c] = ["x", "c"].map(|name| {
        elimination
            .atom(Expression::Variable(name.into(), Ty::Integer))
            .unwrap()
    });
    let mut half = |value| elimination.floor(value, Rational::from(2)).unwrap();
    let single = half(sum(1, &[(1, &x), (1, &c)]));
    let whole = half(sum(0, &[(2, &x), (1, &c)]));
    let nested = half(sum(1, &[(1, &x), (1, &whole)]));
    let double = half(sum(0, &[(1, &single)]));
    for quotients in [vec![&single], vec![&nested], vec![&single, &whole, &nested]] {
        let mut bounds = vec![sum(-6, &[(-1, &x)]), sum(-6, &[(1, &x)])];
        for quotient in quotients {
            bounds.push(sum(-1, &[(1, quotient), (-1, &c)]));
            bounds.push(sum(-1, &[(-2, quotient), (1, &x)]));
        }
        let before = at_most_zero(bounds);
        let entries = elimination.project(before.clone(), "x").unwrap();
        for (x, c) in (-9i64..9).flat_map(|x| (-4..4).map(move |c| (x, c))) {
            let modulus = entries.len() as i64;
            let split = entries[x.rem_euclid(modulus) as usize]
                .split
                .as_ref()
                .unwrap();
            let there = BTreeMap::from([("c", c), (split.fresh.as_str(), x.div_euclid(modulus))]);
            assert_eq!(
                holds(&elimination, &split.transformed, &there),
                holds(&elimination, &before, &BTreeMap::from([("x", x), ("c", c)])),
                "x={x} c={c}"
            );
        }
        elimination
            .verify_projected(&before, &entries, "x")
            .unwrap();
    }
    // A quotient of a quotient splits into the nested quotient's cases.
    let before = at_most_zero(vec![sum(0, &[(1, &double)])]);
    let entries = elimination.project(before.clone(), "x").unwrap();
    for x in -9i64..9 {
        let modulus = entries.len() as i64;
        let split = entries[x.rem_euclid(modulus) as usize]
            .split
            .as_ref()
            .unwrap();
        let there = BTreeMap::from([("c", 1), (split.fresh.as_str(), x.div_euclid(modulus))]);
        assert_eq!(
            holds(&elimination, &split.transformed, &there),
            holds(&elimination, &before, &BTreeMap::from([("x", x), ("c", 1)])),
            "x={x}"
        );
    }
    elimination
        .verify_projected(&before, &entries, "x")
        .unwrap();
}

#[test]
fn residue_checks_reject_changed_cases() {
    let mut elimination = integer_elimination();
    let [x, c] = ["x", "c"].map(|name| {
        elimination
            .atom(Expression::Variable(name.into(), Ty::Integer))
            .unwrap()
    });
    let half = elimination
        .floor(sum(0, &[(1, &x), (1, &c)]), Rational::from(2))
        .unwrap();
    let before = at_most_zero(vec![sum(0, &[(-1, &x)]), sum(0, &[(1, &half), (-1, &c)])]);
    let changes: [fn(&mut Vec<Projected>); 8] = [
        |_| {},
        |entries| drop(entries.pop()),
        |entries| entries.swap(0, 1),
        |entries| entries.clear(),
        |entries| entries[1].clause = None,
        |entries| entries[1].split = None,
        |entries| {
            let split = entries[1].split.as_mut().unwrap();
            split.transformed.bounds[0].value.constant -= 1;
        },
        |entries| {
            // A wrong quotient, used consistently by the case it belongs to.
            let split = entries[1].split.as_mut().unwrap();
            for quotient in split.quotients.values_mut() {
                quotient.constant += 1;
            }
            split.transformed.bounds[1].value.constant += 1;
        },
    ];
    for (id, change) in changes.into_iter().enumerate() {
        let mut entries = elimination.project(before.clone(), "x").unwrap();
        assert_eq!(entries.len(), 2);
        change(&mut entries);
        assert_eq!(
            elimination.verify_projected(&before, &entries, "x").is_ok(),
            id == 0,
            "change {id}"
        );
    }
}

#[test]
fn a_local_integer_tuple_must_satisfy_the_parameter_constraint() {
    // The local equalities force x = 2 and y = -1. A parameter
    // remainder of 1 defeats the proposed tuple.
    for (limit, expected) in [(2, ScriptAnswer::Unsat), (1, ScriptAnswer::Sat)] {
        let body = format!(
            "(declare-const c Int)
             (assert (>= (mod c 11) {limit}))
             (assert (not (exists ((x Int) (y Int))
               (and (= x 2) (= (+ x y) 1)
                    (<= x (mod c 11))))))"
        );
        assert_eq!(answer("QF_NIA", &body), Some(expected), "{body}");
    }
}

#[test]
fn guarded_real_products_require_the_correct_signs_and_coefficients() {
    let prefix = "(declare-const a Real)(declare-const b Real)
        (declare-const c Real)(declare-const d Real)";
    for (guard, claim, valid) in [
        (
            "(and (<= a b) (<= c d) (>= a 0) (>= d 0))",
            "(<= (* a c) (* b d))",
            true,
        ),
        (
            "(and (<= a b) (<= c d) (>= a 0) (>= d 0))",
            "(or (<= (* a c) (* b d)) (= (/ (* (+ a b) (+ a b)) d) 0))",
            true,
        ),
        (
            "(and (<= a b) (<= c d) (>= a 0) (= d 0))",
            "(and (<= (* a c) (* b d)) (= (/ a d) 0))",
            false,
        ),
        (
            "(and (<= a b) (<= c d) (>= d 0))",
            "(<= (* a c) (* b d))",
            false,
        ),
        (
            "(and (<= a b) (<= c d) (>= a 0))",
            "(<= (* a c) (* b d))",
            false,
        ),
        (
            "(and (>= a 0) (>= (+ (* a b) c) 0))",
            "(>= (+ (* b (* a a)) (* c a)) 0)",
            true,
        ),
        (
            "(and (>= a 0) (>= (+ (* a b) c) 0))",
            "(>= (* (/ 1 2) (+ (* b (* a a)) (* c a))) 0)",
            true,
        ),
        (
            "(and (>= a 0) (>= (+ (* a b) c) 0))",
            "(>= (+ (* b (* a a)) (* (* 2 c) a)) 0)",
            false,
        ),
    ] {
        let query = format!(
            "{prefix}(assert (not (exists ((t Real))
            (=> {guard} (and (= t a) {claim})))))"
        );
        let actual = answer("QF_NRA", &query);
        assert_eq!(actual == Some(ScriptAnswer::Unsat), valid, "{query}");
    }
}

#[test]
fn a_candidate_witness_must_work_under_all_guard_assignments() {
    let counterexample = "(declare-const c Real)(assert (>= c 0))(assert (not (exists ((x Real)) (= (+ (* x x) 1) c))))";
    assert_ne!(answer("QF_NRA", counterexample), Some(ScriptAnswer::Unsat));
    let theorem = "(declare-const c Real)(assert (not (exists ((x Real)) (= (* x c) (* c c)))))";
    assert_eq!(answer("QF_NRA", theorem), Some(ScriptAnswer::Unsat));
    let contingent = "(declare-const c Int)(assert (>= c 0))(assert (not (exists ((x Int)) (and (= x 1) (= x c)))))";
    assert_ne!(answer("QF_NIA", contingent), Some(ScriptAnswer::Unsat));
}
