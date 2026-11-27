use std::rc::Rc;

use super::super::lowering::pipe::{read_integer, Parsed};
use super::super::lowering::{bind_integer, Bound, Unbound};
use super::super::model::RealSyntaxLogic;
use super::tests::{prepare, script};
use super::*;
use crate::certify::real_eval::RealEvalValue;
use crate::engine::lra::atoms::Expression;
use crate::engine::theory::lra::problem::Problem;
use crate::query::CheckLimits;

/// Scripts over the declared x, y, z (Int) and b, c, d (Bool) that use every operator of the integer lane.
const FAITHFUL: &[&str] = &[
    "(assert (= (+ x (* 2 y) (- z) (- x y z) (* y 3 (- 1))) 7))",
    "(assert (< (div x 3) (div x 2 5) (mod (+ x y) 4) (abs (- y 7))))",
    "(assert ((_ divisible 6) (- x y)))(assert (<= (- x y) 3))",
    "(assert (>= (ite b x (+ y 1)) (ite (> x y) 3 z)))(assert (<= (abs x) (* (- 3) y)))",
    "(assert (distinct x y z))(assert (= b (xor c d) (not b)))(assert (distinct b c))",
    "(assert (=> b c d))(assert (or (and b c) (ite d b c) false))(assert (= (> x 1) b))",
    "(assert (> (div (- x) (- 4)) (mod x (- 3))))(assert (= (- 5) (* x 0) (div 7 (- 2)) (mod (- 7) 2)))",
    "(assert (= x (div y 2)))(assert (= z (div y 2)))(assert (= (div y 2) (mod y 2)))",
    "(define-fun k () Int 5)(define-fun f ((a Int) (p Bool)) Int (ite p (div a 2) a))(assert (! (let ((u (+ x 1)) (x y)) (< (f u b) (+ x k))) :named n))",
    "(assert (let ((u (and b c)) (w (or c (< x 0)))) (and u (or u w) (and (and b c) u) (or (or b c) w) (and u d u))))(assert (< (- (- (- x 1) y) (- (- y))) (+ (+ x (+ y 1)) (- x))))",
];

fn control() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

fn problem(prepared: &pipe::Prepared) -> Problem {
    let control = control();
    let mut meter = Meter {
        control: &control,
        used: 0,
        bound: usize::MAX,
        bits: usize::MAX,
    };
    backend::problem(&prepared.lowered, &mut meter).unwrap()
}

fn read(body: &str) -> Parsed {
    read_integer(
        &mut script(body).as_bytes(),
        &control(),
        RealSyntaxLogic::QfLia,
    )
    .unwrap()
}

fn binding(prepared: &pipe::Prepared, problem: &Problem, parsed: &Parsed) -> Result<(), Unbound> {
    bind_integer(
        parsed,
        &prepared.lowered,
        &prepared.originals.symbols,
        problem,
        &control(),
    )
    .map(|_| ())
}

fn bound(body: &str) -> (Parsed, Bound) {
    let prepared = prepare(body);
    let parsed = read(body);
    let bound = bind_integer(
        &parsed,
        &prepared.lowered,
        &prepared.originals.symbols,
        &problem(&prepared),
        &control(),
    )
    .unwrap_or_else(|unbound| panic!("{body}: {unbound:?}"));
    (parsed, bound)
}

#[test]
fn every_faithfully_lowered_integer_operator_binds_to_its_assertion_as_read() {
    for body in FAITHFUL {
        bound(body);
    }
}

/// Assertion pairs that differ in meaning: each lowered side must not bind to the other's reading.
const DIFFERENT: &[(&str, &str)] = &[
    ("(< x y)", "(<= x y)"),
    ("(> x y)", "(>= x y)"),
    ("(<= (- x y) 0)", "(<= (- y x) 0)"),
    ("(= (div x 2) y)", "(= (div x 3) y)"),
    ("(= (div x 2) y)", "(= (mod x 2) y)"),
    ("(= (div x 2 3) y)", "(= (div x 2) y)"),
    ("(= (+ x y z) 0)", "(= (+ x y) 0)"),
    ("(= (* 2 x) y)", "(= (* 3 x) y)"),
    ("(= (ite b x y) z)", "(= (ite b y x) z)"),
    ("(= (abs x) y)", "(= x y)"),
    ("((_ divisible 3) x)", "((_ divisible 2) x)"),
    ("(distinct x y z)", "(distinct x y)"),
    ("(< x y z)", "(< x y)"),
    ("(= b c)", "(xor b c)"),
    ("(=> b c)", "(=> c b)"),
    ("(ite b c d)", "(ite b d c)"),
    ("(< x 0)", "(< y 0)"),
];

#[test]
fn integer_assertions_of_another_meaning_never_bind() {
    for (first, second) in DIFFERENT {
        for (lowered_side, read_side) in [(first, second), (second, first)] {
            let prepared = prepare(&format!("(assert {lowered_side})"));
            let problem = problem(&prepared);
            let parsed = read(&format!("(assert {read_side})"));
            assert_eq!(
                binding(&prepared, &problem, &parsed),
                Err(Unbound::Assertion(0)),
                "{lowered_side} read as {read_side}"
            );
        }
    }
}

#[test]
fn a_backend_row_dropped_or_added_is_refused() {
    let body = "(assert (= (div x 3) y))(assert (= (ite b x 1) z))(assert c)";
    let prepared = prepare(body);
    let parsed = read(body);
    let faithful = problem(&prepared);
    assert_eq!(binding(&prepared, &faithful, &parsed), Ok(()));
    // Every row besides the roots: three per quotient, two per ite value, two per proxy.
    let first = prepared.lowered.input.assertions.len() - prepared.lowered.original_roots.len();
    let rows: Vec<usize> = (0..faithful.assertions.len())
        .filter(|position| !(first..first + 3).contains(position))
        .collect();
    assert_eq!(rows.len(), 3 + 2 + 2 * 2);
    for &dropped in &rows {
        let mut problem = problem(&prepared);
        let other = rows.iter().copied().find(|&row| row != dropped).unwrap();
        problem.assertions[dropped] = problem.assertions[other];
        assert_eq!(
            binding(&prepared, &problem, &parsed),
            Err(Unbound::Definitions),
            "row {dropped} replaced"
        );
    }
    let mut extra = problem(&prepared);
    extra.assertions.push(extra.assertions[first]);
    assert_eq!(
        binding(&prepared, &extra, &parsed),
        Err(Unbound::Definitions)
    );
}

#[test]
fn claims_that_do_not_hold_together_are_refused() {
    let body = "(assert (= (div x 3) y))";
    let parsed = read(body);
    let mut prepared = prepare(body);
    let problem = problem(&prepared);
    let quotient = prepared
        .lowered
        .claims
        .iter()
        .position(|claim| matches!(claim, Claim::Quotient(..)))
        .unwrap();
    prepared.lowered.claims.swap(quotient, quotient + 1);
    assert!(matches!(
        binding(&prepared, &problem, &parsed),
        Err(Unbound::Lowered(_))
    ));
    let mut prepared = prepare(body);
    prepared.lowered.claims.pop();
    assert!(matches!(
        binding(&prepared, &problem, &parsed),
        Err(Unbound::Lowered(_))
    ));
    // A remainder of another numerator than its quotient's.
    let mut prepared = prepare(body);
    let Claim::Quotient(numerator, divisor) = prepared.lowered.claims[quotient].clone() else {
        unreachable!("found above")
    };
    let other = Expression {
        terms: numerator.terms,
        constant: numerator.constant.add(&q(1)),
    };
    prepared.lowered.claims[quotient + 1] = Claim::Remainder(other, divisor);
    assert!(matches!(
        binding(&prepared, &problem, &parsed),
        Err(Unbound::Lowered(_))
    ));
    // A variable claimed through a node that reads the variable itself.
    let mut prepared = prepare(body);
    let root = prepared.lowered.original_roots[0];
    prepared.lowered.claims[0] = Claim::Ite(root, constant(q(0)), constant(q(1)));
    assert!(matches!(
        binding(&prepared, &problem, &parsed),
        Err(Unbound::Lowered(_))
    ));
    let prepared = prepare(body);
    assert_eq!(
        binding(
            &prepared,
            &problem,
            &read("(assert (= (div x 3) y))(assert b)")
        ),
        Err(Unbound::Count {
            read: 2,
            lowered: 1
        })
    );
}

#[test]
fn a_model_is_judged_on_the_integer_assertions_as_read() {
    let body =
        "(assert (= (mod x 3) 1))(assert (> (div x 3) 1))(assert (or b (< x 0)))(assert (= x 7))";
    let row = run(
        &mut script(body).as_bytes(),
        "input.smt2",
        RealSyntaxLogic::QfLia,
        Rc::new(control()),
        Limits::corpus(),
    );
    assert_eq!(row.outcome, Outcome::CheckedSat);
    let model = row.model.unwrap();
    let (parsed, binding) = bound(body);
    assert_eq!(binding.falsified(&parsed, &model), Ok(None));
    let mut wrong = model.clone();
    let slots: Vec<(String, usize)> = wrong
        .symbols
        .iter()
        .zip(wrong.symbol_values.iter())
        .map(|(symbol, value)| (symbol.name.clone(), value.unwrap() as usize))
        .collect();
    for (name, slot) in slots {
        match name.as_str() {
            // (mod 5 3) is 2, so the first assertion fails at x = 5.
            "x" => wrong.values[slot] = RealEvalValue::Int(5.into()),
            "b" => wrong.values[slot] = RealEvalValue::Boolean(false),
            _ => {}
        }
    }
    assert_eq!(binding.falsified(&parsed, &wrong), Ok(Some(0)));
    assert!(pipe::judged(&binding, &parsed, model).is_ok());
    assert!(matches!(
        pipe::judged(&binding, &parsed, wrong),
        Err(Outcome::Defect(_))
    ));
}

#[test]
fn a_proxy_atom_other_than_equal_to_one_is_not_its_constant() {
    let body = "(assert b)";
    let prepared = prepare(body);
    let parsed = read(body);
    let mut problem = problem(&prepared);
    assert_eq!(binding(&prepared, &problem, &parsed), Ok(()));
    let integers = prepared.lowered.input.integer_variables;
    let proxy = problem
        .atoms
        .iter()
        .position(|atom| {
            atom.relation == crate::engine::lra::atoms::Relation::Equal
                && atom.left.terms.len() == 1
                && atom.left.terms[0].0 >= integers
        })
        .unwrap();
    problem.atoms[proxy].right.constant = q(0);
    assert_eq!(
        binding(&prepared, &problem, &parsed),
        Err(Unbound::Assertion(0))
    );
}

#[test]
fn a_long_conjunction_binds_within_the_work_budget() {
    // The backend states it as a chain of 19,999 binary conjunctions.
    let conjuncts: String = (0..20_000)
        .map(|bound| format!(" (<= x {bound})"))
        .collect();
    bound(&format!("(assert (and{conjuncts}))"));
}

#[test]
fn a_chain_claim_that_does_not_rebuild_its_node_is_refused() {
    let body = "(assert (and b c (< x 0) d))";
    let parsed = read(body);
    let faithful = prepare(body);
    let problem = problem(&faithful);
    assert_eq!(binding(&faithful, &problem, &parsed), Ok(()));
    let tampered: [fn(&mut Chain); 5] = [
        |chain| {
            chain.members.remove(1);
        },
        |chain| chain.members[1] = chain.members[0],
        |chain| chain.members.swap(0, 2),
        |chain| chain.conjunction = false,
        |chain| chain.head = chain.members[3],
    ];
    for tamper in tampered {
        let mut prepared = prepare(body);
        let chain = prepared.lowered.chains.last_mut().unwrap();
        assert_eq!(chain.members.len(), 4);
        tamper(chain);
        assert!(matches!(
            binding(&prepared, &problem, &parsed),
            Err(Unbound::Lowered(_))
        ));
    }
    let mut unclaimed = prepare(body);
    unclaimed.lowered.chains.clear();
    assert_eq!(
        binding(&unclaimed, &problem, &parsed),
        Err(Unbound::Assertion(0))
    );
}

#[test]
fn fractional_auxiliary_integer_claim_is_refused() {
    use crate::engine::theory::lra::integer_join::{check_integer_default, JoinAnswer};
    let body = "(assert (= x 1))";
    let mut prepared = prepare(body);
    assert_eq!(prepared.lowered.input.integer_variables, 1);
    let half = Expression {
        terms: vec![(0, q(1).div(&q(2)).unwrap())],
        constant: q(0),
    };
    let root = prepared.lowered.original_roots[0];
    prepared
        .lowered
        .claims
        .push(Claim::Ite(root, half.clone(), half.clone()));
    prepared.lowered.input.integer_variables += 1;
    let atom = prepared.lowered.input.atoms.len();
    prepared.lowered.input.atoms.push((
        Expression {
            terms: vec![(1, q(1))],
            constant: q(0),
        },
        crate::engine::lra::atoms::Relation::Equal,
        half,
    ));
    let value = prepared.lowered.input.nodes.len();
    prepared.lowered.input.nodes.push(Boolean::Atom(atom));
    let negated = prepared.lowered.input.nodes.len();
    prepared.lowered.input.nodes.push(Boolean::Not(root));
    let then = prepared.lowered.input.nodes.len();
    prepared
        .lowered
        .input
        .nodes
        .push(Boolean::Implies(root, value));
    let otherwise = prepared.lowered.input.nodes.len();
    prepared
        .lowered
        .input
        .nodes
        .push(Boolean::Implies(negated, value));
    prepared.lowered.input.assertions.extend([then, otherwise]);
    prepared
        .lowered
        .sources
        .extend([RowSource::Definition, RowSource::Definition]);
    let problem = problem(&prepared);
    let result = check_integer_default(&problem, Rc::new(control()), 100, 100_000);
    assert!(
        matches!(result.answer, JoinAnswer::DefaultUnsat),
        "backend: {:?}",
        result.answer
    );
    let admission = binding(&prepared, &problem, &read(body));
    assert!(
        admission.is_err(),
        "The SAT original x=1 acquired an UNSAT integer definition: {admission:?}"
    );
}

#[test]
fn integer_auxiliary_claims_reject_fractional_coefficients_and_constants() {
    for kind in 0..4 {
        for constant in [false, true] {
            let body = if kind < 2 {
                "(assert (= (ite b x y) z))"
            } else {
                "(assert (= (div x 3) y))"
            };
            let mut prepared = prepare(body);
            let half = q(1).div(&q(2)).unwrap();
            let claim = prepared
                .lowered
                .claims
                .iter_mut()
                .find(|claim| match claim {
                    Claim::Ite(..) => kind < 2,
                    Claim::Quotient(..) => kind == 2,
                    Claim::Remainder(..) => kind == 3,
                    _ => false,
                })
                .unwrap();
            let expression = match claim {
                Claim::Ite(_, then, _) if kind == 0 => then,
                Claim::Ite(_, _, otherwise) => otherwise,
                Claim::Quotient(numerator, _) | Claim::Remainder(numerator, _) => numerator,
                _ => unreachable!(),
            };
            if constant {
                expression.constant = half;
            } else {
                expression.terms[0].1 = half;
            }
            let result = binding(&prepared, &problem(&prepared), &read(body));
            assert!(
                matches!(result, Err(Unbound::Lowered(ref detail))
                if detail.contains("fractional integer claim expression")),
                "{kind}/{constant}: {result:?}"
            );
        }
    }
}

#[test]
fn integral_ite_claim_binds_after_fractional_terms_cancel() {
    let body = "(assert (= (ite b (+ (* 2 x) 1) y) z))";
    let mut prepared = prepare(body);
    let Claim::Ite(_, then, _) = prepared
        .lowered
        .claims
        .iter_mut()
        .find(|claim| matches!(claim, Claim::Ite(..)))
        .unwrap()
    else {
        unreachable!()
    };
    let (variable, coefficient) = then.terms[0].clone();
    let part = coefficient.div(&q(4)).unwrap();
    then.terms = vec![
        (variable, part.clone()),
        (variable, part.clone()),
        (variable, part.clone()),
        (variable, part),
    ];
    assert_eq!(binding(&prepared, &problem(&prepared), &read(body)), Ok(()));
    let row = pipe::run(
        &mut script(body).as_bytes(),
        "test",
        RealSyntaxLogic::QfLia,
        Rc::new(control()),
        pipe::Limits::corpus(),
    );
    assert_eq!(row.outcome, pipe::Outcome::CheckedSat);
}

#[test]
#[ignore]
fn integer_binding_of_file() {
    let path = std::env::var("INTEGER_BINDING_INPUT").expect("input path");
    let bytes = std::fs::read(path).unwrap();
    let logic = match std::env::var("INTEGER_BINDING_LOGIC").as_deref() {
        Ok("QF_IDL") => RealSyntaxLogic::QfIdl,
        _ => RealSyntaxLogic::QfLia,
    };
    let control = control();
    let limits = pipe::Limits::corpus();
    let mut meter = Meter {
        control: &control,
        used: 0,
        bound: limits.work,
        bits: limits.bits,
    };
    match pipe::prepare(&mut bytes.as_slice(), "binding", logic, &mut meter) {
        Ok(prepared) => {
            let problem = backend::problem(&prepared.lowered, &mut meter).unwrap();
            let result = pipe::bound(
                &bytes,
                logic,
                &prepared.originals,
                &prepared.lowered,
                &problem,
                &control,
            )
            .map(|_| ());
            println!("BINDING_RESULT {result:?}");
        }
        Err((outcome, _, _)) => println!("BINDING_PREPARATION {outcome:?}"),
    }
}
