use super::*;
use crate::engine::theory::lra::join::policy_test;
use crate::query::CheckLimits;

fn control() -> Rc<CheckControl> {
    Rc::new(CheckControl::new(&CheckLimits::default()))
}

#[test]
fn wide_trigger_background_leaves_work_for_checked_counterexamples() {
    let width = 128;
    let binders = (0..width)
        .map(|i| format!("(x{i} U)"))
        .collect::<Vec<_>>()
        .join(" ");
    let arguments = (0..width)
        .map(|i| format!("x{i}"))
        .collect::<Vec<_>>()
        .join(" ");
    let values = (0..width)
        .map(|i| format!("a{i}"))
        .collect::<Vec<_>>()
        .join(" ");
    let fields = (0..width)
        .map(|i| format!("(=> (bounded x{i}) (= (at row {i}) x{i}))"))
        .collect::<Vec<_>>()
        .join(" ");
    let mut source = format!(
        "(set-logic QF_UFLIA)(declare-sort U 0)(declare-sort Table 0)
         (declare-fun bounded (U) Bool)(declare-fun at (Table Int) U)
         (declare-fun pack ({}) Table)(declare-const table Table)",
        vec!["U"; width].join(" "),
    );
    for i in 0..width {
        source.push_str(&format!("(declare-const a{i} U)"));
    }
    source.push_str(&format!(
        "(assert (forall ({binders})
            (let ((row (pack {arguments}))) (and {fields}))))
         (assert (= table (pack {values})))"
    ));
    let query = |bound| {
        format!(
            "{source}(assert (not (forall ((x Int) (y Int))
                (=> (= x 0) (=> (= y (+ x 1)) (> y {bound}))))))"
        )
    };
    let impossible = query(0);
    let receipt = check(&impossible, true, Rc::new(control().within_work(1 << 20)))
        .unwrap()
        .expect("the arithmetic counterexample is contradictory");
    assert!(receipt.matches(&impossible));
    let satisfiable = query(1);
    assert!(!receipt.matches(&satisfiable));
    match check(&satisfiable, true, Rc::new(control().within_work(1 << 20))) {
        Ok(None) => {}
        Err(reason) => assert!(reason.contains("ResourceExhausted(Steps)"), "{reason}"),
        Ok(Some(_)) => panic!("the satisfiable neighbor was refuted"),
    }
}

struct Restore(u8);
impl Drop for Restore {
    fn drop(&mut self) {
        PRODUCER_FAILURE.with(|slot| slot.set(self.0));
    }
}

#[test]
fn uf_adapters_and_integer_proposals_keep_the_old_policy() {
    for (source, integer) in [
        (
            "(set-logic QF_LRA)(declare-const a Real)(assert (> a 0))",
            false,
        ),
        (
            "(set-logic QF_LIA)(declare-const a Int)(assert (> a 0))",
            true,
        ),
    ] {
        let ((answer, _), policies, _) = policy_test::record(None, 16_000_000, || {
            // The UF adapter prints a QF_LRA header too.
            decide(source, integer, control(), false).unwrap()
        });
        assert_eq!(answer, ScriptAnswer::Sat);
        assert!(policies.iter().all(|p| !p.bounded && !p.propagation));
    }
    for (logic, body) in [
        (
            "UFLRA",
            "(declare-fun f (Real) Real)(assert (forall ((x Real)) (= (f x) x)))",
        ),
        ("LIA", "(assert (forall ((x Int)) (= x x)))"),
        ("NRA", "(assert (forall ((x Real)) (= (* x x) (* x x))))"),
    ] {
        let mut script = ArithmeticScript::new(logic).unwrap();
        for form in read(body).unwrap() {
            script.command(Syntax::from_tree(&form).root());
        }
        let (_, policies, _) =
            policy_test::record(None, 16_000_000, || script.check_for_core(control()));
        assert!(policies.iter().all(|p| !p.propagation), "{logic}");
        if logic == "UFLRA" {
            assert!(!policies.is_empty(), "{logic}");
        }
    }
    let (_, policies, _) = policy_test::record(None, 16_000_000, || {
        ArithmeticScript::refute_projection(
            "(set-logic QF_LIA)(assert (forall ((x Int)) (> x 0)))",
            true,
            control(),
        )
        .unwrap()
    });
    assert!(policies.iter().all(|p| !p.propagation));
}

#[test]
fn a_false_producer_refutation_cannot_pass_the_independent_checker() {
    let source =
        "(set-logic QF_LRA)(declare-const a Real)(assert (forall ((y Real)) (=> (= y a) (= y 5))))";
    let _restore = Restore(PRODUCER_FAILURE.with(|slot| slot.replace(7)));
    assert!(check(source, false, control()).unwrap().is_none());
    assert_eq!(PRODUCER_FAILURE.with(|slot| slot.get()), 0);
    PRODUCER_FAILURE.with(|slot| slot.set(7));
    let mut script = ArithmeticScript::new("LRA").unwrap();
    for form in read(source).unwrap() {
        script.command(Syntax::from_tree(&form).root());
    }
    assert!(matches!(
        script.check_for_core(control()).answer,
        ScriptAnswer::Sat | ScriptAnswer::Unknown(_)
    ));
    assert_eq!(PRODUCER_FAILURE.with(|slot| slot.get()), 0);
    let control = control();
    let mut transport = Transport::capture(source, false, &control).unwrap();
    let lowering = Lowering::of_query(&transport.snapshot).unwrap();
    transport.snapshot = transport
        .session
        .prepare_query(&[], CheckLimits::default())
        .unwrap();
    let steps = lowering
        .certificate_with(&transport.snapshot, checker::NODE_BUDGET as u64, &control)
        .unwrap();
    let (receipt, policies, _) = policy_test::record(None, 16_000_000, || {
        checker::check(&transport, steps, control).unwrap()
    });
    assert!(receipt.is_none());
    assert!(!policies.is_empty());
    assert!(policies.iter().all(|p| !p.bounded && !p.propagation));
}

#[test]
fn a_false_producer_model_cannot_become_a_sat_receipt() {
    let source = "(set-logic QF_LRA)(declare-const a Real)(assert (forall ((y Real)) (=> (> y a) (> y 0))))(assert (< a 0))";
    let _restore = Restore(PRODUCER_FAILURE.with(|slot| slot.replace(8)));
    let mut script = ArithmeticScript::new("LRA").unwrap();
    for form in read(source).unwrap() {
        script.command(Syntax::from_tree(&form).root());
    }
    let result = script.check_for_core(control());
    assert_ne!(result.answer, ScriptAnswer::Sat);
    assert_eq!(PRODUCER_FAILURE.with(|slot| slot.get()), 0);
}
