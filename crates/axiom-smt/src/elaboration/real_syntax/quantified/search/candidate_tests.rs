use super::*;
use crate::engine::theory::lra::join::policy_test;
use crate::query::CheckLimits;

fn control() -> Rc<CheckControl> {
    Rc::new(CheckControl::new(&CheckLimits::default()))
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
