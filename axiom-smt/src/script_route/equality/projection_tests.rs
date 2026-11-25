use super::*;
use crate::query::CancellationToken;
use crate::reader::{FormReader, ReadOutcome};

fn control() -> Rc<CheckControl> {
    Rc::new(CheckControl::new(&CheckLimits::default()))
}

fn commands(driver: &mut Driver, text: &str) {
    let mut reader = FormReader::new("equality projection");
    reader.feed(text.as_bytes()).unwrap();
    reader.finish();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        driver.command(form, &control()).unwrap();
    }
}

fn deep_definition() -> String {
    format!(
        "(define-fun unused () Bool {}true{})",
        "(and true ".repeat(256),
        ")".repeat(256),
    )
}

fn driver(body: &str) -> Driver {
    let mut driver = Driver::new("AUFBVDTNIRA").unwrap();
    commands(&mut driver, &deep_definition());
    commands(&mut driver, body);
    driver
}

#[test]
fn projection_preserves_non_depth_input_refusals() {
    for text in [
        "(define-fun unused () Bool 0)(assert false)",
        "(define-fun unused () Bool (unknown_operation))(assert false)",
    ] {
        let mut driver = Driver::new("AUFBVDTNIRA").unwrap();
        commands(&mut driver, text);
        assert!(driver.prepare(&control()).is_err(), "{text}");
    }
}

#[test]
fn projection_retains_live_deep_definitions_and_invalid_live_commands() {
    for body in [
        "(assert unused)",
        "(define-fun live () Bool unused)(assert live)",
        "(declare-const bad (_ BitVec 0))(assert false)",
        "(assert (not true false))(assert false)",
    ] {
        let driver = driver(body);
        assert!(driver.prepare(&control()).is_err(), "{body}");
    }
}

#[test]
fn projection_observes_cancellation_before_retrying() {
    let driver = driver("(assert false)");
    let token = CancellationToken::new();
    token.cancel();
    let stopped = CheckControl::new(&CheckLimits {
        cancellation: Some(token),
        ..CheckLimits::default()
    });
    assert!(driver
        .prepare(&stopped)
        .err()
        .unwrap()
        .contains("Cancelled"));
}

#[cfg(feature = "certify")]
#[test]
fn checked_definition_projection_refutes_only_retained_assertions() {
    for (body, expected) in [
        (
            "(declare-fun p (Int) Bool)(declare-const a Int)
            (assert (forall ((x Int)) (p x)))(assert (not (p a)))",
            Decision::Unsat,
        ),
        (
            "(declare-fun p (Int) Bool)(declare-const a Int)
            (assert (forall ((x Int)) (or (p x) (not (p x)))))
            (assert (not (p a)))",
            Decision::Unknown,
        ),
    ] {
        let mut driver = driver(body);
        assert_eq!(
            source::capture(
                driver.owner.clone(),
                driver.revision,
                &driver.logic,
                &driver.levels,
                &control(),
            )
            .err(),
            Some("term expansion depth exceeded".into())
        );
        let before = driver.levels.iter().map(Vec::len).collect::<Vec<_>>();
        assert!(driver.prepare(&control()).is_ok());
        assert_eq!(driver.check(control()).unwrap(), expected);
        assert_eq!(
            driver.levels.iter().map(Vec::len).collect::<Vec<_>>(),
            before
        );
    }
}

#[cfg(feature = "certify")]
#[test]
fn projection_receipts_follow_scopes_and_assumptions() {
    let mut driver = driver(
        "(declare-fun p (Int) Bool)(declare-const a Int)(declare-const q Bool)
        (assert (forall ((x Int)) (not (p x))))
        (assert (=> q (p a)))",
    );
    assert_eq!(driver.check(control()).unwrap(), Decision::Unknown);
    driver.push(Some(1)).unwrap().unwrap();
    commands(&mut driver, "(assert q)");
    assert_eq!(driver.check(control()).unwrap(), Decision::Unsat);
    driver.pop(Some(1)).unwrap().unwrap();
    assert_eq!(driver.check(control()).unwrap(), Decision::Unknown);
    let mut reader = FormReader::new("projection assumptions");
    reader.feed(b"(check-sat-assuming (q))").unwrap();
    reader.finish();
    let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
        panic!("a check with an assumption");
    };
    assert_eq!(
        driver.check_assuming(form, control()).unwrap().unwrap(),
        Decision::Unsat
    );
    assert_eq!(driver.check(control()).unwrap(), Decision::Unknown);
}

#[cfg(feature = "certify")]
#[test]
fn projected_core_replay_checks_the_original_names() {
    let mut driver = driver(
        "(declare-fun p (Int) Bool)(declare-const a Int)
        (assert (! (forall ((x Int)) (p x)) :named all))
        (assert (! (not (p a)) :named counter))",
    );
    assert_eq!(driver.check(control()).unwrap(), Decision::Unsat);
    let forms = driver.levels.iter().flatten().cloned().collect::<Vec<_>>();
    let names = super::super::named_core::names(&forms);
    assert_eq!(
        driver
            .publish_core(
                &forms,
                &names,
                vec!["all".into(), "counter".into()],
                &control()
            )
            .unwrap(),
        ["all", "counter"]
    );
    for candidate in [vec!["all".into()], vec!["counter".into()]] {
        assert!(driver
            .publish_core(&forms, &names, candidate, &control())
            .is_err());
    }
    assert_eq!(
        driver
            .core_with_runtime(&CheckLimits::default(), None)
            .unwrap()
            .unwrap(),
        ["all", "counter"]
    );
}
