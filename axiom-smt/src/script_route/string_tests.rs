use super::*;
use crate::reader::{ReadOutcome, SExprReader, Syntax};

fn forms(text: &str) -> Vec<SExpr> {
    let mut reader = SExprReader::new("strings-core-test");
    reader.feed(text.as_bytes()).unwrap();
    reader.finish();
    let mut result = Vec::new();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        result.push(form);
    }
    result
}

fn checked() -> Driver {
    let mut driver = Driver::with_cores("QF_S").unwrap();
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    for form in forms("(assert (! false :named essential))(assert (! true :named spare))") {
        driver
            .command(Syntax::from_tree(&form).root(), &control)
            .unwrap();
    }
    assert_eq!(driver.check(control).unwrap(), Decision::Unsat);
    driver
}

#[test]
fn string_core_peel_round_trip_rejects_an_altered_body_or_command() {
    let original = forms("(assert (! false :named |core name|))")
        .pop()
        .unwrap();
    let stripped = peel(&original).unwrap();
    assert!(same_form(&stripped, &forms("(assert false)")[0]));
    assert!(round_trip(&original, &stripped).is_ok());
    assert!(round_trip(&original, &forms("(assert true)")[0]).is_err());
    assert!(round_trip(&original, &forms("(define-fun f () Bool false)")[0]).is_err());
    let mut unpeeled = StringScript::default();
    unpeeled.command_read(&original);
    assert!(matches!(
        unpeeled.check(&Rc::new(CheckControl::new(&CheckLimits::default()))),
        Ok(ScriptAnswer::Unknown(_))
    ));
    assert_eq!(
        replay(
            &[&original],
            Rc::new(CheckControl::new(&CheckLimits::default())),
            named_core::ProbePhase::Final
        ),
        named_core::Probe::CheckedUnsat
    );
    for source in [
        "(assert (! false))",
        "(assert (! false :named a :other b))",
        "(assert (! false :named a :named b))",
    ] {
        assert!(peel(&forms(source)[0]).is_err(), "{source}");
    }
}

#[test]
fn string_core_failed_independent_final_replay_releases_only_the_original_full_list() {
    for refusal in [named_core::Probe::Sat, named_core::Probe::Inconclusive] {
        let driver = checked();
        let mut saw_final = false;
        let names = driver
            .core
            .as_ref()
            .unwrap()
            .release(&CheckLimits::default(), None, |forms, control, phase| {
                if phase == named_core::ProbePhase::Final {
                    saw_final = true;
                    refusal
                } else {
                    replay(forms, control, phase)
                }
            })
            .unwrap();
        assert!(saw_final);
        assert_eq!(names, ["essential", "spare"]);
    }
}

#[test]
fn string_core_a_stopped_fresh_check_retires_the_original_receipt() {
    let mut driver = checked();
    let control = Rc::new(CheckControl::new(&CheckLimits {
        timeout: Some(Duration::ZERO),
        ..CheckLimits::default()
    }));
    assert_eq!(driver.check(control).unwrap(), Decision::Unknown);
    assert!(driver.core(&CheckLimits::default()).unwrap().is_err());
}

#[test]
fn string_core_memory_stop_reaches_each_probe_and_keeps_the_checked_full_list() {
    let mut driver = checked();
    let governor = crate::__runtime::MemoryGovernor::with_pressure_reader(
        crate::__runtime::AccountingScope::ProcessOnly,
        || Ok(true),
    )
    .unwrap();
    let runtime = governor.resources();
    let control = Rc::new(CheckControl::with_runtime(
        &CheckLimits::default(),
        Some(runtime.clone()),
    ));
    assert_eq!(
        replay(
            &[&forms("(assert false)")[0]],
            control,
            named_core::ProbePhase::Deletion
        ),
        named_core::Probe::Inconclusive
    );
    assert_eq!(
        driver.core_with_runtime(&CheckLimits::default(), Some(runtime)),
        Some(Ok(vec!["essential".into(), "spare".into()]))
    );
}

#[test]
fn string_core_capped_inconclusive_probe_leaves_time_to_remove_a_later_spare() {
    let driver = checked();
    let core = driver.core.as_ref().unwrap();
    let mut stopped_first = false;
    let mut saw_final = false;
    let budget = CheckLimits {
        timeout: Some(Duration::from_secs(2)),
        ..CheckLimits::default()
    };
    let names = core
        .release(&budget, None, |selected, control, phase| {
            let (limits, _) = control.capture_control();
            if phase != named_core::ProbePhase::Final {
                assert!(
                    limits.timeout.unwrap()
                        <= named_core::probe_budget(core.checked.as_ref().unwrap().elapsed)
                );
            }
            if !stopped_first {
                stopped_first = true;
                while control.poll().is_ok() {
                    std::thread::yield_now();
                }
                named_core::Probe::Inconclusive
            } else {
                saw_final |= phase == named_core::ProbePhase::Final;
                replay(selected, control, phase)
            }
        })
        .unwrap();
    assert!(stopped_first && saw_final);
    assert_eq!(names, ["essential"]);
}

#[test]
fn string_core_plain_core_requests_without_a_timeout_still_have_a_deadline() {
    let driver = checked();
    let mut observed = 0;
    driver
        .core
        .as_ref()
        .unwrap()
        .release(&CheckLimits::default(), None, |_, control, _| {
            let (limits, _) = control.capture_control();
            assert!(limits.timeout.is_some());
            observed += 1;
            named_core::Probe::Inconclusive
        })
        .unwrap();
    assert!(observed > 0);
}

#[test]
fn a_local_membership_conflict_needs_its_regex_definition_in_a_named_core() {
    let input = forms(
        r#"
        (declare-const x String)
        (declare-const R RegLan)
        (declare-const attack String)
        (declare-const result String)
        (assert (! (= R (str.to_re "")) :named definition))
        (assert (! (str.in_re x R) :named membership))
        (assert (! (>= (str.len x) 1) :named nonempty))
        (assert (= result (str.++ attack x)))"#,
    );
    let control = || Rc::new(CheckControl::new(&CheckLimits::default()));
    let all: Vec<_> = input.iter().collect();
    assert_eq!(
        replay(&all, control(), named_core::ProbePhase::Final),
        named_core::Probe::CheckedUnsat
    );
    let dropped: Vec<_> = input
        .iter()
        .enumerate()
        .filter_map(|(i, form)| (i != 4).then_some(form))
        .collect();
    assert_eq!(
        replay(&dropped, control(), named_core::ProbePhase::Deletion),
        named_core::Probe::Inconclusive
    );
}
