use std::time::Duration;

use super::*;

#[test]
#[cfg(feature = "certify")]
fn production_sink_refuses_bad_endpoint_without_recomputes() {
    const CHILD: &str = "AXIOM_SMT_ENDPOINT_CHECK_CHILD";
    if std::env::var_os(CHILD).is_none() {
        let output = std::process::Command::new(std::env::current_exe().unwrap())
            .args([
                "--exact",
                "script_route::arithmetic::tests::production_sink_refuses_bad_endpoint_without_recomputes",
                "--nocapture",
            ])
            .env("AXIOM_SMT_SKIP_TEST_RECOMPUTES", "1")
            .env(CHILD, "1")
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "{}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        assert!(String::from_utf8_lossy(&output.stdout).contains("1 passed"));
        return;
    }
    assert!(std::env::var_os("AXIOM_SMT_SKIP_TEST_RECOMPUTES").is_some());
    let before = crate::engine::recompute_switch::farkas_rechecks();
    let _fault = crate::engine::theory::lra::inclusive_propagation_endpoint_for_test();
    let mut driver = Driver::new("QF_LRA").unwrap();
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    for form in forms(
        "(declare-fun x () Real)(assert (<= x 3.0))\
         (assert (or (>= x 3.0) (> x 10.0)))",
    ) {
        driver
            .command(Syntax::from_tree(&form).root(), &control)
            .unwrap();
    }
    assert_eq!(driver.check(control).unwrap(), Decision::Unknown);
    assert_eq!(crate::engine::recompute_switch::farkas_rechecks(), before);
}

thread_local! {
    static PROBE_BUDGET: std::cell::Cell<Option<Duration>> = const { std::cell::Cell::new(None) };
    static INTEGER_LIMITS: std::cell::Cell<Option<IntegerSearchLimits>> = const { std::cell::Cell::new(None) };
}

pub(super) fn probe_budget_override() -> Option<Duration> {
    PROBE_BUDGET.with(std::cell::Cell::get)
}

pub(super) fn integer_limits_override() -> Option<IntegerSearchLimits> {
    INTEGER_LIMITS.with(std::cell::Cell::get)
}

struct IntegerLimitsOverride;

impl Drop for IntegerLimitsOverride {
    fn drop(&mut self) {
        INTEGER_LIMITS.with(|limits| limits.set(None));
    }
}

#[test]
fn arithmetic_core_drivers_exclude_optional_integer_rewriting() {
    for logic in ["QF_LIA", "QF_IDL"] {
        let session = Rc::new(RewriteSession::new());
        let ordinary = Driver::with_rewrite(logic, Some(session.clone())).unwrap();
        session.disable();
        assert!(ordinary.script.integer_rewrite_disabled());

        let core = Driver::with_cores(logic).unwrap();
        assert!(!core.script.integer_rewrite_disabled());
        let nested = Driver::new(logic).unwrap();
        assert!(!nested.script.integer_rewrite_disabled());
    }
}

#[test]
fn status_model_proposals_follow_named_globals_and_reset_assertions() {
    use super::super::{head, serve, set_global_declarations, Reply};
    use crate::query::ProofMode;
    use crate::reader::FormReader;
    use crate::session::CheckStatus;

    let _restore = IntegerLimitsOverride;
    let mut reader = FormReader::new("arithmetic-status-model");
    reader
        .feed(
            b"(set-logic QF_LIA)(push 1)(declare-const x Int)(declare-const y Int)\
              (assert (! (= x 3) :named seed))(assert (= y 7))(check-sat)(pop 1)\
              (assert (! (= (* 2 x) (- y 1)) :named live))(check-sat)(get-model)\
              (assert (not live))(check-sat)(reset-assertions)\
              (assert (= (* 2 x) (- y 1)))(check-sat)(get-model)",
        )
        .unwrap();
    reader.finish();
    let mut route = None;
    let mut start = true;
    let mut checks = 0;
    let mut models = 0;
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        let command = head(form).unwrap().0;
        if command == "check-sat" {
            checks += 1;
            INTEGER_LIMITS.with(|limits| {
                limits.set(matches!(checks, 2 | 4).then(|| IntegerSearchLimits {
                    branches: 0,
                    pivots: 0,
                    ..IntegerSearchLimits::corpus()
                }));
            });
        }
        let reply = serve(
            &mut route,
            form,
            start,
            ProofMode::Disabled,
            &CheckLimits::default(),
        );
        match command {
            "set-logic" => {
                assert_eq!(reply, Some(Reply::Success));
                set_global_declarations(&mut route, true);
            }
            "check-sat" => match checks {
                1 | 2 => assert_eq!(reply, Some(Reply::Status(CheckStatus::Sat))),
                3 => assert_eq!(reply, Some(Reply::Status(CheckStatus::Unsat))),
                4 => assert!(
                    matches!(reply, Some(Reply::Status(CheckStatus::Unknown(_)))),
                    "{reply:?}"
                ),
                _ => unreachable!(),
            },
            "get-model" => {
                models += 1;
                if models == 1 {
                    let Some(Reply::Model(text)) = reply else {
                        panic!("the accepted proposal must supply the printed model");
                    };
                    assert!(text.contains("(define-fun |x| () Int 3)"));
                    assert!(text.contains("(define-fun |y| () Int 7)"));
                } else {
                    assert!(matches!(reply, Some(Reply::Refused(_))));
                }
            }
            _ => assert_eq!(reply, Some(Reply::Success), "{command}"),
        }
        start = false;
    }
    assert_eq!(checks, 4);
    assert_eq!(models, 2);
}

#[cfg(feature = "certify")]
struct ProbeBudgetOverride;

#[cfg(feature = "certify")]
impl Drop for ProbeBudgetOverride {
    fn drop(&mut self) {
        PROBE_BUDGET.with(|budget| budget.set(None));
    }
}

#[test]
#[cfg(feature = "certify")]
fn arithmetic_cores_keep_all_names_when_the_anchor_allowance_is_exhausted() {
    PROBE_BUDGET.with(|budget| budget.set(Some(Duration::ZERO)));
    let _restore = ProbeBudgetOverride;
    for (logic, sort) in [
        ("QF_LRA", "Real"),
        ("QF_RDL", "Real"),
        ("QF_LIA", "Int"),
        ("QF_IDL", "Int"),
    ] {
        let mut driver = Driver::with_cores(logic).unwrap();
        let control = Rc::new(CheckControl::new(&CheckLimits::default()));
        for form in forms(&format!(
            "(declare-fun x () {sort})(declare-fun y () {sort})\
             (assert (! (> (- x y) 2) :named lower))\
             (assert (! (< (- x y) 1) :named upper))\
             (assert (! (= x x) :named spare))"
        )) {
            driver
                .command(Syntax::from_tree(&form).root(), &control)
                .unwrap();
        }
        assert_eq!(driver.check(control).unwrap(), Decision::Unsat);
        assert_eq!(
            driver.core(&CheckLimits::default()),
            Some(Ok(vec!["lower".into(), "upper".into(), "spare".into()])),
            "{logic}"
        );
    }
}

#[test]
fn arithmetic_core_allowance_scales_with_removable_names() {
    for logic in ["QF_LRA", "QF_RDL", "QF_LIA", "QF_IDL"] {
        for names in [0, 1, 2, 4, 5, 8] {
            let expected = Duration::from_millis(200 * names.max(1) as u64);
            assert_eq!(
                core_budget(logic, Duration::ZERO, None, names),
                Some(expected)
            );
            assert_eq!(
                core_budget(logic, Duration::ZERO, Some(Duration::MAX), names),
                Some(expected)
            );
        }
    }
}

#[test]
#[cfg(feature = "certify")]
fn arithmetic_cores_retain_the_anchor_budget_and_honor_cancellation() {
    PROBE_BUDGET.with(|budget| budget.set(Some(Duration::ZERO)));
    let _restore = ProbeBudgetOverride;
    let make = |spares: usize| {
        let mut driver = Driver::with_cores("QF_LRA").unwrap();
        let control = Rc::new(CheckControl::new(&CheckLimits::default()));
        let source = format!("(declare-const x Real)(assert (! (< x 0) :named lower))(assert (! (> x 1) :named upper)){}", (0..spares).map(|n| format!("(assert (! true :named spare{n}))")).collect::<String>());
        for form in forms(&source) {
            driver
                .command(Syntax::from_tree(&form).root(), &control)
                .unwrap();
        }
        assert_eq!(driver.check(control).unwrap(), Decision::Unsat);
        driver
    };
    let mut large = make(3);
    assert_eq!(
        large.core(&CheckLimits::default()),
        Some(Ok(vec![
            "lower".into(),
            "upper".into(),
            "spare0".into(),
            "spare1".into(),
            "spare2".into()
        ]))
    );
    PROBE_BUDGET.with(|budget| budget.set(Some(Duration::MAX)));
    assert_eq!(
        large.core(&CheckLimits::default()),
        Some(Ok(vec!["lower".into(), "upper".into()]))
    );
    PROBE_BUDGET.with(|budget| budget.set(Some(Duration::ZERO)));
    let mut small = make(1);
    for limits in [
        CheckLimits {
            timeout: Some(Duration::ZERO),
            ..CheckLimits::default()
        },
        {
            let cancellation = crate::query::CancellationToken::new();
            cancellation.cancel();
            CheckLimits {
                cancellation: Some(cancellation),
                ..CheckLimits::default()
            }
        },
    ] {
        assert_eq!(
            small.core(&limits),
            Some(Ok(vec!["lower".into(), "upper".into(), "spare0".into()]))
        );
    }
}

/// A core request refuses without a current checked UNSAT, and refuses a check the assertion stack
/// has moved past: commands, `push` and `pop` advance the revision and drop the check, so only a
/// state set here holds a check of an older revision.
#[test]
fn a_core_needs_a_current_check_of_the_same_revision() {
    let mut driver = Driver::new("QF_LIA").unwrap();
    assert!(driver.core(&CheckLimits::default()).is_none());
    driver.core = Some(CoreState {
        logic: "QF_LIA".into(),
        forms: Vec::new(),
        levels: Vec::new(),
        revision: 2,
        checked: None,
    });
    assert_eq!(
        driver.core(&CheckLimits::default()),
        Some(Err("no current unsat check".into()))
    );
    driver.core.as_mut().unwrap().checked = Some(Checked {
        revision: 1,
        seed: None,
        elapsed: Duration::ZERO,
    });
    assert_eq!(
        driver.core(&CheckLimits::default()),
        Some(Err("the assertion stack changed since the check".into()))
    );
}

fn forms(source: &str) -> Vec<SExpr> {
    use crate::reader::{ReadOutcome, SExprReader};
    let mut reader = SExprReader::new("arithmetic-core.smt2");
    reader.feed(source.as_bytes()).unwrap();
    reader.finish();
    let mut forms = Vec::new();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        forms.push(form);
    }
    forms
}

fn quantified_driver(source: &str) -> Driver {
    let mut driver = Driver::new("LIA").unwrap();
    driver.core = Some(CoreState {
        logic: "LIA".into(),
        forms: Vec::new(),
        levels: Vec::new(),
        revision: 0,
        checked: None,
    });
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    for form in forms(source) {
        let syntax = Syntax::from_tree(&form);
        driver.command(syntax.root(), &control).unwrap();
    }
    assert!(matches!(driver.check(control), Ok(Decision::Unsat)));
    driver
}

#[test]
fn all_kept_quantified_core_requires_a_fresh_checked_replay() {
    let mut driver = quantified_driver("(assert (! (forall ((x Int)) (> x 0)) :named a))");
    driver.core.as_mut().unwrap().forms = forms("(assert (! (forall ((x Int)) true) :named a))");
    assert_eq!(
        driver.core(&CheckLimits::default()),
        Some(Err("quantified core replay was inconclusive".into()))
    );
}

#[test]
fn quantified_core_replays_the_original_named_arithmetic_assertions() {
    let mut driver = quantified_driver(
        "(declare-const c Int)\
         (assert (! (> c 0) :named a))\
         (assert (! (forall ((x Int)) (=> (> x 10) (< c 0))) :named b))",
    );
    assert_eq!(
        driver.core(&CheckLimits::default()),
        Some(Ok(vec!["a".into(), "b".into()]))
    );
}

#[test]
fn all_kept_quantified_core_refuses_a_stopped_replay() {
    let mut driver = quantified_driver("(assert (! (forall ((x Int)) (> x 0)) :named a))");
    let cancellation = crate::query::CancellationToken::new();
    cancellation.cancel();
    assert_eq!(
        driver.core(&CheckLimits {
            cancellation: Some(cancellation),
            ..CheckLimits::default()
        }),
        Some(Err("quantified core replay was inconclusive".into()))
    );
}

#[test]
fn arithmetic_core_work_is_bounded_by_the_checked_anchor_and_request() {
    let ms = Duration::from_millis;
    for logic in ["QF_LRA", "QF_RDL", "QF_LIA", "QF_IDL"] {
        assert_eq!(core_budget(logic, Duration::ZERO, None, 1), Some(ms(200)));
        assert_eq!(
            core_budget(logic, Duration::ZERO, Some(ms(25)), 1),
            Some(ms(25))
        );
        assert_eq!(core_budget(logic, ms(250), None, 3), Some(ms(3000)));
        assert_eq!(
            core_budget(logic, ms(250), Some(ms(1000)), 3),
            Some(ms(1000))
        );
        assert_eq!(
            core_budget(logic, Duration::MAX, None, usize::MAX),
            Some(Duration::MAX)
        );
        assert_eq!(
            core_budget(logic, ms(250), Some(Duration::ZERO), 3),
            Some(Duration::ZERO)
        );
    }
    for logic in ["LRA", "LIA", "UFLIA"] {
        assert_eq!(core_budget(logic, ms(250), None, 5), None);
        assert_eq!(
            core_budget(logic, ms(250), Some(ms(1000)), 5),
            Some(ms(1000))
        );
    }
}

#[test]
#[cfg(feature = "certify")]
fn tiny_arithmetic_cores_reduce_with_the_production_probe_allowance() {
    for (logic, sort) in [
        ("QF_LRA", "Real"),
        ("QF_RDL", "Real"),
        ("QF_LIA", "Int"),
        ("QF_IDL", "Int"),
    ] {
        let mut driver = Driver::with_cores(logic).unwrap();
        let control = Rc::new(CheckControl::new(&CheckLimits::default()));
        for form in forms(&format!(
            "(declare-fun x () {sort})(declare-fun y () {sort})\
             (assert (! (> (- x y) 2) :named lower))\
             (assert (! (< (- x y) 1) :named upper))\
             (assert (! (= x x) :named spare))"
        )) {
            driver
                .command(Syntax::from_tree(&form).root(), &control)
                .unwrap();
        }
        assert_eq!(driver.check(control).unwrap(), Decision::Unsat);
        assert_eq!(
            driver.core(&CheckLimits::default()),
            Some(Ok(vec!["lower".into(), "upper".into()])),
            "{logic}"
        );
    }
}

#[test]
#[cfg(feature = "certify")]
fn arithmetic_core_reduction_is_independent_of_syntax_size() {
    PROBE_BUDGET.with(|budget| budget.set(Some(Duration::from_secs(1))));
    let _restore = ProbeBudgetOverride;
    for (logic, sort) in [
        ("QF_LRA", "Real"),
        ("QF_RDL", "Real"),
        ("QF_LIA", "Int"),
        ("QF_IDL", "Int"),
    ] {
        for (spares, padding) in [(1, 0), (3, 0), (20, 1025)] {
            let mut driver = Driver::with_cores(logic).unwrap();
            let control = Rc::new(CheckControl::new(&CheckLimits::default()));
            let source = format!("(declare-const x {sort})(declare-const y {sort})(assert (! (> (- x y) 2) :named lower))(assert (! (< (- x y) 1) :named upper)){}", (0..spares).map(|n| format!("(assert (! true :named spare{n}{}))", "a".repeat(padding))).collect::<String>());
            for form in forms(&source) {
                driver
                    .command(Syntax::from_tree(&form).root(), &control)
                    .unwrap();
            }
            assert_eq!(driver.check(control).unwrap(), Decision::Unsat);
            for timeout in [
                None,
                Some(Duration::from_secs(1)),
                Some(Duration::from_secs(10)),
            ] {
                assert_eq!(
                    driver.core(&CheckLimits {
                        timeout,
                        ..CheckLimits::default()
                    }),
                    Some(Ok(vec!["lower".into(), "upper".into()])),
                    "{logic}, spares={spares}, padding={padding}, timeout={timeout:?}"
                );
            }
        }
    }
}

#[test]
#[cfg(feature = "certify")]
fn real_core_budget_keeps_the_checked_reduced_core() {
    let mut driver = Driver::with_cores("QF_LRA").unwrap();
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    for form in forms(
        "(declare-const x Real)\
         (assert (! true :named irrelevant))\
         (assert (! (<= x 0) :named lower))\
         (assert (! (>= x 2) :named upper))",
    ) {
        let syntax = Syntax::from_tree(&form);
        driver.command(syntax.root(), &control).unwrap();
    }
    assert_eq!(driver.check(control).unwrap(), Decision::Unsat);
    assert_eq!(
        driver.core(&CheckLimits::default()),
        Some(Ok(vec!["lower".into(), "upper".into()]))
    );
}

#[test]
#[cfg(feature = "certify")]
fn real_core_replays_a_disequality_split_without_the_irrelevant_root() {
    let mut driver = Driver::with_cores("QF_LRA").unwrap();
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    for form in forms(
        "(declare-const x Real)\
         (assert (! true :named irrelevant))\
         (assert (! (<= x 0) :named upper))\
         (assert (! (>= x 0) :named lower))\
         (assert (! (distinct x 0) :named nonzero))",
    ) {
        let syntax = Syntax::from_tree(&form);
        driver.command(syntax.root(), &control).unwrap();
    }
    assert_eq!(driver.check(control).unwrap(), Decision::Unsat);
    assert_eq!(
        driver.core(&CheckLimits::default()),
        Some(Ok(vec!["upper".into(), "lower".into(), "nonzero".into()]))
    );
}

#[test]
fn bound_propagation_opts_in_only_the_original_certify_qf_lra_and_qf_rdl_routes() {
    for logic in ["QF_LRA", "QF_RDL"] {
        assert!(!ArithmeticScript::new(logic)
            .unwrap()
            .bound_propagation_enabled());
        assert_eq!(
            Driver::new(logic)
                .unwrap()
                .script
                .bound_propagation_enabled(),
            cfg!(feature = "certify"),
            "{logic}"
        );
        assert!(!Driver::with_cores(logic)
            .unwrap()
            .script
            .bound_propagation_enabled());
    }
    for logic in [
        "QF_LIA", "QF_IDL", "LRA", "LIA", "UFLRA", "UFLIA", "UFIDL", "QF_NRA", "QF_NIA",
    ] {
        assert!(
            !Driver::new(logic)
                .unwrap()
                .script
                .bound_propagation_enabled(),
            "{logic}"
        );
    }
}
