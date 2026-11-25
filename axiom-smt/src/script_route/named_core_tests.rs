use super::*;
use crate::reader::{ReadOutcome, SExprReader};

fn forms(source: &str) -> Vec<SExpr> {
    let mut reader = SExprReader::new("named-core-test.smt2");
    reader.feed(source.as_bytes()).unwrap();
    reader.finish();
    let mut result = Vec::new();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        result.push(form);
    }
    result
}

fn three_names() -> Names {
    names(&forms(
        "(assert (! true :named a))(assert (! true :named b))(assert (! true :named c))",
    ))
}

#[test]
fn only_symbol_tokens_reference_named_assertions() {
    for (name, literal) in [
        ("0", "0"),
        ("1.25", "1.25"),
        ("#b1", "#b1"),
        (":label", ":label"),
        ("\"a\"", "\"a\""),
    ] {
        let prefix = format!("(assert (! true :named |{name}|))");
        let literals = names(&forms(&format!("{prefix}(assert (= {literal} {literal}))")));
        assert_eq!(literals.protected, [false], "{name}");
        let symbols = names(&forms(&format!("{prefix}(assert |{name}|)")));
        assert_eq!(symbols.protected, [true], "{name}");
    }
}

#[test]
fn referenced_nested_and_quoted_bindings_keep_their_outer_assertion() {
    let source = forms(
        "(declare-const x Int)\
         (assert (! (or true (! (= x 0) :named |alias|)) :named |outer owner|))\
         (assert (! alias :named yes))(assert (! (not |alias|) :named no))",
    );
    let names = names(&source);
    assert!(names.shrinkable);
    assert_eq!(
        names.entries,
        [
            (1, "|outer owner|".into()),
            (2, "yes".into()),
            (3, "no".into())
        ]
    );
    assert_eq!(names.protected, [true, false, false]);
    let selected = selected(&source, &names, &[false, false, false]);
    assert_eq!(selected, [&source[0], &source[1]]);
}

#[test]
fn seed_uses_assertion_ordinals_and_always_keeps_binding_owners() {
    let source = forms(
        "(declare-const x Int)(assert true)\
         (assert (! (= x 0) :named |owner|))\
         (define-fun unused () Int 4)(assert owner)\
         (assert (! (> x 1) :named conflict))(assert (! true :named spare))",
    );
    let names = names(&source);
    assert!(names.shrinkable);
    assert_eq!(names.protected, [true, false, false]);
    // Source assertion 3 is named assertion 1; source assertions 0 and 2 are background.
    assert_eq!(seed(&source, &names, Some(&[0, 2, 3])), [true, true, false]);
    assert_eq!(seed(&source, &names, Some(&[])), [true, false, false]);
    assert_eq!(seed(&source, &names, Some(&[99])), [true, true, true]);
    assert_eq!(seed(&source, &names, None), [true, true, true]);
}

#[test]
fn selected_keeps_declarations_definitions_and_unnamed_background() {
    let source = forms(
        "(declare-const x Int)(define-fun bound () Int 2)(assert (> x bound))\
         (assert (! (< x 0) :named conflict))(assert (! true :named spare))",
    );
    let names = names(&source);
    let kept = selected(&source, &names, &[true, false]);
    assert_eq!(kept, [&source[0], &source[1], &source[2], &source[3]]);
}

#[test]
fn ambiguous_binding_scopes_return_the_original_core_without_probing() {
    for source in [
        "(define-fun f ((p Int)) Int (! 7 :named N))(assert (! false :named a))",
        "(assert (! (let ((p 1)) (! (= p 1) :named nested)) :named a))",
        "(assert (! true :named same))(assert (! false :named |same|))",
        "(declare-const same Bool)(assert (! false :named same))",
        "(assert (! false :named 1))",
    ] {
        let source = forms(source);
        let names = names(&source);
        assert!(!names.shrinkable, "{source:?}");
        let released = release(
            &names,
            vec![true; names.entries.len()],
            &CheckLimits::default(),
            None,
            |_, _, _| panic!("ambiguous sources must retain the initial checked core"),
        );
        assert_eq!(released, None);
    }
}

#[test]
fn sat_and_inconclusive_probes_never_authorize_a_deletion() {
    let names = three_names();
    for verdict in [Probe::Sat, Probe::Inconclusive] {
        let mut candidates = Vec::new();
        let result = release(
            &names,
            vec![true; 3],
            &CheckLimits::default(),
            None,
            |kept, _, phase| {
                assert_eq!(phase, ProbePhase::Deletion);
                candidates.push(kept.to_vec());
                verdict
            },
        );
        assert_eq!(result, None);
        assert_eq!(
            candidates,
            [
                [false, true, true],
                [true, false, true],
                [true, true, false]
            ]
        );
    }
}

#[test]
fn a_rejected_support_seed_is_restored_before_deletion_probes() {
    let names = three_names();
    let mut candidates = Vec::new();
    let result = release(
        &names,
        vec![false, true, false],
        &CheckLimits::default(),
        None,
        |kept, _, _| {
            candidates.push(kept.to_vec());
            Probe::Inconclusive
        },
    );
    assert_eq!(result, None);
    assert_eq!(
        candidates,
        [
            [false, true, false],
            [false, true, true],
            [true, false, true],
            [true, true, false]
        ]
    );
}

#[test]
fn a_final_veto_discards_even_a_previously_checked_reduced_candidate() {
    let names = three_names();
    for final_verdict in [Probe::Sat, Probe::Inconclusive] {
        let mut candidates = Vec::new();
        let result = release(
            &names,
            vec![true; 3],
            &CheckLimits::default(),
            None,
            |kept, _, phase| {
                candidates.push((kept.to_vec(), phase));
                match phase {
                    ProbePhase::Seed => panic!("the initial candidate is the full core"),
                    ProbePhase::Final => final_verdict,
                    ProbePhase::Deletion if kept[1] && kept[2] => Probe::CheckedUnsat,
                    ProbePhase::Deletion => Probe::Sat,
                }
            },
        );
        assert!(candidates.contains(&(vec![false, true, true], ProbePhase::Deletion)));
        assert_eq!(
            candidates.last(),
            Some(&(vec![false, true, true], ProbePhase::Final))
        );
        assert_eq!(
            result, None,
            "a final veto must use the full checked fallback"
        );
    }
}

#[test]
fn a_reduced_core_is_released_only_after_its_own_final_checked_probe() {
    let names = three_names();
    let mut candidates = Vec::new();
    let result = release(
        &names,
        vec![true; 3],
        &CheckLimits::default(),
        None,
        |kept, _, phase| {
            candidates.push((kept.to_vec(), phase));
            if kept[1] && kept[2] {
                Probe::CheckedUnsat
            } else {
                Probe::Sat
            }
        },
    );
    assert_eq!(result, Some(vec![false, true, true]));
    assert_eq!(
        candidates.last(),
        Some(&(vec![false, true, true], ProbePhase::Final))
    );
}

#[cfg(feature = "certify")]
fn checked_arithmetic(
    logic: &str,
    source: &[&SExpr],
) -> crate::elaboration::real_syntax::script::ScriptCoreAnswer {
    use crate::elaboration::real_syntax::script::ArithmeticScript;
    use crate::reader::Syntax;

    let mut script = ArithmeticScript::new(logic).unwrap();
    for form in source {
        let syntax = Syntax::from_tree(form);
        script.command(syntax.root());
    }
    script.check_for_core(Rc::new(CheckControl::new(&CheckLimits::default())))
}

#[cfg(feature = "certify")]
#[test]
fn protected_alias_selection_is_a_fresh_checked_arithmetic_refutation() {
    let source = forms(
        "(declare-const x Int)\
         (assert (! (or true (! (= x 0) :named |alias|)) :named owner))\
         (assert (! alias :named yes))(assert (! (not |alias|) :named no))\
         (assert (! true :named spare))",
    );
    let names = names(&source);
    assert!(names.shrinkable);
    assert_eq!(names.protected, [true, false, false, false]);
    let selected = selected(&source, &names, &[false, true, true, false]);
    assert_eq!(selected, [&source[0], &source[1], &source[2], &source[3]]);
    assert!(checked_arithmetic("QF_LIA", &selected).is_checked_unsat());
    // Both contradictory references are necessary; retaining the binding owner alone is SAT.
    for kept in [[false, true, false, false], [false, false, true, false]] {
        let answer = checked_arithmetic("QF_LIA", &super::selected(&source, &names, &kept));
        assert_eq!(
            answer.answer,
            crate::elaboration::real_syntax::script::ScriptAnswer::Sat
        );
        assert!(!answer.is_checked_unsat());
    }
}

#[cfg(feature = "certify")]
#[test]
fn fresh_arithmetic_checks_keep_unnamed_background_across_all_four_logics() {
    for (logic, sort) in [
        ("QF_LRA", "Real"),
        ("QF_RDL", "Real"),
        ("QF_LIA", "Int"),
        ("QF_IDL", "Int"),
    ] {
        let source = forms(&format!(
            "(declare-const x {sort})(declare-const y {sort})\
             (assert (> (- x y) 2))\
             (assert (! (< (- x y) 1) :named conflict))(assert (! true :named spare))"
        ));
        let names = names(&source);
        assert!(
            checked_arithmetic(logic, &selected(&source, &names, &[true, false]))
                .is_checked_unsat(),
            "{logic}"
        );
        assert_eq!(
            checked_arithmetic(logic, &selected(&source, &names, &[false, false])).answer,
            crate::elaboration::real_syntax::script::ScriptAnswer::Sat,
            "{logic}"
        );
    }
}

#[cfg(feature = "certify")]
#[test]
fn a_stopped_recheck_of_unchanged_assertions_invalidates_the_previous_core() {
    use crate::query::CancellationToken;
    use crate::reader::Syntax;
    use crate::script_route::{arithmetic, Decision, ScriptDriver};

    for (logic, sort) in [
        ("QF_LRA", "Real"),
        ("QF_RDL", "Real"),
        ("QF_LIA", "Int"),
        ("QF_IDL", "Int"),
    ] {
        let source = forms(&format!(
            "(declare-const x {sort})(declare-const y {sort})\
             (assert (! (> (- x y) 2) :named lower))\
             (assert (! (< (- x y) 1) :named upper))"
        ));
        let mut driver = arithmetic::Driver::with_cores(logic).unwrap();
        let limits = CheckLimits::default();
        let control = CheckControl::new(&limits);
        for form in &source {
            let syntax = Syntax::from_tree(form);
            driver.command(syntax.root(), &control).unwrap();
        }
        assert_eq!(driver.check(Rc::new(control)), Ok(Decision::Unsat));
        assert_eq!(
            driver.core(&limits),
            Some(Ok(vec!["lower".into(), "upper".into()]))
        );

        let cancellation = CancellationToken::new();
        cancellation.cancel();
        let stopped = CheckLimits {
            cancellation: Some(cancellation),
            ..CheckLimits::default()
        };
        assert_eq!(
            driver.check(Rc::new(CheckControl::new(&stopped))),
            Ok(Decision::Unknown),
            "{logic}"
        );
        assert!(matches!(driver.core(&limits), Some(Err(_))), "{logic}");
    }
}

#[cfg(feature = "certify")]
#[test]
fn a_core_names_only_the_assertions_live_after_a_pop() {
    use crate::reader::Syntax;
    use crate::script_route::{arithmetic, Decision, ScriptDriver};

    for (logic, sort) in [
        ("QF_LRA", "Real"),
        ("QF_RDL", "Real"),
        ("QF_LIA", "Int"),
        ("QF_IDL", "Int"),
    ] {
        let mut driver = arithmetic::Driver::with_cores(logic).unwrap();
        let limits = CheckLimits::default();
        let control = CheckControl::new(&limits);
        let read = |driver: &mut arithmetic::Driver, source: &str| {
            for form in &forms(source) {
                let syntax = Syntax::from_tree(form);
                driver.command(syntax.root(), &control).unwrap();
            }
        };
        read(
            &mut driver,
            &format!(
                "(declare-const x {sort})(declare-const y {sort})\
                 (assert (! (> (- x y) 2) :named lower))"
            ),
        );
        assert_eq!(driver.push(Some(1)), Some(Ok(())));
        read(&mut driver, "(assert (! (< (- x y) 1) :named popped))");
        assert_eq!(driver.pop(Some(1)), Some(Ok(())));
        read(&mut driver, "(assert (! (< (- x y) 0) :named upper))");
        let check = || Rc::new(CheckControl::new(&CheckLimits::default()));
        assert_eq!(driver.check(check()), Ok(Decision::Unsat), "{logic}");
        assert_eq!(
            driver.core(&limits),
            Some(Ok(vec!["lower".into(), "upper".into()])),
            "{logic}"
        );
        assert_eq!(driver.push(Some(1)), Some(Ok(())));
        assert!(matches!(driver.core(&limits), Some(Err(_))), "{logic}");
        assert_eq!(driver.check(check()), Ok(Decision::Unsat), "{logic}");
        assert_eq!(driver.pop(Some(1)), Some(Ok(())));
        assert!(matches!(driver.core(&limits), Some(Err(_))), "{logic}");
    }
}

#[cfg(feature = "certify")]
#[test]
fn a_driver_with_cores_keeps_the_model_of_a_sat_check() {
    use crate::reader::Syntax;
    use crate::script_route::{arithmetic, Decision, ScriptDriver};

    for (logic, sort, value) in [("QF_LRA", "Real", "3.0"), ("QF_LIA", "Int", "3")] {
        let mut driver = arithmetic::Driver::with_cores(logic).unwrap();
        let control = CheckControl::new(&CheckLimits::default());
        for form in &forms(&format!(
            "(declare-const x {sort})(assert (! (= x {value}) :named fixed))"
        )) {
            let syntax = Syntax::from_tree(form);
            driver.command(syntax.root(), &control).unwrap();
        }
        assert_eq!(
            driver.check(Rc::new(CheckControl::new(&CheckLimits::default()))),
            Ok(Decision::Sat),
            "{logic}"
        );
        assert!(driver.has_model(), "{logic}");
        assert_eq!(
            driver.model(&control),
            Ok(format!("(\n  (define-fun |x| () {sort} {value})\n)")),
            "{logic}"
        );
    }
}

/// A core check that names a symbol only a `:named` label inside a definition introduces reads
/// that definition, as the status check does: a label on a body with parameters, a label nested
/// below the body's root, and a label reached through another definition (on the integer lane,
/// which reads labels inside definitions).
#[cfg(feature = "certify")]
#[test]
fn a_core_check_naming_a_label_inside_a_definition_reads_that_definition() {
    use crate::reader::Syntax;
    use crate::script_route::{arithmetic, Decision, ScriptDriver};

    for (body, sat) in [
        ("(define-fun f ((p Int)) Int (! 7 :named N))(assert (! (< N 0) :named below))", false),
        ("(define-fun f () Int (+ 1 (! 7 :named N)))(assert (! (< N 0) :named below))", false),
        (
            "(define-fun f () Int (! 7 :named N))(define-fun g () Int (+ N 1))(assert (! (< g 0) :named below))",
            false,
        ),
        ("(define-fun f () Int (! 7 :named N))(assert (! (> N 0) :named below))", true),
    ] {
        let mut driver = arithmetic::Driver::with_cores("QF_LIA").unwrap();
        let limits = CheckLimits::default();
        let control = CheckControl::new(&limits);
        for form in &forms(body) {
            let syntax = Syntax::from_tree(form);
            driver.command(syntax.root(), &control).unwrap();
        }
        let decision = driver.check(Rc::new(CheckControl::new(&limits)));
        if sat {
            assert_eq!(decision, Ok(Decision::Sat), "{body}");
            assert!(matches!(driver.core(&limits), Some(Err(_))), "{body}");
        } else {
            assert_eq!(decision, Ok(Decision::Unsat), "{body}");
            assert!(
                matches!(driver.core(&limits), Some(Ok(names)) if names.contains(&"below".to_owned())),
                "{body}"
            );
        }
    }
}

#[test]
fn probe_budget_preserves_the_floor_and_saturates() {
    use std::time::Duration;
    assert_eq!(probe_budget(Duration::ZERO), Duration::from_millis(100));
    assert_eq!(
        probe_budget(Duration::from_millis(250)),
        Duration::from_millis(500)
    );
    assert_eq!(probe_budget(Duration::MAX), Duration::MAX);
}
