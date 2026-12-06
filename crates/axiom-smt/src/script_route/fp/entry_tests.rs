use super::*;
use crate::query::CancellationToken;
use crate::reader::{ReadOutcome, SExprReader};

pub(super) fn driver(source: &str) -> Driver {
    let mut reader = SExprReader::new("FP check");
    reader.feed(source.as_bytes()).unwrap();
    reader.finish();
    let mut driver = Driver::default();
    let control = CheckControl::new(&CheckLimits::default());
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        let syntax = Syntax::from_tree(&form);
        driver.command(syntax.root(), &control).unwrap();
    }
    driver
}

#[test]
fn fp_pruned_refutations_require_checked_evidence_and_live_control() {
    let source = "(declare-sort U 0)(declare-datatype D ((make (field U))))(declare-const x Float32)(assert (fp.isNaN x))(assert (not (fp.isNaN x)))";
    let mut checked = driver(source);
    assert_eq!(
        checked
            .check(Rc::new(CheckControl::new(&CheckLimits::default())))
            .unwrap(),
        Decision::Unsat
    );
    fp::finite::abstraction::force_evidence_for_test(crate::certify::UnsatEvidenceLevel::Trusted);
    let mut untrusted = driver(source);
    assert_eq!(
        untrusted
            .check(Rc::new(CheckControl::new(&CheckLimits::default())))
            .unwrap(),
        Decision::Unknown
    );
    assert!(!untrusted.has_model());
    let cancellation = CancellationToken::new();
    cancellation.cancel();
    let mut stopped = driver(source);
    assert_eq!(
        stopped
            .check(Rc::new(CheckControl::new(&CheckLimits {
                timeout: None,
                cancellation: Some(cancellation),
            })))
            .unwrap(),
        Decision::Unknown
    );
    assert!(!stopped.has_model());
    let bounded = CheckControl::new(&CheckLimits::default()).within_work(2);
    let commands = checked.levels.iter().flatten().collect::<Vec<_>>();
    assert!(fp::finite::unused::refutation_commands(&commands, &bounded).is_err());
    assert!(bounded.work_exhausted());
}

#[test]
fn fp_projected_models_require_every_original_assertion() {
    for source in [
        "(declare-const x Float32)(assert (fp.isNaN x))(assert (= (fp.add RNE x x) x))",
        "(declare-const a (Array (_ BitVec 2) Float32))(assert (fp.isZero (select a #b01)))",
    ] {
        let mut driver = driver(source);
        let control = Rc::new(CheckControl::new(&CheckLimits::default()));
        let commands = driver.levels.iter().flatten().collect::<Vec<_>>();
        let Some(fp::finite::Outcome::Sat(text, _)) =
            fp::finite::abstraction::check(&commands, &control).unwrap()
        else {
            panic!("no checked projected model: {source}");
        };
        fp::judge(&commands, &text, &control).unwrap();
        PRINTED_MODEL.with(|fault| *fault.borrow_mut() = Some("()".into()));
        assert_eq!(driver.check(control).unwrap(), Decision::Unknown);
        assert!(!driver.has_model());
    }
    let contradictory =
        driver("(declare-const x Float32)(assert (fp.isZero x))(assert (fp.isInfinite x))");
    let commands = contradictory.levels.iter().flatten().collect::<Vec<_>>();
    assert!(!matches!(
        fp::finite::abstraction::check(&commands, &CheckControl::new(&CheckLimits::default()))
            .unwrap(),
        Some(fp::finite::Outcome::Sat(..))
    ));
}

#[test]
fn fp_untrusted_proposals_never_authorize_a_checked_sat_answer() {
    let driver = driver("(declare-const x Float32)(assert (fp.isZero x))(assert (not (fp.isZero (fp.add RNE x x))))");
    let commands = driver.levels.iter().flatten().collect::<Vec<_>>();
    let control = CheckControl::new(&CheckLimits::default());
    let proposals = fp::finite::abstraction::propose(&commands, &control, false).unwrap();
    assert!(!proposals.is_empty());
    for text in proposals {
        assert!(fp::judge(&commands, &text, &control).is_err());
    }
    assert!(matches!(
        fp::finite::abstraction::check(&commands, &control).unwrap(),
        Some(fp::finite::Outcome::Unsat)
    ));
}

#[test]
fn fp_quantified_projected_witnesses_are_hidden_and_independently_checked() {
    let mut driver = driver("(declare-const x Float32)(assert (fp.isNaN x))(assert (exists ((y Float32)) (and (fp.isZero y) (= (fp.add RNE x y) x))))");
    driver.quantified = true;
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    let (text, _) = driver.projected_witnesses(&control).unwrap().unwrap();
    assert!(!text.contains("@fp-witness"));
    assert_eq!(driver.check(control.clone()).unwrap(), Decision::Sat);
    PRINTED_MODEL.with(|fault| *fault.borrow_mut() = Some("()".into()));
    assert_eq!(driver.check(control).unwrap(), Decision::Unknown);
    assert!(!driver.has_model());
}

#[test]
fn fp_quantified_counterexample_models_require_all_original_assertions() {
    let mut driver = driver("(declare-const a Float32)(assert (= a (_ NaN 8 24)))(assert (forall ((x Float32)) (not (fp.isNegative (fp.abs x)))))");
    driver.quantified = true;
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    assert!(driver.decide(None, &control).is_err());
    assert_eq!(driver.check(control.clone()).unwrap(), Decision::Sat);
    let printed = driver.model(&control).unwrap();
    let commands = driver.levels.iter().flatten().collect::<Vec<_>>();
    fp::judge(&commands, &printed, &control).unwrap();
    PRINTED_MODEL.with(|fault| {
        *fault.borrow_mut() = Some("((define-fun a () Float32 (_ +zero 8 24)))".into())
    });
    assert_eq!(driver.check(control.clone()).unwrap(), Decision::Unknown);
    assert!(!driver.has_model());
    driver.push(Some(1)).unwrap().unwrap();
    let mut reader = SExprReader::new("quantified FP scope");
    reader
        .feed(b"(assert (exists ((x Float32)) (fp.isNegative (fp.abs x))))")
        .unwrap();
    reader.finish();
    let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
        panic!("assertion")
    };
    driver
        .command(Syntax::from_tree(&form).root(), &control)
        .unwrap();
    assert_eq!(driver.check(control.clone()).unwrap(), Decision::Unsat);
    driver.pop(Some(1)).unwrap().unwrap();
    assert_eq!(driver.check(control).unwrap(), Decision::Sat);
}

#[test]
fn fp_typed_array_models_are_printed_and_checked_against_original_assertions() {
    for source in [
        "(declare-const a (Array (_ BitVec 2) Float32))(assert (= (select a #b00) (_ -zero 8 24)))(assert (fp.isNaN (select a #b01)))",
        "(declare-const a (Array (_ BitVec 2) Bool))(assert (select a #b00))(assert (not (select a #b01)))(assert (fp.isZero (_ +zero 3 3)))",
        "(define-sort F () (_ FloatingPoint 3 3))(define-sort A () (Array (_ BitVec 2) F))(declare-const a A)(define-fun put ((a A) (x F)) A (store a #b00 x))(assert (= (select (put a (_ -zero 3 3)) #b00) (_ -zero 3 3)))",
    ] {
        let mut driver = driver(source);
        let control = Rc::new(CheckControl::new(&CheckLimits::default()));
        assert_eq!(driver.check(control.clone()).unwrap(), Decision::Sat, "{source}: {:?}", driver.reason);
        let printed = driver.model(&control).unwrap();
        let commands = driver.levels.iter().flatten().collect::<Vec<_>>();
        fp::judge(&commands, &printed, &control).unwrap();
        PRINTED_MODEL.with(|fault| *fault.borrow_mut() = Some("()".into()));
        assert_eq!(driver.check(control).unwrap(), Decision::Unknown);
        assert!(!driver.has_model());
    }
}

#[test]
fn fp_exact_refutation_recovers_after_unsuccessful_native_candidate_search() {
    let source = "(declare-const x Float32)(assert (= x ((_ to_fp 8 24) #x40000000)))(assert (not (= (fp.add RNE x x) ((_ to_fp 8 24) #x40800000))))";
    let mut driver = driver(source);
    let control = Rc::new(CheckControl::new(&CheckLimits {
        timeout: Some(std::time::Duration::from_secs(10)),
        cancellation: None,
    }));
    let commands = driver.levels.iter().flatten().collect::<Vec<_>>();
    assert!(!fp::finite::abstraction::refute(&commands, &control).unwrap());
    assert!(fp::finite::abstraction::refute_exact(&commands, &control).unwrap());
    assert!(driver.decide(None, &control).is_err());
    assert_eq!(driver.check(control).unwrap(), Decision::Unsat);
    assert!(!driver.has_model());
}

#[test]
fn fp_finite_refutation_is_independent_of_backend_model_access() {
    let mut driver = driver("(assert (fp.eq (_ NaN 3 3) (_ NaN 3 3)))");
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    assert_eq!(
        driver.decide(None, &control).err().unwrap(),
        "FP search has no SAT candidate; FP UNSAT is unavailable"
    );
    assert_eq!(driver.check(control).unwrap(), Decision::Unsat);
}

#[test]
fn fp_finite_answers_follow_live_scopes_and_cancelled_checks() {
    let mut driver = driver("(declare-const x (_ BitVec 32))(assert (bvule x #x00000003))(assert (fp.isNormal ((_ to_fp 8 24) RNE x)))");
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    assert_eq!(driver.check(control.clone()).unwrap(), Decision::Sat);
    driver.push(Some(1)).unwrap().unwrap();
    let mut reader = SExprReader::new("finite FP scopes");
    reader
        .feed(b"(assert (fp.gt ((_ to_fp 8 24) RNE x) ((_ to_fp 8 24) RNE #x00000003)))")
        .unwrap();
    reader.finish();
    while let ReadOutcome::Item(command) = reader.next_form().unwrap() {
        let syntax = Syntax::from_tree(&command);
        driver.command(syntax.root(), &control).unwrap();
    }
    assert_eq!(driver.check(control.clone()).unwrap(), Decision::Unsat);
    assert!(!driver.has_model());
    let cancellation = CancellationToken::new();
    cancellation.cancel();
    let cancelled = Rc::new(CheckControl::new(&CheckLimits {
        timeout: None,
        cancellation: Some(cancellation),
    }));
    assert_eq!(driver.check(cancelled).unwrap(), Decision::Unknown);
    driver.pop(Some(1)).unwrap().unwrap();
    assert_eq!(driver.check(control).unwrap(), Decision::Sat);
    assert!(driver.has_model());
}

#[test]
fn fp_literal_false_requires_live_check_control() {
    let mut driver = driver("(assert false)");
    let cancellation = CancellationToken::new();
    cancellation.cancel();
    let control = Rc::new(CheckControl::new(&CheckLimits {
        timeout: None,
        cancellation: Some(cancellation),
    }));
    assert_eq!(driver.check(control).unwrap(), Decision::Unknown);
}

#[test]
fn fp_an_expanded_false_does_not_replace_a_shadowed_literal() {
    let mut driver = driver("(assert (! false :named p))(declare-const false Bool)(assert false)");
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    assert!(!driver.false_refutation(&control).unwrap());
    assert_ne!(driver.check(control).unwrap(), Decision::Unsat);
}

#[test]
fn fp_false_selector_refuses_an_empty_command() {
    let mut driver = driver("()(assert false)");
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    assert!(driver.false_refutation(&control).is_err());
    assert_eq!(driver.check(control).unwrap(), Decision::Unknown);
}

#[test]
fn fp_printed_model_refuses_wrong_integer_conversion_remainders_and_nary_results() {
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    for (expression, expected, wrong) in [
        (
            "((_ fp.to_sbv 8) RTZ ((_ to_fp 8 24) #xbf800000))",
            "#xff",
            "#x00",
        ),
        ("(bvsrem #xf9 #x02)", "#xff", "#xfe"),
        ("(bvsmod #x07 #xfe)", "#xff", "#x01"),
        ("(bvadd #x01 #x02 #x03)", "#x06", "#x07"),
    ] {
        let script = format!("(declare-const r (_ BitVec 8))(assert (= r {expression}))");
        for (value, decision) in [(expected, Decision::Sat), (wrong, Decision::Unknown)] {
            let mut driver = driver(&script);
            PRINTED_MODEL.with(|fault| {
                *fault.borrow_mut() = Some(format!("((define-fun r () (_ BitVec 8) {value}))"))
            });
            assert_eq!(
                driver.check(control.clone()).unwrap(),
                decision,
                "{expression}: {value}"
            );
            assert!(PRINTED_MODEL.with(|fault| fault.borrow().is_none()));
        }
    }
}

#[test]
fn fp_nan_payloads_never_authorize_integer_conversion_sat() {
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    let conversion = "(assert (distinct ((_ fp.to_sbv 32) RTZ x) ((_ fp.to_sbv 32) RTZ y)))";
    let declarations = "(declare-const x Float16)(declare-const y Float16)";
    let mut original = driver(&format!(
        "{declarations}(assert (fp.isNaN x))(assert (fp.isNaN y)){conversion}"
    ));
    assert_eq!(original.check(control.clone()).unwrap(), Decision::Unknown);
    let mut candidate = driver(&format!("{declarations}(assert (or (fp.isNaN x) (fp.eq x ((_ to_fp 5 11) #x3c00))))(assert (or (fp.isNaN y) (fp.eq y ((_ to_fp 5 11) #x4000)))){conversion}"));
    PRINTED_MODEL.with(|fault| *fault.borrow_mut() = Some("((define-fun x () Float16 (fp #b0 #b11111 #b0000000001))(define-fun y () Float16 (fp #b0 #b11111 #b0000000010)))".into()));
    assert_eq!(candidate.check(control).unwrap(), Decision::Unknown);
    assert!(PRINTED_MODEL.with(|fault| fault.borrow().is_none()));
}

#[test]
fn fp_exceptional_integer_get_value_and_popped_scope() {
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    let mut driver = driver("(declare-const x Float32)(assert (fp.eq x (_ +zero 8 24)))");
    assert_eq!(driver.check(control.clone()).unwrap(), Decision::Sat);
    let mut reader = SExprReader::new("FP values");
    reader.feed(b"((_ fp.to_sbv 8) RTZ (_ NaN 8 24))").unwrap();
    reader.finish();
    let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
        panic!("missing value")
    };
    let syntax = Syntax::from_tree(&form);
    assert!(driver.values(&[syntax.root()], &control).is_err());
    driver.push(Some(1)).unwrap().unwrap();
    let mut reader = SExprReader::new("FP scope");
    reader
        .feed(b"(assert (= ((_ fp.to_sbv 8) RTZ (_ NaN 8 24)) #x00))")
        .unwrap();
    reader.finish();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        let syntax = Syntax::from_tree(&form);
        driver.command(syntax.root(), &control).unwrap();
    }
    assert_eq!(driver.check(control.clone()).unwrap(), Decision::Unknown);
    driver.pop(Some(1)).unwrap().unwrap();
    assert_eq!(driver.check(control).unwrap(), Decision::Sat);
}
