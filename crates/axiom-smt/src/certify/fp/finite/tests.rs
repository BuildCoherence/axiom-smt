use super::*;
use crate::query::{CancellationToken, CheckLimits};

fn answer(source: &str) -> Result<Option<Outcome>, String> {
    let commands = parse(source).unwrap();
    let control = CheckControl::new(&CheckLimits::default());
    check(&commands.iter().collect::<Vec<_>>(), &control)
}

fn unsat(source: &str) -> bool {
    matches!(answer(source), Ok(Some(Outcome::Unsat)))
}

#[test]
fn finite_fp_checks_every_bounded_scalar_with_signed_and_unsigned_bounds() {
    for (lower, upper, bound) in [
        ("(bvsgt x #xfe)", "(bvsle x #x01)", "#x01"),
        ("(bvugt x #x02)", "(bvule x #x05)", "#x05"),
        ("(bvslt #xfe x)", "(bvsge #x01 x)", "#x01"),
    ] {
        let source = format!("(declare-const x (_ BitVec 8))(assert {lower})(assert {upper})(assert (fp.gt ((_ to_fp 8 24) RNE x) ((_ to_fp 8 24) RNE {bound})))");
        assert!(unsat(&source), "{source}");
        let source = source.replace("fp.gt", "fp.geq");
        assert!(
            matches!(answer(&source), Ok(Some(Outcome::Sat(_, _)))),
            "{source}"
        );
    }
}

#[test]
fn finite_fp_coverage_keeps_the_only_sat_endpoint_and_negative_values() {
    for value in ["#x03", "#x05", "#xff"] {
        let source = format!("(declare-const x (_ BitVec 8))(assert (bvsge x #xff))(assert (bvsle x #x05))(assert (fp.eq ((_ to_fp 8 24) RNE x) ((_ to_fp 8 24) RNE {value})))");
        assert!(matches!(answer(&source), Ok(Some(Outcome::Sat(_, _)))));
    }
    assert!(!unsat("(declare-const x (_ BitVec 32))(assert (or (bvult x #x00000003) (bvugt x #x00000005)))(assert (fp.isZero ((_ to_fp 8 24) RNE x)))"));
    assert!(!unsat("(declare-const x (_ BitVec 32))(assert (not (bvult x #x00000003)))(assert (fp.isZero ((_ to_fp 8 24) RNE x)))"));
}

#[test]
fn finite_fp_packed_reads_cover_all_observable_array_cells() {
    let declarations = "(declare-const a (Array (_ BitVec 8) (_ BitVec 8)))(define-fun word () (_ BitVec 16) (concat (select a #x01) (select a #x00)))";
    let bounds = "(assert (bvuge word #x0100))(assert (bvule word #x0103))";
    assert!(unsat(&format!(
        "{declarations}{bounds}(assert (fp.isInfinite ((_ to_fp 8 24) RNE word)))"
    )));
    assert!(matches!(answer(&format!("{declarations}{bounds}(assert (fp.eq ((_ to_fp 8 24) RNE word) ((_ to_fp 8 24) RNE #x0103)))")), Ok(Some(Outcome::Sat(_, _)))));
    assert!(!unsat(&format!("{declarations}{bounds}(assert (= (bvadd (select a #x02) (select a #x03)) #x01))(assert (fp.isInfinite ((_ to_fp 8 24) RNE word)))")));
}

#[test]
fn finite_fp_read_aliases_and_overlapping_domains_preserve_consistency() {
    let source = "(declare-const a (Array (_ BitVec 8) (_ BitVec 8)))(define-fun word () (_ BitVec 16) (concat (select a #x00) (select a #x00)))(assert (bvuge word #x0100))(assert (bvule word #x0102))(assert (fp.isNormal ((_ to_fp 8 24) RNE word)))";
    assert!(matches!(answer(source), Ok(Some(Outcome::Sat(_, _)))));
    assert!(unsat(&source.replace("#x0102", "#x0100")));
    assert!(!unsat("(declare-const a (Array (_ BitVec 8) (_ BitVec 8)))(declare-const i (_ BitVec 32))(assert (fp.isInfinite ((_ to_fp 8 24) RNE (select a ((_ extract 7 0) i)))))"));
}

#[test]
fn finite_fp_lets_are_simultaneous_and_function_locals_do_not_capture_callers() {
    let source = "(declare-const x (_ BitVec 32))(define-fun id ((x (_ BitVec 32))) (_ BitVec 32) x)(assert (let ((x #x00000002) (y x)) (and (bvuge y #x00000001) (bvule (id y) #x00000003))))(assert (fp.eq ((_ to_fp 8 24) RNE x) ((_ to_fp 8 24) RNE #x00000003)))";
    assert!(matches!(answer(source), Ok(Some(Outcome::Sat(_, _)))));
    assert!(!unsat("(declare-const x (_ BitVec 32))(define-fun f ((y (_ BitVec 32))) Bool (bvult x y))(assert (let ((x #x00000000)) (f #x00000003)))(assert (fp.eq ((_ to_fp 8 24) RNE x) ((_ to_fp 8 24) RNE #x00000002)))"));
}

#[test]
fn finite_fp_undefined_operations_unbounded_inputs_and_budget_end_refuse_unsat() {
    for source in [
        "(assert (= ((_ fp.to_sbv 8) RTZ (_ NaN 8 24)) #x00))",
        "(assert (= (fp.to_real (_ +oo 8 24)) 0.0))",
        "(assert (= (fp.min (_ +zero 8 24) (_ -zero 8 24)) (_ -zero 8 24)))",
        "(declare-const x Real)(assert (fp.isInfinite ((_ to_fp 8 24) RNE x)))",
        "(declare-const x (_ BitVec 32))(assert (fp.isInfinite ((_ to_fp 8 24) RNE x)))",
    ] {
        assert!(!unsat(source), "{source}");
    }
    let commands = parse("(assert (fp.eq (_ NaN 8 24) (_ NaN 8 24)))").unwrap();
    let cancellation = CancellationToken::new();
    cancellation.cancel();
    let control = CheckControl::new(&CheckLimits {
        timeout: None,
        cancellation: Some(cancellation),
    });
    assert!(check(&commands.iter().collect::<Vec<_>>(), &control).is_err());
}

#[test]
fn finite_fp_multiple_domains_are_a_product_and_large_domains_are_refused() {
    let source = "(declare-const x (_ BitVec 32))(declare-const y (_ BitVec 32))(assert (bvule x #x00000003))(assert (bvule y #x00000003))(assert (fp.gt ((_ to_fp 8 24) RNE (bvadd x y)) ((_ to_fp 8 24) RNE #x00000006)))";
    assert!(unsat(source));
    assert!(matches!(
        answer(&source.replace("fp.gt", "fp.geq")),
        Ok(Some(Outcome::Sat(_, _)))
    ));
    assert!(!unsat(&source.replace("#x00000003", "#x00000100")));
}

#[test]
fn finite_fp_interrupted_enumeration_cannot_refute_the_unchecked_suffix() {
    let source = "(declare-const x (_ BitVec 32))(assert (bvule x #x000001ff))(assert (fp.isInfinite ((_ to_fp 8 24) RNE x)))";
    let commands = parse(source).unwrap();
    let commands = commands.iter().collect::<Vec<_>>();
    let parent = CheckControl::new(&CheckLimits::default());
    let preparation = parent.within_work(256);
    let analysis = Analysis::read(&commands, &preparation).unwrap();
    for assertion in &analysis.assertions {
        analysis.expression(assertion, &HashMap::new(), 0).unwrap();
    }
    let interrupted = parent.within_work(256);
    assert!(check(&commands, &interrupted).is_err());
    assert!(matches!(
        check(&commands, &parent),
        Ok(Some(Outcome::Unsat))
    ));
}

#[test]
fn finite_fp_comparison_bounds_preserve_every_small_word_assignment() {
    for signed in [false, true] {
        for (suffix, compare) in [("lt", 0), ("le", 1), ("gt", 2), ("ge", 3)] {
            for reverse in [false, true] {
                for bound in 0..4 {
                    for target in 0..4 {
                        let interpret = |value: i32| {
                            if signed && value >= 2 {
                                value - 4
                            } else {
                                value
                            }
                        };
                        let (a, b) = if reverse {
                            (bound, target)
                        } else {
                            (target, bound)
                        };
                        let (a, b) = (interpret(a), interpret(b));
                        let expected = match compare {
                            0 => a < b,
                            1 => a <= b,
                            2 => a > b,
                            _ => a >= b,
                        };
                        let literal = format!("(_ bv{bound} 2)");
                        let (a, b) = if reverse {
                            (literal.as_str(), "x")
                        } else {
                            ("x", literal.as_str())
                        };
                        let operator = if signed { "bvs" } else { "bvu" };
                        let source = format!("(declare-const x (_ BitVec 2))(assert ({operator}{suffix} {a} {b}))(assert (fp.eq ((_ to_fp 8 24) RNE x) ((_ to_fp 8 24) RNE (_ bv{target} 2))))");
                        match answer(&source).unwrap().unwrap() {
                            Outcome::Sat(_, _) => assert!(expected, "{source}"),
                            Outcome::Unsat => assert!(!expected, "{source}"),
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn finite_fp_shared_let_metadata_is_reused_before_metered_expansion() {
    let source = "(declare-const x (_ BitVec 32))(assert (let ((p (and (bvule x #x00000003) (fp.isNormal ((_ to_fp 8 24) RNE x))))) p))";
    let commands = parse(source).unwrap();
    let commands = commands.iter().collect::<Vec<_>>();
    let control = CheckControl::new(&CheckLimits::default());
    let bounded = control.within_work(2048);
    let analysis = Analysis::read(&commands, &bounded).unwrap();
    let expression = analysis
        .expression(analysis.assertions[0], &HashMap::new(), 0)
        .unwrap();
    let reference = parse("p").unwrap().remove(0);
    let locals = HashMap::from([("p".into(), Rc::clone(&expression))]);
    for _ in 0..1000 {
        let alias = analysis.expression(&reference, &locals, 0).unwrap();
        assert!(Rc::ptr_eq(&alias, &expression));
    }
    assert!(!bounded.work_exhausted());
    let terms = "(bvule x #x00000003) ".repeat(100);
    let repeated = "p ".repeat(1000);
    let source = format!("(declare-const x (_ BitVec 32))(assert (let ((p (and {terms}))) (and {repeated} (fp.isNormal ((_ to_fp 8 24) RNE x)))))");
    assert!(answer(&source).is_err());
}

#[test]
fn finite_fp_cancellation_after_complete_coverage_vetoes_publication() {
    let commands = parse("(assert (fp.eq (_ NaN 8 24) (_ NaN 8 24)))").unwrap();
    let commands = commands.iter().collect::<Vec<_>>();
    let token = CancellationToken::new();
    let control = CheckControl::new(&CheckLimits {
        timeout: None,
        cancellation: Some(token.clone()),
    });
    CANCEL_AFTER_COVERAGE.with(|fault| *fault.borrow_mut() = Some(token));
    assert!(check(&commands, &control).is_err());
    assert!(CANCEL_AFTER_COVERAGE.with(|fault| fault.borrow().is_none()));
    let control = CheckControl::new(&CheckLimits::default());
    assert!(matches!(
        check(&commands, &control),
        Ok(Some(Outcome::Unsat))
    ));
}
