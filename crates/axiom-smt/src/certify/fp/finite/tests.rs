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

fn refuted(source: &str) -> bool {
    let commands = parse(source).unwrap();
    let ctl = CheckControl::new(&CheckLimits::default());
    matches!(
        interval::check(&commands.iter().collect::<Vec<_>>(), &ctl),
        Some(Outcome::Unsat)
    )
}

#[test]
fn literal_tables_filter_bytes_only_when_the_last_write_is_known() {
    let source = |skip: Option<u8>, overwrite: bool| {
        let mut script = String::from(
            "(declare-const bytes (Array (_ BitVec 8) (_ BitVec 8)))
             (declare-const table (Array (_ BitVec 8) (_ BitVec 8)))",
        );
        for i in [1, 2] {
            script.push_str(&format!("(assert (let ((b (select bytes #x0{i}))) "));
            let mut last = "table".to_string();
            let mut count = 1;
            for k in (0..=255u8)
                .filter(|&k| Some(k) != skip)
                .chain(overwrite.then_some(255))
            {
                let v = u8::from(k == 1 || k == 2 || count > 256);
                let name = format!("row{count}");
                script.push_str(&format!(
                    "(let (({name} (store {last} #x{k:02x} #x{v:02x}))) "
                ));
                count += 1;
                last = name;
            }
            script.push_str(&format!(
                "(= (select {last} b) #x01){}",
                ")".repeat(count + 1)
            ));
        }
        script.push_str(
            "(assert (let ((a ((_ to_fp 8 24) RNE (select bytes #x01))))
                     (let ((b ((_ to_fp 8 24) RNE (select bytes #x02))))
                     (fp.eq (_ +zero 8 24) (fp.add RNE a b)))))",
        );
        script
    };
    let closed = source(None, false);
    assert!(unsat(&closed));
    // A byte of -1 cancels +1 if the missing row can be one, or if
    // a later store explicitly changes that row to one.
    assert!(!unsat(&source(Some(255), false)));
    assert!(!unsat(&source(None, true)));
    assert!(!unsat(&closed.replace("(fp.add RNE", "(fp.sub RNE")));
    // Reusing a binding after its input changed would miss 2 + 2.
    let four = closed.replace("(_ +zero 8 24)", "((_ to_fp 8 24) #x40800000)");
    assert!(!unsat(&four));
    let alias = four.replace("(let ((a ", "(let ((bytes bytes)) (let ((a ");
    assert!(!unsat(&format!("{alias})")));
    assert!(!unsat(
        &closed.replace("RNE (select bytes #x02)", "RNE (select bytes #x03)")
    ));
}

#[test]
fn bisection_preserves_order_but_may_round_to_an_endpoint() {
    let source = "(declare-const x Float32)(declare-const p Bool)(declare-const q Bool)
        (declare-const bits (_ BitVec 32))
        (define-fun z () Float32 (_ +zero 8 24))
        (define-fun half () Float32 ((_ to_fp 8 24) #x3f000000))
        (assert (fp.geq x z))(assert (fp.leq x ((_ to_fp 8 24) #x40000000)))
        (define-fun m () Float32 (fp.mul RNE half (fp.add RNE z x)))
        (assert (= ((_ to_fp 8 24) bits) m))
        (define-fun a () Float32 (ite p z m))
        (define-fun b () Float32 (ite p ((_ to_fp 8 24) bits) x))
        (define-fun n () Float32 (fp.mul RNE (fp.add RNE b a) half))
        (define-fun lo () Float32 (ite q a n))
        (define-fun hi () Float32 (ite q n b))
        (assert (fp.lt hi lo))";
    assert!(refuted(source));
    let equal = source.replace("fp.lt hi lo", "fp.eq hi lo");
    // Both endpoints can be zero after rounding a subnormal down.
    assert!(!refuted(&format!(
        "{equal}(assert (fp.eq x ((_ to_fp 8 24) #x00000001)))"
    )));
    let away = format!("{equal}(assert (fp.geq (fp.abs x) half))");
    assert!(refuted(&away));
    // Opposite choices can keep n in both branches. A different word
    // or a factor greater than one can also invalidate the invariant.
    assert!(!refuted(&away.replace("ite q n b", "ite (not q) n b")));
    assert!(!refuted(
        &source.replace("(assert (= ((_ to_fp 8 24) bits) m))", "")
    ));
    assert!(!refuted(&source.replace("#x3f000000", "#x40000000")));
    assert!(!refuted(&source.replace("#x40000000", "#x7f7fffff")));
}

#[test]
fn normalized_products_require_matching_components_and_positive_lengths() {
    let source = "(declare-const x Float32)(declare-const y Float32)
        (define-fun one () Float32 ((_ to_fp 8 24) #x3f800000))
        (define-fun z () Float32 (_ +zero 8 24))
        (define-fun bounded ((a Float32)) Bool (and (fp.leq z a) (fp.leq a one)))
        (assert (bounded x))(assert (bounded y))
        (define-fun d () Float32 (fp.sub RNE x z))
        (define-fun dot () Float32 (fp.add RNE (fp.mul RNE y d) (fp.mul RNE d y)))
        (define-fun r () Float32 (fp.sqrt RNE
            (fp.add RNE (fp.mul RNE (fp.sub RNE z x) (fp.sub RNE z x)) (fp.mul RNE y y))))
        (assert (fp.geq r ((_ to_fp 8 24) #x3a83126f)))
        (define-fun q () Float32 (fp.div RNE dot (fp.mul RNE r r)))
        (define-fun hi () Float32 ((_ to_fp 8 24) #x3f800008))
        (define-fun inside ((a Float32)) Bool (and (fp.leq a hi) (fp.geq a (fp.neg hi))))
        (assert (not (inside q)))";
    assert!(refuted(source));
    // Two copies of x² can give 2 at x=1,y=0. Zero lengths allow NaN.
    // A let binding at the call cannot change the free hi in inside.
    for changed in [
        source.replace("y d)", "d d)").replace("d y)", "d d)"),
        source.replace("#x3a83126f", "#x00000000"),
        source
            .replace("#x3f800008", "#x3f000000")
            .replace("(inside q)", "(let ((hi one)) (inside q))"),
        source.replace("fp.sub RNE z x", "fp.sub RTN z x"),
        source.replace("fp.sqrt RNE", "fp.sqrt RTZ"),
    ] {
        assert!(!refuted(&changed), "{changed}");
    }
}

#[test]
fn interval_running_means_preserve_sign_only_for_the_same_base_and_a_large_enough_divisor() {
    let source = "(declare-const mem (Array (_ BitVec 8) (_ BitVec 16)))
        (define-fun a () Float32 ((_ to_fp 8 24) (concat (select mem #x01) (select mem #x00))))
        (define-fun one () Float32 ((_ to_fp 8 24) #x3f800000))
        (define-fun z () Float32 (_ +zero 8 24))
        (assert (fp.leq z a))(assert (fp.leq a one))
        (assert (let ((v ((_ to_fp 8 24) (concat (select mem #x01) (select mem #x00)))))
                 (let ((diff (fp.sub RNE one (fp.add RNE v v))))
                 (let ((sq (fp.mul RTN diff diff)))
                 (let ((avg (fp.add RTZ (fp.div RNA (fp.sub RTN sq v) one) a)))
                 (or (fp.isNaN avg) (fp.lt avg z)))))))";
    assert!(refuted(source));
    // v = 1/2 makes the square zero. Either changing the subtrahend
    // to one or dividing by 1/2 then produces a negative result.
    for changed in [
        source.replace("sq v", "sq one"),
        source.replace("sq v) one", "sq v) ((_ to_fp 8 24) #x3f000000)"),
        source.replace(
            "((v ((_ to_fp 8 24) (concat (select mem #x01)",
            "((v ((_ to_fp 8 24) (concat (select mem #x02)",
        ),
        source.replace("RTN diff diff", "RTN diff one"),
    ] {
        assert!(!refuted(&changed), "{changed}");
    }
}

#[test]
fn finite_fp_forced_chains_require_defined_values_and_object_equalities() {
    let source = "(declare-const x Float128)(declare-const y Float128)
        (declare-const m RoundingMode)(declare-const n (_ BitVec 8))
        (assert (= n ((_ fp.to_sbv 8) RTZ y)))
        (assert (= (fp.add m x x) y))
        (assert (= x ((_ to_fp 15 113) m #x03)))
        (assert (= RNE m))(assert (distinct n #x06))";
    assert!(unsat(source));
    for changed in [
        source.replace("#x06", "#x07"),
        source.replace("#x03", "#x7f"),
        source.replace("(assert (= x ((_ to_fp 15 113) m #x03)))", ""),
        source.replace(
            "(= x ((_ to_fp 15 113) m #x03))",
            "(or (= x ((_ to_fp 15 113) m #x03)) true)",
        ),
    ] {
        assert!(!unsat(&changed), "{changed}");
    }
    let zero = "(declare-const x Float32)(assert (fp.eq x (_ +zero 8 24)))
        (assert (fp.isNegative x))";
    assert!(!unsat(zero));
    assert!(unsat(&zero.replace("fp.eq", "=")));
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
