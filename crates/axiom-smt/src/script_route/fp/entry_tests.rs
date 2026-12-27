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
#[cfg(feature = "certify")]
fn float_witnesses_with_unused_products_require_every_original_assertion() {
    let source = "(declare-sort U 0)
        (declare-datatypes ((Cell 0)) (((cell (read U) (count Int)))))
        (define-fun get ((c Cell)) U (read c))
        (define-fun finite ((v Float32)) Bool (not (or (fp.isNaN v) (fp.isInfinite v))))
        (declare-const a Float32)
        (declare-const b Float32)
        (assert (and (finite a) (finite b) (not (finite (fp.div RNE a b)))))";
    let check = |script: &str| {
        let control = CheckControl::new(&CheckLimits::default());
        super::super::equality::float_model::satisfies(&driver(script).levels, &control).is_some()
    };
    assert!(check(source));
    for conflict in [
        "(assert (finite (fp.div RNE a b)))",
        "(assert (= 3 4))",
        "(declare-const c Cell)(assert (distinct (get c) (read c)))",
        "(declare-datatype Loop ((wrap (next Loop))))",
        "(declare-datatypes ((X 0) (Y 0)) (((x (take Y))) ((y (back X)))))",
        "(declare-datatype Empty ())",
    ] {
        assert!(!check(&format!("{source}{conflict}")), "{conflict}");
    }
}

#[test]
fn constant_word_functions_require_the_original_signature_and_a_closed_body() {
    let source = "(declare-fun f ((_ BitVec 8) (_ BitVec 4)) (_ BitVec 8))
        (declare-const m (Array (_ BitVec 8) (_ BitVec 4)))
        (assert (fp.isZero ((_ to_fp 8 24) RNE (f #xff (select m #x00)))))";
    let mut query = driver(source);
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    assert_eq!(query.check(control.clone()).unwrap(), Decision::Sat);
    let text = query.model(&control).unwrap();
    let commands = query.levels.iter().flatten().collect::<Vec<_>>();
    let env = fp::judge(&commands, &text, &control).unwrap();
    let term = fp::parse("(f #x01 #x3)").unwrap();
    assert_eq!(
        env.eval(&term[0], &HashMap::new(), &control).unwrap(),
        Value::Bits(8, 0.into())
    );
    for invalid in [
        "((a (_ BitVec 4))(b (_ BitVec 8))) (_ BitVec 8) (_ bv0 8)",
        "((a (_ BitVec 8))(a (_ BitVec 4))) (_ BitVec 8) (_ bv0 8)",
        "((a (_ BitVec 8))(b (_ BitVec 4))) (_ BitVec 8) a",
        "((a (_ BitVec 8))(b (_ BitVec 4))) (_ BitVec 4) (_ bv0 4)",
        "((a (_ BitVec 8))) (_ BitVec 8) (_ bv0 8)",
    ] {
        let printed = format!(
            "((define-fun f {invalid})
            (define-fun m () (Array (_ BitVec 8) (_ BitVec 4))
            ((as const (Array (_ BitVec 8) (_ BitVec 4))) #x0)))"
        );
        assert!(
            fp::judge(&commands, &printed, &control).is_err(),
            "{invalid}"
        );
    }
    for extra in [
        "(assert (distinct (f #x00 #x0) (f #x01 #x0)))",
        "(define-fun f () Bool true)",
    ] {
        let changed = driver(&format!("{source}{extra}"));
        let refs = changed.levels.iter().flatten().collect::<Vec<_>>();
        assert!(fp::judge(&refs, &text, &control).is_err());
    }
}

#[test]
fn floating_congruence_distinguishes_core_equality_modes_and_unordered_values() {
    let check = |assertions: &str| {
        let query = driver(&format!(
            "(declare-const a Float32)(declare-const b Float32)(declare-const c Float32)
             (define-fun s () Float32 (fp.add RNE a b))
             {assertions}"
        ));
        let commands = query.levels.iter().flatten().collect::<Vec<_>>();
        let control = CheckControl::new(&CheckLimits::default());
        matches!(
            fp::finite::interval::check(&commands, &control),
            Some(fp::finite::Outcome::Unsat)
        )
    };
    assert!(check(
        "(assert (= a c))(assert (fp.geq b s))
                   (assert (not (fp.leq (fp.add RNE b c) b)))"
    ));
    assert!(check(
        "(assert (not (fp.eq a a)))(assert (= c s))
                   (assert (not (= (fp.mul RNE b c) a)))"
    ));
    for possible in [
        "(assert (= a c))(assert (not (= s (fp.add RTZ b c))))",
        "(assert (= a c))(assert (not (= s (fp.sub RNE b c))))",
        "(assert (fp.eq a c))(assert (not (= a c)))",
        "(assert (not (fp.eq a a)))(assert (not (fp.eq s a)))",
        "(assert (not (fp.eq a b)))(assert (not (= s a)))",
    ] {
        assert!(!check(possible), "{possible}");
    }
}

#[test]
fn interval_literal_conversion_needs_an_asserted_mode_and_the_correct_guard() {
    let source = "(declare-const m RoundingMode)(declare-const x Float32)
        (define-fun one () Float32 (fp.neg ((_ to_fp 8 24) RNE (_ bv4294967295 32))))
        (assert (not (= (_ bv0 32)
            (ite (and (fp.geq x one) (fp.leq x one)) (_ bv1 32) (_ bv0 32)))))
        (assert (fp.gt (fp.add m x ((_ to_fp 8 24) m (/ 1 16777216))) one))";
    let control = CheckControl::new(&CheckLimits::default());
    let query = driver(&format!("{source}(assert (= roundNearestTiesToEven m))"));
    let commands = query.levels.iter().flatten().collect::<Vec<_>>();
    assert!(matches!(
        fp::finite::interval::check(&commands, &control),
        Some(fp::finite::Outcome::Unsat)
    ));
    for predicate in ["(= m RTP)", "(not (= RNE m))", "(=> false (= m RNE))"] {
        let query = driver(&format!("{source}(assert {predicate})"));
        let commands = query.levels.iter().flatten().collect::<Vec<_>>();
        fp::judge(
            &commands,
            "((define-fun m () RoundingMode RTP)
            (define-fun x () Float32 (fp #b0 #x7f #b00000000000000000000000)))",
            &control,
        )
        .unwrap();
        assert!(fp::finite::interval::check(&commands, &control).is_none());
    }
}

#[test]
fn interval_cover_includes_both_signs_and_zero_of_a_shared_product() {
    let source = "(declare-const x Float32)(declare-const y Float32)
        (define-fun one () Float32 ((_ to_fp 8 24) #x3f800000))
        (define-fun lo () Float32 (fp.neg one))
        (assert (and (fp.leq lo x) (fp.leq x one) (fp.leq lo y) (fp.leq y one)))
        (define-fun xy () Float32 (fp.mul RNE x y))
        (define-fun square () Float32 (fp.mul RNE xy xy))";
    let refuted = |goal: &str| {
        let query = driver(&format!("{source}(assert {goal})"));
        let commands = query.levels.iter().flatten().collect::<Vec<_>>();
        matches!(
            fp::finite::interval::check(&commands, &CheckControl::new(&CheckLimits::default())),
            Some(fp::finite::Outcome::Unsat)
        )
    };
    assert!(refuted("(fp.lt square (_ +zero 8 24))"));
    for possible in [
        "(fp.leq square (_ -zero 8 24))",
        "(and (fp.gt square (_ +zero 8 24)) (fp.lt xy (_ +zero 8 24)))",
        "(and (fp.gt square (_ +zero 8 24)) (fp.gt xy (_ -zero 8 24)))",
    ] {
        assert!(!refuted(possible));
    }
}

#[test]
fn interval_refutation_needs_every_subinterval_and_ordered_operands() {
    let declarations = "(declare-const x Float32)
        (define-fun zero () Float32 (fp #b0 #x00 #b00000000000000000000000))
        (define-fun one () Float32 (fp #b0 #x7f #b00000000000000000000000))
        (define-fun half () Float32 (fp #b0 #x7e #b00000000000000000000000))";
    let bounded = "(assert (and (fp.leq zero x) (fp.leq x one)))";
    let product = "(fp.mul RNE x (fp.sub RNE one x))";
    let mut checked = driver(&format!(
        "{declarations}{bounded}(assert (fp.gt {product} half))"
    ));
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    let commands = checked.levels.iter().flatten().collect::<Vec<_>>();
    // The unsplit enclosure is [0,1]. Splitting at 1/2 excludes both halves.
    assert!(fp::finite::interval::check(&commands, &control.within_work(2)).is_none());
    assert!(matches!(
        fp::finite::interval::check(&commands, &control),
        Some(fp::finite::Outcome::Unsat)
    ));
    assert_eq!(checked.check(control.clone()).unwrap(), Decision::Unsat);

    for (formula, witness) in [
        (format!("{bounded}(assert (fp.gt {product} zero))"),"(fp #b0 #x7e #b00000000000000000000000)"),
        ("(assert (not (fp.leq x zero)))(assert (not (fp.gt (fp.mul RNE x one) zero)))".into(),"(_ NaN 8 24)"),
        ("(assert (fp.geq x (fp.neg one)))(assert (fp.leq x one))(assert (fp.gt (fp.div RNE one x) one))".into(),"(_ +zero 8 24)"),
    ] {
        let sat=driver(&format!("{declarations}{formula}"));
        let commands=sat.levels.iter().flatten().collect::<Vec<_>>();
        fp::judge(&commands,&format!("((define-fun x () Float32 {witness}))"),&control).unwrap();
        match fp::finite::interval::check(&commands,&control) {
            Some(fp::finite::Outcome::Sat(text,_))=>{fp::judge(&commands,&text,&control).unwrap();}
            Some(fp::finite::Outcome::Unsat)=>panic!("false refutation of {formula}"),
            None=>assert_eq!(witness,"(_ NaN 8 24)","{formula}"),
        }
    }
}

#[test]
fn interval_disjunctions_require_every_alternative_to_fail() {
    let control = CheckControl::new(&CheckLimits::default());
    let source = "(declare-const x Float32)
        (define-fun zero () Float32 (_ +zero 8 24))
        (define-fun one () Float32 (fp #b0 #x7f #b00000000000000000000000))
        (define-fun y () Float32 (fp.mul RNE x one))";
    for tail in ["", " (fp.lt x zero)"] {
        let query = driver(&format!(
            "{source}(assert (and (fp.geq x zero) (fp.leq x one)))
             (assert (or (not (fp.geq y zero)) (fp.gt y one){tail}))"
        ));
        let commands = query.levels.iter().flatten().collect::<Vec<_>>();
        assert!(matches!(
            fp::finite::interval::check(&commands, &control),
            Some(fp::finite::Outcome::Unsat)
        ));
    }
    let query = driver(&format!(
        "{source}(assert (not (fp.leq x zero)))
         (assert (or (fp.lt x zero) (not (fp.gt y zero))))"
    ));
    let commands = query.levels.iter().flatten().collect::<Vec<_>>();
    fp::judge(
        &commands,
        "((define-fun x () Float32 (_ NaN 8 24)))",
        &control,
    )
    .unwrap();
    assert!(!matches!(
        fp::finite::interval::check(&commands, &control),
        Some(fp::finite::Outcome::Unsat)
    ));
}

#[test]
fn interval_word_aliases_transfer_zero_only_through_asserted_equalities() {
    let control = CheckControl::new(&CheckLimits::default());
    let source = "(declare-const x Float32)
        (declare-const a (_ BitVec 32))(declare-const b (_ BitVec 32))
        (assert (fp.geq x (_ +zero 8 24)))
        (assert (= a (ite (fp.geq (fp.add RNE x x) (_ +zero 8 24)) #x00000001 #x00000000)))";
    for (tail, conflict) in [
        ("(assert (= a b))(assert (= #x00000000 b))", true),
        ("(assert (= b a))(assert (= b #x00000001))", false),
        ("(assert (not (= a b)))(assert (= b #x00000002))", false),
        ("(assert (or (= a b) true))(assert (= b #x00000000))", false),
    ] {
        let query = driver(&format!("{source}{tail}"));
        let commands = query.levels.iter().flatten().collect::<Vec<_>>();
        assert_eq!(
            matches!(
                fp::finite::interval::check(&commands, &control),
                Some(fp::finite::Outcome::Unsat)
            ),
            conflict,
            "{tail}"
        );
    }
}

#[test]
fn interval_bitcasts_need_ordered_operands_for_reversed_bounds() {
    let control = CheckControl::new(&CheckLimits::default());
    let source = "(declare-const word (_ BitVec 32))
        (define-fun x () Float32 ((_ to_fp 8 24) word))
        (define-fun zero () Float32 ((_ to_fp 8 24) #x00000000))
        (define-fun one () Float32 ((_ to_fp 8 24) #x3f800000))
        (assert (not (fp.lt zero x)))
        (assert (not (fp.gt (fp.sub RNE one ((_ to_fp 8 24) word)) zero)))";
    let query = driver(&format!("{source}(assert (not (fp.isNaN x)))"));
    let commands = query.levels.iter().flatten().collect::<Vec<_>>();
    assert!(matches!(
        fp::finite::interval::check(&commands, &control),
        Some(fp::finite::Outcome::Unsat)
    ));

    for (body, word) in [
        (source.to_owned(), "#x7fc00000"),
        (
            "(declare-const word (_ BitVec 32))
          (define-fun x () Float32 ((_ to_fp 8 24) word))
          (assert (fp.geq x (_ +oo 8 24)))
          (assert (fp.isNaN (fp.sub RNE x x)))"
                .to_owned(),
            "#x7f800000",
        ),
    ] {
        let query = driver(&body);
        let commands = query.levels.iter().flatten().collect::<Vec<_>>();
        fp::judge(
            &commands,
            &format!("((define-fun word () (_ BitVec 32) {word}))"),
            &control,
        )
        .unwrap();
        assert!(!matches!(
            fp::finite::interval::check(&commands, &control),
            Some(fp::finite::Outcome::Unsat)
        ));
    }
}

#[test]
fn product_roundoff_requires_the_same_factors_and_finite_bounds() {
    let control = CheckControl::new(&CheckLimits::default());
    let source = "(declare-const x Float32)(declare-const y Float32)
        (define-fun one () Float32 (fp #b0 #x7f #b00000000000000000000000))
        (define-fun w () Float64 ((_ to_fp 11 53) RNE x))
        (define-fun u () Float64 ((_ to_fp 11 53) RNE one))
        (assert (and (fp.leq (fp.neg u) w) (fp.leq w u)))
        (assert (and (fp.leq (fp.neg one) y) (fp.leq y one)))
        (define-fun a () Float32 (fp.mul RTP (fp.mul RNE x x) y))
        (define-fun b () Float32 (fp.mul RTN x (fp.mul RTZ y x)))
        (assert (not (fp.leq (fp.add RNA a (fp.neg b)) one)))";
    let query = driver(source);
    let commands = query.levels.iter().flatten().collect::<Vec<_>>();
    assert!(matches!(
        fp::finite::interval::check(&commands, &control),
        Some(fp::finite::Outcome::Unsat)
    ));
    for (variant, x) in [
        (
            source.replace("RTZ y x", "RTZ y y"),
            "(fp #b1 #x7f #b00000000000000000000000)",
        ),
        (
            source.replace("((_ to_fp 11 53) RNE one)", "(_ +oo 11 53)"),
            "(_ +oo 8 24)",
        ),
    ] {
        let query = driver(&variant);
        let commands = query.levels.iter().flatten().collect::<Vec<_>>();
        let model = format!(
            "((define-fun x () Float32 {x})
            (define-fun y () Float32 (fp #b0 #x7f #b00000000000000000000000)))"
        );
        fp::judge(&commands, &model, &control).unwrap();
        assert!(!matches!(
            fp::finite::interval::check(&commands, &control),
            Some(fp::finite::Outcome::Unsat)
        ));
    }
}

#[test]
fn interval_witness_replays_strict_bounds_definitions_and_aliases() {
    let source = "(declare-const x Float64)(declare-const y Float64)
        (declare-const z Float64)(declare-const m RoundingMode)
        (assert (= z (fp.mul m y y)))
        (assert (= x y))
        (assert (fp.gt x ((_ to_fp 11 53) m 0)))
        (assert (fp.lt x ((_ to_fp 11 53) m 1)))
        (assert (fp.gt z ((_ to_fp 11 53) m (/ 9 10))))
        (assert (= m RNE))";
    let mut query = driver(source);
    let commands = query.levels.iter().flatten().collect::<Vec<_>>();
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    let Some(fp::finite::Outcome::Sat(text, _)) = fp::finite::interval::check(&commands, &control)
    else {
        panic!("missing interior assignment")
    };
    fp::judge(&commands, &text, &control).unwrap();
    assert_eq!(query.check(control.clone()).unwrap(), Decision::Sat);
    fp::judge(
        &query.levels.iter().flatten().collect::<Vec<_>>(),
        &query.model(&control).unwrap(),
        &control,
    )
    .unwrap();
}

#[test]
fn affine_witnesses_must_survive_source_precision_and_rounding() {
    let source = "(declare-const x Float32)(declare-const y Float32)
        (define-fun one () Float32 (fp #b0 #x7f #b00000000000000000000000))
        (define-fun half () Float32 (fp #b0 #x7e #b00000000000000000000000))
        (define-fun w () Float32 (fp.mul RNE half x))
        (assert (and (fp.gt x half) (fp.gt y half) (fp.lt (fp.add RNE w y) one)))";
    let mut checked = driver(source);
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    let commands = checked.levels.iter().flatten().collect::<Vec<_>>();
    let Some(fp::finite::Outcome::Sat(text, _)) = affine::check(&commands, &control) else {
        panic!("expected interior point")
    };
    fp::judge(&commands, &text, &control).unwrap();
    assert_eq!(checked.check(control.clone()).unwrap(), Decision::Sat);
    let text = checked.model(&control).unwrap();
    fp::judge(
        &checked.levels.iter().flatten().collect::<Vec<_>>(),
        &text,
        &control,
    )
    .unwrap();

    // At 2^24, adding any x strictly between 0.5 and 1 rounds back to 2^24.
    let gap = driver(&format!(
        "{source}
        (define-fun big () Float32 (fp #b0 #x97 #b00000000000000000000000))
        (assert (fp.lt x one))(assert (fp.gt (fp.add RNE big x) big))"
    ));
    let commands = gap.levels.iter().flatten().collect::<Vec<_>>();
    assert!(affine::check(&commands, &control).is_none());
}

#[test]
fn shallow_angle_constraints_reach_a_checked_float_witness() {
    let problem = driver(
        "(declare-const x Float32)(declare-const y Float32)
         (define-fun one () Float32 (fp #b0 #x7f #b00000000000000000000000))
         (define-fun eighth () Float32 (fp #b0 #x7c #b00000000000000000000000))
         (assert (fp.geq x one))
         (assert (fp.lt x (fp.mul RNE eighth y)))",
    );
    let control = CheckControl::new(&CheckLimits::default());
    let commands = problem.levels.iter().flatten().collect::<Vec<_>>();
    let Some(fp::finite::Outcome::Sat(text, _)) = affine::check(&commands, &control) else {
        panic!("expected a witness with y above eight")
    };
    fp::judge(&commands, &text, &control).unwrap();
}

#[test]
fn affine_contradictions_require_finite_bounds_and_a_positive_rounded_gap() {
    let source = "(declare-const x Float32)(declare-const y Float32)
        (define-fun one () Float32 (fp #b0 #x7f #b00000000000000000000000))
        (define-fun c () Float32 (fp #b0 #x7f #b00000000000000000000000))
        (assert (and (fp.geq x one) (fp.leq x one)))
        (assert (and (fp.geq y c) (fp.leq y c)))
        (assert (fp.leq (fp.add RNE x y) one))";
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    let weights = [1, 0, 1, 0, 1];
    let verify = |query: &str, weights: &[u32]| {
        let checked = driver(query);
        let commands = checked.levels.iter().flatten().collect::<Vec<_>>();
        fp::finite::affine::refuted(&commands, weights, &control).is_some()
    };
    assert!(verify(source, &weights));
    assert!(!verify(source, &[0, 0, 0, 0, 1]));
    assert!(!verify(source, &[1, 0, 1, 0]));
    assert!(!verify(
        &source.replace("(fp.leq y c)", "(fp.geq y c)"),
        &weights
    ));
    assert!(!verify(&source.replace("#x7f", "#xff"), &weights));
    let mut contradiction = driver(source);
    let commands = contradiction.levels.iter().flatten().collect::<Vec<_>>();
    assert!(matches!(
        affine::check(&commands, &control),
        Some(fp::finite::Outcome::Unsat)
    ));
    assert_eq!(
        contradiction.check(control.clone()).unwrap(),
        Decision::Unsat
    );

    // 1 + 2^-25 is strictly above 1 over the reals, but binary32 RNE gives 1.
    let rounded = source.replace("c () Float32 (fp #b0 #x7f", "c () Float32 (fp #b0 #x66");
    assert!(!verify(&rounded, &weights));
    let mut feasible = driver(&rounded);
    assert_eq!(feasible.check(control.clone()).unwrap(), Decision::Sat);
    let commands = feasible.levels.iter().flatten().collect::<Vec<_>>();
    fp::judge(&commands, &feasible.model(&control).unwrap(), &control).unwrap();
}

#[test]
fn scaled_addends_can_break_a_rounding_tie() {
    let source = "(declare-const a Float32)(declare-const b Float32)
        (declare-const k Float32)
        (define-fun sum () Float32 (fp.add RNE a b))
        (define-fun scaled () Float32 (fp.add RNE (fp.mul RNE a k) (fp.mul RNE b k)))
        (assert (fp.eq sum a))
        (assert (fp.gt scaled (fp.mul RNE sum k)))";
    let query = driver(source);
    let control = CheckControl::new(&CheckLimits::default());
    let commands = query.levels.iter().flatten().collect::<Vec<_>>();
    let search = fp::finite::interval::boundary::search;
    let Some(fp::finite::Outcome::Sat(text, _)) = search(&commands, &control) else {
        panic!("expected different rounding after scaling");
    };
    fp::judge(&commands, &text, &control).unwrap();
    let conflict = driver(&format!("{source}(assert (fp.isZero b))"));
    let commands = conflict.levels.iter().flatten().collect::<Vec<_>>();
    assert!(search(&commands, &control).is_none());
}

#[test]
fn nullary_definitions_replay_at_adjacent_dyadic_values() {
    let source = "(declare-const x Float64)
        (declare-const y Float64)
        (define-fun one () Float64 ((_ to_fp 11 53) #x3ff0000000000000))
        (define-fun half () Float64 (fp.mul RNE one ((_ to_fp 11 53) #x3fe0000000000000)))
        (define-fun sum () Float64 (fp.add RNE x y))
        (assert (= y half))
        (assert (fp.lt x one))
        (assert (fp.eq sum (fp.add RNE one half)))";
    let control = CheckControl::new(&CheckLimits::default());
    let query = driver(source);
    let commands = query.levels.iter().flatten().collect::<Vec<_>>();
    let search = fp::finite::interval::boundary::search;
    let Some(fp::finite::Outcome::Sat(text, _)) = search(&commands, &control) else {
        panic!("no rounded sum at the strict endpoint");
    };
    fp::judge(&commands, &text, &control).unwrap();
    let conflict = driver(&format!("{source}(assert (fp.geq x one))"));
    let commands = conflict.levels.iter().flatten().collect::<Vec<_>>();
    assert!(search(&commands, &control).is_none());
}

#[test]
fn boundary_candidates_must_satisfy_the_original_fp_equalities() {
    let source = "
        (declare-const x Float32)(declare-const y Float32)(declare-const z Float32)
        (define-fun one () Float32 (fp #b0 #x7f #b00000000000000000000000))
        (define-fun half () Float32 (fp #b0 #x7e #b00000000000000000000000))
        (define-fun zero () Float32 (fp #b0 #x00 #b00000000000000000000000))
        (assert (and (fp.geq x zero) (fp.geq y zero) (fp.leq x one) (fp.leq y one)))
        (assert (let ((r (fp.add RNE (fp.mul RNE x x) (fp.mul RNE y y))))
                  (and (fp.leq r one) (fp.eq z r) (not (fp.leq z half)))))";
    let mut query = driver(source);
    query.quantified = true;
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    let commands = query.levels.iter().flatten().collect::<Vec<_>>();
    let search = fp::finite::interval::boundary::search;
    assert!(search(&commands, &control.within_work(8)).is_none());
    let Some(fp::finite::Outcome::Sat(text, _)) = search(&commands, &control) else {
        panic!("missing witness")
    };
    fp::judge(&commands, &text, &control).unwrap();
    assert_eq!(query.check(control.clone()).unwrap(), Decision::Sat);
    let commands = query.levels.iter().flatten().collect::<Vec<_>>();
    fp::judge(&commands, &query.model(&control).unwrap(), &control).unwrap();
    // Native equality merges opposite zeros. Source equality rejects the
    // otherwise valid candidate, while fp.eq accepts it.
    for (op, expected) in [("=", false), ("fp.eq", true)] {
        let q = driver(&format!("{source}(assert ({op} zero (fp.neg zero)))"));
        let commands = q.levels.iter().flatten().collect::<Vec<_>>();
        assert_eq!(search(&commands, &control).is_some(), expected);
    }
}

#[test]
fn propagated_casts_keep_arithmetic_inputs_ordered_and_recheck_outputs() {
    let source = "(declare-const x Float32)(declare-const y Float32)(declare-const bound Float32)
        (define-fun wide () Float64 ((_ to_fp 11 53) RNE x))
        (define-fun quotient () Float64 (fp.div RNE wide wide))
        (define-fun back () Float32 ((_ to_fp 8 24) RNE quotient))
        (declare-const z Float32)
        (define-fun neg () Float32 (fp.neg back))
        (define-fun link () Bool (= y neg))
        (define-fun again () Float32 (fp.neg y))
        (define-fun next () Bool (= z again))
        (define-fun cmp () Bool (fp.geq x bound))
        (define-fun below () Bool (not cmp))
        (define-fun ordered () Bool (fp.eq y y))
        (define-fun goal () Bool (and link below ordered next))
        (assert goal)";
    let check = |input: &str| {
        let q = driver(input);
        let commands = q.levels.iter().flatten().collect::<Vec<_>>();
        let control = CheckControl::new(&CheckLimits::default());
        propagation::propose(&commands, &control).map(|(text, _)| {
            fp::judge(&commands, &text, &control).unwrap();
        })
    };
    assert!(check(source).is_some());
    assert!(check(&format!("{source}(assert cmp)")).is_none());
}

#[test]
fn propagated_fp_values_survive_repeated_definitions_and_recheck() {
    let mut source = String::from(
        "(declare-const x Float32)(declare-const y Float32)(declare-const z Float32)
        (define-fun a () Float32 x)(define-fun b () Float32 y)
        (define-fun sum () Float32 (fp.add RNE a a))
        (define-fun product () Float32 (fp.mul RNE a b))
        (define-fun bind () Bool (= sum b))
        (define-fun cmp () Bool (fp.gt product z))
        (define-fun no () Bool (not cmp))
        (define-fun step0 () Bool (and bind no))",
    );
    for i in 1..512 {
        source.push_str(&format!(
            "(define-fun step{i} () Bool (and step{} no))",
            i - 1
        ));
    }
    source.push_str("(assert step511)");
    let mut checked = driver(&source);
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    let commands = checked.levels.iter().flatten().collect::<Vec<_>>();
    assert!(propagation::propose(&commands, &control.within_work(8)).is_none());
    let (text, _) = propagation::propose(&commands, &control).unwrap();
    assert!(fp::judge_flat(&commands, "()", &control).is_err());
    fp::judge_flat(&commands, &text, &control).unwrap();
    assert_eq!(checked.check(control.clone()).unwrap(), Decision::Sat);
    let model = checked.model(&control).unwrap();
    let invalid = driver(&format!("{source}(assert cmp)"));
    let commands = invalid.levels.iter().flatten().collect::<Vec<_>>();
    assert!(fp::judge_flat(&commands, &model, &control).is_err());
    assert!(propagation::propose(&commands, &control).is_none());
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
