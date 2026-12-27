use super::*;
use crate::query::{CancellationToken, CheckLimits};
use crate::reader::{FormReader, ReadOutcome};

#[cfg(feature = "certify")]
#[test]
fn ufdt_universal_instances_use_selectors_and_boolean_arguments() {
    let mut driver = Driver::new("UFDT").unwrap();
    driver.set_ground_checks(true);
    commands(
        &mut driver,
        "(declare-datatype D ((end) (next (tail D))))
        (declare-fun a () D)(declare-fun f (D) D)(declare-fun p (Bool) Bool)
        (assert (forall ((x Bool)) (= (p x) (not x))))
        (assert (= (f end) end))
        (assert (forall ((a D)) (= (f (next a)) (next a))))
        (assert (p (= (f a) a)))",
    );
    assert!(finite::refutes(&driver.levels, &control()).is_some());
    assert_eq!(driver.check(control()).unwrap(), Decision::Unsat);
}

#[cfg(feature = "certify")]
#[test]
fn ufdt_instances_follow_fresh_witnesses_across_sorts() {
    let mut driver = Driver::new("UFDT").unwrap();
    driver.set_ground_checks(true);
    commands(
        &mut driver,
        "(declare-datatype D ((end) (next (tail D))))
        (declare-sort U 0)(declare-fun f (U) D)
        (declare-sort V 0)(declare-fun g (V) D)
        (assert (forall ((x U)) (=> ((_ is next) (f x))
            (exists ((y V)) (= (g y) (tail (f x)))))))
        (assert (forall ((x V)) (distinct (g x) end)))
        (assert (not (=> (exists ((x U)) (= (f x) (next end))) false)))",
    );
    assert!(finite::refutes(&driver.levels, &control()).is_some());
    assert_eq!(driver.check(control()).unwrap(), Decision::Unsat);
}

#[cfg(feature = "certify")]
#[test]
fn ufdt_witnesses_do_not_alias_or_escape_their_scope() {
    for extra in [
        "(assert (forall ((x D)) (exists ((y D)) (= y (next x)))))",
        "(assert (forall ((x D)) (exists ((x D)) (distinct x end))))",
        "(assert (not (exists ((x D)) (distinct x x))))",
        "(assert (= false (exists ((x D)) (distinct x x))))",
        "(declare-const axiom.fd.w0 D)(assert (distinct axiom.fd.w0 end))",
    ] {
        let mut driver = Driver::new("UFDT").unwrap();
        commands(
            &mut driver,
            &format!(
                "(declare-datatype D ((end) (next (tail D))))
            (assert (exists ((x D)) (= x end)))
            (assert (forall ((x D)) (= x x))) {extra}"
            ),
        );
        assert!(
            finite::refutes(&driver.levels, &control()).is_none(),
            "{extra}"
        );
    }
}

#[cfg(feature = "certify")]
#[test]
fn ufdt_samples_never_replace_existentials_or_negative_universals() {
    for formula in [
        "(exists ((x D)) (distinct x end))",
        "(not (forall ((x D)) (= x end)))",
        "(forall ((x D)) (exists ((y D)) (distinct x y)))",
        "(forall ((x D)) (not (forall ((y D)) (= x y))))",
        "(forall ((x D)) (= x end))",
    ] {
        let mut driver = Driver::new("UFDT").unwrap();
        commands(
            &mut driver,
            &format!(
                "(declare-datatype D ((end) (next (tail D))))
             (assert (forall ((x D)) (= x x)))(assert {formula})"
            ),
        );
        assert!(
            finite::refutes(&driver.levels, &control()).is_none(),
            "{formula}"
        );
    }
}

#[cfg(feature = "certify")]
#[test]
fn ufdt_replays_all_free_sort_assertions_and_excludes_sums() {
    let mut driver = Driver::new("UFDT").unwrap();
    driver.set_ground_checks(true);
    commands(
        &mut driver,
        "(declare-sort U 0)
         (declare-fun r (U U) Bool)
         (assert (forall ((x U) (y U)) (! (= (r x y) (= x y)) :pattern ((r x y)))))
         (assert (exists ((x U) (y U)) (not (r x y))))",
    );
    assert_eq!(driver.check(control()).unwrap(), Decision::Sat);
    driver.push(Some(1)).unwrap().unwrap();
    commands(&mut driver, "(assert (forall ((x U) (y U)) (r x y)))");
    let rejected = |driver: &Driver| {
        let query = driver.prepare(&control()).unwrap();
        assert!(finite::free_sort_model(&driver.levels, &query.binding, &control()).is_none());
    };
    rejected(&driver);
    driver.pop(Some(1)).unwrap().unwrap();
    assert_eq!(driver.check(control()).unwrap(), Decision::Sat);
    commands(&mut driver, "(declare-datatype D ((a) (b)))");
    rejected(&driver);
}

#[cfg(feature = "certify")]
#[test]
fn ufdt_products_replay_every_field_and_constructor_tuple() {
    let mut driver = Driver::new("UFDT").unwrap();
    driver.set_ground_checks(true);
    commands(
        &mut driver,
        "(declare-sort U 0)
         (declare-datatypes ((Box 0) (Pair 0)) (((box (contents Pair))) ((pair (key U) (flag Bool)))))
         (declare-const a U)
         (declare-const b U)
         (assert (distinct a b))
         (assert (forall ((x U) (p Bool)) (= (key (contents (box (pair x p)))) x)))",
    );
    let accepts = |driver: &Driver| {
        let query = driver.prepare(&control()).unwrap();
        finite::free_sort_model(&driver.levels, &query.binding, &control()).is_some()
    };
    assert!(accepts(&driver));
    for conflict in [
        "(assert (forall ((x Box)) (flag (contents x))))",
        "(assert (= (pair a true) (pair b true)))",
        "(assert (exists ((x U) (y Bool)) (distinct (flag (pair x y)) y)))",
        "(assert (exists ((x Pair)) (distinct x (pair (key x) (flag x)))))",
    ] {
        driver.push(Some(1)).unwrap().unwrap();
        commands(&mut driver, conflict);
        assert!(!accepts(&driver), "{conflict}");
        driver.pop(Some(1)).unwrap().unwrap();
    }
}

#[cfg(feature = "certify")]
#[test]
fn expanded_record_rows_preserve_other_function_arguments() {
    let mut driver = Driver::new("UFDT").unwrap();
    driver.set_ground_checks(true);
    commands(
        &mut driver,
        "(declare-datatype Cell ((cell (bit Bool))))
         (declare-fun flag (Cell Bool Cell) Bool)
         (assert (forall ((x Cell) (b Bool) (y Cell)) (= (flag x b y) b)))",
    );
    let accepts = |driver: &Driver| {
        let query = driver.prepare(&control()).unwrap();
        finite::free_sort_model(&driver.levels, &query.binding, &control()).is_some()
    };
    assert!(accepts(&driver));
    commands(
        &mut driver,
        "(assert (exists ((x Cell)) (distinct (flag x (bit x) x) (bit x))))",
    );
    assert!(!accepts(&driver));
}

#[cfg(feature = "certify")]
#[test]
fn finite_ufdt_models_cover_nested_binders_and_restore_shadowed_names() {
    let mut driver = Driver::new("UFDT").unwrap();
    driver.set_ground_checks(true);
    commands(
        &mut driver,
        "(declare-sort U 0)
        (declare-datatype D ((leaf) (box (item U))))
        (declare-fun f (U) D)
        (assert (forall ((x U)) (and (exists ((x U)) ((_ is leaf) (f x)))
           (exists ((y U)) (distinct x y)))))
        (assert (exists ((x U)) (= (f x) (box x))))",
    );
    assert_eq!(driver.check(control()).unwrap(), Decision::Sat);
    driver.push(Some(1)).unwrap().unwrap();
    commands(&mut driver, "(assert (forall ((x U)) ((_ is leaf) (f x))))");
    assert!(finite::satisfies(&driver.levels, &control()).is_none());
    driver.pop(Some(1)).unwrap().unwrap();
    assert_eq!(driver.check(control()).unwrap(), Decision::Sat);
}

#[cfg(feature = "certify")]
#[test]
fn finite_ufdt_bounded_failure_never_supplies_a_decision() {
    for tail in [
        "(assert (forall ((u U)) (exists ((u U)) (distinct u u))))",
        "(declare-fun axiom.fd.0.0 () U)(assert (forall ((x U)) (= x x)))",
        "(assert (forall ((x D)) (= x x)))",
        "(assert (forall ((x U)) (let ((x false)) x)))",
        "(declare-fun a () U)(declare-fun b () U)(declare-fun c () U)
         (declare-fun d () U)(declare-fun e () U)(declare-fun f () U)(declare-fun g () U)
         (assert (distinct a b c d e f g))(assert (forall ((x U)) (= x x)))",
    ] {
        let mut driver = Driver::new("UFDT").unwrap();
        commands(
            &mut driver,
            &format!("(declare-sort U 0)(declare-datatype D ((unit))){tail}"),
        );
        assert!(
            finite::satisfies(&driver.levels, &control()).is_none(),
            "{tail}"
        );
    }
}

#[cfg(feature = "certify")]
#[test]
fn forced_word_comparisons_keep_signedness_and_literal_widths() {
    for (goal, contradiction) in [
        ("(bvule ((_ zero_extend 8) #x00) (read i))", true),
        ("(bvsle ((_ zero_extend 8) #x00) (read i))", false),
        ("(bvuge ((_ sign_extend 8) #x80) #xff80)", true),
        ("(bvuge ((_ zero_extend 8) #x80) #xff80)", false),
        ("(not (= (_ bv10 16) #x0000))", true),
        ("(not (= (_ bv10 16) #x000a))", false),
    ] {
        let mut driver = Driver::new("UFBVDTNIRA").unwrap();
        driver.set_ground_checks(true);
        commands(
            &mut driver,
            &format!(
                "(declare-fun read (Int) (_ BitVec 16))
             (assert (not (forall ((i Int)) (=> (> i 0) {goal}))))"
            ),
        );
        let prepared = driver.prepare(&control()).unwrap();
        assert_eq!(
            input::Family::Word
                .refute_comparisons(&prepared.source, &control())
                .unwrap(),
            contradiction,
            "{goal}"
        );
        if contradiction {
            assert_eq!(driver.check(control()).unwrap(), Decision::Unsat);
        }
    }
}

#[cfg(feature = "certify")]
#[test]
fn forced_word_comparisons_do_not_merge_scopes_or_choose_branches() {
    let mut driver = Driver::new("AUFBVDTNIRA").unwrap();
    commands(
        &mut driver,
        "(declare-const i Int)
        (declare-const a (Array Int (_ BitVec 8)))
        (assert (or (= i 0) (bvult (select a i) #x00)))
        (assert (exists ((i Int)) (= (select a i) #x00)))
        (assert (exists ((i Int)) (= (select a i) #xff)))",
    );
    let prepared = driver.prepare(&control()).unwrap();
    assert!(!input::Family::Word
        .refute_comparisons(&prepared.source, &control())
        .unwrap());
}

#[cfg(feature = "certify")]
#[test]
fn forced_fp_comparisons_combine_ground_facts_with_local_witnesses() {
    for source in [
        "(declare-const x Float32)
         (assert (= x (fp #b0 #x00 #b00000000000000000000001)))
         (assert (not (=> (> i 0) (=> (fp.gt x (fp #b0 #x7f #b00000000000000000000000)) p))))",
        "(assert (not (forall ((x Float32) (y Int))
            (=> (< y i) (=> (fp.gt x (_ +zero 8 24)) (not (fp.isZero x)))))))",
        "(assert (exists ((x Float32)) (and p (= i 0)
            (not (or (fp.isZero x) (not (= x (_ -zero 8 24))))))))",
    ] {
        let mut driver = Driver::new("UFFPDTNIRA").unwrap();
        driver.set_ground_checks(true);
        commands(&mut driver, "(declare-const i Int) (declare-const p Bool)");
        commands(&mut driver, source);
        assert_eq!(
            driver.check(control()).unwrap(),
            Decision::Unsat,
            "{source}"
        );
    }
}

#[cfg(feature = "certify")]
#[test]
fn forced_fp_comparisons_respect_branch_choices_and_distinct_witnesses() {
    for source in [
        "(assert (or (= i 0) (fp.isNaN x)))",
        "(assert (=> (= i 0) (fp.isNaN x)))",
        "(assert (not (and (= i 0) (fp.isZero x))))",
        "(assert (ite (= i 0) (fp.isNaN x) (fp.isZero x)))",
        "(assert (exists ((x Float32)) (and (= i 0) (fp.isNaN x))))
         (assert (exists ((x Float32)) (and (= i 0) (fp.isZero x))))",
        "(assert (not (forall ((x Float32)) (=> (= i 0) (fp.isZero x)))))",
        "(assert (and (= i 0) (fp.eq x (_ -zero 8 24)) (distinct x (_ +zero 8 24))))",
    ] {
        let mut driver = Driver::new("UFFPDTNIRA").unwrap();
        commands(
            &mut driver,
            "(declare-const i Int) (declare-const x Float32) (assert (fp.isZero x))",
        );
        commands(&mut driver, source);
        let prepared = driver.prepare(&control()).unwrap();
        assert!(
            !input::Family::Float
                .refute_comparisons(&prepared.source, &control())
                .unwrap(),
            "{source}"
        );
    }
}

#[cfg(feature = "certify")]
#[test]
fn mixed_float_function_bounds_apply_to_goal_witnesses() {
    let mut driver = Driver::new("UFFPDTNIRA").unwrap();
    driver.set_ground_checks(true);
    commands(
        &mut driver,
        "(declare-fun step (Float32) Float32)
         (assert (forall ((i Int)) (= i i)))
         (assert (forall ((x Float32) (y Float32))
             (=> (fp.gt x y) (fp.geq (step x) y))))
         (assert (not (forall ((x Float32))
             (=> (fp.isInfinite x)
                 (=> (fp.isPositive x)
                     (let ((v (step x))) (fp.gt v (_ +zero 8 24))))))))",
    );
    assert_eq!(driver.check(control()).unwrap(), Decision::Unsat);
}

#[cfg(feature = "certify")]
#[test]
fn quantified_float_refutation_follows_definitions_across_scopes() {
    let mut driver = Driver::new("UFFPDTNIRA").unwrap();
    driver.set_ground_checks(true);
    commands(
        &mut driver,
        "(declare-datatypes ((Box 0)) (((box (payload Int)))))
         (define-fun unused ((b Box)) Int (payload b))
         (assert (forall ((i Int)) (= i i)))
         (define-fun is_zero ((f Float32)) Bool (fp.isZero f))
         (define-fun zero_ok ((x Float32)) Bool (is_zero x))
         (declare-const z Float32)
         (assert (= z (fp #b0 #x00 #b00000000000000000000000)))",
    );
    driver.push(Some(1)).unwrap().unwrap();
    commands(
        &mut driver,
        "(assert (not (forall ((f Float32)) (=> (= f z) (zero_ok f)))))",
    );
    assert_eq!(driver.check(control()).unwrap(), Decision::Unsat);
    driver.pop(Some(1)).unwrap().unwrap();
    commands(&mut driver, "(assert (zero_ok z))");
    assert_eq!(driver.check(control()).unwrap(), Decision::Unknown);
}

#[cfg(feature = "certify")]
#[test]
fn mixed_float_witnesses_preserve_nested_scopes_and_polarities() {
    for (claim, expected) in [
        ("(fp.isZero y)", Decision::Unsat),
        ("(fp.isNaN y)", Decision::Unknown),
    ] {
        let mut driver = Driver::new("UFFPDTNIRA").unwrap();
        driver.set_ground_checks(true);
        commands(
            &mut driver,
            &format!(
                "(declare-fun user_value () Float32)
                (assert (fp.isNaN user_value))
                (assert (forall ((i Int)) (= i i)))
                (assert (not (forall ((x Float32))
                    (=> (fp.isZero x)
                        (let ((z (fp.neg x)))
                            (forall ((y Float32)) (=> (= y z) {claim})))))))"
            ),
        );
        let limits = CheckLimits {
            timeout: Some(std::time::Duration::from_secs(4)),
            ..CheckLimits::default()
        };
        assert_eq!(
            driver.check(Rc::new(CheckControl::new(&limits))).unwrap(),
            expected,
            "{claim}"
        );
    }
}

#[cfg(feature = "certify")]
#[test]
fn mixed_float_refutation_never_reinterprets_shadowed_names() {
    for source in [
        "(define-fun |fp.isNaN| ((x Float32)) Bool true)
         (assert (|fp.isNaN| (_ +zero 8 24)))",
        "(declare-datatype D ((c (|fp.isNaN| Bool))))
         (assert (|fp.isNaN| (c true)))",
        "(declare-const z Float32)
         (assert (let ((z (_ NaN 8 24))) (fp.isNaN z)))
         (assert (fp.isZero z))",
    ] {
        let mut driver = Driver::new("UFFPDTNIRA").unwrap();
        driver.set_ground_checks(true);
        commands(&mut driver, source);
        assert_eq!(
            driver.check(control()).unwrap(),
            Decision::Unknown,
            "{source}"
        );
    }
}

#[cfg(feature = "certify")]
#[test]
fn mixed_word_refutation_uses_only_live_whole_assertions() {
    let mut driver = Driver::new("UFBVDTLIA").unwrap();
    driver.set_ground_checks(true);
    commands(
        &mut driver,
        "(assert (forall ((i Int)) (= i i)))
         (declare-fun x () (_ BitVec 8))
         (declare-const p Bool)
         (assert (= (bvand x #xf0) #x00))
         (assert (or p (distinct x (bvand x #x0f))))",
    );
    assert_eq!(driver.check(control()).unwrap(), Decision::Unknown);
    driver.push(Some(1)).unwrap().unwrap();
    commands(&mut driver, "(assert (not p))");
    assert_eq!(driver.check(control()).unwrap(), Decision::Unsat);
    driver.pop(Some(1)).unwrap().unwrap();
    assert_eq!(driver.check(control()).unwrap(), Decision::Unknown);
}

#[cfg(feature = "certify")]
#[test]
fn mixed_word_refutation_keeps_quantifiers_and_lexical_definitions() {
    let mut driver = Driver::new("UFBVDTLIA").unwrap();
    driver.set_ground_checks(true);
    commands(
        &mut driver,
        "(declare-fun p ((_ BitVec 8)) Bool)
         (assert (forall ((x (_ BitVec 8))) (p x)))
         (assert (forall ((i Int)) (= i i)))
         (declare-const x (_ BitVec 8))
         (define-fun add_x ((y (_ BitVec 8))) (_ BitVec 8) (bvadd x y))
         (assert (= x #x01))
         (assert (let ((x #x00)) (= (add_x x) #x01)))",
    );
    driver.push(Some(1)).unwrap().unwrap();
    commands(
        &mut driver,
        "(assert (not (forall ((x (_ BitVec 8)))
             (! (= (add_x x) (bvadd #x01 x)) :pattern ((add_x x))))))",
    );
    assert_eq!(driver.check(control()).unwrap(), Decision::Unsat);
    driver.pop(Some(1)).unwrap().unwrap();
    assert_eq!(driver.check(control()).unwrap(), Decision::Unknown);
}

#[cfg(feature = "certify")]
#[test]
fn mixed_word_fragment_never_splits_a_disjunction() {
    let mut driver = Driver::new("UFBVDTLIA").unwrap();
    driver.set_ground_checks(true);
    commands(
        &mut driver,
        "(declare-const x (_ BitVec 8))
         (declare-const i Int)
         (assert (= x #x00))
         (assert (or (distinct x #x00) (= i 1)))",
    );
    assert_eq!(driver.check(control()).unwrap(), Decision::Unknown);
}

#[cfg(feature = "certify")]
#[test]
fn mixed_word_probe_preserves_shadowing_and_definitions() {
    let mut driver = Driver::new("UFBVDTLIA").unwrap();
    driver.set_ground_checks(true);
    commands(
        &mut driver,
        "(assert (forall ((i Int)) (= i i)))
         (declare-const x (_ BitVec 4))
         (define-fun y () (_ BitVec 4) (bvnot x))
         (assert (= x #x0))
         (assert (= y #xf))
         (assert (let ((x #xf)) (= x #xf)))",
    );
    assert_eq!(driver.check(control()).unwrap(), Decision::Unknown);
}

#[cfg(feature = "certify")]
#[test]
fn native_word_model_replay_checks_wide_quantified_source_and_profile() {
    let source = "(assert (forall ((x (_ BitVec 65)))
        (= ((_ extract 64 0) (concat (_ bv0 1) x)) x)))";
    for enabled in [false, true] {
        let mut driver = Driver::new("AUFBVDTLIA").unwrap();
        driver.set_ground_checks(enabled);
        commands(&mut driver, source);
        assert_eq!(
            driver.check(control()).unwrap(),
            if enabled {
                Decision::Sat
            } else {
                Decision::Unknown
            }
        );
    }
}

#[cfg(feature = "certify")]
#[test]
fn native_word_model_replay_keeps_false_roots_and_existing_refutations() {
    for source in [
        "(assert (forall ((x (_ BitVec 4))) (distinct x x)))",
        "(assert (forall ((x (_ BitVec 4))) (= x x)))(assert false)",
        "(declare-const i Int)(assert (forall ((x (_ BitVec 4))) (= x x)))
            (assert (distinct i i))",
        "(declare-fun f ((_ BitVec 4)) (_ BitVec 4))
            (assert (forall ((x (_ BitVec 4))) (distinct (f x) (f x))))",
    ] {
        let mut driver = Driver::new("AUFBVDTLIA").unwrap();
        driver.set_ground_checks(true);
        commands(&mut driver, source);
        assert_eq!(driver.check(control()).unwrap(), Decision::Unsat);
    }
}

#[cfg(feature = "certify")]
#[test]
fn native_word_model_replay_keeps_query_assumptions() {
    let mut driver = Driver::new("AUFBVDTLIA").unwrap();
    driver.set_ground_checks(true);
    commands(
        &mut driver,
        "(declare-const p Bool)
        (assert (forall ((x (_ BitVec 4))) (and p (= x x))))",
    );
    let mut reader = FormReader::new("word assumption");
    reader.feed(b"(check-sat-assuming ((not p)))").unwrap();
    reader.finish();
    let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
        panic!("missing assumption")
    };
    assert_eq!(
        driver.check_assuming(form, control()).unwrap().unwrap(),
        Decision::Unsat
    );
}

#[test]
fn deep_let_scopes_preserve_checked_boolean_answers() {
    for value in [false, true] {
        let mut body = "(not x)".to_owned();
        for _ in 0..164 {
            body = format!("(let ((x {value})) {body})");
        }
        let mut driver = Driver::new("UFNIRA").unwrap();
        commands(&mut driver, &format!("(assert {body})"));
        assert!(driver.prepare(&control()).is_ok());
        #[cfg(feature = "certify")]
        assert_eq!(
            driver.check(control()).unwrap(),
            if value {
                Decision::Unsat
            } else {
                Decision::Unknown
            }
        );
    }
}

#[test]
fn deep_definition_aliases_remain_bounded() {
    let mut text = "(define-fun a0 () Bool true)".to_owned();
    for index in 1..200 {
        text.push_str(&format!("(define-fun a{index} () Bool a{})", index - 1));
    }
    text.push_str("(assert a199)");
    let mut driver = Driver::new("UFNIRA").unwrap();
    commands(&mut driver, &text);
    assert!(driver.prepare(&control()).is_err());
}

#[test]
fn conversion_capture_keeps_widths_and_operator_identities_separate() {
    let (_, prepared) = prepared(
        "(declare-const a (_ BitVec 8))(declare-const b (_ BitVec 16))
        (declare-const i Int)
        (assert (= (ubv_to_int a) i))(assert (= (ubv_to_int b) i))
        (assert (= ((_ int_to_bv 8) i) a))
        (assert (= ((_ int_to_bv 16) i) b))",
    );
    let unsigned = prepared
        .binding
        .erased()
        .functions
        .iter()
        .filter(|key| matches!(&key.operator, source::Operator::Theory(name, _) if name == "ubv_to_int"))
        .collect::<Vec<_>>();
    assert_eq!(unsigned.len(), 2);
    assert_eq!(unsigned[0].operator, unsigned[1].operator);
    assert_ne!(unsigned[0].signature, unsigned[1].signature);
    let words = prepared
        .binding
        .erased()
        .functions
        .iter()
        .filter(
            |key| matches!(&key.operator, source::Operator::Theory(name, _) if name == "int_to_bv"),
        )
        .collect::<Vec<_>>();
    assert_eq!(words.len(), 2);
    assert_ne!(words[0].operator, words[1].operator);
    assert_ne!(words[0].signature, words[1].signature);
}

#[test]
fn conversion_capture_preserves_integer_contexts_and_scopes() {
    for logic in ["AUFBVDTNIRA", "UFNRA"] {
        let mut driver = Driver::new(logic).unwrap();
        commands(
            &mut driver,
            "(declare-const b (_ BitVec 8))(declare-const r Real)
            (define-fun word ((i Int)) (_ BitVec 8) ((_ int_to_bv 8) i))
            (define-fun amount ((x (_ BitVec 8))) Int (ubv_to_int x))
            (assert (= (to_real (amount b)) r))
            (assert (< (ubv_to_int b) 256))",
        );
        driver.push(Some(1)).unwrap().unwrap();
        commands(
            &mut driver,
            "(assert (= ((_ int_to_bv 8) 1) ((_ int_to_bv 8) 1)))
            (assert (= ((_ int_to_bv 8) (+ (- 1) (* 2 3))) b))
            (assert (let ((x (word (- 1))))
                (= (ubv_to_int x) (ubv_to_int ((_ int_to_bv 8) 255)))))",
        );
        for pop in [false, true] {
            if pop {
                driver.pop(Some(1)).unwrap().unwrap();
            }
            let prepared = driver.prepare(&control()).unwrap();
            input::check(&prepared.source, &driver.logic, &driver.levels, &control()).unwrap();
            for term in &prepared.source.terms {
                if let source::Operator::Theory(name, _) = &term.operator {
                    match name.as_str() {
                        "ubv_to_int" => assert_eq!(term.sort, source::Sort::Int),
                        "int_to_bv" => assert_eq!(
                            prepared.source.terms[term.arguments[0]].sort,
                            source::Sort::Int
                        ),
                        _ => {}
                    }
                }
            }
        }
    }
}

#[test]
fn conversion_names_reserve_unquoted_symbols_and_preserve_quoted_declarations() {
    for name in ["ubv_to_int", "int_to_bv"] {
        for text in [
            format!("(declare-const {name} Int)(assert false)"),
            format!("(declare-fun {name} (Int) Int)(assert false)"),
            format!("(define-fun {name} ((x Int)) Int x)(assert false)"),
            format!("(assert (forall (({name} Int)) false))"),
        ] {
            let mut driver = Driver::new("AUFBVDTNIRA").unwrap();
            commands(&mut driver, &text);
            assert!(driver.prepare(&control()).is_err(), "{text}");
        }
        let (_, prepared) = prepared(&format!(
            "(declare-const i Int)(declare-fun |{name}| (Int) Int)
            (assert (= (|{name}| i) i))"
        ));
        assert!(prepared.source.terms.iter().any(|term| matches!(
            term.operator,
            source::Operator::Declared(_)
        ) && !term.arguments.is_empty()));
    }
}

#[test]
fn conversion_integer_contexts_reject_real_operands() {
    for logic in ["AUFBVDTNIRA", "UFNRA"] {
        for text in [
            "(assert (= ((_ int_to_bv 8) 1.0) #x00))",
            "(declare-const r Real)(assert (= ((_ int_to_bv 8) r) #x00))",
            "(assert (= ((_ int_to_bv 8) (+ 1 1.0)) #x00))",
            "(declare-const r Real)(assert (= ((_ int_to_bv 8) (- r)) #x00))",
        ] {
            let mut driver = Driver::new(logic).unwrap();
            commands(&mut driver, text);
            assert!(driver.prepare(&control()).is_err(), "{logic}: {text}");
        }
    }
}

#[test]
fn conversion_source_signatures_accept_only_exact_operand_and_index_types() {
    use source::{signature, Sort::*};
    assert_eq!(
        signature("ubv_to_int", &[], &[BitVec(8)]).unwrap(),
        (false, Int)
    );
    assert_eq!(
        signature("int_to_bv", &[16], &[Int]).unwrap(),
        (false, BitVec(16))
    );
    for (name, indices, arguments) in [
        ("ubv_to_int", vec![8], vec![BitVec(8)]),
        ("ubv_to_int", vec![], vec![]),
        ("ubv_to_int", vec![], vec![Int]),
        ("ubv_to_int", vec![], vec![Bool]),
        ("ubv_to_int", vec![], vec![BitVec(0)]),
        ("ubv_to_int", vec![], vec![BitVec(8), BitVec(8)]),
        ("int_to_bv", vec![], vec![Int]),
        ("int_to_bv", vec![0], vec![Int]),
        ("int_to_bv", vec![8, 8], vec![Int]),
        ("int_to_bv", vec![8], vec![]),
        ("int_to_bv", vec![8], vec![Real]),
        ("int_to_bv", vec![8], vec![BitVec(8)]),
        ("int_to_bv", vec![8], vec![Bool]),
        ("int_to_bv", vec![8], vec![Int, Int]),
    ] {
        assert!(
            signature(name, &indices, &arguments).is_err(),
            "{name} {indices:?} {arguments:?}"
        );
    }
    for text in [
        "(assert (= ((_ int_to_bv -1) 0) #x00))",
        "(assert (= ((_ int_to_bv 4294967296) 0) #x00))",
        "(assert (= ((_ int_to_bv 8) 1.5) #x00))",
        "(assert (= ((_ int_to_bv 8) #x00) #x00))",
        "(assert (= (ubv_to_int 1) 0))",
        "(assert (= ((_ ubv_to_int 8) #x00) 0))",
    ] {
        let mut driver = Driver::new("AUFBVDTNIRA").unwrap();
        commands(&mut driver, text);
        assert!(driver.prepare(&control()).is_err(), "{text}");
    }
}

#[test]
fn conversion_forged_nodes_are_rejected_by_input_and_binding_checks() {
    use source::{Operator, Sort};
    for alteration in 0..8 {
        let (driver, prepared) = prepared(
            "(declare-const r Real)(declare-const b (_ BitVec 8))(declare-const i Int)
            (assert (= r r))(assert (= b b))(assert (= i i))
            (assert (= ((_ int_to_bv 8) i) b))
            (assert (= (ubv_to_int b) i))",
        );
        let Prepared {
            mut source,
            binding,
        } = prepared;
        drop(binding);
        let snapshot = Rc::get_mut(&mut source).unwrap();
        let word = snapshot
            .terms
            .iter()
            .position(
                |term| matches!(&term.operator, Operator::Theory(name, _) if name == "int_to_bv"),
            )
            .unwrap();
        let unsigned = snapshot
            .terms
            .iter()
            .position(
                |term| matches!(&term.operator, Operator::Theory(name, _) if name == "ubv_to_int"),
            )
            .unwrap();
        let value = |sort: Sort| {
            snapshot
                .terms
                .iter()
                .position(|term| {
                    matches!(term.operator, Operator::Declared(_)) && term.sort == sort
                })
                .unwrap()
        };
        let real = value(Sort::Real);
        let bits = value(Sort::BitVec(8));
        let integer = value(Sort::Int);
        assert!(real < word && bits < word && integer < unsigned);
        match alteration {
            0 => snapshot.terms[word].sort = Sort::BitVec(16),
            1 => snapshot.terms[word].operator = Operator::Theory("int_to_bv".into(), vec![]),
            2 => snapshot.terms[word].operator = Operator::Theory("int_to_bv".into(), vec![0]),
            3 => snapshot.terms[word].operator = Operator::Theory("int_to_bv".into(), vec![8, 8]),
            4 => snapshot.terms[unsigned].operator = Operator::Theory("ubv_to_int".into(), vec![8]),
            5 => snapshot.terms[word].arguments[0] = real,
            6 => snapshot.terms[word].arguments[0] = bits,
            7 => snapshot.terms[unsigned].arguments[0] = integer,
            _ => unreachable!(),
        }
        assert!(
            input::check(&source, &driver.logic, &driver.levels, &control()).is_err(),
            "{alteration}"
        );
        let erased = erase::erase(&source, &control()).unwrap();
        assert!(
            binding::bind(&source, erased, &control()).is_err(),
            "{alteration}"
        );
    }
}

#[cfg(feature = "certify")]
#[test]
fn conversion_congruence_refutations_use_the_existing_checked_route() {
    for text in [
        "(declare-const a (_ BitVec 8))(declare-const b (_ BitVec 8))
        (assert (= a b))(assert (distinct (ubv_to_int a) (ubv_to_int b)))",
        "(declare-const i Int)(declare-const j Int)
        (assert (= i j))(assert (distinct ((_ int_to_bv 8) i) ((_ int_to_bv 8) j)))",
        "(assert (distinct ((_ int_to_bv 8) (- 1)) ((_ int_to_bv 8) (- 1))))",
    ] {
        for logic in ["AUFBVDTNIRA", "UFNRA"] {
            let mut driver = Driver::new(logic).unwrap();
            commands(&mut driver, text);
            assert_eq!(
                driver.check(control()).unwrap(),
                Decision::Unsat,
                "{logic}: {text}"
            );
        }
    }
}

#[cfg(feature = "certify")]
#[test]
fn conversion_abstractions_publish_no_arithmetic_or_signedness_answer() {
    for (text, admitted) in [
        (
            "(declare-const x (_ BitVec 8))(assert (< (ubv_to_int x) 0))",
            true,
        ),
        (
            "(assert (distinct ((_ int_to_bv 8) 256) ((_ int_to_bv 8) 0)))",
            true,
        ),
        (
            "(assert (distinct (ubv_to_int #xFF) (sbv_to_int #xFF)))",
            false,
        ),
        (
            "(assert (distinct (ubv_to_int ((_ int_to_bv 8) 256)) 256))",
            true,
        ),
        ("(assert (= ((_ int_to_bv 8) (- 1)) #xFF))", true),
        ("(assert (= ((_ int_to_bv 8) 5) #x05 (_ bv5 8)))", true),
    ] {
        let mut driver = Driver::new("AUFBVDTNIRA").unwrap();
        commands(&mut driver, text);
        if admitted {
            assert!(driver.prepare(&control()).is_ok(), "{text}");
        }
        assert_eq!(
            driver.check(control()).unwrap(),
            Decision::Unknown,
            "{text}"
        );
    }
}

#[cfg(feature = "certify")]
#[test]
fn quantified_conversion_abstractions_publish_no_arithmetic_answer() {
    for text in [
        "(declare-const b (_ BitVec 8))
        (assert (forall ((x (_ BitVec 8))) (< (ubv_to_int x) 256)))
        (assert (exists ((i Int))
            (and (= ((_ int_to_bv 8) i) b) (distinct (ubv_to_int b) i))))",
        "(assert (forall ((i Int))
            (=> (= i (- 1)) (= ((_ int_to_bv 8) i) #xFF))))",
    ] {
        let mut driver = Driver::new("AUFBVDTNIRA").unwrap();
        commands(&mut driver, text);
        assert!(driver.prepare(&control()).is_ok(), "{text}");
        assert_eq!(
            driver.check(control()).unwrap(),
            Decision::Unknown,
            "{text}"
        );
    }
}

#[cfg(feature = "certify")]
#[test]
fn erased_auflia_cannot_publish_finite_model_sat() {
    let mut driver = Driver::new("AUFLIA").unwrap();
    commands(&mut driver, "(assert (forall ((x Int)) (= (+ x 1) x)))");
    assert_eq!(driver.check(control()).unwrap(), Decision::Unsat);
}

#[cfg(feature = "certify")]
#[test]
fn ground_lane_incomplete_checks_fall_back_to_checked_equality() {
    for logic in [
        "ABV",
        "AUFLIA",
        "AUFNIA",
        "UFDT",
        "UFDTLIA",
        "UFDTLIRA",
        "UFBVDT",
        "UFBVDTLIA",
        "UFBVDTNIA",
        "UFBVDTNIRA",
        "UFBVLIA",
        "AUFBVDTLIA",
        "AUFBVDTNIA",
        "AUFBVDTNIRA",
    ] {
        let body = if logic == "UFDTLIRA" {
            "(declare-fun x () (Array Int Int))(declare-fun y () (Array Int Int))"
        } else {
            "(declare-fun x () Real)(declare-fun y () Real)"
        };
        let mut driver = Driver::new(logic).unwrap();
        driver.set_ground_checks(true);
        commands(
            &mut driver,
            &format!("{body}(assert (= x y))(assert (not (= x y)))"),
        );
        let attempted = ground::check(logic, &driver.levels, control());
        assert!(
            matches!(attempted, Err(_) | Ok(Some(Decision::Unknown))),
            "{logic}: {attempted:?}"
        );
        assert_eq!(driver.check(control()).unwrap(), Decision::Unsat, "{logic}");
        assert!(driver.reason.is_none(), "{logic}");
    }
}

#[cfg(feature = "certify")]
#[test]
fn existential_writebacks_restore_nested_rows_with_one_shared_index() {
    let mut driver = Driver::new("ABV").unwrap();
    driver.set_ground_checks(true);
    commands(&mut driver, "
        (declare-const a (Array (_ BitVec 2) (Array (_ BitVec 2) (_ BitVec 2))))
        (declare-const b (Array (_ BitVec 2) (Array (_ BitVec 2) (_ BitVec 2))))
        (declare-const i (_ BitVec 2))
        (assert (bvult i (_ bv3 2)))
        (assert (not (exists ((j (_ BitVec 2)) (r (Array (_ BitVec 2) (_ BitVec 2))) (v (_ BitVec 2)))
            (and (bvugt (_ bv3 2) j) (= r (select b j))
                 (= b (store (store a j r) i (store (select a i) j v)))))))");
    driver.push(Some(1)).unwrap().unwrap();
    commands(&mut driver, "(assert (= a b))");
    let proof = driver.prepare(&control()).unwrap();
    assert!(writeback::refuted(&proof.source, &control()).is_some());
    assert!(writeback::refuted(&proof.source, &control().within_work(1)).is_none());
    assert_eq!(driver.check(control()).unwrap(), Decision::Unsat);
    driver.pop(Some(1)).unwrap().unwrap();
    commands(&mut driver, "(assert (or (= a b) (= i (_ bv0 2))))");
    let open = driver.prepare(&control()).unwrap();
    assert!(writeback::refuted(&open.source, &control()).is_none());
}

#[cfg(feature = "certify")]
#[test]
fn writebacks_cannot_rebind_values_or_assume_missing_conjuncts() {
    for formula in [
        "(exists ((v (_ BitVec 1))) (= a (store (store a #b0 v) #b1 v)))",
        "(exists ((v (_ BitVec 1))) (= a (store a v v)))",
        "(exists ((v (_ BitVec 1))) (and (= a (store a #b0 v)) (= v #b0)))",
        "(and (= #b0 #b1) (exists ((v (_ BitVec 1))) (= a (store a #b0 v))))",
        "(forall ((v (_ BitVec 1))) (= a (store a #b0 v)))",
    ] {
        let mut driver = Driver::new("ABV").unwrap();
        commands(
            &mut driver,
            &format!(
                "
            (declare-const a (Array (_ BitVec 1) (_ BitVec 1)))
            (assert (= (select a #b0) #b1))
            (assert (= (select a #b1) #b0))
            (assert (not {formula}))"
            ),
        );
        let prepared = driver.prepare(&control()).unwrap();
        assert!(
            writeback::refuted(&prepared.source, &control()).is_none(),
            "{formula}"
        );
    }
}

#[cfg(feature = "certify")]
#[test]
fn a_quantified_row_write_must_preserve_the_comparison_on_hit_and_miss() {
    for (claim, expected) in [
        ("(= x #b01)", true),
        ("(not (= #b10 x))", true),
        ("(not (= x #b01))", false),
        ("(= #b10 x)", false),
    ] {
        let mut driver = Driver::new("ABV").unwrap();
        driver.set_ground_checks(true);
        commands(
            &mut driver,
            &format!(
                "(declare-const a (Array (_ BitVec 1) (Array (_ BitVec 1) (_ BitVec 2))))
             (assert (= (select (select a #b0) #b1) #b01))
             (assert (forall ((i (_ BitVec 1)) (r (Array (_ BitVec 1) (_ BitVec 2))))
               (let ((x (select (select (store a i (store r #b1 #b01)) #b0) #b1))) {claim})))"
            ),
        );
        let prepared = driver.prepare(&control()).unwrap();
        assert_eq!(
            uniform::satisfies(&prepared.source, &control()).is_some(),
            expected,
            "{claim}"
        );
    }
}

#[cfg(feature = "certify")]
#[test]
fn guarded_writes_preserve_only_flags_untouched_by_every_prior_write() {
    for (prior, guard, expected) in [("i", "j", true), ("#b0", "j", false), ("i", "i", false)] {
        let mut driver = Driver::new("ABV").unwrap();
        driver.set_ground_checks(true);
        commands(
            &mut driver,
            &format!(
                "(declare-const a (Array (_ BitVec 1) (Array (_ BitVec 1) (_ BitVec 1))))
             (declare-const f (Array (_ BitVec 1) (_ BitVec 1)))
             (assert (= (select f #b0) #b1))
             (assert (= (select f #b1) #b0))
             (assert (forall ((i (_ BitVec 1)) (j (_ BitVec 1))
                  (r (Array (_ BitVec 1) (_ BitVec 1))))
               (or (not (= (select f i) #b0))
                   (not (= #b0 (select (store f {prior} #b0) {guard})))
                   (not (= (select (select (store (store a i r) j r) #b0) #b0) #b1)))))"
            ),
        );
        let prepared = driver.prepare(&control()).unwrap();
        assert_eq!(
            uniform::satisfies(&prepared.source, &control()).is_some(),
            expected,
            "{prior} {guard}"
        );
        if expected {
            assert_eq!(driver.check(control()).unwrap(), Decision::Sat);
        }
    }
}

#[cfg(feature = "certify")]
#[test]
fn quantified_array_reads_need_disjoint_indices_under_every_assignment() {
    let mut driver = Driver::new("ABV").unwrap();
    driver.set_ground_checks(true);
    commands(
        &mut driver,
        "(declare-const a (Array (_ BitVec 2) (Array (_ BitVec 1) (_ BitVec 4))))
       (declare-const i (_ BitVec 2))(declare-const j (_ BitVec 2))
       (assert (forall ((row (Array (_ BitVec 1) (_ BitVec 4))))
          (= (select (select (store a i row) j) (_ bv0 1)) (_ bv7 4))))",
    );
    let prepared = driver.prepare(&control()).unwrap();
    assert!(uniform::satisfies(&prepared.source, &control()).is_some());
    assert_eq!(driver.check(control()).unwrap(), Decision::Sat);
    driver.push(Some(1)).unwrap().unwrap();
    commands(&mut driver, "(assert (= i j))");
    let aliased = driver.prepare(&control()).unwrap();
    assert!(uniform::satisfies(&aliased.source, &control()).is_none());
    // Exercise fallback under the equality search budget after checking
    // the rejected model above with unrestricted work.
    let bounded = Rc::new(control().within_work(1 << 20));
    assert_ne!(driver.check(bounded).unwrap(), Decision::Sat);
    driver.pop(Some(1)).unwrap().unwrap();
    assert_eq!(driver.check(control()).unwrap(), Decision::Sat);
}

#[cfg(feature = "certify")]
#[test]
fn a_chosen_row_can_differ_from_all_updates_at_the_same_index() {
    let mut driver = Driver::new("ABV").unwrap();
    driver.set_ground_checks(true);
    commands(
        &mut driver,
        "(declare-const a (Array (_ BitVec 1) (Array (_ BitVec 1) (_ BitVec 1))))
         (declare-const b (Array (_ BitVec 1) (Array (_ BitVec 1) (_ BitVec 1))))
         (declare-const j (_ BitVec 1))
         (assert (exists ((r (Array (_ BitVec 1) (_ BitVec 1)))) (= b (store a #b0 r))))
         (assert (not (exists ((s (Array (_ BitVec 1) (_ BitVec 1))))
           (= (store a #b0 (store s #b1 (select (select (store a #b0 s) j) #b1))) b))))",
    );
    assert_eq!(driver.check(control()).unwrap(), Decision::Sat);
    commands(&mut driver, "(assert (= j #b0))");
    let aliased = driver.prepare(&control()).unwrap();
    assert!(uniform::satisfies(&aliased.source, &control()).is_none());
}

#[cfg(feature = "certify")]
#[test]
fn an_exceptional_word_can_only_change_its_own_index() {
    let mut driver = Driver::new("ABV").unwrap();
    driver.set_ground_checks(true);
    commands(
        &mut driver,
        "(declare-const a (Array (_ BitVec 1) (_ BitVec 1)))
         (assert (= (select a #b0) #b0))
         (assert (= (select a #b1) #b1))
         (assert (forall ((v (_ BitVec 1))) (= (select (store a #b1 v) #b0) #b0)))",
    );
    assert_eq!(driver.check(control()).unwrap(), Decision::Sat);
    commands(
        &mut driver,
        "(assert (forall ((i (_ BitVec 1))) (= (select a i) #b0)))",
    );
    let all_zero = driver.prepare(&control()).unwrap();
    assert!(uniform::satisfies(&all_zero.source, &control()).is_none());
}

#[cfg(feature = "certify")]
#[test]
fn an_earlier_cell_only_distinguishes_arrays_if_it_survives_both_writes() {
    for (selected, column, expected) in [
        ("#b0", "#b1", true),
        ("#b1", "#b1", false),
        ("#b0", "#b0", false),
    ] {
        let mut driver = Driver::new("ABV").unwrap();
        driver.set_ground_checks(true);
        commands(
            &mut driver,
            &format!(
                "(declare-const a (Array (_ BitVec 1) (Array (_ BitVec 1) (_ BitVec 1))))
             (declare-const i (_ BitVec 1))
             (assert (= i {selected}))
             (assert (= (select (select a #b0) #b0) #b0))
             (assert (forall ((v (_ BitVec 1)))
               (let ((b (store a #b0 (store (select a #b0) #b0 #b1))))
                 (not (= a (store a i (store (select b i) {column} v)))))))"
            ),
        );
        let prepared = driver.prepare(&control()).unwrap();
        assert_eq!(
            uniform::satisfies(&prepared.source, &control()).is_some(),
            expected,
            "row {selected} column {column}"
        );
        if expected {
            assert_eq!(driver.check(control()).unwrap(), Decision::Sat);
        }
    }
}

#[cfg(feature = "certify")]
#[test]
fn quantified_row_guards_must_exclude_the_read_index_and_preserve_the_old_cell() {
    for (guard, expected) in [
        ("(bvult i #b10)", true),
        ("(bvugt #b10 i)", true),
        ("(bvule i #b10)", false),
        ("(bvuge #b10 i)", false),
        ("(bvult j #b10)", false),
    ] {
        let mut driver = Driver::new("ABV").unwrap();
        driver.set_ground_checks(true);
        commands(
            &mut driver,
            &format!(
                "(declare-const a (Array (_ BitVec 2) (Array (_ BitVec 2) (_ BitVec 2))))
             (assert (not (exists ((i (_ BitVec 2)) (j (_ BitVec 2))
                                   (r (Array (_ BitVec 2) (_ BitVec 2))))
               (and {guard} (= (select (select (store a i r) #b10) #b00) #b01)))))"
            ),
        );
        let prepared = driver.prepare(&control()).unwrap();
        assert_eq!(
            uniform::satisfies(&prepared.source, &control()).is_some(),
            expected,
            "{guard}"
        );
        if expected {
            assert_eq!(driver.check(control()).unwrap(), Decision::Sat);
            commands(
                &mut driver,
                "(assert (= (select (select a #b10) #b00) #b01))",
            );
            let same = driver.prepare(&control()).unwrap();
            assert!(uniform::satisfies(&same.source, &control()).is_none());
        }
    }
}

#[cfg(feature = "certify")]
#[test]
fn uniform_reads_share_projected_indices_but_keep_the_last_write() {
    let mut driver = Driver::new("ABV").unwrap();
    driver.set_ground_checks(true);
    commands(
        &mut driver,
        "(declare-const i (Array (_ BitVec 1) (_ BitVec 4)))
        (declare-const a (Array (_ BitVec 4) (_ BitVec 4)))
        (assert (= (select a (select i #b1)) #x0))
        (assert (forall ((x (_ BitVec 4)))
          (= (select (store (store a (select i #b0) x) (select i #b1) #x7)
                     (select i #b0)) #x7)))",
    );
    let prepared = driver.prepare(&control()).unwrap();
    assert!(uniform::satisfies(&prepared.source, &control()).is_some());
    assert_eq!(driver.check(control()).unwrap(), Decision::Sat);
}

#[cfg(feature = "certify")]
#[test]
fn array_models_resolve_symbolic_row_hits_and_final_cell_differences() {
    let mut driver = Driver::new("ABV").unwrap();
    driver.set_ground_checks(true);
    commands(
        &mut driver,
        "(declare-const a (Array (_ BitVec 2) (Array (_ BitVec 2) (_ BitVec 2))))
         (declare-const i (_ BitVec 2))(declare-const j (_ BitVec 2))
         (assert (= (select (select a #b00) #b00) #b00))
         (assert (= i #b00))
         (assert (= i j))",
    );
    for (claim, expected) in [
        (
            "(exists ((r (Array (_ BitVec 2) (_ BitVec 2))))
           (= (select (select (store a i r) j) #b00) #b01))",
            true,
        ),
        (
            "(exists ((r (Array (_ BitVec 2) (_ BitVec 2))))
           (= (select (select (store (store a i r) j (select a i)) i) #b00) #b01))",
            false,
        ),
        (
            "(forall ((k (_ BitVec 2)))
           (not (= (store a i (store (select a i) k #b01)) a)))",
            true,
        ),
        (
            "(forall ((k (_ BitVec 2)))
           (not (= a (store a i (store (store (select a i) k #b01) k #b00)))))",
            false,
        ),
    ] {
        driver.push(Some(1)).unwrap().unwrap();
        commands(&mut driver, &format!("(assert {claim})"));
        let prepared = driver.prepare(&control()).unwrap();
        assert_eq!(
            uniform::satisfies(&prepared.source, &control()).is_some(),
            expected,
            "{claim}"
        );
        if expected {
            assert_eq!(driver.check(control()).unwrap(), Decision::Sat);
        }
        driver.pop(Some(1)).unwrap().unwrap();
    }
}

#[cfg(feature = "certify")]
#[test]
fn arbitrary_row_updates_require_coverage_of_both_cell_values() {
    let mut driver = Driver::new("ABV").unwrap();
    driver.set_ground_checks(true);
    commands(
        &mut driver,
        "(declare-const a (Array (_ BitVec 1) (Array (_ BitVec 1) (_ BitVec 2))))
         (declare-const j (_ BitVec 1))
         (assert (= (select (select a #b0) #b0) #b00))
         (assert (= (select (select a #b1) #b0) #b00))",
    );
    for (column, body, expected) in [
        ("#b0", "(or (= x #b01) (= #b00 x))", true),
        ("#b0", "(or (= x #b00) (= x #b10))", false),
        ("#b0", "(or (= x #b01) (= x #b10))", false),
        ("#b0", "(or (= x #b00) (= y #b01))", false),
        ("#b1", "(or (= x #b01) (= #b00 x))", false),
        ("#b0", "(not (or (= x #b01) (= #b00 x)))", false),
    ] {
        driver.push(Some(1)).unwrap().unwrap();
        let query = format!(
            "(assert (= j {column}))
             (assert (forall ((i (_ BitVec 1)) (r (Array (_ BitVec 1) (_ BitVec 2))))
               (let ((b (store a i (store r #b0 #b01))))
                 (let ((x (select (select b #b0) j)) (y (select (select b #b1) j)))
                   {body}))))"
        );
        commands(&mut driver, &query);
        let prepared = driver.prepare(&control()).unwrap();
        assert_eq!(
            uniform::satisfies(&prepared.source, &control()).is_some(),
            expected,
            "{query}"
        );
        if expected {
            assert_eq!(driver.check(control()).unwrap(), Decision::Sat);
        }
        driver.pop(Some(1)).unwrap().unwrap();
    }
}

#[cfg(feature = "certify")]
#[test]
fn ground_store_models_handle_forward_reads_and_reject_cycles() {
    let mut driver = Driver::new("ABV").unwrap();
    driver.set_ground_checks(true);
    commands(
        &mut driver,
        "(declare-const a (Array (_ BitVec 2) (_ BitVec 2)))
         (declare-const b (Array (_ BitVec 2) (_ BitVec 2)))
         (assert (= (select a #b01) #b10))
         (assert (forall ((i (_ BitVec 2))) (= (select b i) #b00)))",
    );
    for (claim, expected) in [
        (
            "(and (= (store b #b01 #b10) a) (= (select a #b00) #b00))",
            true,
        ),
        ("(= a (store b #b01 #b11))", false),
        (
            "(and (= a (store b #b01 #b10)) (not (= (select a #b11) #b00)))",
            false,
        ),
        ("(= a (store a #b01 (bvnot (select a #b01))))", false),
        (
            "(and (= a (store b #b00 #b10)) (= b (store a #b00 #b00)))",
            false,
        ),
        ("(forall ((i (_ BitVec 2))) (= a (store b #b01 i)))", false),
        ("(or (= a (store b #b01 #b11)) (= a b))", false),
    ] {
        driver.push(Some(1)).unwrap().unwrap();
        commands(&mut driver, &format!("(assert {claim})"));
        let prepared = driver.prepare(&control()).unwrap();
        assert_eq!(
            uniform::satisfies(&prepared.source, &control()).is_some(),
            expected,
            "{claim}"
        );
        if expected {
            assert_eq!(driver.check(control()).unwrap(), Decision::Sat);
        }
        driver.pop(Some(1)).unwrap().unwrap();
    }
}

#[cfg(feature = "certify")]
#[test]
fn exceptional_rows_respect_extensionality_and_bound_indices() {
    let mut driver = Driver::new("ABV").unwrap();
    driver.set_ground_checks(true);
    commands(
        &mut driver,
        "(declare-const a (Array (_ BitVec 1) (Array (_ BitVec 1) (_ BitVec 1))))
         (declare-const b (Array (_ BitVec 1) (Array (_ BitVec 1) (_ BitVec 1))))
         (assert (= (select (select a #b0) #b0) #b0))
         (assert (= (select (select a #b1) #b0) #b1))
         (assert (forall ((r (Array (_ BitVec 1) (_ BitVec 1))))
           (= (select (select (store a #b0 r) #b1) #b0) #b1)))",
    );
    assert_eq!(driver.check(control()).unwrap(), Decision::Sat);
    for claim in [
        "(forall ((i (_ BitVec 1))) (= (select (select a i) #b0) #b0))",
        "(and (= a b) (= (select (select b #b1) #b0) #b0))",
        "(not (= (store a #b0 (select b #b0)) (store b #b1 (select a #b1))))",
    ] {
        driver.push(Some(1)).unwrap().unwrap();
        commands(&mut driver, &format!("(assert {claim})"));
        let prepared = driver.prepare(&control()).unwrap();
        assert!(
            uniform::satisfies(&prepared.source, &control()).is_none(),
            "{claim}"
        );
        driver.pop(Some(1)).unwrap().unwrap();
    }
}

#[cfg(feature = "certify")]
#[test]
fn array_witnesses_only_establish_the_requested_quantifier_direction() {
    let mut driver = Driver::new("ABV").unwrap();
    driver.set_ground_checks(true);
    commands(
        &mut driver,
        "
        (declare-const a (Array (_ BitVec 2) (Array (_ BitVec 2) (_ BitVec 2))))
        (assert (= (select (select a #b00) #b00) #b10))",
    );
    for (claim, expected) in [
        (
            "(exists ((i (_ BitVec 2)) (r (Array (_ BitVec 2) (_ BitVec 2))))
          (and (bvugt i #b00) (= a (store a i (store r i #b10)))))",
            true,
        ),
        (
            "(not (forall ((i (_ BitVec 2))) (= (select (select a i) i) i)))",
            true,
        ),
        (
            "(forall ((i (_ BitVec 2))) (= (select (select a i) i) i))",
            false,
        ),
        (
            "(exists ((r (Array (_ BitVec 2) (_ BitVec 2))))
          (= a (store a #b00 (store r #b00 #b11))))",
            false,
        ),
        (
            "(let ((p (exists ((i (_ BitVec 2))) (= i #b01)))) (and p (not p)))",
            false,
        ),
        (
            "(let ((p (forall ((i (_ BitVec 2))) (= i #b01)))) (and (not p) p))",
            false,
        ),
        (
            "(exists ((i (_ BitVec 2))) (and (= i #b01) (forall ((i (_ BitVec 2))) (= i #b01))))",
            false,
        ),
    ] {
        driver.push(Some(1)).unwrap().unwrap();
        commands(&mut driver, &format!("(assert {claim})"));
        let prepared = driver.prepare(&control()).unwrap();
        assert_eq!(
            uniform::satisfies(&prepared.source, &control()).is_some(),
            expected,
            "{claim}"
        );
        if expected {
            assert_eq!(driver.check(control()).unwrap(), Decision::Sat);
        }
        driver.pop(Some(1)).unwrap().unwrap();
    }
}

#[cfg(feature = "certify")]
#[test]
fn uniform_disequality_needs_an_untouched_index_and_a_forced_polarity() {
    let mut driver = Driver::new("ABV").unwrap();
    driver.set_ground_checks(true);
    commands(
        &mut driver,
        "(declare-const a (Array (_ BitVec 1) (_ BitVec 3)))
        (declare-const b (Array (_ BitVec 1) (_ BitVec 3)))",
    );
    for (assertion, expected) in [
        (
            "(not (exists ((x (_ BitVec 3))) (= b (store a (_ bv1 1) x))))",
            true,
        ),
        (
            "(not (exists ((x (_ BitVec 3)) (y (_ BitVec 3)))
            (= b (store (store a (_ bv1 1) x) (_ bv0 1) y))))",
            false,
        ),
        (
            "(forall ((x (_ BitVec 3))) (= b (store a (_ bv0 1) x)))",
            false,
        ),
        (
            "(not (exists ((i (_ BitVec 1))) (or (= i (_ bv0 1))
            (= (select a i) (_ bv2 3)))))",
            false,
        ),
        (
            "(not (exists ((i (_ BitVec 1))) (and (= i (_ bv0 1))
            (= (select a i) (_ bv2 3)))))",
            true,
        ),
    ] {
        driver.push(Some(1)).unwrap().unwrap();
        commands(&mut driver, &format!("(assert {assertion})"));
        let prepared = driver.prepare(&control()).unwrap();
        assert_eq!(
            uniform::satisfies(&prepared.source, &control()).is_some(),
            expected,
            "{assertion}"
        );
        driver.pop(Some(1)).unwrap().unwrap();
    }
}

#[cfg(feature = "certify")]
#[test]
fn quantified_abv_checked_models_follow_push_and_pop() {
    let mut driver = Driver::new("ABV").unwrap();
    driver.set_ground_checks(true);
    commands(
        &mut driver,
        "(declare-const a (Array (_ BitVec 2) (_ BitVec 1)))
         (declare-const b (Array (_ BitVec 2) (_ BitVec 1)))
         (declare-const i (_ BitVec 2))
         (assert (not (exists ((v (_ BitVec 1))) (= (store a i v) b))))",
    );
    assert_eq!(driver.check(control()).unwrap(), Decision::Sat);
    driver.push(Some(1)).unwrap().unwrap();
    commands(&mut driver, "(assert (= a b))");
    assert_eq!(driver.check(control()).unwrap(), Decision::Unsat);
    driver.pop(Some(1)).unwrap().unwrap();
    assert_eq!(driver.check(control()).unwrap(), Decision::Sat);
}

#[cfg(feature = "certify")]
#[test]
fn nested_array_store_exists_models_satisfy_original_assertions() {
    for equation in ["(= a (store b #b01 x))", "(= (store b #b01 x) a)"] {
        let mut driver = Driver::new("ABV").unwrap();
        driver.set_ground_checks(true);
        commands(
            &mut driver,
            &format!(
                "(declare-const a (Array (_ BitVec 2) (Array (_ BitVec 1) (_ BitVec 1))))
                 (declare-const b (Array (_ BitVec 2) (Array (_ BitVec 1) (_ BitVec 1))))
                 (assert (exists ((x (Array (_ BitVec 1) (_ BitVec 1)))) {equation}))
                 (assert (= (select (select a #b01) #b1) #b1))"
            ),
        );
        let token = CancellationToken::new();
        token.cancel();
        assert_eq!(
            driver
                .check(Rc::new(CheckControl::new(&CheckLimits {
                    cancellation: Some(token),
                    ..CheckLimits::default()
                })))
                .unwrap(),
            Decision::Unknown
        );
        assert_eq!(driver.check(control()).unwrap(), Decision::Sat);
        driver.push(Some(1)).unwrap().unwrap();
        commands(
            &mut driver,
            "(assert (distinct (select (select a #b10) #b1) (select (select b #b10) #b1)))",
        );
        assert_ne!(driver.check(control()).unwrap(), Decision::Sat);
        driver.pop(Some(1)).unwrap().unwrap();
        assert_eq!(driver.check(control()).unwrap(), Decision::Sat);
    }
}

#[cfg(feature = "certify")]
#[test]
fn array_read_over_write_axioms_refute_only_contradictions() {
    // Same-index read-over-write: select(store(a, x, 1), x) = 1 by axiom, so
    // asserting the read differs from 1 refutes the problem.
    let mut driver = Driver::new("ABV").unwrap();
    commands(
        &mut driver,
        "(declare-const a (Array Int Int))(declare-const x Int)
         (assert (forall ((y Int)) (= (select (store a x 1) y) (select a y))))
         (assert (distinct (select (store a x 1) x) 1))",
    );
    assert_eq!(driver.check(control()).unwrap(), Decision::Unsat);
    // Different-index read-over-write: distinct x 3 plus a distinct read
    // refutes via the second axiom.
    let mut driver = Driver::new("ABV").unwrap();
    commands(
        &mut driver,
        "(declare-const a (Array Int Int))(declare-const x Int)
         (assert (distinct x 3))
         (assert (distinct (select (store a x 7) 3) (select a 3)))
         (assert (forall ((y Int)) true))",
    );
    assert_eq!(driver.check(control()).unwrap(), Decision::Unsat);
}

#[cfg(feature = "certify")]
#[test]
fn mixed_ground_models_cannot_witness_a_false_array_quantifier() {
    for assertion in [
        "(assert (exists ((x (Array (_ BitVec 1) (_ BitVec 1)))) (distinct x x)))",
        "(assert (forall ((x (Array (_ BitVec 1) (_ BitVec 1)))) false))",
    ] {
        let mut driver = Driver::new("ABV").unwrap();
        driver.set_ground_checks(true);
        commands(&mut driver, assertion);
        assert_ne!(driver.check(control()).unwrap(), Decision::Sat);
    }
}

#[cfg(feature = "certify")]
#[test]
fn ground_lane_fallback_keeps_the_original_stop_control() {
    let mut driver = Driver::new("ABV").unwrap();
    driver.set_ground_checks(true);
    commands(
        &mut driver,
        "(declare-fun x () Int)(assert (= x 0))(assert (not (= x 0)))",
    );
    let limits = CheckLimits {
        timeout: Some(std::time::Duration::from_secs(1)),
        ..CheckLimits::default()
    };
    let expired = Rc::new(CheckControl::with_test_clock(&limits, || {
        std::time::Duration::from_secs(2)
    }));
    assert_eq!(driver.check(expired).unwrap(), Decision::Unknown);
    let token = CancellationToken::new();
    token.cancel();
    let cancelled = Rc::new(CheckControl::new(&CheckLimits {
        cancellation: Some(token),
        ..CheckLimits::default()
    }));
    assert_eq!(driver.check(cancelled).unwrap(), Decision::Unknown);
    assert_eq!(driver.check(control()).unwrap(), Decision::Unsat);
}

#[cfg(feature = "certify")]
fn nary_case(text: &str, unsat: bool) {
    use crate::engine::encode::{self, EngineAnswer, EngineStats};

    let mut driver = Driver::new("AUFDTNIRA").unwrap();
    commands(&mut driver, text);
    assert_eq!(
        driver.check(control()).unwrap(),
        if unsat {
            Decision::Unsat
        } else {
            Decision::Unknown
        }
    );
    let prepared = driver.prepare(&control()).unwrap();
    for term in &prepared.source.terms {
        if matches!(&term.operator, source::Operator::Core(name) if matches!(name.as_str(), "=>" | "xor" | "="))
        {
            assert_eq!(term.arguments.len(), 2);
        }
    }
    let (_, snapshot, sorts, functions) =
        native::target_for_test(prepared.binding.erased(), &control()).unwrap();
    native::check_target(
        prepared.binding.erased(),
        &snapshot,
        &sorts,
        &functions,
        &control(),
    )
    .unwrap();
    let (answer, _) =
        encode::solve_fully_checked(&snapshot, &control(), &mut EngineStats::default());
    assert!(
        if unsat {
            matches!(answer, EngineAnswer::Unsat(_))
        } else {
            matches!(answer, EngineAnswer::Sat(_))
        },
        "{text}"
    );
}

#[cfg(feature = "certify")]
#[test]
fn nary_implication_preserves_sat() {
    nary_case("(assert (=> false true false))", false);
}

#[cfg(feature = "certify")]
#[test]
fn nary_implication_refutes_unsat() {
    nary_case("(assert (=> true true true false))", true);
}

#[cfg(feature = "certify")]
#[test]
fn nary_xor_preserves_sat() {
    nary_case("(assert (xor true true true))", false);
}

#[cfg(feature = "certify")]
#[test]
fn nary_xor_refutes_unsat() {
    nary_case("(assert (xor true true true true))", true);
}

#[cfg(feature = "certify")]
#[test]
fn nary_equality_preserves_sat() {
    nary_case("(assert (= false false false))", false);
}

#[cfg(feature = "certify")]
#[test]
fn nary_equality_refutes_unsat() {
    nary_case("(assert (= false false true))", true);
    nary_case(
        "(declare-const a Int)(declare-const b Int)(declare-const c Int)(declare-const d Int)
         (assert (= a b c d))(assert (distinct a d))",
        true,
    );
}

#[cfg(feature = "certify")]
#[test]
fn nary_distinct_preserves_sat() {
    nary_case(
        "(declare-const a Int)(declare-const b Int)(declare-const c Int)
         (assert (distinct a b c))",
        false,
    );
}

#[cfg(feature = "certify")]
#[test]
fn nary_distinct_refutes_unsat() {
    nary_case(
        "(declare-const a Int)(declare-const b Int)(assert (distinct a b a))",
        true,
    );
}

#[test]
fn nary_boolean_capture_retains_association_and_every_generated_node() {
    let (driver, prepared) =
        prepared("(assert (=> false true false))(assert (xor true false true))");
    let source = &prepared.source;
    for (assertion, nested) in source.assertions.iter().zip([1, 0]) {
        let root = &source.terms[assertion.root];
        assert_eq!(source.terms[root.arguments[nested]].operator, root.operator);
        assert_eq!(root.arguments.len(), 2);
    }
    altered_capture(
        "(assert (=> false true false))(assert (xor true false true))",
        |snapshot| {
            let root = snapshot.assertions[1].root;
            let nested = snapshot.terms[root].arguments[0];
            snapshot.terms[nested].arguments.swap(0, 1);
        },
    );
    input::check(source, &driver.logic, &driver.levels, &control()).unwrap();
}

#[test]
fn nary_wide_chains_lower_on_a_small_stack() {
    std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(|| {
            let operands = vec!["true"; 2048].join(" ");
            for name in ["=>", "xor"] {
                let (_, prepared) = prepared(&format!("(assert ({name} {operands}))"));
                let (_, snapshot, sorts, functions) =
                    native::target_for_test(prepared.binding.erased(), &control()).unwrap();
                native::check_target(
                    prepared.binding.erased(),
                    &snapshot,
                    &sorts,
                    &functions,
                    &control(),
                )
                .unwrap();
            }
        })
        .unwrap()
        .join()
        .unwrap();
}

fn control() -> Rc<CheckControl> {
    Rc::new(CheckControl::new(&CheckLimits::default()))
}

fn commands(driver: &mut Driver, text: &str) {
    let mut reader = FormReader::new("equality test");
    reader.feed(text.as_bytes()).unwrap();
    reader.finish();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        driver.command(form, &control()).unwrap();
    }
}

fn prepared(text: &str) -> (Driver, Prepared) {
    let mut driver = Driver::new("AUFDTNIRA").unwrap();
    commands(&mut driver, text);
    let prepared = driver.prepare(&control()).unwrap();
    (driver, prepared)
}

fn altered_capture(text: &str, alter: impl FnOnce(&mut source::Snapshot)) {
    let mut driver = Driver::new("AUFDTNIRA").unwrap();
    commands(&mut driver, text);
    let mut snapshot = source::capture(
        driver.owner.clone(),
        driver.revision,
        &driver.logic,
        &driver.levels,
        &control(),
    )
    .unwrap();
    input::check(&snapshot, &driver.logic, &driver.levels, &control()).unwrap();
    alter(&mut snapshot);
    assert!(driver
        .bind_source(Rc::new(snapshot), &driver.levels, &control())
        .is_err());
}

#[test]
fn original_input_rejects_a_dropped_child() {
    altered_capture(
        "(declare-const p Bool)(declare-const q Bool)(assert (and p q))",
        |snapshot| {
            snapshot.terms[snapshot.assertions[0].root].arguments.pop();
        },
    );
}

#[test]
fn original_input_rejects_swapped_operands() {
    altered_capture("(declare-const x Int)(assert (< x 1))", |snapshot| {
        snapshot.terms[snapshot.assertions[0].root]
            .arguments
            .swap(0, 1);
    });
}

#[test]
fn original_input_rejects_a_numeral_read_as_a_quoted_local() {
    altered_capture(
        "(assert (forall ((|0| Int)) (distinct |0| 0)))",
        |snapshot| {
            let equality = snapshot
                .terms
                .iter_mut()
                .find(|term| term.operator == source::Operator::Core("distinct".into()))
                .unwrap();
            equality.arguments[1] = equality.arguments[0];
        },
    );
}

#[test]
fn original_input_rejects_sequential_let_capture() {
    altered_capture(
        "(declare-const x Int)(assert (let ((x 1) (y x)) (distinct y x)))",
        |snapshot| {
            let root = snapshot.assertions[0].root;
            snapshot.terms[root].arguments[0] = snapshot.terms[root].arguments[1];
        },
    );
}

#[test]
fn original_input_rejects_a_definition_read_in_call_site_scope() {
    altered_capture(
        "(declare-const x Int)(define-fun f () Int x)(assert (forall ((x Int)) (distinct f x)))",
        |snapshot| {
            let equality = snapshot
                .terms
                .iter_mut()
                .find(|term| term.operator == source::Operator::Core("distinct".into()))
                .unwrap();
            equality.arguments[0] = equality.arguments[1];
        },
    );
}

#[test]
fn original_input_rejects_a_moved_named_label() {
    altered_capture(
        "(assert (! true :named a))(assert (! false :named b))",
        |snapshot| {
            snapshot.assertions[0].name = Some("b".into());
            snapshot.assertions[1].name = Some("a".into());
        },
    );
}

#[test]
fn original_input_matches_every_node_sort_literal_index_and_binder() {
    for alteration in 0..7 {
        altered_capture("(define-fun f ((x Int)) Int (+ x 1))(declare-const b (_ BitVec 8))(assert (forall ((y Int)) (= (f y) y)))(assert (= ((_ extract 3 0) b) #x0))", |snapshot| {
            match alteration {
                0 => snapshot.terms[0].sort = source::Sort::Real,
                1 => snapshot.terms[0].operator = source::Operator::Bound(usize::MAX),
                2 => {
                    let term = snapshot.terms.iter_mut().find(|t| matches!(&t.operator, source::Operator::Literal(value) if value == "1")).unwrap();
                    term.operator = source::Operator::Literal("1.0".into());
                }
                3 => {
                    let term = snapshot.terms.iter_mut().find(|t| matches!(&t.operator, source::Operator::Theory(name, _) if name == "extract")).unwrap();
                    term.operator = source::Operator::Theory("extract".into(), vec![7, 4]);
                }
                4 => snapshot.assertions[0].occurrence.1 += 1,
                5 => { snapshot.terms.push(source::Term { operator: source::Operator::Bool(false), sort: source::Sort::Bool, arguments: vec![] }); }
                6 => { snapshot.declarations[0].result = source::Sort::Int; }
                _ => unreachable!(),
            }
        });
    }
}

#[test]
fn original_input_supports_all_literal_classes_arrays_and_constructor_tests() {
    prepared(
        "(declare-datatype D ((nil) (cons (value Int))))
        (declare-const d D)(declare-const a (Array Int Real))
        (assert ((_ is cons) d))
        (assert (= ((as const (Array Int Real)) 1) (store a 0 1.0)))
        (assert (= (_ bv0 8) #b00000000))(assert (= #x00 #b00000000))
        (assert (= (ite true 1 (to_real 2)) 1.0))
        (assert ((_ divisible 3) 6))
        (assert (= ((_ zero_extend 4) #x0) ((_ repeat 2) #x0)))
        (assert (= ((_ sign_extend 4) #x0) ((_ rotate_left 1) #x00)))
        (assert (= ((_ rotate_right 1) #x00) (concat #x0 #x0)))
        (assert (is_int (/ 1.0 2.0)))
        (assert (= (to_int 1.0) (mod (div 3 2) (abs (- 1)))))",
    );
}

#[test]
fn original_input_checks_bit_vector_and_boolean_operator_tables() {
    for name in ["bvnot", "bvneg"] {
        prepared(&format!("(assert (= ({name} #x00) #x00))"));
    }
    for name in [
        "bvand", "bvor", "bvxor", "bvnand", "bvnor", "bvxnor", "bvadd", "bvsub", "bvmul", "bvudiv",
        "bvurem", "bvsdiv", "bvsrem", "bvsmod", "bvshl", "bvlshr", "bvashr",
    ] {
        prepared(&format!("(assert (= ({name} #x00 #x00) #x00))"));
    }
    for name in [
        "bvult", "bvule", "bvugt", "bvuge", "bvslt", "bvsle", "bvsgt", "bvsge",
    ] {
        prepared(&format!("(assert ({name} #x00 #x00))"));
    }
    prepared(
        "(assert (and (or) (not false) (xor true false) (=> true false)))
        (assert (distinct (ite true (+ 1 2) (* 2 3)) (- 1)))
        (assert (and (< 1 2) (> 2 1) (<= 1 2) (>= 2 1)))",
    );
}

#[test]
fn original_input_refuses_a_bound_value_used_as_a_global_function() {
    let mut driver = Driver::new("UFNIA").unwrap();
    commands(
        &mut driver,
        "(declare-fun f (Int) Int)(assert (forall ((f Int)) (= (f 0) 0)))",
    );
    assert!(driver.prepare(&control()).is_err());
    assert_eq!(driver.check(control()).unwrap(), Decision::Unknown);
}

#[test]
fn original_input_matches_unused_definition_validation_nodes() {
    altered_capture("(define-fun unused () Int 1)(assert false)", |snapshot| {
        snapshot.terms.remove(0);
        snapshot.assertions[0].root -= 1;
    });
}

#[cfg(feature = "certify")]
#[test]
fn quoted_symbols_keep_their_identity_separate_from_literals_and_builtin_operators() {
    for (name, text) in [
        ("numeral", "(declare-const |0| Int)(assert (distinct |0| 0))"),
        ("decimal", "(declare-const |1.5| Real)(assert (distinct |1.5| 1.5))"),
        ("binary", "(declare-const |#b0| (_ BitVec 1))(assert (distinct |#b0| #b0))"),
        ("hexadecimal", "(declare-const |#x0| (_ BitVec 4))(assert (distinct |#x0| #x0))"),
        ("boolean", "(declare-const |true| Bool)(assert (distinct |true| true))"),
        ("negative", "(declare-const |-1| Int)(assert (distinct |-1| (- 1)))"),
        ("plus", "(declare-const a Int)(declare-const b Int)(declare-fun |+| (Int Int) Int)(assert (distinct (|+| a b) (+ a b)))"),
        ("select", "(declare-const a (Array Int Int))(declare-const b Int)(declare-fun |select| ((Array Int Int) Int) Int)(assert (distinct (|select| a b) (select a b)))"),
        ("binder", "(declare-fun p (Int) Bool)(assert (forall ((|0| Int)) (or (distinct |0| 0) (p 0))))(assert (exists ((y Int)) (not (p y))))"),
        ("label", "(assert (! true :named |0|))(assert (distinct 0 1))"),
        ("parameter", "(define-fun f ((|0| Int)) Int 0)(assert (distinct (f 1) 1))"),
        ("let", "(assert (let ((|0| 1)) (distinct |0| 0)))"),
        ("sort", "(declare-sort |0| 0)(declare-const a |0|)(declare-const b |0|)(assert (distinct a b))"),
        ("canonical", "(declare-const |x| Int)(assert (= x |x|))"),
    ] {
        let mut driver = Driver::new("AUFDTNIRA").unwrap();
        commands(&mut driver, text);
        assert!(driver.prepare(&control()).is_ok(), "{name}");
        assert_eq!(driver.check(control()).unwrap(), Decision::Unknown, "{name}");
    }
}

#[test]
fn ordinary_quoted_symbols_share_declaration_binder_and_sort_identity() {
    let (_, prepared) = prepared(
        "(declare-sort |S| 0)(declare-const |x| S)
        (define-fun |f| ((|y| |S|)) S y)
        (assert (= (f x) |x|))
        (assert (forall ((|z| S)) (= z |z|)))
        (assert (! true :named |label|))(assert label)",
    );
    for assertion in &prepared.source.assertions[..2] {
        let root = &prepared.source.terms[assertion.root];
        let equality = if matches!(root.operator, source::Operator::Quantifier(..)) {
            &prepared.source.terms[root.arguments[0]]
        } else {
            root
        };
        assert_eq!(equality.arguments[0], equality.arguments[1]);
    }
    assert_eq!(
        prepared.source.assertions[2].root,
        prepared.source.assertions[3].root
    );
}

#[test]
fn capture_does_not_use_literal_or_reserved_tokens_as_user_names() {
    for text in [
        "(declare-const 0 Int)(assert false)",
        "(declare-sort 0 0)(assert false)",
        "(declare-sort |0| 0)(declare-const x 0)(assert false)",
        "(assert (forall ((0 Int)) false))",
        "(define-fun f ((0 Int)) Bool false)(assert (f 0))",
        "(assert (! false :named 0))",
        "(declare-const |true| Bool)(assert (= |true| true))(assert |false|)",
        "(declare-const |a| Int)(assert (= a \"a\"))",
        "(declare-const x Int)(declare-const |x| Int)(assert false)",
        "(declare-const x (_ |BitVec| 1))(assert false)",
        "(assert (= (_ |bv0| 1) #b0))",
        "(declare-const + Int)(assert false)",
    ] {
        let mut driver = Driver::new("AUFDTNIRA").unwrap();
        commands(&mut driver, text);
        assert!(driver.prepare(&control()).is_err(), "{text}");
    }
    let (_, prepared) = prepared(
        "(declare-fun |forall| (Bool Bool) Bool)
        (assert (|forall| true false))",
    );
    assert!(matches!(
        prepared.source.terms[prepared.source.assertions[0].root].operator,
        source::Operator::Declared(_)
    ));
}

#[test]
fn assuming_requires_unquoted_not_for_a_negative_literal() {
    let mut driver = Driver::new("AUFDTNIRA").unwrap();
    commands(
        &mut driver,
        "(declare-const p Bool)(declare-fun |not| (Bool) Bool)",
    );
    let mut reader = FormReader::new("quoted assumption operator");
    reader.feed(b"(check-sat-assuming ((|not| p)))").unwrap();
    reader.finish();
    let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
        panic!()
    };
    assert!(driver.check_assuming(form, control()).unwrap().is_err());
}

#[cfg(feature = "certify")]
#[test]
fn original_core_replay_preserves_quoted_numeral_labels() {
    let mut driver = Driver::new("UFNIA").unwrap();
    commands(&mut driver, "(assert (! false :named |0|))");
    assert_eq!(driver.check(control()).unwrap(), Decision::Unsat);
    assert_eq!(
        driver
            .core_with_runtime(&CheckLimits::default(), None)
            .unwrap()
            .unwrap(),
        ["|0|"]
    );
}

#[test]
fn abstraction_preserves_boolean_structure_without_numeral_distinctness() {
    let (_, prepared) = prepared("(declare-const x Int)(assert (and (= x 1) (distinct x 2)))");
    assert_eq!(prepared.source.assertions.len(), 1);
    assert_eq!(
        prepared.binding.erased().assertions,
        prepared.source.assertions
    );
    assert_eq!(
        prepared.binding.erased().sorts,
        [source::Sort::Bool, source::Sort::Int]
    );
    assert_eq!(prepared.binding.erased().functions.len(), 3);
    assert!(
        matches!(prepared.binding.erased().terms.last().unwrap().operator, erase::AbstractOperator::Core(ref name) if name == "and")
    );
    assert_eq!(
        prepared
            .binding
            .erased()
            .functions
            .iter()
            .filter(|key| matches!(key.operator, source::Operator::Literal(_)))
            .count(),
        2
    );
}

#[test]
fn capture_expands_definitions_lets_aliases_and_explicit_coercions() {
    let (_, prepared) = prepared(
        "(define-sort Number () Real)(declare-const x Int)
        (define-fun f ((x Number)) Number (+ x 1.0))
        (assert (! (= (let ((x (to_real x))) (f x)) 2.0) :named result))
        (assert result)",
    );
    assert_eq!(prepared.source.assertions.len(), 2);
    assert_eq!(
        prepared.source.assertions[0].name.as_deref(),
        Some("result")
    );
    assert_eq!(
        prepared.source.assertions[0].root,
        prepared.source.assertions[1].root
    );
    assert!(prepared
        .binding
        .erased()
        .functions
        .iter()
        .any(
            |key| key.operator == source::Operator::Theory("to_real".into(), vec![])
                && key.signature.arguments == [source::Sort::Int]
                && key.signature.result == source::Sort::Real
        ));
}

#[test]
fn nested_binders_shadow_names_and_let_bindings_are_simultaneous() {
    let (_, prepared) = prepared(
        "(declare-const x Int)
        (assert (forall ((x Int)) (exists ((x Real)) (= x 1.0))))
        (assert (let ((x 1) (y x)) (= y x)))",
    );
    let quantifiers = prepared
        .source
        .terms
        .iter()
        .filter(|term| matches!(term.operator, source::Operator::Quantifier(..)))
        .count();
    assert_eq!(quantifiers, 2);
    assert_eq!(prepared.source.assertions.len(), 2);
    assert!(binding::bind(
        &prepared.source,
        erase::erase(&prepared.source, &control()).unwrap(),
        &control()
    )
    .is_ok());
}

#[test]
fn typed_array_datatype_and_indexed_operators_erase_to_distinct_signatures() {
    let (_, prepared) = prepared(
        "(declare-datatype D ((nil) (cons (head Int) (tail D))))
        (declare-const a (Array Int D))(declare-const b (_ BitVec 8))
        (assert (= (select (store a 1 nil) 1) nil))
        (assert (= ((_ extract 3 0) b) ((_ extract 7 4) b)))",
    );
    let extracts = prepared
        .binding
        .erased()
        .functions
        .iter()
        .filter(
            |key| matches!(&key.operator, source::Operator::Theory(name, _) if name == "extract"),
        )
        .collect::<Vec<_>>();
    assert_eq!(extracts.len(), 2);
    assert_ne!(extracts[0].operator, extracts[1].operator);
    assert_eq!(extracts[0].signature, extracts[1].signature);
}

#[test]
fn capture_distinguishes_equal_assertion_occurrences_and_is_deterministic() {
    let (driver, first) = prepared("(declare-const x Int)(assert (= x 1))(assert (= x 1))");
    let second = driver.prepare(&control()).unwrap();
    assert_eq!(first.binding.erased().sorts, second.binding.erased().sorts);
    assert_eq!(
        first.binding.erased().functions,
        second.binding.erased().functions
    );
    assert_eq!(first.binding.erased().terms, second.binding.erased().terms);
    assert_eq!(
        first.source.assertions[0].root,
        first.source.assertions[1].root
    );
    assert_ne!(
        first.source.assertions[0].occurrence,
        first.source.assertions[1].occurrence
    );
    assert!(!first
        .binding
        .current(&second.source, &driver.owner, driver.revision));
}

#[test]
fn bindings_require_the_exact_owner_revision_and_private_snapshot() {
    let (mut driver, first) = prepared("(declare-const x Int)(assert (= x 1))");
    assert!(first
        .binding
        .current(&first.source, &driver.owner, driver.revision));
    assert!(!first
        .binding
        .current(&first.source, &Rc::new(()), driver.revision));
    commands(&mut driver, "(assert true)");
    assert!(!first
        .binding
        .current(&first.source, &driver.owner, driver.revision));
    let second = driver.prepare(&control()).unwrap();
    assert!(binding::bind(
        &second.source,
        erase::erase(&first.source, &control()).unwrap(),
        &control()
    )
    .is_err());
}

#[test]
fn scope_changes_invalidate_preparation_and_redeclarations_get_new_captures() {
    let mut driver = Driver::new("UFNIA").unwrap();
    driver.push(Some(1)).unwrap().unwrap();
    commands(&mut driver, "(declare-const x Int)(assert (= x 1))");
    assert_eq!(driver.check(control()).unwrap(), Decision::Unknown);
    let first = driver.prepared.take().unwrap();
    driver.pop(Some(1)).unwrap().unwrap();
    assert!(!first
        .binding
        .current(&first.source, &driver.owner, driver.revision));
    driver.push(Some(1)).unwrap().unwrap();
    commands(&mut driver, "(declare-const x Real)(assert (= x 1.0))");
    let second = driver.prepare(&control()).unwrap();
    assert_eq!(second.source.declarations[0].result, source::Sort::Real);
    assert!(binding::bind(
        &second.source,
        erase::erase(&first.source, &control()).unwrap(),
        &control()
    )
    .is_err());
    assert!(driver.pop(Some(2)).unwrap().is_err());
    assert!(driver.push(None).unwrap().is_err());
    assert!(driver.pop(None).unwrap().is_err());
}

#[test]
fn independent_binding_rejects_changed_maps_nodes_and_occurrences() {
    let (_, prepared) = prepared("(declare-const x Int)(assert (= (+ x 1) 2))(assert true)");
    let mut altered = erase::erase(&prepared.source, &control()).unwrap();
    altered.functions[0].signature.result = source::Sort::Bool;
    assert!(binding::bind(&prepared.source, altered, &control()).is_err());
    let mut altered = erase::erase(&prepared.source, &control()).unwrap();
    altered.sorts.swap(0, 1);
    assert!(binding::bind(&prepared.source, altered, &control()).is_err());
    let mut altered = erase::erase(&prepared.source, &control()).unwrap();
    altered.terms.last_mut().unwrap().operator = erase::AbstractOperator::Bool(false);
    assert!(binding::bind(&prepared.source, altered, &control()).is_err());
    let mut altered = erase::erase(&prepared.source, &control()).unwrap();
    altered.assertions.reverse();
    assert!(binding::bind(&prepared.source, altered, &control()).is_err());
    let mut altered = erase::erase(&prepared.source, &control()).unwrap();
    altered.terms[0].sort = 0;
    assert!(binding::bind(&prepared.source, altered, &control()).is_err());
    let mut altered = erase::erase(&prepared.source, &control()).unwrap();
    altered.terms.pop();
    assert!(binding::bind(&prepared.source, altered, &control()).is_err());
}

#[test]
fn checked_refutations_publish_without_model_value_or_implicit_core() {
    for source in [
        "(assert true)",
        "(assert false)",
        "(assert (forall ((x Int)) (distinct x x)))",
        "(assert (= missing 1))",
    ] {
        let mut driver = Driver::new("UFNIA").unwrap();
        commands(&mut driver, source);
        assert_eq!(
            driver.check(control()).unwrap(),
            if cfg!(feature = "certify") && source != "(assert true)" && !source.contains("missing")
            {
                Decision::Unsat
            } else {
                Decision::Unknown
            }
        );
        assert!(!driver.serves_models());
        assert!(!driver.has_model());
        assert!(driver.model(&control()).is_err());
        assert!(driver.values(&[], &control()).is_err());
        assert!(driver.core(&CheckLimits::default()).is_none());
    }
}

#[test]
fn native_quantified_routes_do_not_enter_equality_abstraction() {
    for logic in ["UFLIA", "UFLRA", "UFIDL", "BV", "UFBV", "AUFBV"] {
        assert!(Driver::new(logic).is_none(), "{logic}");
    }
}

#[test]
fn fp_logics_without_datatypes_and_unlisted_logics_remain_excluded() {
    for logic in [
        "ABVFP", "ABVFPLRA", "AUFBVFP", "UFBVFP", "FP", "QF_FP", "ALL",
    ] {
        assert!(Driver::new(logic).is_none());
    }
}

const FP_DATATYPE_LOGICS: [&str; 4] =
    ["UFFPDTNIRA", "AUFFPDTNIRA", "UFBVFPDTNIRA", "AUFBVFPDTNIRA"];

#[cfg(feature = "certify")]
#[test]
fn floating_point_terms_refute_as_uninterpreted_operators() {
    for logic in FP_DATATYPE_LOGICS {
        let mut driver = Driver::new(logic).unwrap();
        commands(
            &mut driver,
            "(declare-fun f (Float32) Bool)
             (declare-fun x () (_ FloatingPoint 8 24))
             (declare-fun m () RoundingMode)
             (assert (forall ((y Float32))
                 (and (f (fp.add RNE y (fp #b0 #b01111110 #b00000000000000000000000)))
                      (f ((_ to_fp 8 24) m (fp.to_real y))))))
             (assert (or (not (f (fp.add roundNearestTiesToEven x
                                         (fp #b0 #b01111110 #b00000000000000000000000))))
                         (not (f ((_ to_fp 8 24) m (fp.to_real (_ -zero 8 24)))))))",
        );
        assert_eq!(driver.check(control()).unwrap(), Decision::Unsat, "{logic}");
    }
}

#[test]
fn floating_point_semantics_never_decide_a_check() {
    // Each script is satisfiable; the abstraction can refute none of them and never reports sat.
    let scripts = [
        "(assert (fp.eq (_ +zero 8 24) (_ -zero 8 24)))(assert (forall ((b Bool)) (or b (not b))))",
        "(declare-fun x () Float64)(assert (fp.isNaN x))(assert (forall ((y Float64)) (fp.isNaN (fp.abs (fp.add RTZ x y)))))",
        "(declare-fun x () Float32)(assert (forall ((y Float32)) (=> (fp.lt y x) (not (fp.isNaN y)))))",
        "(declare-fun x () Float16)(assert (forall ((y Float16)) (not (fp.eq y x))))",
    ];
    for (script, logic) in scripts.into_iter().zip(FP_DATATYPE_LOGICS) {
        let mut driver = Driver::new(logic).unwrap();
        commands(&mut driver, script);
        let limits = CheckLimits {
            timeout: Some(std::time::Duration::from_secs(2)),
            ..CheckLimits::default()
        };
        let decision = driver.check(Rc::new(CheckControl::new(&limits))).unwrap();
        assert_eq!(decision, Decision::Unknown, "{logic}: {script}");
    }
}

#[test]
fn floating_point_vocabulary_stays_outside_other_logics() {
    for script in [
        "(declare-fun x () Float32)(assert (forall ((y Int)) (= x x)))",
        "(declare-fun x () (_ BitVec 32))(assert (forall ((y Int)) (fp.isZero ((_ to_fp 8 24) x))))",
        "(declare-fun f ((_ BitVec 32)) Bool)(assert (forall ((y Int)) (f (fp #b0 #b01111110 #b00000000000000000000000))))",
        "(declare-fun x () Int)(assert (forall ((y Int)) (= (RNE) (RNE))))",
        "(declare-fun x () Int)(assert (forall ((y Int)) (= ((_ +zero 8 24)) ((_ +zero 8 24)))))",
    ] {
        let mut driver = Driver::new("AUFBVDTNIRA").unwrap();
        commands(&mut driver, script);
        assert!(driver.prepare(&control()).is_err(), "{script}");
    }
}

#[test]
fn cancellation_returns_unknown_with_no_partial_preparation() {
    let mut driver = Driver::new("UFNIA").unwrap();
    commands(&mut driver, "(assert false)");
    let cancellation = CancellationToken::new();
    cancellation.cancel();
    let limits = CheckLimits {
        cancellation: Some(cancellation),
        ..CheckLimits::default()
    };
    let stopped = Rc::new(CheckControl::new(&limits));
    assert_eq!(driver.check(stopped.clone()).unwrap(), Decision::Unknown);
    assert!(driver.prepared.is_none());
    assert!(driver.prepare(&stopped).is_err());
    assert_eq!(
        driver.check(control()).unwrap(),
        if cfg!(feature = "certify") {
            Decision::Unsat
        } else {
            Decision::Unknown
        }
    );
    assert!(driver.prepared.is_some());
    let prepared = driver.prepared.as_ref().unwrap();
    assert!(erase::erase(&prepared.source, &stopped).is_err());
    assert!(binding::bind(
        &prepared.source,
        erase::erase(&prepared.source, &control()).unwrap(),
        &stopped
    )
    .is_err());
}

#[test]
fn malformed_signatures_binders_and_sort_declarations_refuse_preparation() {
    for text in [
        "(assert (not true false))",
        "(assert (= true 1))",
        "(assert (forall ((x Int) (x Int)) true))",
        "(assert (forall () true))",
        "(declare-sort U 1)",
        "(declare-const x Missing)",
        "(declare-const b (_ BitVec 0))",
        "(declare-const b (_ BitVec 8))(assert (= ((_ extract 8 0) b) b))",
        "(define-fun f ((x Int)) Int true)",
        "(assert (let ((x 1) (x 2)) true))",
    ] {
        let mut driver = Driver::new("UFNIA").unwrap();
        commands(&mut driver, text);
        assert!(driver.prepare(&control()).is_err(), "{text}");
        assert_eq!(driver.check(control()).unwrap(), Decision::Unknown);
        assert!(driver.prepared.is_none());
    }
}

#[test]
fn constructor_tests_constant_arrays_and_bitvector_literals_remain_opaque() {
    let (_, prepared) = prepared(
        "(declare-datatype D ((nil) (cons (value Int))))
        (declare-const d D)(declare-const x (_ BitVec 8))
        (assert ((_ is cons) d))
        (assert (= ((as const (Array Real D)) nil) ((as const (Array Real D)) d)))
        (assert (= (bvadd x (_ bv1 8)) #x01))
        (assert (= (select ((as const (Array Real D)) nil) 0) nil))",
    );
    assert_eq!(prepared.source.assertions.len(), 4);
    assert!(prepared
        .binding
        .erased()
        .functions
        .iter()
        .any(|key| matches!(key.operator, source::Operator::Tester(_))));
    assert!(prepared
        .binding
        .erased()
        .functions
        .iter()
        .any(|key| key.operator == source::Operator::Theory("const-array".into(), vec![])));
    assert!(prepared
        .binding
        .erased()
        .functions
        .iter()
        .any(|key| key.operator == source::Operator::Literal("bv1".into())));
}

#[test]
fn mixed_numeric_contexts_insert_coercions_and_keep_signatures_separate() {
    let (_, prepared) = prepared(
        "(declare-const x Int)(declare-const y Real)
        (assert (= (+ x 1.0) y))(assert (= (ite true x y) y))
        (assert (= x 1))(assert (= y 1.0))",
    );
    assert!(prepared
        .binding
        .erased()
        .functions
        .iter()
        .any(|key| key.signature.arguments == [source::Sort::Int]
            && key.signature.result == source::Sort::Real));
    assert!(prepared.binding.erased().sorts.contains(&source::Sort::Int));
    assert!(prepared
        .binding
        .erased()
        .sorts
        .contains(&source::Sort::Real));
}

#[test]
fn definition_closures_do_not_capture_call_site_binders() {
    let (_, prepared) = prepared(
        "(declare-const x Int)(define-fun f () Int x)
        (assert (forall ((x Int)) (= f x)))",
    );
    let equality = prepared
        .source
        .terms
        .iter()
        .find(|term| term.operator == source::Operator::Core("=".into()))
        .unwrap();
    assert!(matches!(
        prepared.source.terms[equality.arguments[0]].operator,
        source::Operator::Declared(_)
    ));
    assert!(matches!(
        prepared.source.terms[equality.arguments[1]].operator,
        source::Operator::Bound(_)
    ));
}

#[test]
fn arithmetic_boolean_and_indexed_signature_rules_are_exact() {
    use source::{signature, Sort::*};
    for (name, args, result) in [
        ("and", vec![], Bool),
        ("or", vec![Bool], Bool),
        ("not", vec![Bool], Bool),
        ("xor", vec![Bool, Bool], Bool),
        ("=>", vec![Bool, Bool], Bool),
        ("=", vec![Int, Int], Bool),
        ("distinct", vec![Real, Real], Bool),
        ("ite", vec![Bool, Int, Int], Int),
        ("+", vec![Int, Int], Int),
        ("-", vec![Int], Int),
        ("*", vec![Real, Real], Real),
        ("<", vec![Int, Int], Bool),
        (">", vec![Int, Int], Bool),
        ("<=", vec![Real, Real], Bool),
        (">=", vec![Real, Real], Bool),
        ("/", vec![Real, Real], Real),
        ("div", vec![Int, Int], Int),
        ("mod", vec![Int, Int], Int),
        ("abs", vec![Int], Int),
        ("to_real", vec![Int], Real),
        ("to_int", vec![Real], Int),
        ("is_int", vec![Real], Bool),
        ("concat", vec![BitVec(4), BitVec(4)], BitVec(8)),
        ("bvnot", vec![BitVec(8)], BitVec(8)),
        ("bvneg", vec![BitVec(8)], BitVec(8)),
    ] {
        assert_eq!(signature(name, &[], &args).unwrap().1, result, "{name}");
        assert!(signature(name, &[1], &args).is_err(), "{name}");
    }
    for name in [
        "bvand", "bvor", "bvxor", "bvnand", "bvnor", "bvxnor", "bvadd", "bvsub", "bvmul", "bvudiv",
        "bvurem", "bvsdiv", "bvsrem", "bvsmod", "bvshl", "bvlshr", "bvashr",
    ] {
        assert_eq!(
            signature(name, &[], &[BitVec(8), BitVec(8)]).unwrap(),
            (false, BitVec(8))
        );
        assert!(signature(name, &[], &[BitVec(8), BitVec(4)]).is_err());
    }
    for name in [
        "bvult", "bvule", "bvugt", "bvuge", "bvslt", "bvsle", "bvsgt", "bvsge",
    ] {
        assert_eq!(
            signature(name, &[], &[BitVec(8), BitVec(8)]).unwrap(),
            (false, Bool)
        );
    }
    for (name, indices, width) in [
        ("extract", vec![3, 0], 4),
        ("zero_extend", vec![4], 12),
        ("sign_extend", vec![4], 12),
        ("repeat", vec![2], 16),
        ("rotate_left", vec![1], 8),
        ("rotate_right", vec![1], 8),
    ] {
        assert_eq!(
            signature(name, &indices, &[BitVec(8)]).unwrap(),
            (false, BitVec(width))
        );
        assert!(signature(name, &indices, &[Int]).is_err());
    }
    assert_eq!(signature("divisible", &[3], &[Int]).unwrap(), (false, Bool));
    assert!(signature("divisible", &[0], &[Int]).is_err());
}

#[test]
fn independent_binding_checks_original_types_edges_and_binder_environments() {
    for alteration in 0..4 {
        let (_, prepared) = prepared("(assert (forall ((x Int)) (= x x)))");
        let Prepared {
            mut source,
            binding,
        } = prepared;
        drop(binding);
        let snapshot = Rc::get_mut(&mut source).unwrap();
        match alteration {
            0 => snapshot.terms[0].sort = source::Sort::Real,
            1 => snapshot.terms[0].operator = source::Operator::Bound(usize::MAX),
            2 => snapshot.terms[1].arguments[0] = snapshot.terms.len(),
            3 => snapshot.assertions[0].root = 0,
            _ => unreachable!(),
        }
        match erase::erase(&source, &control()) {
            Err(_) => assert_eq!(alteration, 2),
            Ok(erased) => assert!(binding::bind(&source, erased, &control()).is_err()),
        }
    }
}

#[test]
fn shared_boolean_dags_are_checked_once_per_binder_environment() {
    let mut text = String::from("(declare-const x Int)(assert (forall ((x Int)) ");
    text.push_str("(let ((p (= x 0))) ");
    for _ in 0..60 {
        text.push_str("(let ((p (and p p))) ");
    }
    text.push('p');
    for _ in 0..63 {
        text.push(')');
    }
    let (_, prepared) = prepared(&text);
    assert!(prepared.source.terms.len() < 100);
}

#[cfg(feature = "certify")]
#[test]
fn core_publication_rejects_the_shifted_named_index_trap() {
    let mut driver = Driver::new("UFNIA").unwrap();
    commands(
        &mut driver,
        "(declare-fun f (Int) Int)(declare-const x Int)
        (assert (> x 0))(assert (! (= (f x) 1) :named a))
        (assert (! (> (f x) 5) :named b))(assert (! (not (= (f x) 1)) :named c))",
    );
    assert_eq!(driver.check(control()).unwrap(), Decision::Unsat);
    let forms = driver.levels.iter().flatten().cloned().collect::<Vec<_>>();
    let names = crate::script_route::named_core::names(&forms);
    assert!(driver
        .publish_core(&forms, &names, vec!["b".into(), "c".into()], &control())
        .is_err());
    assert_eq!(
        driver
            .publish_core(
                &forms,
                &names,
                vec!["a".into(), "b".into(), "c".into()],
                &control()
            )
            .unwrap()
            .len(),
        3
    );
}

#[cfg(feature = "certify")]
#[test]
fn source_binding_rejects_dropped_indices_merged_domains_and_shifted_assertions() {
    let (_, prepared) = prepared(
        "(declare-const b (_ BitVec 8))(declare-const i Int)(declare-const r Real)
        (assert (= ((_ extract 3 0) b) ((_ extract 7 4) b)))
        (assert (= i 0))(assert (= r 0.0))",
    );
    let mut erased = erase::erase(&prepared.source, &control()).unwrap();
    for key in &mut erased.functions {
        if let source::Operator::Theory(name, indices) = &mut key.operator {
            if name == "extract" {
                indices.clear();
            }
        }
    }
    assert!(binding::bind(&prepared.source, erased, &control()).is_err());
    let mut erased = erase::erase(&prepared.source, &control()).unwrap();
    for sort in &mut erased.sorts {
        if *sort == source::Sort::Real {
            *sort = source::Sort::Int;
        }
    }
    assert!(binding::bind(&prepared.source, erased, &control()).is_err());
    let mut erased = erase::erase(&prepared.source, &control()).unwrap();
    erased.assertions.rotate_left(1);
    assert!(binding::bind(&prepared.source, erased, &control()).is_err());
}

#[cfg(feature = "certify")]
#[test]
fn actual_solved_snapshot_binding_rejects_changed_roots_sorts_and_functions() {
    let (_, prepared) = prepared("(declare-const x Int)(assert (= x 1))(assert (= x 2))");
    let erased = prepared.binding.erased();
    let (_session, snapshot, mut sorts, mut functions) =
        native::target_for_test(erased, &control()).unwrap();
    assert!(native::check_target(erased, &snapshot, &sorts, &functions, &control()).is_ok());
    sorts.swap(0, 1);
    assert!(native::check_target(erased, &snapshot, &sorts, &functions, &control()).is_err());
    sorts.swap(0, 1);
    functions.swap(0, 1);
    assert!(native::check_target(erased, &snapshot, &sorts, &functions, &control()).is_err());
    functions.swap(0, 1);
    let mut shifted = erased.clone();
    shifted.assertions.reverse();
    let (_session, snapshot, sorts, functions) =
        native::target_for_test(&shifted, &control()).unwrap();
    assert!(native::check_target(erased, &snapshot, &sorts, &functions, &control()).is_err());
}

#[cfg(feature = "certify")]
#[test]
fn actual_solved_snapshot_binding_rejects_aliased_function_handles() {
    let (_, prepared) = prepared("(declare-const x Int)(assert (not (= x 1)))");
    let erased = prepared.binding.erased();
    assert_eq!(erased.functions.len(), 2);
    assert_eq!(erased.functions[0].signature, erased.functions[1].signature);
    let mut aliased = erased.clone();
    for term in &mut aliased.terms {
        if term.operator == erase::AbstractOperator::Function(1) {
            term.operator = erase::AbstractOperator::Function(0);
        }
    }
    let (_session, snapshot, sorts, mut functions) =
        native::target_for_test(&aliased, &control()).unwrap();
    functions[1] = functions[0];
    assert!(native::check_target(erased, &snapshot, &sorts, &functions, &control()).is_err());
}

#[cfg(feature = "certify")]
#[test]
fn query_isolation_retires_receipts_and_fp_or_unsupported_syntax_stays_unknown() {
    let mut driver = Driver::new("UFNIA").unwrap();
    commands(&mut driver, "(assert false)");
    assert_eq!(driver.check(control()).unwrap(), Decision::Unsat);
    let receipt = driver.refutation.take().unwrap();
    assert_eq!(driver.check(control()).unwrap(), Decision::Unsat);
    assert!(!receipt.current(
        &driver.prepared.as_ref().unwrap().source,
        &driver.owner,
        driver.revision,
        &control()
    ));
    let mut sibling = Driver::new("UFNIA").unwrap();
    commands(&mut sibling, "(assert true)");
    assert_eq!(sibling.check(control()).unwrap(), Decision::Unknown);
    assert!(!receipt.current(
        &sibling.prepared.as_ref().unwrap().source,
        &sibling.owner,
        sibling.revision,
        &control()
    ));
    for source in [
        "(declare-const f (_ FloatingPoint 8 24))(assert false)",
        "(assert (fp.eq ((_ to_fp 8 24) #x00000000) ((_ to_fp 8 24) #x00000000)))",
        "(declare-sort U 1)(assert false)",
        "(define-fun-rec f ((x Int)) Int (f x))(assert false)",
        "(declare-datatype L ((nil)))(declare-const l L)(assert (match l ((nil false))))",
    ] {
        let mut driver = Driver::new("UFNIA").unwrap();
        commands(&mut driver, source);
        assert_eq!(
            driver.check(control()).unwrap(),
            Decision::Unknown,
            "{source}"
        );
        assert!(driver.refutation.is_none());
    }
}

#[cfg(feature = "certify")]
#[test]
fn globals_survive_pop_and_core_access_expires_after_a_mutation() {
    let mut driver = Driver::new("UFNIA").unwrap();
    driver.push(Some(1)).unwrap().unwrap();
    let mut reader = FormReader::new("global declaration");
    reader.feed(b"(declare-const x Int)").unwrap();
    reader.finish();
    let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
        panic!()
    };
    driver.global_command(form, &control()).unwrap();
    driver.pop(Some(1)).unwrap().unwrap();
    commands(
        &mut driver,
        "(assert (! (= x x) :named a))(assert (! (distinct x x) :named b))",
    );
    assert_eq!(driver.check(control()).unwrap(), Decision::Unsat);
    assert_eq!(
        driver
            .core_with_runtime(&CheckLimits::default(), None)
            .unwrap()
            .unwrap(),
        ["b"]
    );
    commands(&mut driver, "(assert true)");
    assert!(driver
        .core_with_runtime(&CheckLimits::default(), None)
        .unwrap()
        .is_err());
}

#[cfg(feature = "certify")]
#[test]
fn resets_discard_the_previous_query_maps_and_refutation() {
    use crate::query::ProofMode;
    use crate::script_route::{serve_with_core_limits, Reply};
    use crate::session::CheckStatus;
    let mut route = None;
    let limits = CheckLimits::default();
    let mut reader = FormReader::new("reset scopes");
    reader
        .feed(
            b"(set-logic UFNIA)(declare-const p Bool)(assert false)(check-sat)
        (reset-assertions)(declare-const p Bool)(assert p)(check-sat)
        (reset)(set-logic UFNIA)(declare-const p Bool)(assert (not p))(check-sat)",
        )
        .unwrap();
    reader.finish();
    let mut answers = Vec::new();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        if let Some(Reply::Status(status)) = serve_with_core_limits(
            &mut route,
            form,
            true,
            ProofMode::Disabled,
            &limits,
            None,
            None,
        ) {
            answers.push(status);
        }
    }
    assert_eq!(answers.len(), 3);
    assert_eq!(answers[0], CheckStatus::Unsat);
    assert_ne!(answers[1], CheckStatus::Unsat);
    assert_ne!(answers[2], CheckStatus::Unsat);
}

#[cfg(not(feature = "certify"))]
#[test]
fn default_build_does_not_admit_the_equality_abstraction_route() {
    let mut reader = FormReader::new("default admission");
    // AUFLIRA: admitted only by the equality abstraction (UFNIA now also has the UF+arithmetic route, QINC-3).
    reader.feed(b"(set-logic AUFLIRA)").unwrap();
    reader.finish();
    let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
        panic!()
    };
    assert!(!crate::script_route::takes(&None, form));
}

#[cfg(feature = "certify")]
#[test]
fn equality_core_deletion_rechecks_quantified_chunks_and_single_names() {
    let mut driver = Driver::new("UFNIA").unwrap();
    commands(
        &mut driver,
        "(declare-fun f (Int) Int)
        (assert (! true :named spare0))(assert (! true :named spare1))
        (assert (! (forall ((x Int)) (= (f x) x)) :named rule))
        (assert (! true :named spare2))(assert (! true :named spare3))
        (assert (! (not (= (f 0) 0)) :named conflict))
        (assert (! true :named spare4))(assert (! true :named spare5))",
    );
    assert_eq!(driver.check(control()).unwrap(), Decision::Unsat);
    assert_eq!(
        driver
            .core_with_runtime(&CheckLimits::default(), None)
            .unwrap()
            .unwrap(),
        ["rule", "conflict"]
    );
}

#[cfg(feature = "certify")]
#[test]
fn datatype_core_support_maps_original_assertion_positions_and_stays_opt_in() {
    let text = "(declare-datatype N ((z) (s (pred N))))
        (declare-fun p (N) Bool)
        (assert (! true :named spare))
        (assert (! (forall ((x N)) (p x)) :named rule))
        (assert (! (not (p z)) :named conflict))";
    let mut ordinary = Driver::new("UFDT").unwrap();
    commands(&mut ordinary, text);
    assert_eq!(ordinary.check(control()).unwrap(), Decision::Unsat);
    assert!(ordinary.refutation.as_ref().unwrap().support.is_none());

    let mut driver = Driver::with_cores("UFDT").unwrap();
    commands(&mut driver, text);
    assert_eq!(driver.check(control()).unwrap(), Decision::Unsat);
    let support = driver
        .refutation
        .as_ref()
        .unwrap()
        .support
        .as_ref()
        .unwrap();
    assert_eq!(support, &[1, 2]);
    assert_eq!(
        driver
            .core_with_runtime(&CheckLimits::default(), None)
            .unwrap()
            .unwrap(),
        ["rule", "conflict"]
    );
}

#[cfg(feature = "certify")]
#[test]
fn datatype_core_replay_refuses_a_satisfiable_support_hint_and_falls_back() {
    let mut driver = Driver::with_cores("UFDT").unwrap();
    commands(
        &mut driver,
        "(declare-datatype N ((z) (s (pred N))))
        (declare-fun p (N) Bool)
        (assert (! true :named spare))
        (assert (! (forall ((x N)) (p x)) :named rule))
        (assert (! (not (p z)) :named conflict))",
    );
    assert_eq!(driver.check(control()).unwrap(), Decision::Unsat);
    driver.refutation.as_mut().unwrap().support = Some(vec![0]);
    let forms = driver.levels.iter().flatten().cloned().collect::<Vec<_>>();
    let names = crate::script_route::named_core::names(&forms);
    assert!(driver
        .publish_core(&forms, &names, vec!["spare".into()], &control())
        .is_err());
    assert_eq!(
        driver
            .core_with_runtime(&CheckLimits::default(), None)
            .unwrap()
            .unwrap(),
        ["rule", "conflict"]
    );
}

#[cfg(feature = "certify")]
#[test]
fn datatype_core_support_expires_with_the_assertion_scope() {
    let mut driver = Driver::with_cores("UFDT").unwrap();
    commands(
        &mut driver,
        "(declare-sort U 0)(declare-const a U)(declare-fun p (U) Bool)
        (assert (! (forall ((x U)) (p x)) :named rule))",
    );
    driver.push(Some(1)).unwrap().unwrap();
    commands(&mut driver, "(assert (! (not (p a)) :named conflict))");
    assert_eq!(driver.check(control()).unwrap(), Decision::Unsat);
    assert!(driver.refutation.as_ref().unwrap().support.is_some());
    driver.pop(Some(1)).unwrap().unwrap();
    assert!(driver.refutation.is_none());
    assert!(driver
        .core_with_runtime(&CheckLimits::default(), None)
        .unwrap()
        .is_err());
}

#[cfg(feature = "certify")]
#[test]
fn equality_core_deletion_keeps_definitions_and_unnamed_quantified_background() {
    let mut driver = Driver::new("UFNIA").unwrap();
    commands(
        &mut driver,
        "(define-fun square ((x Int)) Int (* x x))
        (assert (forall ((x Int)) (= (square x) x)))
        (assert (! true :named spare))
        (assert (! (not (= (square 0) 0)) :named |needed name|))",
    );
    assert_eq!(driver.check(control()).unwrap(), Decision::Unsat);
    assert_eq!(
        driver
            .core_with_runtime(&CheckLimits::default(), None)
            .unwrap()
            .unwrap(),
        ["|needed name|"]
    );
}

#[cfg(feature = "certify")]
#[test]
fn equality_core_deletion_keeps_referenced_name_owners() {
    let mut driver = Driver::new("UFNIA").unwrap();
    commands(
        &mut driver,
        "(declare-const x Int)
        (assert (! (= x x) :named |owner name|))
        (assert (! (not |owner name|) :named conflict))
        (assert (! true :named spare))",
    );
    assert_eq!(driver.check(control()).unwrap(), Decision::Unsat);
    assert_eq!(
        driver
            .core_with_runtime(&CheckLimits::default(), None)
            .unwrap()
            .unwrap(),
        ["|owner name|", "conflict"]
    );
}

#[cfg(feature = "certify")]
#[test]
fn equality_core_deletion_can_release_an_empty_core_from_background() {
    let mut driver = Driver::new("UFNIA").unwrap();
    commands(&mut driver, "(assert false)(assert (! true :named spare))");
    assert_eq!(driver.check(control()).unwrap(), Decision::Unsat);
    assert!(driver
        .core_with_runtime(&CheckLimits::default(), None)
        .unwrap()
        .unwrap()
        .is_empty());
}

#[cfg(feature = "certify")]
#[test]
fn equality_core_deletion_replays_assumptions_as_unnamed_background() {
    let mut driver = Driver::new("UFNIA").unwrap();
    commands(
        &mut driver,
        "(declare-const p Bool)(assert (! p :named needed))(assert (! true :named spare))",
    );
    let mut reader = FormReader::new("core assumptions");
    reader.feed(b"(check-sat-assuming ((not p)))").unwrap();
    reader.finish();
    let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
        panic!()
    };
    assert_eq!(
        driver.check_assuming(form, control()).unwrap().unwrap(),
        Decision::Unsat
    );
    assert_eq!(
        driver
            .core_with_runtime(&CheckLimits::default(), None)
            .unwrap()
            .unwrap(),
        ["needed"]
    );
}

#[cfg(feature = "certify")]
#[test]
fn equality_core_deletion_rechecks_the_full_fallback_when_all_names_are_needed() {
    let mut driver = Driver::new("UFNIA").unwrap();
    commands(
        &mut driver,
        "(declare-const p Bool)
        (assert (! p :named positive))(assert (! (not p) :named negative))",
    );
    assert_eq!(driver.check(control()).unwrap(), Decision::Unsat);
    assert_eq!(
        driver
            .core_with_runtime(&CheckLimits::default(), None)
            .unwrap()
            .unwrap(),
        ["positive", "negative"]
    );
    let stopped = CheckLimits {
        timeout: Some(std::time::Duration::ZERO),
        ..CheckLimits::default()
    };
    assert!(driver.core_with_runtime(&stopped, None).unwrap().is_err());
}

#[cfg(feature = "certify")]
#[test]
fn equality_core_final_replay_refuses_a_needed_assertion_dropped_by_the_shrinker() {
    use crate::script_route::named_core::{self, Probe, ProbePhase};
    let mut driver = Driver::new("UFNIA").unwrap();
    commands(
        &mut driver,
        "(declare-const p Bool)
        (assert (! p :named positive))(assert (! (not p) :named negative))",
    );
    assert_eq!(driver.check(control()).unwrap(), Decision::Unsat);
    let forms = driver.levels.iter().flatten().cloned().collect::<Vec<_>>();
    let names = named_core::names(&forms);
    let mut final_refused = false;
    let kept = named_core::release(
        &names,
        vec![true; names.entries.len()],
        &CheckLimits::default(),
        None,
        |kept, control, phase| {
            if phase == ProbePhase::Deletion {
                return Probe::CheckedUnsat;
            }
            assert_eq!(phase, ProbePhase::Final);
            let candidate = names
                .entries
                .iter()
                .zip(kept)
                .filter_map(|((_, name), &keep)| keep.then_some(name.clone()))
                .collect();
            final_refused = driver
                .publish_core(&forms, &names, candidate, &control)
                .is_err();
            if final_refused {
                Probe::Inconclusive
            } else {
                Probe::CheckedUnsat
            }
        },
    );
    assert!(final_refused);
    assert!(kept.is_none());
}

#[cfg(feature = "certify")]
#[test]
fn equality_core_probes_share_remaining_time_and_preserve_cancellation() {
    use std::time::Duration;
    for (timeout, expected) in [
        (None, None),
        (
            Some(Duration::from_secs(1200)),
            Some(Duration::from_secs(300)),
        ),
        (Some(Duration::ZERO), Some(Duration::ZERO)),
        (
            Some(Duration::from_millis(4)),
            Some(Duration::from_millis(1)),
        ),
    ] {
        let cancellation = CancellationToken::new();
        let limits = core_probe_limits(&CheckLimits {
            timeout,
            cancellation: Some(cancellation.clone()),
        });
        assert_eq!(limits.timeout, expected);
        cancellation.cancel();
        assert!(CheckControl::new(&limits).poll().is_err());
    }
}

#[cfg(feature = "certify")]
#[test]
fn equality_core_shrinking_scales_with_name_count_without_a_timeout() {
    use std::time::Duration;
    let unlimited = CheckLimits::default();
    assert_eq!(
        core_shrink_limits(&unlimited, 0).timeout,
        Some(Duration::from_millis(200))
    );
    assert_eq!(
        core_shrink_limits(&unlimited, 50).timeout,
        Some(Duration::from_secs(10))
    );
    for timeout in [Duration::ZERO, Duration::from_secs(100)] {
        let limits = CheckLimits {
            timeout: Some(timeout),
            ..unlimited.clone()
        };
        assert_eq!(core_shrink_limits(&limits, 50).timeout, Some(timeout));
    }
}

#[cfg(feature = "certify")]
#[test]
fn equality_core_deletion_keeps_a_checked_core_after_inconclusive_quantified_probes() {
    let mut driver = Driver::new("ABV").unwrap();
    commands(
        &mut driver,
        include_str!("../../../tests/fixtures/equality-abstraction/quantified-core-probe.smt2"),
    );
    assert_eq!(driver.check(control()).unwrap(), Decision::Unsat);
    let candidate = driver
        .core_with_runtime(&CheckLimits::default(), None)
        .unwrap()
        .unwrap();
    assert!(!candidate.is_empty());
    let forms = driver.levels.iter().flatten().cloned().collect::<Vec<_>>();
    let names = crate::script_route::named_core::names(&forms);
    assert!(driver
        .publish_core(&forms, &names, candidate, &control())
        .is_ok());
}

#[cfg(feature = "certify")]
#[test]
fn real_function_identities_preserve_binder_and_result_sorts() {
    for (rhs, expected) in [("(+ a (/ (* x x) 4.0))", Some(None)), ("(* x x)", None)] {
        let mut driver = Driver::new("UFNIRA").unwrap();
        commands(
            &mut driver,
            &format!(
                "(declare-fun a () Real)(declare-fun f (Real) Real)
            (assert (forall ((x Real)) (= (f x) (+ a (/ (* x x) 4.0)))))
            (assert (not (forall ((x Real)) (= (f x) {rhs}))))"
            ),
        );
        let prepared = driver.prepare(&control()).unwrap();
        assert_eq!(
            functional::decide(&prepared.source, &driver.levels, &control()),
            expected
        );
    }
    for (claim, expected) in [("(* a a)", Decision::Unsat), ("(* a a a)", Decision::Sat)] {
        let mut driver = Driver::new("UFNIRA").unwrap();
        commands(
            &mut driver,
            &format!(
                "(declare-fun f (Real) Real)
            (assert (forall ((x Real)) (= (f x) (* x x))))
            (assert (not (forall ((a Real)) (= (f a) {claim}))))"
            ),
        );
        assert_eq!(driver.check(control()).unwrap(), expected);
        assert_eq!(driver.has_model(), expected == Decision::Sat);
    }
    for text in [
        "(declare-fun f (Real) Int)(assert (forall ((x Real)) (= (f x) x)))",
        "(declare-fun f (Real) Real)(assert (forall ((x Int)) (= (f x) x)))",
    ] {
        let mut driver = Driver::new("UFNIRA").unwrap();
        commands(&mut driver, text);
        let prepared = driver.prepare(&control()).unwrap();
        assert_eq!(
            functional::decide(&prepared.source, &driver.levels, &control()),
            None
        );
    }
}
