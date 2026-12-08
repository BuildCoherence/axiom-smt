use super::*;
use crate::reader::{ReadOutcome, SExprReader};

fn command(driver: &mut Driver, source: &str, global: bool) {
    let mut reader = SExprReader::new("FP retained scopes");
    reader.feed(source.as_bytes()).unwrap();
    reader.finish();
    let control = CheckControl::new(&CheckLimits::default());
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        let syntax = Syntax::from_tree(&form);
        if global {
            driver.global_command(syntax.root(), &control).unwrap();
        } else {
            driver.command(syntax.root(), &control).unwrap();
        }
    }
}

fn check(driver: &mut Driver) -> Decision {
    driver
        .check(Rc::new(CheckControl::new(&CheckLimits::default())))
        .unwrap()
}

#[test]
fn fp_retained_repeated_check_preserves_lowered_term_identity() {
    let mut driver = entry_tests::driver("(declare-const x (_ BitVec 8))(assert (= x #x01))");
    assert_eq!(check(&mut driver), Decision::Sat);
    let terms = driver.retained.as_ref().unwrap().terms.clone();
    assert_eq!(check(&mut driver), Decision::Sat);
    assert_eq!(driver.retained.as_ref().unwrap().terms, terms);
    command(&mut driver, "(assert (bvult x #x02))", false);
    assert_eq!(check(&mut driver), Decision::Sat);
    assert_eq!(
        &driver.retained.as_ref().unwrap().terms[..terms.len()],
        terms
    );
}

#[test]
fn fp_retained_nested_scopes_and_siblings_do_not_keep_popped_assertions() {
    let mut driver = entry_tests::driver("(declare-const x (_ BitVec 8))(assert (= x #x01))");
    assert_eq!(check(&mut driver), Decision::Sat);
    driver.push(Some(2)).unwrap().unwrap();
    command(&mut driver, "(assert (= x #x02))", false);
    assert_eq!(check(&mut driver), Decision::Unknown);
    driver.pop(Some(1)).unwrap().unwrap();
    assert_eq!(check(&mut driver), Decision::Sat);
    command(&mut driver, "(assert (= x #x03))", false);
    assert_eq!(check(&mut driver), Decision::Unknown);
    driver.pop(Some(1)).unwrap().unwrap();
    assert_eq!(check(&mut driver), Decision::Sat);
    command(&mut driver, "(assert (= x #x04))", false);
    assert_eq!(check(&mut driver), Decision::Unknown);
}

#[test]
fn fp_retained_push_pop_before_a_check_keeps_the_live_prefix() {
    let mut driver = entry_tests::driver("(declare-const p Bool)(assert p)");
    assert_eq!(check(&mut driver), Decision::Sat);
    driver.push(Some(3)).unwrap().unwrap();
    command(&mut driver, "(assert (not p))", false);
    driver.pop(Some(2)).unwrap().unwrap();
    assert_eq!(check(&mut driver), Decision::Sat);
    driver.push(Some(0)).unwrap().unwrap();
    driver.pop(Some(0)).unwrap().unwrap();
    assert_eq!(check(&mut driver), Decision::Sat);
}

#[test]
fn fp_retained_popped_definitions_and_sort_aliases_are_rebuilt() {
    let mut driver = Driver::default();
    driver.push(Some(1)).unwrap().unwrap();
    command(&mut driver, "(define-sort W () (_ BitVec 8))(declare-const x W)(define-fun f () W #x01)(assert (= x f))", false);
    assert_eq!(check(&mut driver), Decision::Sat);
    driver.pop(Some(1)).unwrap().unwrap();
    assert!(driver.retained.is_none());
    driver.push(Some(1)).unwrap().unwrap();
    command(
        &mut driver,
        "(define-sort W () (_ BitVec 4))(declare-const x W)(define-fun f () W #x2)(assert (= x f))",
        false,
    );
    assert_eq!(check(&mut driver), Decision::Sat);
    assert!(driver.model.as_ref().unwrap().0.contains("(_ bv2 4)"));
}

#[test]
fn fp_retained_global_commands_invalidate_parent_preparation() {
    let mut driver = entry_tests::driver("(declare-const p Bool)(assert p)");
    assert_eq!(check(&mut driver), Decision::Sat);
    driver.push(Some(1)).unwrap().unwrap();
    command(&mut driver, "(declare-const q Bool)", true);
    assert!(driver.retained.is_none());
    command(&mut driver, "(assert q)", false);
    assert_eq!(check(&mut driver), Decision::Sat);
    driver.pop(Some(1)).unwrap().unwrap();
    command(&mut driver, "(assert (not q))", false);
    assert_eq!(check(&mut driver), Decision::Sat);
}

#[test]
fn fp_retained_array_declarations_switch_logic_and_survive_assertion_pop() {
    let mut driver = entry_tests::driver("(declare-const p Bool)(assert p)");
    assert_eq!(check(&mut driver), Decision::Sat);
    command(
        &mut driver,
        "(declare-const a (Array (_ BitVec 8) (_ BitVec 8)))",
        false,
    );
    assert!(driver.retained.is_none());
    driver.push(Some(1)).unwrap().unwrap();
    command(&mut driver, "(assert (= (select a #x01) #x02))", false);
    assert_eq!(check(&mut driver), Decision::Sat);
    driver.pop(Some(1)).unwrap().unwrap();
    driver.push(Some(1)).unwrap().unwrap();
    command(&mut driver, "(assert (= (select a #x01) #x03))", false);
    assert_eq!(check(&mut driver), Decision::Sat);
}

#[test]
fn fp_retained_cached_calls_replay_conversion_requirements_after_pop() {
    let mut driver =
        entry_tests::driver("(define-fun f ((v Float16)) (_ BitVec 8) ((_ fp.to_ubv 8) RTZ v))");
    assert_eq!(check(&mut driver), Decision::Sat);
    for _ in 0..2 {
        driver.push(Some(1)).unwrap().unwrap();
        command(&mut driver, "(assert (= (f (_ NaN 5 11)) #x00))", false);
        assert_eq!(check(&mut driver), Decision::Unknown);
        driver.pop(Some(1)).unwrap().unwrap();
        assert_eq!(check(&mut driver), Decision::Sat);
    }
}

#[test]
fn fp_retained_failed_suffix_and_cancelled_check_retry_from_originals() {
    let mut driver = entry_tests::driver("(declare-const p Bool)(assert p)");
    assert_eq!(check(&mut driver), Decision::Sat);
    driver.push(Some(1)).unwrap().unwrap();
    command(&mut driver, "(assert (unsupported p))", false);
    assert_eq!(check(&mut driver), Decision::Unknown);
    assert!(driver.retained.is_none());
    driver.pop(Some(1)).unwrap().unwrap();
    assert_eq!(check(&mut driver), Decision::Sat);
    command(&mut driver, "(assert (or p false))", false);
    let cancellation = crate::query::CancellationToken::new();
    cancellation.cancel();
    assert_eq!(
        driver
            .check(Rc::new(CheckControl::new(&CheckLimits {
                timeout: None,
                cancellation: Some(cancellation)
            })))
            .unwrap(),
        Decision::Unknown
    );
    assert_eq!(check(&mut driver), Decision::Sat);
}

#[test]
fn fp_retained_warm_candidate_still_requires_original_model_evaluation() {
    let mut driver = entry_tests::driver("(declare-const p Bool)(assert p)");
    assert_eq!(check(&mut driver), Decision::Sat);
    PRINTED_MODEL.with(|fault| *fault.borrow_mut() = Some("((define-fun p () Bool false))".into()));
    assert_eq!(check(&mut driver), Decision::Unknown);
    assert_eq!(check(&mut driver), Decision::Sat);
}

#[test]
fn fp_array_read_over_write_is_checked_on_the_original_assertions() {
    let mut driver = entry_tests::driver("(declare-const a (Array (_ BitVec 8) (_ BitVec 8)))(declare-const r (_ BitVec 8))(assert (= r (select (store (store a #x01 #x2a) #x02 #x29) #x01)))(assert (= r #x2a))");
    assert_eq!(check(&mut driver), Decision::Sat);
    driver.push(Some(1)).unwrap().unwrap();
    command(&mut driver, "(assert (= r #x29))", false);
    assert_eq!(check(&mut driver), Decision::Unknown);
    driver.pop(Some(1)).unwrap().unwrap();
    assert_eq!(check(&mut driver), Decision::Sat);
}

#[test]
fn fp_conditional_store_index_preserves_a_possible_hit() {
    let mut driver = entry_tests::driver("(declare-const p Bool)(declare-const a (Array (_ BitVec 8) (_ BitVec 8)))(declare-const r (_ BitVec 8))(assert p)(assert (= (select a #x01) #x29))(assert (= r (select (store a (ite p #x01 #x00) #x2a) #x01)))(assert (= r #x2a))");
    assert_eq!(check(&mut driver), Decision::Sat);
}

#[test]
fn fp_real_rounding_literal_bindings_preserve_models_and_scopes() {
    let mut reader = SExprReader::new("rounding model values");
    reader.feed(b"mode out").unwrap();
    reader.finish();
    let ReadOutcome::Item(mode) = reader.next_form().unwrap() else {
        panic!("missing mode term");
    };
    let ReadOutcome::Item(out) = reader.next_form().unwrap() else {
        panic!("missing output term");
    };
    for (tag, names) in [
        ["RNE", "roundNearestTiesToEven"],
        ["RNA", "roundNearestTiesToAway"],
        ["RTP", "roundTowardPositive"],
        ["RTN", "roundTowardNegative"],
        ["RTZ", "roundTowardZero"],
    ]
    .into_iter()
    .enumerate()
    {
        for (order, name) in names.into_iter().enumerate() {
            let expected = if matches!(tag, 1 | 2) {
                0x3f800001
            } else {
                0x3f800000
            };
            let binding = if order == 0 {
                format!("(= mode {name})")
            } else {
                format!("(= {name} mode)")
            };
            let source = format!("(declare-const mode RoundingMode)(declare-const out Float32)(define-fun sum () Float32 (fp.add mode ((_ to_fp 8 24) #x3f800000) ((_ to_fp 8 24) #x33800000)))(assert (= out sum))(assert {binding})(assert (= out ((_ to_fp 8 24) #x{expected:08x})))");
            let mut driver = Driver::with_reals();
            command(&mut driver, &source, false);
            let control = CheckControl::new(&CheckLimits::default());
            let (_, model) = driver.decide(None, &control).unwrap();
            assert!(
                matches!(model.eval(&mode, &Default::default(), &control), Ok(fp::Value::Rounding(found)) if found == tag as u8)
            );
            assert!(
                matches!(model.eval(&out, &Default::default(), &control), Ok(fp::Value::Float(_, bits)) if bits == expected)
            );
            driver.push(Some(1)).unwrap().unwrap();
            let conflicting = if tag == 0 { "RNA" } else { "RNE" };
            command(
                &mut driver,
                &format!("(assert (= mode {conflicting}))"),
                false,
            );
            assert!(driver.decide(None, &control).is_err());
            driver.pop(Some(1)).unwrap().unwrap();
            let (_, restored) = driver.decide(None, &control).unwrap();
            assert!(
                matches!(restored.eval(&mode, &Default::default(), &control), Ok(fp::Value::Rounding(found)) if found == tag as u8)
            );
        }
    }
}

#[test]
fn fp_retained_whole_query_real_and_quantified_preparation_stays_fresh() {
    let mut driver = Driver::with_reals();
    command(
        &mut driver,
        "(declare-const x Real)(assert (= x 1.0))",
        false,
    );
    assert_eq!(check(&mut driver), Decision::Sat);
    assert!(driver.retained.is_none());
    driver.push(Some(1)).unwrap().unwrap();
    command(&mut driver, "(assert (= x 2.0))", false);
    assert_eq!(check(&mut driver), Decision::Unknown);
    driver.pop(Some(1)).unwrap().unwrap();
    assert_eq!(check(&mut driver), Decision::Sat);
    let mut driver = Driver::with_quantifiers(false);
    command(&mut driver, "(assert (exists ((p Bool)) p))", false);
    assert_eq!(check(&mut driver), Decision::Sat);
    assert!(driver.retained.is_none());
}
