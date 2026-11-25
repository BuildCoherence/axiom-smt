use super::*;
use crate::query::CheckLimits;
use crate::reader::{FormReader, ReadOutcome};
use crate::script_route::ufla::{model::Table, tests::decide};
use crate::script_route::{Decision, ScriptDriver};

fn parse(text: &str) -> Vec<SExpr> {
    let mut reader = FormReader::new("boolean-arguments");
    reader.feed(text.as_bytes()).unwrap();
    reader.finish();
    let mut result = Vec::new();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        result.push(form.to_sexpr());
    }
    result
}

#[test]
fn boolean_argument_congruence_has_checked_evidence_in_both_numeric_lanes() {
    for (logic, numeric) in [
        ("QF_UFLIA", "Int"),
        ("QF_UFNIA", "Int"),
        ("QF_UFIDL", "Int"),
        ("QF_AUFLIA", "Int"),
        ("QF_ANIA", "Int"),
        ("QF_AUFNIA", "Int"),
        ("ALIA", "Int"),
        ("ANIA", "Int"),
        ("QF_UFLRA", "Real"),
        ("QF_UFNRA", "Real"),
    ] {
        let (decision, driver) = decide(logic, &format!("(declare-fun f (Bool) {numeric})(declare-const b Bool)(assert b)(assert (distinct (f b) (f true)))"));
        assert_eq!(decision, Decision::Unsat, "{logic}: {:?}", driver.reason());
        assert_eq!(driver.unsat_level(), Some(UnsatEvidenceLevel::Lemma));
    }
}

#[test]
fn boolean_tables_are_printed_with_original_signatures_and_judged() {
    for (logic, numeric) in [("QF_UFLIA", "Int"), ("QF_UFLRA", "Real")] {
        let (decision, driver) = decide(logic, &format!("(declare-fun f (Bool {numeric} Bool) Bool)(assert (f true 7 false))(assert (not (f false 7 true)))"));
        assert_eq!(decision, Decision::Sat, "{:?}", driver.reason());
        let printed = driver
            .model(&CheckControl::new(&CheckLimits::default()))
            .unwrap();
        assert!(
            printed.contains("(x!1 Bool)") && printed.contains("(x!3 Bool)"),
            "{printed}"
        );
        assert!(!printed.contains("@bool!"), "{printed}");
    }
}

#[test]
fn boolean_results_can_feed_other_functions_inside_arithmetic() {
    let (decision, driver) = decide("QF_UFNIA", "(declare-fun p (Bool) Bool)(declare-fun f (Bool) Int)(assert (p true))(assert (= (+ (f (p true)) 1) 3))(assert (distinct (f true) 2))");
    assert_eq!(decision, Decision::Unsat, "{:?}", driver.reason());
}

#[test]
fn definitions_aliases_lets_and_named_assertions_preserve_boolean_values() {
    let (decision, driver) = decide("QF_UFLIA", "(define-sort B () Bool)(declare-fun f (B) Int)(define-fun g ((b B)) Int (let ((v (f b))) (+ v (f false))))(assert (! (= (g true) 3) :named total))(assert (= (f false) 1))");
    assert_eq!(decision, Decision::Sat, "{:?}", driver.reason());
}

#[test]
fn encoded_function_names_cannot_become_arithmetic_operators() {
    for source in [
        "(declare-fun select (Bool) Int)(assert (= (select true) 7))",
        "(declare-fun |let| (Bool) Int)(declare-fun |!| (Bool) Bool)(assert (= (let ((b (|!| true))) (|let| b)) 7))",
        "(declare-fun |as| (Bool) Int)(assert (= (|as| false) 7))",
    ] {
        let (decision, driver) = decide("QF_UFLIA", source);
        assert_eq!(decision, Decision::Sat, "{source}: {:?}", driver.reason());
    }
}

#[test]
fn theory_function_shadowing_stays_unknown() {
    for source in [
        "(declare-fun |not| (Bool) Bool)(assert (not true))",
        "(declare-fun |+| (Bool Bool) Int)(assert (= (|+| true false) 7))",
    ] {
        let (decision, _) = decide("QF_UFLIA", source);
        assert_eq!(decision, Decision::Unknown);
    }
    let original = parse("(declare-fun |not| (Bool) Bool)(assert (not true))");
    let lowered = parse("(declare-fun |@bool!0| (Int) Bool)(assert (|@bool!0| (ite true 1 0)))");
    let refs = original.iter().collect::<Vec<_>>();
    assert!(binding::admit(
        &refs,
        &lowered,
        false,
        &CheckControl::new(&CheckLimits::default())
    )
    .is_err());
}

#[test]
fn generated_names_avoid_all_source_names() {
    let (decision, driver) = decide("QF_UFLIA", "(declare-const |@bool!0| Bool)(declare-fun f (Bool) Int)(assert |@bool!0|)(assert (= (f |@bool!0|) 2))");
    assert_eq!(decision, Decision::Sat, "{:?}", driver.reason());
}

#[test]
fn original_argument_sorts_remain_required() {
    let (decision, _) = decide("QF_UFLIA", "(declare-fun f (Bool) Int)(assert (= (f 1) 0))");
    assert_eq!(decision, Decision::Unknown);
}

#[test]
fn boolean_argument_answers_follow_push_and_pop() {
    let (decision, mut driver) = decide(
        "QF_UFLIA",
        "(declare-fun f (Bool) Int)(assert (= (f true) 1))",
    );
    assert_eq!(decision, Decision::Sat);
    driver.push(Some(1)).unwrap().unwrap();
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    let mut reader = FormReader::new("scope");
    reader.feed(b"(assert (= (f true) 2))").unwrap();
    reader.finish();
    let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
        panic!("assertion")
    };
    driver.command(form, &control).unwrap();
    assert_eq!(driver.check(control.clone()).unwrap(), Decision::Unsat);
    driver.pop(Some(1)).unwrap().unwrap();
    assert_eq!(driver.check(control).unwrap(), Decision::Sat);
}

#[test]
fn encoded_refutations_do_not_supply_native_full_evidence() {
    let (_, mut driver) = decide(
        "QF_UFIDL",
        "(declare-fun f (Bool) Int)(assert (= (f true) 0))(assert (= (f true) 1))",
    );
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    assert_eq!(
        driver.check_at(control, UnsatEvidenceLevel::Full).unwrap(),
        Decision::Unknown
    );
    assert_eq!(driver.unsat_level(), None);
}

#[test]
fn independent_binding_rejects_changed_conditions_codes_names_and_roots() {
    let source = parse("(declare-fun f (Bool) Int)(declare-const b Bool)(assert (= (f b) 2))");
    let refs = source.iter().collect::<Vec<_>>();
    let target = "(declare-fun |@bool!0| (Int) Int)(declare-const b Bool)(assert (= (|@bool!0| (ite b 1 0)) 2))";
    let control = CheckControl::new(&CheckLimits::default());
    binding::admit(&refs, &parse(target), false, &control).unwrap();
    for changed in [
        target.replace("ite b 1 0", "ite true 1 0"),
        target.replace("ite b 1 0", "ite b 0 1"),
        target.replace("ite b 1 0", "ite b 1 1"),
        target.replace("(Int) Int", "(Int) Bool"),
        target.replace("@bool!0", "b"),
        format!("{target}(assert false)"),
        target.replace("(assert (= (|@bool!0| (ite b 1 0)) 2))", ""),
    ] {
        assert!(
            binding::admit(&refs, &parse(&changed), false, &control).is_err(),
            "{changed}"
        );
    }
}

#[test]
fn independent_binding_preserves_distinct_functions_and_argument_positions() {
    let source = parse("(declare-fun f (Bool Bool) Int)(declare-fun g (Bool) Int)(declare-const b Bool)(assert (= (f b false) (g true)))");
    let refs = source.iter().collect::<Vec<_>>();
    let target = "(declare-fun |@bool!0| (Int Int) Int)(declare-fun |@bool!1| (Int) Int)(declare-const b Bool)(assert (= (|@bool!0| (ite b 1 0) (ite false 1 0)) (|@bool!1| (ite true 1 0))))";
    let control = CheckControl::new(&CheckLimits::default());
    binding::admit(&refs, &parse(target), false, &control).unwrap();
    for changed in [
        target.replace("@bool!1", "@bool!0"),
        target.replace("(ite b 1 0) (ite false 1 0)", "(ite false 1 0) (ite b 1 0)"),
    ] {
        assert!(binding::admit(&refs, &parse(&changed), false, &control).is_err());
    }
}

#[test]
fn model_projection_restricts_boolean_domains_and_preserves_defaults() {
    let source = parse("(declare-fun f (Bool) Int)");
    let original = term::ReadCache::with_boolean_arguments(false)
        .read(&[source])
        .unwrap();
    let names = HashMap::from([("f".into(), "@bool!0".into())]);
    let table = Table {
        rows: vec![
            (vec![Value::Number(0.into())], Value::Number(2.into())),
            (vec![Value::Number(1.into())], Value::Number(3.into())),
            (vec![Value::Number(2.into())], Value::Number(4.into())),
        ],
        default: Some(Value::Number(5.into())),
    };
    let mut model = Model::default();
    model.functions.insert("@bool!0".into(), table);
    let control = CheckControl::new(&CheckLimits::default());
    let projected = decode(&original, &names, model, &control).unwrap();
    assert_eq!(
        projected.functions["f"].rows,
        vec![
            (vec![Value::Bool(false)], Value::Number(2.into())),
            (vec![Value::Bool(true)], Value::Number(3.into()))
        ]
    );
    assert_eq!(
        projected.functions["f"].default,
        Some(Value::Number(5.into()))
    );
    let mut bad = Model::default();
    bad.functions.insert(
        "@bool!0".into(),
        Table {
            rows: vec![(vec![Value::Bool(false)], Value::Number(2.into()))],
            default: None,
        },
    );
    assert!(decode(&original, &names, bad, &control).is_err());
}

#[test]
fn independent_binding_honors_work_limits_and_lexical_scopes() {
    let source = parse("(declare-fun f (Bool) Int)(assert (= (let ((ite true)) (f ite)) 0))");
    let refs = source.iter().collect::<Vec<_>>();
    let target = parse("(declare-fun |@bool!0| (Int) Int)(assert (= (let ((ite true)) (|@bool!0| (ite ite 1 0))) 0))");
    let control = CheckControl::new(&CheckLimits::default());
    assert!(binding::admit(&refs, &target, false, &control).is_err());
    let mut work = Work {
        control: &control,
        remaining: 0,
    };
    assert!(work.visit(0).is_err());
    let mut work = Work::new(&control);
    assert!(work.visit(MAX_DEPTH + 1).is_err());
}

#[test]
fn model_projection_observes_cancellation() {
    let source = parse("(declare-fun f (Bool) Int)");
    let original = term::ReadCache::with_boolean_arguments(false)
        .read(&[source])
        .unwrap();
    let token = crate::query::CancellationToken::new();
    let control = CheckControl::new(&CheckLimits {
        cancellation: Some(token.clone()),
        ..CheckLimits::default()
    });
    token.cancel();
    assert!(decode(&original, &HashMap::new(), Model::default(), &control).is_err());
}

#[cfg(feature = "certify")]
#[test]
fn boolean_argument_named_cores_replay_original_subsets() {
    for (logic, numeric) in [
        ("QF_UFLIA", "Int"),
        ("QF_UFIDL", "Int"),
        ("QF_UFLRA", "Real"),
    ] {
        let mut driver = crate::script_route::ufla::Driver::with_cores(logic).unwrap();
        let control = Rc::new(CheckControl::new(&CheckLimits::default()));
        let mut reader = FormReader::new("boolean-core");
        reader.feed(format!("(declare-fun f (Bool) {numeric})(assert (! (= (f true) 0) :named zero))(assert (! (= (f true) 1) :named one))(assert (! (= (f false) 2) :named extra))").as_bytes()).unwrap();
        reader.finish();
        while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
            driver.command(form, &control).unwrap();
        }
        assert_eq!(
            driver.check(control).unwrap(),
            Decision::Unsat,
            "{logic}: {:?}",
            driver.reason()
        );
        let core = driver.release_core(&CheckLimits::default(), None).unwrap();
        assert!(
            core.contains(&"zero".to_owned()) && core.contains(&"one".to_owned()),
            "{logic}: {core:?}"
        );
        assert!(!core.contains(&"extra".to_owned()), "{logic}: {core:?}");
    }
}

fn replace_original_root(script: &mut Script) {
    if needed(script) {
        script.roots[0] = script.arena.intern(term::Node::Bool(false), Sort::Bool);
    }
}

fn replace_encoded_root(script: &mut Script) {
    if !needed(script) {
        script.roots[0] = script.arena.intern(term::Node::Bool(false), Sort::Bool);
    }
}

struct RestoreBinding;

impl Drop for RestoreBinding {
    fn drop(&mut self) {
        super::super::binding::tamper::set(None);
    }
}

#[test]
fn original_and_encoded_graphs_require_independent_source_binding() {
    for (logic, numeric) in [
        ("QF_UFLIA", "Int"),
        ("QF_UFIDL", "Int"),
        ("QF_UFLRA", "Real"),
        ("ALIA", "Int"),
        ("ANIA", "Int"),
    ] {
        for (alteration, prefix) in [
            (replace_original_root as fn(&mut Script), "source binding:"),
            (replace_encoded_root, "encoded source binding:"),
        ] {
            let source = format!(
                "(declare-fun p () Bool)(declare-fun f (Bool) {numeric})(assert (= (f p) 0))"
            );
            let (decision, mut driver) = decide(logic, &source);
            assert_eq!(decision, Decision::Sat, "{logic}: {:?}", driver.reason());
            let _restore = RestoreBinding;
            super::super::binding::tamper::set(Some(alteration));
            assert_eq!(
                driver
                    .check(Rc::new(CheckControl::new(&CheckLimits::default())))
                    .unwrap(),
                Decision::Unknown,
                "{logic}"
            );
            assert!(
                driver.reason().unwrap().starts_with(prefix),
                "{logic}: {:?}",
                driver.reason()
            );
            assert_eq!(driver.unsat_level(), None);
        }
    }
}

#[cfg(feature = "certify")]
#[test]
fn core_replays_bind_original_and_encoded_graphs() {
    for (logic, numeric) in [
        ("QF_UFLIA", "Int"),
        ("QF_UFIDL", "Int"),
        ("QF_UFLRA", "Real"),
    ] {
        for alteration in [
            replace_original_root as fn(&mut Script),
            replace_encoded_root,
        ] {
            let source = format!("(declare-fun f (Bool) {numeric})(assert (! (= (f true) 0) :named zero))(assert (! (= (f true) 1) :named one))");
            let (decision, mut driver) = decide(logic, &source);
            assert_eq!(decision, Decision::Unsat, "{logic}: {:?}", driver.reason());
            driver.cores = true;
            let _restore = RestoreBinding;
            super::super::binding::tamper::set(Some(alteration));
            assert!(
                driver.release_core(&CheckLimits::default(), None).is_err(),
                "{logic}"
            );
        }
    }
}
