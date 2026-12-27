use super::*;
use crate::query::CheckLimits;
use crate::script_route::ScriptDriver;
use std::time::Duration;

#[test]
fn unadmitted_nonlinear_candidates_never_publish_refutations_or_malformed_input() {
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    let admitted_text = "(declare-fun v0 () Int)\n(declare-fun a5 () Int)\n\
        (assert (>= v0 0))\n(assert (<= v0 1))\n(assert (>= a5 0))\n(assert (<= a5 1))\n\
        (assert (> (* a5 v0) 1))";
    for real in [false, true] {
        for source in ["(assert false)", "(", admitted_text] {
            assert!(
                matches!(
                    nonlinear_candidate(source, real, &control, None),
                    Err(Outcome::Unknown(_))
                ),
                "an unadmitted fallback must not publish: {source}"
            );
        }
    }
}

#[test]
fn admitted_lane_refutation_the_interval_refuter_declines_stays_unknown() {
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    // The linear integer lane proves this divisibility contradiction, while none of
    // the interval checker's supported moduli (at most sixteen) can refute it.
    let text = "(declare-fun x () Int)(declare-fun y () Int)\
        (assert (= (+ (* 17 x) (* 17 y)) 1))";
    let mut lane = ArithmeticScript::new("QF_NIA").expect("an arithmetic logic");
    let mut reader = FormReader::new("abstraction");
    reader.feed(text.as_bytes()).unwrap();
    reader.finish();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        lane.command(form);
    }
    let (answer, _) = lane.check_model(control.clone());
    assert!(matches!(answer, ScriptAnswer::Unsat), "{answer:?}");
    assert!(checked_interval_refutation(text, "QF_NIA", &control).is_err());
    assert!(matches!(
        nonlinear_candidate(
            text,
            false,
            &control,
            Some(AdmittedRound {
                text: text.to_owned()
            }),
        ),
        Err(Outcome::Unknown(_))
    ));
}

#[test]
fn refused_preparation_clears_a_prior_round_admission() {
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    let mut admitted = Some(AdmittedRound {
        text: "(assert false)".into(),
    });
    let result = decide_prepared(
        &mut script("(assert true)", false),
        "(",
        false,
        None,
        &control,
        PreparedSearch {
            limits: None,
            preparation: None,
            admitted: &mut admitted,
        },
    );
    assert!(matches!(result, Err(Outcome::Unknown(_))));
    assert!(admitted.is_none());
}

pub(super) fn script(source: &str, real: bool) -> Script {
    let mut reader = FormReader::new("test");
    reader.feed(source.as_bytes()).unwrap();
    reader.finish();
    let mut forms = Vec::new();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        forms.push(form.to_sexpr());
    }
    super::super::term::read(&forms.iter().collect::<Vec<_>>(), real).unwrap()
}

fn relaxed(source: &str) -> Option<Valued> {
    let mut script = script(source, false);
    let roots = script.roots.clone();
    let abstraction = Abstraction::new(&script, &roots);
    abstraction.relaxed(
        &mut script,
        &roots,
        &Rc::new(CheckControl::new(&CheckLimits::default())),
        &mut Probe::Unanswered,
    )
}

#[test]
fn a_real_relaxation_provides_an_integer_candidate() {
    let candidate = relaxed(
        "(declare-fun x () Int)(declare-fun p () Bool)(declare-fun f (Int) Int)\
         (assert p)(assert (= x 2))(assert (= (f x) (+ x 3)))",
    )
    .expect("an integer candidate");
    assert_eq!(candidate.constants["x"], Value::Number(Rational::from(2)));
    assert_eq!(candidate.constants["p"], Value::Bool(true));
}

#[test]
fn predicate_seeds_have_checked_clauses_and_preserve_their_premises() {
    let source = "(declare-const x Int)(declare-const y Int)\
        (declare-fun p (Int) Bool)(assert (p x))(assert (not (p y)))";
    let mut script = script(source, false);
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    let mut state = RoundState::new(false);
    state.seed_predicates(&mut script, &control).unwrap();
    assert_eq!(state.records.len(), 1);
    assert_eq!(state.recorded.len(), 2);
    let records = state.records.clone();
    let clauses = state.recorded.clone();
    let nodes = script.arena.len();
    state.seed_predicates(&mut script, &control).unwrap();
    assert_eq!(state.records, records);
    assert_eq!(state.recorded, clauses);
    assert_eq!(script.arena.len(), nodes);
    let mut terms = Terms {
        arena: &mut script.arena,
        functions: &script.functions,
    };
    kernel::admit(&mut terms, &state.records, &state.recorded).unwrap();
    assert!(matches!(
        solve_with_state(
            &mut script,
            false,
            false,
            UnsatEvidenceLevel::Lemma,
            &control,
            &mut state,
            None,
        ),
        Outcome::Sat(_)
    ));
}

#[test]
fn eager_predicate_pairs_fit_a_linear_work_slice() {
    let applications = 24;
    let mut source = "(declare-fun p (Int) Bool)".to_owned();
    for index in 0..applications {
        source.push_str(&format!(
            "(declare-const x{index} Int)(assert (p x{index}))"
        ));
    }
    let mut script = script(&source, false);
    let nodes = script.arena.len();
    assert!(applications * (applications - 1) / 2 > nodes);
    let parent = CheckControl::new(&CheckLimits::default());
    let bounded = parent.within_work(nodes * 2);
    let mut state = RoundState::new(false);
    state.seed_predicates(&mut script, &bounded).unwrap();
    assert_eq!(state.records.len(), nodes);
    let mut terms = Terms {
        arena: &mut script.arena,
        functions: &script.functions,
    };
    kernel::admit(&mut terms, &state.records, &state.recorded).unwrap();
    assert_eq!(parent.poll(), Ok(()));
}

#[test]
fn predicate_refutation_records_survive_growth_without_poisoning_pop_or_rebinding() {
    fn judge(source: &str, script: &Script, model: &Model) {
        let mut reader = FormReader::new("predicate-reuse");
        reader.feed(source.as_bytes()).unwrap();
        reader.finish();
        let mut commands = Vec::new();
        while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
            commands.push(form.to_sexpr());
        }
        let printed = super::super::model::print(script, model).unwrap();
        super::super::judge::judge(&commands.iter().collect::<Vec<_>>(), &printed).unwrap();
    }
    let declarations = "(declare-const x Int)(declare-const y Int)(declare-fun p (Int) Bool)";
    let predicates = "(assert (p x))(assert (not (p y)))";
    let refuted = format!("{declarations}{predicates}(assert (= x y))");
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    let mut reuse = Reuse::new();
    for source in [
        refuted.clone(),
        format!("{refuted}(declare-const z Int)(assert (= z 4))"),
    ] {
        let mut current = script(&source, false);
        assert!(matches!(
            solve_reusing(
                &mut current,
                false,
                false,
                UnsatEvidenceLevel::Lemma,
                &control,
                &mut reuse,
            ),
            Outcome::Unsat(level) if level.satisfies(UnsatEvidenceLevel::Lemma)
        ));
        reuse.commit(current);
        let mut retained = script(&source, false);
        let seed = reuse.seed(&mut retained, &control).unwrap().unwrap();
        assert_eq!(seed.records.len(), 1);
        assert!(matches!(seed.records[0], LemmaRecord::Congruence { .. }));
        let mut terms = Terms {
            arena: &mut retained.arena,
            functions: &retained.functions,
        };
        kernel::admit(&mut terms, &seed.records, &seed.recorded).unwrap();
    }
    let popped_source = format!("{declarations}{predicates}");
    let mut popped = script(&popped_source, false);
    let Outcome::Sat(model) = solve_reusing(
        &mut popped,
        false,
        false,
        UnsatEvidenceLevel::Lemma,
        &control,
        &mut reuse,
    ) else {
        panic!("popping the argument equality must restore satisfiability")
    };
    assert_ne!(model.constants["x"], model.constants["y"]);
    judge(&popped_source, &popped, &model);
    reuse.commit(popped);
    let rebound_source = "(declare-const x Int)(declare-const y Int)(declare-fun p (Int) Int)\
        (assert (= x y))(assert (= (p x) 3))";
    let mut rebound = script(rebound_source, false);
    let nodes = rebound.arena.len();
    assert!(reuse.seed(&mut rebound, &control).unwrap().is_none());
    assert_eq!(rebound.arena.len(), nodes);
    let Outcome::Sat(model) = solve_reusing(
        &mut rebound,
        false,
        false,
        UnsatEvidenceLevel::Lemma,
        &control,
        &mut reuse,
    ) else {
        panic!("rebinding the predicate as a numeric function must yield a model")
    };
    judge(rebound_source, &rebound, &model);
}

#[test]
fn numeric_only_functions_keep_their_initial_work_slice() {
    let mut script = script(
        "(declare-fun f (Int) Int)(declare-const x Int)(assert (= (f x) 1))",
        false,
    );
    let parent = CheckControl::new(&CheckLimits::default());
    let bounded = parent.within_work(1);
    let mut state = RoundState::new(false);
    state.seed_predicates(&mut script, &bounded).unwrap();
    assert!(state.records.is_empty());
    assert_eq!(bounded.poll(), Ok(()));
    assert_eq!(parent.poll(), Ok(()));
}

#[test]
fn opposite_predicates_require_distinct_integer_arguments() {
    let source = "(declare-const x Int)(declare-const y Int)(declare-const z Int)\
        (declare-fun p (Int) Bool)\
        (assert (and (p x) (p z) (not (p y)) (<= x y)))";
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    let equal = format!("{source}(assert (<= y x))");
    assert!(matches!(
        solve(&mut script(&equal, false), false, false, UnsatEvidenceLevel::Lemma, &control),
        Outcome::Unsat(level) if level.satisfies(UnsatEvidenceLevel::Lemma)
    ));
    let (decision, driver) = super::super::tests::decide("QF_UFLIA", source);
    assert_eq!(
        decision,
        crate::script_route::Decision::Sat,
        "{:?}",
        driver.reason()
    );
}

#[test]
fn predicate_seed_refutations_reject_altered_clauses() {
    fn corrupt(_: &mut Script, _: &mut String, clauses: &mut [Id]) {
        if clauses.len() > 1 {
            clauses.swap(0, 1);
        }
    }
    let source = "(declare-const x Int)(declare-const y Int)\
        (declare-fun p (Int) Bool)(assert (= x y))\
        (assert (p x))(assert (not (p y)))";
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    assert!(matches!(
        solve(&mut script(source, false), false, false, UnsatEvidenceLevel::Lemma, &control),
        Outcome::Unsat(level) if level.satisfies(UnsatEvidenceLevel::Lemma)
    ));
    tamper::set(Some(corrupt));
    let outcome = solve(
        &mut script(source, false),
        false,
        false,
        UnsatEvidenceLevel::Lemma,
        &control,
    );
    tamper::set(None);
    assert!(matches!(outcome, Outcome::Unknown(_)));
}

#[test]
fn a_rounded_candidate_must_satisfy_every_asserted_root() {
    assert!(relaxed("(declare-fun x () Int)(assert (= (* 2 x) 1))").is_none());
    assert!(relaxed("(declare-fun x () Int)(assert (> x 0))(assert (< x 1))").is_none());
    assert!(relaxed("(declare-fun x () Int)(assert (> x 1))(assert (< x 0))").is_none());
}

#[test]
fn integer_rounding_is_nearest_with_halves_upward() {
    for (text, expected) in [
        ("(/ 1.0 2.0)", 1),
        ("(- (/ 1.0 2.0))", 0),
        ("(- (/ 3.0 2.0))", -1),
        ("(- (/ 7.0 4.0))", -2),
        ("(/ 7.0 4.0)", 2),
    ] {
        assert_eq!(
            candidate_value(text, &Sort::Int, true).unwrap(),
            Value::Number(Rational::from(expected)),
        );
    }
    assert_eq!(
        candidate_value("(/ 1.0 2.0)", &Sort::Real, true).unwrap(),
        Value::Number(Rational::from((1, 2))),
    );
    assert_eq!(
        candidate_value("(/ 1.0 2.0)", &Sort::Int, false).unwrap(),
        Value::Number(Rational::from((1, 2))),
    );
    assert_eq!(
        candidate_value("false", &Sort::Bool, true).unwrap(),
        Value::Bool(false),
    );
}

#[test]
fn integer_only_operators_keep_the_integer_lane() {
    for term in ["(div x 2)", "(mod x 2)", "(abs x)"] {
        let source = format!("(declare-fun x () Int)(assert (= x 4))(assert (= {term} {term}))");
        assert!(relaxed(&source).is_none(), "{term}");
        let (decision, driver) = super::super::tests::decide("QF_UFLIA", &source);
        assert_eq!(
            decision,
            crate::script_route::Decision::Sat,
            "{:?}",
            driver.reason()
        );
    }
}

#[test]
fn array_terms_keep_the_integer_lane() {
    let source = "(declare-fun a () (Array Int Int))(declare-fun x () Int)\
                  (assert (= (select a x) (+ x 1)))(assert (> x 2))";
    assert!(relaxed(source).is_none());
    let (decision, driver) = super::super::tests::decide("QF_ALIA", source);
    assert_eq!(
        decision,
        crate::script_route::Decision::Sat,
        "{:?}",
        driver.reason()
    );
}

#[test]
fn a_relaxation_without_a_candidate_is_not_tried_again() {
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    let mut refused = script("(declare-fun x () Int)(assert (= (* 3 x) 1))", false);
    let mut satisfiable = script("(declare-fun x () Int)(assert (= x 2))", false);
    let refused_roots = refused.roots.clone();
    let satisfiable_roots = satisfiable.roots.clone();
    let refused_abstraction = Abstraction::new(&refused, &refused_roots);
    let satisfiable_abstraction = Abstraction::new(&satisfiable, &satisfiable_roots);
    let mut relaxation = Relaxation {
        live: true,
        probe: Probe::Unanswered,
    };
    assert!(relaxation
        .candidate(
            &satisfiable_abstraction,
            &mut satisfiable,
            &satisfiable_roots,
            &control
        )
        .is_some());
    assert!(relaxation
        .candidate(&refused_abstraction, &mut refused, &refused_roots, &control)
        .is_none());
    assert!(relaxation
        .candidate(
            &satisfiable_abstraction,
            &mut satisfiable,
            &satisfiable_roots,
            &control
        )
        .is_none());
}

#[test]
fn relaxation_prints_shared_terms_and_witnesses_as_real() {
    let mut script = script(
        "(declare-fun x () Int)(declare-fun f (Int) Int)\
         (assert (= (+ x 1) (f x)))(assert (> (+ x 1) 0))",
        false,
    );
    let witness = script.arena.intern(Node::Fresh(0), Sort::Int);
    let zero = script
        .arena
        .intern(Node::Number(Rational::new()), Sort::Int);
    let root = script.arena.bool_app("=", vec![witness, zero]);
    script.roots.push(root);
    let abstraction = Abstraction::new(&script, &script.roots);
    let text = abstraction.print(&script, &script.roots, true).unwrap();
    let model = decide(
        &mut script,
        &text,
        true,
        None,
        &Rc::new(CheckControl::new(&CheckLimits::default())),
    )
    .unwrap_or_else(|_| panic!("real abstraction refused: {text}"));
    let values = abstraction.values(&script, &model, true).unwrap();
    assert_eq!(
        values.nodes[witness as usize],
        Some(Value::Number(Rational::new()))
    );
    let roots = script.roots.clone();
    assert!(abstraction
        .relaxed(
            &mut script,
            &roots,
            &Rc::new(CheckControl::new(&CheckLimits::default())),
            &mut Probe::Unanswered,
        )
        .is_some());
}

#[test]
fn a_real_script_keeps_its_fractional_model() {
    let (decision, driver) = super::super::tests::decide(
        "QF_UFLRA",
        "(declare-fun x () Real)(declare-fun f (Real) Real)\
         (assert (= (* 2.0 x) 1.0))(assert (= (f x) x))",
    );
    assert_eq!(
        decision,
        crate::script_route::Decision::Sat,
        "{:?}",
        driver.reason()
    );
    let model = driver
        .model(&CheckControl::new(&CheckLimits::default()))
        .unwrap();
    assert!(model.contains("(/ 1.0 2.0)"), "{model}");
}

#[test]
fn a_strict_integer_inequality_has_a_candidate() {
    let (decision, driver) = super::super::tests::decide(
        "QF_UFLIA",
        "(declare-fun x () Int)(declare-fun y () Int)\
         (assert (> x y))(assert (= y 0))",
    );
    assert_eq!(
        decision,
        crate::script_route::Decision::Sat,
        "{:?}",
        driver.reason()
    );
    let model = driver
        .model(&CheckControl::new(&CheckLimits::default()))
        .unwrap();
    assert!(model.contains("() Int 1)"), "{model}");
}

#[test]
fn distinct_integer_results_keep_their_offsets_in_a_repaired_candidate() {
    let candidate = relaxed(
        "(declare-fun x () Int)(declare-fun y () Int)(declare-fun z () Int)\
         (assert (not (= x y)))(assert (not (= x 0)))(assert (not (= y 0)))\
         (assert (= z (- x 3)))(assert (not (= z (- y 3))))",
    )
    .expect("a candidate with separate integer values");
    let integer = |name: &str| {
        let Value::Number(n) = &candidate.constants[name] else {
            panic!("integer constant")
        };
        assert_eq!(n.denom(), &1);
        n.clone()
    };
    assert_ne!(integer("x"), integer("y"));
    assert_ne!(integer("x"), 0);
    assert_ne!(integer("y"), 0);
    assert_eq!(integer("z"), integer("x") - 3);
}

#[test]
fn coupled_equalities_are_repaired_before_native_search() {
    let candidate = relaxed(
        "(declare-fun x () Int)(declare-fun y () Int)(declare-fun z () Int)\
         (assert (= x (+ (- 18) (* 4 y) (* 4 z))))\
         (assert (or (= x 0) (= x 1) (= x 2)))",
    )
    .expect("a repaired integer candidate");
    assert_eq!(candidate.constants["x"], Value::Number(Rational::from(2)));
    for value in candidate.constants.values() {
        let Value::Number(value) = value else {
            panic!("integer constant")
        };
        assert_eq!(*value.denom(), 1);
    }
}

#[test]
fn repair_fixes_only_independent_integer_scalars_once() {
    let mut script = script(
        "(declare-fun x () Int)(declare-fun p () Bool)(declare-fun f (Int) Int)\
         (assert (= (* 2 x) 1))(assert (= (* 2 (f x)) 1))(assert p)",
        false,
    );
    let witness = script.arena.intern(Node::Fresh(0), Sort::Int);
    let two = script
        .arena
        .intern(Node::Number(Rational::from(2)), Sort::Int);
    let one = script
        .arena
        .intern(Node::Number(Rational::from(1)), Sort::Int);
    let doubled = script.arena.app("*", vec![two, witness], Sort::Int);
    let root = script.arena.equal(doubled, one);
    script.roots.push(root);
    let abstraction = Abstraction::new(&script, &script.roots);
    let text = abstraction.print(&script, &script.roots, true).unwrap();
    let model = decide(
        &mut script,
        &text,
        true,
        None,
        &Rc::new(CheckControl::new(&CheckLimits::default())),
    )
    .unwrap_or_else(|_| panic!("real model"));
    let rounded = abstraction.values(&script, &model, true).unwrap();
    let one = Some(Value::Number(Rational::from(1)));
    assert_eq!(
        rounded.nodes[constant_id(&script, "x").unwrap() as usize],
        one
    );
    assert_eq!(rounded.nodes[witness as usize], one);
    assert_eq!(
        rounded.nodes[*abstraction.symbols.keys().next().unwrap() as usize],
        one
    );
    let mut fixed = HashSet::new();
    let mut kinds = HashSet::new();
    while let Some((id, _, value)) = abstraction.fractional(&script, &model, &fixed) {
        assert!(fixed.insert(id), "a scalar was fixed twice");
        assert_eq!(value, Rational::from((1, 2)));
        let kind = match script.arena.node(id) {
            Node::Var(_) => "constant",
            Node::Fresh(_) => "witness",
            Node::App(_, _) if abstraction.symbols.contains_key(&id) => "application",
            other => panic!("dependent scalar: {other:?}"),
        };
        kinds.insert(kind);
    }
    assert_eq!(kinds, HashSet::from(["constant", "witness", "application"]));
    assert_eq!(fixed.len(), 3);
}

#[test]
fn a_refuted_nearest_fix_is_retried_at_the_other_neighbour() {
    let candidate =
        relaxed("(declare-fun x () Int)(assert (>= (* 3 x) 1))").expect("a retried candidate");
    assert_eq!(candidate.constants["x"], Value::Number(Rational::from(1)));
}

/// One round of a live relaxation in `probe` state, on a check whose clock stands at `elapsed`.
fn probed(source: &str, probe: Probe, elapsed: Duration) -> (Option<Valued>, Relaxation) {
    let mut script = script(source, false);
    let roots = script.roots.clone();
    let abstraction = Abstraction::new(&script, &roots);
    let control = CheckControl::with_test_clock(&CheckLimits::default(), move || elapsed);
    let mut relaxation = Relaxation { live: true, probe };
    let candidate = relaxation.candidate(&abstraction, &mut script, &roots, &Rc::new(control));
    (candidate, relaxation)
}

const SCALED: &str = "(declare-fun x () Int)(assert (>= (* 3 x) 1))";
const SEVEN: &str = "(declare-fun x () Int)(assert (or (= x 7) (= (* 3 x) 1)))";

#[test]
fn an_integer_answer_within_the_work_slice_takes_the_round() {
    let (candidate, relaxation) = probed(SCALED, Probe::Untried, Duration::from_secs(1000));
    assert!(candidate.is_some());
    assert_eq!(relaxation.probe, Probe::Answered);
    assert!(relaxation.live);
}

#[test]
fn a_zero_elapsed_clock_keeps_the_same_integer_answer() {
    let (candidate, relaxation) = probed(SCALED, Probe::Untried, Duration::ZERO);
    let candidate = candidate.expect("a retried candidate");
    assert_eq!(candidate.constants["x"], Value::Number(Rational::from(1)));
    assert_eq!(relaxation.probe, Probe::Answered);
    assert!(relaxation.live);
}

#[test]
fn an_answered_probe_sends_later_rounds_to_the_integer_lane() {
    let (candidate, relaxation) = probed(SEVEN, Probe::Answered, Duration::from_secs(1000));
    let candidate = candidate.expect("an integer candidate");
    assert_eq!(candidate.constants["x"], Value::Number(Rational::from(7)));
    assert_eq!(relaxation.probe, Probe::Answered);
}

#[test]
fn a_zero_elapsed_clock_keeps_an_answered_integer_probe() {
    let (candidate, relaxation) = probed(SCALED, Probe::Answered, Duration::ZERO);
    let candidate = candidate.expect("a retried candidate");
    assert_eq!(candidate.constants["x"], Value::Number(Rational::from(1)));
    assert_eq!(relaxation.probe, Probe::Answered);
    assert!(relaxation.live);
}

#[test]
fn a_refuted_nearest_fix_leaves_the_native_abstraction_unchanged() {
    let source = "(declare-fun x () Int)(assert (or (= x 7) (= (* 3 x) 1)))";
    assert!(relaxed(source).is_none());
    let (decision, driver) = super::super::tests::decide("QF_UFLIA", source);
    assert_eq!(
        decision,
        crate::script_route::Decision::Sat,
        "{:?}",
        driver.reason()
    );
    let model = driver
        .model(&CheckControl::new(&CheckLimits::default()))
        .unwrap();
    assert!(model.contains("() Int 7)"), "{model}");
}

#[test]
fn a_refuting_probe_hands_the_same_round_to_admission() {
    thread_local! {
        static ADMITTED: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    }
    fn count_only(_: &mut Script, _: &mut String, _: &mut [Id]) {
        ADMITTED.with(|count| count.set(count.get() + 1));
    }
    let source = "(declare-fun x () Int)(declare-fun f (Int) Int)\
                  (assert (>= (* 3 x) 1))(assert (<= (* 3 x) 2))(assert (= (f x) x))";
    for probe in [Probe::Untried, Probe::Answered] {
        ADMITTED.with(|count| count.set(0));
        let mut script = script(source, false);
        let roots = script.roots.clone();
        let abstraction = Abstraction::new(&script, &roots);
        let control = Rc::new(CheckControl::with_test_clock(
            &CheckLimits::default(),
            || Duration::from_secs(1000),
        ));
        let mut relaxation = Relaxation { live: true, probe };
        tamper::set(Some(count_only));
        let candidate = relaxation.candidate(&abstraction, &mut script, &roots, &control);
        tamper::set(None);
        assert!(candidate.is_none());
        assert!(!relaxation.live);
        assert_eq!(relaxation.probe, Probe::Answered);
        assert_eq!(ADMITTED.with(std::cell::Cell::get), 0);
        assert_eq!(script.roots, roots);
        let text = abstraction.print(&script, &roots, false).unwrap();
        tamper::set(Some(count_only));
        let answer = decide(
            &mut script,
            &text,
            false,
            Some(Refinement {
                records: &[],
                lemmas: &[],
                required: UnsatEvidenceLevel::Lemma,
            }),
            &control,
        );
        tamper::set(None);
        assert!(matches!(
            answer,
            Err(Outcome::Unsat(UnsatEvidenceLevel::Lemma))
        ));
        assert_eq!(ADMITTED.with(std::cell::Cell::get), 1);
    }
    let (decision, driver) = super::super::tests::decide("QF_UFLIA", source);
    assert_eq!(decision, crate::script_route::Decision::Unsat);
    assert_eq!(driver.unsat_level(), Some(UnsatEvidenceLevel::Lemma));
}
