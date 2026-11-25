use super::*;
use crate::command::{execute, CommandOutcomeKind, CommandRequest};
use crate::engine::unsat_core::selfcheck::SelfCheckReason;
use crate::reader::SExpr;

const CONTRADICTION: &str = "(set-logic QF_UF)(declare-fun p () Bool)(declare-fun q () Bool)\
    (assert (! p :named a))(assert (! (not p) :named b))(assert (! q :named c))";

fn forms(source: &str) -> Vec<SExpr> {
    let mut reader = SExprReader::new("named-core-tests.smt2");
    reader.feed(source.as_bytes()).unwrap();
    reader.finish();
    let mut forms = Vec::new();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        forms.push(form);
    }
    forms
}

/// Runs `source` with named cores on and returns the session and its last check's query.
fn checked(source: &str) -> (Session, QuerySnapshot) {
    let mut session = Session::new();
    session.set_produce_unsat_cores(true).unwrap();
    let mut query = None;
    for form in forms(&format!(
        "{}(check-sat)",
        source.trim_end_matches("(check-sat)")
    )) {
        match execute(&mut session, form, CheckLimits::default())
            .unwrap()
            .kind
        {
            CommandOutcomeKind::Request(CommandRequest::Check(prepared)) => {
                query = prepared.snapshot().cloned();
                session.check_prepared(prepared).unwrap();
            }
            CommandOutcomeKind::Request(CommandRequest::SetLogic(logic)) => {
                session.set_logic(logic).unwrap();
            }
            _ => {}
        }
    }
    (session, query.unwrap())
}

fn core(source: &str) -> Result<Vec<String>, NamedCoreRefusal> {
    let source = source.trim_end_matches("(check-sat)");
    let (session, query) = checked(source);
    session.checked_named_core(&query, source, CheckLimits::default())
}

#[test]
fn quantified_bv_named_core_replays_derived_sorts_in_a_stable_order() {
    let source = "(set-logic BV)(declare-const low (_ BitVec 3))\
        (assert (! (= low #b000) :named zero))\
        (assert (! (forall ((x (_ BitVec 4)))\
            (= ((_ sign_extend 3) x) (concat low x))) :named all))";
    for _ in 0..16 {
        assert_eq!(core(source), Ok(vec!["zero".into(), "all".into()]));
    }
    let (session, query) = checked(source);
    assert_eq!(
        session.checked_named_core(
            &query,
            source,
            CheckLimits {
                timeout: Some(Duration::ZERO),
                ..CheckLimits::default()
            }
        ),
        Err(NamedCoreRefusal::Unverified)
    );
}

#[test]
fn quantified_named_core_uses_the_checked_full_list_without_replay_budget() {
    let source = "(set-logic UF)(declare-sort U 0)(declare-fun P (U) Bool)\
        (declare-fun a () U)(assert (! true :named spare))\
        (assert (! (forall ((x U)) (P x)) :named all))(assert (not (P a)))";
    let (session, query) = checked(source);
    assert!(query.is_quantified());
    assert_eq!(
        session.current_result().unwrap().kind.status(),
        CheckStatus::Unsat
    );
    assert_eq!(
        session.checked_named_core(
            &query,
            source,
            CheckLimits {
                timeout: Some(Duration::ZERO),
                ..CheckLimits::default()
            }
        ),
        Ok(vec![String::from("spare"), String::from("all")])
    );
    for changed in [
        source.replace("(not (P a))", "(P a)"),
        source.replace(":named all", ":named other"),
        source.replace("(declare-fun P (U) Bool)", "(declare-fun Q (U) Bool)"),
        source.replace("(assert (not (P a)))", ""),
        format!("{source}(check-sat)"),
    ] {
        assert_eq!(
            session.checked_named_core(&query, &changed, CheckLimits::default()),
            Err(NamedCoreRefusal::SourceMismatch),
            "{changed}"
        );
    }
}

#[test]
fn quantified_named_core_removes_spare_using_the_checked_support_hint() {
    let source = "(set-logic UF)(declare-sort U 0)(declare-fun P (U) Bool)\
        (declare-fun a () U)(assert (! true :named spare))\
        (assert (! (forall ((x U)) (P x)) :named all))(assert (not (P a)))";
    let (session, query) = checked(source);
    let ResultKind::QuantifiedUnsat(result) = &session.current_result().unwrap().kind else {
        panic!("checked quantified refutation");
    };
    let ids: Vec<_> = query.assertions().iter().map(|a| a.id).collect();
    let hint = result.1.as_ref().expect("terminal support retained");
    assert!(!hint.contains(&ids[0]));
    assert!(hint.contains(&ids[1]));
    assert!(hint.contains(&ids[2]));
    assert_eq!(
        session.checked_named_core(&query, source, CheckLimits::default()),
        Ok(vec![String::from("all")])
    );
    assert_eq!(
        session.quantified_core_from(
            &query,
            source,
            vec![ids[0], ids[1]],
            CheckLimits::default(),
            None
        ),
        vec![ids[1]]
    );
}

#[test]
fn quantified_named_core_keeps_premises_needed_by_instances_and_rejects_a_bad_hint() {
    let source = "(set-logic UF)(declare-sort U 0)(declare-fun P (U) Bool)\
        (declare-fun f (U) U)(declare-fun g (U) U)\
        (assert (! true :named spare))\
        (assert (! (forall ((x U)) (P (f x))) :named positive))\
        (assert (! (forall ((x U)) (not (P (g x)))) :named negative))\
        (assert (! (forall ((x U)) (= (f x) (g x))) :named bridge))";
    let (session, query) = checked(source);
    let named: Vec<_> = query.assertions().iter().map(|a| a.id).collect();
    let required = named[1..].to_vec();
    assert_eq!(
        session.checked_unsat_core(&query, source, CheckLimits::default()),
        Ok(required.clone())
    );
    assert_eq!(
        session.quantified_core_from(
            &query,
            source,
            named.clone(),
            CheckLimits::default(),
            Some(&named[1..3])
        ),
        required
    );
    for omitted in 1..4 {
        let trial: Vec<_> = named
            .iter()
            .copied()
            .filter(|id| *id != named[omitted])
            .collect();
        assert_ne!(
            resolve_subset(
                source,
                &query,
                &trial,
                &CheckControl::new(&CheckLimits {
                    timeout: Some(Duration::from_millis(50)),
                    ..CheckLimits::default()
                }),
                &mut EngineStats::default()
            ),
            IsolatedAnswer::Unsat
        );
    }
}

#[test]
fn quantified_named_core_can_remove_all_names_and_can_leave_a_ground_core() {
    for (source, expected) in [
        (
            "(set-logic UF)(declare-sort U 0)(declare-fun P (U) Bool)(declare-fun a () U)\
          (assert (! true :named spare))(assert (forall ((x U)) (P x)))(assert (not (P a)))",
            vec![],
        ),
        (
            "(set-logic UF)(declare-sort U 0)(declare-fun P (U) Bool)(declare-const p Bool)\
          (assert (! (forall ((x U)) (P x)) :named spare))\
          (assert (! p :named positive))(assert (! (not p) :named negative))",
            vec![String::from("positive"), String::from("negative")],
        ),
    ] {
        assert_eq!(core(source), Ok(expected));
    }
}

#[test]
fn quantified_named_core_retains_the_full_list_when_cancelled() {
    let source = "(set-logic UF)(declare-sort U 0)(declare-fun P (U) Bool)(declare-fun a () U)\
        (assert (! true :named spare))(assert (! (forall ((x U)) (P x)) :named all))\
        (assert (not (P a)))";
    let (session, query) = checked(source);
    let cancellation = crate::query::CancellationToken::new();
    cancellation.cancel();
    assert_eq!(
        session.checked_named_core(
            &query,
            source,
            CheckLimits {
                cancellation: Some(cancellation),
                ..CheckLimits::default()
            }
        ),
        Ok(vec![String::from("spare"), String::from("all")])
    );
}

fn ids(source: &str) -> Vec<AssertionId> {
    checked(source)
        .1
        .assertions()
        .iter()
        .map(|assertion| assertion.id)
        .collect()
}

fn shrink_answer(
    status: ShrinkStatus,
    first: &[AssertionId],
    core: &[AssertionId],
) -> ShrinkAnswer {
    ShrinkAnswer {
        status,
        first: first.to_vec(),
        core: core.to_vec(),
        probes_unsat: 0,
        probes_sat: 0,
        probes_undecided: 0,
        anchor_work: 0,
        work: 0,
        multiple: SHRINK_WORK_MULTIPLE,
    }
}

#[test]
fn checked_named_core_releases_the_refuted_core_in_source_order() {
    assert_eq!(
        core(CONTRADICTION),
        Ok(vec!["a".to_owned(), "b".to_owned()])
    );
    let reversed = "(set-logic QF_UF)(declare-fun p () Bool)\
        (assert (! true :named first))(assert (! (not p) :named second))(assert (! p :named third))\
        (check-sat)";
    assert_eq!(
        core(reversed),
        Ok(vec!["second".to_owned(), "third".to_owned()])
    );
}

#[test]
fn checked_unsat_core_returns_original_ids_in_source_order() {
    let (session, query) = checked(CONTRADICTION);
    let [a, b, _] = query
        .assertions()
        .iter()
        .map(|assertion| assertion.id)
        .collect::<Vec<_>>()
        .try_into()
        .unwrap();
    assert_eq!(
        session.checked_unsat_core(&query, CONTRADICTION, CheckLimits::default()),
        Ok(vec![a, b])
    );
    // A query checked after a pop: ids of the live assertions only, in their source order.
    let popped =
        "(set-logic QF_UF)(declare-fun p () Bool)(push 1)(assert (! p :named gone))(pop 1)\
        (assert (! (not p) :named kept))(assert (! true :named spare))(assert (! p :named last))\
        (check-sat)";
    let live = "(set-logic QF_UF)(declare-fun p () Bool)(assert (! (not p) :named kept))\
        (assert (! true :named spare))(assert (! p :named last))";
    let (session, query) = checked(popped);
    let named = query.assertions();
    assert_eq!(named.len(), 3);
    assert_eq!(
        session.checked_unsat_core(&query, live, CheckLimits::default()),
        Ok(vec![named[0].id, named[2].id])
    );
    assert_eq!(
        session.checked_unsat_core(&query, popped, CheckLimits::default()),
        Err(NamedCoreRefusal::SourceMismatch)
    );
}

#[test]
fn checked_unsat_core_refuses_a_query_of_another_mutation_epoch() {
    let (session, query) = checked(CONTRADICTION);
    let moved = query
        .clone()
        .with_mutation_epoch(query.mutation_epoch() + 1);
    assert_eq!(moved.owner(), query.owner());
    assert_eq!(moved.generation(), query.generation());
    assert_eq!(
        session.checked_unsat_core(&moved, CONTRADICTION, CheckLimits::default()),
        Err(NamedCoreRefusal::QueryMismatch)
    );
    assert!(session
        .checked_unsat_core(&query, CONTRADICTION, CheckLimits::default())
        .is_ok());
}

#[test]
fn reset_assertions_keeps_the_core_option_and_reset_clears_it() {
    let mut session = Session::new();
    assert!(!session.produce_unsat_cores());
    session.set_produce_unsat_cores(true).unwrap();
    session.reset_assertions().unwrap();
    assert!(session.produce_unsat_cores());
    session.reset().unwrap();
    assert!(!session.produce_unsat_cores());
}

#[test]
fn checked_unsat_core_refuses_a_stopped_check() {
    let mut session = Session::new();
    session.set_produce_unsat_cores(true).unwrap();
    for form in forms(CONTRADICTION) {
        execute(&mut session, form, CheckLimits::default()).unwrap();
    }
    let query = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let cancellation = crate::query::CancellationToken::new();
    cancellation.cancel();
    let stopped = CheckLimits {
        timeout: None,
        cancellation: Some(cancellation),
    };
    assert!(matches!(
        session.check(&[], stopped),
        Ok(CheckStatus::Unknown(_))
    ));
    assert_eq!(
        session.checked_unsat_core(&query, CONTRADICTION, CheckLimits::default()),
        Err(NamedCoreRefusal::Access(NamedCoreAccessError::NotUnsat))
    );
}

#[test]
fn checked_named_core_requires_a_current_unsat_check() {
    let sat = "(set-logic QF_UF)(declare-fun p () Bool)(assert (! p :named a))(check-sat)";
    assert_eq!(
        core(sat),
        Err(NamedCoreRefusal::Access(NamedCoreAccessError::NotUnsat))
    );
    let (mut session, query) = checked(CONTRADICTION);
    session.set_produce_unsat_cores(false).unwrap();
    assert_eq!(
        session.checked_named_core(&query, CONTRADICTION, CheckLimits::default()),
        Err(NamedCoreRefusal::Access(NamedCoreAccessError::Disabled))
    );
}

#[test]
fn checked_named_core_refuses_a_query_from_another_check() {
    let (mut session, stale) = checked(CONTRADICTION);
    assert_eq!(
        session.check(&[], CheckLimits::default()),
        Ok(CheckStatus::Unsat)
    );
    assert_eq!(
        session.checked_named_core(&stale, CONTRADICTION, CheckLimits::default()),
        Err(NamedCoreRefusal::QueryMismatch)
    );
    // Two sessions that ran the same script share generations and epochs; only the owner differs.
    let (session, own) = checked(CONTRADICTION);
    let (_, foreign) = checked(CONTRADICTION);
    assert_eq!(foreign.generation(), own.generation());
    assert_eq!(foreign.mutation_epoch(), own.mutation_epoch());
    assert_eq!(
        session.checked_named_core(&foreign, CONTRADICTION, CheckLimits::default()),
        Err(NamedCoreRefusal::QueryMismatch)
    );
}

#[test]
fn checked_named_core_refuses_a_source_that_does_not_list_the_query() {
    let (session, query) = checked(CONTRADICTION);
    for source in [
        // A renamed, a missing, an extra, and an unnamed-for-named assertion.
        CONTRADICTION.replace(":named c", ":named d"),
        CONTRADICTION.replace("(assert (! q :named c))", ""),
        format!("{CONTRADICTION}(assert q)"),
        CONTRADICTION.replace("(assert (! q :named c))", "(assert q)"),
        // Unreadable input, and a malformed name annotation.
        format!("{CONTRADICTION}(check-sat"),
        CONTRADICTION.replace(":named c", ":named c d"),
    ] {
        assert_eq!(
            session.checked_named_core(&query, &source, CheckLimits::default()),
            Err(NamedCoreRefusal::SourceMismatch),
            "{source}"
        );
    }
    // Native callers supply names separately from their preserved textual terms.
    let mut session = Session::new();
    session.set_produce_unsat_cores(true).unwrap();
    execute(
        &mut session,
        forms("(declare-fun p () Bool)").pop().unwrap(),
        CheckLimits::default(),
    )
    .unwrap();
    for (term, name) in [
        ("(! p :named a)", "native-a"),
        ("(! (not p) :named b)", "b"),
    ] {
        let (original, _) =
            crate::elaboration::elaborate_assertion(&mut session, forms(term).pop().unwrap())
                .unwrap();
        session
            .assert_elaborated(original, Some(name.to_owned()))
            .unwrap();
    }
    let checked = execute(
        &mut session,
        forms("(check-sat)").pop().unwrap(),
        CheckLimits::default(),
    )
    .unwrap();
    let CommandOutcomeKind::Request(CommandRequest::Check(prepared)) = checked.kind else {
        panic!("check request required");
    };
    let query = prepared.snapshot().unwrap().clone();
    assert_eq!(
        session.check_prepared(prepared).unwrap(),
        CheckStatus::Unsat
    );
    let source = "(declare-fun p () Bool)(assert (! p :named a))\
        (assert (! (not p) :named b))";
    assert_eq!(
        session.checked_unsat_core(&query, source, CheckLimits::default()),
        Err(NamedCoreRefusal::SourceMismatch)
    );
}

#[test]
fn checked_unsat_core_refuses_an_empty_source_form() {
    let (session, query) = checked(CONTRADICTION);
    assert_eq!(
        session.checked_unsat_core(
            &query,
            &format!("(){CONTRADICTION}"),
            CheckLimits::default()
        ),
        Err(NamedCoreRefusal::SourceMismatch)
    );
}

#[test]
fn checked_unsat_core_refuses_a_non_symbol_source_head() {
    let (session, query) = checked(CONTRADICTION);
    for malformed in ["(())", "((assert) false)", "(1)", "\"assert\""] {
        assert_eq!(
            session.checked_unsat_core(
                &query,
                &format!("{malformed}{CONTRADICTION}"),
                CheckLimits::default()
            ),
            Err(NamedCoreRefusal::SourceMismatch),
            "{malformed}"
        );
    }
}

#[test]
fn checked_unsat_core_refuses_same_names_with_a_different_body() {
    let (session, query) = checked(CONTRADICTION);
    let changed = CONTRADICTION.replace("(! q :named c)", "(! false :named c)");
    assert_eq!(
        session.checked_unsat_core(&query, &changed, CheckLimits::default()),
        Err(NamedCoreRefusal::SourceMismatch)
    );
}

#[test]
fn checked_unsat_core_refuses_a_source_body_with_an_extra_argument() {
    let original = "(set-logic QF_UF)\
        (declare-const p Bool)(declare-const q Bool)(declare-const r Bool)\
        (assert (! (or p q) :named disjunction))\
        (assert (! (not p) :named not-p))(assert (! (not q) :named not-q))\
        (assert (not r))";
    let changed = original.replace("(or p q)", "(or p q r)");
    // Both scripts elaborate and remain unsat, so a later solve cannot mask a bad comparison.
    assert!(core(original).is_ok());
    assert!(core(&changed).is_ok());
    let (session, query) = checked(original);
    assert_eq!(
        session.checked_unsat_core(&query, &changed, CheckLimits::default()),
        Err(NamedCoreRefusal::SourceMismatch)
    );
}

#[test]
fn checked_unsat_core_refuses_declaration_result_sort_changes() {
    let original = "(set-logic QF_UF)(declare-sort S 0)(declare-sort T 0)\
        (declare-fun a () S)(declare-fun b () S)\
        (assert (! (= a b) :named equal))(assert (! (not (= a b)) :named unequal))";
    let changed = original
        .replace("a () S", "a () T")
        .replace("b () S", "b () T");
    // The same assertion text is well-sorted and unsat with either declaration result sort.
    assert!(core(original).is_ok());
    assert!(core(&changed).is_ok());
    let (session, query) = checked(original);
    assert_eq!(
        session.checked_unsat_core(&query, &changed, CheckLimits::default()),
        Err(NamedCoreRefusal::SourceMismatch)
    );
}

#[test]
fn checked_unsat_core_refuses_a_different_definition() {
    let original = CONTRADICTION.replace(
        "(assert (! p :named a))",
        "(define-fun f () Bool true)(assert (! p :named a))",
    );
    let (session, query) = checked(&original);
    let changed = original.replace("f () Bool true", "f () Bool false");
    assert_eq!(
        session.checked_unsat_core(&query, &changed, CheckLimits::default()),
        Err(NamedCoreRefusal::SourceMismatch)
    );
}

#[test]
fn checked_unsat_core_refuses_a_different_declaration_signature() {
    let original = CONTRADICTION.replace(
        "(assert (! p :named a))",
        "(declare-fun unused () Bool)(assert (! p :named a))",
    );
    let (session, query) = checked(&original);
    let changed = original.replace("unused () Bool", "unused (Bool) Bool");
    assert_eq!(
        session.checked_unsat_core(&query, &changed, CheckLimits::default()),
        Err(NamedCoreRefusal::SourceMismatch)
    );
}

#[test]
fn checked_unsat_core_refuses_check_sat_in_source_without_solving() {
    let (session, query) = checked(CONTRADICTION);
    let source = format!("{CONTRADICTION}(check-sat)");
    let _ = crate::engine::encode::take_engine_search_slot_empty_observations_for_test();

    let result = session.checked_unsat_core(&query, &source, CheckLimits::default());

    let solves = crate::engine::encode::take_engine_search_slot_empty_observations_for_test();
    assert!(solves.is_empty(), "unexpected engine entries: {solves:?}");
    assert_eq!(result, Err(NamedCoreRefusal::SourceMismatch));
}

#[test]
fn checked_unsat_core_refuses_other_non_setup_source_commands() {
    let (session, query) = checked(CONTRADICTION);
    for command in [
        "(check-sat-assuming ())",
        "(get-model)",
        "(get-value (p))",
        "(get-option :produce-models)",
        "(get-info :name)",
        "(get-unsat-core)",
        "(exit)",
        "(push 1)",
        "(pop 0)",
        "(reset)",
        "(reset-assertions)",
    ] {
        let source = format!("{CONTRADICTION}{command}");
        let _ = crate::engine::encode::take_engine_search_slot_empty_observations_for_test();

        let result = session.checked_unsat_core(&query, &source, CheckLimits::default());

        let solves = crate::engine::encode::take_engine_search_slot_empty_observations_for_test();
        assert!(solves.is_empty(), "{command}: engine entries: {solves:?}");
        assert_eq!(result, Err(NamedCoreRefusal::SourceMismatch), "{command}");
    }
}

#[test]
fn checked_named_core_releases_nothing_when_the_budget_is_spent() {
    let (session, query) = checked(CONTRADICTION);
    let spent = CheckLimits {
        timeout: Some(Duration::ZERO),
        cancellation: None,
    };
    assert_eq!(
        session.checked_named_core(&query, CONTRADICTION, spent),
        Err(NamedCoreRefusal::Unverified)
    );
}

#[test]
fn candidate_keeps_the_best_refuted_core_and_otherwise_the_full_list() {
    let all = ids(CONTRADICTION);
    let first = &all[..2];
    let best = &all[..1];
    for (status, first, expected) in [
        (ShrinkStatus::Unsat, first, best),
        (ShrinkStatus::Unsat, &[][..], &[][..]),
        (ShrinkStatus::Stopped(StopReason::TimedOut), first, best),
        (
            ShrinkStatus::Stopped(StopReason::TimedOut),
            &[][..],
            &all[..],
        ),
        (ShrinkStatus::Sat, &[][..], &all[..]),
        (ShrinkStatus::Unknown, &[][..], &all[..]),
    ] {
        let core = if first.is_empty() { &[][..] } else { best };
        assert_eq!(
            candidate(shrink_answer(status, first, core), &all),
            expected
        );
    }
}

#[test]
fn released_names_follow_the_self_check_outcome() {
    let all = ids(CONTRADICTION);
    let core = all[..2].to_vec();
    assert_eq!(
        released(SelfCheckOutcome::Verified, core.clone(), all.clone()),
        Ok(core.clone())
    );
    assert_eq!(
        released(
            SelfCheckOutcome::FullListVerified,
            core.clone(),
            all.clone()
        ),
        Ok(all.clone())
    );
    for reason in [
        SelfCheckReason::Sat,
        SelfCheckReason::Unknown,
        SelfCheckReason::Stopped,
    ] {
        assert_eq!(
            released(
                SelfCheckOutcome::Unavailable(reason),
                core.clone(),
                all.clone()
            ),
            Err(NamedCoreRefusal::Unverified)
        );
    }
}

#[test]
fn the_budget_is_split_between_the_shrink_pass_and_the_self_check() {
    let limits = CheckLimits {
        timeout: Some(Duration::from_secs(100)),
        cancellation: None,
    };
    assert_eq!(
        shrink_limits(&limits).timeout,
        Some(Duration::from_secs(50))
    );
    assert_eq!(
        self_check_limits(limits.clone(), Duration::from_secs(30)).timeout,
        Some(Duration::from_secs(70))
    );
    assert_eq!(
        self_check_limits(limits, Duration::from_secs(300)).timeout,
        Some(Duration::ZERO)
    );
    let unlimited = CheckLimits::default();
    assert_eq!(shrink_limits(&unlimited).timeout, None);
    assert_eq!(
        self_check_limits(unlimited, Duration::from_secs(30)).timeout,
        None
    );
}

#[test]
fn the_shrink_pass_may_spend_eight_times_the_first_core_conflicts() {
    assert_eq!(SHRINK_WORK_MULTIPLE, 8);
}

#[test]
fn the_pass_deadline_ends_the_shrink_half_of_the_budget() {
    let started = Instant::now();
    let limits = CheckLimits {
        timeout: Some(Duration::from_secs(100)),
        cancellation: None,
    };
    assert_eq!(
        pass_deadline(started, &limits),
        Some(started + Duration::from_secs(50))
    );
    assert_eq!(pass_deadline(started, &CheckLimits::default()), None);
}

/// A real benchmark instance whose anchor takes a few dozen conflicts: a total budget of eight
/// times that leaves probes undecided that the deadline schedule decides.
const SHRINK_FIXTURE: &str = include_str!("named_core_small_anchor.smt2");

#[test]
fn a_request_with_a_deadline_probes_until_it_and_one_without_keeps_the_total_budget() {
    let source = SHRINK_FIXTURE
        .lines()
        .take_while(|line| *line != "(check-sat)")
        .filter(|line| !line.starts_with("(set-option"))
        .collect::<Vec<_>>()
        .join("\n");
    let (session, query) = checked(&source);
    let timed = CheckLimits {
        timeout: Some(Duration::from_secs(3600)),
        cancellation: None,
    };
    let with_deadline = session.checked_named_core(&query, &source, timed).unwrap();
    let without = session
        .checked_named_core(&query, &source, CheckLimits::default())
        .unwrap();
    assert!(with_deadline.len() < without.len());
    assert!(with_deadline.iter().all(|id| without.contains(id)));
}

#[test]
fn the_shrink_pass_may_hold_eight_gibibytes_at_its_clause_store_growth() {
    assert_eq!(SHRINK_MEMORY_BYTES, 8 << 30);
}

/// The live script of an array check, as the CLI records it.
const ARRAY_SOURCE: &str = "(set-logic QF_AX)(declare-sort I 0)(declare-sort E 0)\
    (declare-fun a () (Array I E))(declare-fun i () I)(declare-fun e () E)\
    (assert (! (distinct (select (store a i e) i) e) :named row))(assert (! (= e e) :named same))";

#[test]
fn validate_source_takes_an_array_logic_as_the_cli_does() {
    use crate::engine::unsat_core::selfcheck::replay_form;
    let mut session = Session::new();
    for form in forms(ARRAY_SOURCE) {
        replay_form(&mut session, form).unwrap();
    }
    let query = session.prepare_query(&[], CheckLimits::default()).unwrap();
    assert_eq!(query.config().logic, Logic::QfAx);
    assert_eq!(validate_source(ARRAY_SOURCE, &query), Some(()));
    // The form-by-form comparison still refuses a changed assertion under the array logic.
    let changed = ARRAY_SOURCE.replace("(distinct (select", "(= (select");
    assert_eq!(validate_source(&changed, &query), None);
    // Without the logic the replay cannot declare an array.
    let unselected = ARRAY_SOURCE.replace("(set-logic QF_AX)", "");
    assert_eq!(validate_source(&unselected, &query), None);
}

/// A bit-vector script whose core is `a` and `c`: `b` and `d` are consistent with either.
const BIT_VECTOR_SOURCE: &str = "(set-logic QF_BV)(declare-fun x () (_ BitVec 8))\
    (declare-fun y () (_ BitVec 8))(assert (! (= x #x01) :named a))(assert (! (= y x) :named b))\
    (assert (! (= x #x02) :named c))(assert (! (bvult y #xff) :named d))";

/// A bit-vector script whose names are all Boolean: its core is `a` and `c`.
const BOOLEAN_BIT_VECTOR_SOURCE: &str = "(set-logic QF_BV)(declare-fun p () Bool)\
    (declare-fun q () Bool)(assert (! p :named a))(assert (! q :named b))(assert (! (not p) :named c))";

/// Runs `source` with named cores on, selecting its logic as the CLI does, and returns the
/// session and its check's query.
fn bit_vector_checked(source: &str) -> (Session, QuerySnapshot) {
    let mut session = Session::new();
    session.set_produce_unsat_cores(true).unwrap();
    let mut query = None;
    for form in forms(&format!("{source}(check-sat)")) {
        match execute(&mut session, form, CheckLimits::default())
            .unwrap()
            .kind
        {
            CommandOutcomeKind::Request(CommandRequest::SetLogic(logic)) => {
                session.set_logic(logic).unwrap();
            }
            CommandOutcomeKind::Request(CommandRequest::Check(prepared)) => {
                query = prepared.snapshot().cloned();
                session.check_prepared(prepared).unwrap();
            }
            _ => {}
        }
    }
    assert_eq!(session.check_status(), Some(CheckStatus::Unsat));
    (session, query.unwrap())
}

/// The named assertion ids of `query`, in source order.
fn named_ids(query: &QuerySnapshot) -> Vec<AssertionId> {
    query
        .assertions()
        .iter()
        .filter(|assertion| assertion.original_name.is_some())
        .map(|assertion| assertion.id)
        .collect()
}

#[test]
fn a_bit_vector_core_keeps_only_the_names_the_contradiction_needs() {
    let (session, query) = bit_vector_checked(BIT_VECTOR_SOURCE);
    assert_eq!(
        session.checked_named_core(&query, BIT_VECTOR_SOURCE, CheckLimits::default()),
        Ok(vec!["a".to_owned(), "c".to_owned()])
    );
}

#[test]
fn bit_vector_core_with_a_size_relative_budget_checks_the_reduced_source() {
    let (session, query) = bit_vector_checked(BIT_VECTOR_SOURCE);
    let named = named_ids(&query);
    assert_eq!(
        session
            .bit_vector_core_from(
                &query,
                BIT_VECTOR_SOURCE,
                named.clone(),
                CheckLimits {
                    timeout: Some(Duration::from_secs(100)),
                    cancellation: None,
                },
                Instant::now(),
                None,
            )
            .0,
        Ok(vec![named[0], named[2]])
    );
    assert_eq!(
        session.checked_named_core(
            &query,
            BIT_VECTOR_SOURCE,
            CheckLimits {
                timeout: Some(Duration::from_secs(100)),
                cancellation: None,
            },
        ),
        Ok(vec!["a".to_owned(), "c".to_owned()])
    );
}

#[test]
fn a_bit_vector_check_with_boolean_names_never_reaches_the_ir_shrink_pass() {
    // The bit-vector snapshot has no IR identities, which the selector encoder's DAG requires.
    let (session, query) = bit_vector_checked(BOOLEAN_BIT_VECTOR_SOURCE);
    assert!(query.ir_query_ids().is_none());
    assert_eq!(
        session.checked_named_core(&query, BOOLEAN_BIT_VECTOR_SOURCE, CheckLimits::default()),
        Ok(vec!["a".to_owned(), "c".to_owned()])
    );
}

#[test]
fn validate_source_takes_the_bit_vector_logic_as_the_cli_does() {
    let mut session = Session::new();
    for form in forms(BIT_VECTOR_SOURCE) {
        replay_form(&mut session, form).unwrap();
    }
    let query = session.prepare_query(&[], CheckLimits::default()).unwrap();
    assert_eq!(query.config().logic, Logic::QfBv);
    assert_eq!(validate_source(BIT_VECTOR_SOURCE, &query), Some(()));
    // The form-by-form comparison still refuses a changed assertion under the bit-vector logic.
    let changed = BIT_VECTOR_SOURCE.replace("(= x #x01)", "(= x #x03)");
    assert_eq!(validate_source(&changed, &query), None);
    // Without the logic the replay cannot declare a bit-vector constant.
    let unselected = BIT_VECTOR_SOURCE.replace("(set-logic QF_BV)", "");
    assert_eq!(validate_source(&unselected, &query), None);
}

#[test]
fn the_walk_keeps_every_name_whose_removal_is_sat_or_undecided() {
    let (_, query) = bit_vector_checked(BIT_VECTOR_SOURCE);
    let all = named_ids(&query);
    let (needed_sat, needed_unknown) = (all[0], all[2]);
    let mut probes = 0;
    let core = deletion_walk(&all, |trial| {
        probes += 1;
        if !trial.contains(&needed_sat) {
            IsolatedAnswer::Sat
        } else if !trial.contains(&needed_unknown) {
            IsolatedAnswer::Unknown
        } else {
            IsolatedAnswer::Unsat
        }
    });
    assert_eq!(core, vec![needed_sat, needed_unknown]);
    assert!(probes <= 2 * all.len());
}

#[test]
fn a_stopped_probe_ends_the_walk_with_the_names_it_kept() {
    let (_, query) = bit_vector_checked(BIT_VECTOR_SOURCE);
    let all = named_ids(&query);
    let mut answers = [IsolatedAnswer::Unsat, IsolatedAnswer::Stopped].into_iter();
    let core = deletion_walk(&all, |_| answers.next().unwrap());
    assert_eq!(core, all[2..].to_vec());
    // A walk stopped at its first probe keeps every name and probes no further.
    let mut probes = 0;
    let core = deletion_walk(&all, |_| {
        probes += 1;
        if probes == 1 {
            IsolatedAnswer::Stopped
        } else {
            IsolatedAnswer::Unsat
        }
    });
    assert_eq!((core, probes), (all.clone(), 1));
}

#[test]
fn a_bit_vector_core_its_re_solve_cannot_refute_is_released_as_the_full_name_list() {
    let (session, query) = bit_vector_checked(BIT_VECTOR_SOURCE);
    let all = named_ids(&query);
    // `d` alone is satisfiable, so the self-check refuses it and the full list is released.
    let wrong = vec![all[3]];
    assert_eq!(
        session.bit_vector_release(
            &query,
            BIT_VECTOR_SOURCE,
            wrong.clone(),
            all.clone(),
            CheckLimits::default()
        ),
        Ok(all.clone())
    );
    // A self-check with no budget left cannot re-solve either list; the full list is released.
    let spent = CheckLimits {
        timeout: Some(Duration::ZERO),
        cancellation: None,
    };
    assert_eq!(
        session.bit_vector_release(&query, BIT_VECTOR_SOURCE, wrong, all.clone(), spent.clone()),
        Ok(all.clone())
    );
    // The whole request under a spent budget answers the full name list, never an error.
    assert_eq!(
        session.checked_named_core(&query, BIT_VECTOR_SOURCE, spent),
        Ok(["a", "b", "c", "d"].map(str::to_owned).to_vec())
    );
}

#[test]
fn released_bit_vector_names_follow_the_self_check_outcome() {
    let (_, query) = bit_vector_checked(BIT_VECTOR_SOURCE);
    let all = named_ids(&query);
    let core = vec![all[0], all[2]];
    for (outcome, expected) in [
        (SelfCheckOutcome::Verified, Ok(core.clone())),
        (SelfCheckOutcome::FullListVerified, Ok(all.clone())),
        (
            SelfCheckOutcome::Unavailable(SelfCheckReason::Unknown),
            Ok(all.clone()),
        ),
        (
            SelfCheckOutcome::Unavailable(SelfCheckReason::Stopped),
            Ok(all.clone()),
        ),
        (
            SelfCheckOutcome::Unavailable(SelfCheckReason::Sat),
            Err(NamedCoreRefusal::Unverified),
        ),
    ] {
        assert_eq!(
            released_bit_vector(outcome, core.clone(), all.clone()),
            expected
        );
    }
}

#[test]
fn a_probe_stopped_while_the_walk_has_time_is_undecided() {
    assert_eq!(
        within_walk(IsolatedAnswer::Stopped, true),
        IsolatedAnswer::Unknown
    );
    assert_eq!(
        within_walk(IsolatedAnswer::Stopped, false),
        IsolatedAnswer::Stopped
    );
    for answer in [
        IsolatedAnswer::Unsat,
        IsolatedAnswer::Sat,
        IsolatedAnswer::Unknown,
    ] {
        assert_eq!(within_walk(answer, true), answer);
        assert_eq!(within_walk(answer, false), answer);
    }
}

/// A bit-vector script whose contradiction needs its unnamed assertion: its core is `c` alone.
const HARD_BIT_VECTOR_SOURCE: &str = "(set-logic QF_BV)(declare-fun x () (_ BitVec 8))\
    (declare-fun y () (_ BitVec 8))(assert (= x #x01))(assert (! (= y #x03) :named a))\
    (assert (! (= x #x02) :named c))(assert (! (bvult y #xff) :named d))";

/// A bit-vector script naming one term twice: either copy with `c` is a core.
const DUPLICATE_BIT_VECTOR_SOURCE: &str = "(set-logic QF_BV)(declare-fun x () (_ BitVec 8))\
    (assert (! (= x #x01) :named a))(assert (! (= x #x01) :named b))(assert (! (= x #x02) :named c))";

/// A bit-vector script with a named `false`: its core is `f` alone.
const FALSE_BIT_VECTOR_SOURCE: &str = "(set-logic QF_BV)(declare-fun x () (_ BitVec 8))\
    (assert (! (= x #x01) :named a))(assert (! false :named f))";

/// The hint of `source`'s check under `limits`, as names, and whether each proved necessary.
fn hint_names(source: &str, limits: HintLimits) -> Option<(Vec<String>, bool)> {
    let (_, query) = bit_vector_checked(source);
    let control = CheckControl::new(&CheckLimits::default());
    let (core, minimal) =
        Session::bit_vector_root_hint(&query, &named_ids(&query), &control, limits)?;
    let names = query
        .assertions()
        .iter()
        .filter(|assertion| core.contains(&assertion.id))
        .map(|assertion| assertion.original_name.clone().unwrap())
        .collect::<Vec<_>>();
    assert_eq!(
        names.len(),
        core.len(),
        "the hint names only named assertions"
    );
    Some((names, minimal))
}

const UNBOUNDED_HINT: HintLimits = HintLimits {
    first: None,
    trim: None,
    probe: Duration::MAX,
};

#[test]
fn the_hint_names_the_contradiction_and_finds_each_name_necessary() {
    assert_eq!(
        hint_names(BIT_VECTOR_SOURCE, UNBOUNDED_HINT),
        Some((vec!["a".to_owned(), "c".to_owned()], true))
    );
}

#[test]
fn the_hint_s_first_core_is_the_failed_assumptions() {
    // With trimming out of time at once, the hint is the first solve's failed assumptions.
    let limits = HintLimits {
        trim: Some(Instant::now()),
        ..UNBOUNDED_HINT
    };
    let (names, minimal) = hint_names(BIT_VECTOR_SOURCE, limits).unwrap();
    assert!(!minimal);
    assert!(names.len() < 4, "{names:?}");
    assert!(names.contains(&"a".to_owned()) && names.contains(&"c".to_owned()));
}

#[test]
fn the_hint_asserts_unnamed_assertions_instead_of_guarding_them() {
    assert_eq!(
        hint_names(HARD_BIT_VECTOR_SOURCE, UNBOUNDED_HINT),
        Some((vec!["c".to_owned()], true))
    );
    let (session, query) = bit_vector_checked(HARD_BIT_VECTOR_SOURCE);
    assert_eq!(
        session.checked_named_core(&query, HARD_BIT_VECTOR_SOURCE, CheckLimits::default()),
        Ok(vec!["c".to_owned()])
    );
}

#[test]
fn the_hint_guards_each_copy_of_a_repeated_name_term() {
    let (names, minimal) = hint_names(DUPLICATE_BIT_VECTOR_SOURCE, UNBOUNDED_HINT).unwrap();
    assert!(minimal);
    assert_eq!(names.len(), 2, "{names:?}");
    assert!(names.contains(&"c".to_owned()));
}

#[test]
fn a_false_named_assertion_is_the_hint_by_itself() {
    assert_eq!(
        hint_names(FALSE_BIT_VECTOR_SOURCE, UNBOUNDED_HINT),
        Some((vec!["f".to_owned()], true))
    );
}

#[test]
fn the_cone_solver_keeps_the_unnamed_assertions_the_core_needs() {
    let (_, query) = bit_vector_checked(HARD_BIT_VECTOR_SOURCE);
    let named = named_ids(&query);
    let (c, d) = (named[1], named[2]);
    assert!(Session::bit_vector_cone_refutes(&query, &named, &[c]));
    assert!(!Session::bit_vector_cone_refutes(&query, &named, &[d]));
}

#[test]
fn a_hint_whose_every_name_proved_necessary_is_released_without_a_walk() {
    let (session, query) = bit_vector_checked(BIT_VECTOR_SOURCE);
    let all = named_ids(&query);
    let core = vec![all[0], all[2]];
    assert_eq!(
        session.bit_vector_core_from(
            &query,
            BIT_VECTOR_SOURCE,
            all,
            CheckLimits::default(),
            Instant::now(),
            Some((core.clone(), true)),
        ),
        (Ok(core), 0)
    );
}

#[test]
fn a_hint_not_found_minimal_is_walked_from_its_own_names() {
    let (session, query) = bit_vector_checked(BIT_VECTOR_SOURCE);
    let all = named_ids(&query);
    let core = vec![all[0], all[2]];
    // Two names whose single removals re-solve sat: two probes, never the full list's.
    assert_eq!(
        session.bit_vector_core_from(
            &query,
            BIT_VECTOR_SOURCE,
            all,
            CheckLimits::default(),
            Instant::now(),
            Some((core.clone(), false)),
        ),
        (Ok(core), 2)
    );
}

#[test]
fn with_no_hint_the_walk_shrinks_the_full_name_list() {
    let (session, query) = bit_vector_checked(BIT_VECTOR_SOURCE);
    let all = named_ids(&query);
    let (core, probes) = session.bit_vector_core_from(
        &query,
        BIT_VECTOR_SOURCE,
        all.clone(),
        CheckLimits::default(),
        Instant::now(),
        None,
    );
    assert_eq!(core, Ok(vec![all[0], all[2]]));
    assert!(probes > 0);
}

#[test]
fn a_wrong_hint_that_re_solves_sat_is_released_as_the_full_name_list() {
    let (session, query) = bit_vector_checked(BIT_VECTOR_SOURCE);
    let all = named_ids(&query);
    // `d` alone is satisfiable: the self-check refuses the hint and the full list is released.
    assert_eq!(
        session.bit_vector_core_from(
            &query,
            BIT_VECTOR_SOURCE,
            all.clone(),
            CheckLimits::default(),
            Instant::now(),
            Some((vec![all[3]], true)),
        ),
        (Ok(all), 0)
    );
}

#[test]
fn a_bit_vector_walk_ends_at_the_shrink_deadline_even_without_a_hint() {
    let (session, query) = bit_vector_checked(BIT_VECTOR_SOURCE);
    let all = named_ids(&query);
    let started = Instant::now();
    let limits = CheckLimits {
        timeout: Some(Duration::from_secs(100)),
        cancellation: None,
    };
    assert_eq!(
        pass_deadline(started, &limits),
        Some(started + Duration::from_secs(50))
    );
    assert_eq!(pass_deadline(started, &CheckLimits::default()), None);
    for (timeout, spent) in [(100, 60), (35, 18), (20, 11)] {
        for hint in [None, Some((all.clone(), false))] {
            let (core, _) = session.bit_vector_core_from(
                &query,
                BIT_VECTOR_SOURCE,
                all.clone(),
                CheckLimits {
                    timeout: Some(Duration::from_secs(timeout)),
                    cancellation: None,
                },
                Instant::now() - Duration::from_secs(spent),
                hint,
            );
            assert_eq!(core, Ok(all.clone()));
        }
    }
}

#[test]
fn core_shrinking_grows_with_the_caller_budget_or_number_of_names() {
    let unlimited = CheckLimits::default();
    assert_eq!(
        quantified_shrink_budget(&unlimited, 0),
        Duration::from_secs(1)
    );
    assert_eq!(
        quantified_shrink_budget(&unlimited, 10),
        Duration::from_secs(10)
    );
    let started = Instant::now();
    for seconds in [0, 20, 200, 1200] {
        let limits = CheckLimits {
            timeout: Some(Duration::from_secs(seconds)),
            ..unlimited.clone()
        };
        assert_eq!(
            bit_vector_deadline(started, &limits, seconds as usize),
            Some(started + Duration::from_secs(seconds / 2))
        );
        assert_eq!(
            quantified_shrink_budget(&limits, 10),
            Duration::from_secs(seconds / 2)
        );
    }
}

#[test]
fn function_hint_budget_keeps_time_for_checked_replay_and_respects_name_caps() {
    let started = Instant::now();
    for (seconds, names, expected) in [
        (0, 0, 0),
        (4, 100, 3),
        (20, 100, 15),
        (60, 8_000, 45),
        (300, 8_000, 225),
        (200, 0, 1),
        (200, 10, 10),
    ] {
        let limits = CheckLimits {
            timeout: Some(Duration::from_secs(seconds)),
            cancellation: None,
        };
        assert_eq!(
            function_hint_deadline(started, &limits, names),
            Some(started + Duration::from_secs(expected))
        );
        let hint = function_hint_deadline(started, &limits, names).unwrap() - started;
        assert!(hint <= limits.timeout.unwrap());
        assert!(
            self_check_limits(limits, hint).timeout.unwrap() >= Duration::from_secs(seconds / 4)
        );
    }
    assert_eq!(
        function_hint_deadline(started, &CheckLimits::default(), 1),
        None
    );
    assert_eq!(
        function_hint_deadline(
            started,
            &CheckLimits {
                timeout: Some(Duration::MAX),
                cancellation: None,
            },
            usize::MAX,
        ),
        Some(started + Duration::from_secs(u64::from(u32::MAX)))
    );
}

#[test]
fn bit_vector_shrinking_scales_with_names_and_keeps_the_caller_share() {
    let started = Instant::now();
    for (seconds, names, expected) in [
        (0, 0, 0),
        (2, 0, 1),
        (200, 1, 1),
        (200, 10, 10),
        (20, 200, 10),
        (1200, 200, 200),
    ] {
        let limits = CheckLimits {
            timeout: Some(Duration::from_secs(seconds)),
            cancellation: None,
        };
        assert_eq!(
            bit_vector_deadline(started, &limits, names),
            Some(started + Duration::from_secs(expected))
        );
    }
    assert_eq!(
        bit_vector_deadline(started, &CheckLimits::default(), 1),
        None
    );
    assert_eq!(
        core_size_budget(usize::MAX),
        Duration::from_secs(u64::from(u32::MAX))
    );
    assert_eq!(
        bit_vector_deadline(
            started,
            &CheckLimits {
                timeout: Some(Duration::MAX),
                cancellation: None,
            },
            usize::MAX,
        ),
        Some(started + Duration::from_secs(u64::from(u32::MAX)))
    );
}

#[test]
fn quantified_core_accepts_a_timeout_larger_than_the_clock_range() {
    let source = "(set-logic UF)(declare-sort U 0)(declare-fun P (U) Bool)\
        (declare-fun a () U)(assert (! true :named spare))\
        (assert (! (forall ((x U)) (P x)) :named all))(assert (not (P a)))";
    let (session, query) = checked(source);
    assert_eq!(
        session.checked_named_core(
            &query,
            source,
            CheckLimits {
                timeout: Some(Duration::MAX),
                cancellation: None,
            }
        ),
        Ok(vec![String::from("all")])
    );
}

const FUNCTION_CORE_SOURCE: &str = "(set-logic QF_UFBV)\
    (declare-fun x () (_ BitVec 4))(declare-fun y () (_ BitVec 4))\
    (declare-fun f ((_ BitVec 4)) (_ BitVec 4))\
    (assert (! (= x y) :named same))\
    (assert (! (distinct (f x) (f y)) :named different))\
    (assert (! (= x #x1) :named spare))";

const ARRAY_CORE_SOURCE: &str = "(set-logic QF_ABV)\
    (declare-fun a () (Array (_ BitVec 4) (_ BitVec 4)))\
    (declare-fun i () (_ BitVec 4))(declare-fun j () (_ BitVec 4))\
    (declare-fun v () (_ BitVec 4))\
    (assert (! (= i j) :named same))\
    (assert (! (distinct (select (store a i v) j) v) :named different))\
    (assert (! (= v #x1) :named spare))";

fn equality_bit_vector_sources() -> Vec<String> {
    vec![
        FUNCTION_CORE_SOURCE.to_owned(),
        FUNCTION_CORE_SOURCE.replace("QF_UFBV", "QF_AUFBV"),
        ARRAY_CORE_SOURCE.to_owned(),
        ARRAY_CORE_SOURCE.replace("QF_ABV", "QF_AUFBV"),
    ]
}

#[test]
fn equality_bit_vector_cores_replay_and_release_the_refuted_names() {
    for source in equality_bit_vector_sources() {
        let (session, query) = bit_vector_checked(&source);
        assert_eq!(
            session.checked_named_core(&query, &source, CheckLimits::default()),
            Ok(vec!["same".to_owned(), "different".to_owned()]),
            "{source}"
        );
    }
}

#[test]
fn function_bit_vector_core_preparation_trims_its_assumption_hint() {
    for source in [
        FUNCTION_CORE_SOURCE.to_owned(),
        FUNCTION_CORE_SOURCE.replace("QF_UFBV", "QF_AUFBV"),
    ] {
        let (session, query) = bit_vector_checked(&source);
        crate::engine::bv_compose::census::start();
        let core = session.checked_named_core(&query, &source, CheckLimits::default());
        let counters = crate::engine::bv_compose::census::take();
        assert_eq!(core, Ok(vec!["same".to_owned(), "different".to_owned()]));
        assert!(counters.root_hint_probes > 0, "{source}: {counters:?}");
    }
}

#[test]
fn alternate_function_core_seeds_find_the_smaller_independent_refutation() {
    let prefix = "(set-logic QF_UFBV)\
        (declare-fun f ((_ BitVec 1)) (_ BitVec 1))\
        (declare-fun x () (_ BitVec 1))(declare-fun y () (_ BitVec 1))\
        (declare-fun z () (_ BitVec 1))";
    let long = "(assert (! (= x #b0) :named left))\
        (assert (! (= y x) :named link))\
        (assert (! (= y #b1) :named right))";
    let short = "(assert (! (= z #b0) :named zero))\
        (assert (! (= z #b1) :named one))";
    for source in [
        format!("{prefix}{long}{short}"),
        format!("{prefix}{short}{long}"),
    ] {
        let (session, query) = bit_vector_checked(&source);
        assert_eq!(
            session.checked_named_core(&query, &source, CheckLimits::default()),
            Ok(vec!["zero".to_owned(), "one".to_owned()]),
            "{source}"
        );
    }
}

#[test]
fn a_nonminimal_full_function_hint_can_try_the_other_selector_order() {
    let source = FUNCTION_CORE_SOURCE.replace("(assert (! (= x #x1) :named spare))", "");
    let (session, query) = bit_vector_checked(&source);
    let control = CheckControl::new(&CheckLimits::default());
    crate::engine::bv_compose::census::start();
    let hint = session.current_function_bit_vector_root_hint(
        &query,
        &named_ids(&query),
        &control,
        HintLimits {
            probe: Duration::ZERO,
            ..UNBOUNDED_HINT
        },
    );
    let counters = crate::engine::bv_compose::census::take();
    assert_eq!(hint, Some((named_ids(&query), false)));
    assert_eq!(counters.root_hint_seeds, 2);
}

#[test]
fn reduced_function_hints_replay_without_deletion_or_a_minimality_claim() {
    for source in equality_bit_vector_sources() {
        let (session, query) = bit_vector_checked(&source);
        let named = named_ids(&query);
        for (core, expected) in [
            (named[..2].to_vec(), named[..2].to_vec()),
            (vec![named[2]], named.clone()),
        ] {
            assert_eq!(
                session.bit_vector_core_from(
                    &query,
                    &source,
                    named.clone(),
                    CheckLimits::default(),
                    Instant::now(),
                    Some((core, false)),
                ),
                (Ok(expected), 0),
                "{source}"
            );
        }
        for hint in [None, Some((named.clone(), false))] {
            let (core, probes) = session.bit_vector_core_from(
                &query,
                &source,
                named.clone(),
                CheckLimits::default(),
                Instant::now(),
                hint,
            );
            assert_eq!(core, Ok(named[..2].to_vec()), "{source}");
            assert!(probes > 0, "{source}");
        }
    }
}

#[test]
fn first_only_function_hints_preserve_the_refuted_names_and_hard_background() {
    let limits = HintLimits {
        trim: Some(Instant::now()),
        ..UNBOUNDED_HINT
    };
    let control = CheckControl::new(&CheckLimits::default());
    for source in equality_bit_vector_sources() {
        let (session, query) = bit_vector_checked(&source);
        let named = named_ids(&query);
        let (core, minimal) = session
            .current_function_bit_vector_root_hint(&query, &named, &control, limits)
            .unwrap();
        assert!(!minimal, "{source}");
        assert!(
            core.contains(&named[0]) && core.contains(&named[1]),
            "{source}"
        );
        assert_eq!(
            resolve_subset(
                &source,
                &query,
                &core,
                &control,
                &mut EngineStats::default()
            ),
            IsolatedAnswer::Unsat,
            "{source}"
        );
    }
    let source = "(set-logic QF_UFBV)\
        (declare-fun f ((_ BitVec 1)) (_ BitVec 1))(declare-fun p () Bool)\
        (assert p)(assert (not p))(assert (! true :named spare))";
    let (session, query) = bit_vector_checked(source);
    assert_eq!(
        session.current_function_bit_vector_root_hint(&query, &named_ids(&query), &control, limits),
        Some((Vec::new(), true))
    );
}

#[test]
fn equality_bit_vector_hints_reuse_the_committed_refuting_problem() {
    for source in equality_bit_vector_sources() {
        let (session, query) = bit_vector_checked(&source);
        let named = named_ids(&query);
        let control = CheckControl::new(&CheckLimits::default());
        crate::engine::bv_compose::census::start();
        let hint =
            session.current_function_bit_vector_root_hint(&query, &named, &control, UNBOUNDED_HINT);
        let counters = crate::engine::bv_compose::census::take();
        assert_eq!(hint, Some((named[..2].to_vec(), true)), "{source}");
        assert!(counters.phase_ns.is_empty(), "{source}: {counters:?}");
        let stopped = CheckControl::new(&CheckLimits {
            timeout: Some(Duration::ZERO),
            cancellation: None,
        });
        assert_eq!(
            session.current_function_bit_vector_root_hint(&query, &named, &stopped, UNBOUNDED_HINT),
            None,
            "{source}"
        );
        assert_eq!(
            session.checked_named_core(&query, &source, CheckLimits::default()),
            Ok(vec!["same".to_owned(), "different".to_owned()]),
            "{source}"
        );
    }
}

#[test]
fn a_retained_function_problem_requires_the_same_capture_and_a_function_receipt() {
    for source in equality_bit_vector_sources() {
        let (mut session, query) = bit_vector_checked(&source);
        let ResultKind::BitVectorUnsat(checked) = &session.current_result().unwrap().kind else {
            panic!("a checked bit-vector refutation");
        };
        assert!(checked.refuting_problem(&query).is_some(), "{source}");
        let (_, alien) = bit_vector_checked(&source);
        assert!(checked.refuting_problem(&alien).is_none(), "{source}");
        let unbacked = super::super::bit_vector_solve::CheckedUnsat::lemma(&query).unwrap();
        assert!(unbacked.refuting_problem(&query).is_none(), "{source}");
        session.current_result = None;
        let control = CheckControl::new(&CheckLimits::default());
        let named = named_ids(&query);
        crate::engine::bv_compose::census::start();
        let hint =
            session.current_function_bit_vector_root_hint(&query, &named, &control, UNBOUNDED_HINT);
        let counters = crate::engine::bv_compose::census::take();
        assert_eq!(hint, Some((named[..2].to_vec(), true)), "{source}");
        assert!(!counters.phase_ns.is_empty(), "{source}: {counters:?}");
    }
}

#[test]
fn a_current_sat_result_does_not_supply_a_function_core_hint() {
    let source = format!(
        "{}(declare-fun p () Bool)(assert (not p))",
        FUNCTION_CORE_SOURCE.replace("(assert (! (distinct (f x) (f y)) :named different))", "")
    );
    let mut session = Session::new();
    for form in forms(&source) {
        replay_form(&mut session, form).unwrap();
    }
    let assumption = crate::elaboration::elaborate(&mut session, forms("p").pop().unwrap())
        .unwrap()
        .term;
    let query = session
        .prepare_query(&[assumption], CheckLimits::default())
        .unwrap();
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        CheckStatus::Sat
    );
    assert_eq!(session.check_status(), Some(CheckStatus::Sat));
    assert_eq!(
        session.current_function_bit_vector_root_hint(
            &query,
            &named_ids(&query),
            &CheckControl::new(&CheckLimits::default()),
            UNBOUNDED_HINT,
        ),
        Some((Vec::new(), true))
    );
}

#[test]
fn equality_bit_vector_logics_without_functions_take_the_bit_vector_core_path() {
    for logic in ["QF_UFBV", "QF_ABV", "QF_AUFBV"] {
        for original in [BIT_VECTOR_SOURCE, BOOLEAN_BIT_VECTOR_SOURCE] {
            let source = original.replace("QF_BV", logic);
            let (session, query) = bit_vector_checked(&source);
            assert_eq!(
                session.checked_named_core(&query, &source, CheckLimits::default()),
                Ok(vec!["a".to_owned(), "c".to_owned()]),
                "{source}"
            );
        }
    }
}

#[test]
fn equality_bit_vector_subset_re_solves_use_the_original_route_and_array_roles() {
    for source in equality_bit_vector_sources() {
        let (session, query) = bit_vector_checked(&source);
        let named = named_ids(&query);
        let control = CheckControl::new(&CheckLimits::default());
        assert_eq!(
            session.isolated_bit_vector_answer(query.clone(), &control),
            IsolatedAnswer::Unsat,
            "{source}"
        );
        let mut stats = EngineStats::default();
        assert_eq!(
            resolve_subset(&source, &query, &named[..2], &control, &mut stats),
            IsolatedAnswer::Unsat,
            "{source}"
        );
        assert_eq!(
            resolve_subset(&source, &query, &named[..1], &control, &mut stats),
            IsolatedAnswer::Sat,
            "{source}"
        );
    }
}

#[test]
fn equality_bit_vector_hints_keep_only_named_assertions_and_hard_lemmas() {
    for source in equality_bit_vector_sources() {
        let (session, query) = bit_vector_checked(&source);
        let named = named_ids(&query);
        let control = CheckControl::new(&CheckLimits::default());
        assert_eq!(
            session.function_bit_vector_root_hint(&query, &named, &control, UNBOUNDED_HINT),
            Some((named[..2].to_vec(), true)),
            "{source}"
        );
        let source = source
            .replace("(! (= x y) :named same)", "(= x y)")
            .replace("(! (= i j) :named same)", "(= i j)");
        let (session, query) = bit_vector_checked(&source);
        let named = named_ids(&query);
        assert_eq!(
            session.function_bit_vector_root_hint(&query, &named, &control, UNBOUNDED_HINT),
            Some((vec![named[0]], true)),
            "{source}"
        );
        assert_eq!(
            session.checked_named_core(&query, &source, CheckLimits::default()),
            Ok(vec!["different".to_owned()]),
            "{source}"
        );
    }
}

#[test]
fn equality_bit_vector_hints_refuse_stopped_and_rejected_rounds() {
    for source in equality_bit_vector_sources() {
        let (session, query) = bit_vector_checked(&source);
        let named = named_ids(&query);
        let control = CheckControl::new(&CheckLimits {
            timeout: Some(Duration::ZERO),
            cancellation: None,
        });
        assert_eq!(
            session.function_bit_vector_root_hint(&query, &named, &control, UNBOUNDED_HINT),
            None,
            "{source}"
        );
        let control = CheckControl::new(&CheckLimits::default());
        crate::engine::bv_compose::plant_public_template_fault();
        assert_eq!(
            session.function_bit_vector_root_hint(&query, &named, &control, UNBOUNDED_HINT),
            None,
            "{source}"
        );
        assert!(session
            .function_bit_vector_root_hint(&query, &named, &control, UNBOUNDED_HINT)
            .is_some());
    }
}

#[test]
fn equality_bit_vector_publication_re_solves_a_hint_and_keeps_the_full_list_on_failure() {
    for source in equality_bit_vector_sources() {
        let (session, query) = bit_vector_checked(&source);
        let named = named_ids(&query);
        assert_eq!(
            session.bit_vector_core_from(
                &query,
                &source,
                named.clone(),
                CheckLimits::default(),
                Instant::now(),
                Some((vec![named[2]], true)),
            ),
            (Ok(named.clone()), 0),
            "{source}"
        );
        assert_eq!(
            session.bit_vector_release(
                &query,
                &source,
                named[..2].to_vec(),
                named.clone(),
                CheckLimits {
                    timeout: Some(Duration::ZERO),
                    cancellation: None
                },
            ),
            Ok(named),
            "{source}"
        );
    }
}

#[test]
fn equality_bit_vector_hint_assumptions_are_hard_and_never_named() {
    let source = FUNCTION_CORE_SOURCE.replace(
        "(assert (! (= x y) :named same))",
        "(declare-fun p () Bool)(assert (= p (= x y)))",
    );
    let mut session = Session::new();
    session.set_produce_unsat_cores(true).unwrap();
    for form in forms(&source) {
        replay_form(&mut session, form).unwrap();
    }
    let [form] = forms("(check-sat-assuming (p))").try_into().unwrap();
    let CommandOutcomeKind::Request(CommandRequest::Check(prepared)) =
        execute(&mut session, form, CheckLimits::default())
            .unwrap()
            .kind
    else {
        panic!("a prepared assumption check");
    };
    let query = prepared.snapshot().unwrap();
    assert_eq!(query.assumptions().len(), 1);
    let named = named_ids(query);
    let control = CheckControl::new(&CheckLimits::default());
    assert_eq!(
        session.function_bit_vector_root_hint(query, &named, &control, UNBOUNDED_HINT),
        Some((vec![named[0]], true)),
    );
}

#[test]
fn equality_bit_vector_unnamed_contradictions_release_an_empty_core() {
    for source in equality_bit_vector_sources() {
        let source = source
            .replace("(! (= x y) :named same)", "(= x y)")
            .replace(
                "(! (distinct (f x) (f y)) :named different)",
                "(distinct (f x) (f y))",
            )
            .replace("(! (= i j) :named same)", "(= i j)")
            .replace(
                "(! (distinct (select (store a i v) j) v) :named different)",
                "(distinct (select (store a i v) j) v)",
            );
        let (session, query) = bit_vector_checked(&source);
        let named = named_ids(&query);
        assert_eq!(named.len(), 1);
        let control = CheckControl::new(&CheckLimits::default());
        assert_eq!(
            session.function_bit_vector_root_hint(&query, &named, &control, UNBOUNDED_HINT),
            Some((Vec::new(), true)),
            "{source}"
        );
        assert_eq!(
            session.checked_named_core(&query, &source, CheckLimits::default()),
            Ok(Vec::new()),
            "{source}"
        );
    }
}

#[test]
fn equality_bit_vector_hint_deadlines_preserve_the_checked_full_list() {
    for source in equality_bit_vector_sources() {
        let (session, query) = bit_vector_checked(&source);
        let full = query
            .assertions()
            .iter()
            .filter_map(|assertion| assertion.original_name.clone())
            .collect();
        assert_eq!(
            session.checked_named_core(
                &query,
                &source,
                CheckLimits {
                    timeout: Some(Duration::ZERO),
                    cancellation: None
                },
            ),
            Ok(full),
            "{source}"
        );
        assert_eq!(
            session.checked_named_core(
                &query,
                &source,
                CheckLimits {
                    timeout: Some(Duration::from_secs(10)),
                    cancellation: None
                },
            ),
            Ok(vec!["same".to_owned(), "different".to_owned()]),
            "{source}"
        );
    }
}
