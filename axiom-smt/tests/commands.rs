use axiom_smt::check_control::StopReason;
use axiom_smt::command::{
    execute, AppliedCommand, CommandErrorKind, CommandOutcome, CommandOutcomeKind, CommandRequest,
    ExpectedStatus, InfoFlag, InfoSetting, OptionName, OptionSetting,
};
use axiom_smt::elaboration::elaborate;
use axiom_smt::query::CheckLimits;
use axiom_smt::reader::{ReadErrorKind, ReadOutcome, SExpr, SExprReader};
use axiom_smt::session::Session;
use axiom_smt::term::Operator;
use std::time::Duration;

fn form(text: &str) -> SExpr {
    let mut reader = SExprReader::new("commands.smt2");
    reader.feed(text.as_bytes()).unwrap();
    reader.finish();
    match reader.next_form().unwrap() {
        ReadOutcome::Item(form) => form,
        other => panic!("expected form, got {other:?}"),
    }
}

#[test]
fn public_named_core_rejections_preserve_native_unsat_result() {
    let mut session = Session::new();
    let falsity = session.bool_const(false).unwrap();
    session
        .assert(falsity, Some("contradiction".to_owned()))
        .unwrap();
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        axiom_smt::session::CheckStatus::Unsat
    );
    let generation = session.query_generation();
    for (text, expected) in [
        (
            "(get-unsat-core)",
            CommandErrorKind::UnsupportedCommand("get-unsat-core".to_owned()),
        ),
        (
            "(set-option :produce-unsat-cores true)",
            CommandErrorKind::UnsupportedOption(":produce-unsat-cores".to_owned()),
        ),
        (
            "(get-option :produce-unsat-cores)",
            CommandErrorKind::UnsupportedOption(":produce-unsat-cores".to_owned()),
        ),
    ] {
        let error = execute(&mut session, form(text), CheckLimits::default()).unwrap_err();
        assert_eq!(error.kind, expected);
        assert_eq!(session.query_generation(), generation);
        assert_eq!(
            session.check_status(),
            Some(axiom_smt::session::CheckStatus::Unsat)
        );
    }
}

#[test]
fn deep_valid_command_reaches_session_on_small_stack() {
    std::thread::Builder::new()
        .stack_size(64 * 1024)
        .spawn(|| {
            let depth = 5_000;
            let script = format!(
                "(assert {}true{})",
                "(not ".repeat(depth),
                ")".repeat(depth)
            );
            let mut session = Session::new();
            let before = session.query_generation();
            let accepted = execute(&mut session, form(&script), CheckLimits::default()).unwrap();
            assert!(matches!(
                accepted.kind,
                CommandOutcomeKind::Applied(AppliedCommand::Assert(_))
            ));
            assert_eq!((accepted.span.start, accepted.span.end), (0, script.len()));
            assert!(session.query_generation() > before);
            assert_eq!(session.assertions().count(), 1);
            assert_eq!(session.check_status(), None);
        })
        .unwrap()
        .join()
        .unwrap();
}

fn run(session: &mut Session, text: &str) -> CommandOutcome {
    execute(session, form(text), CheckLimits::default()).unwrap()
}

fn check(session: &mut Session, text: &str) -> axiom_smt::query::QuerySnapshot {
    let outcome = run(session, text);
    match outcome.kind {
        CommandOutcomeKind::Request(CommandRequest::Check(query)) => {
            query.snapshot().expect("ready check").clone()
        }
        other => panic!("expected check request, got {other:?}"),
    }
}

#[test]
fn located_commands_reach_native_terms_and_keep_original_named_source() {
    let mut session = Session::new();
    assert!(matches!(
        run(&mut session, "(set-logic QF_UF)").kind,
        CommandOutcomeKind::Request(CommandRequest::SetLogic(_))
    ));
    let sort = match run(&mut session, "(declare-sort S 0)").kind {
        CommandOutcomeKind::Applied(AppliedCommand::DeclareSort(sort)) => sort,
        other => panic!("expected sort, got {other:?}"),
    };
    run(&mut session, "(declare-const a S)");
    run(&mut session, "(declare-const b S)");
    run(&mut session, "(declare-const p Bool)");
    run(&mut session, "(declare-const q Bool)");
    run(&mut session, "(declare-fun f (S Bool) S)");
    run(
        &mut session,
        "(define-fun swap ((x S) (flag Bool)) S (ite flag x b))",
    );
    let assertion = "(assert (! (let ((x (f a p)) (y (swap b q))) (and (= (ite p x y) (f a p)) (distinct a b) (=> p (xor p q)))) :named goal))";
    let id = match run(&mut session, assertion).kind {
        CommandOutcomeKind::Applied(AppliedCommand::Assert(id)) => id,
        other => panic!("expected assertion, got {other:?}"),
    };
    let original = session.assertion(id).unwrap().clone();
    assert_eq!(original.original_name.as_deref(), Some("goal"));
    assert_eq!(
        original.source().unwrap().original.span.source.as_ref(),
        "commands.smt2"
    );
    let direct = elaborate(&mut session, form("(let ((x (f a p)) (y (swap b q))) (and (= (ite p x y) (f a p)) (distinct a b) (=> p (xor p q))))")).unwrap();
    assert_eq!(original.term, direct.term);
    assert_eq!(
        session.term_sort(original.term).unwrap(),
        session.bool_sort()
    );
    let snapshot = check(&mut session, "(check-sat)");
    let source = snapshot.assertion_source(id).unwrap();
    let axiom_smt::reader::SExprKind::List(items) = &source.original.kind else {
        panic!("expected root annotation")
    };
    assert_eq!(items.len(), 4);
    assert_eq!(source.term, direct.term);
    assert!(!source.bindings.is_empty());
    assert!(!source.expansions.is_empty());
    assert_eq!(snapshot.sort(sort).unwrap().name.as_deref(), Some("S"));
}

#[test]
fn defined_assumptions_preserve_submitted_identity_order_and_expansion_after_pop() {
    let mut session = Session::new();
    run(&mut session, "(declare-const p Bool)");
    run(&mut session, "(declare-const q Bool)");
    run(&mut session, "(push 1)");
    let definition = match run(&mut session, "(define-fun d () Bool (or p q))").kind {
        CommandOutcomeKind::Applied(AppliedCommand::DefineFun(id)) => id,
        other => panic!("expected definition, got {other:?}"),
    };
    let assertion = match run(&mut session, "(assert (! d :named witness))").kind {
        CommandOutcomeKind::Applied(AppliedCommand::Assert(id)) => id,
        other => panic!("expected assertion, got {other:?}"),
    };
    let one = check(&mut session, "(check-sat-assuming (d))");
    assert_eq!(one.assumptions().len(), 1);
    assert_eq!(
        one.assumption_source(0).unwrap().expansions[0]
            .definition
            .id,
        definition
    );
    assert_eq!(
        session.term(one.assumptions()[0].atom).unwrap().operator,
        Operator::Or
    );
    let ordered = check(&mut session, "(check-sat-assuming (d (not d) d))");
    assert_eq!(
        ordered.assertion_source(assertion).unwrap().expansions[0]
            .definition
            .id,
        definition
    );
    assert_eq!(ordered.assumptions().len(), 3);
    assert_eq!(ordered.assumptions()[0].atom, ordered.assumptions()[1].atom);
    assert_eq!(ordered.assumptions()[0].atom, ordered.assumptions()[2].atom);
    assert_eq!(
        ordered
            .assumptions()
            .iter()
            .map(|item| item.negated)
            .collect::<Vec<_>>(),
        [false, true, false]
    );
    for ordinal in 0..3 {
        let source = ordered.assumption_source(ordinal).unwrap();
        assert_eq!(source.expansions[0].definition.id, definition);
        assert_eq!(ordered.source_definition(definition).unwrap().name, "d");
        assert_eq!(source.original.span.source.as_ref(), "commands.smt2");
    }
    run(&mut session, "(pop 1)");
    assert!(session.lookup_definition("d").is_err());
    assert!(ordered.assumption_source(1).is_some());
    assert!(ordered.assertion_source(assertion).is_some());
    assert_eq!(
        ordered
            .source_definition(definition)
            .unwrap()
            .original
            .span
            .source
            .as_ref(),
        "commands.smt2"
    );
    run(&mut session, "(define-fun truth () Bool true)");
    let constant = check(&mut session, "(check-sat-assuming (truth (not truth)))");
    assert_eq!(
        session
            .term(constant.assumptions()[0].atom)
            .unwrap()
            .operator,
        Operator::BoolConst(true)
    );
    assert_eq!(constant.assumption_source(0).unwrap().expansions.len(), 1);
    let literal = session.lookup_declaration("p").unwrap();
    let identity = match run(&mut session, "(define-fun alias () Bool p)").kind {
        CommandOutcomeKind::Applied(AppliedCommand::DefineFun(id)) => id,
        other => panic!("expected definition, got {other:?}"),
    };
    let alias = check(&mut session, "(check-sat-assuming (alias))");
    assert_eq!(
        session.term(alias.assumptions()[0].atom).unwrap().operator,
        Operator::Apply(literal)
    );
    assert_eq!(
        alias.assumption_source(0).unwrap().expansions[0]
            .definition
            .id,
        identity
    );
}

#[test]
fn errors_keep_session_and_term_storage_identical_then_allow_recovery() {
    let mut session = Session::new();
    run(&mut session, "(declare-sort S 0)");
    run(&mut session, "(declare-const a S)");
    run(&mut session, "(declare-const p Bool)");
    run(&mut session, "(declare-const q Bool)");
    run(&mut session, "(declare-fun f (S) S)");
    run(&mut session, "(define-fun parameterized ((x Bool)) Bool x)");
    run(&mut session, "(define-fun nonboolean () S a)");
    let previous = check(&mut session, "(check-sat)");
    for bad in [
        "(set-logic QF_LIA)",
        "(declare-sort T 1)",
        "(declare-sort T -1)",
        "(declare-const x (Array S S))",
        "(declare-const p Bool)",
        "(declare-const z Missing)",
        "(declare-fun bad (S Missing) S)",
        "(define-fun bad ((x Missing)) S x)",
        "(assert (f a))",
        "(assert (and p))",
        "(assert (forall ((x S)) p))",
        "(assert ((_ f 0) a))",
        "(assert ((as f S) a))",
        "(assert (! (not p) :named x :pattern (p)))",
        "(check-sat-assuming (p (or p q)))",
        "(check-sat-assuming (p a))",
        "(check-sat-assuming (true))",
        "(check-sat-assuming (parameterized))",
        "(check-sat-assuming (nonboolean))",
        "(get-value ((not p) (nope a)))",
        "(pop 1)",
        "(set-option :global-declarations true)",
        "(set-option :produce-proofs true)",
        "(get-proof)",
    ] {
        let before = session.stats();
        let generation = session.query_generation();
        let failure = execute(&mut session, form(bad), CheckLimits::default()).unwrap_err();
        assert_eq!(failure.source.source.as_ref(), "commands.smt2", "{bad}");
        assert!(failure.span.end > failure.span.start, "{bad}");
        assert!(failure.command.is_some(), "{bad}");
        assert_eq!(session.stats(), before, "{bad}: {failure:?}");
        assert_eq!(session.query_generation(), generation, "{bad}");
        session.ensure_current_query(&previous).unwrap();
    }
    let next = check(&mut session, "(check-sat-assuming (p (not q) p))");
    assert_eq!(next.assumptions().len(), 3);
}

#[test]
fn options_metadata_and_result_commands_are_typed_requests_without_status() {
    let mut session = Session::new();
    let original = session.stats();
    for (source, matches_request) in [
        (
            "(set-option :print-success true)",
            matches_print_success as fn(&CommandRequest) -> bool,
        ),
        ("(set-option :produce-models false)", matches_produce_models),
        ("(set-option :timeout 125)", matches_timeout),
        (
            "(set-option :global-declarations false)",
            matches_global_false,
        ),
        ("(get-option :produce-models)", matches_get_produce_models),
        ("(get-info :name)", matches_name),
        ("(get-info :version)", matches_version),
        ("(get-info :reason-unknown)", matches_reason),
        ("(get-info :all-statistics)", matches_all_statistics),
        ("(set-info :smt-lib-version 2.6)", matches_version_metadata),
        (
            "(set-info :source |generated fixture|)",
            matches_source_metadata,
        ),
        (
            "(set-info :category \"industrial\")",
            matches_category_metadata,
        ),
        (
            "(set-info :category \"academic\")",
            matches_other_category_metadata,
        ),
        ("(set-info :license \"MIT\")", matches_license_metadata),
        ("(set-info :status unsat)", matches_status_metadata),
        ("(get-model)", matches_get_model),
        ("(exit)", matches_exit),
    ] {
        let outcome = run(&mut session, source);
        let CommandOutcomeKind::Request(request) = outcome.kind else {
            panic!("expected request: {source}")
        };
        assert!(matches_request(&request), "{source}: {request:?}");
        assert_eq!(session.stats(), original, "{source}");
        assert_eq!(session.query_generation(), 0, "{source}");
    }
    run(&mut session, "(declare-const p Bool)");
    let query = check(&mut session, "(check-sat)");
    let generation = session.query_generation();
    let outcome = run(&mut session, "(get-value ((not p)))");
    let CommandOutcomeKind::Request(CommandRequest::GetValue(terms)) = outcome.kind else {
        panic!("expected get-value")
    };
    assert_eq!(terms.len(), 1);
    assert_eq!(session.term(terms[0].term).unwrap().operator, Operator::Not);
    assert_eq!(session.query_generation(), generation);
    session.ensure_current_query(&query).unwrap();
}

fn matches_print_success(value: &CommandRequest) -> bool {
    matches!(
        value,
        CommandRequest::SetOption(OptionSetting::PrintSuccess(true))
    )
}
fn matches_produce_models(value: &CommandRequest) -> bool {
    matches!(
        value,
        CommandRequest::SetOption(OptionSetting::ProduceModels(false))
    )
}
fn matches_timeout(value: &CommandRequest) -> bool {
    matches!(
        value,
        CommandRequest::SetOption(OptionSetting::TimeoutMillis(125))
    )
}
fn matches_global_false(value: &CommandRequest) -> bool {
    matches!(
        value,
        CommandRequest::SetOption(OptionSetting::GlobalDeclarationsFalse)
    )
}
fn matches_get_produce_models(value: &CommandRequest) -> bool {
    matches!(value, CommandRequest::GetOption(OptionName::ProduceModels))
}
fn matches_name(value: &CommandRequest) -> bool {
    matches!(value, CommandRequest::GetInfo(InfoFlag::Name))
}
fn matches_version(value: &CommandRequest) -> bool {
    matches!(value, CommandRequest::GetInfo(InfoFlag::Version))
}
fn matches_reason(value: &CommandRequest) -> bool {
    matches!(value, CommandRequest::GetInfo(InfoFlag::ReasonUnknown))
}
fn matches_all_statistics(value: &CommandRequest) -> bool {
    matches!(value, CommandRequest::GetInfo(InfoFlag::AllStatistics))
}
fn matches_version_metadata(value: &CommandRequest) -> bool {
    matches!(value, CommandRequest::SetInfo(InfoSetting::SmtLibVersion(text)) if text == "2.6")
}
fn matches_source_metadata(value: &CommandRequest) -> bool {
    matches!(value, CommandRequest::SetInfo(InfoSetting::Source(text)) if text == "generated fixture")
}
fn matches_category_metadata(value: &CommandRequest) -> bool {
    matches!(value, CommandRequest::SetInfo(InfoSetting::Category(text)) if text == "industrial")
}
fn matches_other_category_metadata(value: &CommandRequest) -> bool {
    matches!(value, CommandRequest::SetInfo(InfoSetting::Category(text)) if text == "academic")
}
fn matches_license_metadata(value: &CommandRequest) -> bool {
    matches!(value, CommandRequest::SetInfo(InfoSetting::License(text)) if text == "MIT")
}
fn matches_status_metadata(value: &CommandRequest) -> bool {
    matches!(
        value,
        CommandRequest::SetInfo(InfoSetting::Status(ExpectedStatus::Unsat))
    )
}
fn matches_get_model(value: &CommandRequest) -> bool {
    matches!(value, CommandRequest::GetModel)
}
fn matches_exit(value: &CommandRequest) -> bool {
    matches!(value, CommandRequest::Exit)
}

#[test]
fn incomplete_command_waits_for_eof_then_reports_reader_location() {
    let mut reader = SExprReader::new("partial.smt2");
    reader.feed(b"(assert (and true").unwrap();
    assert_eq!(reader.next_form().unwrap(), ReadOutcome::NeedMore);
    reader.finish();
    let failure = reader.next_form().unwrap_err();
    assert_eq!(failure.kind, ReadErrorKind::UnterminatedList);
    assert_eq!(failure.span.source.as_ref(), "partial.smt2");
}

#[test]
fn check_requests_retain_the_supplied_per_check_limits() {
    let mut session = Session::new();
    run(&mut session, "(declare-const p Bool)");
    for source in ["(check-sat)", "(check-sat-assuming (p))"] {
        let limits = CheckLimits {
            timeout: Some(Duration::from_millis(47)),
            cancellation: None,
        };
        let outcome = execute(&mut session, form(source), limits).unwrap();
        let CommandOutcomeKind::Request(CommandRequest::Check(query)) = outcome.kind else {
            panic!("expected check request");
        };
        assert_eq!(
            query.snapshot().unwrap().limits().timeout,
            Some(Duration::from_millis(47))
        );
    }
}

#[test]
fn stopped_textual_assumptions_roll_back_terms_but_keep_check_admission() {
    let mut session = Session::new();
    run(&mut session, "(declare-const p Bool)");
    let prior = check(&mut session, "(check-sat)");
    let before = session.stats().storage.live_terms;
    let source = "(check-sat-assuming ((not p)))";
    let outcome = execute(
        &mut session,
        form(source),
        CheckLimits {
            timeout: Some(Duration::ZERO),
            cancellation: None,
        },
    )
    .unwrap();
    assert_eq!((outcome.span.start, outcome.span.end), (0, source.len()));
    let CommandOutcomeKind::Request(CommandRequest::Check(prepared)) = outcome.kind else {
        panic!("expected check request")
    };
    assert_eq!(prepared.stop_reason(), Some(StopReason::TimedOut));
    assert!(prepared.snapshot().is_none());
    assert_eq!(session.stats().storage.live_terms, before);
    session.ensure_current_prepared_check(&prepared).unwrap();
    assert_eq!(
        session.ensure_current_query(&prior),
        Err(axiom_smt::session::SessionError::StaleQuery)
    );

    let generation = session.query_generation();
    let malformed = execute(
        &mut session,
        form("(check-sat-assuming ((not true)))"),
        CheckLimits::default(),
    )
    .unwrap_err();
    assert_eq!(malformed.command.as_deref(), Some("check-sat-assuming"));
    assert_eq!(session.query_generation(), generation);
    session.ensure_current_prepared_check(&prepared).unwrap();
}

#[test]
fn malformed_nested_list_keeps_whole_command_and_offending_span() {
    let mut session = Session::new();
    let source = "(declare-fun f Bool Bool)";
    let failure = execute(&mut session, form(source), CheckLimits::default()).unwrap_err();
    assert_eq!(
        (failure.source.start, failure.source.end),
        (0, source.len())
    );
    assert_eq!((failure.span.start, failure.span.end), (15, 19));
    assert_eq!(failure.command.as_deref(), Some("declare-fun"));
}

#[test]
fn very_deep_command_is_accepted_without_recursion() {
    let mut session = Session::new();
    let source = format!(
        "(assert {}true{})",
        "(not ".repeat(10_000),
        ")".repeat(10_000)
    );
    let accepted = execute(&mut session, form(&source), CheckLimits::default()).unwrap();
    assert!(matches!(
        accepted.kind,
        CommandOutcomeKind::Applied(AppliedCommand::Assert(_))
    ));
    assert_eq!((accepted.span.start, accepted.span.end), (0, source.len()));
    assert_eq!(session.assertions().count(), 1);
}

#[test]
fn retired_names_and_duplicate_named_assertions_are_rejected_atomically() {
    let mut session = Session::new();
    run(&mut session, "(declare-const p Bool)");
    run(&mut session, "(assert (! p :named label))");
    let before = session.stats();
    let error = execute(
        &mut session,
        form("(assert (! (not p) :named label))"),
        CheckLimits::default(),
    )
    .unwrap_err();
    assert!(matches!(error.kind, CommandErrorKind::DuplicateName(_)));
    assert_eq!(session.stats(), before);
    run(&mut session, "(push 1)");
    run(&mut session, "(declare-const temporary Bool)");
    run(&mut session, "(pop 1)");
    let before = session.stats();
    let error = execute(
        &mut session,
        form("(assert temporary)"),
        CheckLimits::default(),
    )
    .unwrap_err();
    assert!(matches!(error.kind, CommandErrorKind::Elaborate(_)));
    assert_eq!(session.stats(), before);
    let error = execute(
        &mut session,
        form("(check-sat-assuming (temporary))"),
        CheckLimits::default(),
    )
    .unwrap_err();
    assert!(matches!(error.kind, CommandErrorKind::Elaborate(_)));
    assert_eq!(session.stats(), before);
}

#[test]
fn zero_arity_sort_aliases_resolve_to_existing_sorts() {
    let mut session = Session::new();
    run(&mut session, "(declare-sort U 0)");
    let target = session.lookup_sort("U").unwrap();
    let before = session.stats();
    assert!(matches!(
        run(&mut session, "(define-sort |Alias U| () U)").kind,
        CommandOutcomeKind::Applied(AppliedCommand::DefineSort(sort)) if sort == target
    ));
    run(&mut session, "(define-sort A () |Alias U|)");
    run(&mut session, "(define-sort Flag () Bool)");
    assert_eq!(session.stats(), before);
    assert_eq!(session.lookup_sort("A"), Ok(target));
    assert_eq!(session.lookup_sort("Flag"), Ok(session.bool_sort()));
    run(&mut session, "(declare-const a A)");
    run(&mut session, "(declare-fun f (A Flag) |Alias U|)");
    run(&mut session, "(define-fun id ((x A)) |Alias U| x)");
    run(&mut session, "(define-fun truth () Flag true)");
    run(&mut session, "(define-fun A () Flag true)");
    run(&mut session, "(assert A)");
    run(&mut session, "(assert (= (id a) (f a truth)))");
    let snapshot = check(&mut session, "(check-sat)");
    assert_eq!(snapshot.live_sorts().len(), 1);
    assert_eq!(snapshot.live_sorts().next().unwrap().0, target);
    assert_eq!(snapshot.sort(target).unwrap().name.as_deref(), Some("U"));
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        axiom_smt::session::CheckStatus::Sat
    );
    run(&mut session, "(assert (not (= (id a) a)))");
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        axiom_smt::session::CheckStatus::Unsat
    );
}

#[test]
fn sort_alias_scopes_reject_shadowing_and_allow_reuse_after_pop() {
    let mut session = Session::new();
    session.set_global_declarations(false).unwrap();
    run(&mut session, "(declare-sort U 0)");
    run(&mut session, "(define-sort Base () U)");
    let target = session.lookup_sort("U").unwrap();
    run(&mut session, "(declare-const a Base)");
    run(&mut session, "(push 1)");
    run(&mut session, "(define-sort Local () Base)");
    run(&mut session, "(push 1)");
    for source in [
        "(define-sort Local () Bool)",
        "(define-sort Base () Bool)",
        "(define-sort U () Bool)",
        "(define-sort Bool () U)",
        "(declare-sort Local 0)",
    ] {
        let stats = session.stats();
        let generation = session.query_generation();
        let failure = execute(&mut session, form(source), CheckLimits::default()).unwrap_err();
        assert!(
            matches!(
                failure.kind,
                CommandErrorKind::Session(axiom_smt::session::SessionError::DuplicateSort(_))
            ),
            "{source}: {failure:?}"
        );
        assert_eq!(session.stats(), stats);
        assert_eq!(session.query_generation(), generation);
    }
    run(&mut session, "(define-sort Nested () Local)");
    assert!(session.set_global_declarations(true).is_err());
    run(&mut session, "(pop 1)");
    assert!(session.lookup_sort("Nested").is_err());
    assert_eq!(session.lookup_sort("Local"), Ok(target));
    run(&mut session, "(pop 1)");
    assert!(session.lookup_sort("Local").is_err());
    assert_eq!(session.lookup_sort("Base"), Ok(target));
    run(&mut session, "(assert (= a a))");
    run(&mut session, "(define-sort Local () Bool)");
    assert_eq!(session.lookup_sort("Local"), Ok(session.bool_sort()));
    for reset in ["(reset-assertions)", "(reset)"] {
        run(&mut session, reset);
        for name in ["U", "Base", "Local"] {
            assert!(session.lookup_sort(name).is_err(), "{reset}: {name}");
        }
        run(&mut session, "(define-sort Local () Bool)");
    }
}

#[test]
fn rejected_sort_aliases_preserve_committed_result_and_names() {
    let mut session = Session::new();
    run(&mut session, "(declare-sort U 0)");
    run(&mut session, "(define-sort A () U)");
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        axiom_smt::session::CheckStatus::Sat
    );
    let target = session.lookup_sort("U").unwrap();
    for (source, expected) in [
        (
            "(define-sort Fresh (T) T)",
            CommandErrorKind::UnsupportedSortArity(1),
        ),
        (
            "(define-sort Fresh (T S) U)",
            CommandErrorKind::UnsupportedSortArity(2),
        ),
        (
            "(define-sort Fresh () Missing)",
            CommandErrorKind::Session(axiom_smt::session::SessionError::UnknownSort(
                "Missing".to_owned(),
            )),
        ),
        (
            "(define-sort Fresh () Fresh)",
            CommandErrorKind::Session(axiom_smt::session::SessionError::UnknownSort(
                "Fresh".to_owned(),
            )),
        ),
        ("(define-sort Fresh T U)", CommandErrorKind::Malformed),
        (
            "(define-sort Fresh () (Array U U))",
            CommandErrorKind::Malformed,
        ),
        ("(define-sort Fresh ())", CommandErrorKind::Malformed),
        (
            "(define-sort A () Bool)",
            CommandErrorKind::Session(axiom_smt::session::SessionError::DuplicateSort(
                "A".to_owned(),
            )),
        ),
        (
            "(set-option :global-declarations true)",
            CommandErrorKind::UnsupportedOption(":global-declarations true".to_owned()),
        ),
    ] {
        let stats = session.stats();
        let generation = session.query_generation();
        let failure = execute(&mut session, form(source), CheckLimits::default()).unwrap_err();
        assert_eq!(failure.kind, expected, "{source}");
        assert_eq!(
            failure.command.as_deref(),
            Some(if source.starts_with("(set-option") {
                "set-option"
            } else {
                "define-sort"
            })
        );
        assert_eq!(failure.source.source.as_ref(), "commands.smt2");
        assert!(failure.span.end > failure.span.start);
        assert_eq!(session.stats(), stats, "{source}");
        assert_eq!(session.query_generation(), generation, "{source}");
        assert_eq!(
            session.check_status(),
            Some(axiom_smt::session::CheckStatus::Sat)
        );
        assert_eq!(session.lookup_sort("A"), Ok(target));
        assert!(session.lookup_sort("Fresh").is_err());
    }
    run(&mut session, "(define-sort Fresh () A)");
    assert_eq!(session.lookup_sort("Fresh"), Ok(target));
    assert_eq!(session.check_status(), None);
}
