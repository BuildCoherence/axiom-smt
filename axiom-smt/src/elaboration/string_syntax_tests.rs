use super::*;
use crate::engine::ir::{IrError, StringRegLanKind};
use crate::reader::{FormReader, ReadOutcome};

fn elaborate_source(
    session: &mut Session,
    source: &str,
) -> Result<StringSyntaxCommit, InternalStringElaborationError> {
    let mut reader = FormReader::new("string-syntax.smt2");
    reader.feed(source.as_bytes()).unwrap();
    reader.finish();
    let ReadOutcome::Item(root) = reader.next_form().unwrap() else {
        panic!("expected one form")
    };
    elaborate_internal(session, root, Arc::from(source))
}

fn snapshot(
    session: &Session,
    commit: &StringSyntaxCommit,
) -> crate::engine::ir::StringSyntaxSnapshot {
    session
        .internal_string_syntax_snapshot(commit.root_syntax)
        .unwrap()
}

#[test]
fn string_syntax_preserves_raw_bytes_and_decodes_only_unicode_theory_escapes() {
    let mut session = Session::new();
    let fixtures: &[(&str, &[u32])] = &[
        (
            r#""a""b""#,
            &[u32::from(b'a'), u32::from(b'"'), u32::from(b'b')],
        ),
        (r#""A""#, &[0x41]),
        (r#""\u0041""#, &[0x41]),
        (r#""\u{41}""#, &[0x41]),
        (r#""\u{00041}""#, &[0x41]),
        (r#""\n""#, &[u32::from(b'\\'), u32::from(b'n')]),
        (r#""\u2CA""#, &[92, 117, 50, 67, 65]),
        (r#""\u2CXA""#, &[92, 117, 50, 67, 88, 65]),
        (r#""\u{ACG}""#, &[92, 117, 123, 65, 67, 71, 125]),
        (r#""\u{}""#, &[92, 117, 123, 125]),
        (r#""\u{30000}""#, &[92, 117, 123, 51, 48, 48, 48, 48, 125]),
        (r#""\u{0}""#, &[0]),
        (r#""\uD800""#, &[0xd800]),
        (r#""\u{2FFFF}""#, &[0x2ffff]),
    ];
    for (source, expected) in fixtures {
        let commit = elaborate_source(&mut session, source).unwrap();
        let snapshot = snapshot(&session, &commit);
        assert_eq!(snapshot.value.as_deref(), Some(*expected), "{source}");
        assert_eq!(snapshot.reconstruction(), *source);
        assert_eq!(snapshot.source_name.as_ref(), "string-syntax.smt2");
        assert_eq!(snapshot.context.owner(), session.identity());
        if *source == r#""a""b""# {
            assert!(snapshot
                .fragments
                .iter()
                .any(|fragment| matches!(fragment.kind, StringSyntaxFragmentKind::DoubledQuote)));
        }
        if *source == r#""\u0041""# {
            assert!(snapshot.fragments.iter().any(|fragment| matches!(
                fragment.kind,
                StringSyntaxFragmentKind::UnicodeFixed(0x41)
            )));
        }
        if *source == r#""\u{00041}""# {
            assert!(snapshot.fragments.iter().any(|fragment| matches!(
                fragment.kind,
                StringSyntaxFragmentKind::UnicodeBraced(0x41)
            )));
        }
    }
    let before = session.stats();
    let counts = session.internal_string_syntax_counts();
    let error = elaborate_source(&mut session, r#""é""#).unwrap_err();
    assert!(matches!(
        error,
        InternalStringElaborationError::Syntax(StringSyntaxError {
            kind: StringSyntaxErrorKind::InvalidStringCharacter,
            ..
        })
    ));
    assert_eq!(session.stats(), before);
    assert_eq!(session.internal_string_syntax_counts(), counts);
}

#[test]
fn singleton_char_spellings_share_value_not_syntax_identity() {
    let mut session = Session::new();
    let sources = [
        "(_ char #x41)",
        "(_ char #x041)",
        "(_ char #x00041)",
        r#""A""#,
    ];
    let mut commits = Vec::new();
    for source in sources {
        let commit = elaborate_source(&mut session, source).unwrap();
        assert_eq!(snapshot(&session, &commit).reconstruction(), source);
        commits.push(commit);
    }
    assert!(commits.iter().all(|commit| commit.root == commits[0].root));
    assert!(commits
        .windows(2)
        .all(|pair| pair[0].root_syntax != pair[1].root_syntax));
    for bad in [
        "(_ char)",
        "(_ char #x41 #x42)",
        "(_ char #x123456)",
        "(_ char symbol)",
        "(_ char #x30000)",
    ] {
        let before = session.internal_string_syntax_counts();
        assert!(elaborate_source(&mut session, bad).is_err(), "{bad}");
        assert_eq!(session.internal_string_syntax_counts(), before, "{bad}");
    }
}

#[test]
fn indexed_reglan_shape_errors_are_atomic() {
    let mut session = Session::new();
    elaborate_source(&mut session, r#"(str.to_re "x")"#).unwrap();
    let power_source = r#"((_ re.^ 18446744073709551616) (str.to_re "x"))"#;
    let power = elaborate_source(&mut session, power_source).unwrap();
    let power = snapshot(&session, &power);
    assert!(matches!(power.kind, StringRegLanKind::Power(_)));
    assert_eq!(power.indices[0].to_string(), "18446744073709551616");
    assert_eq!(power.reconstruction(), power_source);
    let loop_source = "((_ re.loop 3 2) re.none)";
    let repeated = elaborate_source(&mut session, loop_source).unwrap();
    let repeated = snapshot(&session, &repeated);
    assert!(matches!(repeated.kind, StringRegLanKind::Loop { .. }));
    assert_eq!(
        repeated
            .indices
            .iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>(),
        ["3", "2"]
    );
    assert_eq!(repeated.reconstruction(), loop_source);
    for bad in [
        "((_ re.^) re.none)",
        "((_ re.^ 1 2) re.none)",
        "((_ re.^ n) re.none)",
        "((_ re.^ -1) re.none)",
        "((_ re.^ 2))",
        "((_ re.^ 2) re.none re.none)",
        r#"((_ re.^ 2) "x")"#,
        "((_ re.^ 2) true)",
        "((_ re.loop 1) re.none)",
        "((_ re.loop 1 2 3) re.none)",
        "((_ other 1) re.none)",
    ] {
        let stats = session.stats();
        let counts = session.internal_string_syntax_counts();
        let generation = session.query_generation();
        assert!(elaborate_source(&mut session, bad).is_err(), "{bad}");
        assert_eq!(session.stats(), stats, "{bad}");
        assert_eq!(session.internal_string_syntax_counts(), counts, "{bad}");
        assert_eq!(session.query_generation(), generation, "{bad}");
    }

    let source = "((_ re.^ 01) re.none)";
    let mut reader = FormReader::new("string-syntax.smt2");
    reader.feed(source.as_bytes()).unwrap();
    reader.finish();
    let counts = session.internal_string_syntax_counts();
    assert!(reader.next_form().is_err());
    assert_eq!(session.internal_string_syntax_counts(), counts);
}

#[test]
fn string_syntax_occurrences_survive_push_pop_and_reconstruction() {
    let mut session = Session::new();
    let base = elaborate_source(&mut session, r#""A""#).unwrap();
    let base_snapshot = snapshot(&session, &base);
    session.push(1).unwrap();
    let pushed = elaborate_source(&mut session, r#""\u0041""#).unwrap();
    let pushed_snapshot = snapshot(&session, &pushed);
    session.pop(1).unwrap();
    session.push(1).unwrap();
    let reused = elaborate_source(&mut session, "(_ char #x041)").unwrap();
    let reused_snapshot = snapshot(&session, &reused);
    session.pop(1).unwrap();

    assert_eq!(base.root, pushed.root);
    assert_eq!(base.root, reused.root);
    assert_ne!(base.root_syntax, pushed.root_syntax);
    assert_ne!(base.root_syntax, reused.root_syntax);
    assert_ne!(pushed.root_syntax, reused.root_syntax);
    assert_eq!(
        base_snapshot.context.owner(),
        pushed_snapshot.context.owner()
    );
    assert_eq!(
        base_snapshot.context.owner(),
        reused_snapshot.context.owner()
    );
    assert!(base_snapshot.context.generation() < pushed_snapshot.context.generation());
    assert!(pushed_snapshot.context.generation() < reused_snapshot.context.generation());
    assert_eq!(
        session
            .internal_string_syntax_snapshot(base.root_syntax)
            .unwrap()
            .reconstruction(),
        r#""A""#
    );
    assert_eq!(
        session
            .internal_string_syntax_snapshot(pushed.root_syntax)
            .unwrap()
            .reconstruction(),
        r#""\u0041""#
    );
    assert_eq!(
        session
            .internal_string_syntax_snapshot(reused.root_syntax)
            .unwrap()
            .reconstruction(),
        "(_ char #x041)"
    );
}

#[test]
fn stale_or_foreign_preparations_do_not_install_internal_sorts() {
    let mut first = Session::new();
    let second = Session::new();
    let source = Arc::<str>::from(r#""A""#);
    let mut reader = FormReader::new("string-syntax.smt2");
    reader.feed(source.as_bytes()).unwrap();
    reader.finish();
    let ReadOutcome::Item(root) = reader.next_form().unwrap() else {
        panic!("expected one form")
    };
    let stale = prepare(
        root,
        SyntaxContext::new(first.identity(), first.query_generation()),
        Arc::clone(&source),
    )
    .unwrap();
    let foreign = prepare(
        root,
        SyntaxContext::new(second.identity(), second.query_generation()),
        source,
    )
    .unwrap();
    first.push(1).unwrap();
    let stats = first.stats();
    let counts = first.internal_string_syntax_counts();
    assert_eq!(
        first.commit_internal_string_syntax(stale),
        Err(InternalStringSyntaxError::StaleContext)
    );
    assert_eq!(
        first.commit_internal_string_syntax(foreign),
        Err(InternalStringSyntaxError::ForeignContext)
    );
    assert_eq!(first.stats(), stats);
    assert_eq!(first.internal_string_syntax_counts(), counts);
    assert_eq!(counts, (0, 0, 0, 0));
}

#[test]
fn internal_snapshots_reject_unknown_occurrence_ids() {
    let mut session = Session::new();
    let commit = elaborate_source(&mut session, "re.none").unwrap();
    let foreign = Session::new();
    assert_eq!(
        foreign
            .internal_string_syntax_snapshot(commit.root_syntax)
            .unwrap_err(),
        IrError::ForeignEpoch
    );
    let snapshot = snapshot(&session, &commit);
    assert!(matches!(snapshot.kind, StringRegLanKind::RegLanNone));
    assert_eq!(snapshot.sort, session.internal_string_sorts().unwrap().1);
}
