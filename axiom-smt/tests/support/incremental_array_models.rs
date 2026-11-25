use super::*;

#[test]
fn retained_array_proposals_are_activated_only_by_the_incremental_profile() {
    for flag in [
        None,
        Some("--competition"),
        Some("--competition=incremental"),
    ] {
        let options = arguments(flag.map(OsString::from)).unwrap();
        let mut session = Session::try_with_config(options.config).unwrap();
        let mut state = ProtocolState::for_input(&options);
        for (prefix, chosen) in [("", 7), ("(reset)", 3)] {
            if !prefix.is_empty() && flag == Some("--competition=incremental") {
                continue;
            }
            let source = format!(
                "{prefix}(set-logic QF_AUFLIA)(declare-fun a () (Array Int Int))(declare-fun x () Int)\
                 (push 1)(assert (= x {chosen}))(assert (= (select a 0) x))(check-sat)(pop 1)(check-sat)"
            );
            let mut reader = FormReader::new("test");
            reader.feed(source.as_bytes()).unwrap();
            reader.finish();
            let mut output = Vec::new();
            let mut had_error = false;
            assert!(matches!(
                drain(
                    &mut reader,
                    &mut session,
                    options.config,
                    &mut output,
                    &mut had_error,
                    &mut state,
                    None,
                )
                .unwrap(),
                Drain::Eof
            ));
            assert!(!had_error, "{flag:?}: {}", String::from_utf8_lossy(&output));
            assert_eq!(output, b"sat\nsat\n");
            let mut term = FormReader::new("inspection");
            term.feed(b"(get-value (x))").unwrap();
            term.finish();
            let ReadOutcome::Item(form) = term.next_form().unwrap() else {
                panic!("one inspection command");
            };
            let Some(Reply::Values(values)) = script_route::serve(
                &mut state.route,
                form,
                false,
                options.config.proof_mode,
                &CheckLimits::default(),
            ) else {
                panic!("a current internal model");
            };
            let expected = if flag == Some("--competition=incremental") {
                chosen
            } else {
                0
            };
            assert_eq!(values, [expected.to_string()], "{flag:?}");
        }
    }
}
