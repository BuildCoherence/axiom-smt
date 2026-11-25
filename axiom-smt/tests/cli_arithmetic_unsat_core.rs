use std::io::{ErrorKind, Write};
use std::process::{Command, Output, Stdio};

/// Every solver child has its own hard bound and inherits the suite's address-space limit.
fn transcript(script: &str, args: &[&str]) -> Output {
    let mut child = Command::new("timeout")
        .args(["-s", "9", "30", env!("CARGO_BIN_EXE_axiom-smt")])
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    if let Err(error) = child.stdin.take().unwrap().write_all(script.as_bytes()) {
        assert_eq!(error.kind(), ErrorKind::BrokenPipe, "{error}");
    }
    let output = child.wait_with_output().unwrap();
    assert!(
        matches!(output.status.code(), Some(0 | 1)),
        "a timeout, signal or panic is not a protocol refusal: {output:?}"
    );
    output
}

#[cfg(feature = "certify")]
mod checked {
    use super::transcript;
    use axiom_smt::reader::{ReadOutcome, SExpr, SExprKind, SExprReader};

    const OPTION: &str = "(set-option :print-success false)(set-option :produce-unsat-cores true)";
    const LOGICS: [(&str, &str); 4] = [
        ("QF_LRA", "Real"),
        ("QF_RDL", "Real"),
        ("QF_LIA", "Int"),
        ("QF_IDL", "Int"),
    ];

    fn forms(source: &str) -> Vec<SExpr> {
        let mut reader = SExprReader::new("arithmetic-core.smt2");
        reader.feed(source.as_bytes()).unwrap();
        reader.finish();
        let mut result = Vec::new();
        while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
            result.push(form);
        }
        result
    }

    fn atom(form: &SExpr) -> Option<&str> {
        match &form.kind {
            SExprKind::Atom(token) => Some(&token.text),
            SExprKind::List(_) => None,
        }
    }

    fn head(form: &SExpr) -> Option<&str> {
        let SExprKind::List(items) = &form.kind else {
            return None;
        };
        items.first().and_then(atom)
    }

    fn top_name(form: &SExpr) -> Option<&str> {
        let SExprKind::List(command) = &form.kind else {
            return None;
        };
        if head(form) != Some("assert") {
            return None;
        }
        let SExprKind::List(annotation) = &command.get(1)?.kind else {
            return None;
        };
        if annotation.first().and_then(atom) != Some("!") {
            return None;
        }
        annotation.get(2..)?.windows(2).find_map(|pair| {
            if atom(&pair[0]) == Some(":named") {
                atom(&pair[1])
            } else {
                None
            }
        })
    }

    fn core_names(core: &str) -> Vec<String> {
        let parsed = forms(core);
        let [form] = parsed.as_slice() else {
            panic!("one core response: {core}");
        };
        let SExprKind::List(items) = &form.kind else {
            panic!("a core is a list: {core}");
        };
        items
            .iter()
            .map(|item| atom(item).expect("a core contains symbols").to_owned())
            .collect()
    }

    fn successful(script: &str, args: &[&str]) -> String {
        let result = transcript(script, args);
        assert!(result.status.success(), "{script}: {result:?}");
        assert!(result.stderr.is_empty(), "{script}: {result:?}");
        String::from_utf8(result.stdout).unwrap()
    }

    /// Replays the returned subset with the original declarations, definitions, background and
    /// annotations. Keeping the annotations matters when an assertion also binds a named term.
    fn assert_core_refutes(live: &str, core: &str) {
        let names = core_names(core);
        let available: Vec<_> = forms(live)
            .iter()
            .filter_map(top_name)
            .map(str::to_owned)
            .collect();
        for name in &names {
            assert!(available.contains(name), "foreign core name {name}: {core}");
        }
        let mut replay = String::from("(set-option :print-success false)");
        for form in forms(live) {
            if top_name(&form).is_some_and(|name| !names.iter().any(|kept| kept == name)) {
                continue;
            }
            replay.push_str(&live[form.span.start..form.span.end]);
        }
        replay.push_str("(check-sat)");
        assert_eq!(successful(&replay, &["--competition"]), "unsat\n", "{core}");
    }

    fn difference_problem(logic: &str, sort: &str) -> String {
        format!(
            "(set-logic {logic})(declare-fun x () {sort})(declare-fun y () {sort})\
             (assert (! (> (- x y) 2) :named lower))\
             (assert (! (< (- x y) 1) :named upper))\
             (assert (! (= x x) :named spare))"
        )
    }

    #[test]
    fn uf_linear_cores_publish_and_replay_in_all_protocols() {
        for (logic, sort) in [("QF_UFLIA", "Int"), ("QF_UFLRA", "Real")] {
            let live = format!(
                "(set-logic {logic})(declare-fun x () {sort})(declare-fun y () {sort})\
                 (declare-fun f ({sort}) {sort})\
                 (assert (! (= x y) :named equal))\
                 (assert (! (> (+ (f x) (* 2 (f y))) 3) :named lower))\
                 (assert (! (<= (f x) 1) :named upper))\
                 (assert (! true :named spare))"
            );
            for args in [
                vec![],
                vec!["--competition"],
                vec!["--competition=unsat-core"],
            ] {
                assert_eq!(
                    successful(
                        &format!("{OPTION}{live}(check-sat)(get-unsat-core)(exit)"),
                        &args,
                    ),
                    "unsat\n(equal lower upper)\n",
                    "{logic} {args:?}"
                );
            }
            assert_core_refutes(&live, "(equal lower upper)");
        }
    }

    #[test]
    fn uf_difference_cores_publish_strict_cycles_in_all_protocols() {
        let live = "(set-logic QF_UFIDL)(declare-fun x () Int)(declare-fun y () Int)\
                    (assert (! (< (- x y) 0) :named a))\
                    (assert (! (< (- y x) 0) :named b))\
                    (assert (! true :named spare))";
        for args in [
            vec![],
            vec!["--competition"],
            vec!["--competition=unsat-core"],
        ] {
            assert_eq!(
                successful(
                    &format!("{OPTION}{live}(check-sat)(get-unsat-core)(exit)"),
                    &args,
                ),
                "unsat\n(a b)\n",
                "{args:?}"
            );
        }
        assert_core_refutes(live, "(a b)");
    }

    #[test]
    fn uf_linear_core_authority_expires_on_refused_checks_and_zero_level_changes() {
        for (logic, sort) in [("QF_UFLIA", "Int"), ("QF_UFLRA", "Real")] {
            let live = difference_problem(logic, sort);
            for command in [
                "(check-sat-assuming ())",
                "(set-logic QF_UFLIA)",
                "(reset 1)",
                "(push 0)",
                "(pop 0)",
            ] {
                let result = transcript(
                    &format!("{OPTION}{live}(check-sat)(get-unsat-core){command}(get-unsat-core)"),
                    &[],
                );
                let output = String::from_utf8(result.stdout).unwrap();
                assert!(!result.status.success(), "{logic} {command}: {output}");
                assert!(output.starts_with("unsat\n(lower upper)\n"), "{output}");
                assert_eq!(output.matches("(lower upper)").count(), 1, "{output}");
                assert!(output.contains("(error"), "{output}");
            }
        }
    }

    #[test]
    fn all_four_logics_enable_before_logic_and_print_a_replayable_core() {
        for (logic, sort) in LOGICS {
            let live = difference_problem(logic, sort);
            for args in [vec![], vec!["--competition"]] {
                let output = successful(
                    &format!(
                        "{OPTION}(get-option :produce-unsat-cores){live}\
                         (check-sat)(get-unsat-core)(get-unsat-core)"
                    ),
                    &args,
                );
                assert_eq!(
                    output, "true\nunsat\n(lower upper)\n(lower upper)\n",
                    "{logic} {args:?}"
                );
            }
            assert_core_refutes(&live, "(lower upper)");
        }
    }

    #[test]
    fn all_four_logics_answer_the_unsat_core_competition_track() {
        for (logic, sort) in LOGICS {
            let live = difference_problem(logic, sort);
            let output = successful(
                &format!("{OPTION}{live}(check-sat)(get-unsat-core)(exit)"),
                &["--competition=unsat-core"],
            );
            assert_eq!(output, "unsat\n(lower upper)\n", "{logic}");
            assert_core_refutes(&live, "(lower upper)");
        }
    }

    #[test]
    fn integer_cores_require_integer_refutations_not_only_real_conflicts() {
        for (live, core) in [
            (
                "(set-logic QF_LIA)(declare-fun x () Int)\
                 (assert (! (= (* 2 x) 1) :named odd))(assert (! true :named spare))",
                "(odd)",
            ),
            (
                "(set-logic QF_IDL)(declare-fun x () Int)(declare-fun y () Int)\
                 (assert (! (> (- x y) 0) :named lower))\
                 (assert (! (< (- x y) 1) :named upper))(assert (! true :named spare))",
                "(lower upper)",
            ),
        ] {
            for args in [vec![], vec!["--competition=unsat-core"]] {
                assert_eq!(
                    successful(
                        &format!("{OPTION}{live}(check-sat)(get-unsat-core)(exit)"),
                        &args,
                    ),
                    format!("unsat\n{core}\n")
                );
                assert_core_refutes(live, core);
            }
        }
    }

    #[test]
    fn unnamed_background_is_retained_and_can_make_the_named_core_empty() {
        for (logic, sort) in LOGICS {
            for (background, named, expected) in [
                (
                    "(assert (> (- x y) 2))",
                    "(assert (! (< (- x y) 1) :named upper))(assert (! true :named spare))",
                    "(upper)",
                ),
                (
                    "(assert (> (- x y) 2))(assert (< (- x y) 1))",
                    "(assert (! true :named spare))",
                    "()",
                ),
            ] {
                let live = format!(
                    "(set-logic {logic})(declare-const x {sort})(declare-const y {sort})\
                     {background}{named}"
                );
                assert_eq!(
                    successful(&format!("{OPTION}{live}(check-sat)(get-unsat-core)"), &[],),
                    format!("unsat\n{expected}\n"),
                    "{logic}"
                );
                assert_core_refutes(&live, expected);
            }
        }
    }

    #[test]
    fn nested_aliases_protect_and_print_the_outer_owner_with_original_quoting() {
        let live = "(set-logic QF_LIA)(declare-const x Int)\
            (assert (! (or true (! (= x 0) :named |alias|)) :named |outer owner|))\
            (assert (! alias :named yes))(assert (! (not |alias|) :named no))\
            (assert (! true :named spare))";
        let output = successful(&format!("{OPTION}{live}(check-sat)(get-unsat-core)"), &[]);
        assert_eq!(output, "unsat\n(|outer owner| yes no)\n");
        assert_core_refutes(live, "(|outer owner| yes no)");
    }

    #[test]
    fn named_definition_bodies_use_the_full_checked_fallback() {
        let live = "(set-logic QF_LIA)\
            (define-fun f ((p Int)) Int (! 7 :named N))\
            (assert (! (< N 0) :named contradiction))(assert (! true :named spare))";
        assert_eq!(
            successful(&format!("{OPTION}{live}(check-sat)(get-unsat-core)"), &[],),
            "unsat\n(contradiction spare)\n"
        );
        assert_core_refutes(live, "(contradiction spare)");
    }

    #[test]
    fn malformed_core_request_preserves_the_current_core_and_competition_stops() {
        let live = difference_problem("QF_LRA", "Real");
        let script = format!("{OPTION}{live}(check-sat)(get-unsat-core extra)(get-unsat-core)");
        for args in [vec![], vec!["--competition"]] {
            let result = transcript(&script, &args);
            assert!(!result.status.success(), "{args:?}: {result:?}");
            assert!(result.stderr.is_empty(), "{result:?}");
            let output = String::from_utf8(result.stdout).unwrap();
            let lines: Vec<_> = output.lines().collect();
            assert_eq!(lines[0], "unsat", "{output}");
            assert!(lines[1].starts_with("(error "), "{output}");
            if args.is_empty() {
                assert_eq!(lines.len(), 3, "{output}");
                assert_eq!(lines[2], "(lower upper)");
                assert_core_refutes(&live, lines[2]);
            } else {
                assert_eq!(lines, ["unsat", "(error \"command failed\")"], "{output}");
            }
        }
    }

    #[test]
    fn assertions_and_declarations_invalidate_the_previous_core_until_a_new_check() {
        for change in [
            "(assert (! true :named later))",
            "(declare-const fresh Real)",
            "(define-fun fresh () Real 0)",
        ] {
            let live = difference_problem("QF_LRA", "Real");
            let script =
                format!("{OPTION}{live}(check-sat)(get-unsat-core){change}(get-unsat-core)");
            let result = transcript(&script, &[]);
            assert!(!result.status.success(), "{change}: {result:?}");
            assert!(result.stderr.is_empty(), "{result:?}");
            let output = String::from_utf8(result.stdout).unwrap();
            assert!(
                output.starts_with("unsat\n(lower upper)\n(error "),
                "{output}"
            );
            assert_eq!(output.lines().count(), 3, "no stale names: {output}");
            let rechecked = successful(
                &format!("{OPTION}{live}(check-sat){change}(check-sat)(get-unsat-core)"),
                &[],
            );
            assert_eq!(rechecked, "unsat\nunsat\n(lower upper)\n");
        }
    }

    #[test]
    fn sat_unknown_and_reset_cannot_expose_an_earlier_unsat_core() {
        let old = difference_problem("QF_LRA", "Real");
        for (tail, statuses) in [
            (
                "(reset)(set-option :print-success false)\
                 (set-option :produce-unsat-cores true)(set-logic QF_LRA)\
                 (declare-const x Real)(assert (! (> x 0) :named only))\
                 (check-sat)(get-unsat-core)",
                "unsat\n(lower upper)\nsat\n",
            ),
            (
                "(assert (> (* x x) 1))(check-sat)(get-unsat-core)",
                "unsat\n(lower upper)\nunknown\n",
            ),
            ("(reset)(get-unsat-core)", "unsat\n(lower upper)\n"),
        ] {
            let result = transcript(
                &format!("{OPTION}{old}(check-sat)(get-unsat-core){tail}"),
                &[],
            );
            assert!(!result.status.success(), "{tail}: {result:?}");
            assert!(result.stderr.is_empty(), "{result:?}");
            let output = String::from_utf8(result.stdout).unwrap();
            assert!(output.starts_with(statuses), "{output}");
            let suffix = &output[statuses.len()..];
            assert!(suffix.starts_with("(error "), "no current core: {output}");
            assert_eq!(suffix.lines().count(), 1, "{output}");
        }
    }

    #[test]
    fn an_option_disabled_or_enabled_after_logic_does_not_enable_a_route_core() {
        let live = difference_problem("QF_LRA", "Real");
        for script in [
            format!("{live}(check-sat)(get-unsat-core)"),
            format!("(set-option :produce-unsat-cores false){live}(check-sat)(get-unsat-core)"),
            format!("{live}(set-option :produce-unsat-cores true)(check-sat)(get-unsat-core)"),
        ] {
            let result = transcript(&script, &[]);
            assert!(!result.status.success(), "{result:?}");
            assert!(result.stderr.is_empty(), "{result:?}");
            let output = String::from_utf8(result.stdout).unwrap();
            assert!(output.contains("(error "), "{output}");
            assert!(!output.contains("(lower upper)"), "{output}");
        }
    }
}

#[cfg(not(feature = "certify"))]
#[test]
fn a_default_build_keeps_arithmetic_core_options_and_commands_unsupported() {
    for (logic, sort) in [
        ("QF_LRA", "Real"),
        ("QF_RDL", "Real"),
        ("QF_LIA", "Int"),
        ("QF_IDL", "Int"),
    ] {
        let script = format!(
            "(set-option :produce-unsat-cores true)(get-option :produce-unsat-cores)\
             (set-logic {logic})(declare-const x {sort})\
             (assert (! (> x 1) :named a))(assert (! (< x 0) :named b))\
             (check-sat)(get-unsat-core)"
        );
        let result = transcript(&script, &[]);
        assert!(!result.status.success(), "{logic}: {result:?}");
        assert!(result.stderr.is_empty(), "{result:?}");
        let output = String::from_utf8(result.stdout).unwrap();
        assert!(
            output.starts_with("unsupported\nunsupported\nunsat\n"),
            "{logic}: {output}"
        );
        assert!(
            output.lines().last().unwrap().starts_with("(error "),
            "{output}"
        );
        assert!(!output.contains("(a b)"), "{output}");
    }
}

#[cfg(not(feature = "certify"))]
#[test]
fn a_default_build_refuses_the_core_track_before_reading_arithmetic() {
    let result = transcript(
        "(set-option :produce-unsat-cores true)(set-logic QF_LIA)\
         (declare-const x Int)(assert (! (> x 1) :named a))\
         (assert (! (< x 0) :named b))(check-sat)(get-unsat-core)",
        &["--competition=unsat-core"],
    );
    assert!(!result.status.success(), "{result:?}");
    assert!(
        result.stdout.is_empty() && result.stderr.is_empty(),
        "{result:?}"
    );
}
