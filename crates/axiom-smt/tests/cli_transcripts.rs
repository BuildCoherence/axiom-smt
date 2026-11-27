mod support;

use support::transcript;

fn proof_choices() -> Vec<&'static [&'static str]> {
    let modes = vec![&[][..]];
    #[cfg(feature = "proofs")]
    {
        let mut modes = modes;
        modes.push(&["--proofs"]);
        modes
    }
    #[cfg(not(feature = "proofs"))]
    {
        modes
    }
}

#[cfg(not(feature = "certify"))]
#[test]
fn named_core_commands_keep_public_unsupported_responses() {
    let script = "(set-option :produce-unsat-cores true)\n\
        (get-option :produce-unsat-cores)\n\
        (assert (! false :named contradiction))\n\
        (check-sat)\n\
        (get-unsat-core)\n\
        (check-sat-assuming ())\n\
        (get-unsat-core)\n";
    for args in proof_choices() {
        let output = transcript(script, args);
        assert!(!output.status.success(), "{output:?}");
        assert_eq!(
            output.stdout,
            b"unsupported\nunsupported\nunsat\nunsupported\nunsat\nunsupported\n"
        );
        assert!(output.stderr.is_empty(), "{output:?}");
        for command in [
            "(set-option :produce-unsat-cores true)",
            "(get-option :produce-unsat-cores)",
            "(get-unsat-core)",
        ] {
            let mut competition_args = args.to_vec();
            competition_args.push("--competition");
            let output = transcript(command, &competition_args);
            assert!(!output.status.success(), "{output:?}");
            assert_eq!(output.stdout, b"unsupported\n");
            assert!(output.stderr.is_empty(), "{output:?}");
        }
    }
}

#[test]
fn early_exit_preserves_status_and_output_with_unread_input() {
    const UNREAD_TAIL_BYTES: usize = 4 * 1024 * 1024;
    for proof_args in proof_choices() {
        for (prefix, competition, success, expected) in [
            ("(check-sat)(exit)\n", false, true, "sat\n"),
            ("(get-proof)\n", true, false, "unsupported\n"),
        ] {
            let mut script = prefix.to_owned();
            script.push_str(&" ".repeat(UNREAD_TAIL_BYTES));
            script.push_str("(check-sat)\n");
            let mut args = proof_args.to_vec();
            if competition {
                args.push("--competition");
            }
            let output = transcript(&script, &args);
            assert_eq!(output.status.success(), success, "{args:?}: {output:?}");
            assert_eq!(output.stdout, expected.as_bytes(), "{args:?}");
            assert!(output.stderr.is_empty(), "{args:?}: {output:?}");
        }
    }
}

#[test]
fn string_and_reglan_remain_rejected_outside_qf_s() {
    let script = r#"
(set-logic QF_UF)
(declare-const s String)
(declare-const r RegLan)
(assert "A")
(assert (_ char #x41))
(assert ((_ re.^ 2) re.none))
(assert ((_ re.loop 3 2) re.none))
(check-sat)
(exit)
"#;
    for args in proof_choices() {
        let output = transcript(script, args);
        assert!(!output.status.success(), "{output:?}");
        assert!(output.stderr.is_empty(), "{output:?}");
        let stdout = std::str::from_utf8(&output.stdout).unwrap();
        let lines = stdout.lines().collect::<Vec<_>>();
        assert_eq!(lines.len(), 7, "{stdout}");
        assert!(
            lines[0].contains("UnknownSort") && lines[0].contains("String"),
            "{stdout}"
        );
        assert!(
            lines[1].contains("UnknownSort") && lines[1].contains("RegLan"),
            "{stdout}"
        );
        assert!(lines[2].contains("Unsupported(Literal)"), "{stdout}");
        assert!(
            lines[3..6]
                .iter()
                .all(|line| line.contains("Unsupported(IndexedIdentifier)")),
            "{stdout}"
        );
        assert_eq!(lines[6], "sat");
        assert!(!stdout.lines().any(|line| line == "unknown"), "{stdout}");
    }
}

#[test]
fn stateful_theory_transcript_v1_matches_fresh_rebuilds_and_recovers() {
    const BASE: &str = "(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-fun p (U) Bool)(declare-const q Bool)(declare-const gate Bool)(assert (or (p a) q))(assert (or (= a b) q))(assert (not (p b)))(assert (or (not gate) (not q)))";
    const SCOPED: &str = "(push 1)(declare-const scoped_a U)(declare-const scoped_b U)(assert (= (ite q scoped_a scoped_b) scoped_a))";
    let mut script = format!("(set-option :produce-models true){BASE}(check-sat-assuming (gate))(check-sat)(get-value (q))(check-sat)(get-value (q)){SCOPED}(check-sat)(get-value (q))(pop 1)(check-sat-assuming (scoped_a))(check-sat)(get-value (q)){SCOPED}(check-sat)(get-value (q))(pop 1)(reset-assertions)(check-sat)(reset)(check-sat)");
    // An unsatisfiable, hard scope times out under 1 ms however fast the solver is.
    let timed_out = format!(
        "(set-option :timeout 1)(push 1){}(check-sat)(get-info :reason-unknown)(pop 1)\
         (set-option :timeout 0)(check-sat)",
        support::pigeonhole_script()
    );
    script.push_str(&timed_out);
    script.push_str("(exit)");
    let timeout_fresh = timed_out;
    let fresh = [
        (format!("{BASE}(check-sat-assuming (gate))"), "unsat\n"),
        (
            format!("(set-option :produce-models true){BASE}(check-sat)(get-value (q))"),
            "sat\n((q true))\n",
        ),
        (
            format!("(set-option :produce-models true){BASE}{SCOPED}(check-sat)(get-value (q))"),
            "sat\n((q true))\n",
        ),
        ("(check-sat)".to_owned(), "sat\n"),
        (timeout_fresh, "unknown\n(:reason-unknown timeout)\nsat\n"),
    ];
    for args in proof_choices() {
        let output = transcript(&script, args);
        assert!(!output.status.success(), "{output:?}");
        assert!(output.stderr.is_empty(), "{output:?}");
        let lines = std::str::from_utf8(&output.stdout)
            .unwrap()
            .lines()
            .collect::<Vec<_>>();
        assert_eq!(lines.len(), 17, "{lines:?}");
        assert_eq!(lines[0], "unsat");
        assert_eq!(&lines[1..5], ["sat", "((q true))", "sat", "((q true))"]);
        assert_eq!(&lines[5..7], ["sat", "((q true))"]);
        assert!(lines[7].contains("UnknownSymbol"), "{lines:?}");
        assert_eq!(&lines[8..12], ["sat", "((q true))", "sat", "((q true))"]);
        assert_eq!(
            &lines[12..],
            ["sat", "sat", "unknown", "(:reason-unknown timeout)", "sat"]
        );
        for (fresh_script, expected) in &fresh {
            let rebuilt = transcript(fresh_script, args);
            assert!(rebuilt.status.success(), "{rebuilt:?}");
            assert_eq!(rebuilt.stdout, expected.as_bytes());
            assert!(rebuilt.stderr.is_empty());
        }
    }
}
