//! QF_S, QF_SLIA and QF_SNIA through the real binary: the script route answers status only. SAT is
//! printed only after every original assertion evaluates true on the model, and UNSAT only with a
//! checker-accepted closure certificate; a script outside the strings readers, integer and length
//! terms included, is unknown, never an error. Models, values, proofs, cores, assumptions and the
//! assertion stack are refused by name.

use std::io::{ErrorKind, Write};
use std::process::{Command, Output, Stdio};

fn transcript(script: &str, args: &[&str], environment: &[(&str, &str)]) -> Output {
    let mut child = Command::new(env!("CARGO_BIN_EXE_axiom-smt"))
        .args(args)
        .envs(environment.iter().copied())
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    if let Err(error) = child.stdin.take().unwrap().write_all(script.as_bytes()) {
        assert_eq!(error.kind(), ErrorKind::BrokenPipe, "{error}");
    }
    child.wait_with_output().unwrap()
}

fn lines(output: &Output) -> Vec<String> {
    String::from_utf8(output.stdout.clone())
        .unwrap()
        .lines()
        .map(str::to_owned)
        .collect()
}

const X: &str = "(set-logic QF_S)(declare-const x String)";

#[test]
fn amplifying_words_are_unknown_past_the_word_length_bound() {
    for (rounds, expected) in [(20, "sat"), (21, "unknown")] {
        let mut term = "\"a\"".to_owned();
        for _ in 0..rounds {
            term = format!("(str.replace_all {term} \"a\" \"aa\")");
        }
        let script = format!("{X}(assert (let ((unused {term})) (= x \"a\")))(check-sat)");
        let output = transcript(&script, &[], &[]);
        assert!(output.status.success(), "{rounds}: {output:?}");
        assert!(output.stderr.is_empty(), "{rounds}: {output:?}");
        assert_eq!(lines(&output), [expected], "{rounds}");
    }
}

/// A letter chain whose target has no preimage under the composed letter map: UNSAT through the
/// letter-chain rewrite.
const LETTER_CHAIN: &str = "(set-logic QF_S)(declare-const y String)(declare-const y1 String)(declare-const x String)(declare-const z String)(assert (= y1 (str.replace_all y \"u\" \"A\")))(assert (= x (str.replace_all y1 \"a\" \"T\")))(assert (= x \"TTT\"))(assert (= z \"u\"))(assert (str.contains y z))";

#[test]
fn sat_unsat_and_unknown_are_printed() {
    let cases = [
        (
            "an equation",
            format!("{X}(assert (= x \"ab\"))(check-sat)"),
            vec!["sat"],
        ),
        (
            "a membership",
            format!("{X}(assert (str.in_re x (re.+ (str.to_re \"ab\"))))(check-sat)"),
            vec!["sat"],
        ),
        (
            "an empty membership",
            format!(
                "{X}(assert (str.in_re x (re.inter (str.to_re \"a\") (str.to_re \"b\"))))(check-sat)"
            ),
            vec!["unsat"],
        ),
        (
            "an empty letter-chain inverse",
            format!("{LETTER_CHAIN}(check-sat)"),
            vec!["unsat"],
        ),
        (
            "a quoted symbol",
            "(set-logic QF_S)(declare-const |x y| String)(assert (= |x y| \"ab\"))(check-sat)".to_owned(),
            vec!["sat"],
        ),
        (
            "a let",
            format!("{X}(assert (let ((w \"ab\")) (= x (str.++ w w))))(check-sat)"),
            vec!["sat"],
        ),
        (
            "two checks read the script so far",
            format!(
                "{X}(assert (str.in_re x (re.* (str.to_re \"a\"))))(check-sat)(assert (str.in_re x (str.to_re \"b\")))(check-sat)"
            ),
            vec!["sat", "unsat"],
        ),
        (
            "an integer term outside the readers",
            format!("{X}(assert (= (str.to_code x) 1))(check-sat)(get-info :reason-unknown)"),
            vec!["unknown", "(:reason-unknown incomplete)"],
        ),
        (
            "a checked literal pin",
            format!("{X}(assert (= x \"a\"))(assert (str.in_re x (str.to_re \"b\")))(check-sat)"),
            vec!["unsat"],
        ),
        (
            "a nonrecursive definition",
            format!("{X}(define-fun w () String \"a\")(assert (= x w))(check-sat)"),
            vec!["sat"],
        ),
    ];
    for (label, script, expected) in cases {
        let output = transcript(&script, &[], &[]);
        assert!(output.status.success(), "{label}: {output:?}");
        assert!(output.stderr.is_empty(), "{label}: {output:?}");
        assert_eq!(lines(&output), expected, "{label}");
    }
}

#[test]
fn literals_are_decoded_as_the_input_spells_them() {
    // An escape and a doubled quote name the same word as its plain spelling, and a different
    // escape a different word.
    for (literal, status) in [
        ("\\u{61}b", "sat"),
        ("\\u{0061}b", "sat"),
        ("\\u0061b", "sat"),
        ("\\u{62}b", "unsat"),
        ("a\"\"b", "unsat"),
    ] {
        let script = format!(
            "{X}(assert (str.in_re x (str.to_re \"{literal}\")))(assert (str.in_re x (str.to_re \"ab\")))(check-sat)"
        );
        let output = transcript(&script, &[], &[]);
        assert!(output.status.success(), "{literal}: {output:?}");
        assert_eq!(lines(&output), [status], "{literal}");
    }
    let quoted = transcript(
        &format!(
            "{X}(assert (= x \"a\"\"b\"))(assert (str.in_re x (str.to_re \"a\"\"b\")))(check-sat)"
        ),
        &[],
        &[],
    );
    assert_eq!(lines(&quoted), ["sat"]);
}

#[test]
fn competition_prints_the_status_alone() {
    for (body, status) in [
        ("(declare-fun x () String)(assert (= x \"ab\"))", "sat"),
        (
            "(declare-fun x () String)(assert (str.in_re x re.none))",
            "unsat",
        ),
        (
            "(declare-fun x () String)(assert (= (str.to_code x) 1))",
            "unknown",
        ),
    ] {
        let script =
            format!("(set-option :print-success false)(set-logic QF_S){body}(check-sat)(exit)");
        for args in [&["--competition"][..], &["--competition=single-query"][..]] {
            let output = transcript(&script, args, &[]);
            assert!(output.status.success(), "{body} {args:?}: {output:?}");
            assert!(output.stderr.is_empty(), "{body} {args:?}: {output:?}");
            assert_eq!(
                output.stdout,
                format!("{status}\n").as_bytes(),
                "{body} {args:?}"
            );
        }
    }
}

#[test]
fn status_only_commands_are_refused_by_name_and_a_later_check_answers() {
    for command in [
        "(get-model)",
        "(get-value (x))",
        "(get-assignment)",
        "(get-assertions)",
        "(get-proof)",
        "(get-unsat-core)",
        "(get-unsat-assumptions)",
        "(check-sat-assuming (true))",
        "(push 1)",
        "(pop 1)",
    ] {
        let head = command[1..]
            .split([' ', ')'])
            .next()
            .expect("a command name");
        let script = format!("{X}(assert (= x \"ab\"))(check-sat){command}(check-sat)");
        let output = transcript(&script, &[], &[]);
        assert!(!output.status.success(), "{command}: {output:?}");
        assert_eq!(
            lines(&output),
            [
                "sat".to_owned(),
                format!(
                    "(error \"{head} is not available for QF_S: this logic answers status only\")"
                ),
                if matches!(head, "push" | "pop") {
                    "unknown"
                } else {
                    "sat"
                }
                .to_owned(),
            ],
            "{command}"
        );
        let competition = transcript(&script, &["--competition"], &[]);
        assert!(!competition.status.success(), "{command}: {competition:?}");
        assert_eq!(
            competition.stdout, b"sat\n(error \"command failed\")\n",
            "{command}"
        );
    }
}

#[test]
fn the_route_opens_only_in_start_mode_and_reset_closes_it() {
    let twice = transcript(
        "(set-logic QF_S)(set-logic QF_S)(declare-const x String)(assert (= x \"a\"))(check-sat)",
        &[],
        &[],
    );
    assert_eq!(
        lines(&twice),
        ["(error \"set-logic is a start-mode command\")", "sat"]
    );
    let reset = transcript(
        &format!("{X}(assert (= x \"a\"))(check-sat)(reset)(set-logic QF_UF)(declare-const p Bool)(assert (and p (not p)))(check-sat)"),
        &[],
        &[],
    );
    assert!(reset.status.success(), "{reset:?}");
    assert_eq!(lines(&reset), ["sat", "unsat"]);
}

#[cfg(feature = "proofs")]
#[test]
fn proof_mode_refuses_the_route() {
    let output = transcript(
        &format!("{X}(assert (= x \"a\"))(check-sat)"),
        &["--proofs"],
        &[],
    );
    assert!(!output.status.success(), "{output:?}");
    assert_eq!(
        lines(&output)[0],
        "(error \"QF_S: proofs are not produced for this logic\")"
    );
}

/// A model made false on the originals before the original check: the check vetoes SAT, and the
/// script is unknown with the incomplete reason.
#[cfg(feature = "test-panic-injection")]
#[test]
fn a_false_original_planted_into_a_sat_script_vetoes_sat() {
    let script = format!("{X}(assert (= x \"ab\"))(check-sat)(get-info :reason-unknown)");
    let honest = transcript(&script, &[], &[]);
    assert_eq!(lines(&honest)[0], "sat");
    let planted = transcript(&script, &[], &[("AXIOM_SMT_TEST_STRING_MODEL", "1")]);
    assert!(planted.status.success(), "{planted:?}");
    assert_eq!(lines(&planted), ["unknown", "(:reason-unknown incomplete)"]);
    let competition = transcript(
        "(set-option :print-success false)(set-logic QF_S)(declare-fun x () String)(assert (str.in_re x (re.+ (str.to_re \"a\"))))(check-sat)(exit)",
        &["--competition"],
        &[("AXIOM_SMT_TEST_STRING_MODEL", "1")],
    );
    assert!(competition.status.success(), "{competition:?}");
    assert_eq!(competition.stdout, b"unknown\n");
}

#[test]
fn a_routed_check_records_no_statistics() {
    let output = transcript(
        &format!("{X}(assert (= x \"a\"))(check-sat)(get-info :all-statistics)"),
        &["--stats"],
        &[],
    );
    assert!(!output.status.success(), "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
    assert_eq!(
        lines(&output),
        [
            "sat",
            "(error \":all-statistics requires a current check result\")"
        ]
    );
}

const SLIA: &str = "(set-logic QF_SLIA)(declare-const x String)";

#[test]
fn qf_slia_and_qf_snia_are_answered_by_the_strings_driver() {
    let cases = [
        (
            "the word fragment under QF_SLIA",
            "(set-logic QF_SLIA)(declare-fun x () String)(declare-fun y () String)(assert (= x y))(assert (not (str.in_re x (str.to_re \"%\"))))(check-sat)",
            "sat",
        ),
        (
            "an empty membership under QF_SLIA",
            "(set-logic QF_SLIA)(declare-const x String)(assert (str.in_re x (re.inter (str.to_re \"a\") (str.to_re \"b\"))))(check-sat)",
            "unsat",
        ),
        (
            "an equation under QF_SNIA",
            "(set-logic QF_SNIA)(declare-const x String)(assert (= x \"ab\"))(check-sat)",
            "sat",
        ),
    ];
    for (name, script, expected) in cases {
        let output = transcript(script, &[], &[]);
        assert!(output.status.success(), "{name}: {output:?}");
        assert!(output.stderr.is_empty(), "{name}: {output:?}");
        assert_eq!(lines(&output), [expected], "{name}");
    }
}

#[test]
fn integer_and_length_terms_are_unknown_never_an_error() {
    let cases = [
        format!("{SLIA}(assert (= (str.to_code x) 5))(check-sat)"),
        "(set-logic QF_SNIA)(declare-const x String)(declare-const n Int)(assert (= (* n n) (str.len x)))(check-sat)".to_owned(),
    ];
    for script in cases {
        let output = transcript(&format!("{script}(get-info :reason-unknown)"), &[], &[]);
        assert!(output.status.success(), "{script}: {output:?}");
        assert!(output.stderr.is_empty(), "{script}: {output:?}");
        assert_eq!(
            lines(&output),
            ["unknown", "(:reason-unknown incomplete)"],
            "{script}"
        );
        let competition = transcript(
            &format!("(set-option :print-success false){script}(exit)"),
            &["--competition"],
            &[],
        );
        assert!(competition.status.success(), "{script}: {competition:?}");
        assert_eq!(competition.stdout, b"unknown\n", "{script}");
    }
}

#[test]
fn an_extended_term_the_boolean_layer_reduces_answers_sat() {
    // The route prints no model for QF_SLIA: the SAT stands only after the
    // original assertion evaluates true on the kernel's words.
    let script = format!("{SLIA}(assert (= (str.at x 0) \"a\"))(check-sat)");
    let output = transcript(&script, &[], &[]);
    assert!(output.status.success(), "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
    assert_eq!(lines(&output), ["sat"]);
}

#[test]
fn lengths_and_integers_are_answered() {
    let cases = [
        (
            format!("{SLIA}(declare-const n Int)(assert (= x \"a\"))(check-sat)"),
            "sat",
        ),
        (format!("{SLIA}(assert (= (str.len x) 3))(check-sat)"), "sat"),
        (
            format!("{SLIA}(assert (= (str.len (str.replace_all x \"a\" \"b\")) 2))(check-sat)"),
            "sat",
        ),
        (
            format!(
                "{SLIA}(assert (>= (str.len x) 3))(assert (str.in_re x (re.* (str.to_re \"a\"))))(check-sat)"
            ),
            "sat",
        ),
        // The bound word constraints refute independently of the length assertion.
        (
            format!(
                "{SLIA}(assert (str.in_re x (str.to_re \"ab\")))(assert (= x \"a\"))(assert (>= (str.len x) 0))(check-sat)"
            ),
            "unsat",
        ),
        // The lengths of (aa)* are even, so the integer step refutes the length 3; that refutation
        // is published once its clause's lengths are checked.
        (
            format!(
                "{SLIA}(assert (str.in_re x (re.* (str.to_re \"aa\"))))(assert (= (str.len x) 3))(check-sat)"
            ),
            "unsat",
        ),
        // The length 4 is even: no refutation.
        (
            format!(
                "{SLIA}(assert (str.in_re x (re.* (str.to_re \"aa\"))))(assert (= (str.len x) 4))(check-sat)"
            ),
            "sat",
        ),
    ];
    for (script, status) in cases {
        for args in [&[][..], &["--competition"][..]] {
            let output = transcript(
                &format!("(set-option :print-success false){script}(exit)"),
                args,
                &[],
            );
            assert!(output.status.success(), "{script} {args:?}: {output:?}");
            assert_eq!(
                output.stdout,
                format!("{status}\n").as_bytes(),
                "{script} {args:?}"
            );
        }
    }
}
#[test]
fn status_only_commands_name_qf_slia() {
    let output = transcript(
        &format!("{SLIA}(assert (= x \"a\"))(check-sat)(get-model)"),
        &[],
        &[],
    );
    assert_eq!(
        lines(&output),
        [
            "sat",
            "(error \"get-model is not available for QF_SLIA: this logic answers status only\")"
        ]
    );
}

#[cfg(feature = "test-panic-injection")]
#[test]
fn a_false_original_planted_into_a_qf_slia_sat_script_vetoes_sat() {
    let script = format!("{SLIA}(assert (= x \"ab\"))(check-sat)(get-info :reason-unknown)");
    let honest = transcript(&script, &[], &[]);
    assert_eq!(lines(&honest)[0], "sat");
    let planted = transcript(&script, &[], &[("AXIOM_SMT_TEST_STRING_MODEL", "1")]);
    assert!(planted.status.success(), "{planted:?}");
    assert_eq!(lines(&planted), ["unknown", "(:reason-unknown incomplete)"]);
    let competition = transcript(
        "(set-option :print-success false)(set-logic QF_SLIA)(declare-fun x () String)(assert (str.in_re x (re.+ (str.to_re \"a\"))))(check-sat)(exit)",
        &["--competition"],
        &[("AXIOM_SMT_TEST_STRING_MODEL", "1")],
    );
    assert!(competition.status.success(), "{competition:?}");
    assert_eq!(competition.stdout, b"unknown\n");
}

#[cfg(feature = "test-panic-injection")]
#[test]
fn a_false_original_planted_into_a_length_sat_script_vetoes_sat() {
    let script = format!(
        "{SLIA}(declare-const n Int)(assert (= n (str.len x)))(assert (>= n 2))(check-sat)(get-info :reason-unknown)"
    );
    let honest = transcript(&script, &[], &[]);
    assert_eq!(lines(&honest)[0], "sat");
    let planted = transcript(&script, &[], &[("AXIOM_SMT_TEST_STRING_MODEL", "1")]);
    assert!(planted.status.success(), "{planted:?}");
    assert_eq!(lines(&planted), ["unknown", "(:reason-unknown incomplete)"]);
}

const BOOLEAN: &str =
    "(set-logic QF_S)(declare-const b Bool)(declare-const x String)(declare-const y String)";

#[test]
fn boolean_structure_over_string_atoms_is_answered() {
    let cases = [
        ("a free Boolean", "(assert b)(assert (= x \"a\"))", "sat"),
        (
            "a Boolean equal to an equation",
            "(assert (= b (= x \"a\")))(assert (str.in_re x (str.to_re \"a\")))(assert b)",
            "sat",
        ),
        (
            "a negated Boolean equal to an equation",
            "(assert (= b (= x \"a\")))(assert (str.in_re x (str.to_re \"b\")))(assert (not b))",
            "sat",
        ),
        (
            "a disjunction refuted twice",
            "(assert (or (str.in_re x (str.to_re \"a\")) (str.in_re x (str.to_re \"b\"))))(assert (str.in_re x (str.to_re \"c\")))",
            "unsat",
        ),
        (
            "a free Boolean against an empty membership",
            "(assert (and (str.in_re x (re.++ (str.to_re \"01\") (re.* (str.to_re \"0\")))) (not b)))(assert (str.in_re x re.none))",
            "unsat",
        ),
        (
            "ite, implication and xor",
            "(assert (ite b (str.in_re x re.none) (= x y)))(assert (=> (= x y) b))(assert (xor b (= y \"c\")))",
            "unsat",
        ),
        (
            "a disequation of a variable and a word",
            "(assert (not (= x \"a\")))(assert (str.in_re x (str.to_re \"a\")))",
            "unsat",
        ),
        (
            "a disequation of two variables",
            "(assert (distinct x y))(assert (str.in_re x (str.to_re \"a\")))",
            "sat",
        ),
    ];
    for (name, assertions, expected) in cases {
        let output = transcript(&format!("{BOOLEAN}{assertions}(check-sat)"), &[], &[]);
        assert!(output.status.success(), "{name}: {output:?}");
        assert!(output.stderr.is_empty(), "{name}: {output:?}");
        assert_eq!(lines(&output), [expected], "{name}");
        let competition = transcript(
            &format!("(set-option :print-success false){BOOLEAN}{assertions}(check-sat)(exit)"),
            &["--competition"],
            &[],
        );
        assert_eq!(
            competition.stdout,
            format!("{expected}\n").as_bytes(),
            "{name}"
        );
    }
}

#[test]
fn a_boolean_under_qf_slia_is_answered() {
    let output = transcript(
        "(set-logic QF_SLIA)(declare-fun T_1 () Bool)(declare-fun v () String)(assert (= T_1 (= \"\" v)))(assert T_1)(check-sat)",
        &[],
        &[],
    );
    assert_eq!(lines(&output), ["sat"]);
}

#[test]
fn unary_language_refutations_do_not_refute_distinct_languages() {
    for (letter, expected) in [
        ("a", "unsat\n"),
        ("b", "unknown\n(:reason-unknown incomplete)\n"),
    ] {
        let reason = if letter == "b" {
            "(get-info :reason-unknown)"
        } else {
            ""
        };
        let output = transcript(
            &format!(
                "{BOOLEAN}(assert (not (= (str.++ x y) (str.++ y x))))(assert (str.in_re x (re.* (str.to_re \"a\"))))(assert (str.in_re y (re.* (str.to_re \"{letter}\"))))(check-sat){reason}"
            ),
            &[],
            &[],
        );
        assert!(output.status.success(), "{letter}: {output:?}");
        assert!(output.stderr.is_empty(), "{letter}: {output:?}");
        assert_eq!(output.stdout, expected.as_bytes(), "{letter}: {output:?}");
    }
}

#[cfg(feature = "test-panic-injection")]
#[test]
fn a_false_original_planted_into_a_boolean_sat_script_vetoes_sat() {
    let script =
        format!("{BOOLEAN}(assert b)(assert (= x \"ab\"))(check-sat)(get-info :reason-unknown)");
    let honest = transcript(&script, &[], &[]);
    assert_eq!(lines(&honest)[0], "sat");
    let planted = transcript(&script, &[], &[("AXIOM_SMT_TEST_STRING_MODEL", "1")]);
    assert!(planted.status.success(), "{planted:?}");
    assert_eq!(lines(&planted), ["unknown", "(:reason-unknown incomplete)"]);
}

#[test]
fn model_options_preserve_the_strings_refusal_transcript() {
    for logic in ["QF_S", "QF_SLIA", "QF_SNIA"] {
        for option in ["false", "true"] {
            for (command, name) in [
                ("(get-model)", "get-model"),
                ("(get-value (x))", "get-value"),
            ] {
                let script = format!(
                    "(set-option :produce-models {option})(set-logic {logic})(declare-const x String)(assert (= x \"ab\"))(check-sat){command}(check-sat)"
                );
                let output = transcript(&script, &[], &[]);
                assert!(!output.status.success());
                assert_eq!(
                    lines(&output),
                    [
                        "sat".to_owned(),
                        format!("(error \"{name} is not available for {logic}: this logic answers status only\")"),
                        "sat".to_owned(),
                    ],
                    "{logic} {option} {command}"
                );
            }
        }
    }
}
