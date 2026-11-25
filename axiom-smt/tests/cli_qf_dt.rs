//! QF_DT and QF_UFDT through the real binary. SAT is printed only after every original assertion
//! evaluates true on the engine's model, and `get-model` and `get-value` print that model; UNSAT is
//! printed only with the engine's checked terminal contradiction; proofs, cores, assumptions and the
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

const COLORS: &str = "(declare-datatype C ((r) (g)))(declare-const c C)";
const NAT: &str = "(declare-datatype N ((z) (s (p N))))";

/// Pigeons for a check stopped by `(set-option :timeout 1)`: a release build needs about two
/// seconds to decide them, so only the timeout can answer within the test.
const TIMED_OUT_PIGEONS: usize = 400;

/// `n + 1` distinct constants of an enumeration with `n` constructors: UNSAT.
fn pigeons(n: usize) -> String {
    let constructors: String = (0..n).map(|i| format!("(c{i})")).collect();
    let constants: String = (0..=n).map(|i| format!("(declare-const x{i} E)")).collect();
    let names: Vec<String> = (0..=n).map(|i| format!("x{i}")).collect();
    format!(
        "(declare-datatype E ({constructors})){constants}(assert (distinct {}))",
        names.join(" ")
    )
}

#[test]
fn sat_unsat_and_unknown_are_printed() {
    let cases = [
        (
            "QF_DT sat",
            format!("(set-logic QF_DT){COLORS}(assert ((_ is r) c))(check-sat)"),
            vec!["sat"],
        ),
        (
            "QF_DT unsat",
            format!("(set-logic QF_DT){NAT}(declare-const x N)(assert (= x (s x)))(check-sat)"),
            vec!["unsat"],
        ),
        (
            "QF_UFDT unsat with a function",
            format!(
                "(set-logic QF_UFDT){NAT}(declare-fun f (N) N)(declare-const x N)(assert (= (f x) z))(assert ((_ is s) (f x)))(check-sat)"
            ),
            vec!["unsat"],
        ),
        (
            "QF_UFDT sat with a function",
            format!(
                "(set-logic QF_UFDT){NAT}(declare-fun f (N) N)(declare-const x N)(assert (distinct (f x) (f (s x))))(check-sat)"
            ),
            vec!["sat"],
        ),
        (
            "two checks read the script so far",
            format!(
                "(set-logic QF_DT){COLORS}(assert ((_ is r) c))(check-sat)(assert ((_ is g) c))(check-sat)"
            ),
            vec!["sat", "unsat"],
        ),
        (
            "unknown at the timeout",
            format!(
                "(set-option :timeout 1)(set-logic QF_DT){}(check-sat)(get-info :reason-unknown)",
                pigeons(TIMED_OUT_PIGEONS)
            ),
            vec!["unknown", "(:reason-unknown timeout)"],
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
fn competition_prints_the_status_alone() {
    for (logic, body, status) in [
        (
            "QF_DT",
            "(declare-datatype C ((r) (g)))(declare-fun c () C)(assert ((_ is r) c))",
            "sat",
        ),
        (
            "QF_UFDT",
            "(declare-datatype N ((z) (s (p N))))(declare-fun x () N)(assert (= x (s x)))",
            "unsat",
        ),
    ] {
        let script =
            format!("(set-option :print-success false)(set-logic {logic}){body}(check-sat)(exit)");
        for args in [&["--competition"][..], &["--competition=single-query"][..]] {
            let output = transcript(&script, args, &[]);
            assert!(output.status.success(), "{logic} {args:?}: {output:?}");
            assert!(output.stderr.is_empty(), "{logic} {args:?}: {output:?}");
            assert_eq!(
                output.stdout,
                format!("{status}\n").as_bytes(),
                "{logic} {args:?}"
            );
        }
    }
}

#[test]
fn status_only_commands_are_refused_by_name_and_a_later_check_answers() {
    for command in [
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
        let script = format!(
            "(set-logic QF_DT){COLORS}(assert ((_ is r) c))(check-sat){command}(check-sat)"
        );
        let output = transcript(&script, &[], &[]);
        assert!(!output.status.success(), "{command}: {output:?}");
        assert_eq!(
            lines(&output),
            [
                "sat".to_owned(),
                format!(
                    "(error \"{head} is not available for QF_DT: this logic answers status only\")"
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
    let late = transcript(
        "(set-option :print-success true)(declare-const p Bool)(set-logic QF_DT)",
        &[],
        &[],
    );
    // Outside start mode the route does not look at the form, and the protocol refuses the logic
    // as it refuses any logic it does not answer.
    assert_eq!(
        lines(&late),
        [
            "success",
            "success",
            "(error \"<stdin>:65-70: input error: UnsupportedLogic(\"\"QF_DT\"\")\")"
        ]
    );
    let options = transcript(
        "(set-logic QF_DT)(set-option :produce-models true)(set-option :print-success true)(declare-datatype C ((r)))(declare-const c C)(check-sat)",
        &[],
        &[],
    );
    assert_eq!(
        lines(&options),
        [
            "(error \":produce-models is a start-mode option\")",
            "success",
            "success",
            "success",
            "sat"
        ]
    );
    let twice = transcript("(set-logic QF_DT)(set-logic QF_DT)(check-sat)", &[], &[]);
    assert_eq!(
        lines(&twice),
        ["(error \"set-logic is a start-mode command\")", "sat"]
    );
    let reset = transcript(
        "(set-logic QF_DT)(declare-datatype C ((r)))(declare-const c C)(check-sat)(reset)(set-logic QF_UF)(declare-const p Bool)(assert (and p (not p)))(check-sat)",
        &[],
        &[],
    );
    assert!(reset.status.success(), "{reset:?}");
    assert_eq!(lines(&reset), ["sat", "unsat"]);
}

#[test]
fn input_the_datatype_syntax_refuses_is_named() {
    let output = transcript(
        "(set-logic QF_DT)(declare-const i Int)(declare-datatype C ((r)))(declare-const c C)(check-sat)",
        &[],
        &[],
    );
    assert!(!output.status.success(), "{output:?}");
    let lines = lines(&output);
    assert!(lines[0].starts_with("(error \"QF_DT: "), "{lines:?}");
    assert_eq!(lines[1..], ["unknown"]);
}

#[cfg(feature = "proofs")]
#[test]
fn proof_mode_refuses_the_route() {
    let output = transcript(
        &format!("(set-logic QF_DT){COLORS}(check-sat)"),
        &["--proofs"],
        &[],
    );
    assert!(!output.status.success(), "{output:?}");
    // The refused logic is not opened; the plain protocol answers the later commands as for any
    // refused logic.
    assert_eq!(
        lines(&output)[0],
        "(error \"QF_DT: proofs are not produced for this logic\")"
    );
}

/// A model the engine corrupts before the independent evaluation (once per process): the false
/// original vetoes SAT with an internal error, and the next check, read again from the script,
/// answers.
#[cfg(feature = "test-panic-injection")]
#[test]
fn a_false_original_vetoes_sat_and_the_next_check_answers() {
    let script = format!("(set-logic QF_DT){COLORS}(assert ((_ is r) c))(check-sat)(check-sat)");
    let output = transcript(&script, &[], &[("AXIOM_SMT_TEST_DATATYPE_MODEL", "1")]);
    assert!(!output.status.success(), "{output:?}");
    assert_eq!(
        lines(&output),
        [
            "(error \"internal solver error: model evaluation: FalseAssertion(0)\")",
            "sat"
        ]
    );
    let competition = transcript(
        "(set-option :print-success false)(set-logic QF_DT)(declare-datatype C ((r) (g)))(declare-fun c () C)(assert ((_ is r) c))(check-sat)(exit)",
        &["--competition"],
        &[("AXIOM_SMT_TEST_DATATYPE_MODEL", "1")],
    );
    assert!(!competition.status.success(), "{competition:?}");
    assert_eq!(competition.stdout, b"(error \"command failed\")\n");
}

#[test]
fn a_routed_check_records_no_statistics() {
    let output = transcript(
        &format!("(set-logic QF_DT){COLORS}(check-sat)(get-info :all-statistics)"),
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

#[test]
fn model_validation_prints_the_evaluated_model() {
    let script =
        "(set-option :print-success false)(set-option :produce-models true)(set-logic QF_UFDT)\
                  (declare-datatypes ((L 0)) (((nil) (cons (hd Bool) (tl L)))))(declare-sort U 0)\
                  (declare-fun x () L)(declare-fun u () U)(declare-fun f (U) Bool)\
                  (assert ((_ is nil) x))(assert (hd x))(assert (f u))(check-sat)(get-model)(exit)";
    let output = transcript(script, &["--competition=model-validation"], &[]);
    assert!(output.status.success(), "{output:?}");
    assert_eq!(
        lines(&output),
        [
            "sat",
            "(",
            "  (define-fun x () L nil)",
            "  (define-fun u () U (as @m0_6 U))",
            "  (define-fun f ((x!0 U)) Bool (ite (= x!0 (as @m0_6 U)) true false))",
            "  (define-fun hd ((x!0 L)) Bool (ite ((_ is cons) x!0) (hd x!0) (ite (= x!0 nil) true false)))",
            "  (define-fun tl ((x!0 L)) L (ite ((_ is cons) x!0) (tl x!0) (ite (= x!0 nil) (cons false (cons false (cons false (cons false (cons false nil))))) nil)))",
            ")",
        ]
    );
}

#[test]
fn get_value_prints_each_term_with_its_value() {
    let script = format!(
        "(set-option :produce-models true)(set-logic QF_DT){COLORS}(assert ((_ is g) c))(check-sat)\
         (get-value (c (ite ((_ is r) c) g r)))"
    );
    let output = transcript(&script, &[], &[]);
    assert!(output.status.success(), "{output:?}");
    assert_eq!(
        lines(&output),
        ["sat", "((c g) ((ite ((_ is r) c) g r) r))"]
    );
}

#[test]
fn a_model_is_printed_only_after_sat_and_with_produce_models() {
    let unknown = format!(
        "(set-option :produce-models true)(set-option :timeout 1)(set-logic QF_DT){}(check-sat)(get-model)",
        pigeons(TIMED_OUT_PIGEONS)
    );
    let output = transcript(&unknown, &[], &[]);
    assert_eq!(
        lines(&output),
        ["unknown", "(error \"no current sat model\")"],
        "{output:?}"
    );
    let unsat = format!(
        "(set-option :produce-models true)(set-logic QF_DT){NAT}(declare-const x N)(assert (= x (s x)))(check-sat)(get-model)"
    );
    let output = transcript(&unsat, &[], &[]);
    assert_eq!(
        lines(&output),
        ["unsat", "(error \"no current sat model\")"],
        "{output:?}"
    );
    let without = format!("(set-logic QF_DT){COLORS}(assert ((_ is g) c))(check-sat)(get-model)");
    let output = transcript(&without, &[], &[]);
    assert_eq!(
        lines(&output),
        ["sat", "(error \":produce-models is false\")"],
        "{output:?}"
    );
}

fn fixture(name: &str) -> String {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/dt-slots")
        .join(name);
    std::fs::read_to_string(path).unwrap()
}

#[test]
fn bounded_list_transition_systems_are_decided_and_no_counterexample_is_unsat() {
    for (name, expected) in [
        (
            "blocksworld_from_0_1_3_to_1_1_2_negated_goal_bmc_0.smt2",
            "unsat",
        ),
        (
            "blocksworld_from_0_2_1_to_3_0_0_negated_goal_bmc_1.smt2",
            "unsat",
        ),
        (
            "blocksworld_from_1_1_0_to_1_0_1_negated_goal_bmc_1.smt2",
            "sat",
        ),
    ] {
        let output = transcript(&fixture(name), &["--competition"], &[]);
        assert_eq!(lines(&output), vec![expected], "{name}");
    }
    for name in [
        "A", "B", "C4", "Crec", "D", "E", "F", "G", "H", "K1", "K2", "K3", "K4", "MC2",
    ] {
        let output = transcript(
            &fixture(&format!("critique-{name}.smt2")),
            &["--competition"],
            &[],
        );
        assert!(output.status.success(), "{name}");
        assert!(
            !lines(&output).iter().any(|line| line == "unsat"),
            "{name}: {:?}",
            lines(&output)
        );
    }
}
