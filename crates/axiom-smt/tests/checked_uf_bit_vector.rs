use std::io::Write;
use std::path::Path;
use std::process::{Command, Output, Stdio};

use axiom_smt::command::{execute, CommandOutcomeKind};
use axiom_smt::elaboration::elaborate;
use axiom_smt::query::{CancellationToken, CheckLimits, Logic, ProofMode, SessionConfig};
use axiom_smt::reader::{ReadOutcome, SExpr, SExprReader};
use axiom_smt::session::{CheckStatus, Session, SessionError, UnknownReason};

fn forms(text: &str) -> Vec<SExpr> {
    let mut reader = SExprReader::new("checked-uf-bit-vector.smt2");
    reader.feed(text.as_bytes()).unwrap();
    reader.finish();
    let mut forms = Vec::new();
    loop {
        match reader.next_form().unwrap() {
            ReadOutcome::Item(form) => forms.push(form),
            ReadOutcome::Eof => return forms,
            ReadOutcome::NeedMore => panic!("complete input"),
        }
    }
}

fn session(script: &str) -> Session {
    let mut session = Session::try_with_config(SessionConfig {
        logic: Logic::QfUfBv,
        proof_mode: ProofMode::Disabled,
    })
    .unwrap();
    for form in forms(script) {
        assert!(matches!(
            execute(&mut session, form, CheckLimits::default())
                .unwrap()
                .kind,
            CommandOutcomeKind::Applied(_)
        ));
    }
    session
}

fn cli(script: &str, arguments: &[&str]) -> Output {
    let mut child = Command::new("timeout")
        .args(["-s", "9", "60", env!("CARGO_BIN_EXE_axiom-smt")])
        .args(arguments)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(script.as_bytes())
        .unwrap();
    child.wait_with_output().unwrap()
}

fn stdout(output: Output) -> String {
    assert!(output.status.success(), "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
    String::from_utf8(output.stdout).unwrap()
}

/// The top-level forms of a script, as text.
fn commands(script: &str) -> Vec<String> {
    let mut commands = Vec::new();
    let mut depth = 0usize;
    let mut current = String::new();
    for character in script.chars() {
        if depth == 0 && character != '(' {
            continue;
        }
        current.push(character);
        match character {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 {
                    commands.push(std::mem::take(&mut current));
                }
            }
            _ => {}
        }
    }
    commands
}

fn declared_name(command: &str) -> Option<&str> {
    let rest = command
        .strip_prefix("(declare-fun ")
        .or_else(|| command.strip_prefix("(declare-const "))?;
    rest.split([' ', '(']).next()
}

/// Binds a printed model into the original script: every declaration it defines is replaced by
/// its printed definition, so each assertion becomes a closed formula that must hold.
fn read_back(script: &str, model: &str) -> String {
    let body = model
        .trim()
        .strip_prefix('(')
        .unwrap()
        .strip_suffix(')')
        .unwrap();
    let definitions = commands(body);
    let defined: Vec<String> = definitions
        .iter()
        .map(|definition| {
            let name = definition["(define-fun ".len()..]
                .split(' ')
                .next()
                .unwrap();
            name.trim_matches('|').to_owned()
        })
        .collect();
    // An unused function keeps the closed script on the function route.
    let mut text = String::from("(set-logic QF_UFBV)(declare-fun |read back| (Bool) Bool)");
    text.extend(definitions);
    for command in commands(script) {
        if command.starts_with("(set-logic")
            || command.starts_with("(check-sat")
            || command.starts_with("(get-")
            || command.starts_with("(set-option")
            || declared_name(&command).is_some_and(|name| defined.iter().any(|d| d == name))
        {
            continue;
        }
        text.push_str(&command);
    }
    text.push_str("(check-sat)");
    text
}

/// Runs a single-check script through the CLI with a model request when sat, and through the
/// Session; both answer `expected`, and a printed model read back into the script holds.
fn paired(script: &str, expected: &str) {
    let request = if expected == "sat" { "(get-model)" } else { "" };
    let output = stdout(cli(
        &format!("(set-option :produce-models true){script}{request}"),
        &[],
    ));
    let (answer, model) = output.split_once('\n').unwrap();
    assert_eq!(answer, expected, "{script}\n{output}");
    if expected == "sat" {
        let readback = read_back(script, model);
        assert_eq!(stdout(cli(&readback, &[])), "sat\n", "{readback}");
    } else {
        assert!(model.is_empty(), "{output}");
    }
    let body: String = commands(script)
        .into_iter()
        .filter(|command| !command.starts_with("(set-logic") && !command.starts_with("(check-sat"))
        .collect();
    let mut session = session(&body);
    let status = session.check(&[], CheckLimits::default()).unwrap();
    match expected {
        "sat" => assert_eq!(status, CheckStatus::Sat, "{script}"),
        "unsat" => assert_eq!(status, CheckStatus::Unsat, "{script}"),
        _ => assert!(matches!(status, CheckStatus::Unknown(_)), "{script}"),
    }
}

#[test]
fn critique_cases_answer_their_reference_status_with_read_back_models() {
    let directory = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/uf-bv");
    let mut paths: Vec<_> = std::fs::read_dir(directory)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .collect();
    paths.sort();
    assert_eq!(paths.len(), 50);
    for path in paths {
        let stem = path.file_stem().unwrap().to_str().unwrap().to_owned();
        let expected = stem.rsplit('_').next().unwrap();
        paired(&std::fs::read_to_string(&path).unwrap(), expected);
    }
}

#[test]
fn equal_signature_functions_in_scopes_are_never_merged() {
    let output = stdout(cli(
        "(set-logic QF_UFBV)
        (push 1)(declare-fun g ((_ BitVec 4)) (_ BitVec 4))(declare-const z (_ BitVec 4))
        (assert (= (g z) z))(check-sat)(pop 1)
        (declare-fun f ((_ BitVec 4)) (_ BitVec 4))(declare-fun h ((_ BitVec 4)) (_ BitVec 4))
        (declare-const x (_ BitVec 4))(assert (distinct (f x) (h x)))(check-sat)",
        &[],
    ));
    assert_eq!(output, "sat\nsat\n");
    paired(
        "(set-logic QF_UFBV)(declare-fun f ((_ BitVec 4)) (_ BitVec 4))
        (declare-fun h ((_ BitVec 4)) (_ BitVec 4))(declare-const x (_ BitVec 4))
        (assert (distinct (f x) (h x)))(check-sat)",
        "sat",
    );
}

#[test]
fn narrow_arguments_keep_their_width() {
    paired(
        "(set-logic QF_UFBV)(declare-fun f ((_ BitVec 2)) Bool)
        (declare-const a (_ BitVec 2))(declare-const b (_ BitVec 2))(declare-const c (_ BitVec 2))
        (assert (distinct a b c))(assert (f a))(check-sat)",
        "sat",
    );
}

#[test]
fn argument_order_is_kept() {
    paired(
        "(set-logic QF_UFBV)(declare-fun f ((_ BitVec 4) (_ BitVec 4)) (_ BitVec 4))
        (declare-const x (_ BitVec 4))(declare-const y (_ BitVec 4))
        (assert (distinct (f x y) (f y x)))(check-sat)",
        "sat",
    );
}

#[test]
fn commuted_products_are_one_function_argument() {
    let declarations = "(set-logic QF_UFBV)(declare-fun f ((_ BitVec 32)) (_ BitVec 32))
        (declare-const x (_ BitVec 32))(declare-const y (_ BitVec 32))";
    paired(
        &format!("{declarations}(assert (distinct (f (bvmul x y)) (f (bvmul y x))))(check-sat)"),
        "unsat",
    );
    paired(
        &format!(
            "{declarations}(assert (distinct (f (bvsub x y)) (f (bvsub y x))))
            (assert (= (f (bvmul x y)) (bvmul y x)))(check-sat)"
        ),
        "sat",
    );
}

#[test]
fn uninterpreted_sorts_are_incomplete_before_translation() {
    let script = "(set-logic QF_UFBV)(declare-sort U 0)
        (declare-fun f ((_ BitVec 1)) (_ BitVec 1))
        (declare-const a U)(declare-const b U)(declare-const c U)
        (assert (distinct a b c))(assert (= (f #b0) #b1))(check-sat)(get-info :reason-unknown)";
    let output = cli(script, &[]);
    let text = String::from_utf8(output.stdout).unwrap();
    assert!(
        text.ends_with("unknown\n(:reason-unknown incomplete)\n"),
        "{text}"
    );
    assert!(!text.lines().any(|line| line == "sat" || line == "unsat"));
    let nullary = stdout(cli(
        "(set-logic QF_UFBV)(declare-sort U 0)(declare-const x (_ BitVec 1))
        (assert (= x #b1))(check-sat)(get-info :reason-unknown)",
        &[],
    ));
    assert_eq!(nullary, "unknown\n(:reason-unknown incomplete)\n");
    let mut session = session("(declare-sort U 0)(declare-const x (_ BitVec 1))");
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        CheckStatus::Unknown(UnknownReason::IncompleteReasoning)
    );
}

#[test]
fn unused_function_declarations_do_not_change_answers() {
    for unused in ["", "(declare-fun g ((_ BitVec 8) Bool) (_ BitVec 3))"] {
        paired(
            &format!(
                "(set-logic QF_UFBV){unused}(declare-const x (_ BitVec 4))
                (assert (= (bvadd x #x1) #x0))(check-sat)"
            ),
            "sat",
        );
        paired(
            &format!(
                "(set-logic QF_UFBV){unused}(declare-const x (_ BitVec 4))
                (assert (= (bvadd x #x1) #x0))(assert (= x #x0))(check-sat)"
            ),
            "unsat",
        );
    }
}

#[test]
fn arities_widths_and_argument_shapes_agree_through_cli_and_session() {
    let bv = |width: u32| format!("(_ BitVec {width})");
    for width in [1, 64, 65, 1152, 4096] {
        let sort = bv(width);
        paired(
            &format!(
                "(set-logic QF_UFBV)(declare-fun f ({sort}) {sort})(declare-const x {sort})
                (declare-const y {sort})(assert (= x y))(assert (distinct (f x) (f y)))(check-sat)"
            ),
            "unsat",
        );
        paired(
            &format!(
                "(set-logic QF_UFBV)(declare-fun f ({sort}) {sort})(declare-const x {sort})
                (declare-const y {sort})(assert (distinct (f x) (f y)))(check-sat)"
            ),
            "sat",
        );
    }
    let arguments = |count: usize| vec![bv(2); count].join(" ");
    for arity in [1, 2, 3, 13] {
        let sorts = arguments(arity);
        let xs: String = (0..arity)
            .map(|i| format!("(declare-const x{i} (_ BitVec 2))"))
            .collect();
        let ys: String = (0..arity)
            .map(|i| format!("(declare-const y{i} (_ BitVec 2))"))
            .collect();
        let x: Vec<String> = (0..arity).map(|i| format!("x{i}")).collect();
        let y: Vec<String> = (0..arity).map(|i| format!("y{i}")).collect();
        let same: String = (0..arity)
            .map(|i| format!("(assert (= x{i} y{i}))"))
            .collect();
        let (x, y) = (x.join(" "), y.join(" "));
        paired(
            &format!(
                "(set-logic QF_UFBV)(declare-fun f ({sorts}) (_ BitVec 3)){xs}{ys}{same}
                (assert (distinct (f {x}) (f {y})))(check-sat)"
            ),
            "unsat",
        );
        paired(
            &format!(
                "(set-logic QF_UFBV)(declare-fun f ({sorts}) (_ BitVec 3)){xs}{ys}
                (assert (distinct (f {x}) (f {y})))(check-sat)"
            ),
            "sat",
        );
    }
    paired(
        "(set-logic QF_UFBV)(declare-fun p (Bool (_ BitVec 4)) Bool)
        (declare-fun g ((_ BitVec 4)) (_ BitVec 4))(declare-fun f ((_ BitVec 4)) (_ BitVec 4))
        (declare-const x (_ BitVec 8))(declare-const b Bool)
        (assert (p b (f (g ((_ extract 3 0) x)))))
        (assert (not (p (not (not b)) (f (g ((_ extract 7 4) ((_ rotate_left 4) x)))))))
        (assert (= ((_ zero_extend 4) (f (concat ((_ extract 1 0) x) ((_ repeat 2) #b0)))) x))
        (check-sat)",
        "unsat",
    );
    paired(
        "(set-logic QF_UFBV)(declare-fun p (Bool (_ BitVec 4)) Bool)
        (declare-fun g ((_ BitVec 4)) (_ BitVec 4))(declare-fun f ((_ BitVec 4)) (_ BitVec 4))
        (declare-const x (_ BitVec 8))(declare-const b Bool)
        (assert (p b (f (g ((_ extract 3 0) x)))))
        (assert (not (p (not b) (f (g ((_ extract 7 4) x))))))
        (assert (= ((_ sign_extend 4) (f (concat ((_ extract 1 0) x) ((_ repeat 2) #b0)))) x))
        (check-sat)",
        "sat",
    );
}

#[test]
fn get_value_evaluates_applications_with_the_printed_tables() {
    let output = stdout(cli(
        "(set-option :produce-models true)(set-logic QF_UFBV)
        (declare-fun f ((_ BitVec 4)) (_ BitVec 4))(declare-fun p (Bool) Bool)
        (declare-const x (_ BitVec 4))(declare-const y (_ BitVec 4))
        (assert (= x #x3))(assert (= y #x5))(assert (= (f #x4) #x7))
        (assert (= (f #x3) #x5))(assert (= (f #x5) #x9))(assert (p true))
        (check-sat)(get-value ((f (bvadd x #x1)) (f (f x)) (p (bvult x y))))
        (get-value ((f #xf)))(get-model)",
        &[],
    ));
    let lines: Vec<_> = output.lines().collect();
    assert_eq!(lines[0], "sat");
    assert_eq!(
        lines[1],
        "(((f (bvadd x #x1)) #b0111) ((f (f x)) #b1001) ((p (bvult x y)) true))"
    );
    let table = lines
        .iter()
        .find(|line| line.contains("(define-fun |f|"))
        .unwrap();
    let default = table
        .rsplit(' ')
        .find(|token| token.starts_with("#b"))
        .unwrap()
        .trim_end_matches(')');
    assert_eq!(lines[2], format!("(((f #xf) {default}))"));
}

#[test]
fn definitions_apply_functions_and_scopes_redeclare_them() {
    paired(
        "(set-logic QF_UFBV)(declare-fun f ((_ BitVec 4)) (_ BitVec 4))
        (define-fun g ((a (_ BitVec 4))) (_ BitVec 4) (f (bvadd a #x1)))
        (define-fun h ((a (_ BitVec 4))) (_ BitVec 4) (g (g a)))
        (declare-const x (_ BitVec 4))
        (assert (distinct (h x) (f (bvadd #x1 (f (bvadd x #x1))))))(check-sat)",
        "unsat",
    );
    let output = stdout(cli(
        "(set-option :produce-models true)(set-logic QF_UFBV)(declare-const x (_ BitVec 4))
        (push 1)(declare-fun f ((_ BitVec 4)) (_ BitVec 4))
        (assert (distinct (f x) (f x)))(check-sat)(pop 1)
        (declare-fun f ((_ BitVec 4) Bool) Bool)(assert (f x true))(assert (not (f x false)))
        (check-sat)(get-value ((f x true)))",
        &[],
    ));
    assert_eq!(output, "unsat\nsat\n(((f x true) true))\n");
}

#[test]
fn scopes_and_assumptions_never_carry_a_refutation() {
    let output = stdout(cli(
        "(set-logic QF_UFBV)(declare-fun f ((_ BitVec 4)) (_ BitVec 4))
        (declare-const x (_ BitVec 4))(declare-const y (_ BitVec 4))(declare-const p Bool)
        (assert (distinct (f x) (f y)))(assert (=> p (= x y)))
        (check-sat-assuming (p))(check-sat)
        (push 1)(assert (= x y))(check-sat)(pop 1)(check-sat)
        (push 1)(assert (= (bvadd x #x1) (bvadd y #x1)))(check-sat)(pop 1)(check-sat)",
        &[],
    ));
    assert_eq!(output, "unsat\nsat\nunsat\nsat\nunsat\nsat\n");
    let mut session = session(
        "(declare-fun f ((_ BitVec 4)) (_ BitVec 4))
        (declare-const x (_ BitVec 4))(declare-const y (_ BitVec 4))(declare-const p Bool)
        (assert (distinct (f x) (f y)))(assert (=> p (= x y)))",
    );
    let equal = elaborate(&mut session, forms("p").remove(0)).unwrap().term;
    assert_eq!(
        session.check(&[equal], CheckLimits::default()).unwrap(),
        CheckStatus::Unsat
    );
    assert!(session.current_model_handle().is_none());
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        CheckStatus::Sat
    );
}

#[test]
fn stopped_function_check_recovers() {
    let mut session = session(
        "(declare-fun f ((_ BitVec 4)) (_ BitVec 4))(declare-const x (_ BitVec 4))
        (assert (= (f x) #x1))",
    );
    let cancellation = CancellationToken::new();
    cancellation.cancel();
    assert!(matches!(
        session
            .check(
                &[],
                CheckLimits {
                    cancellation: Some(cancellation),
                    ..CheckLimits::default()
                }
            )
            .unwrap(),
        CheckStatus::Unknown(UnknownReason::Stopped(_))
    ));
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        CheckStatus::Sat
    );
    let output = stdout(cli(
        "(set-logic QF_UFBV)(set-option :timeout 1)(declare-fun f ((_ BitVec 4096)) (_ BitVec 4096))
        (declare-const x (_ BitVec 4096))(declare-const y (_ BitVec 4096))
        (assert (bvult (f (bvmul x y)) (f (bvmul y x))))(check-sat)(get-info :reason-unknown)",
        &[],
    ));
    assert_eq!(output, "unknown\n(:reason-unknown timeout)\n");
}

#[test]
fn refusals_are_named() {
    let output = cli(
        "(set-logic QF_UFBV)(declare-fun f (Int) (_ BitVec 4))
        (declare-fun a () (Array (_ BitVec 4) (_ BitVec 4)))(check-sat)",
        &[],
    );
    let text = String::from_utf8(output.stdout).unwrap();
    let lines: Vec<_> = text.lines().collect();
    assert_eq!(lines.len(), 3, "{text}");
    assert!(lines[0].starts_with("(error ") && lines[1].starts_with("(error "));
    assert_eq!(lines[2], "sat");
    let output = cli(
        "(set-option :produce-unsat-cores true)(set-logic QF_UFBV)
        (declare-fun f ((_ BitVec 4)) (_ BitVec 4))(declare-const x (_ BitVec 4))
        (assert (! (distinct (f x) (f x)) :named a))(check-sat)(get-unsat-core)
        (get-unsat-assumptions)",
        &[],
    );
    let text = String::from_utf8(output.stdout).unwrap();
    let (_, after) = text.split_once("unsat\n").unwrap();
    assert_eq!(after.lines().count(), 2, "{text}");
    // A certify build publishes the checked core; unsat assumptions stay unsupported.
    if cfg!(feature = "certify") {
        assert_eq!(after, "(a)\nunsupported\n", "{text}");
    } else {
        assert!(after
            .lines()
            .all(|line| line == "unsupported" || line.starts_with("(error ")));
    }
    assert!(matches!(
        Session::try_with_config(SessionConfig {
            logic: Logic::QfUfBv,
            proof_mode: ProofMode::Enabled
        }),
        Err(SessionError::UnsupportedProofLogic(Logic::QfUfBv))
    ));
}
