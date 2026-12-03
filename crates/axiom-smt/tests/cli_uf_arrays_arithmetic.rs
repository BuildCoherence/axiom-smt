//! QF_UFLRA, QF_UFLIA, QF_UFIDL, QF_AUFLIA and QF_ALIA through the real binary: the script route
//! answers SAT with a total model of every constant and function, printed only after every live
//! assertion evaluates true on that printed model. Scalar congruence and recorded array refutations publish only
//! after common admission and checked arithmetic, in both builds. Array discovery refutations
//! publish only after checked replay of kernel-derived clauses.

use std::io::{ErrorKind, Write};
use std::process::{Command, Output, Stdio};

fn transcript(script: &str, args: &[&str]) -> Output {
    let mut child = Command::new(env!("CARGO_BIN_EXE_axiom-smt"))
        .args(args)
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

#[test]
fn nested_array_path_refutations_preserve_scopes_and_index_guards() {
    for logic in ["QF_AUFLIA", "QF_ALIA"] {
        let output = transcript(
            &format!(
                "(set-logic {logic})\
                 (declare-fun a () (Array Int (Array Int Int)))\
                 (declare-fun b () (Array Int (Array Int Int)))\
                 (declare-fun c () (Array Int (Array Int Int)))\
                 (declare-fun u () (Array Int Int))\
                 (declare-fun i () Int)(declare-fun j () Int)\
                 (push 1)(assert (= a b))(assert (= b c))\
                 (assert (not (= a c)))(check-sat)(pop 1)\
                 (assert (= b (store a i u)))\
                 (push 1)(assert (= i j))(assert (not (= (select b j) u)))\
                 (check-sat)(pop 1)\
                 (push 1)(assert (distinct i j))(assert (not (= (select b j) u)))\
                 (check-sat)(pop 1)\
                 (push 1)(assert (distinct i j))\
                 (assert (not (= (select a j) (select b j))))(check-sat)(pop 1)\
                 (push 1)(assert (= i j))\
                 (assert (not (= (select a j) (select b j))))(check-sat)(pop 1)\
                 (check-sat)(exit)"
            ),
            &["--competition=incremental"],
        );
        assert!(output.status.success(), "{logic}: {output:?}");
        assert!(output.stderr.is_empty(), "{logic}: {output:?}");
        assert_eq!(
            lines(&output),
            ["unsat", "unsat", "sat", "unsat", "sat", "sat"],
            "{logic}: {output:?}"
        );
    }
}

fn quantified_nonlinear_incremental(logic: &str, sort: &str) {
    let datatype = if logic == "UFDTNIA" {
        "(declare-datatype Box ((box (field Int))))(declare-fun b () Box)"
    } else {
        ""
    };
    let outside = if sort == "Real" { "Int" } else { "Real" };
    let output = transcript(
        &format!(
            "(set-logic {logic}){datatype}(declare-fun x () {sort})\
             (declare-fun ignored (Bool) {sort})\
             (define-fun unused () Bool (forall ((y {sort})) false))(check-sat)\
             (push 1)(assert (= x 0))(check-sat)(assert (= x 1))(check-sat)\
             (pop 1)(check-sat)(push 1)(assert (forall ((y {sort})) false))\
             (check-sat)(pop 1)(check-sat)(push 1)(define-sort Outside () {outside})(declare-fun outside () Outside)\
             (check-sat)(pop 1)(check-sat)(exit)"
        ),
        &["--competition=incremental"],
    );
    assert!(output.status.success(), "{logic}: {output:?}");
    assert!(output.stderr.is_empty(), "{logic}: {output:?}");
    let answers = lines(&output);
    let quantified_refutation = if cfg!(feature = "certify") {
        "unsat"
    } else {
        "unknown"
    };
    assert!(
        !answers.iter().any(|line| line.starts_with("(error ")),
        "{logic}: {answers:?}"
    );
    assert_eq!(
        answers
            .iter()
            .filter(|line| matches!(line.as_str(), "sat" | "unsat" | "unknown"))
            .map(String::as_str)
            .collect::<Vec<_>>(),
        [
            "sat",
            "sat",
            "unsat",
            "sat",
            quantified_refutation,
            "sat",
            "unknown",
            "sat"
        ],
        "{logic}: {answers:?}"
    );
}

#[test]
fn quantified_nonlinear_ufnia_incremental_recovers() {
    quantified_nonlinear_incremental("UFNIA", "Int");
}

#[test]
fn quantified_nonlinear_aufnira_incremental_recovers() {
    quantified_nonlinear_incremental("AUFNIRA", "Int");
}

#[test]
fn quantified_nonlinear_ufdtnia_incremental_recovers() {
    quantified_nonlinear_incremental("UFDTNIA", "Int");
}

#[test]
fn quantified_nonlinear_ufnra_incremental_recovers() {
    quantified_nonlinear_incremental("UFNRA", "Real");
}

#[test]
fn zero_divisor_models_keep_total_tables_through_arithmetic_and_uf() {
    for logic in ["QF_UFNIA", "QF_ANIA", "QF_NIA"] {
        let output = transcript(
            &format!(
            "(set-option :produce-models true)(set-logic {logic})(declare-const d Int)(assert (= d 0))\
             (assert (= (div 5 d) 7))(assert (= (mod 5 d) 3))\
             (assert (= (div 8 2) 4))(check-sat)(get-model)"
            ),
            &[],
        );
        let text = String::from_utf8(output.stdout).unwrap();
        assert!(text.starts_with("sat\n"), "{logic}: {text}");
        assert!(
            text.contains("(define-fun div ((x!0 Int) (x!1 Int)) Int"),
            "{text}"
        );
        assert!(
            text.contains("(define-fun mod ((x!0 Int) (x!1 Int)) Int"),
            "{text}"
        );
    }
}

#[test]
fn zero_divisor_rows_use_values_and_ignore_inactive_preferences() {
    let output = transcript(
        "(set-option :produce-models true)(set-logic QF_UFNIA)(declare-const d Int)(declare-fun f (Bool) Int)\
         (assert (= d 0))(assert (= (div 5 d) 7))(assert (= (div 6 d) 9))\
         (assert (= (div (+ 2 3) d) 7))(assert (= (f true) (mod 5 d)))\
         (assert (= (f true) 3))(assert (= (ite true (div 5 d) (div 6 d)) 7))\
         (check-sat)(get-model)",
        &[],
    );
    let text = String::from_utf8(output.stdout).unwrap();
    assert!(text.starts_with("sat\n"), "{text}");
    assert!(text.contains("(define-fun div"), "{text}");
    assert!(text.contains("(define-fun mod"), "{text}");
}

#[test]
fn exceptional_tables_survive_array_and_datatype_reconstruction() {
    for (logic, declarations, assertion) in [
        (
            "QF_ANIA",
            "(declare-const a (Array Int Int))",
            "(= (select a 0) (div 5 d))",
        ),
        (
            "QF_UFDTNIA",
            "(declare-datatype Box ((box (val Int)))) (declare-const b Box)",
            "(= b (box (div 5 d)))",
        ),
    ] {
        let output = transcript(
            &format!(
                "(set-option :produce-models true)(set-logic {logic})(declare-const d Int)\
             {declarations}(assert (= d 0))(assert (= (div 5 d) 7))\
             (assert {assertion})(check-sat)(get-model)"
            ),
            &[],
        );
        let text = String::from_utf8(output.stdout).unwrap();
        assert!(text.starts_with("sat\n"), "{logic}: {text}");
        assert!(text.contains("(define-fun div"), "{text}");
    }
}

#[test]
fn exceptional_defaults_cover_uf_arguments_and_inactive_branches() {
    for (logic, sort, operator) in [
        ("QF_UFNIA", "Int", "div"),
        ("QF_UFNIA", "Int", "mod"),
        ("QF_UFNRA", "Real", "/"),
    ] {
        for term in [
            format!("({operator} 5 d)"),
            format!("(ite (= d 0) 7 ({operator} 5 d))"),
        ] {
            let output = transcript(
                &format!(
                    "(set-option :produce-models true)(set-logic {logic})\
                 (declare-const d {sort})(declare-fun f ({sort}) {sort})\
                 (assert (= d 0))(assert (= (f {term}) 9))(check-sat)(get-model)"
                ),
                &[],
            );
            let text = String::from_utf8(output.stdout).unwrap();
            assert!(text.starts_with("sat\n"), "{operator}: {term}: {text}");
            assert!(text.contains(&format!("(define-fun {operator}")), "{text}");
        }
    }
}

#[test]
fn quantified_array_routes_recover_after_pop_and_reset() {
    for logic in ["ALIA", "ANIA"] {
        for globals in [false, true] {
            let called = if globals {
                "q"
            } else {
                "(forall ((x Int)) false)"
            };
            let output = transcript(
                &format!(
                    "(set-option :global-declarations {globals})(set-logic {logic})\
                     (push 1)(assert (! (forall ((x Int)) false) :named q))(check-sat)\
                     (pop 1)(check-sat)(push 1)(assert {called})(check-sat)\
                     (reset-assertions)(check-sat)"
                ),
                &[],
            );
            assert!(output.status.success(), "{logic} {globals}: {output:?}");
            assert_eq!(
                lines(&output),
                ["unknown", "sat", "unknown", "sat"],
                "{logic} {globals}"
            );
        }
    }
}

#[test]
fn quantified_array_global_definitions_keep_reached_labels_live() {
    for logic in ["ALIA", "ANIA"] {
        let output = transcript(
            &format!(
                "(set-option :global-declarations true)(set-logic {logic})\
                 (push 1)(assert (! (forall ((x Int)) false) :named q))\
                 (define-fun p () Bool q)(pop 1)(assert p)(check-sat)"
            ),
            &[],
        );
        assert!(output.status.success(), "{logic}: {output:?}");
        assert_eq!(lines(&output), ["unknown"], "{logic}");
    }
}

#[test]
fn quantified_array_incremental_profile_keeps_success_and_statuses() {
    for logic in ["ALIA", "ANIA"] {
        let output = transcript(
            &format!(
                "(set-option :print-success true)(set-logic {logic})(check-sat)(push 1)\
                 (assert (exists ((x Int)) false))(check-sat)(pop 1)(check-sat)(exit)"
            ),
            &["--competition=incremental"],
        );
        assert!(output.status.success(), "{logic}: {output:?}");
        let answers = lines(&output);
        assert_eq!(
            answers
                .iter()
                .filter(|line| matches!(line.as_str(), "sat" | "unsat" | "unknown"))
                .map(String::as_str)
                .collect::<Vec<_>>(),
            ["sat", "unknown", "sat"],
            "{logic}: {answers:?}"
        );
        assert!(answers.iter().any(|line| line == "success"));
    }
}

/// `(logic, declarations, a satisfiable assertion, an unsatisfiable pair)` per logic.
const LOGICS: [(&str, &str, &str, &str); 5] = [
    (
        "QF_UFLRA",
        "(declare-fun x () Real)(declare-fun y () Real)(declare-fun f (Real) Real)",
        "(assert (and (= (- x y) 1.0) (not (= (f x) (f y)))))",
        "(assert (= x y))(assert (not (= (f x) (f y))))",
    ),
    (
        "QF_UFLIA",
        "(declare-fun x () Int)(declare-fun y () Int)(declare-fun f (Int) Int)",
        "(assert (and (= (+ x 1) (* 2 y)) (< (f x) (f y))))",
        "(assert (= (+ x 1) (+ y 1)))(assert (< (f x) (f y)))",
    ),
    (
        "QF_UFIDL",
        "(declare-fun x () Int)(declare-fun y () Int)(declare-fun f (Int) Int)",
        "(assert (and (<= (- x y) 3) (distinct (f x) (f y))))",
        "(assert (= (- x y) 0))(assert (distinct (f x) (f y)))",
    ),
    (
        "QF_AUFLIA",
        "(declare-fun a () (Array Int Int))(declare-fun i () Int)(declare-fun f (Int) Int)",
        "(assert (= (f (select (store a i 3) i)) (+ (f 3) 0)))",
        "(assert (not (= (f (select (store a i 3) i)) (f 3))))",
    ),
    (
        "QF_ALIA",
        "(declare-fun a () (Array Int Int))(declare-fun b () (Array Int Int))(declare-fun i () Int)",
        "(assert (and (not (= a b)) (= (select a i) (select b i))))",
        "(assert (= b (store a i (select a i))))(assert (not (= a b)))",
    ),
];

/// The answer to the unsatisfiable pair of `logic`: `unsat` where a checked refutation is published.
fn refuted(logic: &str) -> &'static str {
    if matches!(
        logic,
        "QF_UFLRA" | "QF_UFLIA" | "QF_UFIDL" | "QF_AUFLIA" | "QF_ALIA"
    ) {
        "unsat"
    } else {
        "unknown"
    }
}

#[test]
fn every_logic_answers_sat_and_checked_scalar_refutations_publish() {
    for (logic, declarations, sat, unsat) in LOGICS {
        let output = transcript(
            &format!("(set-logic {logic}){declarations}{sat}(check-sat)"),
            &[],
        );
        assert!(output.status.success(), "{logic}: {output:?}");
        assert_eq!(lines(&output), ["sat"], "{logic}");
        // The reason is asked only after an `unknown`: after an `unsat` the request is an error.
        let reason = if refuted(logic) == "unsat" {
            ""
        } else {
            "(get-info :reason-unknown)"
        };
        let output = transcript(
            &format!("(set-logic {logic}){declarations}{unsat}(check-sat){reason}"),
            &[],
        );
        assert!(output.status.success(), "{logic}: {output:?}");
        if refuted(logic) == "unsat" {
            assert_eq!(lines(&output), ["unsat"], "{logic}");
        } else {
            assert_eq!(
                lines(&output),
                ["unknown", "(:reason-unknown incomplete)"],
                "{logic}: a refutation of the abstraction is never published"
            );
        }
        let competition = transcript(
            &format!("(set-option :print-success false)(set-logic {logic}){declarations}{unsat}(check-sat)(exit)"),
            &["--competition"],
        );
        assert!(competition.status.success(), "{logic}: {competition:?}");
        assert_eq!(
            competition.stdout,
            format!("{}\n", refuted(logic)).as_bytes(),
            "{logic}"
        );
    }
}

#[test]
fn push_and_pop_scope_assertions() {
    for (logic, declarations, sat, unsat) in LOGICS {
        let output = transcript(
            &format!("(set-logic {logic}){declarations}(push 1){unsat}(check-sat)(pop 1){sat}(check-sat)"),
            &[],
        );
        assert!(output.status.success(), "{logic}: {output:?}");
        assert_eq!(lines(&output), [refuted(logic), "sat"], "{logic}");
    }
}

#[test]
fn the_model_validation_track_prints_a_total_model() {
    let script = "(set-option :print-success false)(set-option :produce-models true)\
        (set-logic QF_AUFLIA)(declare-fun f (Int Int) Int)(declare-fun a () (Array Int Int))\
        (declare-fun x () Int)(assert (= (f x 2) (select a x)))(assert (= (select a 3) (- 4)))\
        (assert (= x 3))(check-sat)(get-model)(exit)";
    let output = transcript(script, &["--competition=model-validation"]);
    assert!(output.status.success(), "{output:?}");
    let text = String::from_utf8(output.stdout).unwrap();
    assert!(text.starts_with("sat\n("), "{text}");
    assert!(text.contains("(define-fun |x| () Int 3)"), "{text}");
    assert!(
        text.contains("(define-fun |a| () (Array Int Int) (store ((as const (Array Int Int)) "),
        "{text}"
    );
    assert!(
        text.contains(
            "(define-fun |f| ((x!1 Int) (x!2 Int)) Int (ite (and (= x!1 3) (= x!2 2)) (- 4) "
        ),
        "{text}"
    );
}

#[test]
fn get_value_prints_constants_of_the_judged_model() {
    let output = transcript(
        "(set-option :produce-models true)(set-logic QF_UFLRA)(declare-fun x () Real)\
         (declare-fun f (Real) Real)(assert (= (f x) 2.5))(assert (= x (- 1.0)))(check-sat)\
         (get-value (x))",
        &[],
    );
    assert!(output.status.success(), "{output:?}");
    assert_eq!(lines(&output), ["sat", "((x (- 1.0)))"]);
}

#[test]
fn incremental_sort_aliases_follow_scopes_and_definitions() {
    let output = transcript(
        "(set-option :print-success true)(set-logic QF_AUFLIA)\
         (define-sort Index () Int)(define-sort Vector () (Array Index Index))\
         (declare-fun i () Index)(declare-fun a () Vector)\
         (define-fun read ((n Index)) Index (select a n))\
         (assert (= (read i) 7))(check-sat)(push 1)\
         (define-sort Local () Index)(declare-fun k () Local)\
         (assert (= k i))(check-sat)(pop 1)(define-sort Local () Bool)\
         (check-sat)(exit)",
        &["--competition=incremental"],
    );
    assert!(output.status.success(), "{output:?}");
    assert_eq!(
        lines(&output),
        [
            "success", "success", "success", "success", "success", "success", "success", "success",
            "sat", "success", "success", "success", "success", "sat", "success", "success", "sat",
            "success",
        ]
    );
}

#[test]
fn sort_alias_models_and_values_match_explicit_sorts() {
    let aliases = transcript(
        "(set-option :produce-models true)(set-logic QF_AUFLIA)\
         (define-sort Index () Int)(define-sort Vector (T) (Array Index T))\
         (declare-const i Index)(declare-fun a () (Vector Index))\
         (declare-fun f (Index) Index)(define-fun read ((n Index)) Index (select a n))\
         (assert (= i 0))(assert (= (read i) 7))(assert (= (f i) 4))\
         (check-sat)(get-model)(get-value (i a))",
        &[],
    );
    let expanded = transcript(
        "(set-option :produce-models true)(set-logic QF_AUFLIA)\
         (declare-const i Int)(declare-fun a () (Array Int Int))\
         (declare-fun f (Int) Int)(define-fun read ((n Int)) Int (select a n))\
         (assert (= i 0))(assert (= (read i) 7))(assert (= (f i) 4))\
         (check-sat)(get-model)(get-value (i a))",
        &[],
    );
    assert!(aliases.status.success(), "{aliases:?}");
    assert!(expanded.status.success(), "{expanded:?}");
    assert_eq!(aliases.stdout, expanded.stdout);
    let printed = String::from_utf8(aliases.stdout).unwrap();
    assert!(printed.starts_with("sat\n"), "{printed}");
    assert!(printed.contains("(Array Int Int)"), "{printed}");
    assert!(!printed.contains("Vector"), "{printed}");
    assert!(!printed.contains("Index"), "{printed}");
}

#[test]
fn shapes_outside_the_judge_are_unknown_and_unread_commands_are_refused() {
    for script in [
        "(set-logic QF_UFLIA)(declare-sort U 0)(declare-fun a () (Array U Int))",
        "(set-logic QF_AUFLIA)(declare-fun a () (Array Int Real))(assert (= (select a 0) 0.0))",
        "(set-logic QF_UFLRA)(declare-fun x () Int)(assert (> x 0))",
    ] {
        let output = transcript(
            &format!("{script}(check-sat)(get-info :reason-unknown)"),
            &[],
        );
        assert!(output.status.success(), "{script}: {output:?}");
        assert_eq!(
            lines(&output),
            ["unknown", "(:reason-unknown incomplete)"],
            "{script}"
        );
    }
    let output = transcript(
        "(set-logic QF_ALIA)(define-sort A () (Array Int Int))(declare-fun i () Int)\
         (assert (> i 0))(check-sat)",
        &[],
    );
    assert_eq!(lines(&output), ["sat"]);
}

#[test]
fn boolean_array_elements_publish_judged_models_and_values() {
    let output = transcript(
        "(set-option :produce-models true)(set-logic QF_AUFLIA)\
         (declare-fun a () (Array Int Bool))(declare-fun p () Bool)(declare-fun q () Bool)\
         (assert (= p (select a 0)))(assert (= q (select a 1)))\
         (assert p)(assert (not q))\
         (check-sat)(get-model)(get-value (p q))",
        &[],
    );
    assert!(output.status.success(), "{output:?}");
    let answers = lines(&output);
    assert_eq!(answers[0], "sat");
    assert_eq!(answers.last().unwrap(), "((p true) (q false))");
    assert!(
        String::from_utf8_lossy(&output.stdout).contains("(Array Int Bool)"),
        "{output:?}"
    );
}

#[test]
fn boolean_argument_functions_publish_judged_models() {
    let output = transcript(
        "(set-option :produce-models true)(set-logic QF_UFLIA)(declare-fun f (Bool) Int)(declare-fun x () Int)(assert (> (f (> x 0)) 0))(check-sat)(get-model)",
        &[],
    );
    assert!(output.status.success(), "{output:?}");
    assert_eq!(lines(&output)[0], "sat");
    assert!(
        String::from_utf8_lossy(&output.stdout).contains("(x!1 Bool)"),
        "{output:?}"
    );
}

#[cfg(feature = "proofs")]
#[test]
fn proof_mode_refuses_the_logics() {
    for (logic, declarations, sat, _) in LOGICS {
        let output = transcript(
            &format!("(set-logic {logic}){declarations}{sat}(check-sat)"),
            &["--proofs"],
        );
        assert!(!output.status.success(), "{output:?}");
        assert_eq!(
            lines(&output)[0],
            format!("(error \"{logic}: proofs are not produced for this logic\")"),
        );
    }
}

#[test]
fn declared_sorts_and_scoped_aliases_preserve_ground_checks() {
    for arguments in [&[][..], &["--competition=incremental"][..]] {
        let output = transcript(
            "(set-option :print-success true)(set-logic QF_UFLIA)(declare-sort U 0)(declare-fun x () Int)\
             (assert (= x 1))(check-sat)(push 1)(define-sort Alias () U)\
             (check-sat)(pop 1)(check-sat)(exit)",
            arguments,
        );
        assert!(output.status.success(), "{output:?}");
        assert_eq!(
            lines(&output),
            [
                "success", "success", "success", "success", "success", "sat", "success", "success",
                "sat", "success", "sat", "success"
            ]
        );
    }
}

#[test]
fn free_sort_models_preserve_constant_values_and_popped_scopes() {
    for logic in ["QF_UFLIA", "QF_UFIDL", "QF_AUFLIA", "QF_ALIA"] {
        let tail = if matches!(logic, "QF_AUFLIA" | "QF_ALIA") {
            "(declare-fun arr () (Array Int Int))(assert (= (select arr 0) x))"
        } else {
            "(declare-fun z () Int)(assert (= z 0))"
        };
        let output = transcript(
            &format!(
                "(set-option :produce-models true)(set-logic {logic})\
                 (declare-fun x () Int)(declare-fun flag () Bool)\
                 (assert (= x 2))(assert flag)(push 1)\
                 (declare-sort U 0)(define-sort V () U)\
                 (declare-fun a () V)(declare-fun b () U)(declare-fun f (U) Int)\
                 (assert (= a b))(assert (= (f a) 3))\
                 (check-sat)(get-value (a))(get-value (b))(get-value (x flag))\
                 (pop 1){tail}(check-sat)(get-value (x flag))(exit)"
            ),
            &[],
        );
        assert!(output.status.success(), "{logic}: {output:?}");
        let got = lines(&output);
        assert_eq!(got.len(), 6, "{logic}: {output:?}");
        assert_eq!(got[0], "sat", "{logic}: {output:?}");
        assert!(got[1].starts_with("((a "), "{logic}: {output:?}");
        assert_eq!(got[1].replacen("((a ", "((b ", 1), got[2]);
        assert_eq!(
            &got[3..],
            ["((x 2) (flag true))", "sat", "((x 2) (flag true))"]
        );
    }
}

#[test]
fn free_sort_fallback_never_accepts_a_contradictory_original() {
    let output = transcript(
        "(set-logic QF_AUFLIA)(declare-sort U 0)\
         (declare-fun a () U)(declare-fun b () U)\
         (assert (= a b))(assert (distinct a b))(check-sat)(exit)",
        &[],
    );
    assert!(output.status.success(), "{output:?}");
    let got = lines(&output);
    assert!(got == ["unsat"] || got == ["unknown"], "{output:?}");
}

#[test]
fn free_sort_fallback_preserves_theory_symbol_refusal() {
    let output = transcript(
        "(set-logic QF_UFLIA)(declare-sort U 0)(declare-fun a () U)\
         (declare-fun |not| (Bool) Bool)(assert (= a a))\
         (assert (not true))(check-sat)(exit)",
        &[],
    );
    assert!(output.status.success(), "{output:?}");
    assert_eq!(lines(&output), ["unknown"], "{output:?}");
}
