#![cfg(feature = "certify")]

use std::collections::HashSet;
use std::io::Write;
use std::process::{Command, Stdio};

use axiom_smt::reader::{ReadOutcome, SExpr, SExprKind, SExprReader};

const ERROR: &str = "(error \"command failed\")\n";
const PREFIX: &str =
    "(set-option :print-success false)(set-option :produce-unsat-cores true)(set-logic QF_UF)";
const SINGLE: &str = "(set-option :print-success false)(set-logic QF_UF)";
const CONTRADICTION: &str = "(declare-fun p () Bool)(declare-fun q () Bool)\
    (assert (! p :named a))(assert (! (not p) :named b))(assert (! q :named c))(check-sat)";
const SHRINK_FIXTURE: &str = include_str!("../src/engine/unsat_core_shrink_fixture.smt2");

fn run_child(flag: &str, input: &str, file: Option<&std::path::Path>) -> (bool, String) {
    let mut command = Command::new(env!("CARGO_BIN_EXE_axiom-smt"));
    command
        .arg(flag)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    if let Some(file) = file {
        command.arg(file);
    }
    let mut child = command.spawn().unwrap();
    // A run that stops at an error may close stdin before reading all of it.
    let _ = child.stdin.take().unwrap().write_all(input.as_bytes());
    let output = child.wait_with_output().unwrap();
    assert!(output.stderr.is_empty(), "{output:?}");
    (
        output.status.success(),
        String::from_utf8(output.stdout).unwrap(),
    )
}

fn track(input: &str) -> (bool, String) {
    run_child("--competition=unsat-core", input, None)
}

fn golden(input: &str, expected: &str, succeeds: bool) {
    assert_eq!(track(input), (succeeds, expected.to_owned()), "{input}");
}

fn forms(source: &str) -> Vec<SExpr> {
    let mut reader = SExprReader::new("track.smt2");
    reader.feed(source.as_bytes()).unwrap();
    reader.finish();
    let mut forms = Vec::new();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        forms.push(form);
    }
    forms
}

fn head(form: &SExpr) -> &str {
    match &form.kind {
        SExprKind::List(items) => match items.first().map(|item| &item.kind) {
            Some(SExprKind::Atom(token)) => &token.text,
            _ => "",
        },
        SExprKind::Atom(_) => "",
    }
}

/// The body and root `:named` symbol of a named `assert` form.
fn named_assertion(form: &SExpr) -> Option<(&SExpr, &str)> {
    let SExprKind::List(items) = &form.kind else {
        return None;
    };
    let SExprKind::List(annotation) = &items.get(1)?.kind else {
        return None;
    };
    match annotation.as_slice() {
        [bang, body, keyword, name] => match (&bang.kind, &keyword.kind, &name.kind) {
            (SExprKind::Atom(bang), SExprKind::Atom(keyword), SExprKind::Atom(name))
                if bang.text == "!" && keyword.text == ":named" =>
            {
                Some((body, &name.text))
            }
            _ => None,
        },
        _ => None,
    }
}

/// Names of a core line, unquoted.
fn core_names(line: &str) -> HashSet<String> {
    let [core] = forms(line).try_into().unwrap();
    let SExprKind::List(items) = &core.kind else {
        panic!("core is a list: {line}");
    };
    items
        .iter()
        .map(|item| match &item.kind {
            SExprKind::Atom(token) => token.text.clone(),
            SExprKind::List(_) => panic!("core lists symbols: {line}"),
        })
        .collect()
}

/// Re-solves `body` with only the named assertions in `core` through the Single Query track, as
/// the competition's validators re-solve a returned core.
fn validate(body: &str, core: &str) -> (bool, String) {
    let core = core_names(core);
    let mut script = String::from(SINGLE);
    for form in forms(body) {
        match head(&form) {
            "check-sat" | "get-unsat-core" | "exit" | "set-option" | "set-logic" => {}
            // The Single Query track admits no names, so a kept assertion loses its own.
            "assert" if named_assertion(&form).is_some() => {
                let (term, name) = named_assertion(&form).unwrap();
                if core.contains(name) {
                    script.push_str(&format!(
                        "(assert {})",
                        &body[term.span.start..term.span.end]
                    ));
                }
            }
            _ => script.push_str(&body[form.span.start..form.span.end]),
        }
    }
    script.push_str("(check-sat)");
    run_child("--competition=single-query", &script, None)
}

fn assert_core_refutes(body: &str, core: &str) {
    assert_eq!(
        validate(body, core),
        (true, String::from("unsat\n")),
        "{core}"
    );
}

#[test]
fn unsat_core_track_answers_a_checked_core() {
    golden(
        &format!("{PREFIX}{CONTRADICTION}(get-unsat-core)(exit)"),
        "unsat\n(a b)\n",
        true,
    );
    assert_core_refutes(CONTRADICTION, "(a b)");
    assert_eq!(
        validate(CONTRADICTION, "(a c)"),
        (true, String::from("sat\n"))
    );
    golden(
        &format!("{PREFIX}{CONTRADICTION}(get-unsat-core)"),
        "unsat\n(a b)\n",
        true,
    );
}

#[test]
fn unsat_core_track_withholds_routes_without_core_support() {
    for logic in ["QF_ALIA", "QF_UFNIA"] {
        assert_eq!(
            run_child(
                "--competition=single-query",
                &format!(
                    "(set-option :print-success false)(set-logic {logic})\
                     (declare-fun x () Int)(assert (= x 0))(assert (= x 1))\
                     (check-sat)(exit)"
                ),
                None,
            ),
            (true, "unsat\n".to_owned()),
        );
        golden(
            &format!(
                "(set-option :print-success false)(set-option :produce-unsat-cores true)\
                      (set-logic {logic})(declare-fun x () Int)\
                      (assert (! (= x 0) :named a))(assert (! (= x 1) :named b))\
                      (check-sat)(get-unsat-core)"
            ),
            &format!("unknown\n{ERROR}"),
            false,
        );
    }
}

#[test]
fn unsat_core_track_answers_a_qf_auflia_core() {
    let declarations = "(declare-fun a () (Array Int Int))(declare-fun f (Int) Int)";
    golden(
        &format!(
            "(set-option :print-success false)(set-option :produce-unsat-cores true)\
             (set-logic QF_AUFLIA){declarations}\
             (assert (! (> (f 0) 0) :named positive))\
             (assert (! (<= (f 0) 0) :named nonpositive))\
             (assert (! (= (select a 0) (f 1)) :named unused))\
             (check-sat)(get-unsat-core)(exit)"
        ),
        "unsat\n(positive nonpositive)\n",
        true,
    );
    assert_eq!(
        run_child(
            "--competition=single-query",
            &format!(
                "(set-option :print-success false)(set-logic QF_AUFLIA){declarations}\
                 (assert (> (f 0) 0))(assert (<= (f 0) 0))(check-sat)(exit)"
            ),
            None,
        ),
        (true, "unsat\n".to_owned()),
    );
}

#[test]
fn unsat_core_track_withholds_nonlinear_refutations_without_a_checked_core() {
    golden(
        "(set-option :print-success false)(set-option :produce-unsat-cores true)\
         (set-logic QF_NIA)(declare-fun x () Int)\
         (assert (! (= x 0) :named a))(assert (! (= x 1) :named b))\
         (check-sat)(get-unsat-core)",
        &format!("unknown\n{ERROR}"),
        false,
    );
}

/// The file shape of rules 5.1 as the scrambler writes it with `-gen-unsat-core true`: the
/// print-success option first, the produce-unsat-cores option second, every assertion named
/// `smtcomp<N>`, and one get-unsat-core after the check.
#[test]
fn unsat_core_track_answers_the_scrambled_benchmark_shape() {
    let body = "(declare-fun x1 () Bool)\n(declare-fun x2 () Bool)\n\
        (assert (! x1 :named smtcomp1))\n(assert (! (or x2 (not x1)) :named smtcomp2))\n\
        (assert (! (not x2) :named smtcomp3))\n(assert (! true :named smtcomp4))\n(check-sat)\n";
    golden(
        &format!(
            "(set-option :print-success false)\n(set-option :produce-unsat-cores true)\n\
             (set-logic QF_UF)\n{body}(get-unsat-core)\n(exit)\n"
        ),
        "unsat\n(smtcomp1 smtcomp2 smtcomp3)\n",
        true,
    );
    assert_core_refutes(body, "(smtcomp1 smtcomp2 smtcomp3)");
}

/// The scrambled QF_DT and QF_UFDT shapes, answered by the datatype route: the core keeps the two
/// names the contradiction needs and re-solves alone on the Single Query track, while the core
/// without either answers `sat`.
#[test]
fn unsat_core_track_answers_a_datatype_core() {
    let declarations = "(declare-datatypes ((N 0)) (((z) (s (p N)))))\
        (declare-fun x () N)(declare-fun y () N)";
    for (logic, extra, function) in [
        ("QF_DT", "", "(s x)"),
        ("QF_UFDT", "(declare-fun f (N) N)", "(f x)"),
    ] {
        let body = format!(
            "{declarations}{extra}(assert (! (= y {function}) :named smtcomp1))\
             (assert (! (= x z) :named smtcomp2))(assert (! (= y y) :named smtcomp3))\
             (assert (! (= x (s z)) :named smtcomp4))(check-sat)"
        );
        golden(
            &format!(
                "(set-option :print-success false)(set-option :produce-unsat-cores true)\
                 (set-logic {logic}){body}(get-unsat-core)(exit)"
            ),
            "unsat\n(smtcomp2 smtcomp4)\n",
            true,
        );
        let single = |kept: &str| {
            run_child(
                "--competition=single-query",
                &format!(
                    "(set-option :print-success false)(set-logic {logic}){declarations}{extra}\
                     {kept}(check-sat)"
                ),
                None,
            )
        };
        assert_eq!(
            single("(assert (= x z))(assert (= x (s z)))"),
            (true, String::from("unsat\n")),
            "{logic}"
        );
        assert_eq!(
            single(&format!(
                "(assert (= y {function}))(assert (= x z))(assert (= y y))"
            )),
            (true, String::from("sat\n")),
            "{logic}"
        );
    }
}

/// The scrambled QF_AX shape: the option precedes the logic, whose selection resets the session.
/// Removing `smtcomp1` needs the read-over-write lemma at the other index, which the core keeps
/// unnamed beneath the names; the core then re-solves alone through the array route.
#[test]
fn unsat_core_track_answers_an_array_core() {
    let body = "(declare-sort I 0)(declare-sort E 0)\
        (declare-fun a () (Array I E))(declare-fun b () (Array I E))\
        (declare-fun i () I)(declare-fun j () I)(declare-fun e () E)\
        (assert (! (= (select a i) e) :named smtcomp1))(assert (! (distinct i j) :named smtcomp2))\
        (assert (! (= b (store a i e)) :named smtcomp3))\
        (assert (! (distinct (select b j) (select a j)) :named smtcomp4))(check-sat)";
    golden(
        &format!(
            "(set-option :print-success false)(set-option :produce-unsat-cores true)\
             (set-logic QF_AX){body}(get-unsat-core)(exit)"
        ),
        "unsat\n(smtcomp2 smtcomp3 smtcomp4)\n",
        true,
    );
    // The core alone, without names, as the Single Query track reads it.
    let kept = "(set-option :print-success false)(set-logic QF_AX)(declare-sort I 0)\
        (declare-sort E 0)(declare-fun a () (Array I E))(declare-fun b () (Array I E))\
        (declare-fun i () I)(declare-fun j () I)(declare-fun e () E)(assert (distinct i j))\
        (assert (= b (store a i e)))(assert (distinct (select b j) (select a j)))(check-sat)";
    assert_eq!(
        run_child("--competition=single-query", kept, None),
        (true, String::from("unsat\n"))
    );
}

/// The scrambled QF_BV shape: the bit-vector route decides the check, its core is shrunk by
/// re-solving reduced scripts through that route, and the core re-solves alone. A script whose
/// names are all Boolean takes the same path.
#[test]
fn unsat_core_track_answers_a_bit_vector_core() {
    let body = "(declare-fun x () (_ BitVec 8))(declare-fun y () (_ BitVec 8))\
        (assert (! (= x #x01) :named smtcomp1))(assert (! (= y x) :named smtcomp2))\
        (assert (! (= x #x02) :named smtcomp3))(assert (! (bvult y #xff) :named smtcomp4))\
        (check-sat)";
    golden(
        &format!(
            "(set-option :print-success false)(set-option :produce-unsat-cores true)\
             (set-logic QF_BV){body}(get-unsat-core)(exit)"
        ),
        "unsat\n(smtcomp1 smtcomp3)\n",
        true,
    );
    let kept = "(set-option :print-success false)(set-logic QF_BV)\
        (declare-fun x () (_ BitVec 8))(declare-fun y () (_ BitVec 8))\
        (assert (= x #x01))(assert (= x #x02))(check-sat)";
    assert_eq!(
        run_child("--competition=single-query", kept, None),
        (true, String::from("unsat\n"))
    );
    golden(
        "(set-option :print-success false)(set-option :produce-unsat-cores true)\
         (set-logic QF_BV)(declare-fun p () Bool)(declare-fun q () Bool)\
         (assert (! p :named a))(assert (! q :named b))(assert (! (not p) :named c))\
         (check-sat)(get-unsat-core)(exit)",
        "unsat\n(a c)\n",
        true,
    );
}

#[test]
fn unsat_core_track_shrinks_the_first_core_before_checking_it() {
    let body = SHRINK_FIXTURE.split_once("(set-logic QF_UF)").unwrap().1;
    let (succeeds, output) = track(&format!("{PREFIX}{body}"));
    assert!(succeeds, "{output}");
    let core = output.strip_prefix("unsat\n").unwrap().trim_end();
    assert_eq!(core, "(s1 s3 s6 s8 s9 s10)");
    assert_core_refutes(body, core);
}

#[test]
fn unsat_core_track_quotes_names_that_are_not_simple_symbols() {
    let body = "(declare-fun p () Bool)\
        (assert (! p :named |two words|))(assert (! (not p) :named |assert|))\
        (assert (! true :named plain))(check-sat)";
    golden(
        &format!("{PREFIX}{body}(get-unsat-core)"),
        "unsat\n(|two words| |assert|)\n",
        true,
    );
    assert_core_refutes(body, "(|two words| |assert|)");
}

#[test]
fn unsat_core_track_keeps_unnamed_assertions_as_background() {
    let body = "(declare-fun p () Bool)(declare-fun q () Bool)\
        (assert p)(assert (! (not p) :named n))(assert (! q :named m))(check-sat)";
    golden(
        &format!("{PREFIX}{body}(get-unsat-core)"),
        "unsat\n(n)\n",
        true,
    );
    assert_core_refutes(body, "(n)");
    golden(
        &format!("{PREFIX}(assert false)(check-sat)(get-unsat-core)"),
        "unsat\n()\n",
        true,
    );
}

#[test]
fn unsat_core_track_reads_a_benchmark_file() {
    let path = std::env::temp_dir().join(format!(
        "axiom-unsat-core-track-{}.smt2",
        std::process::id()
    ));
    std::fs::write(&path, format!("{PREFIX}{CONTRADICTION}(get-unsat-core)")).unwrap();
    let result = run_child("--competition=unsat-core", "", Some(&path));
    std::fs::remove_file(&path).unwrap();
    assert_eq!(result, (true, String::from("unsat\n(a b)\n")));
}

#[test]
fn unsat_core_track_rejects_profile_violations_with_one_error_line() {
    let declarations = "(declare-fun p () Bool)";
    for (input, expected) in [
        // No :produce-unsat-cores option, or the option set false.
        (
            format!("{SINGLE}{CONTRADICTION}(get-unsat-core)"),
            format!("unknown\n{ERROR}"),
        ),
        (
            format!(
                "(set-option :print-success false)(set-option :produce-unsat-cores false)\
                 (set-logic QF_UF){CONTRADICTION}(get-unsat-core)"
            ),
            ERROR.to_owned(),
        ),
        // The two options in the other order, the logic before the core option, and no
        // print-success option.
        (
            format!(
                "(set-option :produce-unsat-cores true)(set-option :print-success false)\
                 (set-logic QF_UF){CONTRADICTION}(get-unsat-core)"
            ),
            ERROR.to_owned(),
        ),
        (
            format!(
                "(set-option :print-success false)(set-logic QF_UF)\
                 (set-option :produce-unsat-cores true){CONTRADICTION}(get-unsat-core)"
            ),
            ERROR.to_owned(),
        ),
        (
            format!(
                "(set-option :produce-unsat-cores true)(set-logic QF_UF){CONTRADICTION}\
                 (get-unsat-core)"
            ),
            ERROR.to_owned(),
        ),
        // A second check-sat.
        (
            format!("{PREFIX}{CONTRADICTION}(check-sat)(get-unsat-core)"),
            format!("unsat\n{ERROR}"),
        ),
        // A name below the assertion root, or on a definition.
        (
            format!(
                "{PREFIX}{declarations}(assert (and p (! p :named a)))(check-sat)(get-unsat-core)"
            ),
            ERROR.to_owned(),
        ),
        (
            format!("{PREFIX}(define-fun d () Bool (! true :named a))(check-sat)(get-unsat-core)"),
            ERROR.to_owned(),
        ),
        // A core request before the check, or a second one after it.
        (
            format!("{PREFIX}{declarations}(get-unsat-core)(assert (! p :named a))(check-sat)"),
            ERROR.to_owned(),
        ),
        (
            format!("{PREFIX}{CONTRADICTION}(get-unsat-core)(get-unsat-core)"),
            format!("unsat\n(a b)\n{ERROR}"),
        ),
        // EOF without the required core request.
        (
            format!("{PREFIX}{CONTRADICTION}"),
            format!("unsat\n{ERROR}"),
        ),
        // An unfinished form after the request fails only once it is read.
        (
            format!("{PREFIX}{CONTRADICTION}(get-unsat-core)(assert"),
            format!("unsat\n(a b)\n{ERROR}"),
        ),
    ] {
        golden(&input, &expected, false);
    }
}

#[test]
fn unsat_core_track_reports_no_core_without_a_current_unsat_check() {
    golden(
        &format!("{PREFIX}(declare-fun p () Bool)(assert (! p :named a))(check-sat)(get-unsat-core)(exit)"),
        &format!("sat\n{ERROR}"),
        false,
    );
    // An assertion after the check retires its result.
    golden(
        &format!("{PREFIX}{CONTRADICTION}(assert (! true :named d))(get-unsat-core)"),
        &format!("unsat\n{ERROR}"),
        false,
    );
}

#[test]
fn other_competition_tracks_serve_no_core_with_the_feature() {
    let core = "(set-logic QF_UF)(declare-fun p () Bool)(assert (! p :named a))\
        (assert (! (not p) :named b))(check-sat)(get-unsat-core)(exit)";
    for (flag, header, expected) in [
        (
            "--competition=single-query",
            "(set-option :print-success false)",
            ERROR.to_owned(),
        ),
        (
            "--competition=single-query",
            "(set-option :print-success false)(set-option :produce-unsat-cores true)",
            ERROR.to_owned(),
        ),
        (
            "--competition=incremental",
            "(set-option :print-success true)",
            format!("success\nsuccess\nsuccess\n{ERROR}"),
        ),
        (
            "--competition=incremental",
            "(set-option :print-success true)(set-option :produce-unsat-cores true)",
            format!("success\n{ERROR}"),
        ),
    ] {
        assert_eq!(
            run_child(flag, &format!("{header}{core}"), None),
            (false, expected),
            "{flag} {header}"
        );
    }
}

fn equality_bit_vector_core(logic: &str, declarations: &str, same: &str, different: &str) {
    let body = format!(
        "{declarations}(assert (! {same} :named same))\
        (assert (! {different} :named different))(assert (! true :named spare))"
    );
    golden(
        &format!(
            "(set-option :print-success false)(set-option :produce-unsat-cores true)\
            (set-logic {logic}){body}(check-sat)(get-unsat-core)(exit)"
        ),
        "unsat\n(same different)\n",
        true,
    );
    let kept = format!(
        "(set-option :print-success false)(set-logic {logic})\
        {declarations}(assert {same})(assert {different})(check-sat)"
    );
    assert_eq!(
        run_child("--competition=single-query", &kept, None),
        (true, "unsat\n".to_owned())
    );
    let incomplete = format!(
        "(set-option :print-success false)(set-logic {logic})\
        {declarations}(assert {same})(check-sat)"
    );
    assert_eq!(
        run_child("--competition=single-query", &incomplete, None),
        (true, "sat\n".to_owned())
    );
}

#[test]
fn unsat_core_track_answers_and_re_solves_a_qf_ufbv_core() {
    equality_bit_vector_core(
        "QF_UFBV",
        "(declare-fun x () (_ BitVec 4))(declare-fun y () (_ BitVec 4))\
            (declare-fun f ((_ BitVec 4)) (_ BitVec 4))",
        "(= x y)",
        "(distinct (f x) (f y))",
    );
}

#[test]
fn unsat_core_track_answers_and_re_solves_a_qf_abv_core() {
    equality_bit_vector_core(
        "QF_ABV",
        "(declare-fun a () (Array (_ BitVec 4) (_ BitVec 4)))\
            (declare-fun i () (_ BitVec 4))(declare-fun j () (_ BitVec 4))\
            (declare-fun v () (_ BitVec 4))",
        "(= i j)",
        "(distinct (select (store a i v) j) v)",
    );
}

#[test]
fn unsat_core_track_answers_and_re_solves_a_qf_aufbv_core() {
    equality_bit_vector_core(
        "QF_AUFBV",
        "(declare-fun a () (Array (_ BitVec 4) (_ BitVec 4)))\
            (declare-fun i () (_ BitVec 4))(declare-fun j () (_ BitVec 4))\
            (declare-fun v () (_ BitVec 4))(declare-fun f ((_ BitVec 4)) (_ BitVec 4))",
        "(= i j)",
        "(distinct (select (store a i (f v)) j) (f v))",
    );
}
