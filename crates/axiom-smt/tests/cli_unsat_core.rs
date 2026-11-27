//! Named unsat cores in plain SMT-LIB 2.6 through the shipped certify CLI.
#![cfg(feature = "certify")]

#[allow(
    dead_code,
    reason = "Shared CLI support includes helpers used by other integration suites."
)]
mod support;

use std::collections::HashSet;

use axiom_smt::reader::{ReadOutcome, SExpr, SExprKind, SExprReader};
use support::{pigeonhole_script, transcript};

const OPTION: &str = "(set-option :produce-unsat-cores true)";
const CONTRADICTION: &str = "(set-logic QF_UF)(declare-fun p () Bool)(declare-fun q () Bool)\
    (assert (! p :named a))(assert (! (not p) :named b))(assert (! q :named c))";

/// The run's stdout and whether it exited successfully; stderr must stay empty.
fn run(script: &str) -> (String, bool) {
    let result = transcript(script, &[]);
    assert!(result.stderr.is_empty(), "{result:?}");
    (
        String::from_utf8(result.stdout).unwrap(),
        result.status.success(),
    )
}

fn error(message: &str) -> String {
    format!("(error \"{message}\")\n")
}

#[test]
fn datatype_core_requests_keep_their_argument_handling() {
    for logic in ["QF_DT", "QF_UFDT"] {
        for request in [
            "(get-unsat-core)",
            "(get-unsat-core 1)",
            "(get-unsat-core a b)",
        ] {
            let script = format!(
                "{OPTION}(set-logic {logic})(declare-datatype N ((z) (s (p N))))\
                 (declare-const x N)(assert (! (= x z) :named a))\
                 (assert (! (= x (s z)) :named b))(check-sat){request}"
            );
            assert_eq!(run(&script), (String::from("unsat\n(a b)\n"), true));
        }
    }
}

#[test]
fn other_script_core_routes_keep_their_argument_check() {
    for logic in [
        "QF_LIA", "QF_IDL", "QF_LRA", "QF_RDL", "QF_S", "QF_SLIA", "QF_SNIA",
    ] {
        assert_eq!(
            run(&format!("{OPTION}(set-logic {logic})(get-unsat-core 1)")),
            (error("get-unsat-core takes no arguments"), false),
            "{logic}"
        );
    }
}

fn forms(source: &str) -> Vec<SExpr> {
    let mut reader = SExprReader::new("core.smt2");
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

/// Asserts that `live`, the live declarations and assertions at the check, re-solves unsat
/// through the Single Query track with only the named assertions in `core` and the unnamed
/// background, as the competition's validators re-solve a returned core.
fn assert_core_refutes(live: &str, core: &str) {
    let names = core_names(core);
    let mut script = String::from("(set-option :print-success false)");
    for form in forms(live) {
        match head(&form) {
            "assert" if named_assertion(&form).is_some() => {
                let (term, name) = named_assertion(&form).unwrap();
                if names.contains(name) {
                    script.push_str(&format!(
                        "(assert {})",
                        &live[term.span.start..term.span.end]
                    ));
                }
            }
            _ => script.push_str(&live[form.span.start..form.span.end]),
        }
    }
    script.push_str("(check-sat)");
    let result = transcript(&script, &["--competition=single-query"]);
    assert_eq!(result.stdout, b"unsat\n", "{core}: {result:?}");
}

#[test]
fn quantified_cores_remove_spare_names_on_each_cli_route() {
    let live = "(set-logic UF)(declare-sort U 0)(declare-fun P (U) Bool)\
        (declare-fun a () U)(assert (! true :named spare))\
        (assert (! (forall ((x U)) (P x)) :named |all objects|))\
        (assert (! (not (P a)) :named witness))";
    for args in [
        &[][..],
        &["--competition"][..],
        &["--competition=unsat-core"][..],
    ] {
        let result = transcript(
            &format!("(set-option :print-success false){OPTION}{live}(check-sat)(get-unsat-core)"),
            args,
        );
        assert!(result.status.success(), "{args:?}: {result:?}");
        assert!(result.stderr.is_empty(), "{args:?}: {result:?}");
        assert_eq!(result.stdout, b"unsat\n(|all objects| witness)\n");
    }
    assert_core_refutes(live, "(|all objects| witness)");
}

#[test]
fn quantified_cores_keep_unnamed_background_and_allow_an_empty_name_list() {
    for (assertions, core) in [
        (
            "(assert (! (forall ((x U)) (P x)) :named all))(assert (not (P a)))",
            "(all)",
        ),
        ("(assert (forall ((x U)) (P x)))(assert (not (P a)))", "()"),
    ] {
        let live = format!(
            "(set-logic UF)(declare-sort U 0)(declare-fun P (U) Bool)\
             (declare-fun a () U){assertions}"
        );
        assert_eq!(
            run(&format!(
                "{OPTION}{live}(check-sat)(get-unsat-core)(get-unsat-core)"
            )),
            (format!("unsat\n{core}\n{core}\n"), true)
        );
        assert_core_refutes(&live, core);
    }
}

#[test]
fn quantified_cores_name_only_the_checked_scope() {
    let live = "(set-logic UF)(declare-sort U 0)(declare-fun P (U) Bool)\
        (declare-fun a () U)(define-fun all () Bool (forall ((x U)) (P x)))\
        (assert (! all :named f))(assert (! (not (P a)) :named g))";
    let scoped = live.replace(
        "(assert (! all :named f))",
        "(push 1)(assert (! true :named popped))(pop 1)(assert (! all :named f))",
    );
    assert_eq!(
        run(&format!("{OPTION}{scoped}(check-sat)(get-unsat-core)")),
        (String::from("unsat\n(f g)\n"), true)
    );
    assert_core_refutes(live, "(f g)");
}

#[test]
fn quantified_core_requests_require_a_current_checked_unsat() {
    let live = "(set-logic UF)(declare-sort U 0)(declare-fun P (U) Bool)\
        (declare-fun a () U)(assert (! (forall ((x U)) (P x)) :named f))";
    let (output, succeeded) = run(&format!("{OPTION}{live}(check-sat)(get-unsat-core)"));
    assert!(!succeeded, "{output}");
    assert!(output.starts_with("sat\n(error"), "{output}");
    let (output, succeeded) = run(&format!(
        "{OPTION}{live}(assert (! (not (P a)) :named g))(check-sat)\
         (assert (! true :named later))(get-unsat-core)"
    ));
    assert!(!succeeded, "{output}");
    assert_eq!(
        output,
        format!(
            "unsat\n{}",
            error("the assertion stack changed since the check")
        )
    );
}

#[test]
fn a_plain_script_prints_the_checked_core() {
    assert_eq!(
        run(&format!(
            "{OPTION}{CONTRADICTION}(check-sat)(get-unsat-core)(exit)"
        )),
        (String::from("unsat\n(a b)\n"), true)
    );
    assert_core_refutes(CONTRADICTION, "(a b)");
    // The core of the latest check, each time it is asked for.
    assert_eq!(
        run(&format!(
            "{OPTION}{CONTRADICTION}(check-sat)(get-unsat-core)(get-unsat-core)\
             (assert (! (not q) :named d))(check-sat)(get-unsat-core)"
        )),
        (String::from("unsat\n(a b)\n(a b)\nunsat\n(a b)\n"), true)
    );
}

/// A QF_DT script answers its core on the datatype route with the option set in start mode, and
/// keeps the route's status-only refusal, which fails the run, without it.
#[test]
fn a_datatype_script_prints_its_core_only_with_the_option() {
    let script = "(set-logic QF_DT)(declare-datatype N ((z) (s (p N))))(declare-const x N)\
        (assert (! (= x z) :named a))(assert (! (= x x) :named b))(assert (! (= x (s z)) :named c))\
        (check-sat)(get-unsat-core)";
    assert_eq!(
        run(&format!("{OPTION}{script}")),
        (String::from("unsat\n(a c)\n"), true)
    );
    assert_eq!(
        run(script),
        (
            format!(
                "unsat\n{}",
                error("get-unsat-core is not available for QF_DT: this logic answers status only")
            ),
            false
        )
    );
}

#[test]
fn get_option_reports_the_core_option() {
    assert_eq!(
        run(
            "(get-option :produce-unsat-cores)(set-option :produce-unsat-cores true)\
             (get-option :produce-unsat-cores)(set-option :produce-unsat-cores false)\
             (get-option :produce-unsat-cores)"
        ),
        (String::from("false\ntrue\nfalse\n"), true)
    );
}

#[test]
fn a_core_request_without_a_current_unsat_check_is_an_error_with_no_core() {
    let sat = "(set-logic QF_UF)(declare-fun p () Bool)(assert (! p :named a))(check-sat)";
    let unknown = format!(
        "(set-option :timeout 1)(set-logic QF_UF){}(check-sat)",
        pigeonhole_script()
    );
    for (script, expected) in [
        (
            format!("{OPTION}{sat}(get-unsat-core)"),
            format!("sat\n{}", error("unsat core unavailable: Access(NotUnsat)")),
        ),
        (
            format!("{OPTION}{CONTRADICTION}(get-unsat-core)"),
            error("no current unsat check"),
        ),
        // The option off, never set or set false.
        (
            format!("{CONTRADICTION}(check-sat)(get-unsat-core)"),
            format!("unsat\n{}", error(":produce-unsat-cores is false")),
        ),
        (
            format!(
                "(set-option :produce-unsat-cores false){CONTRADICTION}(check-sat)(get-unsat-core)"
            ),
            format!("unsat\n{}", error(":produce-unsat-cores is false")),
        ),
    ] {
        assert_eq!(run(&script), (expected, false), "{script}");
    }
    // A stop before the check captures its query and a stop after it give different messages;
    // either way the request is an error with no names.
    let (output, succeeded) = run(&format!("{OPTION}{unknown}(get-unsat-core)"));
    assert!(!succeeded, "{output}");
    assert!(
        [
            "no current unsat check",
            "unsat core unavailable: Access(NotUnsat)"
        ]
        .iter()
        .any(|message| output == format!("unknown\n{}", error(message))),
        "{output}"
    );
}

#[test]
fn a_core_after_the_assertion_stack_changed_is_an_error_with_no_core() {
    for change in [
        "(assert (! true :named d))",
        "(declare-fun r () Bool)",
        "(push 1)",
        "(push 1)(pop 1)",
        "(reset-assertions)",
    ] {
        assert_eq!(
            run(&format!(
                "{OPTION}{CONTRADICTION}(check-sat){change}(get-unsat-core)"
            )),
            (
                format!(
                    "unsat\n{}",
                    error("the assertion stack changed since the check")
                ),
                false
            ),
            "{change}"
        );
    }
    // A pop below the check's level retires both the result and the names it listed.
    assert_eq!(
        run(&format!(
            "{OPTION}(set-logic QF_UF)(declare-fun p () Bool)(push 1)(assert (! p :named a))\
             (assert (! (not p) :named b))(check-sat)(pop 1)(get-unsat-core)"
        )),
        (
            format!(
                "unsat\n{}",
                error("the assertion stack changed since the check")
            ),
            false
        )
    );
}

#[test]
fn a_core_after_an_assumption_check_is_an_error_and_unsat_assumptions_stay_separate() {
    let body = "(set-logic QF_UF)(declare-fun p () Bool)(declare-fun q () Bool)\
        (assert (! p :named a))(assert (! (or (not p) q) :named b))";
    assert_eq!(
        run(&format!(
            "{OPTION}{body}(check-sat-assuming ((not q)))(get-unsat-core)"
        )),
        (
            format!(
                "unsat\n{}",
                error("unsat core unavailable: Access(AssumptionsPresent)")
            ),
            false
        )
    );
    // Unsat assumptions are their own command, unsupported, and never print core names.
    assert_eq!(
        run(&format!(
            "{OPTION}{body}(check-sat-assuming ((not q)))(get-unsat-assumptions)"
        )),
        (String::from("unsat\nunsupported\n"), false)
    );
    // A later check without assumptions answers its own core.
    let later = format!("{body}(assert (! (not q) :named c))");
    assert_eq!(
        run(&format!(
            "{OPTION}{body}(check-sat-assuming ((not q)))(assert (! (not q) :named c))\
             (check-sat)(get-unsat-core)"
        )),
        (String::from("unsat\nunsat\n(a b c)\n"), true)
    );
    assert_core_refutes(&later, "(a b c)");
}

#[test]
fn the_core_option_is_set_only_in_start_mode() {
    for (late, expected) in [
        (
            format!("(set-logic QF_UF){OPTION}(get-option :produce-unsat-cores)"),
            format!(
                "{}false\n",
                error(":produce-unsat-cores is a start-mode option")
            ),
        ),
        (
            format!(
                "{OPTION}(set-logic QF_UF)(set-option :produce-unsat-cores false)\
                 (get-option :produce-unsat-cores)"
            ),
            format!(
                "{}true\n",
                error(":produce-unsat-cores is a start-mode option")
            ),
        ),
    ] {
        assert_eq!(run(&late), (expected, false), "{late}");
    }
    // Refused late, the option stays off for the check.
    assert_eq!(
        run(&format!(
            "(set-logic QF_UF){OPTION}{}(check-sat)(get-unsat-core)",
            CONTRADICTION.trim_start_matches("(set-logic QF_UF)")
        )),
        (
            format!(
                "{}unsat\n{}",
                error(":produce-unsat-cores is a start-mode option"),
                error(":produce-unsat-cores is false")
            ),
            false
        )
    );
}

#[test]
fn reset_clears_the_core_option_and_reset_assertions_keeps_it() {
    assert_eq!(
        run(&format!(
            "{OPTION}{CONTRADICTION}(check-sat)(reset)(get-option :produce-unsat-cores)\
             {CONTRADICTION}(check-sat)(get-unsat-core)"
        )),
        (
            format!(
                "unsat\nfalse\nunsat\n{}",
                error(":produce-unsat-cores is false")
            ),
            false
        )
    );
    let after = "(declare-fun r () Bool)(assert (! r :named d))(assert (! (not r) :named e))";
    assert_eq!(
        run(&format!(
            "{OPTION}{CONTRADICTION}(check-sat)(reset-assertions)(get-option :produce-unsat-cores)\
             {after}(check-sat)(get-unsat-core)"
        )),
        (String::from("unsat\ntrue\nunsat\n(d e)\n"), true)
    );
    assert_core_refutes(&format!("(set-logic QF_UF){after}"), "(d e)");
    // After a reset, the option is set again in start mode and serves the new script.
    assert_eq!(
        run(&format!(
            "{OPTION}{CONTRADICTION}(check-sat)(reset){OPTION}(set-logic QF_UF){after}\
             (check-sat)(get-unsat-core)"
        )),
        (String::from("unsat\nunsat\n(d e)\n"), true)
    );
}

#[test]
fn names_follow_push_and_pop() {
    let script = format!(
        "{OPTION}(set-logic QF_UF)(declare-fun p () Bool)(declare-fun q () Bool)\
         (assert (! p :named a))(push 1)(declare-fun r () Bool)(assert (! (not p) :named b))\
         (assert (! r :named c))(check-sat)(get-unsat-core)(pop 1)(check-sat)\
         (push 2)(assert (! (=> p q) :named d))(push 1)(assert (! (not p) :named e))(pop 1)\
         (assert (! (not q) :named f))(check-sat)(get-unsat-core)(pop 1)(get-unsat-core)"
    );
    assert_eq!(
        run(&script),
        (
            format!(
                "unsat\n(a b)\nsat\nunsat\n(a d f)\n{}",
                error("the assertion stack changed since the check")
            ),
            false
        )
    );
    assert_core_refutes(
        "(set-logic QF_UF)(declare-fun p () Bool)(declare-fun q () Bool)(assert (! p :named a))\
         (declare-fun r () Bool)(assert (! (not p) :named b))(assert (! r :named c))",
        "(a b)",
    );
    assert_core_refutes(
        "(set-logic QF_UF)(declare-fun p () Bool)(declare-fun q () Bool)(assert (! p :named a))\
         (assert (! (=> p q) :named d))(assert (! (not q) :named f))",
        "(a d f)",
    );
}

/// The pigeonhole principle for `holes` holes with every clause named, plus equalities that
/// preprocessing merges and an unnamed background assertion.
fn named_pigeonhole(holes: usize) -> String {
    let mut script = String::from(
        "(set-logic QF_UF)(declare-sort U 0)(declare-fun a () U)(declare-fun b () U)\
         (declare-fun c () U)(declare-fun f (U) U)",
    );
    for i in 0..=holes {
        for j in 0..holes {
            script.push_str(&format!("(declare-fun p_{i}_{j} () Bool)"));
        }
    }
    let mut name = 0;
    for i in 0..=holes {
        name += 1;
        let row: Vec<_> = (0..holes).map(|j| format!("p_{i}_{j}")).collect();
        script.push_str(&format!(
            "(assert (! (or {}) :named r{name}))",
            row.join(" ")
        ));
    }
    for j in 0..holes {
        for i in 0..=holes {
            for k in i + 1..=holes {
                name += 1;
                script.push_str(&format!(
                    "(assert (! (or (not p_{i}_{j}) (not p_{k}_{j})) :named c{name}))"
                ));
            }
        }
    }
    script.push_str(
        "(assert (! (= a b) :named ab))(assert (! (= b c) :named bc))(assert (= (f a) (f c)))\
         (assert (! (= a b) :named ab_again))",
    );
    script
}

#[test]
fn names_survive_preprocessing_and_inprocessing() {
    let live = named_pigeonhole(7);
    let (output, succeeded) = run(&format!(
        "{OPTION}{live}(check-sat)(get-info :all-statistics)(get-unsat-core)"
    ));
    assert!(succeeded, "{output}");
    let [answer, stats, core] = output.lines().collect::<Vec<_>>().try_into().unwrap();
    assert_eq!(answer, "unsat");
    // The search reduced its learned clauses and rephased, and preprocessing merged the
    // equalities, before the core was taken.
    for counter in [":reductions ", ":rephases ", ":euf-merges "] {
        let value: u64 = stats
            .split_once(counter)
            .and_then(|(_, rest)| rest.split([' ', ')']).next())
            .and_then(|value| value.parse().ok())
            .unwrap_or_else(|| panic!("{counter} in {stats}"));
        assert!(value > 0, "{counter}: {stats}");
    }
    let names = core_names(core);
    // Every clause of the pigeonhole principle is needed, and nothing else.
    assert_eq!(names.len(), 8 + 7 * 28, "{core}");
    assert!(
        names
            .iter()
            .all(|name| name.starts_with('r') || name.starts_with('c')),
        "{core}"
    );
    assert_core_refutes(&live, core);
}

#[test]
fn a_core_names_only_assertions_the_script_named() {
    // Names are quoted where they are not simple symbols, and unnamed assertions stay background.
    let live = "(set-logic QF_UF)(declare-fun p () Bool)(declare-fun q () Bool)(assert p)\
        (assert (! (=> p q) :named |p implies q|))(assert (! (not q) :named |assert|))\
        (assert (! (or p q) :named spare))";
    assert_eq!(
        run(&format!("{OPTION}{live}(check-sat)(get-unsat-core)")),
        (String::from("unsat\n(|p implies q| |assert|)\n"), true)
    );
    assert_core_refutes(live, "(|p implies q| |assert|)");
}

#[test]
fn bare_competition_writes_the_core_and_stops_at_a_refused_request() {
    let result = transcript(
        &format!("{OPTION}{CONTRADICTION}(check-sat)(get-unsat-core)"),
        &["--competition"],
    );
    assert!(result.stderr.is_empty(), "{result:?}");
    assert_eq!(result.stdout, b"unsat\n(a b)\n");
    assert!(result.status.success(), "{result:?}");
    let result = transcript(
        &format!("{OPTION}{CONTRADICTION}(check-sat)(assert p)(get-unsat-core)(check-sat)"),
        &["--competition"],
    );
    assert!(result.stderr.is_empty(), "{result:?}");
    assert_eq!(result.stdout, b"unsat\n(error \"command failed\")\n");
    assert!(!result.status.success(), "{result:?}");
}

#[test]
fn string_cores_match_every_cli_route_and_replay_without_core_production() {
    for logic in ["QF_S", "QF_SLIA", "QF_SNIA"] {
        let live = format!(
            "(set-logic {logic})(declare-fun x () String)\
             (assert (! true :named spare))\
             (assert (! (= x \"a\") :named |pin a|))(assert (str.in_re x (str.to_re \"b\")))"
        );
        for args in [
            &[][..],
            &["--competition"][..],
            &["--competition=unsat-core"][..],
        ] {
            let result = transcript(
                &format!(
                    "(set-option :print-success false){OPTION}{live}\
                     (check-sat)(get-unsat-core)"
                ),
                args,
            );
            assert!(result.status.success(), "{logic} {args:?}: {result:?}");
            assert!(result.stderr.is_empty(), "{logic} {args:?}: {result:?}");
            let output = String::from_utf8(result.stdout).unwrap();
            let [answer, core] = output.lines().collect::<Vec<_>>().try_into().unwrap();
            assert_eq!(answer, "unsat", "{logic} {args:?}: {output}");
            assert_eq!(core, "(|pin a|)", "{logic} {args:?}: {output}");
            assert_eq!(core_names(core), HashSet::from(["pin a".to_owned()]));
            assert_core_refutes(&live, core);
        }
    }
}

#[test]
fn string_cores_keep_unnamed_background_when_every_name_is_removable() {
    for logic in ["QF_S", "QF_SLIA", "QF_SNIA"] {
        let live = format!(
            "(set-logic {logic})(declare-fun x () String)\
             (assert (= x \"a\"))(assert (str.in_re x (str.to_re \"b\")))\
             (assert (! true :named spare))"
        );
        let (output, succeeded) = run(&format!(
            "{OPTION}{live}(check-sat)(get-unsat-core)(get-unsat-core)"
        ));
        assert!(succeeded, "{logic}: {output}");
        assert_eq!(output, "unsat\n()\n()\n", "{logic}");
        assert_core_refutes(&live, "()");
    }
}

#[test]
fn refused_string_assumption_checks_retire_the_previous_core() {
    for logic in ["QF_S", "QF_SLIA", "QF_SNIA"] {
        let (output, succeeded) = run(&format!(
            "{OPTION}(set-logic {logic})(declare-fun x () String)\
             (assert (! (= x \"a\") :named a))\
             (assert (! (str.in_re x (str.to_re \"b\")) :named b))\
             (check-sat)(get-unsat-core)(check-sat-assuming ())(get-unsat-core)"
        ));
        assert!(!succeeded, "{logic}: {output}");
        let lines: Vec<_> = output.lines().collect();
        assert_eq!(lines.first(), Some(&"unsat"), "{logic}: {output}");
        assert_eq!(lines.get(1), Some(&"(a b)"), "{logic}: {output}");
        assert_eq!(lines.len(), 4, "{logic}: {output}");
        assert!(
            lines[2..].iter().all(|line| line.starts_with("(error ")),
            "{logic}: {output}"
        );
    }
}

#[test]
fn global_string_labels_cannot_leave_a_core_after_reset_assertions() {
    for logic in ["QF_S", "QF_SLIA", "QF_SNIA"] {
        let (output, succeeded) = run(&format!(
            "(set-option :global-declarations true){OPTION}(set-logic {logic})\
             (declare-fun x () String)\
             (assert (! (= x \"a\") :named a))\
             (assert (! (str.in_re x (str.to_re \"b\")) :named b))\
             (check-sat)(get-unsat-core)(reset-assertions)(get-unsat-core)"
        ));
        assert!(!succeeded, "{logic}: {output}");
        let lines: Vec<_> = output.lines().collect();
        assert_eq!(lines.first(), Some(&"unsat"), "{logic}: {output}");
        assert_eq!(lines.get(1), Some(&"(a b)"), "{logic}: {output}");
        assert!(
            lines.len() >= 3 && lines[2..].iter().all(|line| line.starts_with("(error ")),
            "{logic}: {output}"
        );
    }
}

#[test]
fn string_cores_refuse_malformed_nested_and_definition_annotations() {
    for logic in ["QF_S", "QF_SLIA", "QF_SNIA"] {
        for body in [
            "(assert (! (= x \"a\")))",
            "(assert (! (= x \"a\") :named 1))",
            "(assert (! (= x \"a\") :named a :named b))",
            "(assert (! (= x \"a\") :named a :weight 1))",
            "(assert (! (= x \"a\") :weight 1 :named a))",
            "(assert (and (! (= x \"a\") :named a) true))",
            "(define-fun p () Bool (! (= x \"a\") :named a))(assert p)",
        ] {
            let (output, _) = run(&format!(
                "{OPTION}(set-logic {logic})(declare-fun x () String)\
                 {body}(assert false)(check-sat)(get-unsat-core)"
            ));
            assert!(
                output.contains("unknown\n") || output.contains("(error "),
                "{logic} {body}: {output}"
            );
            assert!(
                output.lines().all(|line| !matches!(line, "sat" | "unsat")),
                "{logic} {body}: {output}"
            );
        }
    }
}

#[test]
fn string_cores_refuse_labels_used_as_bindings_or_terms() {
    for logic in ["QF_S", "QF_SLIA", "QF_SNIA"] {
        for body in [
            "(assert (! (= x \"a\") :named a))(assert a)",
            "(assert (! (= x \"a\") :named a))(define-fun p () Bool a)(assert p)",
            "(assert (! (= x \"a\") :named a))(declare-fun a () Bool)(assert a)",
            "(assert (! (= x \"a\") :named a))(assert (let ((a true)) a))",
            "(assert (! (= x \"a\") :named a))\
             (define-fun p ((a Bool)) Bool a)(assert (p true))",
            "(assert (! (= x \"a\") :named a))\
             (assert (! (str.in_re x (str.to_re \"b\")) :named |a|))",
            "(assert (! (= x \"a\") :named str.len))(assert (= (str.len x) 1))",
        ] {
            let (output, _) = run(&format!(
                "{OPTION}(set-logic {logic})(declare-fun x () String)\
                 {body}(assert false)(check-sat)(get-unsat-core)"
            ));
            assert!(
                output.contains("unknown\n") || output.contains("(error "),
                "{logic} {body}: {output}"
            );
            assert!(
                output.lines().all(|line| !matches!(line, "sat" | "unsat")),
                "{logic} {body}: {output}"
            );
        }
    }
}
