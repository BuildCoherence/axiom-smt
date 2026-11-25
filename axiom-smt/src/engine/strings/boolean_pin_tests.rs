use super::*;
use crate::query::CheckLimits;

fn live() -> Rc<CheckControl> {
    Rc::new(CheckControl::new(&CheckLimits::default()))
}

fn answer(assertions: &str) -> ScriptAnswer {
    let text = format!("(declare-const x String){assertions}(check-sat)");
    super::super::driver::decide_script(&text, &live()).unwrap()
}

#[test]
fn pin_membership_refutes_a_checked_literal_pin() {
    assert_eq!(
        answer("(assert (= x \"b\"))(assert (str.in_re x (str.to_re \"a\")))"),
        ScriptAnswer::Unsat
    );
    assert_eq!(
        answer("(assert (= x \"a\"))(assert (str.in_re x (str.to_re \"a\")))"),
        ScriptAnswer::Sat
    );
    pin::PINS_ENABLED.set(false);
    let disabled = answer("(assert (= x \"b\"))(assert (str.in_re x (str.to_re \"a\")))");
    pin::PINS_ENABLED.set(true);
    assert!(matches!(disabled, ScriptAnswer::Unknown(_)));
}

fn assert_replayed_fold_terminal() {
    pin::TRACE.with_borrow(|trace| {
        assert!(trace.folded_terminal);
        let folds: Vec<_> = trace.clauses.iter().filter(|c| c.folded).collect();
        assert!(!folds.is_empty());
        assert!(folds
            .iter()
            .all(|c| c.premises.iter().any(|p| *p >= c.query_prefix)));
    });
}

fn assert_fold_dependent_unsat(assertions: &str) {
    pin::TRACE_ENABLED.set(true);
    pin::TRACE.with_borrow_mut(|trace| *trace = pin::Trace::default());
    assert_eq!(answer(assertions), ScriptAnswer::Unsat, "{assertions}");
    assert_replayed_fold_terminal();
    pin::TRACE_ENABLED.set(false);
    pin::FOLDS_ENABLED.set(false);
    let disabled = answer(assertions);
    pin::FOLDS_ENABLED.set(true);
    assert!(
        matches!(disabled, ScriptAnswer::Unknown(_)),
        "{assertions}: {disabled:?}"
    );
}

#[test]
fn folded_membership_refutes_a_checked_replacement() {
    pin::TRACE_ENABLED.set(true);
    pin::TRACE.with_borrow_mut(|trace| *trace = pin::Trace::default());
    assert_eq!(
        answer("(assert (= x \"ab\"))(assert (str.in_re (str.replace x \"a\" \"c\") (str.to_re \"ab\")))"),
        ScriptAnswer::Unsat
    );
    assert_replayed_fold_terminal();
    pin::TRACE_ENABLED.set(false);
    pin::FOLDS_ENABLED.set(false);
    let disabled = answer(
        "(assert (= x \"ab\"))(assert (str.in_re (str.replace x \"a\" \"c\") (str.to_re \"ab\")))",
    );
    pin::FOLDS_ENABLED.set(true);
    assert!(matches!(disabled, ScriptAnswer::Unknown(_)));
    assert_eq!(
        answer("(assert (= x \"ab\"))(assert (str.in_re (str.replace x \"a\" \"c\") (str.to_re \"cb\")))"),
        ScriptAnswer::Sat
    );
}

fn parsed(text: &str) -> Lowered {
    super::super::script::lower_script(text, &live()).unwrap()
}

fn query(lowered: &Lowered, skeleton: &Skeleton, literals: &[Lit]) -> Lowered {
    Lowered {
        declarations: declarations_of(lowered, "String", &skeleton.fresh_strings),
        assertions: literals
            .iter()
            .map(|literal| {
                let atom = skeleton
                    .atoms
                    .iter()
                    .find(|atom| atom.var == literal.var())
                    .unwrap();
                if literal.is_negated() {
                    atom.negative.clone().unwrap()
                } else {
                    atom.positive.clone()
                }
            })
            .collect(),
        originals: None,
        reglan: None,
    }
}

#[test]
fn pin_clauses_retain_every_alias_and_pin_premise() {
    let lowered = parsed("(declare-const x String)(declare-const y String)(declare-const z String)\
        (assert (= x \"a\"))(assert (= y x))(assert (= z y))(assert (str.in_re z (str.to_re \"b\")))");
    let skeleton = skeleton(&lowered).unwrap();
    let literals: Vec<_> = skeleton.atoms.iter().map(|atom| atom.var.pos()).collect();
    let query = query(&lowered, &skeleton, &literals);
    let issuer = Rc::new(());
    let context = pin::Context::check(&lowered, &skeleton, issuer.clone(), &live()).unwrap();
    let checked = context
        .bind(&query, &literals, &[], &live())
        .unwrap()
        .pin(super::super::driver::STAB_BUDGET, &live())
        .unwrap()
        .unwrap();
    let mut expected: Vec<_> = literals.iter().map(|literal| !*literal).collect();
    expected.sort_unstable();
    assert_eq!(checked.clause(), expected);
    let mut wrong_check = RefutationSink::new(Vec::new());
    assert!(wrong_check.seed_checked(&checked).is_err());
    let mut same_check = RefutationSink::with_issuer(Vec::new(), issuer);
    same_check.seed_checked(&checked).unwrap();
    assert_eq!(same_check.receipt().borrow().pinned_closures, 1);
}

#[test]
fn query_positions_and_negative_meanings_are_independently_bound() {
    let lowered = parsed(
        "(declare-const x String)(declare-const y String)\
        (assert (= x \"a\"))(assert (= y \"b\"))(assert (str.in_re x (str.to_re \"c\")))",
    );
    let mut skeleton = skeleton(&lowered).unwrap();
    let literals: Vec<_> = skeleton.atoms.iter().map(|atom| atom.var.pos()).collect();
    let mut query = query(&lowered, &skeleton, &literals);
    let context = pin::Context::check(&lowered, &skeleton, Rc::new(()), &live()).unwrap();
    query.assertions.swap(0, 1);
    assert!(context.bind(&query, &literals, &[], &live()).is_err());
    query.assertions.swap(0, 1);
    let mut changed = query.clone();
    changed.declarations.swap(0, 1);
    assert!(context.bind(&changed, &literals, &[], &live()).is_err());
    let mut changed = query.clone();
    changed.declarations[0].sort = Form::Sym("Int".into());
    assert!(context.bind(&changed, &literals, &[], &live()).is_err());
    query.assertions[0] = Form::List(vec![Form::Sym("and".into()), query.assertions[0].clone()]);
    assert!(context.bind(&query, &literals, &[], &live()).is_err());
    let wrong = parsed("(declare-const x String)(assert (not (str.in_re x (str.to_re \"b\"))))");
    skeleton.atoms[0].negative = Some(wrong.assertions[0].clone());
    assert!(pin::Context::check(&lowered, &skeleton, Rc::new(()), &live()).is_err());
    let negative = Lowered {
        declarations: query.declarations.clone(),
        assertions: wrong.assertions,
        originals: None,
        reglan: None,
    };
    assert!(context
        .bind(&negative, &[!literals[0]], &[], &live())
        .is_err());
    let mut changed = lowered.clone();
    changed.assertions.swap(0, 1);
    assert!(pin::Context::check(&changed, &skeleton, Rc::new(()), &live()).is_err());
}

#[test]
fn pin_membership_refuses_cancellation_and_resource_exhaustion() {
    assert!(matches!(
        answer(
            "(assert (= (str.++ \"a\" x) \"ab\"))\
        (assert (str.in_re x (str.to_re \"c\")))"
        ),
        ScriptAnswer::Unknown(_)
    ));
    let lowered = parsed(
        "(declare-const x String)(assert (= x \"a\"))\
        (assert (not (str.in_re x re.allchar)))",
    );
    let skeleton = skeleton(&lowered).unwrap();
    let literals: Vec<_> = skeleton.atoms.iter().map(|atom| atom.var.pos()).collect();
    let query = query(&lowered, &skeleton, &literals);
    let context = pin::Context::check(&lowered, &skeleton, Rc::new(()), &live()).unwrap();
    let bound = context.bind(&query, &literals, &[], &live()).unwrap();
    assert!(bound
        .pin(crate::engine::nfa::NfaBudget::new(0, 0, 0), &live())
        .is_err());
    let stopped = CheckControl::new(&CheckLimits {
        timeout: Some(std::time::Duration::ZERO),
        ..CheckLimits::default()
    });
    assert!(bound
        .pin(super::super::driver::STAB_BUDGET, &stopped)
        .is_err());
}

#[test]
fn satisfiable_pinning_branches_scopes_and_sorts_are_not_refuted() {
    for text in [
        "(declare-const x String)(declare-const b Bool)(assert (= x \"a\"))\
         (assert (or (= x \"b\") b))(assert (str.in_re x (str.to_re \"a\")))",
        "(declare-const x String)(assert (let ((x \"a\")) (= x \"a\")))\
         (assert (not (str.in_re x (str.to_re \"a\"))))",
        "(declare-const n Int)(declare-const x String)(declare-const y String)\
         (assert (= y \"a\"))(assert (str.in_re x (str.to_re \"b\")))(assert (>= n 0))",
        "(declare-const R RegLan)(declare-const x String)(assert (= x \"a\"))\
         (assert (not (str.in_re x R)))",
        "(declare-const x String)(declare-const y String)(assert (= x \"a\"))\
         (assert (= (str.replace y \"a\" \"b\") \"b\"))",
        "(declare-const x String)(assert (= x \"b\"))(assert (not (= x \"a\")))",
    ] {
        assert_ne!(
            super::super::driver::decide_script(text, &live()).unwrap(),
            ScriptAnswer::Unsat,
            "{text}"
        );
    }
}

#[test]
fn reader_code_points_and_membership_polarities_are_preserved() {
    for (word, language, positive, expected) in [
        (r"\ud83d\ude00", "re.allchar", true, ScriptAnswer::Unsat),
        (
            r"\ud83d\ude00",
            "(re.++ re.allchar re.allchar)",
            true,
            ScriptAnswer::Sat,
        ),
        (r"\u{1F600}", "re.allchar", true, ScriptAnswer::Sat),
        (r"\u{30000}", "re.allchar", true, ScriptAnswer::Unsat),
        (
            r"\u{d800}",
            r#"(re.range "\u{d7ff}" "\u{e000}")"#,
            true,
            ScriptAnswer::Sat,
        ),
        (
            r"\u{d800}",
            r#"(re.range "\u{d7ff}" "\u{e000}")"#,
            false,
            ScriptAnswer::Unsat,
        ),
        ("", "re.allchar", true, ScriptAnswer::Unsat),
        ("", "re.all", true, ScriptAnswer::Sat),
        ("a", "(re.comp re.all)", true, ScriptAnswer::Unsat),
        ("", "(re.comp re.allchar)", true, ScriptAnswer::Sat),
    ] {
        let membership = format!("(str.in_re x {language})");
        let membership = if positive {
            membership
        } else {
            format!("(not {membership})")
        };
        let assertions = format!("(assert (= x \"{word}\"))(assert {membership})");
        assert_eq!(answer(&assertions), expected, "{assertions}");
    }
    assert_eq!(
        answer("(assert (= x \"a\"))(assert (not (not (str.in_re x re.allchar))))"),
        ScriptAnswer::Sat
    );
    assert_eq!(
        answer("(assert (= x \"a\"))(assert (not (str.in_re x re.allchar)))"),
        ScriptAnswer::Unsat
    );
}

#[test]
fn folded_word_operations_use_the_checked_definition_and_exact_indices() {
    for (word, term, correct, incorrect) in [
        ("ab", r#"(str.replace x "" "c")"#, "cab", "abc"),
        ("ab", "(str.at x 2)", "", "b"),
        ("ab", "(str.substr x (- 1) 1)", "", "a"),
        ("ab", "(str.substr x 1 100000000000000000000)", "b", ""),
        (r"\u{663}", "(str.from_int (str.to_int x))", "", "3"),
        (r"\u{d800}", r#"(str.replace x "\u{d800}" "a")"#, "a", "b"),
    ] {
        for (value, expected) in [
            (correct, ScriptAnswer::Sat),
            (incorrect, ScriptAnswer::Unsat),
        ] {
            let script = format!("(assert (= x \"{word}\"))(assert (= {term} \"{value}\"))");
            let result = answer(&script);
            if expected == ScriptAnswer::Sat {
                assert_ne!(result, ScriptAnswer::Unsat, "{script}");
            } else {
                assert_ne!(result, ScriptAnswer::Sat, "{script}");
                let script = format!(
                    "(assert (= x \"{word}\"))(assert (str.in_re {term} (str.to_re \"{value}\")))"
                );
                if term.starts_with("(str.at") || term.starts_with("(str.substr") {
                    assert_eq!(answer(&script), ScriptAnswer::Unsat, "{script}");
                } else {
                    assert_fold_dependent_unsat(&script);
                }
            }
        }
    }
}

#[test]
fn folded_replacements_replay_character_and_substring_arguments() {
    for term in [
        r#"(str.replace x "a" (str.at x 1))"#,
        r#"(str.replace x "a" (str.substr x 1 1))"#,
        r#"(str.replace x "a" (str.substr x 1 9223372036854775807))"#,
    ] {
        assert_fold_dependent_unsat(&format!(
            "(assert (= x \"ab\"))(assert (str.in_re {term} (str.to_re \"ab\")))"
        ));
    }
}

#[test]
fn folded_literal_closures_depend_on_checked_folds_in_rup() {
    pin::TRACE_ENABLED.set(true);
    for assertions in [
        "(assert (= x \"ab\"))(assert (= (str.replace x \"\" \"c\") \"abc\"))",
        "(assert (= x \"ab\"))(assert (= (str.replace x \"a\" \"c\") \"ab\"))",
        r#"(assert (= x "\u{663}"))(assert (str.in_re (str.from_int (str.to_int x)) (str.to_re "3")))"#,
    ] {
        pin::TRACE.with_borrow_mut(|trace| *trace = pin::Trace::default());
        assert_eq!(answer(assertions), ScriptAnswer::Unsat, "{assertions}");
        assert_replayed_fold_terminal();
        pin::FOLDS_ENABLED.set(false);
        let disabled = answer(assertions);
        pin::FOLDS_ENABLED.set(true);
        assert!(
            matches!(disabled, ScriptAnswer::Unknown(_)),
            "{assertions}: {disabled:?}"
        );
    }
    pin::TRACE_ENABLED.set(false);
}

#[test]
fn folded_query_binding_rejects_missing_pins_wrong_values_and_integer_folds() {
    let lowered = parsed(
        "(declare-const x String)(assert (= x \"ab\"))\
        (assert (str.in_re (str.replace x \"a\" \"c\") (str.to_re \"ab\")))",
    );
    let skeleton = extended_skeleton(&lowered).unwrap();
    let pin_literal = skeleton
        .atoms
        .iter()
        .find(|atom| {
            atom.positive.head() == Some("=")
                && atom
                    .positive
                    .args()
                    .is_some_and(|args| args[0].sym_text() == Some("x"))
        })
        .unwrap()
        .var
        .pos();
    let member_literal = skeleton
        .atoms
        .iter()
        .find(|atom| atom.positive.head() == Some("str.in_re"))
        .unwrap()
        .var
        .pos();
    let literals = [pin_literal, member_literal];
    let mut query = query(&lowered, &skeleton, &literals);
    let definition = &skeleton
        .lazy
        .iter()
        .find(|lazy| !lazy.integer)
        .unwrap()
        .variable;
    let value = parsed("(assert (= \"cb\" \"cb\"))").assertions[0]
        .args()
        .unwrap()[0]
        .clone();
    query.assertions.push(Form::List(vec![
        Form::Sym("=".into()),
        Form::Sym(definition.clone()),
        value,
    ]));
    let context = pin::Context::check(&lowered, &skeleton, Rc::new(()), &live()).unwrap();
    assert!(context
        .bind(&query, &literals, &[vec![pin_literal]], &live())
        .is_ok());
    assert!(context.bind(&query, &literals, &[vec![]], &live()).is_err());
    assert!(context
        .bind(&query, &literals, &[vec![!pin_literal]], &live())
        .is_err());
    let last = query.assertions.len() - 1;
    let mut changed = query.clone();
    if let Form::List(items) = &mut changed.assertions[last] {
        items[2] = Form::Num("3".into());
    }
    assert!(context
        .bind(&changed, &literals, &[vec![pin_literal]], &live())
        .is_err());
    let mut changed = query.clone();
    if let Form::List(items) = &mut changed.assertions[last] {
        items[2] = Form::Str(vec![CodePoint::new(u32::from(b'z')).unwrap()]);
    }
    assert!(context
        .bind(&changed, &literals, &[vec![pin_literal]], &live())
        .is_err());
    let mut changed = query.clone();
    if let Form::List(items) = &mut changed.assertions[last] {
        items[1] = Form::Sym("x".into());
    }
    assert!(context
        .bind(&changed, &literals, &[vec![pin_literal]], &live())
        .is_err());
    assert!(context.bind(&query, &literals, &[], &live()).is_err());
    let lowered = parsed(
        "(declare-const x String)(declare-const n Int)(assert (= n (str.indexof x \"a\" 0)))",
    );
    let skeleton = extended_skeleton(&lowered).unwrap();
    let variable = skeleton
        .lazy
        .iter()
        .find(|lazy| lazy.integer)
        .unwrap()
        .variable
        .clone();
    let query = Lowered {
        declarations: declarations_of(&lowered, "String", &skeleton.fresh_strings),
        assertions: vec![Form::List(vec![
            Form::Sym("=".into()),
            Form::Sym(variable),
            Form::Str(Vec::new()),
        ])],
        originals: None,
        reglan: None,
    };
    let context = pin::Context::check(&lowered, &skeleton, Rc::new(()), &live()).unwrap();
    assert!(context.bind(&query, &[], &[vec![]], &live()).is_err());
}

#[test]
fn literal_clashes_are_not_pin_membership_proofs() {
    let lowered = parsed("(declare-const x String)(assert (= x \"a\"))(assert (= x \"b\"))");
    let skeleton = skeleton(&lowered).unwrap();
    let literals: Vec<_> = skeleton.atoms.iter().map(|atom| atom.var.pos()).collect();
    let query = query(&lowered, &skeleton, &literals);
    let context = pin::Context::check(&lowered, &skeleton, Rc::new(()), &live()).unwrap();
    assert!(context
        .bind(&query, &literals, &[], &live())
        .unwrap()
        .pin(super::super::driver::STAB_BUDGET, &live())
        .unwrap()
        .is_none());
}

#[test]
fn oversized_pin_words_refuse_before_membership_evaluation() {
    let source = format!(
        "(declare-const x String)(assert (= x \"{}\"))\
        (assert (str.in_re x re.none))",
        "a".repeat((1 << 20) + 1)
    );
    let lowered = parsed(&source);
    let skeleton = skeleton(&lowered).unwrap();
    let literals: Vec<_> = skeleton.atoms.iter().map(|atom| atom.var.pos()).collect();
    let query = query(&lowered, &skeleton, &literals);
    let context = pin::Context::check(&lowered, &skeleton, Rc::new(()), &live()).unwrap();
    assert!(context
        .bind(&query, &literals, &[], &live())
        .unwrap()
        .pin(super::super::driver::STAB_BUDGET, &live())
        .is_err());
}

#[test]
fn empty_pins_and_concatenation_keep_their_equation_support() {
    for (literal, expected) in [("ab", ScriptAnswer::Sat), ("ba", ScriptAnswer::Unsat)] {
        let script = format!(
            "(declare-const x String)(declare-const y String)(declare-const z String)\
            (assert (= x \"a\"))(assert (= y \"b\"))(assert (= z (str.++ x y)))\
            (assert (str.in_re z (str.to_re \"{literal}\")))"
        );
        assert_eq!(
            super::super::driver::decide_script(&script, &live()).unwrap(),
            expected
        );
    }
    assert_eq!(
        answer(
            "(declare-const y String)(assert (= x \"\"))(assert (= y (str.++ x \"a\")))\
        (assert (not (str.in_re y (str.to_re \"a\"))))"
        ),
        ScriptAnswer::Unsat
    );
}

#[test]
fn satisfiable_fold_branches_admit_clauses_without_refuting_the_script() {
    pin::TRACE_ENABLED.set(true);
    let mut folded_clauses = 0;
    for (first, second) in [("ab", "aa"), ("aa", "ab")] {
        let source = format!(
            "(declare-const x String)(assert (or (= x \"{first}\") (= x \"{second}\")))\
            (assert (str.in_re (str.replace x \"a\" \"c\") (str.to_re \"ca\")))"
        );
        pin::TRACE.with_borrow_mut(|trace| *trace = pin::Trace::default());
        assert_ne!(
            super::super::driver::decide_script(&source, &live()).unwrap(),
            ScriptAnswer::Unsat
        );
        folded_clauses += pin::TRACE.with_borrow(|trace| {
            trace
                .clauses
                .iter()
                .filter(|c| c.folded && c.premises.iter().any(|p| *p >= c.query_prefix))
                .count()
        });
    }
    assert!(folded_clauses > 0);
    pin::TRACE_ENABLED.set(false);
    assert_fold_dependent_unsat(
        r#"(assert (= x "\u{d800}"))(assert (not (= (str.replace x "\u{d800}" "a") "a")))"#,
    );
}

fn text(form: &Form, head: bool) -> String {
    match form {
        Form::Sym(name)
            if head
                || matches!(
                    name.as_str(),
                    "true" | "false" | "re.none" | "re.all" | "re.allchar"
                ) =>
        {
            name.clone()
        }
        Form::Sym(name) => {
            assert!(!name.contains(['|', '\\']));
            format!("|{name}|")
        }
        Form::Num(value)
        | Form::Reserved(value)
        | Form::Keyword(value)
        | Form::OtherLiteral(value) => value.clone(),
        Form::Str(points) => format!(
            "\"{}\"",
            points
                .iter()
                .map(|point| format!("\\u{{{:x}}}", point.as_u32()))
                .collect::<String>()
        ),
        Form::List(items) => format!(
            "({})",
            items
                .iter()
                .enumerate()
                .map(|(i, form)| { text(form, i == 0 || (i == 1 && items[0].reserved("_"))) })
                .collect::<Vec<_>>()
                .join(" ")
        ),
    }
}

#[test]
#[ignore]
fn export_admitted_pin_clauses() {
    let input = std::path::PathBuf::from(std::env::var_os("AXIOM_STRING_CLAUSE_INPUT").unwrap());
    let output = std::path::PathBuf::from(std::env::var_os("AXIOM_STRING_CLAUSE_DIR").unwrap());
    assert!(input.is_absolute() && output.is_absolute());
    let source = std::fs::read_to_string(input).unwrap();
    pin::TRACE_ENABLED.set(true);
    pin::TRACE.with_borrow_mut(|trace| *trace = pin::Trace::default());
    let control = Rc::new(CheckControl::new(&CheckLimits {
        timeout: Some(std::time::Duration::from_secs(20)),
        ..CheckLimits::default()
    }));
    let answer = super::super::driver::decide_script(&source, &control).unwrap();
    let trace = pin::TRACE.with_borrow_mut(std::mem::take);
    std::fs::create_dir_all(&output).unwrap();
    let mut definitions = String::new();
    let mut rows =
        String::from("index\tfolded\taccepted_id\tliterals\tpremise_positions\tquery_prefix\n");
    for (i, clause) in trace.clauses.iter().enumerate() {
        let name = format!("__axiom_checked_clause_{i}");
        assert!(!source.contains(&name));
        definitions.push_str(&format!(
            "(define-fun |{name}| () Bool {})\n",
            text(&clause.meaning, false)
        ));
        rows.push_str(&format!(
            "{i}\t{}\t{}\t{:?}\t{:?}\t{}\n",
            clause.folded,
            clause.id,
            clause
                .literals
                .iter()
                .map(|literal| literal.index())
                .collect::<Vec<_>>(),
            clause.premises,
            clause.query_prefix
        ));
    }
    std::fs::write(output.join("clauses.smt2"), definitions).unwrap();
    std::fs::write(output.join("clauses.tsv"), rows).unwrap();
    std::fs::write(
        output.join("trace.txt"),
        format!(
            "answer {answer:?}\nclauses {}\nfolded_terminal {}\n",
            trace.clauses.len(),
            trace.folded_terminal
        ),
    )
    .unwrap();
}

#[test]
fn alias_premise_copying_spends_the_replay_budget() {
    let mut source = String::from("(declare-const x0 String)(assert (= x0 \"\"))");
    for i in 1..3000 {
        source.push_str(&format!(
            "(declare-const x{i} String)(assert (= x{i} x{}))",
            i - 1
        ));
    }
    source.push_str("(assert (str.in_re x2999 re.allchar))");
    let lowered = parsed(&source);
    let skeleton = skeleton(&lowered).unwrap();
    let literals: Vec<_> = skeleton.atoms.iter().map(|atom| atom.var.pos()).collect();
    let query = query(&lowered, &skeleton, &literals);
    let context = pin::Context::check(&lowered, &skeleton, Rc::new(()), &live()).unwrap();
    assert!(context
        .bind(&query, &literals, &[], &live())
        .unwrap()
        .pin(super::super::driver::STAB_BUDGET, &live())
        .is_err());
}

#[test]
fn folded_closure_binding_refuses_letter_rewrites() {
    use super::super::stab_letter_cert::{derive, LetterRewrite};

    let lowered = parsed(
        "(declare-const y String)(declare-const y1 String)(declare-const x String)\
         (declare-const z String)(assert (= y1 (str.replace_all y \"u\" \"A\")))\
         (assert (= x (str.replace_all y1 \"a\" \"T\")))(assert (= x \"TTT\"))\
         (assert (= z \"u\"))(assert (str.contains y z))",
    );
    let rewrite = LetterRewrite {
        source: 0,
        chain: vec![0, 1],
        pin: 2,
        containment: 4,
        needle_pin: Some(3),
    };
    let system = derive(&lowered.declarations, &lowered.assertions, &rewrite).unwrap();
    let super::super::stab::Answer::Unsat {
        membership_certificate: Some(closure),
        ..
    } = super::super::stab::decide_system(
        &system,
        crate::engine::nfa::NfaBudget::unbounded(),
        &live(),
    )
    .unwrap()
    else {
        panic!("expected a checked empty intersection")
    };
    let closure = closure.with_rewrite(rewrite);
    assert!(super::super::binding::checked_rewrite(&lowered, &closure, &live()).is_ok());
    assert!(pin::checked_closure(&lowered, &closure, &live()).is_err());
}

#[test]
fn regular_language_definitions_preserve_checked_fold_clauses() {
    for (language, expected) in [("ab", ScriptAnswer::Unsat), ("cb", ScriptAnswer::Sat)] {
        assert_eq!(
            answer(&format!(
                "(declare-const R RegLan)(assert (= R (str.to_re \"{language}\")))\
                 (assert (= x \"ab\"))\
                 (assert (str.in_re (str.replace x \"a\" \"c\") R))"
            )),
            expected
        );
    }
}

#[test]
fn an_unreplayed_integer_conflict_keeps_the_checked_pin_clause() {
    assert_eq!(
        answer(
            "(assert (= x \"ab\"))(assert (str.in_re x (str.to_re \"b\")))\
             (assert (= (str.to_int x) 2))",
        ),
        ScriptAnswer::Unsat,
    );
}

#[test]
fn nested_signed_conversion_retains_its_checked_refutation() {
    let source = include_str!("../../../tests/fixtures/strings/nested-signed-conversion.smt2");
    assert_eq!(
        super::super::driver::decide_script(source, &live()).unwrap(),
        ScriptAnswer::Unsat
    );
}

#[test]
fn regular_language_reduction_preserves_a_replayed_fold_terminal() {
    assert_fold_dependent_unsat(
        "(declare-const R RegLan)(assert (= R (str.to_re \"ab\")))\
         (assert (= x \"ab\"))\
         (assert (str.in_re (str.replace x \"a\" \"c\") R))",
    );
}

#[test]
fn length_models_publish_with_a_bounded_check_budget() {
    use std::cell::Cell;
    use std::time::Duration;
    let polls = Rc::new(Cell::new(0u64));
    let clock = polls.clone();
    let limits = CheckLimits {
        timeout: Some(Duration::from_nanos(400)),
        ..CheckLimits::default()
    };
    let control = Rc::new(CheckControl::with_test_clock(&limits, move || {
        let next = clock.get() + 1;
        clock.set(next);
        Duration::from_nanos(next)
    }));
    let answer = super::super::driver::decide_script(
        "(declare-const x String)(assert (= (str.indexof x \"a\" 0) 1))\
         (assert (= (str.len x) 2))(check-sat)",
        &control,
    )
    .unwrap();
    assert_eq!(answer, ScriptAnswer::Sat);
}
