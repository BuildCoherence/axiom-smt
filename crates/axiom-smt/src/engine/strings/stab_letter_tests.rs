//! Exact inverse-language examples, refusal guards, and exhaustive small-word comparison.

use super::super::stab_letter_reader::read;
use super::*;
use crate::query::{CancellationToken, CheckLimits};

fn script(target: &str, needle: &str) -> String {
    format!("(set-logic QF_S)\n(declare-const y String)\n(declare-const y1 String)\n(declare-const x String)\n(declare-const z String)\n(assert (= y1 (str.replace_all y \"u\" \"A\")))\n(assert (= x (str.replace_all y1 \"a\" \"T\")))\n(assert (= x \"{target}\"))\n(assert (= z \"{needle}\"))\n(assert (str.contains y z))\n")
}

fn answer(text: &str) -> Answer {
    decide(
        &read(text).unwrap(),
        NfaBudget::new(200_000, 800_000, 10_000),
        &CheckControl::new(&CheckLimits::default()),
    )
    .unwrap()
}

/// The letter kernel's answer before the certificate rule publishes it.
fn unpublished(text: &str) -> Answer {
    solve(
        &read(text).unwrap(),
        NfaBudget::new(200_000, 800_000, 10_000),
        &CheckControl::new(&CheckLimits::default()),
    )
    .unwrap()
}

fn sat(text: &str) -> Vec<(u32, Vec<CodePoint>)> {
    let Answer::Sat { witness } = answer(text) else {
        panic!("expected a checked witness");
    };
    witness
}

fn word(text: &str) -> Vec<CodePoint> {
    text.chars()
        .map(|c| CodePoint::new(u32::from(c)).unwrap())
        .collect()
}

fn refuses(original: &str, changed: &str) {
    assert_ne!(original, changed);
    assert!(
        read(changed).is_err(),
        "the additional shape must be refused: {changed}"
    );
}

#[test]
fn inverse_keeps_identity_letters_and_needle_preimages() {
    let witness = sat(&script("ATT", "ua"));
    assert_eq!(witness[0].1, word("uaT"));
    assert_eq!(witness[1].1, word("AaT"));
    assert_eq!(witness[2].1, word("ATT"));
    assert_eq!(witness[3].1, word("ua"));
}

#[test]
fn inverse_composes_overlapping_substitutions_in_order() {
    let text = script("AAA", "uu")
        .replace("\"u\" \"A\"", "\"u\" \"a\"")
        .replace("\"a\" \"T\"", "\"a\" \"A\"");
    let witness = sat(&text);
    assert_eq!(witness[0].1, word("uuA"));
    assert_eq!(witness[1].1, word("aaA"));
    assert_eq!(witness[2].1, word("AAA"));
}

#[test]
fn inverse_empty_image_has_named_source_closure() {
    assert!(matches!(
        answer(&script("u", "")),
        Answer::Unsat {
            membership_certificate: Some(_),
            closures,
            ..
        } if closures == vec![BranchClosure::EmptyVariable { variable: 0 }]
    ));
    let Answer::Unsat {
        dead_branches,
        branch_tree,
        closures,
        ..
    } = unpublished(&script("u", ""))
    else {
        panic!("the output letter has no preimage");
    };
    assert_eq!(dead_branches, 1);
    assert_eq!(branch_tree, 1);
    assert_eq!(closures, vec![BranchClosure::EmptyVariable { variable: 0 }]);
}

#[test]
fn inverse_absent_substring_has_named_source_closure() {
    assert!(matches!(
        answer(&script("TTT", "u")),
        Answer::Unsat {
            membership_certificate: Some(_),
            closures,
            ..
        } if closures == vec![BranchClosure::EmptyVariable { variable: 0 }]
    ));
    let Answer::Unsat {
        dead_branches,
        branch_tree,
        closures,
        ..
    } = unpublished(&script("TTT", "u"))
    else {
        panic!("no inverse contains the needle");
    };
    assert_eq!(dead_branches, 1);
    assert_eq!(branch_tree, 1);
    assert_eq!(closures, vec![BranchClosure::EmptyVariable { variable: 0 }]);
}

#[test]
fn inverse_scans_past_a_mismatching_prefix() {
    assert_eq!(sat(&script("TAT", "ua"))[0].1, word("Tua"));
}

#[test]
fn inverse_empty_and_long_needles_are_exact() {
    assert_eq!(sat(&script("", ""))[0].1, Vec::<CodePoint>::new());
    assert_eq!(sat(&script("AT", ""))[0].1, word("AT"));
    assert!(matches!(
        answer(&script("A", "uu")),
        Answer::Unsat {
            membership_certificate: Some(_),
            closures,
            ..
        } if closures == vec![BranchClosure::EmptyVariable { variable: 0 }]
    ));
    assert!(matches!(
        unpublished(&script("A", "uu")),
        Answer::Unsat { .. }
    ));
}

#[test]
fn inverse_reads_unicode_literal_needle_and_unconstrained_variables() {
    let text = script("\\u{1f642}A", "u")
        .replace(
            "(assert (str.contains y z))",
            "(assert (str.contains y \"u\"))",
        )
        .replace(
            "(declare-const z String)\n",
            "(declare-fun spare () String)\n",
        )
        .replace("(assert (= z \"u\"))\n", "");
    let witness = sat(&text);
    assert_eq!(witness[0].1, word("🙂u"));
    assert!(witness[3].1.is_empty());
}

#[test]
fn inverse_original_assertions_are_rechecked() {
    let mut system = read(&script("AT", "u")).unwrap();
    system.assertions.push(Form::List(vec![
        Form::Sym("=".into()),
        Form::Sym("y".into()),
        Form::Str(word("bad")),
    ]));
    assert!(matches!(
        decide(
            &system,
            NfaBudget::new(200_000, 800_000, 10_000),
            &CheckControl::new(&CheckLimits::default())
        )
        .unwrap(),
        Answer::Incomplete(IncompleteReason::WitnessRecheck)
    ));
}

#[test]
fn inverse_charges_work_and_preserves_stop() {
    let system = read(&script("AT", "u")).unwrap();
    let control = CheckControl::new(&CheckLimits::default());
    assert!(matches!(
        decide(&system, NfaBudget::new(100, 100, 1), &control).unwrap(),
        Answer::Incomplete(IncompleteReason::Budget)
    ));
    assert!(matches!(
        decide(&system, NfaBudget::new(0, 100, 1000), &control).unwrap(),
        Answer::Incomplete(IncompleteReason::Budget)
    ));
    let token = CancellationToken::new();
    token.cancel();
    let cancelled = CheckControl::new(&CheckLimits {
        timeout: None,
        cancellation: Some(token),
    });
    assert!(matches!(
        decide(&system, NfaBudget::new(100, 100, 1000), &cancelled).unwrap(),
        Answer::Stopped
    ));
}

#[test]
fn reader_preserves_existing_equation_fragment() {
    let text = "(declare-const x String)(assert (= x \"a\"))";
    assert!(matches!(
        super::super::stab_reader::read_problem(text).unwrap(),
        super::super::stab_reader::Problem::Equations(_)
    ));
    assert!(matches!(
        super::super::stab_reader::read_problem(&script("A", "u")).unwrap(),
        super::super::stab_reader::Problem::Letters(_)
    ));
}

#[test]
fn reader_rejects_non_string_declarations() {
    let original = script("A", "u");
    refuses(&original, &original.replace("y String", "y Int"));
    refuses(&original, &original.replace("y String", "y Bool"));
}

#[test]
fn reader_rejects_duplicate_and_domain_declarations() {
    let original = script("A", "u");
    refuses(
        &original,
        &original.replace(
            "(declare-const y String)",
            "(declare-const y String)(declare-const y String)",
        ),
    );
    refuses(
        &original,
        &original.replace(
            "(declare-const y String)",
            "(declare-fun y (String) String)",
        ),
    );
    refuses(
        &original,
        &original.replace(
            "(declare-const y String)",
            "(declare-const y String ignored)",
        ),
    );
}

#[test]
fn reader_rejects_unknown_variables_and_compound_inputs() {
    let original = script("A", "u");
    refuses(
        &original,
        &original.replace("str.replace_all y ", "str.replace_all missing "),
    );
    refuses(
        &original,
        &original.replace("str.replace_all y ", "str.replace_all (str.++ y y) "),
    );
}

#[test]
fn reader_rejects_non_letter_replacements() {
    let original = script("A", "u");
    for pattern in ["", "uu"] {
        refuses(
            &original,
            &original.replace("\"u\" \"A\"", &format!("\"{pattern}\" \"A\"")),
        );
    }
    for replacement in ["", "AA"] {
        refuses(
            &original,
            &original.replace("\"u\" \"A\"", &format!("\"u\" \"{replacement}\"")),
        );
    }
    refuses(&original, &original.replace("\"u\" \"A\"", "z \"A\""));
    refuses(&original, &original.replace("\"u\" \"A\"", "\"u\" z"));
}

#[test]
fn reader_rejects_wrong_operators_and_arities() {
    let original = script("A", "u");
    refuses(
        &original,
        &original.replace("str.replace_all", "str.replace"),
    );
    refuses(&original, &original.replace("\"u\" \"A\"", "\"u\" \"A\" z"));
    refuses(&original, &original.replace("(= x \"A\")", "(= x \"A\" z)"));
    refuses(
        &original,
        &original.replace("(str.contains y z)", "(str.contains y z x)"),
    );
    refuses(
        &original,
        &original.replace("(assert (= x \"A\"))", "(assert (= x \"A\") false)"),
    );
}

#[test]
fn reader_rejects_multiple_containments_and_pins() {
    let original = script("A", "u");
    refuses(
        &original,
        &(original.clone() + "(assert (str.contains y z))"),
    );
    refuses(&original, &(original.clone() + "(assert (= x \"T\"))"));
}

#[test]
fn reader_rejects_extra_constraints_and_commands() {
    let original = script("A", "u");
    for tail in [
        "(assert (not (str.contains y z)))",
        "(assert (str.in_re y re.none))",
        "(assert (= y z))",
        "(push 1)",
        "(define-fun p () String \"a\")",
    ] {
        refuses(&original, &(original.clone() + tail));
    }
    refuses(
        &original,
        &original.replace("(assert (str.contains y z))", "(assert (and))"),
    );
}

#[test]
fn reader_rejects_unpinned_endpoint_or_needle() {
    let original = script("A", "u");
    refuses(&original, &original.replace("(assert (= x \"A\"))\n", ""));
    refuses(&original, &original.replace("(assert (= z \"u\"))\n", ""));
    refuses(
        &original,
        &original.replace("(assert (str.contains y z))\n", ""),
    );
}

#[test]
fn reader_rejects_disconnected_forked_and_cyclic_chains() {
    let original = script("A", "u");
    refuses(
        &original,
        &original.replace("str.replace_all y1 ", "str.replace_all z "),
    );
    refuses(
        &original,
        &original.replace("str.replace_all y1 ", "str.replace_all y "),
    );
    refuses(
        &original,
        &original.replace("(= x (str.replace_all y1", "(= y (str.replace_all y1"),
    );
    refuses(
        &original,
        &(original.clone() + "(assert (= y1 (str.replace_all y \"a\" \"T\")))"),
    );
}

#[test]
fn reader_rejects_shared_needle_and_intermediate_pins() {
    let original = script("A", "u");
    refuses(
        &original,
        &original
            .replace("(assert (= z \"u\"))", "")
            .replace("str.contains y z", "str.contains y x"),
    );
    refuses(&original, &(original.clone() + "(assert (= y1 \"T\"))"));
    refuses(
        &original,
        &original
            .replace("(assert (= z \"u\"))", "(assert (= y \"u\"))")
            .replace("str.contains y z", "str.contains y y"),
    );
}

#[test]
fn reader_accepts_reordered_reversed_equations_and_let_conjunctions() {
    let original = script("AT", "u");
    let text = original
        .replace(
            "(assert (= y1 (str.replace_all y \"u\" \"A\")))",
            "(assert (= (str.replace_all y \"u\" \"A\") y1))",
        )
        .replace(
            "(assert (= x \"AT\"))\n(assert (= z \"u\"))",
            "(assert (let ((p \"AT\")) (and (= p x) (= \"u\" z))))",
        );
    assert_eq!(sat(&text)[0].1, word("uT"));
}

/// Exhausts all short words over an alphabet closed under the composed substitutions.
#[test]
fn inverse_matches_exhaustive_shared_source_search() {
    let alphabet = ['u', 'a', 'A', 'T'];
    let mut words = vec![String::new()];
    let mut level = vec![String::new()];
    for _ in 0..3 {
        level = level
            .iter()
            .flat_map(|prefix| alphabet.iter().map(move |c| format!("{prefix}{c}")))
            .collect();
        words.extend(level.clone());
    }
    for target in &words {
        for needle in &words[..21] {
            let expected = words.iter().any(|source| {
                source.replace('u', "A").replace('a', "T") == *target && source.contains(needle)
            });
            let actual = matches!(answer(&script(target, needle)), Answer::Sat { .. });
            assert_eq!(actual, expected, "target={target:?}, needle={needle:?}");
        }
    }
}

#[test]
fn inverse_discovers_a_preimage_among_substitution_keys() {
    let text = script("a", "c")
        .replace("\"u\" \"A\"", "\"a\" \"b\"")
        .replace("\"a\" \"T\"", "\"c\" \"a\"");
    assert_eq!(sat(&text)[0].1, word("c"));
}

#[test]
fn inverse_meter_polls_after_creation() {
    let token = CancellationToken::new();
    let control = CheckControl::new(&CheckLimits {
        cancellation: Some(token.clone()),
        ..CheckLimits::default()
    });
    let mut meter = Meter::new(NfaBudget::unbounded(), &control).unwrap();
    token.cancel();
    assert!(matches!(meter.charge(), Err(NfaError::Stopped(_))));
    assert!(matches!(
        Meter::new(NfaBudget::new(0, 0, 0), &control),
        Err(NfaError::Stopped(_))
    ));
}

#[test]
fn reader_records_the_first_chain_refusal() {
    let original = script("A", "u");
    for (changed, reason) in [
        (
            original.replace("str.replace_all y1 ", "str.replace_all y "),
            "a fork in the replacement chain",
        ),
        (
            original.replace("str.replace_all y1 ", "str.replace_all z "),
            "a disconnected replacement chain",
        ),
        (
            original.clone() + "(assert (= y1 (str.replace_all y \"a\" \"T\")))",
            "multiple definitions of a replacement output",
        ),
    ] {
        assert_eq!(read(&changed).unwrap_err(), reason);
    }
}

#[test]
fn reader_refuses_a_problem_without_replacements() {
    let text = "(declare-const y String)(declare-const z String)(assert (= y \"A\"))(assert (= z \"u\"))(assert (str.contains y z))";
    assert_eq!(read(text).unwrap_err(), "no replacement chain");
}

#[test]
fn inverse_ground_recheck_refuses_malformed_atoms() {
    let original = read(&script("AT", "u")).unwrap();
    let malformed = [
        Form::Sym("true".into()),
        Form::List(vec![Form::Sym("=".into()), Form::Sym("y".into())]),
        Form::List(vec![
            Form::Sym("bad".into()),
            Form::Sym("y".into()),
            Form::Str(word("uT")),
        ]),
        Form::List(vec![
            Form::Sym("=".into()),
            Form::Sym("missing".into()),
            Form::Str(word("uT")),
        ]),
        Form::List(vec![
            Form::Sym("=".into()),
            Form::List(vec![
                Form::Sym("str.replace".into()),
                Form::Sym("y".into()),
                Form::Str(word("u")),
                Form::Str(word("A")),
            ]),
            Form::Sym("x".into()),
        ]),
    ];
    for atom in malformed {
        let mut system = read(&script("AT", "u")).unwrap();
        system.assertions.push(atom);
        let result = decide(
            &system,
            NfaBudget::unbounded(),
            &CheckControl::new(&CheckLimits::default()),
        )
        .unwrap();
        assert!(
            matches!(result, Answer::Incomplete(IncompleteReason::WitnessRecheck)),
            "{result:?}"
        );
    }
    assert_eq!(original.assertions.len(), 5);
}

#[test]
fn reader_refuses_assertions_after_the_query_or_exit() {
    let original = script("A", "u") + "(check-sat)";
    assert_eq!(
        read(&(original.clone() + "(assert (str.contains y z))")).unwrap_err(),
        "a replacement assertion after the query"
    );
    assert_eq!(
        read(&(original.clone() + "(exit)(assert (str.contains y z))")).unwrap_err(),
        "a command after replacement script termination"
    );
    assert_eq!(
        read(&(original + "(check-sat)")).unwrap_err(),
        "multiple replacement queries"
    );
}

#[test]
fn reader_refuses_declarations_after_assertions_or_queries() {
    let original = script("A", "u") + "(check-sat)";
    let text = original.replace("(declare-const y String)\n", "").replace(
        "(assert (= x \"A\"))",
        "(declare-const y String)(assert (= x \"A\"))",
    );
    assert_eq!(
        read(&text).unwrap_err(),
        "a replacement declaration after an assertion or query"
    );
    assert_eq!(
        read(&(original + "(declare-const extra String)")).unwrap_err(),
        "a replacement declaration after an assertion or query"
    );
}

#[test]
fn reader_refuses_model_requests_before_the_query() {
    let original = script("A", "u");
    assert_eq!(
        read(&format!("(get-model){original}")).unwrap_err(),
        "a replacement model request before the query"
    );
}
