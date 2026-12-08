//! The 2026 logic partition and refusal behavior through the CLI and native API.

use std::collections::BTreeSet;
use std::io::{ErrorKind, Write};
use std::process::{Command, Output, Stdio};

use axiom_smt::command::{execute, CommandErrorKind};
use axiom_smt::elaboration::{ElaborateErrorKind, UnsupportedTerm};
use axiom_smt::query::CheckLimits;
use axiom_smt::reader::{ReadOutcome, SExprReader};
use axiom_smt::session::{Session, SessionError};

fn transcript(script: &str, args: &[&str]) -> Output {
    let mut child = Command::new(env!("CARGO_BIN_EXE_axiom-smt"))
        .args(args)
        .stdin(if script.is_empty() {
            Stdio::null()
        } else {
            Stdio::piped()
        })
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    if let Some(mut input) = child.stdin.take() {
        if let Err(error) = input.write_all(script.as_bytes()) {
            assert_eq!(error.kind(), ErrorKind::BrokenPipe, "{error}");
        }
    }
    child.wait_with_output().unwrap()
}

const DIVISIONS: &str = concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../tools/bench/smtcomp_2026_divisions.json"
);

/// The logics admitted without equality abstraction.
const SUPPORTED_LOGICS: &[&str] = &[
    "ALIA",
    "ANIA",
    "AUFBV",
    "AUFNIRA",
    "BV",
    "BVFP",
    "BVFPLRA",
    "FP",
    "FPLRA",
    "LIA",
    "LRA",
    "NIA",
    "NRA",
    "QF_ABV",
    "QF_ABVFP",
    "QF_ABVFPLRA",
    "QF_ALIA",
    "QF_ANIA",
    "QF_AUFBV",
    "QF_AUFBVFP",
    "QF_AUFBVLIA",
    "QF_AUFBVNIA",
    "QF_AUFLIA",
    "QF_AUFNIA",
    "QF_AX",
    "QF_BV",
    "QF_BVFP",
    "QF_BVFPLRA",
    "QF_BVLRA",
    "QF_DT",
    "QF_FP",
    "QF_FPLRA",
    "QF_IDL",
    "QF_LIA",
    "QF_LIRA",
    "QF_LRA",
    "QF_NIA",
    "QF_NIRA",
    "QF_NRA",
    "QF_RDL",
    "QF_S",
    "QF_SLIA",
    "QF_SNIA",
    "QF_UF",
    "QF_UFBV",
    "QF_UFBVDT",
    "QF_UFBVLIA",
    "QF_UFDT",
    "QF_UFDTLIA",
    "QF_UFDTLIRA",
    "QF_UFDTNIA",
    "QF_UFFP",
    "QF_UFFPDTNIRA",
    "QF_UFIDL",
    "QF_UFLIA",
    "QF_UFLRA",
    "QF_UFNIA",
    "QF_UFNRA",
    "UF",
    "UFBV",
    "UFDTNIA",
    "UFIDL",
    "UFLIA",
    "UFLRA",
    "UFNIA",
    "UFNRA",
];

/// The remaining 2026 division logics, including the certify-only equality abstraction subset.
/// The file cross-check keeps both lists in lockstep with the divisions file.
const UNSUPPORTED_LOGICS: &[&str] = &[
    "ABV",
    "ABVFP",
    "ABVFPLRA",
    "AUFBVDTLIA",
    "AUFBVDTNIA",
    "AUFBVDTNIRA",
    "AUFBVFP",
    "AUFBVFPDTNIRA",
    "AUFDTLIA",
    "AUFDTLIRA",
    "AUFDTNIRA",
    "AUFFPDTNIRA",
    "AUFLIA",
    "AUFLIRA",
    "AUFNIA",
    "UFBVDT",
    "UFBVDTLIA",
    "UFBVDTNIA",
    "UFBVDTNIRA",
    "UFBVFP",
    "UFBVFPDTNIRA",
    "UFBVLIA",
    "UFDT",
    "UFDTLIA",
    "UFDTLIRA",
    "UFDTNIRA",
    "UFFPDTNIRA",
    "UFNIRA",
];

fn equality_admitted(logic: &str) -> bool {
    cfg!(feature = "certify")
        && [
            "UFLIA",
            "UFLRA",
            "UFLIRA",
            "UFNRA",
            "UFNIA",
            "UFNIRA",
            "AUFNIRA",
            "AUFLIA",
            "AUFLIRA",
            "AUFNIA",
            "ALIA",
            "ANIA",
            "UFIDL",
            "UFDT",
            "UFDTLIA",
            "UFDTLIRA",
            "UFDTNIA",
            "UFDTNIRA",
            "AUFDTLIA",
            "AUFDTLIRA",
            "AUFDTNIRA",
            "ABV",
            "AUFBV",
            "UFBV",
            "UFBVDT",
            "UFBVLIA",
            "UFBVDTLIA",
            "UFBVDTNIA",
            "UFBVDTNIRA",
            "AUFBVDTLIA",
            "AUFBVDTNIA",
            "AUFBVDTNIRA",
            "UFFPDTNIRA",
            "AUFFPDTNIRA",
            "UFBVFPDTNIRA",
            "AUFBVFPDTNIRA",
        ]
        .contains(&logic)
}

/// The logic names in the divisions file: the quoted strings that sit inside a `[ ... ]` array,
/// as opposed to the quoted track and division keys that sit at object level.
fn logic_names_in(text: &str) -> BTreeSet<&str> {
    let mut names = BTreeSet::new();
    let bytes = text.as_bytes();
    let mut in_string = false;
    let mut start = 0usize;
    let mut array_depth = 0usize;
    let mut i = 0usize;
    while i < bytes.len() {
        match bytes[i] {
            b'"' if !in_string => {
                in_string = true;
                start = i + 1;
                i += 1;
            }
            b'"' => {
                if array_depth > 0 {
                    names.insert(&text[start..i]);
                }
                in_string = false;
                i += 1;
            }
            b'\\' if in_string => i += 2,
            b'[' => {
                array_depth += 1;
                i += 1;
            }
            b']' => {
                array_depth = array_depth.saturating_sub(1);
                i += 1;
            }
            _ => i += 1,
        }
    }
    names
}

#[test]
fn the_logic_table_is_the_complete_2026_divisions_set() {
    let text =
        std::fs::read_to_string(DIVISIONS).expect("the 2026 divisions file ships with the crate");
    let in_file = logic_names_in(&text);
    assert!(
        in_file.contains("QF_UF"),
        "QF_UF is a supported logic and must be present in the divisions file"
    );
    let table: BTreeSet<&str> = UNSUPPORTED_LOGICS.iter().copied().collect();
    assert!(
        in_file.contains("QF_AX"),
        "QF_AX must be present in the divisions file"
    );
    let file_minus_supported = in_file
        .into_iter()
        .filter(|l| !SUPPORTED_LOGICS.contains(l))
        .collect();
    assert_eq!(
        table, file_minus_supported,
        "the table and the divisions file disagree: a logic is missing from one or the other"
    );
    assert_eq!(
        table.len(),
        UNSUPPORTED_LOGICS.len(),
        "the table must hold each logic exactly once"
    );
    let mut sorted = UNSUPPORTED_LOGICS.to_vec();
    sorted.sort();
    assert_eq!(
        sorted,
        UNSUPPORTED_LOGICS.to_vec(),
        "the table must be sorted"
    );
}

#[cfg(feature = "certify")]
#[test]
fn certify_admits_every_non_fp_logic_in_the_equality_divisions() {
    let text = std::fs::read_to_string(DIVISIONS).unwrap();
    for division in [
        "Equality",
        "Equality+LinearArith",
        "Equality+NonLinearArith",
        "Equality+MachineArith",
    ] {
        let key = format!("\"{division}\":");
        let mut covered = BTreeSet::new();
        for (start, _) in text.match_indices(key.as_str()) {
            let suffix = &text[start..];
            let open = suffix.find('[').unwrap();
            let close = open + suffix[open..].find(']').unwrap() + 1;
            covered.extend(logic_names_in(&suffix[open..close]));
        }
        assert!(!covered.is_empty(), "{division}");
        for logic in covered {
            if !logic.contains("FP") {
                assert!(
                    SUPPORTED_LOGICS.contains(&logic) || equality_admitted(logic),
                    "{division}: {logic}"
                );
            }
        }
    }
}

#[test]
fn every_remaining_logic_follows_competition_admission() {
    for logic in UNSUPPORTED_LOGICS {
        // A script the QF_UF front end would otherwise answer, under an unsupported logic.
        for (body, admitted_answer) in [
            (
                "(declare-const p Bool)(assert p)(check-sat)",
                b"unknown\n".as_slice(),
            ),
            (
                "(declare-const p Bool)(assert false)(check-sat)",
                b"unsat\n".as_slice(),
            ),
        ] {
            let script = format!("(set-logic {logic}){body}");
            let output = transcript(&script, &["--competition"]);
            if equality_admitted(logic) {
                assert!(output.status.success(), "{logic}: {output:?}");
                assert!(output.stderr.is_empty(), "{logic}: {output:?}");
                assert_eq!(output.stdout, admitted_answer, "{logic}: {output:?}");
                continue;
            }
            assert!(!output.status.success(), "{logic}: {output:?}");
            assert!(output.stderr.is_empty(), "{logic}: {output:?}");
            // Competition stops at the first failed command with the generic error: exactly one
            // line, and never a `sat` or `unsat` status.
            assert_eq!(
                output.stdout, b"(error \"command failed\")\n",
                "{logic}: {output:?}"
            );
        }
    }
}

#[test]
fn quantified_uf_arithmetic_keeps_first_error_rejection() {
    for logic in ["UFLIA", "UFLRA", "UFIDL"] {
        for body in [
            "(declare-sort U 0)(declare-fun f (U) U)(assert (forall ((x U)) (= (f x x) x)))",
            "(declare-sort U 0)(declare-sort V 0)(declare-fun f (U) U)(assert (forall ((x V)) (= (f x) (f x))))",
            "(declare-sort U 0)(assert (forall ((x U)) x))",
        ] {
            let output = transcript(&format!("(set-logic {logic}){body}(check-sat)"), &["--competition"]);
            assert!(!output.status.success());
            assert_eq!(output.stdout, b"(error \"command failed\")\n");
        }
    }
}

#[test]
fn datatype_combinations_admit_boolean_sat_and_pure_subset_unsat() {
    for logic in ["QF_UFDTLIA", "QF_UFDTLIRA", "QF_UFDTNIA", "QF_UFBVDT"] {
        for (assertion, expected) in [("p", "sat\n"), ("false", "unsat\n")] {
            let script =
                format!("(set-logic {logic})(declare-const p Bool)(assert {assertion})(check-sat)");
            let output = transcript(&script, &["--competition"]);
            assert!(output.status.success(), "{logic}: {output:?}");
            assert!(output.stderr.is_empty(), "{logic}: {output:?}");
            assert_eq!(output.stdout, expected.as_bytes(), "{logic}: {output:?}");
        }
    }
}

#[cfg(feature = "certify")]
#[test]
fn datatype_combinations_replay_original_names_on_the_core_track() {
    for logic in ["QF_UFDTLIA", "QF_UFDTLIRA", "QF_UFDTNIA", "QF_UFBVDT"] {
        let script = format!("(set-option :print-success false)(set-option :produce-unsat-cores true)(set-logic {logic})(declare-datatype D ((A)(B)))(declare-fun x () D)(declare-fun y () D)(assert (! (= x A) :named first))(assert (! (= y B) :named second))(assert (! (= x y) :named third))(check-sat)(get-unsat-core)");
        let output = transcript(&script, &["--competition=unsat-core"]);
        assert!(output.status.success(), "{logic}: {output:?}");
        assert!(output.stderr.is_empty(), "{logic}: {output:?}");
        assert_eq!(
            output.stdout, b"unsat\n(first second third)\n",
            "{logic}: {output:?}"
        );
    }
}

#[test]
fn every_remaining_logic_follows_plain_admission() {
    for logic in UNSUPPORTED_LOGICS {
        let sat_script = format!("(set-logic {logic})(declare-const p Bool)(assert p)(check-sat)");
        let sat_output = transcript(&sat_script, &[]);
        if equality_admitted(logic) {
            assert!(sat_output.status.success(), "{logic}: {sat_output:?}");
            assert!(sat_output.stderr.is_empty(), "{logic}: {sat_output:?}");
            assert_eq!(sat_output.stdout, b"unknown\n", "{logic}: {sat_output:?}");
            let unsat_script =
                format!("(set-logic {logic})(declare-const p Bool)(assert false)(check-sat)");
            let unsat_output = transcript(&unsat_script, &[]);
            assert!(unsat_output.status.success(), "{logic}: {unsat_output:?}");
            assert!(unsat_output.stderr.is_empty(), "{logic}: {unsat_output:?}");
            assert_eq!(unsat_output.stdout, b"unsat\n", "{logic}: {unsat_output:?}");
            continue;
        }
        assert!(!sat_output.status.success(), "{logic}: {sat_output:?}");
        assert!(sat_output.stderr.is_empty(), "{logic}: {sat_output:?}");
        let sat_text = String::from_utf8(sat_output.stdout).unwrap();
        let lines: Vec<&str> = sat_text.lines().collect();
        assert!(
            lines[0].contains("UnsupportedLogic") && lines[0].contains(logic),
            "{logic}: the first line must name the unsupported logic; {lines:?}"
        );
        // A refused logic leaves the interpretation of later checks incomplete.
        assert_eq!(
            lines.last().copied().unwrap(),
            "unknown",
            "{logic}: the later well-formed check still answers; {lines:?}"
        );

        let unsat_script =
            format!("(set-logic {logic})(declare-const p Bool)(assert false)(check-sat)");
        let unsat_output = transcript(&unsat_script, &[]);
        assert!(!unsat_output.status.success(), "{logic}: {unsat_output:?}");
        let unsat_text = String::from_utf8(unsat_output.stdout).unwrap();
        let lines: Vec<&str> = unsat_text.lines().collect();
        assert!(
            lines[0].contains("UnsupportedLogic") && lines[0].contains(logic),
            "{logic}: {lines:?}"
        );
        assert_eq!(
            lines.last().copied().unwrap(),
            "unknown",
            "{logic}: the later well-formed check still answers; {lines:?}"
        );
    }
}

/// One case per dormant-family construct: the command that uses the construct is refused by
/// name, and the later well-formed QF_UF check on the same session still answers.
const DORMANT_CONSTRUCTS: &[(&str, &str, &str, &str)] = &[
    (
        "bit-vector sort",
        "(declare-const b (_ BitVec 4))",
        "Malformed",
        "",
    ),
    (
        "bit-vector literal",
        "(assert #b0101)",
        "Unsupported(Literal)",
        "",
    ),
    (
        "bit-vector add",
        "(declare-const x (_ BitVec 4))(declare-const y (_ BitVec 4))(assert (bvadd x y))",
        "Malformed",
        "",
    ),
    (
        "string sort",
        "(declare-const s String)",
        "UnknownSort",
        "String",
    ),
    (
        "string literal",
        "(assert \"a\")",
        "Unsupported(Literal)",
        "",
    ),
    (
        "string in reglan",
        "(declare-const s String)(declare-const r RegLan)(assert (str.in_re s r))",
        "UnknownSort",
        "String",
    ),
    (
        "reglan operator",
        "(assert ((_ re.^ 2) re.none))",
        "Unsupported(IndexedIdentifier)",
        "",
    ),
    ("real sort", "(declare-const r Real)", "UnknownSort", "Real"),
    (
        "integer sort",
        "(declare-const i Int)",
        "UnknownSort",
        "Int",
    ),
    ("real literal", "(assert 1.5)", "Unsupported(Literal)", ""),
    (
        "real plus",
        "(declare-const a Real)(assert (+ a a))",
        "UnknownSort",
        "Real",
    ),
    (
        "real less-than",
        "(declare-const a Real)(assert (< a a))",
        "UnknownSort",
        "Real",
    ),
    (
        "forall",
        "(assert (forall ((x Bool)) x))",
        "Unsupported(Quantifier)",
        "",
    ),
    (
        "exists",
        "(assert (exists ((x Bool)) x))",
        "Unsupported(Quantifier)",
        "",
    ),
    (
        "let hiding a name",
        "(declare-const p Bool)(assert (let ((p true)(p false)) p))",
        "DuplicateBinder",
        "",
    ),
];

#[test]
fn the_dormant_families_are_refused_by_name_and_recover() {
    const RECOVERY: &str = "(declare-const q Bool)(assert q)(check-sat)";
    for &(label, head, error, error_name) in DORMANT_CONSTRUCTS {
        let script = format!("{head}{RECOVERY}");
        // Competition mode stops at the first failed command; no status line follows.
        let competition = transcript(&script, &["--competition"]);
        assert!(!competition.status.success(), "{label}: {competition:?}");
        assert!(competition.stderr.is_empty(), "{label}: {competition:?}");
        assert_eq!(
            competition.stdout, b"(error \"command failed\")\n",
            "{label}: {competition:?}"
        );
        // Plain mode: the command that uses the construct is refused by name, and a later
        // well-formed QF_UF check on the same session still answers.
        let plain = transcript(&script, &[]);
        assert!(!plain.status.success(), "{label}: {plain:?}");
        assert!(plain.stderr.is_empty(), "{label}: {plain:?}");
        let plain_text = String::from_utf8(plain.stdout).unwrap();
        let lines: Vec<&str> = plain_text.lines().collect();
        assert!(
            lines[0].contains(error),
            "{label}: expected {error}; {lines:?}"
        );
        if !error_name.is_empty() {
            assert!(
                lines[0].contains(error_name),
                "{label}: expected {error_name}; {lines:?}"
            );
        }
        assert_eq!(
            lines.last().copied().unwrap(),
            "sat",
            "{label}: the later well-formed check recovers; {lines:?}"
        );
    }
}

/// The rejection kind the real native entry returns for one form, or a panic if it answers.
fn native_error_kind(script: &[u8]) -> CommandErrorKind {
    let mut reader = SExprReader::new("native.smt2");
    reader
        .feed(script)
        .expect("the probe form is well-formed input");
    reader.finish();
    let form = match reader.next_form().expect("the probe form parses") {
        ReadOutcome::Item(form) => form,
        other => panic!("expected one form, got {other:?}"),
    };
    execute(&mut Session::new(), form, CheckLimits::default())
        .expect_err("a dormant construct is refused by the native entry")
        .kind
}

#[test]
fn the_native_entry_refuses_qf_bvlra_and_dormant_terms_with_named_errors() {
    assert!(
        matches!(
            native_error_kind(b"(set-logic QF_BVLRA)"),
            CommandErrorKind::UnsupportedLogic(logic) if logic == "QF_BVLRA"
        ),
        "set-logic must be refused as an unsupported logic natively"
    );
    assert!(
        matches!(
            native_error_kind(b"(declare-const s String)"),
            CommandErrorKind::Session(SessionError::UnknownSort(name)) if name == "String"
        ),
        "the String sort must be refused natively"
    );
    assert!(
        matches!(
            native_error_kind(b"(assert #b0101)"),
            CommandErrorKind::Elaborate(error)
                if error.kind == ElaborateErrorKind::Unsupported(UnsupportedTerm::Literal)
        ),
        "a bit-vector literal must be refused natively"
    );
    assert!(
        matches!(
            native_error_kind(b"(assert 1.5)"),
            CommandErrorKind::Elaborate(error)
                if error.kind == ElaborateErrorKind::Unsupported(UnsupportedTerm::Literal)
        ),
        "a real literal must be refused natively"
    );
    assert!(
        matches!(
            native_error_kind(b"(assert (forall ((x Bool)) x))"),
            CommandErrorKind::Elaborate(error)
                if error.kind == ElaborateErrorKind::Unsupported(UnsupportedTerm::Quantifier)
        ),
        "a quantifier must be refused natively"
    );
}

#[test]
fn qf_uf_is_unchanged() {
    let cases: &[(&str, &str, &[u8])] = &[
        (
            "sat with a model",
            "(set-option :produce-models true)(declare-const a Bool)(declare-const b Bool)(assert (and a b))(check-sat)(get-model)",
            b"sat\n(\n  (define-fun |a| () Bool true)\n  (define-fun |b| () Bool true)\n)\n",
        ),
        (
            "unsat",
            "(declare-const a Bool)(assert (and a (not a)))(check-sat)",
            b"unsat\n",
        ),
        (
            "push and pop",
            "(declare-const a Bool)(assert a)(push 1)(assert (not a))(check-sat)(pop 1)(check-sat)",
            b"unsat\nsat\n",
        ),
        (
            "check-sat-assuming",
            "(declare-const a Bool)(assert (not a))(check-sat-assuming (a))",
            b"unsat\n",
        ),
        (
            "define-fun",
            "(declare-const a Bool)(declare-const b Bool)(define-fun ab () Bool (and a b))(assert ab)(check-sat)",
            b"sat\n",
        ),
    ];
    for &(label, script, expected) in cases {
        let output = transcript(script, &[]);
        assert!(output.status.success(), "{label}: {output:?}");
        assert!(output.stderr.is_empty(), "{label}: {output:?}");
        assert_eq!(
            output.stdout, expected,
            "{label}: the whole QF_UF transcript must be unchanged; {output:?}"
        );
    }
}
