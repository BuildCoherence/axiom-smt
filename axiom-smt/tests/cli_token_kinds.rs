use std::io::Write;
use std::process::{Command, Output, Stdio};

fn output(script: &str, profile: &str) -> Output {
    let script = if profile == "--competition=incremental" {
        format!(
            "(set-option :print-success true){script}{}",
            if script.contains("(exit)") {
                ""
            } else {
                "(exit)"
            }
        )
    } else {
        script.to_owned()
    };
    let mut child = Command::new(env!("CARGO_BIN_EXE_axiom-smt"))
        .arg(profile)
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

fn answers(script: &str, profile: &str) -> Vec<String> {
    let output = output(script, profile);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stdout)
    );
    String::from_utf8(output.stdout)
        .unwrap()
        .lines()
        .filter(|line| *line != "success")
        .map(str::to_owned)
        .collect()
}

#[test]
fn logic_symbols_have_the_same_quoted_and_simple_spelling() {
    for logic in "QF_UF QF_AX QF_BV QF_UFBV QF_UFBVLIA QF_ABV QF_AUFBV QF_AUFBVLIA QF_AUFBVNIA BV UFBV AUFBV UF QF_FPLRA QF_BVFPLRA QF_FP QF_BVFP QF_ABVFP FP QF_DT QF_UFDT QF_S QF_SLIA QF_SNIA QF_UFLRA QF_UFLIA QF_UFIDL QF_AUFLIA QF_ALIA QF_UFNIA QF_UFNRA QF_ANIA QF_AUFNIA QF_BVLRA QF_LRA LRA QF_RDL QF_NIA QF_NRA QF_LIA LIA QF_IDL UFLIA UFIDL UFLRA".split_whitespace() {
        for profile in ["--competition", "--competition=incremental"] {
            let simple = format!("(set-logic {logic})(assert true)(check-sat)");
            let quoted = format!("(set-logic |{logic}|)(assert true)(check-sat)");
            assert_eq!(answers(&quoted, profile), answers(&simple, profile), "{logic} {profile}");
        }
    }
}

#[test]
fn logic_names_reject_literal_tokens() {
    for logic in ["QF_UF", "QF_AX", "QF_LIA", "QF_FP", "QF_DT"] {
        let script = format!("(set-logic \"{logic}\")(assert true)(check-sat)");
        let response = output(&script, "--competition");
        assert!(!response.status.success());
        assert!(!String::from_utf8(response.stdout)
            .unwrap()
            .lines()
            .any(|line| matches!(line, "sat" | "unsat" | "unknown")));
    }
}

#[test]
fn reserved_word_function_names_remain_symbols() {
    for logic in ["QF_UFLIA", "QF_UFLRA", "QF_UFIDL"] {
        let sort = if logic == "QF_UFLRA" { "Real" } else { "Int" };
        for name in ["let", "!", "_", "as"] {
            for profile in ["--competition", "--competition=incremental"] {
                let script = format!("(set-logic {logic})(declare-fun |{name}| ({sort} {sort}) {sort})(assert (= (|{name}| 1 2) 0))(check-sat)");
                assert_eq!(
                    answers(&script, profile),
                    ["sat"],
                    "{logic} {name} {profile}"
                );
            }
        }
    }
}

#[test]
fn quoted_bit_vector_operators_match_simple_symbols() {
    for profile in ["--competition", "--competition=incremental"] {
        for script in [
            "(set-logic UFBV)(define-fun f ((x (_ BitVec 8))) (_ BitVec 8) (|bvnot| x))(assert (= (f #x00) #xff))(check-sat)",
            "(set-logic UFBV)(assert (= (|bvnot| #x00) #xff))(check-sat)",
        ] {
            assert_eq!(answers(script, profile), ["sat"]);
        }
    }
}

#[test]
fn numeric_binders_preserve_quantified_unsat() {
    for logic in ["LIA", "LRA", "UFLIA", "UFLRA", "UFIDL"] {
        let (sort, literal) = if logic.ends_with("LRA") {
            ("Real", "1.25")
        } else {
            ("Int", "1")
        };
        for profile in ["--competition", "--competition=incremental"] {
            let script = format!("(set-logic {logic})(assert (forall ((|{literal}| {sort})) (> |{literal}| {literal})))(check-sat)");
            assert_eq!(answers(&script, profile), ["unsat"], "{logic} {profile}");
        }
    }
}

#[test]
fn local_symbol_spellings_preserve_sat() {
    for logic in [
        "QF_UF", "QF_BV", "QF_LIA", "QF_LRA", "QF_UFDT", "QF_S", "QF_SLIA", "QF_FP",
    ] {
        for name in [
            "true", "false", "0", "1.25", "#x01", "#b1", "\"a\"", ":named", "let", "x",
        ] {
            for profile in ["--competition", "--competition=incremental"] {
                let script = format!("(set-logic {logic})(assert (let ((|{name}| false)) (not |{name}|)))(check-sat)");
                assert_eq!(
                    answers(&script, profile),
                    ["sat"],
                    "{logic} {name} {profile}"
                );
            }
        }
    }
}

#[test]
fn quoted_integer_constants_remain_distinct_from_integer_literals() {
    for name in ["0", "1.25", "#x01", "#b1", "\"a\"", ":named", "let", "x"] {
        for profile in ["--competition", "--competition=incremental"] {
            let script = format!("(set-logic QF_SLIA)(declare-fun |{name}| () Int)(assert (distinct |{name}| 0))(check-sat)");
            assert_eq!(answers(&script, profile), ["sat"], "{name} {profile}");
        }
    }
}

#[test]
fn fixed_quoted_local_corpus_matches_ordinary_symbols() {
    for script in [
        include_str!("fixtures/token-kinds/inc1.smt2"),
        include_str!("fixtures/token-kinds/deffun_num_arg.smt2"),
        include_str!("fixtures/token-kinds/deffun_num_ground.smt2"),
        include_str!("fixtures/token-kinds/let_num_ground.smt2"),
        include_str!("fixtures/token-kinds/let_num_outside.smt2"),
        include_str!("fixtures/token-kinds/let_num_q.smt2"),
        include_str!("fixtures/token-kinds/num1.smt2"),
        include_str!("fixtures/token-kinds/num1sq.smt2"),
        include_str!("fixtures/token-kinds/num_sym_decl.smt2"),
    ] {
        let script = script
            .replace("(set-option :print-success false)", "")
            .replace("(declare-const x Int)", "(declare-fun x () Int)");
        let ordinary = script
            .replace("|1.0|", "numeric_local_real")
            .replace("|1|", "numeric_local_int");
        for profile in ["--competition", "--competition=incremental"] {
            let expected = answers(&ordinary, profile);
            assert_eq!(answers(&script, profile), expected, "{profile}: {script}");
        }
    }
}
