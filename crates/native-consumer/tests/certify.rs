use axiom_smt::command::{execute, CommandOutcomeKind, CommandRequest};
use axiom_smt::query::{CheckLimits, ProofMode, SessionConfig};
use axiom_smt::reader::{ReadOutcome, SExprReader};
use axiom_smt::session::{CheckStatus, Session};
use std::io::Write;
use std::process::{Command, Stdio};

fn resolved_features(features: &[&str], dependency_features: &[&str]) {
    let manifest = format!("{}/Cargo.toml", env!("CARGO_MANIFEST_DIR"));
    let version = Command::new("rustc")
        .arg("-vV")
        .output()
        .expect("rustc host");
    assert!(version.status.success());
    let version = String::from_utf8(version.stdout).unwrap();
    let host = version
        .lines()
        .find_map(|line| line.strip_prefix("host: "))
        .expect("rustc host triple");
    let mut command = Command::new(env!("CARGO"));
    command.args([
        "metadata",
        "--format-version",
        "1",
        "--locked",
        "--offline",
        "--filter-platform",
        host,
        "--no-default-features",
        "--manifest-path",
        &manifest,
    ]);
    if !features.is_empty() {
        command.args(["--features", &features.join(",")]);
    }
    let metadata = command.output().expect("cargo metadata");
    assert!(
        metadata.status.success(),
        "{}",
        String::from_utf8_lossy(&metadata.stderr)
    );
    let mut check = Command::new("python3")
        .args([
            "-c",
            r#"
import json, sys
metadata = json.load(sys.stdin)
ids = {package['name']: package['id'] for package in metadata['packages']}
nodes = {node['id']: node['features'] for node in metadata['resolve']['nodes']}
native = sorted(filter(None, sys.argv[1].split(',')))
dependency = sorted(['default', *filter(None, sys.argv[2].split(','))])
assert nodes[ids['axiom-native-consumer']] == native, nodes
assert nodes[ids['axiom-smt']] == dependency, nodes
"#,
            &features
                .iter()
                .filter(|name| !name.contains('/'))
                .copied()
                .collect::<Vec<_>>()
                .join(","),
            &dependency_features.join(","),
        ])
        .stdin(Stdio::piped())
        .spawn()
        .expect("feature resolution check");
    check
        .stdin
        .take()
        .unwrap()
        .write_all(&metadata.stdout)
        .unwrap();
    assert!(check.wait().unwrap().success());
}

#[test]
fn native_features_forward_independently() {
    for features in [
        &[][..],
        &["proofs"][..],
        &["certify"][..],
        &["certify", "proofs"][..],
    ] {
        resolved_features(features, features);
    }
}

#[test]
fn native_certify_allows_explicit_dependency_injection() {
    resolved_features(
        &["certify", "axiom-smt/test-panic-injection"],
        &["certify", "test-panic-injection"],
    );
}

#[test]
fn sort_alias_is_unrepresentable_in_native_trace_v1() {
    use axiom_native_consumer::compiler::compile;
    use axiom_native_consumer::trace::hex;
    use axiom_smt::session::Session;

    let alias = b"(define-sort Alias () Bool)";
    let input = [alias.as_slice(), b"(check-sat)"].concat();
    let before = Session::default().query_generation();
    let record = format!(
        "axiom-smt-cli-capture\t1\ninput\t{}\nevent\t0\taccepted\t{}\t{before}\t{}\t-\t\t{}\nquery\t0\t1\nend\tcomplete\t1\n",
        hex(&input),
        hex(b"define-sort"),
        before + 1,
        hex(alias),
    );
    assert_eq!(
        compile(input, &record).unwrap_err(),
        "UNREPRESENTABLE:sort aliases require native trace support"
    );
}

#[allow(
    dead_code,
    reason = "Native checks share the public encoding and symmetry corpus."
)]
#[path = "../../axiom-smt/src/engine/encode/tests/cases.rs"]
mod cases;

fn proof_modes() -> Vec<ProofMode> {
    let mut modes = vec![ProofMode::Disabled];
    if cfg!(feature = "proofs") {
        modes.push(ProofMode::Enabled);
    }
    modes
}

fn session(mode: ProofMode) -> Session {
    Session::try_with_config(SessionConfig {
        proof_mode: mode,
        ..SessionConfig::default()
    })
    .unwrap()
}

fn load(session: &mut Session, script: &str) -> Vec<CheckStatus> {
    let mut reader = SExprReader::new("native-certify.smt2");
    reader.feed(script.as_bytes()).unwrap();
    reader.finish();
    let mut answers = Vec::new();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        let outcome = execute(session, form, CheckLimits::default()).unwrap();
        if let CommandOutcomeKind::Request(CommandRequest::Check(prepared)) = outcome.kind {
            answers.push(session.check_prepared(prepared).unwrap());
        }
    }
    answers
}

#[test]
fn native_selected_encodings_and_proof_modes_accept_without_injection() {
    for mode in proof_modes() {
        for &(name, script, expected) in cases::CASES.iter().chain(cases::SYMMETRY_CASES) {
            let mut session = session(mode);
            let status = if expected == "sat" {
                CheckStatus::Sat
            } else {
                CheckStatus::Unsat
            };
            let script = if script.contains("(check-sat") {
                script.to_owned()
            } else {
                format!("(set-logic QF_UF){script}(check-sat)")
            };
            assert_eq!(load(&mut session, &script), [status], "{name} {mode:?}");
            assert_eq!(session.check_status(), Some(status), "{name} {mode:?}");
            assert_eq!(session.current_model_handle().is_some(), expected == "sat");
            assert_eq!(session.check(&[], CheckLimits::default()).unwrap(), status);
            assert!(!session.is_unusable());
        }
    }
}

#[cfg(feature = "certify")]
#[test]
#[ignore = "requires axiom-smt/test-panic-injection; run explicitly in the injection build"]
fn native_certify_fault_subprocess_matrix_vetoes_and_recovers() {
    for site in [
        "producer",
        "unfinished-root",
        "missing-transient",
        "final-conflict",
        "euf",
        "symmetry",
        "assumptions",
    ] {
        for mode in proof_modes() {
            let output = Command::new(std::env::current_exe().unwrap())
                .args(["--exact", "native_certify_fault_child", "--nocapture"])
                .env("AXIOM_SMT_NATIVE_CERTIFICATE_CHILD", site)
                .env(
                    "AXIOM_SMT_TEST_CERTIFICATE",
                    if site == "assumptions" {
                        "producer"
                    } else {
                        site
                    },
                )
                .env(
                    "AXIOM_SMT_NATIVE_CERTIFICATE_ORIGINAL",
                    if mode == ProofMode::Enabled { "1" } else { "0" },
                )
                .output()
                .unwrap();
            assert!(output.status.success(), "{site} {mode:?}: {output:?}");
            assert!(
                String::from_utf8_lossy(&output.stdout).contains("NATIVE_CERTIFICATE_CHILD_OK"),
                "{output:?}"
            );
        }
    }
}

#[cfg(feature = "certify")]
#[test]
fn native_certify_fault_child() {
    use axiom_smt::session::UnknownReason;

    let Ok(site) = std::env::var("AXIOM_SMT_NATIVE_CERTIFICATE_CHILD") else {
        return;
    };
    let original = std::env::var("AXIOM_SMT_NATIVE_CERTIFICATE_ORIGINAL").unwrap() == "1";
    let mut session = session(if original {
        ProofMode::Enabled
    } else {
        ProofMode::Disabled
    });
    let symbol = session.declare("stale", &[], session.bool_sort()).unwrap();
    let term = session.apply(symbol, &[]).unwrap();
    assert_eq!(
        session.check(&[], CheckLimits::default()),
        Ok(CheckStatus::Sat)
    );
    let model = session.current_model_handle().unwrap();
    assert!(session.get_value(model, term).is_ok());
    session.push(1).unwrap();
    let script = match site.as_str() {
        "missing-transient" | "euf" => "(declare-sort U 0)(declare-fun f (Bool) U)(declare-const p Bool)(assert (distinct (f true) (f false) (f p)))",
        "symmetry" => cases::SYMMETRY_UNSAT.split("(check-sat-assuming").next().unwrap(),
        "assumptions" => "",
        _ => "(assert false)",
    };
    load(&mut session, script);
    let assumptions = if site == "assumptions" {
        let negated = session
            .construct(axiom_smt::term::Operator::Not, &[term])
            .unwrap();
        session.assert(negated, None).unwrap();
        vec![term]
    } else {
        Vec::new()
    };
    let expected = if original {
        CheckStatus::Unsat
    } else {
        CheckStatus::Unknown(UnknownReason::CertificateRejected)
    };
    assert_eq!(
        session.check(&assumptions, CheckLimits::default()),
        Ok(expected),
        "{site}"
    );
    assert_eq!(session.check_status(), Some(expected));
    assert!(session.current_model_handle().is_none());
    assert!(session.get_value(model, term).is_err());
    assert!(session.serialize_model(model).is_err());
    #[cfg(feature = "proofs")]
    if !original {
        let mut proof = Vec::new();
        assert!(session.write_current_unsat_proof(&mut proof).is_err());
        assert!(proof.is_empty());
    }
    assert!(!session.is_unusable());
    assert_eq!(
        session.check(&assumptions, CheckLimits::default()),
        Ok(CheckStatus::Unsat)
    );
    session.pop(1).unwrap();
    assert_eq!(
        session.check(&[], CheckLimits::default()),
        Ok(CheckStatus::Sat)
    );
    session.reset_assertions().unwrap();
    assert_eq!(
        session.check(&[], CheckLimits::default()),
        Ok(CheckStatus::Sat)
    );
    session.reset().unwrap();
    assert_eq!(
        session.check(&[], CheckLimits::default()),
        Ok(CheckStatus::Sat)
    );
    println!("NATIVE_CERTIFICATE_CHILD_OK");
}
