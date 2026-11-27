#[path = "support/proof_depth.rs"]
#[allow(
    dead_code,
    reason = "Shared depth fixtures also expose CLI transcript helpers."
)]
mod deep_pipeline;

use axiom_smt::command::{execute_node, CommandOutcomeKind, CommandRequest, SourceRecords};
#[cfg(feature = "proofs")]
use axiom_smt::query::ProofMode;
use axiom_smt::query::{CheckLimits, SessionConfig};
use axiom_smt::reader::{FormReader, ReadOutcome};
use axiom_smt::session::{CheckStatus, Session};
use std::time::{Duration, Instant};

fn run(script: &str, config: SessionConfig, competition: bool, status: CheckStatus) {
    let mut session = Session::try_with_config(config).unwrap();
    let mut reader = FormReader::new("deep.smt2");
    reader.feed(script.as_bytes()).unwrap();
    reader.finish();
    let mut parse = Duration::ZERO;
    let mut elaborate = Duration::ZERO;
    let mut solve = Duration::ZERO;
    let mut artifacts = Duration::ZERO;
    let mut model = None;
    let mut values = Vec::new();
    loop {
        let start = Instant::now();
        let next = reader.next_form().unwrap();
        parse += start.elapsed();
        let ReadOutcome::Item(form) = next else {
            assert!(matches!(next, ReadOutcome::Eof));
            break;
        };
        let start = Instant::now();
        let command = execute_node(
            &mut session,
            form,
            CheckLimits::default(),
            config,
            SourceRecords::Retained,
        )
        .unwrap();
        elaborate += start.elapsed();
        let start = Instant::now();
        match command {
            CommandOutcomeKind::Request(CommandRequest::Check(prepared)) => {
                let actual = if competition {
                    let (result, recover) = session.check_prepared_competition(prepared);
                    assert!(!recover);
                    result.unwrap()
                } else {
                    session.check_prepared(prepared).unwrap()
                };
                solve += start.elapsed();
                assert_eq!(actual, status);
            }
            CommandOutcomeKind::Request(CommandRequest::GetModel) => {
                model = Some(
                    session
                        .serialize_model(session.current_model_handle().unwrap())
                        .unwrap(),
                );
                artifacts += start.elapsed();
            }
            CommandOutcomeKind::Request(CommandRequest::GetValue(terms)) => {
                let handle = session.current_model_handle().unwrap();
                assert_eq!(terms.len(), 2);
                for term in terms {
                    let value = session.get_value(handle, term.term).unwrap();
                    values.push(session.serialize_value(handle, value).unwrap());
                }
                artifacts += start.elapsed();
            }
            CommandOutcomeKind::Applied(_)
            | CommandOutcomeKind::Request(CommandRequest::SetLogic(_))
            | CommandOutcomeKind::Request(CommandRequest::SetOption(_)) => {}
            other => panic!("unexpected request: {other:?}"),
        }
    }
    assert_eq!(session.check_status(), Some(status));
    if status == CheckStatus::Sat {
        assert_eq!(
            model
                .unwrap()
                .matches("(define-fun |p| () Bool true)")
                .count(),
            1
        );
        assert_eq!(values, ["true", "true"]);
    } else {
        assert!(model.is_none());
        assert!(values.is_empty());
        #[cfg(feature = "proofs")]
        if config.proof_mode == ProofMode::Enabled {
            let start = Instant::now();
            let mut proof = Vec::new();
            session.write_current_unsat_proof(&mut proof).unwrap();
            let proof = std::str::from_utf8(&proof).unwrap();
            assert!(proof.contains("(assume "));
            assert!(proof
                .lines()
                .last()
                .unwrap()
                .contains("(cl) :rule resolution"));
            artifacts += start.elapsed();
        }
    }
    let start = Instant::now();
    drop(session);
    eprintln!("depth={} config={config:?} competition={competition} status={status:?} parse={parse:?} elaborate={elaborate:?} solve={solve:?} artifacts={artifacts:?} teardown={:?}", deep_pipeline::DEPTH, start.elapsed());
}

#[test]
fn depth_50000_proof_pipeline_on_eight_mib_stack() {
    std::thread::Builder::new()
        .stack_size(deep_pipeline::TEST_STACK_BYTES)
        .spawn(|| {
            let configs = [
                SessionConfig::default(),
                #[cfg(feature = "proofs")]
                SessionConfig {
                    proof_mode: ProofMode::Enabled,
                    ..SessionConfig::default()
                },
            ];
            for config in configs {
                for competition in [false, true] {
                    run(
                        &deep_pipeline::sat_script(),
                        config,
                        competition,
                        CheckStatus::Sat,
                    );
                    run(
                        &deep_pipeline::unsat_script(),
                        config,
                        competition,
                        CheckStatus::Unsat,
                    );
                }
            }
        })
        .unwrap()
        .join()
        .unwrap();
}
