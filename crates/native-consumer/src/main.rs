use std::env;
use std::fs;
use std::io::{self, Write};
use std::process::ExitCode;
use std::time::Instant;

use axiom_native_consumer::replay::{run_with_options as replay, Mode, ReplayOptions};
use axiom_native_consumer::trace::Trace;
use axiom_smt::query::{ProofMode, SessionConfig};
use axiom_smt::session::CheckError;

fn error_row(ordinal: usize, error: &CheckError) -> String {
    let (kind, phase) = match error {
        CheckError::Internal(phase) => ("Internal", format!("{phase:?}")),
        CheckError::Unusable(phase) => ("Unusable", format!("{phase:?}")),
        CheckError::Input(_) => ("Input", "-".into()),
        CheckError::OriginalProofUnavailable => ("OriginalProofUnavailable", "-".into()),
    };
    format!("error\t{ordinal}\t{kind}\t{phase}\n")
}

fn replay_command(args: &[String]) -> Result<bool, String> {
    if args.len() < 5 {
        return Err("usage: axiom-native-consumer replay INPUT TRACE prepare|solve disabled|enabled [TERM_IDS] [--continue-after-error] [--competition-checks]".into());
    }
    let started = Instant::now();
    let input = fs::read(&args[1]).map_err(|error| format!("input: {error}"))?;
    let trace_text = fs::read_to_string(&args[2]).map_err(|error| format!("trace: {error}"))?;
    let trace = Trace::parse(&trace_text, input.len())?;
    let setup_ns = started.elapsed().as_nanos();
    let mode = match args[3].as_str() {
        "prepare" => Mode::Prepare,
        "solve" => Mode::Solve,
        _ => return Err("invalid replay mode".into()),
    };
    let proof_mode = match args[4].as_str() {
        "disabled" => ProofMode::Disabled,
        "enabled" => ProofMode::Enabled,
        _ => return Err("invalid proof mode".into()),
    };
    let mut options = ReplayOptions::default();
    let mut term_ids = None;
    for argument in &args[5..] {
        match argument.as_str() {
            "--continue-after-error" if !options.continue_after_error => {
                options.continue_after_error = true;
            }
            "--competition-checks" if !options.competition_checks => {
                options.competition_checks = true;
            }
            _ if !argument.starts_with("--") && term_ids.is_none() => term_ids = Some(argument),
            _ => return Err(format!("invalid replay argument: {argument}")),
        }
    }
    let requested = if let Some(ids) = term_ids {
        ids.split(',')
            .map(|id| {
                id.parse::<usize>()
                    .map_err(|_| "invalid requested term ID".to_owned())
            })
            .collect::<Result<Vec<_>, _>>()?
    } else {
        Vec::new()
    };
    let (checks, costs) = replay(
        &trace,
        input.len(),
        SessionConfig {
            proof_mode,
            ..SessionConfig::default()
        },
        mode,
        &requested,
        options,
    )?;
    let output_started = Instant::now();
    let mut output = String::from("axiom-smt-native-replay\t1\n");
    let mut had_error = false;
    for check in &checks {
        if let Some(error) = &check.error {
            output.push_str(&error_row(check.ordinal, error));
            had_error = true;
            continue;
        }
        if let Some(reason) = &check.stop_reason {
            output.push_str(&format!(
                "stopped\t{}\t{}\t{}\n",
                check.ordinal, check.generation, reason
            ));
            if let Some(status) = check.status {
                output.push_str(&format!("status\t{}\t{:?}\n", check.ordinal, status));
            }
            continue;
        }
        let sorts = check
            .live_sorts
            .iter()
            .map(usize::to_string)
            .collect::<Vec<_>>()
            .join(",");
        let declarations = check
            .live_declarations
            .iter()
            .map(usize::to_string)
            .collect::<Vec<_>>()
            .join(",");
        let assertions = check
            .assertions
            .iter()
            .map(|(id, root, name)| {
                format!(
                    "{id}:{root}:{}",
                    name.as_ref()
                        .map_or("-".into(), |name| axiom_native_consumer::trace::hex(
                            name.as_bytes()
                        ))
                )
            })
            .collect::<Vec<_>>()
            .join(",");
        let assumptions = check
            .assumptions
            .iter()
            .map(|(root, atom, negated)| format!("{root}:{atom}:{}", usize::from(*negated)))
            .collect::<Vec<_>>()
            .join(",");
        let timeout = check
            .timeout_ms
            .map_or("-".into(), |value| value.to_string());
        let epoch = check.mutation_epoch.ok_or("captured query epoch missing")?;
        output.push_str(&format!(
            "prepared\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{:?}\n",
            check.ordinal,
            check.generation,
            epoch,
            sorts,
            declarations,
            assertions,
            assumptions,
            timeout,
            check.proof_mode
        ));
        if let Some(status) = check.status {
            output.push_str(&format!("status\t{}\t{:?}\n", check.ordinal, status));
        }
        for (id, value) in &check.values {
            output.push_str(&format!(
                "value\t{}\t{}\t{}\n",
                check.ordinal,
                id,
                axiom_native_consumer::trace::hex(value.as_bytes())
            ));
        }
    }
    output.push_str(&format!("end\t{}\n", checks.len()));
    let mut stdout = io::stdout().lock();
    stdout
        .write_all(output.as_bytes())
        .map_err(|error| format!("replay output: {error}"))?;
    stdout
        .flush()
        .map_err(|error| format!("replay output: {error}"))?;
    let output_ns = output_started.elapsed().as_nanos();
    eprintln!(
        "phase\t{}\t{}\t{}\t{output_ns}",
        setup_ns + costs.setup_ns,
        costs.construction_ns,
        costs.check_artifacts_ns
    );
    Ok(had_error)
}

fn compile_or_validate(args: &[String]) -> Result<(), String> {
    if args.len() != 3 || !matches!(args[0].as_str(), "compile" | "validate") {
        return Err(
            "usage: axiom-native-consumer compile INPUT CAPTURE | validate INPUT TRACE".into(),
        );
    }
    let input = fs::read(&args[1]).map_err(|error| format!("input: {error}"))?;
    let source_len = input.len();
    let other = fs::read_to_string(&args[2]).map_err(|error| format!("record: {error}"))?;
    if args[0] == "compile" {
        let trace = axiom_native_consumer::compiler::compile(input, &other)?;
        let rendered = trace.render();
        Trace::parse(&rendered, source_len)?;
        print!("{rendered}");
    } else {
        let trace = Trace::parse(&other, source_len)?;
        println!("valid\t{}\t{}", trace.operations.len(), trace.checks);
    }
    Ok(())
}

fn run() -> Result<bool, String> {
    let args = env::args().skip(1).collect::<Vec<_>>();
    match args.first().map(String::as_str) {
        Some("replay") => replay_command(&args),
        Some("compile" | "validate") => compile_or_validate(&args).map(|()| false),
        _ => Err("usage: axiom-native-consumer compile|validate|replay ...".into()),
    }
}

fn main() -> ExitCode {
    match run() {
        Ok(false) => ExitCode::SUCCESS,
        Ok(true) => ExitCode::FAILURE,
        Err(error) => {
            eprintln!("axiom-native-consumer: {error}");
            ExitCode::FAILURE
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use axiom_smt::session::{CheckPhase, SessionError};

    #[test]
    fn error_rows_preserve_kind_and_phase() {
        for (error, expected) in [
            (
                CheckError::Internal(CheckPhase::OriginalEvaluation),
                "error\t7\tInternal\tOriginalEvaluation\n",
            ),
            (
                CheckError::Unusable(CheckPhase::EncodingCheck),
                "error\t7\tUnusable\tEncodingCheck\n",
            ),
            (
                CheckError::Input(SessionError::ForeignQuery),
                "error\t7\tInput\t-\n",
            ),
            (
                CheckError::OriginalProofUnavailable,
                "error\t7\tOriginalProofUnavailable\t-\n",
            ),
        ] {
            assert_eq!(error_row(7, &error), expected);
        }
    }
}
