use std::fs::File;
use std::io::{Read, Write};
use std::rc::Rc;
use std::time::{Duration, Instant};

use super::super::file_driver::quote_json;
use super::super::model::RealSyntaxLogic;
use super::*;
use crate::query::CheckLimits;

fn logic() -> RealSyntaxLogic {
    match std::env::var("ARITHMETIC_LOGIC").unwrap().as_str() {
        "QF_LIA" => RealSyntaxLogic::QfLia,
        "QF_IDL" => RealSyntaxLogic::QfIdl,
        "QF_UFLIA" => RealSyntaxLogic::QfUflia,
        "QF_UFIDL" => RealSyntaxLogic::QfUfidl,
        _ => panic!("Integer logic"),
    }
}

fn name(outcome: &Outcome) -> &'static str {
    match outcome {
        Outcome::CheckedSat => "CheckedSat",
        Outcome::Unsat => "Unsat",
        Outcome::Refused(_) | Outcome::ReaderRefused { .. } => "refused",
        Outcome::Incomplete { .. } | Outcome::EvaluationIncomplete(_) => "incomplete",
        Outcome::Stopped(_) => "stopped",
        Outcome::Defect(_) => "defect",
    }
}

fn control() -> Rc<CheckControl> {
    let seconds = std::env::var("ARITHMETIC_SECONDS")
        .unwrap_or_else(|_| "10".into())
        .parse::<u64>()
        .unwrap();
    Rc::new(CheckControl::new(&CheckLimits {
        timeout: Some(Duration::from_secs(seconds)),
        ..CheckLimits::default()
    }))
}

#[test]
#[ignore = "whole-script evidence selected by environment"]
fn integer_script_evidence() {
    let input = std::env::var("ARITHMETIC_FILE").unwrap();
    let output = std::env::var("ARITHMETIC_ROW").unwrap();
    let control = control();
    let started = Instant::now();
    let default = std::env::var("ARITHMETIC_PIPELINE").is_ok_and(|value| value == "default");
    let execute: fn(&mut File, &str, RealSyntaxLogic, Rc<CheckControl>, Limits) -> pipe::ResultRow =
        if default { pipe::run_default } else { run };
    let row = execute(
        &mut File::open(&input).unwrap(),
        &input,
        logic(),
        control,
        Limits::corpus(),
    );
    let route = if default {
        "default-no-independent-certificate"
    } else {
        "checked-certificates"
    };
    let text = format!(
        "{{\"route\":{},\"file\":{},\"outcome\":{},\"detail\":{},\"raw_answer\":{},\"model_verdict\":{},\"declared_status\":{},\"assertions\":{},\"prepared_nodes\":{},\"original_nodes\":{},\"integer_variables\":{},\"boolean_variables\":{},\"elapsed_ms\":{}}}\n",
        quote_json(route), quote_json(&input), quote_json(name(&row.outcome)), quote_json(&format!("{:?}",row.outcome)),
        quote_json(row.raw_answer), quote_json(&row.model_verdict),
        row.declared_status.as_deref().map(quote_json).unwrap_or_else(|| "null".into()),
        row.assertions,row.prepared_nodes,row.original_nodes,row.integer_variables,
        row.boolean_variables,started.elapsed().as_millis(),
    );
    File::create(output)
        .unwrap()
        .write_all(text.as_bytes())
        .unwrap();
}

#[test]
#[ignore = "equivalence evidence selected by environment"]
fn integer_equivalence_evidence() {
    let input = std::env::var("ARITHMETIC_FILE").unwrap();
    let output = std::env::var("ARITHMETIC_ROW").unwrap();
    let prefix = std::env::var("ARITHMETIC_PREFIX").unwrap();
    let forms = std::env::var("ARITHMETIC_FORMS").unwrap();
    let destination = std::env::var("ARITHMETIC_EQUIVALENCE").unwrap();
    let prefix = std::fs::read_to_string(prefix).unwrap();
    let forms: Vec<String> = std::fs::read_to_string(forms)
        .unwrap()
        .lines()
        .map(str::to_owned)
        .collect();
    let control = control();
    let mut meter = Meter {
        control: &control,
        used: 0,
        bound: 20_000_000,
        bits: 1_048_576,
    };
    let prepared = pipe::prepare(
        &mut File::open(&input).unwrap(),
        &input,
        logic(),
        &mut meter,
    );
    let (outcome, detail) = match prepared {
        Ok(prepared) => match equivalence_script(&prefix, &forms, &prepared, &mut meter) {
            Ok(script) => {
                File::create(destination)
                    .unwrap()
                    .write_all(script.as_bytes())
                    .unwrap();
                ("prepared", "equivalence".into())
            }
            Err(failure) => ("defect", format!("{failure:?}")),
        },
        Err((outcome, _, _)) => (name(&outcome), format!("{outcome:?}")),
    };
    File::create(output)
        .unwrap()
        .write_all(
            format!(
                "{{\"file\":{},\"outcome\":{},\"detail\":{}}}\n",
                quote_json(&input),
                quote_json(outcome),
                quote_json(&detail)
            )
            .as_bytes(),
        )
        .unwrap();
}

#[test]
#[ignore = "reader evidence selected by a manifest"]
fn arithmetic_reader_batch_evidence() {
    let manifest = std::env::var("ARITHMETIC_FILES").unwrap();
    let output = std::env::var("ARITHMETIC_ROWS").unwrap();
    let logic = logic();
    let mut rows = File::create(output).unwrap();
    let mut paths = String::new();
    File::open(manifest)
        .unwrap()
        .read_to_string(&mut paths)
        .unwrap();
    for path in paths.lines() {
        let control = CheckControl::new(&CheckLimits::default());
        let stats = super::super::file_driver::read_file(path, logic, &control, usize::MAX);
        let (outcome, detail) = match stats.result {
            Ok(()) => ("read", "read".into()),
            Err(super::super::file_driver::FileFailure::Reader(error)) => {
                ("refused", format!("Reader::{error:?}"))
            }
            Err(super::super::file_driver::FileFailure::Preparation(outcome)) => match outcome {
                super::super::model::RealSyntaxOutcome::Error(error) => {
                    ("refused", format!("{error:?}"))
                }
                super::super::model::RealSyntaxOutcome::Stopped(reason) => {
                    ("stopped", format!("{reason:?}"))
                }
                super::super::model::RealSyntaxOutcome::Incomplete { bound } => {
                    ("stopped", format!("node-budget:{bound}"))
                }
                super::super::model::RealSyntaxOutcome::Prepared(_) => unreachable!(),
            },
            Err(super::super::file_driver::FileFailure::Consumer(impossible)) => {
                match impossible {}
            }
        };
        rows.write_all(
            format!(
                "{{\"file\":{},\"outcome\":{},\"detail\":{},\"assertions\":{},\"nodes\":{}}}\n",
                quote_json(path),
                quote_json(outcome),
                quote_json(&detail),
                stats.assertions,
                stats.nodes
            )
            .as_bytes(),
        )
        .unwrap();
        rows.flush().unwrap();
    }
}
