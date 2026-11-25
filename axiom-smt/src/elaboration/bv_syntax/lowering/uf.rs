//! Private function/bit-vector probe. The public command route stays dormant.
use std::collections::HashSet;
use std::io::{Read, Write};
use std::time::{Duration, Instant};

use super::*;
use crate::engine::ir::IrKind;
use crate::engine::uf_bv::{self, Limits, Outcome, Stats};
use crate::query::CheckLimits;
use crate::reader::{FormReader, ReadOutcome};

#[derive(Debug)]
pub(super) enum Failure {
    Reader(String),
    Preparation(super::super::Failure),
    Lowering(super::Failure),
    Reduction(uf_bv::Error),
    Stopped(StopReason),
}

impl std::fmt::Display for Failure {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Reader(value) => write!(formatter, "Reader({value})"),
            Self::Preparation(value) => write!(formatter, "Preparation({value:?})"),
            Self::Lowering(value) => write!(formatter, "Lowering({value:?})"),
            Self::Reduction(value) => write!(formatter, "Reduction({value})"),
            Self::Stopped(value) => write!(formatter, "Stopped({value:?})"),
        }
    }
}

impl From<super::super::Failure> for Failure {
    fn from(value: super::super::Failure) -> Self {
        match value {
            super::super::Failure::Stopped(reason) => Self::Stopped(reason),
            other => Self::Preparation(other),
        }
    }
}

impl From<super::Failure> for Failure {
    fn from(value: super::Failure) -> Self {
        match value {
            super::Failure::Stopped(reason) => Self::Stopped(reason),
            other => Self::Lowering(other),
        }
    }
}

impl From<uf_bv::Error> for Failure {
    fn from(value: uf_bv::Error) -> Self {
        match value {
            uf_bv::Error::Stopped(reason) => Self::Stopped(reason),
            other => Self::Reduction(other),
        }
    }
}

#[derive(Debug)]
pub(super) struct Report {
    pub(super) state: &'static str,
    pub(super) model: String,
    pub(super) stats: Stats,
}

fn read(
    text: &str,
    control: &CheckControl,
    budget: usize,
) -> Result<(Environment, Vec<Prepared>), Failure> {
    let mut reader = FormReader::new("input.smt2");
    reader
        .feed(text.as_bytes())
        .map_err(|error| Failure::Reader(format!("{error:?}")))?;
    reader.finish();
    let mut environment = Environment::default();
    let mut census = super::super::driver::Census::default();
    let mut graphs = Vec::new();
    let mut checked = false;
    loop {
        control.poll().map_err(Failure::Stopped)?;
        match reader
            .next_form()
            .map_err(|error| Failure::Reader(format!("{error:?}")))?
        {
            ReadOutcome::Item(form) => {
                let name = match form.kind() {
                    crate::reader::NodeKind::List(items) => items
                        .first()
                        .map(|head| match head.kind() {
                            crate::reader::NodeKind::Atom(token) => token.text(),
                            _ => "",
                        })
                        .unwrap_or(""),
                    _ => "",
                };
                if name == "check-sat" {
                    if checked {
                        return Err(Failure::Reader(
                            "IncrementalCommands: multiple check-sat".into(),
                        ));
                    }
                    checked = true;
                } else if checked
                    && matches!(
                        name,
                        "assert" | "declare-fun" | "declare-const" | "define-fun" | "set-logic"
                    )
                {
                    return Err(Failure::Reader(
                        "IncrementalCommands: command after check-sat".into(),
                    ));
                }
                if let Some(graph) = super::super::driver::command_ufbv(
                    form,
                    &mut environment,
                    &mut census,
                    control,
                    budget,
                )
                .map_err(Failure::from)?
                {
                    graphs.push(graph);
                }
            }
            ReadOutcome::Eof if checked => return Ok((environment, graphs)),
            ReadOutcome::Eof => return Err(Failure::Reader("MissingCheckSat".into())),
            ReadOutcome::NeedMore => return Err(Failure::Reader("unfinished input".into())),
        }
    }
}

fn controlled(
    text: &str,
    seed_pairs: u64,
    control: &CheckControl,
    stats: &mut Stats,
) -> Result<(&'static str, String), Failure> {
    let limits = Limits {
        seed_pairs,
        ..Limits::default()
    };
    controlled_with_limits(text, control, &limits, stats)
}

fn controlled_with_limits(
    text: &str,
    control: &CheckControl,
    limits: &Limits,
    stats: &mut Stats,
) -> Result<(&'static str, String), Failure> {
    let (environment, graphs) = read(text, control, limits.nodes)?;
    let mut context = Context::new();
    let mut arena =
        IrArena::try_new(context.bool_sort()).map_err(|error| Failure::Lowering(error.into()))?;
    let lowered = lower(
        &graphs,
        &environment,
        &mut context,
        &mut arena,
        control,
        limits.nodes,
    )
    .map_err(Failure::from)?;
    let functions: Vec<_> = lowered
        .functions
        .iter()
        .map(|function| function.declaration)
        .collect();
    let mut declarations = Vec::new();
    let mut seen = HashSet::new();
    for variable in &lowered.variables {
        let node = arena
            .view(variable.node)
            .map_err(|error| Failure::Lowering(error.into()))?;
        if let IrKind::Ground(Ground::Apply(declaration)) = node.kind {
            if seen.insert(declaration) {
                declarations.push(declaration);
            }
        } else {
            return Err(Failure::Reader("invalid original variable".into()));
        }
    }
    for &declaration in &functions {
        if seen.insert(declaration) {
            declarations.push(declaration);
        }
    }
    match uf_bv::solve(
        &mut context,
        &mut arena,
        &uf_bv::Original {
            roots: &lowered.roots,
            functions: &functions,
            declarations: &declarations,
        },
        control,
        limits,
        stats,
    )
    .map_err(Failure::from)?
    {
        Outcome::Unsat => Ok(("unsat", String::new())),
        Outcome::Sat { source, model } => {
            let text =
                uf_bv::serialize_model(&context, &arena, &source, &model, &declarations, control)
                    .map_err(Failure::from)?;
            Ok(("sat", text))
        }
    }
}

pub(super) fn run(text: &str, seed_pairs: u64) -> Result<Report, Failure> {
    let control = CheckControl::new(&CheckLimits {
        timeout: Some(Duration::from_secs(30)),
        ..CheckLimits::default()
    });
    let mut stats = Stats::default();
    let (state, model) = controlled(text, seed_pairs, &control, &mut stats)?;
    Ok(Report {
        state,
        model,
        stats,
    })
}

#[test]
#[ignore = "Explicit absolute paths and a per-file bound are required."]
fn whole_files() {
    let list = std::path::PathBuf::from(std::env::var("UF_BV_PATHS").expect("UF_BV_PATHS"));
    let output = std::path::PathBuf::from(std::env::var("UF_BV_OUTPUT").expect("UF_BV_OUTPUT"));
    let models = std::path::PathBuf::from(std::env::var("UF_BV_MODELS").expect("UF_BV_MODELS"));
    assert!(list.is_absolute() && output.is_absolute() && models.is_absolute());
    let seconds: u64 = std::env::var("UF_BV_SECONDS")
        .unwrap_or_else(|_| "5".into())
        .parse()
        .unwrap();
    let seed: u64 = std::env::var("UF_BV_SEED_PAIRS")
        .unwrap_or_else(|_| "4096".into())
        .parse()
        .unwrap();
    std::fs::create_dir_all(&models).unwrap();
    let mut ledger = std::io::BufWriter::new(std::fs::File::create(output).unwrap());
    for (index, path) in std::fs::read_to_string(list).unwrap().lines().enumerate() {
        let path = std::path::Path::new(path);
        assert!(path.is_absolute());
        let mut text = String::new();
        std::fs::File::open(path)
            .unwrap()
            .read_to_string(&mut text)
            .unwrap();
        let control = CheckControl::new(&CheckLimits {
            timeout: Some(Duration::from_secs(seconds)),
            ..CheckLimits::default()
        });
        let started = Instant::now();
        let mut stats = Stats::default();
        let result = controlled(&text, seed, &control, &mut stats);
        let (state, model_path, reason) = match result {
            Ok((state, model)) if state == "sat" => {
                let target = models.join(format!("{index:06}.smt2"));
                std::fs::write(&target, model).unwrap();
                (state, target.display().to_string(), String::new())
            }
            Ok((state, _)) => (state, String::new(), String::new()),
            Err(error) => ("not-decided", String::new(), format!("{error}")),
        };
        writeln!(
            ledger,
            "{}\t{}\t{}\t{}\t{}\t{}\t{}",
            path.display(),
            state,
            model_path,
            stats.json(),
            reason.replace(['\t', '\n'], " "),
            seconds,
            started.elapsed().as_nanos()
        )
        .unwrap();
        ledger.flush().unwrap();
    }
}

#[test]
fn unused_scalar_and_nested_function_values_receive_typed_completion() {
    for body in [
        "(declare-const x (_ BitVec 3))(declare-fun f ((_ BitVec 3)) (_ BitVec 3))(assert (= (f x) #b001))",
        "(declare-const x (_ BitVec 3))(declare-fun g ((_ BitVec 3)) (_ BitVec 3))(declare-fun f ((_ BitVec 3)) Bool)(assert (f (g x)))",
        "(declare-const p Bool)(declare-fun f (Bool) Bool)(assert (f p))",
    ] {
        let text = format!("(set-logic QF_UFBV){body}(check-sat)");
        let answer = run(&text, 0).unwrap();
        assert_eq!(answer.state, "sat");
        assert!(answer.model.contains("define-fun"));
    }
}

#[test]
fn refuses_incremental_query_boundaries() {
    for text in [
        "(set-logic QF_UFBV)(check-sat)(check-sat)",
        "(set-logic QF_UFBV)(check-sat)(assert false)",
        "(set-logic QF_UFBV)(check-sat)(declare-const x Bool)",
    ] {
        let error = run(text, 0).unwrap_err();
        assert!(error.to_string().contains("IncrementalCommands"), "{error}");
    }
    assert!(run("(set-logic QF_UFBV)(assert true)", 0)
        .unwrap_err()
        .to_string()
        .contains("MissingCheckSat"));
}

#[test]
fn forecast_threshold_selects_bounded_seed_or_lazy_refinement() {
    use std::fmt::Write as _;
    for (applications, pairs, mode) in [(91, 4095, "eager-seed"), (92, 4186, "lazy")] {
        let mut text = String::from("(set-logic QF_UFBV)(declare-fun f ((_ BitVec 1)) Bool)");
        for index in 0..applications {
            write!(
                text,
                "(declare-const x{index} (_ BitVec 1))(assert (= x{index} #b0))"
            )
            .unwrap();
            if index + 1 == applications {
                write!(text, "(assert (f x{index}))").unwrap();
            } else {
                write!(text, "(assert (not (f x{index})))").unwrap();
            }
        }
        text.push_str("(check-sat)");
        if mode == "lazy" {
            let result = run(&text, 4096).unwrap();
            assert_eq!(result.state, "unsat");
            assert_eq!(result.stats.pairs, pairs);
            assert_eq!(result.stats.mode, mode);
            assert_eq!(result.stats.rounds, 2);
            assert_eq!(result.stats.lemmas, 1);
        } else {
            let control = CheckControl::new(&CheckLimits::default());
            let mut limits = Limits::default();
            limits.aig.max_vars = 0;
            let mut stats = Stats::default();
            let error = controlled_with_limits(&text, &control, &limits, &mut stats).unwrap_err();
            assert!(error.to_string().contains("Exhausted"), "{error}");
            assert_eq!(stats.pairs, pairs);
            assert_eq!(stats.mode, mode);
            assert_eq!(stats.lemmas, 4095);
        }
    }
}

#[test]
fn nondefault_function_rows_survive_original_query_validation() {
    let result = run("(set-logic QF_UFBV)(declare-fun f ((_ BitVec 1)) (_ BitVec 2))(assert (= (f #b0) #b11))(check-sat)", 0).unwrap();
    assert_eq!(result.state, "sat");
    assert!(result.model.contains("(ite "));
    assert!(result.model.contains("(_ bv3 2)"));
}

#[test]
fn fresh_symbol_maps_produce_equal_model_text_in_source_occurrence_order() {
    let script = "(set-logic QF_UFBV)(declare-const z (_ BitVec 2))(declare-const a (_ BitVec 2))(declare-const unused Bool)(declare-fun f ((_ BitVec 2)) (_ BitVec 2))(assert (= (f z) #b01))(assert (= a #b10))(check-sat)";
    let first = run(script, 4096).unwrap();
    assert_eq!(first.state, "sat");
    assert!(first.model.find("|z|").unwrap() < first.model.find("|a|").unwrap());
    for _ in 0..32 {
        let next = run(script, 4096).unwrap();
        assert_eq!(next.state, first.state);
        assert_eq!(next.model, first.model);
    }
}

const STOP_SCRIPT: &str = "(set-logic QF_UFBV)(assert true)(check-sat)";

fn prefix_polls(stage: usize) -> usize {
    let (control, calls) = uf_bv::poll_tests::clock(usize::MAX);
    let (environment, graphs) = read(STOP_SCRIPT, &control, Limits::default().nodes).unwrap();
    if stage == 0 {
        return calls.get();
    }
    let mut context = Context::new();
    let mut arena = IrArena::try_new(context.bool_sort()).unwrap();
    let lowered = lower(
        &graphs,
        &environment,
        &mut context,
        &mut arena,
        &control,
        Limits::default().nodes,
    )
    .unwrap();
    if stage == 1 {
        return calls.get();
    }
    uf_bv::solve(
        &mut context,
        &mut arena,
        &uf_bv::Original {
            roots: &lowered.roots,
            functions: &[],
            declarations: &[],
        },
        &control,
        &Limits::default(),
        &mut Stats::default(),
    )
    .unwrap();
    calls.get()
}

fn assert_pipe_stop(stop_at: usize) {
    let (control, calls) = uf_bv::poll_tests::clock(stop_at);
    let result = controlled(STOP_SCRIPT, 4096, &control, &mut Stats::default());
    assert!(
        matches!(result, Err(Failure::Stopped(StopReason::TimedOut))),
        "{result:?}"
    );
    assert_eq!(calls.get(), stop_at);
}

#[test]
fn reader_stop_at_pipe_is_one_outcome() {
    assert_pipe_stop(1);
}

#[test]
fn preparation_stop_at_pipe_is_one_outcome() {
    assert_pipe_stop(2);
}

#[test]
fn lowering_stop_at_pipe_is_one_outcome() {
    assert_pipe_stop(prefix_polls(0) + 1);
}

#[test]
fn reduction_stop_at_pipe_is_one_outcome() {
    assert_pipe_stop(prefix_polls(1) + 1);
}

#[test]
fn serialization_stop_at_pipe_is_one_outcome() {
    assert_pipe_stop(prefix_polls(2) + 1);
}

#[test]
fn pipe_normalization_preserves_nonstop_refusals_and_stop_reasons() {
    assert!(matches!(
        Failure::from(super::super::Failure::Incomplete { bound: 7 }),
        Failure::Preparation(super::super::Failure::Incomplete { bound: 7 })
    ));
    assert!(matches!(
        Failure::from(super::Failure::Incomplete { bound: 7 }),
        Failure::Lowering(super::Failure::Incomplete { bound: 7 })
    ));
    assert!(matches!(
        Failure::from(uf_bv::Error::Incomplete(uf_bv::Bound::Nodes(7))),
        Failure::Reduction(uf_bv::Error::Incomplete(uf_bv::Bound::Nodes(7)))
    ));
    for reason in [
        StopReason::Cancelled,
        StopReason::TimedOut,
        StopReason::ResourceExhausted(crate::check_control::ResourceKind::Steps),
    ] {
        for error in [
            Failure::from(super::super::Failure::Stopped(reason)),
            Failure::from(super::Failure::Stopped(reason)),
            Failure::from(uf_bv::Error::Stopped(reason)),
        ] {
            assert!(matches!(error, Failure::Stopped(actual) if actual == reason));
        }
    }
}

#[test]
fn unused_symbols_tie_break_lexically_after_source_occurrences() {
    let script = "(set-logic QF_UFBV)(declare-const z Bool)(declare-const b Bool)(declare-const a Bool)(declare-const used Bool)(assert used)(check-sat)";
    for _ in 0..32 {
        let result = run(script, 4096).unwrap();
        let order: Vec<_> = ["|used|", "|a|", "|b|", "|z|"]
            .map(|name| result.model.find(name).unwrap())
            .into_iter()
            .collect();
        assert!(order.windows(2).all(|pair| pair[0] < pair[1]));
    }
}

#[test]
fn symbol_ordering_polls_during_collection() {
    let mut environment = Environment::default();
    for index in 0..=super::super::POLL_INTERVAL {
        environment
            .symbols
            .insert(format!("x{index}"), Symbol::Constant(Sort::Bool));
    }
    let mut context = Context::new();
    let mut arena = IrArena::try_new(context.bool_sort()).unwrap();
    let (control, calls) = uf_bv::poll_tests::clock(usize::MAX);
    let lowered = lower(
        &[],
        &environment,
        &mut context,
        &mut arena,
        &control,
        usize::MAX,
    )
    .unwrap();
    assert_eq!(lowered.variables.len(), super::super::POLL_INTERVAL + 1);
    assert_eq!(calls.get(), 5);
    let mut context = Context::new();
    let mut arena = IrArena::try_new(context.bool_sort()).unwrap();
    let (control, calls) = uf_bv::poll_tests::clock(3);
    assert!(matches!(
        lower(
            &[],
            &environment,
            &mut context,
            &mut arena,
            &control,
            usize::MAX
        ),
        Err(super::Failure::Stopped(StopReason::TimedOut))
    ));
    assert_eq!(calls.get(), 3);
    assert_eq!(arena.len(), 0);
}
