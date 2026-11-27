use super::*;
use crate::certify::{bv_rewrite, bv_roots};
use crate::engine::bv_compose::{census, check_compiled, compile_bv_with_limits};
use crate::engine::bv_preprocess::{checked_rewrites, checked_roots::View, CheckedPasses};
use std::fmt::Debug;
use std::time::Instant;

fn cpu_ticks() -> u64 {
    let stat = std::fs::read_to_string("/proc/thread-self/stat").expect("thread CPU accounting");
    let fields: Vec<_> = stat
        .rsplit_once(')')
        .expect("stat command")
        .1
        .split_whitespace()
        .collect();
    // proc_pid_stat(5): utime and stime are fields 14 and 15; this slice starts at field 3.
    fields[11].parse::<u64>().unwrap() + fields[12].parse::<u64>().unwrap()
}

fn measured<T, E: Debug>(
    events: &mut Vec<String>,
    name: &str,
    action: impl FnOnce() -> Result<T, E>,
) -> Result<T, E> {
    let before_cpu = cpu_ticks();
    let started = Instant::now();
    let result = action();
    let wall_ns = started.elapsed().as_nanos();
    let cpu_ticks = cpu_ticks().saturating_sub(before_cpu);
    let status = match &result {
        Ok(_) => "ok".into(),
        Err(error) => format!("{error:?}"),
    };
    events.push(format!("{{\"stage\":{name:?},\"wall_ns\":{wall_ns},\"cpu_ticks\":{cpu_ticks},\"result\":{status:?}}}"));
    result
}

fn shape(problem: &BvProblem) -> String {
    format!(
        "{{\"nodes\":{},\"roots\":{},\"atoms\":{},\"argument_edges\":{}}}",
        problem.nodes().len(),
        problem.roots().len(),
        problem.atoms().len(),
        problem
            .nodes()
            .iter()
            .map(|node| node.arguments.len())
            .sum::<usize>(),
    )
}

pub(crate) fn run(
    original: &BvProblem,
    passes: CheckedPasses,
    budget: &AigBudget,
    limits: &ComposeLimits,
    control: &CheckControl,
) -> String {
    let mut events = Vec::new();
    let mut facts = vec![format!("\"original\":{}", shape(original))];
    census::start();
    let result = (|| -> Result<String, ComposeError> {
        let outcome = measured(&mut events, "root_producer", || {
            crate::engine::bv_preprocess::preprocess_roots(original, control, limits.max_nodes)
        })?;
        let outcome = if passes.substitution || passes.embedded {
            measured(&mut events, "rewrite_producer", || {
                checked_rewrites::preprocess(outcome, control, passes)
            })?
        } else {
            outcome
        };
        let PreprocessOutcome::Transformed(target, record) = outcome else {
            return Ok("preprocessor-unsat".into());
        };
        facts.push(format!("\"target\":{}", shape(&target)));
        let flattened = record
            .rewrites
            .as_ref()
            .map_or(&target, |payload| &payload.flattened);
        facts.push(format!("\"flattened\":{}", shape(flattened)));
        if let Some(payload) = &record.rewrites {
            facts.push(format!("\"substituted\":{}", shape(&payload.substituted)));
            facts.push(format!("\"augmented\":{}", shape(&payload.augmented)));
            facts.push(format!("\"substitution_instances\":{},\"embedded_instances\":{},\"substitution_guard_root_pairs\":{},\"embedded_guard_root_pairs\":{}",
                payload.substitution.len(), payload.embedded.len(),
                payload.substitution.iter().map(|instance| instance.guard.roots.len()).sum::<usize>(),
                payload.embedded.iter().map(|instance| instance.guard.roots.len()).sum::<usize>()));
        }
        let accepted = measured(&mut events, "root_check", || {
            bv_roots::check(
                View(original),
                View(flattened),
                &record.roots,
                control,
                limits.max_nodes,
            )
        })
        .map_err(|error| crate::engine::bv_preprocess::root_error(error, control))?;
        measured(&mut events, "root_binding", || {
            accepted.bind(View(original), View(flattened), control, limits.max_nodes)
        })
        .map_err(|error| crate::engine::bv_preprocess::root_error(error, control))?;
        if let Some(payload) = &record.rewrites {
            measured(&mut events, "substitution_check", || {
                bv_rewrite::check(
                    View(&payload.flattened),
                    View(&payload.substituted),
                    &payload.substitution,
                    &payload.substitution_image,
                    control,
                    limits.max_nodes,
                    bv_rewrite::Rule::Substitution,
                )
            })
            .map_err(|error| crate::engine::bv_preprocess::root_error(error, control))?;
            measured(&mut events, "augmentation_check", || {
                bv_rewrite::check_augmentation(
                    View(&payload.substituted),
                    View(&payload.augmented),
                    control,
                    limits.max_nodes,
                )
            })
            .map_err(|error| crate::engine::bv_preprocess::root_error(error, control))?;
            measured(&mut events, "embedded_check", || {
                bv_rewrite::check(
                    View(&payload.augmented),
                    View(&target),
                    &payload.embedded,
                    &payload.embedded_image,
                    control,
                    limits.max_nodes,
                    bv_rewrite::Rule::Embedded,
                )
            })
            .map_err(|error| crate::engine::bv_preprocess::root_error(error, control))?;
        }
        census::phase("compile_target");
        let compiled = measured(&mut events, "compile_target", || {
            compile_bv_with_limits(&target, budget, limits, control)
        })?;
        facts.push(format!("\"cnf\":{{\"variables\":{},\"clauses\":{},\"literals\":{},\"wires\":{},\"operations\":{}}}",
            compiled.payload.num_vars, compiled.payload.clauses.len(),
            compiled.payload.clauses.iter().map(<[_]>::len).sum::<usize>(),
            compiled.payload.wires.len(), compiled.operations.len()));
        let outcome = measured(&mut events, "verify_and_search", || {
            check_compiled(&compiled, control)
        })?;
        Ok(match outcome {
            BvOutcome::Satisfiable(_) => "sat".into(),
            BvOutcome::Unsatisfiable => "unsat".into(),
            BvOutcome::Unknown(reason) => format!("Unknown({reason:?})"),
            BvOutcome::CertificateUnknown(reason) => format!("CertificateUnknown({reason:?})"),
        })
    })();
    let counters = census::take();
    let result = match result {
        Ok(answer) => answer,
        Err(error) => format!("{error:?}"),
    };
    format!("{{\"substitution\":{},\"embedded\":{},\"max_nodes\":{},\"max_vars\":{},\"max_clauses\":{},\"max_work\":{},\"compare_work\":{},\"result\":{result:?},\"facts\":{{{}}},\"events\":[{}],\"solver\":{{\"decisions\":{},\"conflicts\":{},\"phase\":{:?},\"phase_ns\":{:?}}}}}",
        passes.substitution, passes.embedded, limits.max_nodes, budget.max_vars,
        budget.max_clauses, budget.max_work, limits.compare_work, facts.join(","),
        events.join(","), counters.decisions, counters.conflicts, counters.phase, counters.phase_ns)
}
