use super::*;

fn names<'a>(snapshot: &'a QuerySnapshot, core: &[AssertionId]) -> Vec<&'a str> {
    core.iter()
        .map(|id| {
            snapshot
                .assertions()
                .iter()
                .find(|assertion| assertion.id == *id)
                .unwrap()
                .original_name
                .as_deref()
                .unwrap()
        })
        .collect()
}

#[test]
#[ignore = "Requires a source file and an arm selected by the benchmark driver."]
fn measure_file() {
    let begun = Instant::now();
    let path = std::env::var("AXIOM_CORE_BENCH").unwrap();
    let arm = std::env::var("AXIOM_CORE_ARM").unwrap();
    let source = std::fs::read_to_string(path).unwrap();
    let (_session, snapshot, _) = prepared(&source);
    let control = CheckControl::new(&CheckLimits::default());
    let mut stats = EngineStats::default();
    if arm.as_str() == "selfcheck" {
        measure_self_check(&source, &snapshot);
        return;
    }
    if arm.as_str() == "track" {
        measure_track(&source, &snapshot, begun);
        return;
    }
    let start = Instant::now();
    if arm.as_str() == "shrink_sc" {
        let multiple = std::env::var("AXIOM_CORE_MULT")
            .map(|value| {
                value
                    .parse::<u64>()
                    .expect("multiple is a nonnegative integer")
            })
            .unwrap_or(4);
        let answer = super::super::shrink::shrink(
            &snapshot,
            &named(&snapshot),
            &control,
            multiple,
            &mut stats,
        );
        let pass_seconds = start.elapsed().as_secs_f64();
        let sc_start = Instant::now();
        let outcome = super::super::selfcheck::self_check(
            &source,
            &snapshot,
            &answer.core,
            &control,
            &mut EngineStats::default(),
        );
        let selfcheck_seconds = sc_start.elapsed().as_secs_f64();
        let named_count = named(&snapshot).len();
        let pass_removed = named_count - answer.core.len();
        let outcome_name: String = match outcome {
            super::super::selfcheck::SelfCheckOutcome::Verified => "Verified".to_string(),
            super::super::selfcheck::SelfCheckOutcome::FullListVerified => {
                "FullListVerified".to_string()
            }
            super::super::selfcheck::SelfCheckOutcome::Unavailable(reason) => {
                format!("Unavailable:FullList{reason:?}")
            }
        };
        let status = match answer.status {
            super::super::shrink::ShrinkStatus::Unsat => "unsat",
            super::super::shrink::ShrinkStatus::Sat => "sat",
            super::super::shrink::ShrinkStatus::Unknown => "unknown",
            super::super::shrink::ShrinkStatus::Stopped(_) => "stopped",
        };
        println!(
            "SHRINK_SC_RESULT {{\"status\":{status:?},\"outcome\":{outcome_name:?},\"assertions\":{},\"multiple\":{},\"final_size\":{},\"pass_removed\":{},\"removed\":{},\"pass_seconds\":{},\"selfcheck_seconds\":{},\"core\":{core:?}}}",
            named_count,
            multiple,
            answer.core.len(),
            pass_removed,
            if matches!(
                outcome,
                super::super::selfcheck::SelfCheckOutcome::Verified
            ) {
                pass_removed
            } else {
                0
            },
            pass_seconds,
            selfcheck_seconds,
            core = names(&snapshot, &answer.core),
        );
        return;
    }

    if arm.as_str() == "shrink" {
        let multiple = std::env::var("AXIOM_CORE_MULT")
            .map(|value| {
                value
                    .parse::<u64>()
                    .expect("multiple is a nonnegative integer")
            })
            .unwrap_or(4);
        let answer = super::super::shrink::shrink(
            &snapshot,
            &named(&snapshot),
            &control,
            multiple,
            &mut stats,
        );
        let status = match answer.status {
            super::super::shrink::ShrinkStatus::Unsat => "unsat",
            super::super::shrink::ShrinkStatus::Sat => "sat",
            super::super::shrink::ShrinkStatus::Unknown => "unknown",
            super::super::shrink::ShrinkStatus::Stopped(_) => "stopped",
        };
        let elapsed = start.elapsed().as_secs_f64();
        println!(
            "SHRINK_RESULT {{\"status\":{status:?},\"seconds\":{elapsed},\"symmetry\":{},\"assertions\":{},\"multiple\":{},\"first_size\":{},\"final_size\":{},\"probes_unsat\":{},\"probes_sat\":{},\"probes_undecided\":{},\"anchor_work\":{},\"work\":{},\"first\":{first:?},\"core\":{core:?}}}",
            stats.symmetry_clauses,
            snapshot.assertions().len(),
            answer.multiple,
            answer.first.len(),
            answer.core.len(),
            answer.probes_unsat,
            answer.probes_sat,
            answer.probes_undecided,
            answer.anchor_work,
            answer.work,
            first = names(&snapshot, &answer.first),
            core = names(&snapshot, &answer.core),
        );
        return;
    }
    let (status, core) = match arm.as_str() {
        "ordinary" => {
            let answer = solve(&snapshot, &control, &mut stats);
            let status = match answer {
                EngineAnswer::Unsat(_) => "unsat",
                EngineAnswer::Sat(_) => "sat",
                EngineAnswer::Stopped(_) => "stopped",
                _ => "unknown",
            };
            (status, Vec::new())
        }
        "core" => match extract(&snapshot, &named(&snapshot), &control, &mut stats) {
            CoreAnswer::Unsat(core) => ("unsat", core),
            CoreAnswer::Sat => ("sat", Vec::new()),
            CoreAnswer::Unknown => ("unknown", Vec::new()),
            CoreAnswer::Stopped(_) => ("stopped", Vec::new()),
        },
        "checked" => {
            let (answer, evidence) = solve_checked(&snapshot, &control, &mut stats);
            let status = match answer {
                EngineAnswer::Unsat(_) if evidence.is_some() => "unsat",
                EngineAnswer::Sat(_) => "sat",
                EngineAnswer::Stopped(_) => "stopped",
                _ => "unknown",
            };
            (status, Vec::new())
        }
        _ => panic!("unknown benchmark arm"),
    };
    let elapsed = start.elapsed().as_secs_f64();
    println!(
        "CORE_RESULT {{\"status\":{status:?},\"seconds\":{elapsed},\"symmetry\":{},\"assertions\":{},\"core\":{names:?}}}",
        stats.symmetry_clauses,
        snapshot.assertions().len(),
        names = names(&snapshot, &core)
    );
}

fn multiple() -> u64 {
    std::env::var("AXIOM_CORE_MULT")
        .map(|value| {
            value
                .parse::<u64>()
                .expect("multiple is a nonnegative integer")
        })
        .unwrap_or(4)
}

/// Times the self-check alone, repeated, on the core named one per line in `AXIOM_CORE_NAMES`
/// (every named assertion when unset).
fn measure_self_check(source: &str, snapshot: &QuerySnapshot) {
    let core: Vec<AssertionId> = match std::env::var("AXIOM_CORE_NAMES") {
        Ok(path) => {
            let ids: std::collections::HashMap<&str, AssertionId> = snapshot
                .assertions()
                .iter()
                .filter_map(|a| a.original_name.as_deref().map(|name| (name, a.id)))
                .collect();
            std::fs::read_to_string(path)
                .unwrap()
                .lines()
                .filter(|line| !line.is_empty())
                .map(|name| ids[name])
                .collect()
        }
        Err(_) => named(snapshot),
    };
    let reps = std::env::var("AXIOM_CORE_REPS")
        .map(|value| value.parse::<usize>().expect("repetitions is an integer"))
        .unwrap_or(5);
    for rep in 0..reps {
        let control = CheckControl::new(&CheckLimits::default());
        let start = Instant::now();
        let outcome = super::super::selfcheck::self_check(
            source,
            snapshot,
            &core,
            &control,
            &mut EngineStats::default(),
        );
        println!(
            "SELFCHECK_RESULT {{\"rep\":{rep},\"names\":{},\"core\":{},\"outcome\":\"{outcome:?}\",\"seconds\":{}}}",
            named(snapshot).len(),
            core.len(),
            start.elapsed().as_secs_f64(),
        );
    }
}

/// One file under the track's time accounting: the check, then the pass on half of what the
/// limit leaves after the answer margin, then the self-check on the rest, all on one clock
/// started before the file was read.
fn measure_track(source: &str, snapshot: &QuerySnapshot, begun: Instant) {
    use super::super::selfcheck::SelfCheckOutcome;
    use super::super::shrink::ShrinkStatus;
    use std::time::Duration;
    let limit = Duration::from_secs(1200);
    let margin = Duration::from_secs(60);
    let multiple = multiple();
    let limits = |timeout| CheckLimits {
        timeout: Some(timeout),
        cancellation: None,
    };
    let mut stats = EngineStats::default();
    let (answer, evidence) = solve_checked(
        snapshot,
        &CheckControl::new(&limits(limit - margin)),
        &mut stats,
    );
    let check_seconds = begun.elapsed().as_secs_f64();
    let names = named(snapshot);
    let status = match answer {
        EngineAnswer::Unsat(_) if evidence.is_some() => "unsat",
        EngineAnswer::Sat(_) => "sat",
        EngineAnswer::Stopped(_) => "stopped",
        _ => "unknown",
    };
    let budget = limit.saturating_sub(begun.elapsed()).saturating_sub(margin);
    let (pass_status, outcome, final_size, pass_seconds, selfcheck_seconds) = if status == "unsat" {
        let pass_start = Instant::now();
        let answer = super::super::shrink::shrink(
            snapshot,
            &names,
            &CheckControl::new(&limits(budget / 2)),
            multiple,
            &mut stats,
        );
        let pass_seconds = pass_start.elapsed().as_secs_f64();
        let pass_status = format!("{:?}", answer.status);
        let candidate = match answer.status {
            ShrinkStatus::Unsat => answer.core,
            ShrinkStatus::Stopped(_) if !answer.first.is_empty() => answer.core,
            _ => names.clone(),
        };
        let sc_start = Instant::now();
        let outcome = super::super::selfcheck::self_check(
            source,
            snapshot,
            &candidate,
            &CheckControl::new(&limits(budget.saturating_sub(pass_start.elapsed()))),
            &mut EngineStats::default(),
        );
        let final_size = match outcome {
            SelfCheckOutcome::Verified => candidate.len(),
            _ => names.len(),
        };
        (
            pass_status,
            format!("{outcome:?}"),
            final_size,
            pass_seconds,
            sc_start.elapsed().as_secs_f64(),
        )
    } else {
        (String::new(), String::new(), names.len(), 0.0, 0.0)
    };
    println!(
        "TRACK_RESULT {{\"status\":{status:?},\"pass_status\":{pass_status:?},\"outcome\":{outcome:?},\"assertions\":{},\"multiple\":{multiple},\"final_size\":{final_size},\"removed\":{},\"check_seconds\":{check_seconds},\"budget_seconds\":{},\"pass_seconds\":{pass_seconds},\"selfcheck_seconds\":{selfcheck_seconds},\"total_seconds\":{}}}",
        names.len(),
        names.len() - final_size,
        budget.as_secs_f64(),
        begun.elapsed().as_secs_f64(),
    );
}
