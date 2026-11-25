// Cut B differential tests for the capture retention rule (ownership and
// release). The same check captured with the release on (production) and off
// (the test switch) must give an identical production plan closure, an
// identical answer and search counters, and no released recipe may be named by
// the plan. The release hook is a side channel on the capture: it never touches
// the search.

use super::retention_fingerprint_tests::{closure_fingerprint, plan_over, run_fixture};
use super::retention_reference_tests::{sat_drop_fixture, theory_scope_script};
use super::*;
use crate::engine::encode::structural_capture::set_release_disabled;
use crate::engine::encode::structural_capture::IntroductionRecipe;
use crate::engine::sat::SolverStats;

/// The fixtures that reach a store: the sat keep fixture (reduces at least
/// twice) and the searched theory fixture. The third field is whether the
/// release must strictly shrink the introductions (a reduction frees a store
/// event), which pins the release to a real bound.
fn store_fixtures() -> Vec<(String, Option<bool>, bool)> {
    vec![
        (sat_drop_fixture(), Some(true), true),
        (theory_scope_script().to_string(), Some(false), false),
    ]
}

/// Run one first check with the release `disabled`, build the production plan
/// over its keep census, and return the closure fingerprint, the plan's record
/// indices, and whether no link names a released recipe (the cut-A
/// disjointness, now on real ownership).
fn capture_released(
    script: &str,
    expected: Option<bool>,
    disabled: bool,
) -> (Vec<String>, bool, usize) {
    let _recording = super::super::super::enable_history_recording();
    set_release_disabled(disabled);
    let out = run_fixture(script, expected, |capture, census, _snapshot, _control| {
        let graph = capture.graph();
        let plan = plan_over(capture, census).expect("the production plan builds");
        let fingerprint = closure_fingerprint(graph, &plan, census);
        let count = graph.introductions().len();
        let dead: Vec<crate::certify::AcceptedStepId> = graph
            .dead_recipes()
            .iter()
            .map(|recipe| recipe.handle)
            .collect();
        let disjoint = graph
            .links()
            .iter()
            .all(|link| !dead.contains(&link.handle));
        (fingerprint, disjoint, count)
    });
    set_release_disabled(false);
    out
}

/// t1: the closure fingerprint, restricted to the production plan's closure, is
/// content-equal with the release on and off, and with the release on no released
/// recipe is named by the plan. The positional `LINK[i]`/`CLAUSE[i]`/`NORM[i]`
/// indices are normalized away: a released (non-plan) link shifts the raw
/// positions without changing any closure content. The plan's own records are
/// compared in plan order.
#[test]
fn retention_release_differential_fingerprint() {
    for (script, expected, must_shrink) in store_fixtures() {
        let (on, disjoint_on, on_count) = capture_released(&script, expected, false);
        let (off, _disjoint_off, off_count) = capture_released(&script, expected, true);
        let rec_on: Vec<&String> = on.iter().filter(|line| line.starts_with("REC ")).collect();
        let rec_off: Vec<&String> = off.iter().filter(|line| line.starts_with("REC ")).collect();
        assert_eq!(
            rec_on, rec_off,
            "the plan's records differ between release on and off: {script}"
        );
        assert_eq!(
            normalize_closure(&on),
            normalize_closure(&off),
            "the closure content differs between release on and off: {script}"
        );
        assert!(
            disjoint_on,
            "a link names a released recipe (release on): {script}"
        );
        assert!(
            on_count <= off_count,
            "release on kept more records than release off ({on_count} > {off_count}): {script}"
        );
        if must_shrink {
            assert!(
                on_count < off_count,
                "the release freed nothing (on={on_count} off={off_count}); the bound is not real: {script}"
            );
        }
    }
}

/// Strip the positional `LINK[i]`/`CLAUSE[i]`/`NORM[i]` prefix (release shifts raw
/// positions) and return the lines sorted, so the comparison is by content.
fn normalize_closure(lines: &[String]) -> Vec<String> {
    let mut out = Vec::with_capacity(lines.len());
    for line in lines {
        let stripped = line
            .strip_prefix("LINK[")
            .or_else(|| line.strip_prefix("CLAUSE["))
            .or_else(|| line.strip_prefix("NORM["));
        let body = match stripped.and_then(|rest| rest.split_once(' ').map(|(_, body)| body)) {
            Some(body) => body,
            None => line.as_str(),
        };
        out.push(body.to_string());
    }
    out.sort();
    out
}

/// Run one first check with the release `disabled` and return the answer and
/// the full search counters.
fn first_check_counters(
    script: &str,
    expected: Option<bool>,
    disabled: bool,
) -> (SolveResult, SolverStats) {
    set_release_disabled(disabled);
    let out = run_first_counters(script, expected);
    set_release_disabled(false);
    out
}

fn run_first_counters(script: &str, expected: Option<bool>) -> (SolveResult, SolverStats) {
    let (_session, snapshot, control) = prepared_script(script);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = checked_producer_with_retention::<crate::engine::retained::RetainedTables>(
        &snapshot, &control, &dag,
    );
    encoder.encode(&control).unwrap();
    encoder.bind_certificate_nodes();
    let mut assumptions = encoder.solver.certificate.activation_prefix();
    assumptions.extend(encoder.assumption_lits());
    let answer = encoder.solver.solve(&assumptions, &mut || false);
    if let Some(satisfiable) = expected {
        assert!(
            (matches!(answer, SolveResult::Sat) && satisfiable)
                || (matches!(answer, SolveResult::Unsat) && !satisfiable),
            "the first check must match {satisfiable}, got {answer:?}"
        );
    }
    let stats = encoder.solver.stats().clone();
    (answer, stats)
}

/// Every search counter must be identical.
fn assert_same_counters(on: &SolverStats, off: &SolverStats, label: &str) {
    assert_eq!(on.decisions, off.decisions, "{label}: decisions differ");
    assert_eq!(
        on.propagations, off.propagations,
        "{label}: propagations differ"
    );
    assert_eq!(on.conflicts, off.conflicts, "{label}: conflicts differ");
    assert_eq!(on.restarts, off.restarts, "{label}: restarts differ");
    assert_eq!(
        on.learned_clauses, off.learned_clauses,
        "{label}: learned clauses differ"
    );
    assert_eq!(
        on.theory_propagations, off.theory_propagations,
        "{label}: theory propagations differ"
    );
    assert_eq!(
        on.theory_conflicts, off.theory_conflicts,
        "{label}: theory conflicts differ"
    );
    assert_eq!(
        on.theory_lemmas, off.theory_lemmas,
        "{label}: theory lemmas differ"
    );
    assert_eq!(on.reductions, off.reductions, "{label}: reductions differ");
    assert_eq!(
        on.mode_switches, off.mode_switches,
        "{label}: mode switches differ"
    );
    assert_eq!(on.rephases, off.rephases, "{label}: rephases differ");
    assert_eq!(
        on.explanations, off.explanations,
        "{label}: explanations differ"
    );
    assert_eq!(
        on.minimized_literals, off.minimized_literals,
        "{label}: minimized literals differ"
    );
}

/// t2: the first check's answer and every search counter are equal with the
/// release on and off — the release hook never changes a search decision.
#[test]
fn retention_release_neutrality() {
    for (script, expected, _must_shrink) in store_fixtures() {
        let (answer_on, stats_on) = first_check_counters(&script, expected, false);
        let (answer_off, stats_off) = first_check_counters(&script, expected, true);
        assert_eq!(
            answer_on, answer_off,
            "the answer differs between release on and off: {script}"
        );
        assert_same_counters(&stats_on, &stats_off, &script);
    }
}

/// t4: at the epilogue each link's `record` names its own recipe — resolving
/// the record gives back the link's handle.
#[test]
fn retention_release_link_names_its_own_recipe() {
    set_release_disabled(false);
    run_fixture(
        &sat_drop_fixture(),
        Some(true),
        |capture, _census, _snapshot, _control| {
            let graph = capture.graph();
            assert!(
                !graph.links().is_empty(),
                "the reducing check must link a stored clause"
            );
            let is_search_time = |recipe: &IntroductionRecipe| {
                matches!(
                    recipe,
                    IntroductionRecipe::TrustedLearned { .. } | IntroductionRecipe::Theory(_)
                )
            };
            let intros = graph.introductions();
            if let Some(first) = intros.iter().position(is_search_time) {
                assert!(
                intros[first..].iter().all(is_search_time),
                "the promoted search-time records are not contiguous after the encode-time records"
            );
            }
            for link in graph.links() {
                assert_eq!(
                    graph.step_of_record(link.record),
                    Some(link.handle),
                    "the link's record does not name its own recipe: record={} handle={:?}",
                    link.record,
                    link.handle
                );
            }
        },
    );
    set_release_disabled(false);
}

/// t5: an UNSAT first check's Final record names the promoted empty TrustedLearned
/// — the terminal conflict's premise is a search-time record promoted at the epilogue.
#[test]
fn retention_release_final_premise_names_promoted_empty_trusted_learned() {
    set_release_disabled(false);
    let script = "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (=> p q r))(assert p)(assert q)(assert (not r))(check-sat)";
    let (_session, snapshot, control) = prepared_script(script);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let encoder = checked_producer_with_retention::<crate::engine::retained::RetainedTables>(
        &snapshot, &control, &dag,
    );
    let (answer, certificate) = solve_with_encoder(
        &snapshot,
        &control,
        &mut EngineStats::default(),
        encoder,
        &mut std::time::Instant::now(),
    );
    assert!(matches!(answer, EngineAnswer::Unsat(_)), "expected Unsat");
    let records = certificate.structural_capture.introductions();
    let final_index = records
        .iter()
        .position(|recipe| matches!(recipe, IntroductionRecipe::Final { .. }))
        .expect("the UNSAT check must carry a Final record");
    let premise = match &records[final_index] {
        IntroductionRecipe::Final { premise, .. } => *premise,
        _ => unreachable!("final_index was matched to Final"),
    };
    match &records[premise] {
        IntroductionRecipe::TrustedLearned { clause, .. } => assert!(
            clause.is_empty(),
            "the Final premise is not the empty TrustedLearned: {clause:?}"
        ),
        other => panic!("the Final premise is not a TrustedLearned: {other:?}"),
    }
    set_release_disabled(false);
}
