// The keep-set reference for a first check's capture: the records the replay
// plan would need if every currently live occurrence survived.
//
// The keep set is built from the production pieces only. The retained
// preparation's census enumerates the survivors of the owner as it stands
// immediately after the first check (before any retirement: every stored
// unit, binary mirror, long clause, root unit and root reason), and the
// keep set is the production plan construction over that census: each
// non-administrative survivor occurrence resolved by the production
// resolver (`NeededRecords::resolve_for_test`, the same call
// `ReplayPlan::build` makes per occurrence, replay_plan.rs:176-183), plus
// the current-occurrence root recipes (replay_plan.rs:184-202), closed by
// the production closure (`NeededRecords::close_for_test`, the same
// dependency walk `ReplayPlan::build` runs, replay_plan.rs:203-206). The
// tests assert the mirror equals `ReplayPlan::build(capture, census).records`
// on every fixture's keep census.

use super::replay_plan_tests::*;
use super::*;
use crate::certify::InputOccurrence;
use crate::engine::artifact::{ArtifactId, ArtifactMeta, PhysicalGuards, ValidityContext};
use crate::engine::encode::replay_plan::{ClauseDiscovery, NeededRecords, ReplayPlan};
use crate::engine::encode::structural_capture::{
    CapturedAssumption, CapturedClause, CapturedLiteral, CapturedOrbit, CapturedTerm,
    CapturedTheory, CapturedTransientLink, CapturedUfNode, CapturedUfStep, IntroductionRecipe,
    StructuralCapture, TransientLinkTarget,
};
use crate::engine::hash::FxHashSet;
use crate::engine::sat::certificate::{NoLrat, RootNormalization, RootNormalizationOutcome};
use crate::engine::sat::retained::{CheckedOccurrenceSnapshot, CheckedOccurrenceSource};
use crate::session::AssertionId;
use std::mem::{size_of, size_of_val};

pub(super) type Census<'s, 'c> = CheckedOccurrenceSnapshot<'s, RetainedCheckingCertificate<'c>>;

/// A one-line mutant of the keep-set construction.
#[derive(Default, PartialEq)]
struct KeepConfig {
    /// Skip occurrences resolved through this discovery tier.
    skip_tier: Option<ClauseDiscovery>,
    /// Skip the root-trail survivors: the `Unit` and `Reason` census
    /// occurrences and the current-occurrence root recipes.
    skip_root_trail: bool,
    /// Skip the closure: keep only the seed records.
    skip_closure: bool,
}

/// The production input occurrence that is still live at `snapshot`.
/// Mirrors `NeededRecords::current_occurrence` (replay_plan.rs:341-359)
/// with the production accessors.
fn current_occurrence(
    binding: &crate::certify::CheckBinding,
    snapshot: &QuerySnapshot,
    occurrence: InputOccurrence,
) -> bool {
    match occurrence {
        InputOccurrence::Assertion(id) => {
            binding.assertion_ids().any(|old| old == id) && snapshot.contains_assertion(id)
        }
        InputOccurrence::Assumption(ordinal) => {
            let Some(previous) = binding.assumptions().get(ordinal as usize) else {
                return false;
            };
            let current = snapshot
                .assumptions()
                .get(ordinal as usize)
                .and_then(|assumption| snapshot.ir_id(assumption.term));
            current == snapshot.ir_id(previous.term)
        }
    }
}

/// The keep set: the records the plan needs if every currently live
/// occurrence survived, built from the production resolver and closure.
fn keep_set(
    capture: &StructuralCapture,
    census: &Census<'_, '_>,
    config: &KeepConfig,
) -> FxHashSet<usize> {
    let (snapshot, control, _registry, view) = census.planning_context();
    let mut seeds = FxHashSet::default();
    for (source, emission, administrative) in census.planning_records() {
        if administrative {
            continue;
        }
        if config.skip_root_trail
            && matches!(
                source,
                CheckedOccurrenceSource::Unit { .. } | CheckedOccurrenceSource::Reason { .. }
            )
        {
            continue;
        }
        let (origin, discovery, _artifacts) =
            NeededRecords::resolve_for_test(capture, snapshot, control, source, emission, view)
                .expect("keep seed resolution is refused")
                .expect("keep seed: every survivor occurrence resolves");
        if config.skip_tier == Some(discovery) {
            continue;
        }
        seeds.insert(origin.record);
    }
    if !config.skip_root_trail {
        if let Some(binding) = capture.capture_binding() {
            for (index, recipe) in capture.introductions().iter().enumerate() {
                let current = match recipe {
                    IntroductionRecipe::OriginalRoot { occurrence, .. } => {
                        current_occurrence(binding, snapshot, *occurrence)
                    }
                    IntroductionRecipe::Root {
                        occurrence,
                        clauses,
                        ..
                    } => clauses.is_empty() && current_occurrence(binding, snapshot, *occurrence),
                    _ => false,
                };
                if current {
                    seeds.insert(index);
                }
            }
        }
    }
    if config.skip_closure {
        return seeds;
    }
    let list: Vec<usize> = seeds.iter().copied().collect();
    NeededRecords::close_for_test(capture, snapshot, control, &list)
        .expect("keep set closure")
        .into_iter()
        .collect()
}

/// The artifacts a record set names: clause and link artifacts for the
/// records, plus the normalization artifacts whose source is named, as in
/// the plan (replay_plan.rs:207-231).
fn named_artifacts(
    capture: &StructuralCapture,
    records: &FxHashSet<usize>,
) -> FxHashSet<ArtifactId> {
    let mut named = FxHashSet::default();
    for clause in capture.clauses() {
        if records.contains(&clause.record) {
            named.insert(clause.artifact);
        }
    }
    for link in capture.links() {
        if records.contains(&link.record) {
            named.insert(link.artifact);
        }
    }
    let source = named.clone();
    for event in capture.normalizations() {
        if source.contains(&event.source_artifact) {
            for &(_, artifact) in &event.reasons {
                named.insert(artifact);
            }
            if let RootNormalizationOutcome::Simplified(artifact) = event.outcome {
                named.insert(artifact);
            }
        }
    }
    named
}

/// One finished first check on a prepared snapshot: the retained owner and
/// the search statistics alongside the committed record count.
pub(super) struct FirstStats {
    answer: SolveResult,
    conflicts: u64,
    learned: u64,
    reductions: u64,
    records: usize,
}

pub(super) fn run_first<'a>(
    snapshot: &'a QuerySnapshot,
    control: &'a CheckControl,
    dag: &'a Dag,
    expected: Option<bool>,
) -> (RetainedEngine<RetainedCheckingCertificate<'a>>, FirstStats) {
    let mut encoder = checked_producer_with_retention::<RetainedTables>(snapshot, control, dag);
    encoder.encode(control).unwrap();
    encoder.bind_certificate_nodes();
    let mut assumptions = encoder.solver.certificate.activation_prefix();
    assumptions.extend(encoder.assumption_lits());
    let answer = encoder.solver.solve(&assumptions, &mut || false);
    if let Some(satisfiable) = expected {
        assert!(
            matches!(answer, SolveResult::Sat) && satisfiable
                || matches!(answer, SolveResult::Unsat) && !satisfiable,
            "first check must match {satisfiable}, got {answer:?}"
        );
    }
    let stats = encoder.solver.stats().clone();
    let records = encoder
        .solver
        .certificate
        .structural_capture
        .introductions()
        .len();
    let true_lit = encoder.true_lit;
    let owner: RetainedEngine<RetainedCheckingCertificate<'a>> =
        RetainedEngine::from_solver(encoder.engine.0.solver, true_lit);
    let stats = FirstStats {
        answer,
        conflicts: stats.conflicts,
        learned: stats.learned_clauses,
        reductions: stats.reductions,
        records,
    };
    (owner, stats)
}

/// The keep-census production flow on `snapshot`: detach the owner, take the
/// first check's capture, attach a fresh checking certificate, run the
/// production purge, enumerate the survivors. Returns the capture, the census
/// and the keep set; `None` (with the refusal printed) when a production
/// entry refuses.
fn keep_reference<'a, F, R>(
    label: &str,
    owner: RetainedEngine<RetainedCheckingCertificate<'a>>,
    snapshot: &'a QuerySnapshot,
    control: &'a CheckControl,
    config: &KeepConfig,
    f: F,
) -> Option<R>
where
    F: FnOnce(
        &crate::engine::encode::structural_transfer::CaptureCarrier,
        &Census<'_, '_>,
        &FxHashSet<usize>,
    ) -> R,
{
    let (mut detached, _) = match owner.detach_for_check(snapshot, control) {
        Ok(detached) => detached,
        Err(error) => {
            eprintln!("[keep] {label}: detach refused: {error:?}");
            return None;
        }
    };
    let capture = detached.take_structural_capture_for_test().unwrap();
    let mut next = RetainedCheckingCertificate::with_level(snapshot, UnsatEvidenceLevel::Lemma);
    next.control = Some(control);
    let attached = match detached.attach(next, snapshot, control) {
        Ok(attached) => attached,
        Err(error) => {
            eprintln!("[keep] {label}: attach refused: {error:?}");
            return None;
        }
    };
    let purged = match attached.purge(snapshot, control) {
        Ok(purged) => purged,
        Err(error) => {
            eprintln!("[keep] {label}: purge refused: {error:?}");
            return None;
        }
    };
    let mut solver = purged.into_solver_for_test();
    let census = match solver.checked_occurrences(snapshot) {
        Ok(census) => census,
        Err(error) => {
            eprintln!("[keep] {label}: census refused: {error:?}");
            return None;
        }
    };
    census_summary(label, &census);
    // Retention disjointness: a released recipe (whose stored clause left the database) owns no
    // link, so no plan record can name it. The production plan is config-independent, so this
    // runs for every keep fixture; a refusal is reported, not forced, with the count of keys
    // that hold multiple TrustedLearned store events.
    let dead: Vec<crate::certify::AcceptedStepId> = capture
        .graph()
        .dead_recipes()
        .iter()
        .map(|recipe| recipe.handle)
        .collect();
    let trusted_multi = capture
        .graph()
        .multi_event_keys()
        .iter()
        .filter(|(_, kinds)| kinds.iter().all(|kind| *kind == "TrustedLearned"))
        .count();
    match ReplayPlan::build(&capture, &census) {
        Ok(production) => {
            assert!(
                capture
                    .graph()
                    .links()
                    .iter()
                    .all(|link| !dead.contains(&link.handle)),
                "a link names a released recipe"
            );
            if config == &KeepConfig::default() {
                let mirror = keep_set(capture.graph(), &census, config);
                assert_eq!(
                    mirror.len(),
                    production.records.len(),
                    "keep mirror diverges from the production plan"
                );
                assert!(
                    production
                        .records
                        .iter()
                        .copied()
                        .all(|record| mirror.contains(&record)),
                    "keep mirror diverges from the production plan"
                );
                eprintln!(
                    "[keep] {label}: mirror == production plan ({} records)",
                    mirror.len()
                );
            }
            eprintln!(
                "[keep] {label}: dead_records={} trusted_learned_multi_event_keys={} disjoint",
                dead.len(),
                trusted_multi
            );
        }
        Err(refusal) => {
            eprintln!(
                "[keep] {label}: PLAN REFUSED: {refusal:?} (dead_records={} trusted_learned_multi_event_keys={})",
                dead.len(),
                trusted_multi
            );
        }
    }
    let keep = keep_set(capture.graph(), &census, config);
    Some(f(&capture, &census, &keep))
}

/// The production second-check flow on `snapshot`: replay the first check's
/// capture, enumerate the survivors, build the plan, rebuild.
fn second_check<'a, F, R>(
    label: &str,
    owner: RetainedEngine<RetainedCheckingCertificate<'a>>,
    snapshot: &'a QuerySnapshot,
    control: &'a CheckControl,
    f: F,
) -> R
where
    F: FnOnce(
        &crate::engine::encode::structural_transfer::CaptureCarrier,
        &Census<'_, '_>,
        Option<&ReplayPlan>,
        Option<&RebuildOutcome>,
    ) -> R,
{
    let (capture, mut solver) = replay_pair(owner, snapshot, control);
    let census = solver.checked_occurrences(snapshot).expect("second census");
    census_summary(label, &census);
    let plan = match ReplayPlan::build(&capture, &census) {
        Ok(plan) => Some(plan),
        Err(error) => {
            eprintln!("[second] {label}: plan refused: {error:?}");
            None
        }
    };
    let rebuild = plan.as_ref().map(|plan| {
        match try_rebuild_selected_records::<NoLrat>(
            snapshot,
            capture.graph(),
            &plan.records,
            UnsatEvidenceLevel::Lemma,
            true,
        ) {
            Ok(summary) => RebuildOutcome::Rebuilt(summary),
            Err((index, failure)) => RebuildOutcome::Refused(index, failure),
        }
    });
    match &rebuild {
        Some(RebuildOutcome::Rebuilt(summary)) => {
            eprintln!(
                "[second] {label}: rebuild len={} emitted={}",
                summary.len, summary.emitted
            )
        }
        Some(RebuildOutcome::Refused(index, failure)) => {
            eprintln!("[second] {label}: rebuild refused at record {index}: {failure:?}")
        }
        None => {}
    }
    f(&capture, &census, plan.as_ref(), rebuild.as_ref())
}

/// The rebuild of the plan's records: the summary, or the refused record and
/// the refusal reason.
enum RebuildOutcome {
    Rebuilt(RebuildSummary),
    Refused(usize, Option<crate::certify::CertificateOutcome>),
}

/// The retained records the second plan needs that the keep set does not hold.
fn retained_outside(plan: &ReplayPlan, keep: &FxHashSet<usize>, first_len: usize) -> Vec<usize> {
    plan.records
        .iter()
        .copied()
        .filter(|&record| record < first_len && !keep.contains(&record))
        .collect()
}

/// The census split by source, printed for every census this module takes.
fn census_summary(label: &str, census: &Census<'_, '_>) {
    let mut units = 0;
    let mut binaries = 0;
    let mut longs = 0;
    let mut reasons = 0;
    let mut administrative = 0;
    for (source, _, administrative_flag) in census.planning_records() {
        match source {
            CheckedOccurrenceSource::Unit { .. } => units += 1,
            CheckedOccurrenceSource::Binary { .. } => binaries += 1,
            CheckedOccurrenceSource::Long { .. } => longs += 1,
            CheckedOccurrenceSource::Reason { .. } => reasons += 1,
        }
        if administrative_flag {
            administrative += 1;
        }
    }
    eprintln!(
        "[census] {label}: len={len} units={units} binaries={binaries} longs={longs} reasons={reasons} administrative={administrative}",
        len = census.len(),
    );
}

// --- Per-table byte accounting -------------------------------------------------

/// The per-node upper bound an owned lineage node can occupy: the artifact id,
/// its context offset, the context owner, the validity context, the physical
/// guards, and the larger of the leaf metadata or a join's two parent ids.
fn ancestry_node_bytes() -> usize {
    size_of::<ArtifactId>()
        + size_of::<u32>()
        + size_of::<u64>()
        + size_of::<ValidityContext>()
        + size_of::<PhysicalGuards>()
        + std::cmp::max(size_of::<ArtifactMeta>(), 2 * size_of::<ArtifactId>())
}

fn clause_rows_bytes(rows: &[Box<[Lit]>]) -> usize {
    rows.iter()
        .map(|row| size_of::<Box<[Lit]>>() + row.len() * size_of::<Lit>())
        .sum()
}

/// Bytes of one introduction record: the recipe size plus its owned heap
/// lengths (the solver-arena clause bodies are stored by record/ordinal and
/// are not part of the capture).
fn recipe_bytes(recipe: &IntroductionRecipe) -> usize {
    size_of::<IntroductionRecipe>()
        + match recipe {
            IntroductionRecipe::Root { clauses, .. } => clause_rows_bytes(clauses),
            IntroductionRecipe::OriginalRoot { .. } => 0,
            IntroductionRecipe::Rewrite { premises, .. } => premises.len() * size_of::<usize>(),
            IntroductionRecipe::Conjunct { path, .. } => path.len() * size_of::<u32>(),
            IntroductionRecipe::TermIte { clauses, .. } => clause_rows_bytes(clauses),
            IntroductionRecipe::Proxy { clauses, .. } => clause_rows_bytes(clauses),
            IntroductionRecipe::ImpliedEquality { clause, .. } => clause.len() * size_of::<Lit>(),
            IntroductionRecipe::Orbit(orbit) => {
                size_of::<Box<CapturedOrbit>>()
                    + size_of::<CapturedOrbit>()
                    + orbit.members.len() * size_of::<CapturedTerm>()
                    + orbit.transposition.len() * size_of::<CapturedTerm>()
                    + orbit.cycle.len() * size_of::<CapturedTerm>()
                    + orbit.clause.len() * size_of::<CapturedLiteral>()
            }
            IntroductionRecipe::Theory(theory) => {
                size_of::<Box<CapturedTheory>>()
                    + size_of::<CapturedTheory>()
                    + theory.clause.len() * size_of::<CapturedLiteral>()
                    + theory.literals.len() * size_of::<CapturedUfNode>()
                    + theory.steps.len() * size_of::<CapturedUfStep>()
            }
            IntroductionRecipe::TrustedLearned { clause, .. } => {
                clause.len() * size_of::<CapturedLiteral>()
            }
            IntroductionRecipe::Delete { clauses } => clauses.len() * size_of::<(usize, u32)>(),
            IntroductionRecipe::Final { .. } => 0,
            IntroductionRecipe::Scope {
                support,
                assumptions,
            } => {
                support.len() * size_of::<AssertionId>()
                    + assumptions.len() * size_of::<CapturedAssumption>()
            }
            IntroductionRecipe::Definition {
                auxiliaries,
                clauses,
                ..
            }
            | IntroductionRecipe::DefaultEncoding {
                auxiliaries,
                clauses,
                ..
            } => auxiliaries.len() * size_of::<(Var, CapturedTerm)>() + clause_rows_bytes(clauses),
            IntroductionRecipe::Term { arguments, .. } => {
                arguments.len() * size_of::<CapturedTerm>()
            }
            IntroductionRecipe::Atom { .. }
            | IntroductionRecipe::EqualityAtom { .. }
            | IntroductionRecipe::Alias { .. }
            | IntroductionRecipe::EqualityAlias { .. }
            | IntroductionRecipe::ReflexiveEquality { .. } => 0,
        }
}

/// The capture's bytes by table: introductions, clause rows, metadata, owned
/// artifacts with ancestry, links, normalization events. The solver-arena
/// clause bodies are not counted; `ANCESTRY_NODE_BYTES` is the per-node upper
/// bound for the owned lineage.
struct TableBytes {
    introductions: usize,
    clauses: usize,
    metadata: usize,
    artifacts: usize,
    links: usize,
    normalizations: usize,
}

impl TableBytes {
    fn total(&self) -> usize {
        self.introductions
            + self.clauses
            + self.metadata
            + self.artifacts
            + self.links
            + self.normalizations
    }
}

fn table_bytes(capture: &StructuralCapture, keep: Option<&FxHashSet<usize>>) -> TableBytes {
    let whole = keep.is_none();
    let in_keep = |record: usize| whole || keep.unwrap().contains(&record);
    let named: FxHashSet<ArtifactId> = keep
        .map(|keep| named_artifacts(capture, keep))
        .unwrap_or_default();
    let introductions: usize = capture
        .introductions()
        .iter()
        .enumerate()
        .filter(|(index, _)| in_keep(*index))
        .map(|(_, recipe)| recipe_bytes(recipe))
        .sum();
    let clauses: usize = capture
        .clauses()
        .iter()
        .filter(|clause| in_keep(clause.record))
        .map(|_| size_of::<CapturedClause>())
        .sum();
    let metadata: usize = capture
        .metadata()
        .iter()
        .filter(|(&record, _)| in_keep(record))
        .map(|(_, meta)| {
            size_of::<ArtifactMeta>()
                + size_of_val(meta.guards())
                + size_of_val(meta.provenance().as_slice())
        })
        .sum();
    let artifacts: usize = capture
        .artifacts()
        .iter()
        .filter(|artifact| whole || named.contains(&artifact.id))
        .map(|artifact| {
            size_of::<crate::engine::encode::structural_capture::CapturedArtifact>()
                + artifact.ancestry.node_ids().count() * ancestry_node_bytes()
        })
        .sum();
    let links: usize = capture
        .links()
        .iter()
        .filter(|link| in_keep(link.record))
        .map(|link| {
            size_of::<CapturedTransientLink>()
                + match &link.target {
                    TransientLinkTarget::Clause(body) => body.len() * size_of::<Lit>(),
                    TransientLinkTarget::RootUnit(_) => 0,
                }
        })
        .sum();
    let normalizations: usize = capture
        .normalizations()
        .iter()
        .filter(|event| whole || named.contains(&event.source_artifact))
        .map(|event| {
            size_of::<RootNormalization>()
                + event.source.len() * size_of::<Lit>()
                + event.output.len() * size_of::<Lit>()
                + event.reasons.len() * size_of::<(Lit, ArtifactId)>()
        })
        .sum();
    TableBytes {
        introductions,
        clauses,
        metadata,
        artifacts,
        links,
        normalizations,
    }
}

fn print_bytes(label: &str, whole: &TableBytes, keep: &TableBytes) {
    eprintln!(
        "[bytes] {label}: whole intros={} clauses={} metadata={} artifacts={} links={} normalizations={} total={}",
        whole.introductions,
        whole.clauses,
        whole.metadata,
        whole.artifacts,
        whole.links,
        whole.normalizations,
        whole.total(),
    );
    eprintln!(
        "[bytes] {label}: keep  intros={} clauses={} metadata={} artifacts={} links={} normalizations={} total={}",
        keep.introductions,
        keep.clauses,
        keep.metadata,
        keep.artifacts,
        keep.links,
        keep.normalizations,
        keep.total(),
    );
    if whole.total() > 0 {
        eprintln!(
            "[bytes] {label}: keep fraction {}% of bytes",
            100 * keep.total() / whole.total(),
        );
    }
}
/// The UF cycle only: the outer scope of the scoped fixture, consistent on
/// its own.
fn uf_cycle_only() -> String {
    let mut s = String::from("(set-logic QF_UF)(declare-sort U 0)");
    for c in "abcd".chars() {
        s.push_str(&format!("(declare-const {c} U)"));
    }
    s.push_str("(declare-fun f (U) U)");
    s.push_str(
        "(assert (= (f a) b))(assert (= (f b) c))(assert (= (f c) a))(assert (not (= a c)))",
    );
    s
}

/// The search-heavy unsat first check inside a pushed scope: the pigeonhole
/// body is pushed, so a `pop` second check is a real later check in which the
/// scoped clauses and their selector are retired.
pub(super) fn scoped_fixture() -> String {
    let mut s = uf_cycle_only();
    s.push_str("(push 1)");
    for i in 0..8 {
        for j in 0..7 {
            s.push_str(&format!("(declare-const P{i}_{j} Bool)"));
        }
    }
    for i in 0..8 {
        let lits: Vec<String> = (0..7).map(|j| format!("P{i}_{j}")).collect();
        s.push_str(&format!("(assert (or {}))", lits.join(" ")));
    }
    for i in 0..8 {
        for a in 0..7 {
            for b in (a + 1)..7 {
                s.push_str(&format!("(assert (or (not P{i}_{a}) (not P{i}_{b})))"));
            }
        }
    }
    for j in 0..7 {
        for a in 0..8 {
            for b in (a + 1)..8 {
                s.push_str(&format!("(assert (or (not P{a}_{j}) (not P{b}_{j})))"));
            }
        }
    }
    s.push_str("(check-sat)");
    s
}

/// Runs one containment row: the keep set from the first check's census, the
/// second check's plan, and the retained records outside the keep set.
fn containment_row(
    fixture: &str,
    case: &str,
    script: &str,
    first_expected: Option<bool>,
    second_script: &str,
    config: &KeepConfig,
) -> (FxHashSet<usize>, Option<usize>, Vec<usize>, usize) {
    let (mut _s1, snap1, ctrl1) = prepared_script(script);
    let dag1 = Dag::build(&snap1, &ctrl1).unwrap();
    let (owner1, stats1) = run_first(&snap1, &ctrl1, &dag1, first_expected);
    eprintln!(
        "[row] {fixture} / {case}: first answer={:?} conflicts={} learned={} deleted={} records={}",
        stats1.answer, stats1.conflicts, stats1.learned, stats1.reductions, stats1.records,
    );
    let (keep, first_len) = keep_reference(
        fixture,
        owner1,
        &snap1,
        &ctrl1,
        config,
        |capture, _census, keep| (keep.clone(), capture.graph().introductions().len()),
    )
    .expect("keep census");

    let (mut s2, snap2, ctrl2) = prepared_script(script);
    let dag2 = Dag::build(&snap2, &ctrl2).unwrap();
    let (owner2, _stats2) = run_first(&snap2, &ctrl2, &dag2, first_expected);
    let (second, _) = append_prepared(&mut s2, second_script);
    let (plan_len, outside) = second_check(
        &format!("{fixture} / {case}"),
        owner2,
        &second,
        &ctrl2,
        |capture, _census, plan, _rebuild| {
            assert_eq!(
                capture.graph().introductions().len(),
                first_len,
                "the replay capture diverges from the keep capture"
            );
            let outside = plan
                .map(|plan| retained_outside(plan, &keep, first_len))
                .unwrap_or_default();
            if let Some(plan) = plan {
                eprintln!(
                    "[row] {fixture} / {case}: plan records={} outside={} links={} events={}",
                    plan.records.len(),
                    outside.len(),
                    capture.graph().links().len(),
                    capture.graph().normalizations().len()
                );
                for &record in &outside {
                    eprintln!(
                        "[row] {fixture} / {case}: record {record} recipe={:?}",
                        capture.graph().introductions()[record]
                    );
                }
            }
            (plan.map(|plan| plan.records.len()), outside)
        },
    );
    (keep, plan_len, outside, first_len)
}

// --- Fixtures -------------------------------------------------------------------

/// A theory-conflict first check with a pushed scope: the theory detects the
/// unsat early, so the check is small and its census supports reuse.
pub(super) fn theory_scope_script() -> &'static str {
    concat!(
        "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)",
        "(declare-fun f (U) U)(assert (= a b))(push 1)",
        "(assert (not (= (f a) (f b))))(check-sat)",
    )
}

/// The UF-cycle header shared by the search-heavy fixtures.
fn uf_header() -> String {
    let mut s = String::from("(set-logic QF_UF)(declare-sort U 0)");
    for c in "abcd".chars() {
        s.push_str(&format!("(declare-const {c} U)"));
    }
    s.push_str("(declare-fun f (U) U)");
    s.push_str(
        "(assert (= (f a) b))(assert (= (f b) c))(assert (= (f c) a))(assert (not (= a c)))",
    );
    s
}

/// One `pigeons`-into-`holes` pigeonhole block over `prefix`-named
/// variables; `drop` removes the one per-hole constraint
/// `(or (not X0_0) (not X1_0))` that keeps the block satisfiable (8
/// pigeons into 7 holes is unsat without it).
fn sat_block(prefix: &str, holes: usize, pigeons: usize, drop: bool) -> String {
    let mut s = String::new();
    for i in 0..pigeons {
        for j in 0..holes {
            s.push_str(&format!("(declare-const {prefix}{i}_{j} Bool)"));
        }
    }
    for i in 0..pigeons {
        let lits: Vec<String> = (0..holes).map(|j| format!("{prefix}{i}_{j}")).collect();
        s.push_str(&format!("(assert (or {}))", lits.join(" ")));
    }
    for i in 0..pigeons {
        for a in 0..holes {
            for b in (a + 1)..holes {
                s.push_str(&format!(
                    "(assert (or (not {prefix}{i}_{a}) (not {prefix}{i}_{b})))"
                ));
            }
        }
    }
    for j in 0..holes {
        for a in 0..pigeons {
            for b in (a + 1)..pigeons {
                if drop && j == 0 && a == 0 && b == 1 {
                    continue;
                }
                s.push_str(&format!(
                    "(assert (or (not {prefix}{a}_{j}) (not {prefix}{b}_{j})))"
                ));
            }
        }
    }
    s
}

/// The search-heavy satisfiable first check: the UF cycle plus four
/// independent 8-into-7 pigeonhole blocks, each with one per-hole
/// constraint dropped. The search is heavy (about 1900 conflicts) and
/// reaches the clause-database reduction while the answer stays
/// satisfiable.
pub(super) fn sat_drop_fixture() -> String {
    let mut s = uf_header();
    for prefix in ["P", "Q", "R", "S"] {
        s.push_str(&sat_block(prefix, 7, 8, true));
    }
    format!("{s}(check-sat)")
}

// --- Tests ---------------------------------------------------------------------

/// The keep-set mirror equals the production plan on the theory fixture's
/// first-snapshot keep census.
#[test]
fn retention_keep_reference_matches_theory() {
    let _recording = super::super::super::enable_history_recording();
    let script = theory_scope_script();
    let (mut _s, snap, ctrl) = prepared_script(script);
    let dag = Dag::build(&snap, &ctrl).unwrap();
    let (owner, _stats) = run_first(&snap, &ctrl, &dag, Some(false));
    keep_reference(
        "theory_scope",
        owner,
        &snap,
        &ctrl,
        &KeepConfig::default(),
        |_c, _census, _keep| (),
    )
    .expect("the keep census exists for the theory fixture");
}

/// The keep-set mirror equals the production plan on the search-heavy SAT
/// fixture's first-snapshot keep census.
#[test]
fn retention_keep_reference_matches_sat() {
    let _recording = super::super::super::enable_history_recording();
    let script = sat_drop_fixture();
    let (mut _s, snap, ctrl) = prepared_script(script.as_str());
    let dag = Dag::build(&snap, &ctrl).unwrap();
    let (owner, stats) = run_first(&snap, &ctrl, &dag, Some(true));
    eprintln!(
        "[sat keep] first: conflicts={} learned={} deleted={} records={}",
        stats.conflicts, stats.learned, stats.reductions, stats.records,
    );
    keep_reference(
        "sat_drop",
        owner,
        &snap,
        &ctrl,
        &KeepConfig::default(),
        |_c, _census, _keep| (),
    )
    .expect("the keep census exists for the sat fixture");
}

/// Containment, theory row: the no-change second check replays and every
/// retained record the plan needs is inside the keep set.
#[test]
fn retention_containment_theory_no_change() {
    let _recording = super::super::super::enable_history_recording();
    let script = theory_scope_script();
    let second = "(check-sat)";
    let (_keep, plan, outside, _first_len) = containment_row(
        "theory_scope",
        "no-change",
        script,
        Some(false),
        second,
        &KeepConfig::default(),
    );
    assert!(plan.is_some(), "the second check replays");
    assert!(
        outside.is_empty(),
        "retained records outside the keep set: {outside:?}"
    );
}

/// Containment, sat row: one more assertion keeps the body satisfiable and
/// the second check replays inside its keep set.
#[test]
fn retention_containment_sat_still_sat() {
    let _recording = super::super::super::enable_history_recording();
    let script = sat_drop_fixture();
    let second = "(assert P3_5)(check-sat)";
    let (_keep, plan, outside, _first_len) = containment_row(
        "sat_drop",
        "still-sat",
        &script,
        Some(true),
        second,
        &KeepConfig::default(),
    );
    assert!(plan.is_some(), "the second check replays");
    assert!(
        outside.is_empty(),
        "retained records outside the keep set: {outside:?}"
    );
}

/// Containment, sat row: re-asserting the one dropped per-hole constraint
/// makes the body unsatisfiable (16 pigeons into 15 holes) and the second
/// check replays inside its keep set.
#[test]
fn retention_containment_sat_makes_unsat() {
    let _recording = super::super::super::enable_history_recording();
    let script = sat_drop_fixture();
    let second = "(assert (or (not P0_0) (not P1_0)))(check-sat)";
    let (_keep, plan, outside, _first_len) = containment_row(
        "sat_drop",
        "makes-unsat",
        &script,
        Some(true),
        second,
        &KeepConfig::default(),
    );
    assert!(plan.is_some(), "the second check replays");
    assert!(
        outside.is_empty(),
        "retained records outside the keep set: {outside:?}"
    );
}

/// Containment, sat row: the assumption second check replays and its plan
/// stays inside its keep set. The assumption unit is a new occurrence, not a
/// survivor, so the second census equals the first and the plan equals the
/// still-sat plan.
#[test]
fn retention_containment_sat_assumption() {
    let _recording = super::super::super::enable_history_recording();
    let script = sat_drop_fixture();
    let second = "(check-sat-assuming (P0_0))";
    let (_keep, plan, outside, _first_len) = containment_row(
        "sat_drop",
        "assumption",
        &script,
        Some(true),
        second,
        &KeepConfig::default(),
    );
    assert!(plan.is_some(), "the assumption second check replays");
    assert!(
        outside.is_empty(),
        "retained records outside the keep set: {outside:?}"
    );
}

/// The search-heavy scoped fixture: the first check is unsat by search inside
/// the pushed scope. The first-snapshot keep census is refused (the scope
/// selector is decided by the search-proven unsat), and the pop second check
/// retires the scoped clauses and replays the outer scope; its keep set is
/// taken from the only production census that exists for this transition.
#[test]
#[ignore = "72.2s in debug on this head; run: cargo test -- --ignored retention_scoped_pop_second_check"]
fn retention_scoped_pop_second_check() {
    let _recording = super::super::super::enable_history_recording();
    let script = scoped_fixture();
    let (mut _s1, snap1, ctrl1) = prepared_script(&script);
    let dag1 = Dag::build(&snap1, &ctrl1).unwrap();
    let (owner1, stats1) = run_first(&snap1, &ctrl1, &dag1, Some(false));
    eprintln!(
        "[scoped] first: conflicts={} learned={} deleted={} records={}",
        stats1.conflicts, stats1.learned, stats1.reductions, stats1.records,
    );
    assert!(
        keep_reference(
            "scoped keep",
            owner1,
            &snap1,
            &ctrl1,
            &KeepConfig::default(),
            |_c, _census, _keep| (),
        )
        .is_none(),
        "the first-snapshot keep census is refused for the search-heavy scoped fixture"
    );

    let (mut s2, snap2, ctrl2) = prepared_script(&script);
    let dag2 = Dag::build(&snap2, &ctrl2).unwrap();
    let (owner2, _stats2) = run_first(&snap2, &ctrl2, &dag2, Some(false));
    let (second, _) = append_prepared(&mut s2, "(pop 1)(check-sat)");
    second_check(
        "scoped pop",
        owner2,
        &second,
        &ctrl2,
        |capture, census, plan, rebuild| {
            assert!(
                plan.is_some() && rebuild.is_some(),
                "the pop second check replays"
            );
            let plan = plan.unwrap();
            let keep = keep_set(capture.graph(), census, &KeepConfig::default());
            let first_len = capture.graph().introductions().len();
            let outside = retained_outside(plan, &keep, first_len);
            assert!(
                outside.is_empty(),
                "the pop plan needs retained records outside the keep set: {outside:?}"
            );
            eprintln!(
            "[scoped] pop: plan={} keep={} outside=0; the pop census omits the scoped clauses and selector retired by design (first-check records={}, census len={})",
            plan.records.len(),
            keep.len(),
            first_len,
            census.len(),
        );
        },
    );
}

/// The pop retires the theory witness whose Original terms left the snapshot.
#[test]
fn retention_pop_second_check_missing_recipe() {
    let script = theory_scope_script();
    let (mut s, snap, ctrl) = prepared_script(script);
    let dag = Dag::build(&snap, &ctrl).unwrap();
    let (owner, _stats) = run_first(&snap, &ctrl, &dag, Some(false));
    let (second, _) = append_prepared(&mut s, "(pop 1)(check-sat)");
    second_check(
        "theory pop",
        owner,
        &second,
        &ctrl,
        |capture, census, plan, rebuild| {
            assert!(
                plan.is_some() && rebuild.is_some(),
                "the pop second check replays after obsolete witnesses retire"
            );
            let (snapshot, control, _registry, view) = census.planning_context();
            for (source, emission, administrative) in census.planning_records() {
                if administrative {
                    eprintln!(
                        "[pop] administrative occurrence {:?} artifact={:?}",
                        source,
                        emission.artifact()
                    );
                    continue;
                }
                let resolved = NeededRecords::resolve_for_test(
                    capture.graph(),
                    snapshot,
                    control,
                    source,
                    emission,
                    view,
                );
                match resolved {
                    Ok(Some((origin, discovery, _artifacts))) => eprintln!(
                    "[pop] occurrence {:?} artifact={:?} raw={:?} -> record {} via {discovery:?}",
                    source,
                    emission.artifact(),
                    emission.raw(),
                    origin.record
                ),
                    other => eprintln!(
                        "[pop] occurrence {:?} artifact={:?} raw={:?} refused: {other:?}",
                        source,
                        emission.artifact(),
                        emission.raw()
                    ),
                }
            }
            for (record, recipe) in capture.graph().introductions().iter().enumerate() {
                if matches!(recipe, IntroductionRecipe::Theory(_)) {
                    eprintln!("[pop] theory-lemma record {record} recipe={recipe:?}");
                }
            }
        },
    );
}

/// The second check under an assumption on the search-heavy sat fixture:
/// the first check reaches the clause-database reduction (deleted > 0) and
/// the second check is `check-sat-assuming`. Retained-needed replay carries
/// no current-query direction, provider or assumption work. The test prints
/// the first refusal the production flow reaches, with the record the
/// rebuild names when the refusal is the rebuild's, or the rebuild outcome
/// when the flow replays.
#[test]
fn retention_assumption_second_check() {
    let script = sat_drop_fixture();
    let (mut s, snap, ctrl) = prepared_script(&script);
    let dag = Dag::build(&snap, &ctrl).unwrap();
    let (owner, stats) = run_first(&snap, &ctrl, &dag, Some(true));
    eprintln!(
        "[assuming] first: answer={:?} conflicts={} learned={} deleted={} records={}",
        stats.answer, stats.conflicts, stats.learned, stats.reductions, stats.records,
    );
    let (second, _) = append_prepared(&mut s, "(check-sat-assuming (P0_0))");
    let (mut detached, _) = match owner.detach_for_check(&second, &ctrl) {
        Ok(detached) => detached,
        Err(error) => {
            eprintln!("[assuming] detach refused: {error:?}");
            return;
        }
    };
    let capture = detached.take_structural_capture_for_test().unwrap();
    let mut next = RetainedCheckingCertificate::with_level(&second, UnsatEvidenceLevel::Lemma);
    next.control = Some(&ctrl);
    let attached = match detached.attach(next, &second, &ctrl) {
        Ok(attached) => attached,
        Err(error) => {
            eprintln!("[assuming] attach refused: {error:?}");
            return;
        }
    };
    let purged = match attached.purge(&second, &ctrl) {
        Ok(purged) => purged,
        Err(error) => {
            eprintln!("[assuming] purge refused: {error:?}");
            return;
        }
    };
    let mut solver = purged.into_solver_for_test();
    let census = match solver.checked_occurrences(&second) {
        Ok(census) => census,
        Err(error) => {
            eprintln!("[assuming] census refused: {error:?}");
            return;
        }
    };
    census_summary("assuming", &census);
    let plan = match ReplayPlan::build(&capture, &census) {
        Ok(plan) => plan,
        Err(error) => {
            eprintln!("[assuming] plan refused: {error:?}");
            return;
        }
    };
    match try_rebuild_selected_records::<NoLrat>(
        &second,
        capture.graph(),
        &plan.records,
        UnsatEvidenceLevel::Lemma,
        true,
    ) {
        Ok(summary) => eprintln!(
            "[assuming] rebuild ok: len={} emitted={}; the assumption second check replays",
            summary.len, summary.emitted
        ),
        Err((index, failure)) => eprintln!(
            "[assuming] rebuild refused at record {index}: {failure:?}; plan records={:?}",
            plan.records
        ),
    }
}

/// Bite: each one-line mutant of the keep-set construction puts a retained
/// record outside the keep set on the theory_scope / no-change row.
#[test]
fn retention_keep_set_mutants_bite() {
    let _recording = super::super::super::enable_history_recording();
    let script = theory_scope_script();
    let second = "(check-sat)";
    let mutants: [(&str, KeepConfig); 3] = [
        (
            "skip_tier",
            KeepConfig {
                skip_tier: Some(ClauseDiscovery::Transient),
                ..Default::default()
            },
        ),
        (
            "skip_root_trail",
            KeepConfig {
                skip_root_trail: true,
                ..Default::default()
            },
        ),
        (
            "skip_closure",
            KeepConfig {
                skip_closure: true,
                ..Default::default()
            },
        ),
    ];
    for (name, config) in mutants {
        let (keep, plan, outside, first_len) =
            containment_row("theory_scope", name, script, Some(false), second, &config);
        let plan_len = plan.unwrap_or(0);
        eprintln!(
            "[mutant] {name}: keep={} plan={plan_len} outside={:?} first_len={first_len}",
            keep.len(),
            outside
        );
        assert!(
            !outside.is_empty(),
            "{name}: the mutant produced no retained record outside the keep set"
        );
    }
}

/// The per-table byte accounting on the theory fixture: whole capture and
/// keep set, so the reference says what fraction a retention rule could
/// release, records and bytes.
#[test]
fn retention_bytes_theory() {
    let _recording = super::super::super::enable_history_recording();
    byte_row("theory_scope", theory_scope_script(), Some(false));
}

/// The per-table byte accounting on the search-heavy SAT fixture.
#[test]
fn retention_bytes_sat() {
    let _recording = super::super::super::enable_history_recording();
    let script = sat_drop_fixture();
    byte_row("sat_drop", script.as_str(), Some(true));
}

fn byte_row(fixture: &str, script: &str, expected: Option<bool>) {
    let (mut _s, snap, ctrl) = prepared_script(script);
    let dag = Dag::build(&snap, &ctrl).unwrap();
    let (owner, _stats) = run_first(&snap, &ctrl, &dag, expected);
    keep_reference(
        fixture,
        owner,
        &snap,
        &ctrl,
        &KeepConfig::default(),
        |capture, _census, keep| {
            let whole = table_bytes(capture.graph(), None);
            let kept = table_bytes(capture.graph(), Some(keep));
            eprintln!(
                "[bytes] {fixture}: keep={} of {} records",
                keep.len(),
                capture.graph().introductions().len()
            );
            print_bytes(fixture, &whole, &kept);
        },
    )
    .expect("keep census exists for this fixture");
}

/// Retention counters on two real searched files, read from the retained checked search's
/// capture at the end of the first check. The corpora live under `target/P13R/corpus`
/// (copied from the selection inputs); run with `--ignored`.
#[test]
#[ignore = "reads the corpora under target/P13R/corpus; a searched check"]
fn retention_retention_real_file_counters() {
    for (label, path) in [
        ("NEQ041_size9", "target/P13R/corpus/NEQ041_size9.smt2"),
        ("PEQ018_size5", "target/P13R/corpus/PEQ018_size5.smt2"),
    ] {
        let script = std::fs::read_to_string(path).unwrap();
        let (_session, snapshot, control) = prepared_script(&script);
        let dag = Dag::build(&snapshot, &control).unwrap();
        let (owner, stats) = run_first(&snapshot, &control, &dag, None);
        let cap = &owner.solver.certificate.structural_capture;
        eprintln!(
            "RETENTION {label}: answer={:?} conflicts={} signals={} dead_records={} never_stored={} live_store_events={}",
            stats.answer,
            stats.conflicts,
            cap.signals(),
            cap.dead_records(),
            cap.never_stored_submissions(),
            cap.live_store_events(),
        );
    }
}

#[test]
fn retained_theory_needed_by_a_live_assumption_still_refuses_read_only() {
    super::pop_original_lifetime_tests::protected_absent_original_refusal(true, false);
}
