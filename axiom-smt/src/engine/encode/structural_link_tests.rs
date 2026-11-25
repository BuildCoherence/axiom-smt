use super::super::structural_capture::{IntroductionRecipe, TransientLinkTarget};
use super::structural_capture_tests::rebuild_owned_introductions;
use super::*;
use crate::engine::sat::retained::CheckedOccurrenceSource;

#[derive(Debug)]
struct CensusOcc {
    unit: bool,
    binary: bool,
    long: bool,
    role: u8,
    artifact: crate::engine::artifact::ArtifactId,
    raw: Vec<Lit>,
}

impl CensusOcc {
    fn kind(&self) -> &'static str {
        if self.unit {
            "Unit"
        } else if self.binary {
            "Binary"
        } else if self.long {
            "Long"
        } else {
            "Reason"
        }
    }
}

#[derive(Debug)]
struct StoredLink {
    artifact: crate::engine::artifact::ArtifactId,
    record: usize,
    clause: Option<Box<[Lit]>>,
    unit: Option<Lit>,
}

impl StoredLink {
    fn body(&self) -> &[Lit] {
        match &self.clause {
            Some(body) => body.as_ref(),
            None => std::slice::from_ref(self.unit.as_ref().unwrap()),
        }
    }
}

fn same_body(a: &[Lit], b: &[Lit]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut a = a.to_vec();
    let mut b = b.to_vec();
    a.sort_unstable();
    b.sort_unstable();
    a == b
}

fn census_resolves(census: &[CensusOcc], link: &StoredLink) -> Option<usize> {
    census
        .iter()
        .position(|occ| occ.artifact == link.artifact && same_body(&occ.raw, link.body()))
}

fn run_link_check(script: &str) -> (Vec<StoredLink>, Vec<CensusOcc>, usize) {
    let (_session, snapshot, control) = prepared_script(script);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = checked_producer_with_retention::<crate::engine::retained::RetainedTables>(
        &snapshot, &control, &dag,
    );
    encoder.encode(&control).expect("real encode accepted");
    encoder.assert_symmetry_breaking();
    encoder
        .assert_implied_equalities()
        .expect("implied equalities admitted");
    encoder.bind_certificate_nodes();
    let mut assumptions = encoder.solver.certificate.activation_prefix();
    assumptions.extend(encoder.assumption_lits());
    encoder.solver.solve(&assumptions, &mut || false);
    let census: Vec<CensusOcc> = {
        let cm = encoder
            .solver
            .certificate
            .current_map
            .as_ref()
            .expect("current map bound");
        let transaction = cm.transaction().clone();
        let mut census = encoder
            .solver
            .checked_census_for_test(&snapshot, &transaction, &control)
            .expect("census read");
        (0..census.len())
            .map(|i| {
                let occurrence = census.occurrence(i).unwrap();
                let source = census.source(&occurrence).unwrap();
                let emission = census.emission(&occurrence).unwrap();
                CensusOcc {
                    unit: matches!(source, CheckedOccurrenceSource::Unit { .. }),
                    binary: matches!(source, CheckedOccurrenceSource::Binary { .. }),
                    long: matches!(source, CheckedOccurrenceSource::Long { .. }),
                    role: match source {
                        CheckedOccurrenceSource::Unit { role, .. }
                        | CheckedOccurrenceSource::Long { role, .. } => role,
                        _ => 0,
                    },
                    artifact: emission.artifact(),
                    raw: emission.raw().to_vec(),
                }
            })
            .collect()
    };
    let links: Vec<StoredLink> = encoder
        .solver
        .certificate
        .structural_capture
        .links()
        .iter()
        .map(|link| match &link.target {
            TransientLinkTarget::Clause(body) => StoredLink {
                artifact: link.artifact,
                record: link.record,
                clause: Some(body.clone()),
                unit: None,
            },
            TransientLinkTarget::RootUnit(unit) => StoredLink {
                artifact: link.artifact,
                record: link.record,
                clause: None,
                unit: Some(*unit),
            },
        })
        .collect();
    let introductions = rebuild_owned_introductions::<sat::certificate::NoLrat>(
        &snapshot,
        &encoder.solver.certificate.structural_capture,
        UnsatEvidenceLevel::Lemma,
    );
    (links, census, introductions)
}

fn assert_resolves<'a>(
    links: &'a [StoredLink],
    census: &[CensusOcc],
    introductions: usize,
    body: &[Lit],
    kind: &'static str,
) -> &'a StoredLink {
    let link = links
        .iter()
        .find(|link| {
            link.clause
                .as_ref()
                .is_some_and(|stored| same_body(stored, body))
        })
        .unwrap_or_else(|| panic!("no clause link for body {body:?}; links {links:?}"));
    assert!(
        link.record < introductions,
        "link names record {} but only {introductions} introductions re-derive",
        link.record
    );
    let stored = census_resolves(census, link).unwrap_or_else(|| {
        panic!(
            "store kept id {:?} with body {body:?} but the census has no matching occurrence; census {census:?}",
            link.artifact
        )
    });
    assert_eq!(
        census[stored].kind(),
        kind,
        "store for body {body:?} resolved to a {} occurrence, expected {kind}",
        census[stored].kind()
    );
    link
}

fn recipe_name(recipe: &IntroductionRecipe) -> &'static str {
    match recipe {
        IntroductionRecipe::Theory(_) => "Theory",
        IntroductionRecipe::TrustedLearned { .. } => "TrustedLearned",
        IntroductionRecipe::Root { .. } => "Root",
        IntroductionRecipe::Scope { .. } => "Scope",
        IntroductionRecipe::Definition { .. } => "Definition",
        IntroductionRecipe::DefaultEncoding { .. } => "DefaultEncoding",
        IntroductionRecipe::Delete { .. } => "Delete",
        IntroductionRecipe::Final { .. } => "Final",
        _ => "Other",
    }
}

struct LinkReadback {
    answer: SolveResult,
    conflicts: u64,
    learned: u64,
    steered: Option<(crate::engine::artifact::ArtifactId, Vec<Lit>)>,
    links: Vec<StoredLink>,
    intro_kinds: Vec<String>,
    intro_learned_sizes: Vec<Option<usize>>,
    accepted_records: Vec<bool>,
    introductions: usize,
    owned: Vec<crate::engine::artifact::ArtifactId>,
    census: Vec<CensusOcc>,
}

fn declared_literal(dag: &Dag, snapshot: &QuerySnapshot, name: &str) -> u32 {
    (0..dag.len() as u32)
        .find(|&id| {
            matches!(dag.node(id).operator,
                Operator::Apply(decl) if snapshot.declaration(decl).unwrap().name == name)
        })
        .unwrap()
}

fn run_second_check_link(first: &str, second: &str, implied: bool) -> LinkReadback {
    run_second_check_link_steered(first, second, implied, None)
}

fn run_second_check_link_steered(
    first: &str,
    second: &str,
    implied: bool,
    steer: Option<Vec<&'static str>>,
) -> LinkReadback {
    let (mut session, snapshot, control) = prepared_script(first);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = checked_producer_with_retention::<crate::engine::retained::RetainedTables>(
        &snapshot, &control, &dag,
    );
    encoder.encode(&control).expect("real encode accepted");
    encoder.assert_symmetry_breaking();
    if implied {
        encoder
            .assert_implied_equalities()
            .expect("implied equalities admitted");
    }
    assert!(
        encoder.solver.certificate.ready_for_search(),
        "check 1 ready for search"
    );
    encoder.bind_certificate_nodes();
    let steered = if let Some(names) = steer {
        let lits: Vec<Lit> = names
            .iter()
            .map(|name| encoder.lit(declared_literal(&dag, &snapshot, name)))
            .collect();
        let activation = encoder.solver.certificate.activation_prefix();
        let learned = encoder.solver.learn_decisions_for_test(&activation, &lits);
        Some((learned, lits))
    } else {
        None
    };
    let mut assumptions = encoder.solver.certificate.activation_prefix();
    assumptions.extend(encoder.assumption_lits());
    let answer = encoder.solver.solve(&assumptions, &mut || false);
    let (conflicts, learned) = {
        let stats = encoder.solver.stats();
        (stats.conflicts, stats.learned_clauses)
    };
    let true_lit = encoder.true_lit;
    let solver = encoder.engine.0.solver;
    let owner = crate::engine::retained::RetainedEngine::from_solver(solver, true_lit);

    let (snapshot2, _control2) = append_prepared(&mut session, second);
    assert!(snapshot2.scope().is_live(), "second check scope is live");
    let (detached, _old_certificate) = owner
        .detach_for_check(&snapshot2, &control)
        .expect("detach seals the capture into the carrier");
    let mut next = RetainedCheckingCertificate::with_level(&snapshot2, UnsatEvidenceLevel::Lemma);
    next.control = Some(&control);
    let attached = detached
        .attach(next, &snapshot2, &control)
        .expect("attach accepts the fresh checking certificate");
    let mut purged = attached
        .purge(&snapshot2, &control)
        .expect("purge accepts the checking certificate");

    let graph = purged
        .structural_capture()
        .expect("capture survives in the carrier")
        .graph();
    let links: Vec<StoredLink> = graph
        .links()
        .iter()
        .map(|link| match &link.target {
            TransientLinkTarget::Clause(body) => StoredLink {
                artifact: link.artifact,
                record: link.record,
                clause: Some(body.clone()),
                unit: None,
            },
            TransientLinkTarget::RootUnit(unit) => StoredLink {
                artifact: link.artifact,
                record: link.record,
                clause: None,
                unit: Some(*unit),
            },
        })
        .collect();
    let intro_kinds: Vec<String> = graph
        .introductions()
        .iter()
        .map(|recipe| recipe_name(recipe).to_owned())
        .collect();
    let intro_learned_sizes = graph
        .introductions()
        .iter()
        .map(|recipe| match recipe {
            IntroductionRecipe::TrustedLearned { clause, .. } => Some(clause.len()),
            _ => None,
        })
        .collect();
    let accepted_records = (0..graph.introductions().len())
        .map(|record| graph.step_of_record(record).is_some())
        .collect();
    let introductions = rebuild_owned_introductions::<sat::certificate::NoLrat>(
        &snapshot,
        graph,
        UnsatEvidenceLevel::Lemma,
    );
    let owned: Vec<crate::engine::artifact::ArtifactId> = graph
        .artifacts()
        .iter()
        .map(|artifact| artifact.id)
        .collect();

    let capture = purged.take_structural_capture_for_test().unwrap();
    let mut solver = purged.into_solver_for_test();
    solver
        .bind_certificate_map(&snapshot2)
        .expect("bind_certificate_map accepts the fresh certificate");
    let mut census = solver
        .checked_occurrences(&snapshot2)
        .expect("the occurrence census enumerates the survivors");
    structural_capture_tests::replay_approval_tests::accept_census_atoms(
        &mut census,
        &capture,
        &snapshot2,
    );
    let mut census_occ: Vec<CensusOcc> = Vec::new();
    for ordinal in 0..census.len() {
        let occurrence = census.occurrence(ordinal).unwrap();
        if !census.administrative_for_test(&occurrence) {
            let source = census.source(&occurrence).unwrap();
            let emission = census.emission(&occurrence).unwrap();
            census_occ.push(CensusOcc {
                unit: matches!(source, CheckedOccurrenceSource::Unit { .. }),
                binary: matches!(source, CheckedOccurrenceSource::Binary { .. }),
                long: matches!(source, CheckedOccurrenceSource::Long { .. }),
                role: match source {
                    CheckedOccurrenceSource::Unit { role, .. }
                    | CheckedOccurrenceSource::Long { role, .. } => role,
                    _ => 0,
                },
                artifact: emission.artifact(),
                raw: emission.raw().to_vec(),
            });
            let semantic = emission.semantic().to_vec();
            census.certificate().raw_pending = Some(semantic);
        }
        census
            .approve(occurrence)
            .expect("every occurrence approves in the second check");
    }
    let completion = census.seal_retirement().expect("seal_retirement accepts");
    solver
        .retire_after_replay(&snapshot2, &control, completion)
        .expect("retire_after_replay retires the first check");

    LinkReadback {
        answer,
        conflicts,
        learned,
        steered,
        links,
        intro_kinds,
        intro_learned_sizes,
        accepted_records,
        introductions,
        owned,
        census: census_occ,
    }
}
type FullRetainedCertificate<'a> =
    CheckingCertificate<'a, sat::certificate::ProofIds, crate::engine::retained::RetainedTables>;

fn full_retained_producer<'a>(
    snapshot: &'a QuerySnapshot,
    dag: &'a Dag,
) -> Encoder<'a, FullRetainedCertificate<'a>> {
    let certificate = FullRetainedCertificate::with_level(snapshot, UnsatEvidenceLevel::Full);
    Encoder::new_with_certificate(snapshot, dag, certificate)
        .unwrap_or_else(|certificate| panic!("{:?}", certificate.failure))
}

#[test]
fn retained_transient_link_rup_policy() {
    let (mut _session, snapshot, control) = prepared_script(CACHED_EXPLANATION);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = full_retained_producer(&snapshot, &dag);
    encoder.encode(&control).expect("real encode accepted");
    encoder.assert_symmetry_breaking();
    encoder
        .assert_implied_equalities()
        .expect("implied equalities admitted");
    encoder.bind_certificate_nodes();
    let mut assumptions = encoder.solver.certificate.activation_prefix();
    assumptions.extend(encoder.assumption_lits());
    let answer = encoder.solver.solve(&assumptions, &mut || false);
    let learned = encoder.solver.stats().learned_clauses;
    assert_eq!(answer, SolveResult::Unsat, "the RUP search finishes Unsats");
    assert!(learned >= 1, "the search learned {learned} clause(s)");
    let certificate = &encoder.solver.certificate;
    assert!(
        !certificate.failed.get(),
        "the RUP certificate is not failed"
    );
    assert!(
        certificate.structural_capture.links().is_empty(),
        "links empty under the RUP policy"
    );
    assert!(
        certificate.structural_capture.pending_links().is_empty(),
        "the pending list is empty under the RUP policy"
    );
}

const CACHED_EXPLANATION: &str = "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-fun f (U) U)(declare-fun g (U) U)(define-fun ab () Bool (= a b))(define-fun bc () Bool (= b c))(assert (not (and (= (f a) (f c)) (= (g a) (g c)))))(check-sat-assuming (ab bc))";

const UNCACHED_EXPLANATION: &str = "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-fun f (U) U)(declare-fun r () Bool)(declare-fun h (Bool) U)(declare-const d U)(assert (= (h r) d))(define-fun ab () Bool (= a b))(define-fun bc () Bool (= b c))(assert (or (not (= (f a) (f c))) r))(check-sat-assuming (ab bc (not r)))";

#[test]
fn retained_transient_link_cached_explanation() {
    let (links, census, introductions) = run_link_check(CACHED_EXPLANATION);
    let stored = census
        .iter()
        .find(|occ| occ.long && occ.role == 1)
        .expect("a cached explanation long clause was stored");
    assert_resolves(&links, &census, introductions, &stored.raw, "Long");
}

#[test]
fn retained_transient_link_uncached_explanation() {
    let (links, census, introductions) = run_link_check(UNCACHED_EXPLANATION);
    let stored = census
        .iter()
        .find(|occ| occ.long && occ.role == 2)
        .expect("an uncached explanation long clause was stored");
    assert_resolves(&links, &census, introductions, &stored.raw, "Long");
}

#[test]
fn retained_transient_link_cached_theory_conflict() {
    let readback = run_second_check_link(CACHED_EXPLANATION, "(check-sat)", true);
    let theory: Vec<&StoredLink> = readback
        .links
        .iter()
        .filter(|link| {
            readback
                .intro_kinds
                .get(link.record)
                .is_some_and(|kind| kind == "Theory")
        })
        .collect();
    assert_eq!(theory.len(), 2, "two cached theory conflict links");
    assert_eq!(
        theory[0].artifact, theory[1].artifact,
        "both cached theory conflict links name the same stored artifact"
    );
    for link in &theory {
        assert!(
            link.clause.is_some(),
            "the cached theory conflict is a Clause link (body {:?})",
            link.body()
        );
        assert_eq!(
            readback.intro_kinds.get(link.record).map(String::as_str),
            Some("Theory"),
            "record {} is a Theory introduction",
            link.record
        );
        assert!(
            link.record < readback.introductions,
            "record {} is re-accepted by a fresh checker ({} re-derived)",
            link.record,
            readback.introductions
        );
        assert!(
            readback.owned.contains(&link.artifact),
            "stored id {:?} is owned by the capture (owned={:?})",
            link.artifact,
            readback.owned
        );
        assert!(
            !link.artifact.is_local(),
            "stored id {:?} is not an intrinsic local id",
            link.artifact
        );
    }
}

#[test]
fn retained_transient_link_learned_long() {
    let readback = run_second_check_link(CACHED_EXPLANATION, "(check-sat)", true);
    let learned: Vec<&StoredLink> = readback
        .links
        .iter()
        .filter(|link| {
            readback
                .intro_kinds
                .get(link.record)
                .is_some_and(|kind| kind == "TrustedLearned")
        })
        .collect();
    assert_eq!(learned.len(), 1, "one learned clause link");
    let link = learned[0];
    assert!(
        link.clause.as_deref().is_some_and(|body| body.len() >= 3),
        "the learned clause is a long Clause link (body {:?})",
        link.body()
    );
    assert_eq!(
        readback.intro_kinds.get(link.record).map(String::as_str),
        Some("TrustedLearned"),
        "record {} is a TrustedLearned introduction",
        link.record
    );
    assert!(
        link.record < readback.introductions,
        "record {} is re-accepted by a fresh checker ({} re-derived)",
        link.record,
        readback.introductions
    );
    assert!(
        readback.owned.contains(&link.artifact),
        "stored id {:?} is owned by the capture (owned={:?})",
        link.artifact,
        readback.owned
    );
    assert!(
        !link.artifact.is_local(),
        "stored id {:?} is not an intrinsic local id",
        link.artifact
    );
}

fn assert_surviving_learned<'a>(
    readback: &'a LinkReadback,
    semantic: &[Lit],
    physical_kind: &'static str,
) -> &'a StoredLink {
    let learned: Vec<&StoredLink> = readback
        .links
        .iter()
        .filter(|link| {
            readback
                .intro_kinds
                .get(link.record)
                .is_some_and(|k| k == "TrustedLearned")
        })
        .collect();
    assert_eq!(
        learned.len(),
        1,
        "exactly one learned clause link; links {:?}",
        readback.links
    );
    let link = learned[0];
    let body = link.body();
    assert_eq!(
        body.len(),
        semantic.len() + 1,
        "one scope-selector guard: body={body:?} semantic={semantic:?} steered={:?}",
        readback.steered
    );
    assert_eq!(
        readback.intro_learned_sizes[link.record],
        Some(semantic.len())
    );
    assert!(readback.accepted_records[link.record]);
    assert_eq!(link.artifact, readback.steered.as_ref().unwrap().0);
    assert!(
        link.clause.is_some(),
        "the learned clause is a Clause link (body {:?})",
        body
    );
    for &lit in semantic {
        assert!(
            body.contains(&lit),
            "the learned clause body {:?} carries the semantic literal {lit:?}",
            body
        );
    }
    assert_eq!(
        readback.intro_kinds.get(link.record).map(String::as_str),
        Some("TrustedLearned"),
        "record {} is a TrustedLearned introduction",
        link.record
    );
    assert!(
        link.record < readback.introductions,
        "record {} is re-accepted by a fresh checker ({} re-derived)",
        link.record,
        readback.introductions
    );
    assert!(
        readback.owned.contains(&link.artifact),
        "stored id {:?} is owned by the capture (owned={:?})",
        link.artifact,
        readback.owned
    );
    assert!(
        !link.artifact.is_local(),
        "stored id {:?} is not an intrinsic local id",
        link.artifact
    );
    let stored = readback
        .census
        .iter()
        .position(|occ| occ.artifact == link.artifact && same_body(&occ.raw, link.body()))
        .unwrap_or_else(|| {
            panic!(
                "census has no occurrence for link id {:?} body {:?}; census {:?}",
                link.artifact,
                link.body(),
                readback.census
            )
        });
    assert_eq!(
        readback.census[stored].kind(),
        physical_kind,
        "census occurrence for the learned clause is {} (census {:?}), expected {physical_kind}",
        readback.census[stored].kind(),
        readback.census
    );
    link
}

#[test]
fn retained_transient_link_learned_unit() {
    // The persistent scope selector remains a lower-level literal during conflict analysis.
    let first = "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert (or (not p) q))(assert (or (not p) (not q)))(check-sat)";
    let readback = run_second_check_link_steered(first, "(check-sat)", false, Some(vec!["p"]));
    assert!(
        matches!(readback.answer, SolveResult::Sat),
        "the first check is satisfiable: {:?}",
        readback.answer
    );
    assert!(
        readback.conflicts >= 1 && readback.learned >= 1,
        "the steered conflict learned a clause: conflicts={} learned={}",
        readback.conflicts,
        readback.learned
    );
    let (learned, lits) = readback
        .steered
        .as_ref()
        .expect("the harness steered the learner");
    assert!(
        !learned.is_local(),
        "the steered learner stored a registry id: {learned:?}"
    );
    assert_surviving_learned(&readback, &[!lits[0]], "Binary");
}

#[test]
fn retained_transient_link_learned_binary() {
    let first = "(set-logic QF_UF)(declare-const a Bool)(declare-const b Bool)(declare-const p Bool)(assert (or p (not a) (not b)))(assert (or (not p) (not a) (not b)))(check-sat)";
    let readback = run_second_check_link_steered(first, "(check-sat)", false, Some(vec!["a", "b"]));
    assert_eq!(readback.answer, SolveResult::Sat);
    assert!(readback.conflicts >= 1 && readback.learned >= 1);
    let (_, lits) = readback.steered.as_ref().unwrap();
    assert_surviving_learned(&readback, &[!lits[0], !lits[1]], "Long");
}

#[test]
fn retained_transient_link_learned_long_persistent() {
    let first = "(set-logic QF_UF)(declare-const a Bool)(declare-const b Bool)(declare-const c Bool)(declare-const p Bool)(assert (or p (not a) (not b) (not c)))(assert (or (not p) (not a) (not b) (not c)))(check-sat)";
    let readback =
        run_second_check_link_steered(first, "(check-sat)", false, Some(vec!["a", "b", "c"]));
    assert_eq!(readback.answer, SolveResult::Sat);
    assert!(readback.conflicts >= 1 && readback.learned >= 1);
    let (_, lits) = readback.steered.as_ref().unwrap();
    assert_surviving_learned(&readback, &[!lits[0], !lits[1], !lits[2]], "Long");
}
