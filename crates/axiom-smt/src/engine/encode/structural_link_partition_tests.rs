// Partition test of the structural capture.
//
// After a retained check, the next check's census enumerates every clause
// occurrence the SAT core kept (units, binary edges, long clauses, trail
// reasons). The claim under test: every occurrence resolves to at least one
// class of record in the first check's sealed capture, using only the
// capture's own tables and the census record — the resolver never asks the
// live solver or the registry which record a clause came from.
//
// Classes, tried in this fixed order, most specific record first so an exact
// clause record is not shadowed by a broader coverage class:
//
//   1 administrative — the census's own flag (`administrative` record field);
//      no capture record is compared.
//   2 inserted clause, exact id — a `CapturedClause` with
//      `artifact == occurrence artifact` and equal body.
//   3 inserted clause, local form — a binary or long occurrence stored under
//      `ArtifactId::LOCAL`; a `CapturedClause` with equal body and artifact
//      `ArtifactId::LOCAL` or the capture's `local_context`. The gate excludes
//      units and reasons: their local bodies are check bookkeeping, and letting
//      them match clause records would shadow the normalization class.
//   4 normalization — a captured `RootNormalization` event whose outcome is
//      `Simplified(id)` with `id` matching the occurrence artifact (exact, or
//      the class-3 local-form rule for a binary/long occurrence) and equal
//      output body.
//   5 transient link — a `CapturedTransientLink` with equal artifact and equal
//      stored body (`Clause` target: same literal set; `RootUnit` target:
//      `raw == [unit]`).
//   6 root consequence — a trail-reason or unit occurrence: a class 2-5 record
//      carries the occurrence's raw body and its artifact A is covered by the
//      occurrence artifact J: A == J, or A is local, or J's owned ancestry in
//      the capture's `artifacts` table contains A.
// Body space: every capture record and the census `raw` hold raw SAT literals
// (scope guards where the store keeps them), so every class compares sets in
// the raw space.

use super::*;
use crate::engine::encode::structural_capture::{
    CaptureStorage, IntroductionRecipe, TransientLinkTarget,
};
use crate::engine::sat::certificate::RootNormalizationOutcome;
use crate::engine::sat::retained::CheckedOccurrenceSource;

// ------------------------------------------------------------- census side

#[derive(Debug)]
struct Occ {
    source: CheckedOccurrenceSource,
    artifact: ArtifactId,
    raw: Vec<Lit>,
    administrative: bool,
}

impl Occ {
    fn is_unit(&self) -> bool {
        matches!(self.source, CheckedOccurrenceSource::Unit { .. })
    }
    fn is_binary(&self) -> bool {
        matches!(self.source, CheckedOccurrenceSource::Binary { .. })
    }
    fn is_long(&self) -> bool {
        matches!(self.source, CheckedOccurrenceSource::Long { .. })
    }
    fn is_reason(&self) -> bool {
        matches!(self.source, CheckedOccurrenceSource::Reason { .. })
    }
    /// Row label for the source x class table.
    fn kind(&self) -> &'static str {
        if self.is_unit() {
            "unit"
        } else if self.is_binary() {
            "binary"
        } else if self.is_long() {
            "long"
        } else {
            "reason"
        }
    }
    fn kind_index(&self) -> usize {
        match self.kind() {
            "unit" => 0,
            "binary" => 1,
            "long" => 2,
            _ => 3,
        }
    }
}

// -------------------------------------------------------- capture side

#[derive(Clone, Debug)]
enum LinkBody {
    Clause(Vec<Lit>),
    RootUnit(Lit),
}

impl LinkBody {
    fn as_lits(&self) -> Vec<Lit> {
        match self {
            LinkBody::Clause(lits) => lits.clone(),
            LinkBody::RootUnit(unit) => vec![*unit],
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum NormOutcome {
    Simplified(ArtifactId),
    Tautology,
    Satisfied(Lit),
}

#[derive(Debug)]
struct CapClause {
    artifact: ArtifactId,
    body: Option<Vec<Lit>>,
}

#[derive(Debug)]
struct CapLink {
    artifact: ArtifactId,
    body: LinkBody,
}

#[derive(Debug)]
struct CapNorm {
    source: Vec<Lit>,
    output: Vec<Lit>,
    outcome: NormOutcome,
}

#[derive(Debug)]
struct CapArtifact {
    id: ArtifactId,
    ancestors: Vec<ArtifactId>,
}

/// Owned copy of the sealed capture's tables, everything the resolver may use.
struct Cap {
    local_context: Option<ArtifactId>,
    clauses: Vec<CapClause>,
    links: Vec<CapLink>,
    norms: Vec<CapNorm>,
    artifacts: Vec<CapArtifact>,
}

impl Cap {
    fn from_graph(graph: &crate::engine::encode::structural_capture::StructuralCapture) -> Self {
        let introductions = graph.introductions();
        let clauses = graph
            .clauses()
            .iter()
            .map(|clause| CapClause {
                artifact: clause.artifact,
                body: introductions
                    .get(clause.record)
                    .and_then(|recipe| recipe_body(recipe, clause.ordinal)),
            })
            .collect();
        let links = graph
            .links()
            .iter()
            .map(|link| CapLink {
                artifact: link.artifact,
                body: match &link.target {
                    TransientLinkTarget::Clause(body) => LinkBody::Clause(body.to_vec()),
                    TransientLinkTarget::RootUnit(unit) => LinkBody::RootUnit(*unit),
                },
            })
            .collect();
        let norms = graph
            .normalizations()
            .iter()
            .map(|event| CapNorm {
                source: event.source.to_vec(),
                output: event.output.to_vec(),
                outcome: match event.outcome {
                    RootNormalizationOutcome::Simplified(id) => NormOutcome::Simplified(id),
                    RootNormalizationOutcome::Tautology => NormOutcome::Tautology,
                    RootNormalizationOutcome::Satisfied(lit) => NormOutcome::Satisfied(lit),
                },
            })
            .collect();
        let artifacts = graph
            .artifacts()
            .iter()
            .map(|artifact| CapArtifact {
                id: artifact.id,
                ancestors: artifact.ancestry.node_ids().collect(),
            })
            .collect();
        let local_context = graph.record_counts().local_context;
        Cap {
            local_context,
            clauses,
            links,
            norms,
            artifacts,
        }
    }
}

/// The raw body an inserted-clause record names, from its introduction recipe.
fn recipe_body(recipe: &IntroductionRecipe, ordinal: u32) -> Option<Vec<Lit>> {
    let body: &[Lit] = match recipe {
        IntroductionRecipe::Root { clauses, .. }
        | IntroductionRecipe::TermIte { clauses, .. }
        | IntroductionRecipe::Proxy { clauses, .. }
        | IntroductionRecipe::Definition { clauses, .. }
        | IntroductionRecipe::DefaultEncoding { clauses, .. } => clauses.get(ordinal as usize)?,
        IntroductionRecipe::ImpliedEquality { clause, .. } => clause,
        _ => return None,
    };
    Some(body.to_vec())
}

// --------------------------------------------------------------- resolver

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Class {
    Administrative,
    ClauseExact,
    ClauseLocal,
    Normalization,
    TransientLink,
    RootConsequence,
}

impl Class {
    fn name(self) -> &'static str {
        match self {
            Class::Administrative => "1-administrative",
            Class::ClauseExact => "2-clause-exact",
            Class::ClauseLocal => "3-clause-local",
            Class::Normalization => "4-normalization",
            Class::TransientLink => "5-transient-link",
            Class::RootConsequence => "6-root-consequence",
        }
    }
    /// Column in the source x class table: 0-5 are the six classes, 6 is UNRESOLVED.
    fn column(self) -> usize {
        match self {
            Class::Administrative => 0,
            Class::ClauseExact => 1,
            Class::ClauseLocal => 2,
            Class::Normalization => 3,
            Class::TransientLink => 4,
            Class::RootConsequence => 5,
        }
    }
}

/// Resolver mutants: each dropped class shows the test can fail.
#[derive(Clone, Copy)]
struct Mutants {
    clause_local: bool,
    transient_link: bool,
    root_consequence: bool,
    /// r4: class 3 (and the class 4 id-match local arm) is allowed for units.
    local_for_units: bool,
}

const FULL: Mutants = Mutants {
    clause_local: true,
    transient_link: true,
    root_consequence: true,
    local_for_units: false,
};

/// Which class-6 arm covered the record: 0 = A == J, 1 = A local, 2 = ancestry.
#[derive(Clone, Copy)]
struct Hit {
    class: Class,
    /// Table index of the matching record: 0 = clauses, 1 = norms, 2 = links.
    table: usize,
    record: usize,
    arm: Option<usize>,
}

/// For every class 2-5 record with body == `raw`, the record's artifact, so
/// class 6 can test coverage against the occurrence artifact.
fn root_candidates<'a>(
    cap: &'a Cap,
    raw: &'a [Lit],
) -> impl Iterator<Item = (usize, usize, ArtifactId)> + 'a {
    cap.clauses
        .iter()
        .enumerate()
        .filter(move |(_, clause)| {
            clause
                .body
                .as_ref()
                .is_some_and(|body| same_body(body, raw))
        })
        .map(move |(i, clause)| (0, i, clause.artifact))
        .chain(
            cap.norms
                .iter()
                .enumerate()
                .filter(|(_, norm)| same_body(&norm.output, raw))
                .map(|(i, norm)| (1, i, norm.record_artifact())),
        )
        .chain(
            cap.links
                .iter()
                .enumerate()
                .map(move |(i, link)| (2, i, link.artifact)),
        )
}

impl CapNorm {
    /// The artifact a `Simplified` record is keyed by; `Satisfied`/`Tautology`
    /// records name no stored id, so they never serve class 6.
    fn record_artifact(&self) -> ArtifactId {
        match self.outcome {
            NormOutcome::Simplified(id) => id,
            _ => ArtifactId::LOCAL,
        }
    }
    fn serves_root(&self) -> bool {
        matches!(self.outcome, NormOutcome::Simplified(_))
    }
}

struct Resolution {
    first: Option<Class>,
    hits: Vec<Hit>,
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

fn resolve(occ: &Occ, cap: &Cap, muts: &Mutants) -> Resolution {
    let mut hits: Vec<Hit> = Vec::new();
    let local_gate = occ.artifact.is_local()
        && if muts.local_for_units {
            occ.is_unit() || occ.is_binary() || occ.is_long()
        } else {
            occ.is_binary() || occ.is_long()
        };
    let id_local =
        |id: ArtifactId| id.is_local() || id == cap.local_context.unwrap_or(ArtifactId::LOCAL);

    // Class 1: administrative — the census's own flag.
    if occ.administrative {
        hits.push(Hit {
            class: Class::Administrative,
            table: 3,
            record: usize::MAX,
            arm: None,
        });
    }

    // Class 2: inserted clause, exact id — artifact and body in raw space.
    for (i, clause) in cap.clauses.iter().enumerate() {
        if clause.artifact == occ.artifact
            && clause
                .body
                .as_ref()
                .is_some_and(|body| same_body(body, &occ.raw))
        {
            hits.push(Hit {
                class: Class::ClauseExact,
                table: 0,
                record: i,
                arm: None,
            });
        }
    }

    // Class 3: inserted clause, local form.
    if muts.clause_local && local_gate {
        for (i, clause) in cap.clauses.iter().enumerate() {
            if id_local(clause.artifact)
                && clause
                    .body
                    .as_ref()
                    .is_some_and(|body| same_body(body, &occ.raw))
            {
                hits.push(Hit {
                    class: Class::ClauseLocal,
                    table: 0,
                    record: i,
                    arm: None,
                });
            }
        }
    }

    // Class 4: normalization — Simplified(id) with matching id and output body.
    for (i, norm) in cap.norms.iter().enumerate() {
        if let NormOutcome::Simplified(id) = norm.outcome {
            let id_ok = occ.artifact == id || (local_gate && id_local(id));
            if id_ok && same_body(&norm.output, &occ.raw) {
                hits.push(Hit {
                    class: Class::Normalization,
                    table: 1,
                    record: i,
                    arm: None,
                });
            }
        }
    }

    // Class 5: transient link — artifact and stored body.
    if muts.transient_link {
        for (i, link) in cap.links.iter().enumerate() {
            let body = link.body.as_lits();
            if link.artifact == occ.artifact && same_body(&body, &occ.raw) {
                hits.push(Hit {
                    class: Class::TransientLink,
                    table: 2,
                    record: i,
                    arm: None,
                });
            }
        }
    }

    // Class 6: root consequence — a class 2-5 record carries the source body
    // and its artifact A is covered by the occurrence artifact J.
    if muts.root_consequence && (occ.is_reason() || occ.is_unit()) {
        for (table, record, artifact) in root_candidates(cap, &occ.raw) {
            if table == 1 && !cap.norms.get(record).is_some_and(CapNorm::serves_root) {
                continue;
            }
            let j = occ.artifact;
            if artifact == j {
                hits.push(Hit {
                    class: Class::RootConsequence,
                    table,
                    record,
                    arm: Some(0),
                });
            } else if artifact.is_local() {
                hits.push(Hit {
                    class: Class::RootConsequence,
                    table,
                    record,
                    arm: Some(1),
                });
            } else if cap
                .artifacts
                .iter()
                .find(|owned| owned.id == j)
                .is_some_and(|owned| owned.ancestors.contains(&artifact))
            {
                hits.push(Hit {
                    class: Class::RootConsequence,
                    table,
                    record,
                    arm: Some(2),
                });
            }
        }
    }

    Resolution {
        first: hits.first().map(|hit| hit.class),
        hits,
    }
}

// ------------------------------------------------------------- reporting

struct Partition {
    /// [source kind 0..4][class column 0..6]; column 6 = UNRESOLVED.
    matrix: [[usize; 7]; 4],
    /// [first class column 0..6][later class column 0..6]: occurrences whose
    /// first class is the row and which also matched the later column.
    exclusivity: [[usize; 7]; 7],
    /// Class-6 arms across every occurrence where class 6 matched.
    arms: [usize; 3],
    /// Occurrence indices that resolved to no class, in census order.
    unresolved: Vec<usize>,
    /// Occurrences matching more than one class, in census order.
    multi: Vec<usize>,
    /// Capture records no occurrence resolved to: (clauses, norms, links).
    unmatched: (Vec<usize>, Vec<usize>, Vec<usize>),
}

fn partition(census: &[Occ], cap: &Cap, muts: &Mutants) -> Partition {
    let mut matrix = [[0usize; 7]; 4];
    let mut exclusivity = [[0usize; 7]; 7];
    let mut arms = [0usize; 3];
    let mut unresolved = Vec::new();
    let mut multi = Vec::new();
    let mut reached = (
        vec![false; cap.clauses.len()],
        vec![false; cap.norms.len()],
        vec![false; cap.links.len()],
    );
    for (index, occ) in census.iter().enumerate() {
        let resolution = resolve(occ, cap, muts);
        matrix[occ.kind_index()][resolution.first.map_or(6, |class| class.column())] += 1;
        if resolution.first.is_none() {
            unresolved.push(index);
        }
        {
            let mut classes: Vec<Class> = resolution.hits.iter().map(|hit| hit.class).collect();
            classes.sort_unstable();
            classes.dedup();
            if classes.len() > 1 {
                multi.push(index);
            }
        }
        {
            if let Some(first) = resolution.hits.first().map(|hit| hit.class) {
                let mut later: Vec<Class> =
                    resolution.hits[1..].iter().map(|hit| hit.class).collect();
                later.sort_unstable();
                later.dedup();
                for class in later {
                    exclusivity[first.column()][class.column()] += 1;
                }
            }
        }
        for (position, hit) in resolution.hits.iter().enumerate() {
            if position == 0 && hit.class != Class::Administrative {
                match hit.table {
                    0 => reached.0[hit.record] = true,
                    1 => reached.1[hit.record] = true,
                    _ => reached.2[hit.record] = true,
                }
            }
            if let Some(arm) = hit.arm {
                arms[arm] += 1;
            }
        }
    }
    let unmatched = (
        (0..cap.clauses.len()).filter(|&i| !reached.0[i]).collect(),
        (0..cap.norms.len()).filter(|&i| !reached.1[i]).collect(),
        (0..cap.links.len()).filter(|&i| !reached.2[i]).collect(),
    );
    Partition {
        matrix,
        exclusivity,
        arms,
        unresolved,
        multi,
        unmatched,
    }
}

/// The one report formatter: one occurrence with its hits and the records they
/// name, rendered only into assertion failure messages.
fn render_occurrence(occ: &Occ, cap: &Cap, resolution: &Resolution) -> String {
    let mut out = format!(
        "occ {} artifact={:?} raw={:?} administrative={} hits=[",
        occ.kind(),
        occ.artifact,
        occ.raw,
        occ.administrative
    );
    for (i, hit) in resolution.hits.iter().enumerate() {
        if i > 0 {
            out.push_str("; ");
        }
        let record = match hit.class {
            Class::Administrative => "census administrative flag".to_string(),
            _ => match hit.table {
                0 => format!(
                    "clause[{}] artifact={:?} body={:?}",
                    hit.record, cap.clauses[hit.record].artifact, cap.clauses[hit.record].body
                ),
                1 => format!(
                    "norm[{}] outcome={:?} source={:?} output={:?}",
                    hit.record,
                    cap.norms[hit.record].outcome,
                    cap.norms[hit.record].source,
                    cap.norms[hit.record].output
                ),
                _ => format!(
                    "link[{}] artifact={:?} body={:?}",
                    hit.record, cap.links[hit.record].artifact, cap.links[hit.record].body
                ),
            },
        };
        out.push_str(&format!("{} -> {}", hit.class.name(), record));
        if let Some(arm) = hit.arm {
            out.push_str(&format!(" arm={arm}"));
        }
    }
    out.push(']');
    out
}

// ------------------------------------------------------------ two checks

/// Drive the next check through the real retained owner moves (detach, attach
/// a fresh checking certificate, purge, bind, schedule, census); return the
/// owned census occurrences plus the first check's capture, from the carrier.
fn two_check<'a>(
    owner: RetainedEngine<RetainedCheckingCertificate<'a>>,
    session: &mut Session,
    second: &str,
    control: &'a CheckControl,
) -> (Vec<Occ>, Cap) {
    let (snapshot2, _control2) = append_prepared(session, second);
    assert!(snapshot2.scope().is_live());
    let (detached, _old_certificate) = owner
        .detach_for_check(&snapshot2, control)
        .expect("detach_for_check accepts the checking certificate");
    let counts_detach = *detached
        .structural_capture()
        .expect("capture sealed into the carrier")
        .counts();
    let mut next = RetainedCheckingCertificate::with_level(&snapshot2, UnsatEvidenceLevel::Lemma);
    next.control = Some(control);
    let attached = detached
        .attach(next, &snapshot2, control)
        .expect("attach accepts the fresh checking certificate");
    let carrier = attached
        .structural_capture()
        .expect("carrier survives attach");
    let counts_attach = *carrier.counts();
    assert_eq!(
        counts_attach, counts_detach,
        "carrier counts stable through attach"
    );
    let cap = Cap::from_graph(carrier.graph());
    assert_eq!(cap.clauses.len(), counts_attach.clauses);
    assert_eq!(cap.links.len(), counts_attach.links);
    assert_eq!(cap.norms.len(), counts_attach.normalizations);
    assert_eq!(cap.artifacts.len(), counts_attach.artifacts);
    assert_eq!(cap.local_context, counts_attach.local_context);
    let purged = attached
        .purge(&snapshot2, control)
        .expect("purge accepts the checking certificate");
    assert_eq!(
        *purged
            .structural_capture()
            .expect("carrier survives purge")
            .counts(),
        counts_attach,
    );
    let mut solver = purged.into_solver_for_test();
    solver
        .bind_certificate_map(&snapshot2)
        .expect("bind_certificate_map accepts the fresh certificate");
    let mut census = solver
        .checked_occurrences(&snapshot2)
        .expect("the occurrence census enumerates the survivors");
    let mut occurrences = Vec::new();
    for ordinal in 0..census.len() {
        let occurrence = census.occurrence(ordinal).unwrap();
        let source = census.source(&occurrence).unwrap();
        let emission = census.emission(&occurrence).unwrap();
        occurrences.push(Occ {
            source,
            artifact: emission.artifact(),
            raw: emission.raw().to_vec(),
            administrative: census.administrative_for_test(&occurrence),
        });
    }
    (occurrences, cap)
}

/// The dag id of the declared constant `name`.
fn constant_node(dag: &Dag, snapshot: &QuerySnapshot, name: &str) -> u32 {
    (0..dag.len() as u32)
        .find(|&id| {
            matches!(
                dag.node(id).operator,
                Operator::Apply(decl) if snapshot.declaration(decl).unwrap().name == name
            )
        })
        .unwrap_or_else(|| panic!("no declared constant {name}"))
}

// -------------------------------------------------------- combined fixture

// The combined fixture's first script, verbatim.
const COMBINED_FIRST: &str = concat!(
    "(set-logic QF_UF)",
    "(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-const x U)",
    "(define-fun n1 () Bool (= x c))",
    "(declare-sort V 0)(declare-const d V)(declare-const e V)(declare-const y V)(declare-const z V)",
    "(declare-fun f (V) V)",
    "(declare-const t Bool)(declare-const u Bool)(declare-const w Bool)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)",
    "(push 1)",
    "(assert (distinct a b c))",
    "(assert (or (= x a) (= x b) (= x c)))",
    "(assert (or n1 (= a a)))",
    "(assert (or (and (= d y) (= y e)) (and (= d z) (= z e))))",
    "(assert (or (not (= (f d) (f e))) t u))",
    "(assert (or (not (= (f d) (f e))) (not t) u))",
    "(assert (or (not p) q))",
    "(assert (or (not p) r))",
    "(assert (or (not q) (not r)))",
    "(push 1)",
    "(assert w)",
    "(check-sat)",
);

const COMBINED_POP_CHILD: &str = "(pop 1)(check-sat)";
const COMBINED_ASSUME_P: &str = "(pop 1)(check-sat-assuming (p))";

/// Run the first real check with the retained checking producer: encode,
/// preparation barriers, the steered learned clause, then the SAT answer.
fn combined_checked_owner<'a>(
    snapshot: &'a QuerySnapshot,
    control: &'a CheckControl,
    dag: &'a Dag,
) -> RetainedEngine<RetainedCheckingCertificate<'a>> {
    // Steering target: `p` from `(or (not p) q)` — assertion index 6.
    let or_not_p_q = dag.assertions[6];
    assert_eq!(dag.node(or_not_p_q).operator, Operator::Or);
    let not_p = dag.args(or_not_p_q)[0];
    assert_eq!(dag.node(not_p).operator, Operator::Not);
    let p = dag.args(not_p)[0];

    let mut encoder = checked_producer_with_retention::<RetainedTables>(snapshot, control, dag);
    encoder.encode(control).unwrap();
    assert!(
        encoder.assert_symmetry_breaking() > 0,
        "range-and-distinct orbit must emit symmetry clauses"
    );
    assert!(
        encoder.assert_implied_equalities().unwrap() > 0,
        "diamond must emit implied equalities"
    );
    assert!(encoder.solver.certificate.ready_for_search());
    encoder
        .solver
        .validate_artifact_admission(snapshot)
        .unwrap();
    encoder.candidate.validate_for(&encoder.solver).unwrap();
    encoder.bind_certificate_nodes();

    let activation = encoder.engine.solver.certificate.activation_prefix();
    let p_lit = encoder.lit(p);
    let learned = encoder.solver.learn_decision_for_test(&activation, p_lit);
    assert!(!learned.is_local());

    sat_owner(encoder, activation)
}

fn combined_driver(second: &str) -> (Vec<Occ>, Cap) {
    let (mut session, snapshot, control) = prepared_script(COMBINED_FIRST);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let owner = combined_checked_owner(&snapshot, &control, &dag);
    two_check(owner, &mut session, second, &control)
}

// ------------------------------------------------------ learned arities, satisfiable

// Steered decided-level conflicts learn one clause per decision variable, so
// the learned clause is `[not var]` logically; the scope guards the artifact
// join add set the stored arity: root chain -> unit, S1 -> binary, S1+S2 -> long.
const LEARNED_ARITIES_FIRST: &str = concat!(
    "(set-logic QF_UF)",
    "(declare-const m Bool)(declare-const n Bool)(declare-const o Bool)",
    "(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)",
    "(declare-const x Bool)(declare-const u Bool)(declare-const v Bool)(declare-const w Bool)",
    "(assert (or (not m) n))",
    "(assert (or (not m) o))",
    "(assert (or (not n) (not o)))",
    "(push 1)",
    "(assert (or (not p) q))",
    "(assert (or (not p) r))",
    "(assert (or (not q) (not r)))",
    "(assert (or (not x) u))",
    "(assert (or (not x) w))",
    "(push 1)",
    "(assert (or (not u) v))",
    "(assert (or (not v) (not w)))",
    "(check-sat)",
);

fn learned_arities_checked_owner<'a>(
    snapshot: &'a QuerySnapshot,
    control: &'a CheckControl,
    dag: &'a Dag,
) -> RetainedEngine<RetainedCheckingCertificate<'a>> {
    let mut encoder = checked_producer_with_retention::<RetainedTables>(snapshot, control, dag);
    encoder.encode(control).unwrap();
    encoder.assert_symmetry_breaking();
    encoder.assert_implied_equalities().unwrap();
    assert!(encoder.solver.certificate.ready_for_search());
    encoder
        .solver
        .validate_artifact_admission(snapshot)
        .unwrap();
    encoder.candidate.validate_for(&encoder.solver).unwrap();
    encoder.bind_certificate_nodes();

    let activation = encoder.engine.solver.certificate.activation_prefix();
    let m = encoder.lit(constant_node(dag, snapshot, "m"));
    let p = encoder.lit(constant_node(dag, snapshot, "p"));
    let x = encoder.lit(constant_node(dag, snapshot, "x"));
    encoder.solver.learn_decision_for_test(&activation, m);
    encoder.solver.learn_decision_for_test(&activation, p);
    encoder.solver.learn_decision_for_test(&activation, x);

    sat_owner(encoder, activation)
}

fn learned_arities_driver(second: &str) -> (Vec<Occ>, Cap) {
    let (mut session, snapshot, control) = prepared_script(LEARNED_ARITIES_FIRST);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let owner = learned_arities_checked_owner(&snapshot, &control, &dag);
    two_check(owner, &mut session, second, &control)
}

// ----------------------------------------------------------- guarded units

// Asserted units are stored guarded, so the root normalization events are
// reorder/guard `Simplified` plus the no-op `[true]`; genuine shortening and
// `Satisfied` are only reachable on the plain producer path (level-0 units).
const GUARDED_UNITS_FIRST: &str = concat!(
    "(set-logic QF_UF)",
    "(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)",
    "(declare-const a Bool)(declare-const b Bool)",
    "(assert p)",
    "(assert (or (not p) q))",
    "(assert (or (not p) a b))",
    "(assert (or p a))",
    "(push 1)",
    "(assert (or q b))",
    "(check-sat)",
);

fn guarded_units_checked_owner<'a>(
    snapshot: &'a QuerySnapshot,
    control: &'a CheckControl,
    dag: &'a Dag,
) -> RetainedEngine<RetainedCheckingCertificate<'a>> {
    let mut encoder = checked_producer_with_retention::<RetainedTables>(snapshot, control, dag);
    encoder.encode(control).unwrap();
    encoder.assert_symmetry_breaking();
    encoder.assert_implied_equalities().unwrap();
    assert!(encoder.solver.certificate.ready_for_search());
    encoder
        .solver
        .validate_artifact_admission(snapshot)
        .unwrap();
    encoder.candidate.validate_for(&encoder.solver).unwrap();
    let activation = encoder.solver.certificate.activation_prefix();
    sat_owner(encoder, activation)
}

fn guarded_units_driver(second: &str) -> (Vec<Occ>, Cap) {
    let (mut session, snapshot, control) = prepared_script(GUARDED_UNITS_FIRST);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let owner = guarded_units_checked_owner(&snapshot, &control, &dag);
    two_check(owner, &mut session, second, &control)
}

/// The tail every first check shares: ordinary search from the full
/// activation, the SAT answer, and the retained owner on the same solver.
fn sat_owner<'a>(
    mut encoder: Encoder<'a, CheckingCertificate<'a, sat::certificate::NoLrat, RetainedTables>>,
    activation: Vec<Lit>,
) -> RetainedEngine<RetainedCheckingCertificate<'a>> {
    let mut assumptions = activation;
    assumptions.extend(encoder.assumption_lits());
    let answer = encoder.solver.solve(&assumptions, &mut || false);
    assert!(matches!(answer, SolveResult::Sat));
    let true_lit = encoder.true_lit;
    let solver = encoder.engine.0.solver;
    RetainedEngine::from_solver(solver, true_lit)
}

// ------------------------------------------------------------------ tests

/// Combined-fixture source x class: unit/reason -> clause-exact; binary -> 8
/// clause-local (orbit pairs) + 8 normalization + 2 transient-link; long -> 7
/// normalization + 1 transient-link.
const COMBINED_MATRIX: [[usize; 7]; 4] = [
    [0, 1, 0, 0, 0, 0, 0],
    [0, 0, 8, 8, 2, 0, 0],
    [0, 0, 0, 7, 1, 0, 0],
    [0, 1, 0, 0, 0, 0, 0],
];

/// The 10 combined-fixture occurrences that also match a second capture
/// class: the `[true]` unit and reason occurrence and the 8 orbit binaries.
const COMBINED_MULTI: &[usize] = &[0, 6, 7, 8, 9, 10, 11, 12, 13, 27];

fn assert_combined_partition(census: &[Occ], cap: &Cap) {
    let partition = partition(census, cap, &FULL);
    assert_eq!(census.len(), 28);
    assert_eq!(cap.local_context, Some(ArtifactId::from_raw(0)));
    assert_eq!(cap.clauses.len(), 19);
    assert_eq!(cap.links.len(), 2);
    assert_eq!(cap.norms.len(), 19);
    assert_eq!(cap.artifacts.len(), 15);
    assert_eq!(partition.matrix, COMBINED_MATRIX);
    assert!(partition.unresolved.is_empty());
    assert_eq!(partition.exclusivity[1][3], 2);
    assert_eq!(partition.exclusivity[1][5], 2);
    assert_eq!(partition.exclusivity[2][3], 8);
    let exclusivity_total: usize = partition.exclusivity.iter().flatten().sum();
    assert_eq!(exclusivity_total, 12);
    assert_eq!(partition.arms, [4, 0, 0]);
    assert_eq!(partition.multi, COMBINED_MULTI);
    assert_eq!(partition.unmatched.0.len(), 14);
    assert_eq!(partition.unmatched.1.len(), 8);
    assert_eq!(partition.unmatched.2.len(), 0);
}

#[test]
fn combined_fixture_pop_occurrences_resolve_to_capture_records() {
    let (census, cap) = combined_driver(COMBINED_POP_CHILD);
    assert_combined_partition(&census, &cap);
}

#[test]
fn combined_fixture_assumption_occurrences_resolve_to_capture_records() {
    let (census, cap) = combined_driver(COMBINED_ASSUME_P);
    assert_combined_partition(&census, &cap);
}

#[test]
fn learned_clauses_of_each_arity_resolve_through_their_links() {
    let (census, cap) = learned_arities_driver("(check-sat)");
    let partition = partition(&census, &cap, &FULL);
    assert_eq!(census.len(), 17);
    assert_eq!(cap.local_context, Some(ArtifactId::from_raw(0)));
    assert_eq!(cap.clauses.len(), 11);
    assert_eq!(cap.links.len(), 3);
    assert_eq!(cap.norms.len(), 11);
    assert_eq!(cap.artifacts.len(), 14);
    assert_eq!(
        partition.matrix,
        [
            [0, 1, 0, 0, 0, 0, 0],  // unit -> clause-exact
            [0, 0, 0, 0, 4, 0, 0],  // binary -> transient-link (2 learned clauses x 2 buckets)
            [0, 0, 0, 10, 1, 0, 0], // long -> normalization (assertions) + link (learned)
            [0, 1, 0, 0, 0, 0, 0],  // reason -> clause-exact
        ],
    );
    assert!(partition.unresolved.is_empty());
    assert_eq!(partition.exclusivity[1][3], 2);
    assert_eq!(partition.exclusivity[1][5], 2);
    let exclusivity_total: usize = partition.exclusivity.iter().flatten().sum();
    assert_eq!(exclusivity_total, 4);
    assert_eq!(partition.arms, [4, 0, 0]);
    assert_eq!(partition.multi, vec![0, 16]);
    assert_eq!(partition.unmatched.0.len(), 10);
    assert_eq!(partition.unmatched.1.len(), 1);
    assert_eq!(partition.unmatched.2.len(), 0);
}

#[test]
fn guarded_units_resolve_through_root_normalization() {
    let (census, cap) = guarded_units_driver("(pop 1)(check-sat)");
    let partition = partition(&census, &cap, &FULL);
    assert_eq!(census.len(), 7);
    assert_eq!(cap.local_context, Some(ArtifactId::from_raw(0)));
    assert_eq!(cap.clauses.len(), 6);
    assert_eq!(cap.links.len(), 0);
    assert_eq!(cap.norms.len(), 6);
    assert_eq!(cap.artifacts.len(), 6);
    assert_eq!(
        partition.matrix,
        [
            [0, 1, 0, 0, 0, 0, 0], // unit -> clause-exact
            [0, 0, 0, 2, 0, 0, 0], // binary -> normalization (guarded unit assertion, 2 buckets)
            [0, 0, 0, 3, 0, 0, 0], // long -> normalization (3 guarded assertions)
            [0, 1, 0, 0, 0, 0, 0], // reason -> clause-exact (root unit [true_lit])
        ],
    );
    assert!(partition.unresolved.is_empty());
    assert_eq!(partition.exclusivity[1][3], 2);
    assert_eq!(partition.exclusivity[1][5], 2);
    let exclusivity_total: usize = partition.exclusivity.iter().flatten().sum();
    assert_eq!(exclusivity_total, 4);
    assert_eq!(partition.arms, [4, 0, 0]);
    assert_eq!(partition.multi, vec![0, 6]);
    assert_eq!(partition.unmatched.0.len(), 5);
    assert_eq!(partition.unmatched.1.len(), 2);
    assert_eq!(partition.unmatched.2.len(), 0);
}

// ---------------------------------------------------------- overlap shapes

/// The shape of a multi-class overlap: the stored body is recorded in more
/// than one capture table, and only these two shapes occur.
#[derive(Debug)]
enum MultiShape {
    /// One clause at two points of its lifetime: the inserted-clause record
    /// (exact or local form) and a no-op normalization whose source body is
    /// the record body.
    ClauseRecordedTwice,
    /// The truth unit and its trail reason: the clause record, the no-op
    /// normalization, and the root consequence by the identity arm.
    TruthUnitAndReason,
}

/// Classify one multi-class occurrence; panics with the rendered occurrence
/// if its class set is anything other than one of the two shapes.
fn multi_shape(occ: &Occ, cap: &Cap, muts: &Mutants) -> MultiShape {
    let resolution = resolve(occ, cap, muts);
    let mut classes: Vec<Class> = resolution.hits.iter().map(|hit| hit.class).collect();
    classes.sort_unstable();
    classes.dedup();
    assert!(
        classes.len() > 1,
        "multi_shape called on a single-class occurrence"
    );
    // The replay invariant: a transient-link overlap combines with no other class.
    assert!(
        !classes.contains(&Class::TransientLink),
        "transient-link class overlaps another class: {}",
        render_occurrence(occ, cap, &resolution)
    );
    let norms: Vec<&CapNorm> = resolution
        .hits
        .iter()
        .filter(|hit| hit.class == Class::Normalization)
        .map(|hit| &cap.norms[hit.record])
        .collect();
    assert!(
        !norms.is_empty(),
        "overlap without a normalization hit: {}",
        render_occurrence(occ, cap, &resolution)
    );
    for norm in &norms {
        assert!(
            same_body(&norm.source, &norm.output),
            "overlap normalization is not a no-op: {}",
            render_occurrence(occ, cap, &resolution)
        );
    }
    match classes.as_slice() {
        [Class::ClauseExact, Class::Normalization] | [Class::ClauseLocal, Class::Normalization] => {
            for hit in &resolution.hits {
                if matches!(hit.class, Class::ClauseExact | Class::ClauseLocal) {
                    let body = &cap.clauses[hit.record].body;
                    for norm in &norms {
                        assert!(
                            body.as_ref()
                                .is_some_and(|body| same_body(body, &norm.source)),
                            "overlap clause body != norm source body: {}",
                            render_occurrence(occ, cap, &resolution)
                        );
                    }
                }
            }
            MultiShape::ClauseRecordedTwice
        }
        [Class::ClauseExact, Class::Normalization, Class::RootConsequence] => {
            for hit in &resolution.hits {
                if hit.class == Class::RootConsequence {
                    assert_eq!(
                        hit.arm,
                        Some(0),
                        "root-consequence arm is not the identity arm: {}",
                        render_occurrence(occ, cap, &resolution)
                    );
                }
            }
            MultiShape::TruthUnitAndReason
        }
        other => panic!(
            "multi-class overlap with unexplained class set {other:?}: {}",
            render_occurrence(occ, cap, &resolution)
        ),
    }
}

/// Count the multi-class occurrences of each shape.
fn overlap_counts(census: &[Occ], cap: &Cap, partition: &Partition) -> (usize, usize) {
    let (mut clause_twice, mut truth_unit) = (0usize, 0usize);
    for &index in &partition.multi {
        match multi_shape(&census[index], cap, &FULL) {
            MultiShape::ClauseRecordedTwice => clause_twice += 1,
            MultiShape::TruthUnitAndReason => truth_unit += 1,
        }
    }
    (clause_twice, truth_unit)
}

#[test]
fn combined_fixture_pop_class_overlaps_are_two_recorded_shapes() {
    let (census, cap) = combined_driver(COMBINED_POP_CHILD);
    let partition = partition(&census, &cap, &FULL);
    assert_eq!(overlap_counts(&census, &cap, &partition), (8, 2));
}

#[test]
fn combined_fixture_assumption_class_overlaps_are_two_recorded_shapes() {
    let (census, cap) = combined_driver(COMBINED_ASSUME_P);
    let partition = partition(&census, &cap, &FULL);
    assert_eq!(overlap_counts(&census, &cap, &partition), (8, 2));
}

#[test]
fn learned_arities_class_overlaps_are_the_truth_unit_shape() {
    let (census, cap) = learned_arities_driver("(check-sat)");
    let partition = partition(&census, &cap, &FULL);
    assert_eq!(overlap_counts(&census, &cap, &partition), (0, 2));
}

#[test]
fn guarded_units_class_overlaps_are_the_truth_unit_shape() {
    let (census, cap) = guarded_units_driver("(pop 1)(check-sat)");
    let partition = partition(&census, &cap, &FULL);
    assert_eq!(overlap_counts(&census, &cap, &partition), (0, 2));
}

// ------------------------------------------------------------- resolver mutants

fn run_mutants(census: &[Occ], cap: &Cap) -> [Vec<usize>; 4] {
    let muts = [
        // r1 drop class-3 clause-local
        Mutants {
            clause_local: false,
            transient_link: true,
            root_consequence: true,
            local_for_units: false,
        },
        // r2 drop class-5 transient-link
        Mutants {
            clause_local: true,
            transient_link: false,
            root_consequence: true,
            local_for_units: false,
        },
        // r3 drop class-6 root-consequence
        Mutants {
            clause_local: true,
            transient_link: true,
            root_consequence: false,
            local_for_units: false,
        },
        // r4 class-3 allowed for units
        Mutants {
            clause_local: true,
            transient_link: true,
            root_consequence: true,
            local_for_units: true,
        },
    ];
    muts.iter()
        .map(|m| partition(census, cap, m).unresolved)
        .collect::<Vec<_>>()
        .try_into()
        .expect("4 mutants")
}

#[test]
fn dropping_the_link_class_leaves_exactly_the_search_stored_clauses_unresolved() {
    let (census, cap) = combined_driver(COMBINED_POP_CHILD);
    let g1p = run_mutants(&census, &cap);
    // The 8 orbit binaries are absorbed by normalization when clause-local is
    // dropped; the 3 learned-clause occurrences (2 binary x 2 buckets, 1 long)
    // are link-only, so r2 leaves exactly those unresolved.
    assert_eq!(g1p, [vec![], vec![5, 14, 26], vec![], vec![]]);

    let (census, cap) = combined_driver(COMBINED_ASSUME_P);
    let g1a = run_mutants(&census, &cap);
    assert_eq!(g1a, [vec![], vec![5, 14, 26], vec![], vec![]]);

    let (census, cap) = learned_arities_driver("(check-sat)");
    let g2 = run_mutants(&census, &cap);
    // No clause-local here; the 4 learned-binary + 1 learned-long occurrences
    // are link-only, so r2 leaves exactly those unresolved.
    assert_eq!(g2, [vec![], vec![1, 2, 3, 4, 15], vec![], vec![]]);

    let (census, cap) = guarded_units_driver("(pop 1)(check-sat)");
    let g3 = run_mutants(&census, &cap);
    // No links and no clause-local occurrences, so no drop leaves an
    // occurrence unresolved.
    let empty: [Vec<usize>; 4] = [vec![], vec![], vec![], vec![]];
    assert_eq!(g3, empty);
}
