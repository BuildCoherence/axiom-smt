// The content fingerprint: a test-only oracle that renders what a replay plan
// consumes with EVERY record index replaced by the content it denotes, so two
// captures that differ only in where records sit (the retention rule will move
// search-time records to the end of the solve) produce the same value, while a
// record that points at the wrong record of a valid kind (the silent failure
// the structural audit accepts) produces a different one.
//
// The resolver is the production piece only: `ReplayPlan::from_survivors`
// (replay_plan.rs), run over the first check's keep census (every currently
// live occurrence), the same census `ReplayPlan::build` feeds. The fingerprint
// walks every `IntroductionRecipe` and substitutes each record-index field the
// dependency walk (`NeededRecords::dependencies`) reads -- derived terms,
// scopes, premises, the orbit range premise, and the Delete clause records --
// by the fingerprint of the referenced record, recursively. Raw literals,
// variables, artifacts, payloads, and the dense orbit-block ordinal are
// printed as they are.

use super::retention_reference_tests::{run_first, Census};
use super::*;
use crate::certify::InputOccurrence;
use crate::engine::artifact::ArtifactId;
use crate::engine::encode::replay_plan::{ClauseDiscovery, ReplayPlan};
use crate::engine::encode::structural_capture::{
    CapturedAtom, CapturedLiteral, CapturedTerm, CapturedUfNode, CapturedUfStep, CapturedUfTerm,
    IntroductionRecipe, StructuralCapture, TransientLinkTarget,
};
use crate::engine::hash::{FxHashMap, FxHashSet};
use crate::term::Sort;

/// Build the production replay plan over `capture`'s graph and `census`, the
/// same way `ReplayPlan::build` does, without the carrier's transfer validation
/// so the plan can be rebuilt over a shifted or damaged graph.
pub(super) fn plan_over(
    capture: &crate::engine::encode::structural_transfer::CaptureCarrier,
    census: &Census,
) -> Option<ReplayPlan> {
    let (snapshot, control, registry, view) = census.planning_context();
    ReplayPlan::from_survivors(
        capture.graph(),
        snapshot,
        control,
        view,
        census
            .planning_records()
            .map(|(source, emission, admin)| (source, &**emission, admin)),
        |artifact| registry.contains(artifact),
    )
    .ok()
}

/// One owned first check on `script` run to its keep census: the sealed
/// capture (mutable, for the planted mutants) and the census of every
/// currently live occurrence, alongside the snapshot and control.
pub(super) fn run_fixture<R>(
    script: &str,
    expected: Option<bool>,
    f: impl FnOnce(
        &mut crate::engine::encode::structural_transfer::CaptureCarrier,
        &Census<'_, '_>,
        &QuerySnapshot,
        &CheckControl,
    ) -> R,
) -> R {
    let (_session, snapshot, control) = prepared_script(script);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let (owner, _stats) = run_first(&snapshot, &control, &dag, expected);
    let (mut detached, _) = owner
        .detach_for_check(&snapshot, &control)
        .expect("first detach");
    let mut capture = detached.take_structural_capture_for_test().unwrap();
    let mut next = RetainedCheckingCertificate::with_level(&snapshot, UnsatEvidenceLevel::Lemma);
    next.control = Some(&control);
    let attached = detached.attach(next, &snapshot, &control).expect("attach");
    let purged = attached.purge(&snapshot, &control).expect("purge");
    let mut solver = purged.into_solver_for_test();
    let census = solver.checked_occurrences(&snapshot).expect("keep census");
    f(&mut capture, &census, &snapshot, &control)
}

// --- The fingerprint ---------------------------------------------------------

fn canonical_body(clause: &[Lit]) -> String {
    let mut clause = clause.to_vec();
    clause.sort_unstable();
    clause.dedup();
    format!("{clause:?}")
}

/// An input occurrence with its run-specific session owner dropped.
fn occ_fp(occurrence: &InputOccurrence) -> String {
    match occurrence {
        InputOccurrence::Assertion(id) => format!("Assertion({})", id.index()),
        InputOccurrence::Assumption(ordinal) => format!("Assumption({ordinal})"),
    }
}

/// A sort with its run-specific context dropped, leaving the stable index.
fn sort_fp(sort: Sort) -> String {
    format!("Sort({})", sort.identity_key().2)
}

fn term_fp(
    capture: &StructuralCapture,
    memo: &mut FxHashMap<usize, String>,
    term: &CapturedTerm,
) -> String {
    match term {
        CapturedTerm::Original(id) => format!("O({})", id.test_index()),
        CapturedTerm::Derived(index) => record_fp(capture, memo, *index),
    }
}

fn literal_fp(
    capture: &StructuralCapture,
    memo: &mut FxHashMap<usize, String>,
    literal: &CapturedLiteral,
) -> String {
    let sign = if literal.positive { "+" } else { "-" };
    let atom = match literal.atom {
        CapturedAtom::Term(term) => term_fp(capture, memo, &term),
        CapturedAtom::SatVariable(variable) => format!("V({variable:?})"),
    };
    format!("{sign}{atom}")
}

fn uf_node_fp(
    capture: &StructuralCapture,
    memo: &mut FxHashMap<usize, String>,
    node: &CapturedUfNode,
) -> String {
    match node {
        CapturedUfNode::Term(term) => term_fp(capture, memo, term),
        CapturedUfNode::Bool(b) => format!("B({b})"),
        CapturedUfNode::Equality([left, right]) => {
            let mut one = |t: &CapturedUfTerm| match t {
                CapturedUfTerm::Term(term) => term_fp(capture, memo, term),
                CapturedUfTerm::Bool(b) => format!("B({b})"),
            };
            format!("Eq[{},{}]", one(left), one(right))
        }
    }
}

fn uf_step_fp(
    capture: &StructuralCapture,
    memo: &mut FxHashMap<usize, String>,
    step: &CapturedUfStep,
) -> String {
    match step {
        CapturedUfStep::Congruence {
            left,
            right,
            swapped,
        } => format!(
            "Cong[{},{}|sw={swapped}]",
            uf_node_fp(capture, memo, left),
            uf_node_fp(capture, memo, right)
        ),
        CapturedUfStep::EqualityTrue { node } => {
            format!("EqT[{}]", uf_node_fp(capture, memo, node))
        }
        CapturedUfStep::EqualityFalse { node } => {
            format!("EqF[{}]", uf_node_fp(capture, memo, node))
        }
        CapturedUfStep::EqualityArguments { node } => {
            format!("EqA[{}]", uf_node_fp(capture, memo, node))
        }
    }
}

fn scope_fp(
    capture: &StructuralCapture,
    memo: &mut FxHashMap<usize, String>,
    scope: Option<usize>,
) -> String {
    match scope {
        None => "SCOPE(None)".to_string(),
        Some(index) => format!("SCOPE({})", record_fp(capture, memo, index)),
    }
}

fn lits_fp(
    capture: &StructuralCapture,
    memo: &mut FxHashMap<usize, String>,
    clause: &[CapturedLiteral],
) -> String {
    clause
        .iter()
        .map(|literal| literal_fp(capture, memo, literal))
        .collect::<Vec<_>>()
        .join(",")
}

fn terms_fp(
    capture: &StructuralCapture,
    memo: &mut FxHashMap<usize, String>,
    terms: &[CapturedTerm],
) -> String {
    terms
        .iter()
        .map(|term| term_fp(capture, memo, term))
        .collect::<Vec<_>>()
        .join(",")
}

/// The fingerprint of one record: its recipe with every record-index reference
/// replaced, recursively, by the fingerprint of the referenced record.
fn record_fp(
    capture: &StructuralCapture,
    memo: &mut FxHashMap<usize, String>,
    index: usize,
) -> String {
    if let Some(fingerprint) = memo.get(&index) {
        return fingerprint.clone();
    }
    if index >= capture.introductions().len() {
        return format!("<BADREF:{index}>");
    }
    let recipe = &capture.introductions()[index];
    let fingerprint = canon_recipe(capture, memo, recipe);
    memo.insert(index, fingerprint.clone());
    fingerprint
}

fn canon_recipe(
    capture: &StructuralCapture,
    memo: &mut FxHashMap<usize, String>,
    recipe: &IntroductionRecipe,
) -> String {
    match recipe {
        IntroductionRecipe::Root {
            occurrence,
            clauses,
            lowered,
        } => {
            format!(
                "Root(occ={},clauses={clauses:?},lowered={lowered})",
                occ_fp(occurrence)
            )
        }
        IntroductionRecipe::OriginalRoot { occurrence, term } => {
            format!(
                "OriginalRoot(occ={},term={})",
                occ_fp(occurrence),
                term_fp(capture, memo, term)
            )
        }
        IntroductionRecipe::Rewrite {
            rule,
            from,
            to,
            premises,
            scope,
        } => {
            let premises = premises
                .iter()
                .map(|&premise| record_fp(capture, memo, premise))
                .collect::<Vec<_>>()
                .join(",");
            format!(
                "Rewrite(rule={rule:?},from={},to={},premises=[{premises}],scope={})",
                term_fp(capture, memo, from),
                term_fp(capture, memo, to),
                scope_fp(capture, memo, Some(*scope))
            )
        }
        IntroductionRecipe::Conjunct {
            premise,
            path,
            term,
        } => format!(
            "Conjunct(premise={},path={path:?},term={})",
            record_fp(capture, memo, *premise),
            term_fp(capture, memo, term)
        ),
        IntroductionRecipe::TermIte {
            term,
            clauses,
            scope,
        } => format!(
            "TermIte(term={},clauses={clauses:?},scope={})",
            term_fp(capture, memo, term),
            scope_fp(capture, memo, Some(*scope))
        ),
        IntroductionRecipe::Proxy {
            variable,
            term,
            source,
            clauses,
            scope,
        } => format!(
            "Proxy(var={variable:?},term={},source={source:?},clauses={clauses:?},scope={})",
            term_fp(capture, memo, term),
            scope_fp(capture, memo, Some(*scope))
        ),
        IntroductionRecipe::ImpliedEquality {
            source,
            clause,
            scope,
        } => {
            format!(
                "ImpliedEquality(source={},clause={clause:?},scope={})",
                occ_fp(source),
                scope_fp(capture, memo, Some(*scope))
            )
        }
        IntroductionRecipe::Orbit(orbit) => {
            format!(
                "Orbit(rule={:?},block={},pos={},members=[{}],trans=[{}],cycle=[{}],range={},cand={},fresh={},clause=[{}])",
                orbit.rule,
                orbit.block,
                orbit.position,
                terms_fp(capture, memo, &orbit.members),
                terms_fp(capture, memo, &orbit.transposition),
                terms_fp(capture, memo, &orbit.cycle),
                record_fp(capture, memo, orbit.range_premise),
                term_fp(capture, memo, &orbit.candidate),
                term_fp(capture, memo, &orbit.fresh),
                lits_fp(capture, memo, &orbit.clause)
            )
        }
        IntroductionRecipe::Theory(theory) => {
            let clause = theory
                .clause
                .iter()
                .map(|literal| literal_fp(capture, memo, literal))
                .collect::<Vec<_>>()
                .join(",");
            let literals = theory
                .literals
                .iter()
                .map(|node| uf_node_fp(capture, memo, node))
                .collect::<Vec<_>>()
                .join(",");
            let steps = theory
                .steps
                .iter()
                .map(|step| uf_step_fp(capture, memo, step))
                .collect::<Vec<_>>()
                .join(",");
            format!(
                "Theory(clause=[{clause}],literals=[{literals}],steps=[{steps}],scope={})",
                scope_fp(capture, memo, theory.scope)
            )
        }
        IntroductionRecipe::TrustedLearned { clause, scope } => {
            let clause = clause
                .iter()
                .map(|literal| literal_fp(capture, memo, literal))
                .collect::<Vec<_>>()
                .join(",");
            format!(
                "TrustedLearned(clause=[{clause}],scope={})",
                scope_fp(capture, memo, *scope)
            )
        }
        IntroductionRecipe::Delete { clauses } => {
            let clauses = clauses
                .iter()
                .map(|&(record, ordinal)| {
                    format!("({},ord={ordinal})", record_fp(capture, memo, record))
                })
                .collect::<Vec<_>>()
                .join(",");
            format!("Delete(clauses=[{clauses}])")
        }
        IntroductionRecipe::Final { premise, requested } => format!(
            "Final(premise={},requested={requested:?})",
            record_fp(capture, memo, *premise)
        ),
        IntroductionRecipe::Scope {
            support,
            assumptions,
        } => {
            let assumptions = assumptions
                .iter()
                .map(|a| {
                    format!(
                        "(ord={},term={},atom={},neg={})",
                        a.ordinal,
                        term_fp(capture, memo, &a.term),
                        term_fp(capture, memo, &a.atom),
                        a.negated
                    )
                })
                .collect::<Vec<_>>()
                .join(",");
            format!("Scope(support={support:?},assumptions=[{assumptions}])")
        }
        IntroductionRecipe::Definition {
            variable,
            term,
            direction,
            auxiliaries,
            clauses,
            scope,
        } => {
            let auxiliaries = auxiliaries
                .iter()
                .map(|&(v, term)| format!("({:?},{})", v, term_fp(capture, memo, &term)))
                .collect::<Vec<_>>()
                .join(",");
            format!(
                "Definition(var={variable:?},term={},dir={direction:?},aux=[{auxiliaries}],clauses={clauses:?},scope={})",
                term_fp(capture, memo, term),
                scope_fp(capture, memo, Some(*scope))
            )
        }
        IntroductionRecipe::DefaultEncoding {
            term,
            literal,
            direction,
            auxiliaries,
            clauses,
            scope,
        } => {
            let auxiliaries = auxiliaries
                .iter()
                .map(|&(v, term)| format!("({:?},{})", v, term_fp(capture, memo, &term)))
                .collect::<Vec<_>>()
                .join(",");
            format!(
                "DefaultEncoding(term={},lit={literal:?},dir={direction:?},aux=[{auxiliaries}],clauses={clauses:?},scope={})",
                term_fp(capture, memo, term),
                scope_fp(capture, memo, Some(*scope))
            )
        }
        IntroductionRecipe::Term {
            sort,
            operator,
            arguments,
        } => {
            let arguments = arguments
                .iter()
                .map(|term| term_fp(capture, memo, term))
                .collect::<Vec<_>>()
                .join(",");
            format!(
                "Term(sort={},op={operator:?},args=[{arguments}])",
                sort_fp(*sort)
            )
        }
        IntroductionRecipe::Atom { variable, term } => format!(
            "Atom(var={variable:?},term={})",
            term_fp(capture, memo, term)
        ),
        IntroductionRecipe::EqualityAtom {
            variable,
            left,
            right,
        } => format!(
            "EqualityAtom(var={variable:?},left={},right={})",
            term_fp(capture, memo, left),
            term_fp(capture, memo, right)
        ),
        IntroductionRecipe::Alias { term, literal } => format!(
            "Alias(term={},lit={literal:?})",
            term_fp(capture, memo, term)
        ),
        IntroductionRecipe::EqualityAlias {
            left,
            right,
            literal,
        } => format!(
            "EqualityAlias(left={},right={},lit={literal:?})",
            term_fp(capture, memo, left),
            term_fp(capture, memo, right)
        ),
        IntroductionRecipe::ReflexiveEquality {
            left,
            right,
            literal,
        } => format!(
            "ReflexiveEquality(left={},right={},lit={literal:?})",
            term_fp(capture, memo, left),
            term_fp(capture, memo, right)
        ),
    }
}

/// What a replay consumes, with every record index rendered as the content it
/// denotes: the plan's records in order, the resolved occurrences, the links
/// whose record survives, and the clause rows and normalization events the
/// plan names.
pub(super) fn closure_fingerprint(
    capture: &StructuralCapture,
    plan: &ReplayPlan,
    census: &Census,
) -> Vec<String> {
    let mut memo: FxHashMap<usize, String> = FxHashMap::default();
    let plan_records: FxHashSet<usize> = plan.records.iter().copied().collect();
    let mut out: Vec<String> = Vec::new();

    for &record in &plan.records {
        out.push(format!("REC {}", record_fp(capture, &mut memo, record)));
    }

    for (index, (source, emission, _administrative)) in census.planning_records().enumerate() {
        let Some(origin) = &plan.occurrences[index] else {
            continue;
        };
        out.push(format!(
            "OCC src={source:?} raw={:?} artifact={:?} rec={} tier={:?}",
            emission.raw(),
            emission.artifact(),
            record_fp(capture, &mut memo, origin.record),
            plan.discoveries[index],
        ));
    }

    let mut links = Vec::new();
    for link in capture.links() {
        if !plan_records.contains(&link.record) {
            continue;
        }
        let (kind, body) = match &link.target {
            TransientLinkTarget::Clause(clause) => ("Clause", canonical_body(clause)),
            TransientLinkTarget::RootUnit(literal) => ("RootUnit", format!("{literal:?}")),
        };
        links.push(format!(
            "LINK target={kind} body={body} artifact={:?} rec={}",
            link.artifact,
            record_fp(capture, &mut memo, link.record)
        ));
    }
    links.sort_unstable();
    out.extend(links);

    for (index, clause) in capture.clauses().iter().enumerate() {
        if !plan_records.contains(&clause.record) {
            continue;
        }
        out.push(format!(
            "CLAUSE[{index}] rec={} ordinal={} source={:?} artifact={:?}",
            record_fp(capture, &mut memo, clause.record),
            clause.ordinal,
            clause.source,
            clause.artifact
        ));
    }

    let named: FxHashSet<ArtifactId> = capture
        .clauses()
        .iter()
        .filter(|clause| plan_records.contains(&clause.record))
        .map(|clause| clause.artifact)
        .chain(
            capture
                .links()
                .iter()
                .filter(|link| plan_records.contains(&link.record))
                .map(|link| link.artifact),
        )
        .collect();
    for (index, event) in capture.normalizations().iter().enumerate() {
        if !named.contains(&event.source_artifact) {
            continue;
        }
        out.push(format!(
            "NORM[{index}] source_artifact={:?} source={:?} output={:?} outcome={:?} reasons={:?}",
            event.source_artifact, event.source, event.output, event.outcome, event.reasons
        ));
    }

    out
}

// --- Exploratory dump --------------------------------------------------------

fn kind(recipe: &IntroductionRecipe) -> &'static str {
    match recipe {
        IntroductionRecipe::Root { .. } => "Root",
        IntroductionRecipe::OriginalRoot { .. } => "OriginalRoot",
        IntroductionRecipe::Rewrite { .. } => "Rewrite",
        IntroductionRecipe::Conjunct { .. } => "Conjunct",
        IntroductionRecipe::TermIte { .. } => "TermIte",
        IntroductionRecipe::Proxy { .. } => "Proxy",
        IntroductionRecipe::ImpliedEquality { .. } => "ImpliedEquality",
        IntroductionRecipe::Orbit(_) => "Orbit",
        IntroductionRecipe::Theory(_) => "Theory",
        IntroductionRecipe::TrustedLearned { .. } => "TrustedLearned",
        IntroductionRecipe::Delete { .. } => "Delete",
        IntroductionRecipe::Final { .. } => "Final",
        IntroductionRecipe::Scope { .. } => "Scope",
        IntroductionRecipe::Definition { .. } => "Definition",
        IntroductionRecipe::DefaultEncoding { .. } => "DefaultEncoding",
        IntroductionRecipe::Term { .. } => "Term",
        IntroductionRecipe::Atom { .. } => "Atom",
        IntroductionRecipe::EqualityAtom { .. } => "EqualityAtom",
        IntroductionRecipe::Alias { .. } => "Alias",
        IntroductionRecipe::EqualityAlias { .. } => "EqualityAlias",
        IntroductionRecipe::ReflexiveEquality { .. } => "ReflexiveEquality",
    }
}

// --- The position shift (for f2) ---------------------------------------------

/// Increment one record reference past the shift threshold.
fn bump(index: &mut usize, threshold: usize) {
    if *index >= threshold {
        *index += 1;
    }
}

fn remap_term(term: &mut CapturedTerm, threshold: usize) {
    if let CapturedTerm::Derived(index) = term {
        bump(index, threshold);
    }
}

fn remap_ufterm(term: &mut CapturedUfTerm, threshold: usize) {
    if let CapturedUfTerm::Term(term) = term {
        remap_term(term, threshold);
    }
}

fn remap_ufnode(node: &mut CapturedUfNode, threshold: usize) {
    match node {
        CapturedUfNode::Term(term) => remap_term(term, threshold),
        CapturedUfNode::Bool(_) => {}
        CapturedUfNode::Equality([left, right]) => {
            remap_ufterm(left, threshold);
            remap_ufterm(right, threshold);
        }
    }
}

fn remap_ufstep(step: &mut CapturedUfStep, threshold: usize) {
    match step {
        CapturedUfStep::Congruence { left, right, .. } => {
            remap_ufnode(left, threshold);
            remap_ufnode(right, threshold);
        }
        CapturedUfStep::EqualityTrue { node } => remap_ufnode(node, threshold),
        CapturedUfStep::EqualityFalse { node } => remap_ufnode(node, threshold),
        CapturedUfStep::EqualityArguments { node } => remap_ufnode(node, threshold),
    }
}

fn remap_lit(literal: &mut CapturedLiteral, threshold: usize) {
    if let CapturedAtom::Term(term) = &mut literal.atom {
        remap_term(term, threshold);
    }
}

/// Shift every record reference in one recipe that sits past the threshold.
fn remap_recipe(recipe: &mut IntroductionRecipe, threshold: usize) {
    match recipe {
        IntroductionRecipe::Root { .. } => {}
        IntroductionRecipe::OriginalRoot { term, .. } => remap_term(term, threshold),
        IntroductionRecipe::Rewrite {
            from,
            to,
            premises,
            scope,
            ..
        } => {
            remap_term(from, threshold);
            remap_term(to, threshold);
            for premise in premises.iter_mut() {
                bump(premise, threshold);
            }
            bump(scope, threshold);
        }
        IntroductionRecipe::Conjunct { premise, term, .. } => {
            bump(premise, threshold);
            remap_term(term, threshold);
        }
        IntroductionRecipe::TermIte { term, scope, .. } => {
            remap_term(term, threshold);
            bump(scope, threshold);
        }
        IntroductionRecipe::Proxy { term, scope, .. } => {
            remap_term(term, threshold);
            bump(scope, threshold);
        }
        IntroductionRecipe::ImpliedEquality { scope, .. } => bump(scope, threshold),
        IntroductionRecipe::Orbit(orbit) => {
            for term in orbit.members.iter_mut() {
                remap_term(term, threshold);
            }
            for term in orbit.transposition.iter_mut() {
                remap_term(term, threshold);
            }
            for term in orbit.cycle.iter_mut() {
                remap_term(term, threshold);
            }
            bump(&mut orbit.range_premise, threshold);
            remap_term(&mut orbit.candidate, threshold);
            remap_term(&mut orbit.fresh, threshold);
        }
        IntroductionRecipe::Theory(theory) => {
            for literal in theory.clause.iter_mut() {
                remap_lit(literal, threshold);
            }
            for node in theory.literals.iter_mut() {
                remap_ufnode(node, threshold);
            }
            for step in theory.steps.iter_mut() {
                remap_ufstep(step, threshold);
            }
            if let Some(target) = theory.scope.as_mut() {
                bump(target, threshold);
            }
        }
        IntroductionRecipe::TrustedLearned { clause, scope } => {
            for literal in clause.iter_mut() {
                remap_lit(literal, threshold);
            }
            if let Some(target) = scope.as_mut() {
                bump(target, threshold);
            }
        }
        IntroductionRecipe::Delete { clauses } => {
            for (record, _) in clauses.iter_mut() {
                bump(record, threshold);
            }
        }
        IntroductionRecipe::Final { premise, .. } => bump(premise, threshold),
        IntroductionRecipe::Scope { assumptions, .. } => {
            for assumption in assumptions.iter_mut() {
                remap_term(&mut assumption.term, threshold);
                remap_term(&mut assumption.atom, threshold);
            }
        }
        IntroductionRecipe::Definition {
            term,
            auxiliaries,
            scope,
            ..
        } => {
            remap_term(term, threshold);
            for (_, auxiliary) in auxiliaries.iter_mut() {
                remap_term(auxiliary, threshold);
            }
            bump(scope, threshold);
        }
        IntroductionRecipe::DefaultEncoding {
            term,
            auxiliaries,
            scope,
            ..
        } => {
            remap_term(term, threshold);
            for (_, auxiliary) in auxiliaries.iter_mut() {
                remap_term(auxiliary, threshold);
            }
            bump(scope, threshold);
        }
        IntroductionRecipe::Term { arguments, .. } => {
            for term in arguments.iter_mut() {
                remap_term(term, threshold);
            }
        }
        IntroductionRecipe::Atom { term, .. } => remap_term(term, threshold),
        IntroductionRecipe::EqualityAtom { left, right, .. } => {
            remap_term(left, threshold);
            remap_term(right, threshold);
        }
        IntroductionRecipe::Alias { term, .. } => remap_term(term, threshold),
        IntroductionRecipe::EqualityAlias { left, right, .. } => {
            remap_term(left, threshold);
            remap_term(right, threshold);
        }
        IntroductionRecipe::ReflexiveEquality { left, right, .. } => {
            remap_term(left, threshold);
            remap_term(right, threshold);
        }
    }
}

/// Insert one unused record in front of the search-time records and shift every
/// name past it by one: the search-time records move to new indices while their
/// content and every name they carry stay intact.
fn shift_capture(capture: &mut crate::engine::encode::structural_transfer::CaptureCarrier) {
    let graph = capture.graph_mut_for_test();
    let threshold = graph
        .introductions()
        .iter()
        .enumerate()
        .find(|(_, recipe)| {
            matches!(
                recipe,
                IntroductionRecipe::Theory(_) | IntroductionRecipe::TrustedLearned { .. }
            )
        })
        .map_or_else(
            || panic!("no search-time record to shift"),
            |(index, _)| index,
        );
    let scope = IntroductionRecipe::Scope {
        support: Vec::new().into_boxed_slice(),
        assumptions: Vec::new().into_boxed_slice(),
    };
    graph.insert_introduction_for_test(threshold, scope);
    for recipe in graph.introductions_mut_for_test() {
        remap_recipe(recipe, threshold);
    }
    for clause in graph.clauses_mut_for_test() {
        if clause.record >= threshold {
            clause.record += 1;
        }
    }
    for link in graph.links_mut_for_test() {
        if link.record >= threshold {
            link.record += 1;
        }
    }
}

// --- Self-tests --------------------------------------------------------------

/// Run one first check to its keep census, build the production plan over it,
/// and return the closure fingerprint and the plan's record indices.
fn plan_and_fingerprint(script: &str, expected: Option<bool>) -> (Vec<String>, Vec<usize>) {
    run_fixture(script, expected, |capture, census, _snapshot, _control| {
        let graph = capture.graph();
        let plan = plan_over(capture, census).expect("plan builds");
        let records = plan.records.clone();
        let fingerprint = closure_fingerprint(graph, &plan, census);
        (fingerprint, records)
    })
}

/// Assert a fixture run twice gives equal fingerprints and the same closure.
fn assert_fixture_deterministic(script: &str, expected: Option<bool>) {
    let (one, rec_one) = plan_and_fingerprint(script, expected);
    let (two, rec_two) = plan_and_fingerprint(script, expected);
    assert_eq!(rec_one, rec_two);
    assert_eq!(
        one, two,
        "the same script run twice must give equal fingerprints"
    );
}

#[test]
fn retention_fingerprint_deterministic() {
    // the searched fixture
    let sat = retention_reference_tests::sat_drop_fixture();
    assert_fixture_deterministic(&sat, Some(true));
    // the theory fixture (the scoped fixture's keep census is refused by the
    // production detach, so it cannot drive the fingerprint)
    assert_fixture_deterministic(
        retention_reference_tests::theory_scope_script(),
        Some(false),
    );
}

#[test]
fn retention_fingerprint_shift_equal() {
    let script = retention_reference_tests::theory_scope_script();
    let (one, rec_one) = plan_and_fingerprint(script, Some(false));
    let (two, rec_two) = run_fixture(
        script,
        Some(false),
        |capture, census, _snapshot, _control| {
            shift_capture(capture);
            let graph = capture.graph();
            let plan = plan_over(capture, census).expect("plan builds over the shifted graph");
            let fingerprint = closure_fingerprint(graph, &plan, census);
            (fingerprint, plan.records.clone())
        },
    );
    assert_ne!(rec_one, rec_two, "at least one record index must differ");
    assert_eq!(
        one, two,
        "fingerprints must be equal although the search-time records sit at different indices"
    );
}

/// Damage: re-point one record reference inside the linked Theory record at a
/// different record of the same kind, so the name is valid but wrong.
fn damage_same_kind_ref(capture: &mut crate::engine::encode::structural_transfer::CaptureCarrier) {
    let wrong = {
        let graph = capture.graph();
        let target = graph.links()[0].record;
        let records = graph.introductions();
        let IntroductionRecipe::Theory(theory) = &records[target] else {
            panic!("record {target} is not a Theory");
        };
        let refs: Vec<usize> = theory
            .clause
            .iter()
            .filter_map(|literal| match literal.atom {
                CapturedAtom::Term(CapturedTerm::Derived(index)) => Some(index),
                _ => None,
            })
            .collect();
        assert!(
            refs.len() >= 2 && refs[0] != refs[1],
            "two distinct term references needed"
        );
        assert_eq!(
            kind(&records[refs[0]]),
            kind(&records[refs[1]]),
            "same-kind target records"
        );
        refs[1]
    };
    let graph = capture.graph_mut_for_test();
    let target = graph.links()[0].record;
    let introductions = graph.introductions_mut_for_test();
    let IntroductionRecipe::Theory(theory) = &mut introductions[target] else {
        panic!("record {target} is not a Theory");
    };
    let first = &mut theory.clause[0];
    let CapturedAtom::Term(term) = &mut first.atom else {
        panic!("the first clause literal is not term-derived");
    };
    let CapturedTerm::Derived(index) = term else {
        panic!("the first clause literal's term is not derived");
    };
    *index = wrong;
}

/// Damage: point the stored link at a different TrustedLearned record, so the
/// link names a valid but wrong record.
fn retarget_link_to_trusted_learned(
    capture: &mut crate::engine::encode::structural_transfer::CaptureCarrier,
    needed: &[usize],
) {
    let slot = capture
        .graph()
        .links()
        .iter()
        .position(|link| needed.contains(&link.record))
        .expect("a needed link exercises the fingerprint");
    let replacement = {
        let graph = capture.graph();
        let original = graph.links()[slot].record;
        graph
            .introductions()
            .iter()
            .enumerate()
            .find(|&(index, recipe)| {
                index != original && matches!(recipe, IntroductionRecipe::TrustedLearned { .. })
            })
            .map(|(index, _)| index)
            .expect("a second TrustedLearned record exists")
    };
    capture.graph_mut_for_test().links_mut_for_test()[slot].record = replacement;
}

#[test]
fn retention_fingerprint_wrong_name_differs() {
    let script = retention_reference_tests::theory_scope_script();
    let (one, two, audit) =
        run_fixture(script, Some(false), |capture, census, snapshot, control| {
            let plan = plan_over(capture, census).expect("plan builds over the clean graph");
            let one = closure_fingerprint(capture.graph(), &plan, census);
            damage_same_kind_ref(capture);
            let audit =
                crate::engine::encode::structural_audit::audit(capture.graph(), snapshot, control);
            let two = closure_fingerprint(capture.graph(), &plan, census);
            (one, two, audit)
        });
    assert!(
        audit.is_ok(),
        "the structural audit must still accept the same-kind mutant: {:?}",
        audit.err()
    );
    assert_ne!(
        one, two,
        "fingerprints must differ on a same-kind wrong name"
    );
}

#[test]
fn retention_fingerprint_wrong_link_differs() {
    let script = retention_reference_tests::sat_drop_fixture();
    let (one, two) = run_fixture(
        &script,
        Some(true),
        |capture, census, _snapshot, _control| {
            let plan = plan_over(capture, census).expect("plan builds over the clean graph");
            let one = closure_fingerprint(capture.graph(), &plan, census);
            retarget_link_to_trusted_learned(capture, &plan.records);
            let two = closure_fingerprint(capture.graph(), &plan, census);
            (one, two)
        },
    );
    assert_ne!(one, two, "fingerprints must differ on a wrong link");
}

/// ORACLE 2: the root-consequence pin.
///
/// NOT REACHED. The exact state -- a learned/theory clause whose body, minus
/// negated scope selectors, is one literal u, u a root unit, the clause later
/// deleted as root-satisfied (a reduction), and u's surviving unit occurrence
/// resolved by the RootConsequence tier through the deleted clause's link --
/// is not reached by any real first check I could construct. I tried the
/// theory, the search-heavy SAT, and a scoped-SAT script, with the reduction
/// probe (`ReductionProbe`) watching every deletion: the SAT fixture reaches
/// the clause-database reduction (about 1900 conflicts), but no clause is
/// deleted as root-satisfied, no transient link is a root-unit link, and every
/// surviving Unit/Reason occurrence is resolved by the Exact tier (a stored
/// clause row), never the RootConsequence tier. The nearest real state is
/// pinned below.
#[test]
fn retention_root_consequence_pin() {
    let script = retention_reference_tests::sat_drop_fixture();
    let probe = crate::engine::sat::observe::ReductionProbe::start();
    let (tier, record) = run_fixture(
        &script,
        Some(true),
        |capture, census, _snapshot, _control| {
            let plan = plan_over(capture, census).expect("plan builds");
            let mut found = None;
            for (i, (source, _emission, admin)) in census.planning_records().enumerate() {
                if admin {
                    continue;
                }
                if matches!(
                    source,
                    crate::engine::sat::retained::CheckedOccurrenceSource::Unit { .. }
                ) {
                    let tier = plan.discoveries[i];
                    let record = plan.occurrences[i].map(|origin| origin.record);
                    found = Some((tier, record, i));
                    break;
                }
            }
            let (tier, record, index) = found.expect("a unit survivor exists");
            eprintln!("[pin] unit survivor {index}: tier={tier:?} record={record:?}");
            (tier, record)
        },
    );
    let root_satisfied = probe
        .take()
        .iter()
        .filter(|deletion| deletion.lane == "root-satisfied")
        .count();
    eprintln!("[pin] root-satisfied deletions={root_satisfied}");
    assert_eq!(
        root_satisfied, 0,
        "no clause is deleted as root-satisfied in this fixture"
    );
    assert_eq!(
        tier,
        ClauseDiscovery::Exact,
        "u's unit occurrence is resolved by the Exact tier, not the RootConsequence tier"
    );
    assert_eq!(
        record,
        Some(3),
        "u's unit occurrence resolves to record 3 (a Definition), not a link"
    );
}
