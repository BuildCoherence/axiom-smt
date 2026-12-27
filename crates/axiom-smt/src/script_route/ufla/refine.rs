//! The outer re-solve loop. Each round abstracts every function application, every select of a
//! non-array sort and every equality between arrays to a fresh constant, decides the abstract
//! problem as a pure arithmetic script, and checks the candidate against the theories of
//! uninterpreted functions and arrays: congruence, read-over-write (propagated down store chains),
//! read congruence along asserted array equalities, and extensionality with a fresh witness per
//! pair. Each violated instance joins the next round as a lemma; a candidate with no violation is
//! lifted to a total model. Congruence records supply clauses during discovery. Composite array
//! clauses guide discovery while elementary array records remain separate. An unpublished
//! refutation is replayed with original roots and kernel-derived clauses. Publishing rounds
//! admit their roots and lemmas before arithmetic checks them. Other refutations publish nothing.

use std::collections::{HashMap, HashSet, VecDeque};
use std::rc::Rc;

use rug::Rational;

use super::super::arithmetic::{
    checked_interval_refutation, ArithmeticScript, ExceptionalModel, IncrementalPreparation,
    IntegerSearchLimits, NiaIntervalReceipt, ScriptAnswer, ScriptModel,
};
use super::admission::{admit_round, Terms};
use super::model::{zero, ArrayValue, Model, Table, Value};
use super::term::{Id, Node, Script, Sort};
use crate::certify::ufla::{self as kernel, LemmaRecord, LemmaTerms};
use crate::certify::UnsatEvidenceLevel;
use crate::check_control::CheckControl;
use crate::reader::{FormReader, ReadOutcome};

#[path = "refinement_reuse.rs"]
mod reuse;
pub(super) use reuse::Reuse;

#[path = "native.rs"]
mod native;
pub(super) use native::{refute, refute_core, NativeRefutation};

pub(super) enum Outcome {
    Sat(Model),
    /// The original roots are refuted, with the level of the refutation's evidence.
    Unsat(UnsatEvidenceLevel),
    Unknown(String),
}

/// An abstract refutation needs checked replay of kernel-derived clauses at the required level
/// before it can publish.
pub(super) const REFUTED: &str = "the abstraction is refuted; the refutation is not published";

/// The round's printed abstraction was admitted for the exact text it names: every record's
/// clauses re-derived by the kernel, and the printed assertions walked node-for-node against
/// the graph. It cannot exist for a round whose admission failed or was skipped, and its text
/// is the text that was admitted, verbatim.
struct AdmittedRound {
    text: String,
}

#[path = "combination.rs"]
pub(super) mod combination;

/// Decides `script` by refinement; a refutation is published only at `required` evidence or above.
pub(super) fn solve(
    script: &mut Script,
    real: bool,
    nonlinear: bool,
    required: UnsatEvidenceLevel,
    control: &Rc<CheckControl>,
) -> Outcome {
    let mut state = RoundState::new(real);
    solve_with_state(script, real, nonlinear, required, control, &mut state, None)
}

pub(super) fn solve_reusing(
    script: &mut Script,
    real: bool,
    nonlinear: bool,
    required: UnsatEvidenceLevel,
    control: &Rc<CheckControl>,
    reuse: &mut Reuse,
) -> Outcome {
    let source_nodes = script.arena.len();
    let mut state = RoundState::new(real);
    let mut seeded = false;
    match reuse.seed(script, control) {
        Ok(Some(seed)) => {
            seeded = true;
            state.known_records.extend(seed.records.iter().copied());
            state
                .known
                .extend(seed.recorded.iter().chain(&seed.discovery).copied());
            state.records = seed.records;
            state.recorded = seed.recorded;
            state.unrecorded = seed.discovery;
            state.registry = seed.witnesses;
        }
        Ok(None) => {}
        Err(reason) => return Outcome::Unknown(format!("stopped: {reason:?}")),
    }
    let mut outcome = solve_with_state(
        script,
        real,
        nonlinear,
        required,
        control,
        &mut state,
        Some(&mut reuse.arithmetic),
    );
    if seeded && matches!(outcome, Outcome::Unknown(_)) && control.poll().is_ok() {
        script.arena.truncate(source_nodes);
        reuse.discard_instances();
        state = RoundState::new(real);
        outcome = solve_with_state(
            script,
            real,
            nonlinear,
            required,
            control,
            &mut state,
            Some(&mut reuse.arithmetic),
        );
    }
    match outcome {
        Outcome::Sat(model) => {
            reuse.finish(
                source_nodes,
                state.records,
                state.registry,
                state.unrecorded,
            );
            Outcome::Sat(model)
        }
        Outcome::Unsat(level) => {
            reuse.finish(
                source_nodes,
                state.records,
                state.registry,
                state.unrecorded,
            );
            Outcome::Unsat(level)
        }
        unknown => {
            if control.poll().is_err() {
                reuse.discard_instances();
            }
            unknown
        }
    }
}

fn lemma_limit(nodes: usize) -> usize {
    nodes.max(1).saturating_pow(2)
}

struct RoundState {
    records: Vec<LemmaRecord>,
    recorded: Vec<Id>,
    unrecorded: Vec<Id>,
    known_records: HashSet<LemmaRecord>,
    registry: kernel::Witnesses,
    known: HashSet<Id>,
    relaxation: Relaxation,
}

impl RoundState {
    fn new(real: bool) -> Self {
        Self {
            records: Vec::new(),
            recorded: Vec::new(),
            unrecorded: Vec::new(),
            known_records: HashSet::new(),
            registry: kernel::Witnesses::default(),
            known: HashSet::new(),
            relaxation: Relaxation {
                live: !real,
                probe: Probe::Untried,
            },
        }
    }

    fn seed_predicates(
        &mut self,
        script: &mut Script,
        control: &CheckControl,
    ) -> Result<(), String> {
        if !script.functions.values().any(|signature| {
            signature.result == Sort::Bool
                && signature
                    .arguments
                    .iter()
                    .all(|sort| matches!(sort, Sort::Int | Sort::Real))
        }) {
            return Ok(());
        }
        let abstraction = Abstraction::new(script, &script.roots);
        let mut applications: HashMap<super::term::Head, Vec<Id>> = HashMap::new();
        let mut pairs = Vec::new();
        for (index, &live) in abstraction.reachable.iter().enumerate() {
            control.poll().map_err(|e| format!("stopped: {e:?}"))?;
            let id = index as Id;
            if !live || *script.arena.sort(id) != Sort::Bool {
                continue;
            }
            let Node::App(head, args) = script.arena.node(id) else {
                continue;
            };
            if !script.functions.contains_key(head.as_str())
                || args
                    .iter()
                    .any(|&arg| !matches!(script.arena.sort(arg), Sort::Int | Sort::Real))
            {
                continue;
            }
            let previous = applications.entry(head.clone()).or_default();
            for &first in previous.iter() {
                pairs.push(LemmaRecord::Congruence { first, second: id });
                if pairs.len() == abstraction.reachable.len() {
                    break;
                }
            }
            previous.push(id);
            if pairs.len() == abstraction.reachable.len() {
                break;
            }
        }
        let mut terms = Terms {
            arena: &mut script.arena,
            functions: &script.functions,
        };
        for record in pairs {
            control.poll().map_err(|e| format!("stopped: {e:?}"))?;
            if self.known_records.insert(record) {
                let clauses = kernel::derive(&mut terms, &mut self.registry, record)
                    .map_err(|e| format!("a predicate lemma refused: {e:?}"))?;
                self.known.extend(clauses.iter().copied());
                self.recorded.extend(clauses);
                self.records.push(record);
            }
        }
        Ok(())
    }
}

fn solve_with_state(
    script: &mut Script,
    real: bool,
    nonlinear: bool,
    required: UnsatEvidenceLevel,
    control: &Rc<CheckControl>,
    state: &mut RoundState,
    mut preparation: Option<&mut IncrementalPreparation>,
) -> Outcome {
    if let Err(reason) = state.seed_predicates(script, control) {
        return Outcome::Unknown(reason);
    }
    let RoundState {
        records,
        recorded,
        unrecorded,
        known_records,
        registry,
        known,
        relaxation,
    } = state;
    loop {
        if let Err(reason) = control.poll() {
            return Outcome::Unknown(format!("stopped: {reason:?}"));
        }
        let lemmas: Vec<Id> = recorded.iter().chain(unrecorded.iter()).copied().collect();
        let roots: Vec<Id> = script.roots.iter().chain(&lemmas).copied().collect();
        let abstraction = Abstraction::new(script, &roots);
        let candidate = match preparation.as_deref_mut() {
            Some(preparation) => relaxation.candidate_prepared(
                &abstraction,
                script,
                &roots,
                control,
                Some(preparation),
            ),
            None => relaxation.candidate(&abstraction, script, &roots, control),
        };
        let valued = match candidate {
            Some(valued) => valued,
            None => {
                let text = match abstraction.print(script, &roots, real) {
                    Ok(text) => text,
                    Err(reason) => return Outcome::Unknown(reason),
                };
                let refinement = unrecorded.is_empty().then_some(Refinement {
                    records,
                    lemmas: &lemmas,
                    required,
                });
                let mut admitted = None;
                let result = match decide_prepared(
                    script,
                    &text,
                    real,
                    refinement,
                    control,
                    PreparedSearch {
                        limits: None,
                        preparation: preparation.as_deref_mut(),
                        admitted: &mut admitted,
                    },
                ) {
                    Err(Outcome::Unknown(reason))
                        if reason == REFUTED && !unrecorded.is_empty() =>
                    {
                        match replay_prepared(
                            script,
                            records,
                            real,
                            control,
                            preparation.as_deref_mut(),
                        ) {
                            Some(level) if level.satisfies(required) => Err(Outcome::Unsat(level)),
                            _ => Err(Outcome::Unknown(reason)),
                        }
                    }
                    result => result,
                };
                let model = match result {
                    Ok(model) => model,
                    Err(Outcome::Unknown(_)) if nonlinear => {
                        match nonlinear_candidate(&text, real, control, admitted) {
                            Ok(model) => model,
                            Err(outcome) => return outcome,
                        }
                    }
                    Err(outcome) => return outcome,
                };
                match abstraction.values(script, &model, false) {
                    Ok(valued) => valued,
                    Err(reason) => return Outcome::Unknown(reason),
                }
            }
        };
        let mut finder = Finder {
            script,
            abstraction: &abstraction,
            vals: &valued.nodes,
            lemmas: Vec::new(),
            records: Vec::new(),
            requested: HashSet::new(),
            witnesses: registry,
            arrays: Arrays::default(),
        };
        match finder.run(&valued.constants) {
            Err(reason) => return Outcome::Unknown(reason),
            Ok(Some(mut model)) => {
                model.exceptional = valued.exceptional;
                return Outcome::Sat(model);
            }
            Ok(None) => {
                let new_records: Vec<LemmaRecord> = finder
                    .records
                    .into_iter()
                    .filter(|&record| known_records.insert(record))
                    .collect();
                let new: Vec<Id> = finder
                    .lemmas
                    .into_iter()
                    .filter(|&lemma| known.insert(lemma))
                    .collect();
                if new_records.is_empty() && new.is_empty() {
                    return Outcome::Unknown("refinement made no progress".into());
                }
                let mut terms = Terms {
                    arena: &mut script.arena,
                    functions: &script.functions,
                };
                for record in new_records {
                    if matches!(record, LemmaRecord::Congruence { .. }) {
                        match kernel::derive(&mut terms, registry, record) {
                            Ok(clauses) => recorded.extend(clauses),
                            Err(refusal) => {
                                return Outcome::Unknown(format!(
                                    "a lemma record refused: {refusal:?}"
                                ))
                            }
                        }
                    }
                    records.push(record);
                }
                unrecorded.extend(new);
            }
        }
    }
}

pub(super) fn replay(
    script: &mut Script,
    records: &[LemmaRecord],
    real: bool,
    control: &Rc<CheckControl>,
) -> Option<UnsatEvidenceLevel> {
    replay_prepared(script, records, real, control, None)
}

fn replay_prepared(
    script: &mut Script,
    records: &[LemmaRecord],
    real: bool,
    control: &Rc<CheckControl>,
    preparation: Option<&mut IncrementalPreparation>,
) -> Option<UnsatEvidenceLevel> {
    let mut witnesses = kernel::Witnesses::default();
    let mut lemmas = Vec::new();
    let mut terms = Terms {
        arena: &mut script.arena,
        functions: &script.functions,
    };
    for &record in records {
        control.poll().ok()?;
        lemmas.extend(kernel::derive(&mut terms, &mut witnesses, record).ok()?);
    }
    kernel::admit(&mut terms, records, &lemmas).ok()?;
    let roots = script
        .roots
        .iter()
        .chain(&lemmas)
        .copied()
        .collect::<Vec<_>>();
    let abstraction = Abstraction::new(script, &roots);
    let text = abstraction.print(script, &roots, real).ok()?;
    match decide_prepared(
        script,
        &text,
        real,
        Some(Refinement {
            records,
            lemmas: &lemmas,
            required: UnsatEvidenceLevel::Lemma,
        }),
        control,
        PreparedSearch {
            limits: None,
            preparation,
            admitted: &mut None,
        },
    ) {
        Err(Outcome::Unsat(level)) if level.satisfies(UnsatEvidenceLevel::Lemma) => Some(level),
        _ => None,
    }
}

/// A round whose every lemma has a record: admitted before the arithmetic lane reads it,
/// and its refutation published at the required level.
struct Refinement<'a> {
    records: &'a [LemmaRecord],
    lemmas: &'a [Id],
    required: UnsatEvidenceLevel,
}

/// Decides the abstract problem `text`; the caller handles a non-SAT result. A refinement round
/// is admitted first: the printed script walked against the graph, the lemmas re-derived from
/// their records; its refutation answers when its evidence is at the required level.
fn decide(
    script: &mut Script,
    text: &str,
    real: bool,
    refinement: Option<Refinement<'_>>,
    control: &Rc<CheckControl>,
) -> Result<ScriptModel, Outcome> {
    let mut admitted = None;
    decide_with_integer_limits(script, text, real, refinement, control, None, &mut admitted)
}

fn decide_with_integer_limits(
    script: &mut Script,
    text: &str,
    real: bool,
    refinement: Option<Refinement<'_>>,
    control: &Rc<CheckControl>,
    limits: Option<IntegerSearchLimits>,
    admitted: &mut Option<AdmittedRound>,
) -> Result<ScriptModel, Outcome> {
    decide_prepared(
        script,
        text,
        real,
        refinement,
        control,
        PreparedSearch {
            limits,
            preparation: None,
            admitted,
        },
    )
}

struct PreparedSearch<'a> {
    limits: Option<IntegerSearchLimits>,
    preparation: Option<&'a mut IncrementalPreparation>,
    admitted: &'a mut Option<AdmittedRound>,
}

fn decide_prepared(
    script: &mut Script,
    text: &str,
    real: bool,
    refinement: Option<Refinement<'_>>,
    control: &Rc<CheckControl>,
    search: PreparedSearch<'_>,
) -> Result<ScriptModel, Outcome> {
    let PreparedSearch {
        limits,
        preparation,
        admitted,
    } = search;
    *admitted = None;
    #[cfg(test)]
    let tampered = refinement
        .as_ref()
        .and_then(|round| tamper::apply(script, text, round.lemmas));
    #[cfg(test)]
    let (text, refinement) = match &tampered {
        Some((text, lemmas)) => (
            text.as_str(),
            refinement.map(|round| Refinement {
                lemmas: lemmas.as_slice(),
                ..round
            }),
        ),
        None => (text, refinement),
    };
    let logic = if real { "QF_LRA" } else { "QF_LIA" };
    let mut arithmetic = ArithmeticScript::new(logic).expect("an arithmetic logic");
    let mut reader = FormReader::new("abstraction");
    reader
        .feed(text.as_bytes())
        .map_err(|e| Outcome::Unknown(format!("abstraction text: {e:?}")))?;
    reader.finish();
    let mut forms = Vec::new();
    let mut lemma_forms = Vec::new();
    let mut asserted = 0usize;
    loop {
        match reader.next_form() {
            Ok(ReadOutcome::Item(form)) => {
                if refinement.is_some() {
                    let tree = form.to_sexpr();
                    if let crate::reader::SExprKind::List(parts) = &tree.kind {
                        if parts.first().is_some_and(|head| {
                            matches!(&head.kind,
                            crate::reader::SExprKind::Atom(token) if token.text == "assert")
                        }) {
                            asserted += 1;
                            if asserted > script.roots.len() {
                                if parts.len() != 2 {
                                    return Err(Outcome::Unknown(
                                        "malformed lemma assertion".into(),
                                    ));
                                }
                                lemma_forms.push(parts[1].clone());
                                forms.push(tree);
                                continue;
                            }
                        }
                    }
                    forms.push(tree);
                }
                arithmetic.command(form);
            }
            Ok(_) => break,
            Err(e) => return Err(Outcome::Unknown(format!("abstraction text: {e:?}"))),
        }
    }
    let Some(refinement) = refinement else {
        let (answer, model) = match preparation {
            Some(preparation) if !real => arithmetic.check_model_with_integer_preparation(
                control.clone(),
                limits.unwrap_or_else(IntegerSearchLimits::corpus),
                preparation,
            ),
            _ => match limits {
                Some(limits) => arithmetic.check_model_with_integer_limits(control.clone(), limits),
                None => arithmetic.check_model(control.clone()),
            },
        };
        return match answer {
            ScriptAnswer::Sat => {
                model.ok_or_else(|| Outcome::Unknown("arithmetic sat without a model".into()))
            }
            ScriptAnswer::Unsat => Err(Outcome::Unknown(REFUTED.into())),
            ScriptAnswer::Unknown(reason) => Err(Outcome::Unknown(format!("arithmetic: {reason}"))),
            ScriptAnswer::Defect(reason) => Err(Outcome::Unknown(format!("arithmetic: {reason}"))),
        };
    };
    let mut terms = Terms {
        arena: &mut script.arena,
        functions: &script.functions,
    };
    kernel::admit(&mut terms, refinement.records, refinement.lemmas)
        .map_err(|refusal| Outcome::Unknown(format!("lemmas not admitted: {refusal:?}")))?;
    admit_round(script, &forms, refinement.lemmas, real)
        .map_err(|reason| Outcome::Unknown(format!("round not admitted: {reason}")))?;
    let mut grouped = Vec::with_capacity(refinement.records.len());
    let mut forms = lemma_forms.into_iter();
    let mut witnesses = kernel::Witnesses::default();
    let mut terms = Terms {
        arena: &mut script.arena,
        functions: &script.functions,
    };
    for &record in refinement.records {
        let count = kernel::derive(&mut terms, &mut witnesses, record)
            .map_err(|refusal| Outcome::Unknown(format!("lemmas not admitted: {refusal:?}")))?
            .len();
        let clauses: Vec<_> = forms.by_ref().take(count).collect();
        if clauses.len() != count {
            return Err(Outcome::Unknown("missing lemma clause".into()));
        }
        grouped.push(clauses);
    }
    if forms.next().is_some() {
        return Err(Outcome::Unknown("extra lemma clause".into()));
    }
    *admitted = Some(AdmittedRound {
        text: text.to_owned(),
    });
    let (answer, model, level) = match preparation {
        Some(preparation) if !real => arithmetic.check_refinement_with_integer_preparation(
            &grouped,
            refinement.required,
            control.clone(),
            preparation,
        ),
        _ => arithmetic.check_refinement(&grouped, refinement.required, control.clone()),
    };
    admitted_answer(answer, model, level, refinement.required)
}

/// A positive divisor bounds the remainder regardless of the quotient.
/// Euclidean uniqueness gives two more implications without multiplying
/// variables. If t or t - d lies in [0,d), the corresponding quotient
/// (zero or one) witnesses exactly that remainder. The premises exclude
/// zero and negative divisors.
fn remainder_implications(script: &mut Script, id: Id, linear: bool) -> Option<()> {
    let (term, divisor) = operands(script, id, "mod")?;
    let arena = &mut script.arena;
    let zero = arena.intern(Node::Number(Rational::from(0)), Sort::Int);
    let positive = arena.bool_app("<", vec![zero, divisor]);
    let lower = arena.bool_app("<=", vec![zero, id]);
    let upper = arena.bool_app("<", vec![id, divisor]);
    let bounds = arena.bool_app("and", vec![lower, upper]);
    script.roots.push(arena.implies(vec![positive], bounds));
    if !linear {
        return Some(());
    }
    let difference = arena.app("-", vec![term, divisor], Sort::Int);
    for residue in [term, difference] {
        let lower = arena.bool_app("<=", vec![zero, residue]);
        let upper = arena.bool_app("<", vec![residue, divisor]);
        let equality = arena.equal(id, residue);
        script
            .roots
            .push(arena.implies(vec![lower, upper], equality));
    }
    Some(())
}

#[path = "division_bounds.rs"]
mod division_bounds;
use division_bounds::operands;

/// Every interpretation of integer division or remainder (including its choice at
/// zero) is a binary function. Retain congruence and a few necessary
/// bounds on a private copy. A model of this copy is unusable.
fn division_congruence(script: &Script, control: &Rc<CheckControl>) -> Option<UnsatEvidenceLevel> {
    if script.arena.len() > 4096
        || ["mod", "div"].iter().any(|&op| {
            script.functions.contains_key(op) || script.constants.iter().any(|(name, _)| name == op)
        })
    {
        return None;
    }
    let mut bounded = Vec::new();
    let mut quotients = Vec::new();
    let mut nonlinear = false;
    let mut binary_products = true;
    let abstraction = Abstraction::new(script, &script.roots);
    for (i, live) in abstraction.reachable.into_iter().enumerate() {
        if !live {
            continue;
        }
        let id = i as Id;
        if let Node::App(op, args) = script.arena.node(id) {
            if op == "*" {
                binary_products &= args.len() == 2
                    && script.arena.sort(id) == &Sort::Int
                    && args.iter().all(|&arg| script.arena.sort(arg) == &Sort::Int);
                nonlinear |= args
                    .iter()
                    .all(|&arg| !matches!(script.arena.node(arg), Node::Number(_)));
            }
        }
        if operands(script, id, "div").is_some() && quotients.len() < 4 {
            quotients.push(id);
        }
        let Some((term, _)) = operands(script, id, "mod") else {
            continue;
        };
        let eligible = match script.arena.node(term) {
            Node::Var(_) | Node::Number(_) => true,
            Node::App(op, args) => {
                matches!(op.as_str(), "+" | "-" | "ite")
                    || (op == "*"
                        && args.len() == 2
                        && args
                            .iter()
                            .any(|&id| matches!(script.arena.node(id), Node::Number(_))))
            }
            _ => false,
        };
        if bounded.len() < 4 {
            bounded.push((id, eligible));
        }
    }
    if bounded.is_empty() && quotients.is_empty() {
        return None;
    }
    let mut relaxed = script.clone();
    for &(id, linear) in &bounded {
        remainder_implications(&mut relaxed, id, linear)?;
    }
    division_bounds::constrain_quotients(&mut relaxed, &quotients)?;
    // A nonlinear product can survive in a zero-divisor branch or a
    // quotient bound. The private trial can forget multiplication too:
    // actual integer multiplication interprets this binary function.
    let products = nonlinear
        && binary_products
        && !script.functions.contains_key("*")
        && !script.constants.iter().any(|(name, _)| name == "*");
    for (op, active) in [
        ("mod", !bounded.is_empty()),
        ("div", !quotients.is_empty()),
        ("*", products),
    ] {
        if !active {
            continue;
        }
        relaxed.functions.insert(
            op.to_owned(),
            super::term::Signature {
                arguments: vec![Sort::Int, Sort::Int],
                result: Sort::Int,
            },
        );
        relaxed.function_order.push(op.to_owned());
    }
    let active = Rc::new(super::head_control(control, 2_000_000));
    let level = UnsatEvidenceLevel::Lemma;
    match solve(&mut relaxed, false, false, level, &active) {
        Outcome::Unsat(proof) if proof.satisfies(level) => Some(level),
        _ => None,
    }
}

/// Before trying model repairs, check quotients and remainders.
/// The guarded identity uses the same admitted text and interval receipt
/// as the nonlinear fallback.
pub(super) fn division_refutation(
    script: &mut Script,
    required: UnsatEvidenceLevel,
    control: &Rc<CheckControl>,
) -> Option<UnsatEvidenceLevel> {
    let level = UnsatEvidenceLevel::Lemma;
    if !level.satisfies(required) {
        return None;
    }
    let guarded = |id: &Id| {
        matches!(script.arena.node(*id),Node::App(h,args)
        if h == "ite" && args.len()==3 && matches!(script.arena.node(args[2]),Node::App(op,_) if op=="mod"))
    };
    let mut found = false;
    let mut symbolic = false;
    for i in 0..script.arena.len() {
        control.poll().ok()?;
        let id = Id::try_from(i).ok()?;
        let node = script.arena.node(id);
        symbolic = symbolic
            || operands(script, id, "mod").is_some()
            || operands(script, id, "div").is_some();
        if matches!(node,Node::App(h,args)
            if matches!(h.as_str(),"="|"distinct") && args.len()==2 && args.iter().all(guarded))
        {
            found = true;
            break;
        }
    }
    if !found {
        return symbolic
            .then(|| division_congruence(script, control))
            .flatten();
    }
    let active = Rc::new(super::head_control(control, 2_000_000));
    let text = Abstraction::new(script, &script.roots)
        .print(script, &script.roots, false)
        .ok()?;
    let mut admitted = None;
    let round = Refinement {
        records: &[],
        lemmas: &[],
        required,
    };
    let _ = decide_with_integer_limits(
        script,
        &text,
        false,
        Some(round),
        &active,
        None,
        &mut admitted,
    );
    if admitted?.text != text {
        return None;
    }
    let receipt = checked_interval_refutation(&text, "QF_NIA", &active).ok()?;
    receipt.verifies(&text, &active).then_some(level)
}

fn nonlinear_candidate(
    text: &str,
    real: bool,
    control: &Rc<CheckControl>,
    admitted: Option<AdmittedRound>,
) -> Result<ScriptModel, Outcome> {
    let logic = if real { "QF_NRA" } else { "QF_NIA" };
    let mut arithmetic = ArithmeticScript::new(logic).expect("an arithmetic logic");
    let mut reader = FormReader::new("abstraction");
    reader
        .feed(text.as_bytes())
        .map_err(|e| Outcome::Unknown(format!("abstraction text: {e:?}")))?;
    reader.finish();
    while let ReadOutcome::Item(form) = reader
        .next_form()
        .map_err(|e| Outcome::Unknown(format!("abstraction text: {e:?}")))?
    {
        arithmetic.command(form);
    }
    let (answer, model) = arithmetic.check_model(control.clone());
    match answer {
        ScriptAnswer::Sat => {
            model.ok_or_else(|| Outcome::Unknown("arithmetic sat without a model".into()))
        }
        // The lane's raw refutation is not evidence. The published one is the checked
        // interval refutation of the exact text the admitted round decided, verbatim.
        ScriptAnswer::Unsat
            if admitted.as_ref().is_some_and(|round| round.text == text) && !real =>
        {
            let receipt: Option<NiaIntervalReceipt<'_>> =
                checked_interval_refutation(text, "QF_NIA", control).ok();
            match receipt {
                Some(receipt) if receipt.verifies(text, control) => {
                    Err(Outcome::Unsat(UnsatEvidenceLevel::Lemma))
                }
                _ => Err(Outcome::Unknown(REFUTED.into())),
            }
        }
        ScriptAnswer::Unsat => Err(Outcome::Unknown(REFUTED.into())),
        ScriptAnswer::Unknown(reason) => Err(Outcome::Unknown(format!("arithmetic: {reason}"))),
        ScriptAnswer::Defect(reason) => Err(Outcome::Unknown(format!("arithmetic: {reason}"))),
    }
}

fn admitted_answer(
    answer: ScriptAnswer,
    model: Option<ScriptModel>,
    level: Option<UnsatEvidenceLevel>,
    required: UnsatEvidenceLevel,
) -> Result<ScriptModel, Outcome> {
    match answer {
        ScriptAnswer::Sat => {
            model.ok_or_else(|| Outcome::Unknown("arithmetic sat without a model".into()))
        }
        ScriptAnswer::Unsat => Err(match level {
            Some(level) if level.satisfies(required) => Outcome::Unsat(level),
            _ => Outcome::Unknown(REFUTED.into()),
        }),
        ScriptAnswer::Unknown(reason) => Err(Outcome::Unknown(format!("arithmetic: {reason}"))),
        ScriptAnswer::Defect(reason) => Err(Outcome::Unknown(format!("arithmetic: {reason}"))),
    }
}

struct Abstraction {
    reachable: Vec<bool>,
    /// The fresh constant of each abstracted node.
    symbols: HashMap<Id, String>,
}

/// The Real relaxation of an integer-lane check: supplies candidates between bounded integer
/// rounds until it yields none or a bounded round refutes; later rounds stay on the admitted lane.
struct Relaxation {
    live: bool,
    probe: Probe,
}

/// Integer probes use work derived from the growing abstraction at the first refuted fix and after an answered probe.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Probe {
    /// Not yet tried.
    Untried,
    /// A round went unanswered within its bound; the relaxation keeps the later rounds.
    Unanswered,
    /// Answered; the later rounds go to the integer lane first.
    Answered,
}

impl Relaxation {
    fn candidate(
        &mut self,
        abstraction: &Abstraction,
        script: &mut Script,
        roots: &[Id],
        control: &Rc<CheckControl>,
    ) -> Option<Valued> {
        self.candidate_prepared(abstraction, script, roots, control, None)
    }

    fn candidate_prepared(
        &mut self,
        abstraction: &Abstraction,
        script: &mut Script,
        roots: &[Id],
        control: &Rc<CheckControl>,
        mut preparation: Option<&mut IncrementalPreparation>,
    ) -> Option<Valued> {
        if !self.live {
            return None;
        }
        if self.probe == Probe::Answered {
            let round = match preparation.as_deref_mut() {
                Some(preparation) => abstraction.integer_within_prepared(
                    script,
                    roots,
                    control,
                    abstraction.probe_work(),
                    Some(preparation),
                ),
                None => {
                    abstraction.integer_within(script, roots, control, abstraction.probe_work())
                }
            };
            match round {
                IntegerRound::Candidate(valued) => return Some(valued),
                IntegerRound::Refuted => {
                    self.live = false;
                    return None;
                }
                IntegerRound::Unanswered => self.probe = Probe::Unanswered,
            }
        }
        let valued = match preparation {
            Some(preparation) => abstraction.relaxed_prepared(
                script,
                roots,
                control,
                &mut self.probe,
                Some(preparation),
            ),
            None => abstraction.relaxed(script, roots, control, &mut self.probe),
        };
        self.live = valued.is_some();
        valued
    }
}

enum IntegerRound {
    Candidate(Valued),
    Refuted,
    Unanswered,
}

struct Valued {
    /// The value of every reachable node of a non-array sort.
    nodes: Vec<Option<Value>>,
    /// The value of every declared constant of a non-array sort.
    constants: HashMap<String, Value>,
    exceptional: Vec<ExceptionalModel>,
}

impl Abstraction {
    fn new(script: &Script, roots: &[Id]) -> Self {
        let arena = &script.arena;
        let mut reachable = vec![false; arena.len()];
        let mut stack: Vec<Id> = roots.to_vec();
        while let Some(id) = stack.pop() {
            if std::mem::replace(&mut reachable[id as usize], true) {
                continue;
            }
            if let Node::App(_, args) = arena.node(id) {
                stack.extend(args.iter().filter(|&&a| !reachable[a as usize]));
            }
        }
        let mut symbols = HashMap::new();
        for (index, &live) in reachable.iter().enumerate() {
            let id = index as Id;
            if !live {
                continue;
            }
            if let Node::App(head, args) = arena.node(id) {
                let sort = arena.sort(id);
                let abstracted = match head.as_str() {
                    "select" => !sort.is_array(),
                    "=" => arena.sort(args[0]).is_array(),
                    name => script.functions.contains_key(name) && !sort.is_array(),
                };
                if abstracted {
                    symbols.insert(id, format!("a{id}"));
                }
            }
        }
        Self { reachable, symbols }
    }

    /// The abstract problem as an arithmetic script: declarations, shared subterms as nullary
    /// definitions, and one assertion per root.
    fn print(&self, script: &Script, roots: &[Id], real: bool) -> Result<String, String> {
        let arena = &script.arena;
        let mut parents: HashMap<Id, u32> = HashMap::new();
        let mut seen = vec![false; arena.len()];
        let mut stack: Vec<Id> = Vec::new();
        for &root in roots {
            *parents.entry(root).or_default() += 1;
            stack.push(root);
        }
        while let Some(id) = stack.pop() {
            if std::mem::replace(&mut seen[id as usize], true) || self.symbols.contains_key(&id) {
                continue;
            }
            if let Node::App(_, args) = arena.node(id) {
                for &a in args {
                    *parents.entry(a).or_default() += 1;
                    if !seen[a as usize] {
                        stack.push(a);
                    }
                }
            }
        }
        let shared: HashSet<Id> = parents
            .iter()
            .filter(|&(id, &count)| {
                count > 1
                    && !self.symbols.contains_key(id)
                    && matches!(arena.node(*id), Node::App(..))
            })
            .map(|(&id, _)| id)
            .collect();
        let mut text = String::new();
        // Every name in the abstract problem is generated from a node id or a witness number:
        // `v` constants, `a` abstracted terms, `w` witnesses, `d` shared subterms. No input name
        // is printed, so none can alias a generated one.
        for (name, sort) in &script.constants {
            if !sort.is_array() {
                let id = constant_id(script, name)?;
                text.push_str(&format!(
                    "(declare-fun v{id} () {})\n",
                    arithmetic_sort(sort, real)
                ));
            }
        }
        let mut symbols: Vec<(&Id, &String)> = self.symbols.iter().collect();
        symbols.sort();
        for (&id, name) in symbols {
            text.push_str(&format!(
                "(declare-fun {name} () {})\n",
                arithmetic_sort(arena.sort(id), real)
            ));
        }
        for (index, &live) in self.reachable.iter().enumerate() {
            if let (true, Node::Fresh(n)) = (live, arena.node(index as Id)) {
                text.push_str(&format!(
                    "(declare-fun w{n} () {})\n",
                    if real { "Real" } else { "Int" }
                ));
            }
        }
        let mut ordered: Vec<Id> = shared.iter().copied().collect();
        ordered.sort_unstable();
        for id in ordered {
            text.push_str(&format!(
                "(define-fun d{id} () {} ",
                arithmetic_sort(arena.sort(id), real)
            ));
            self.write(script, id, &shared, real, &mut text)?;
            text.push_str(")\n");
        }
        for &root in roots {
            text.push_str("(assert ");
            if shared.contains(&root) {
                text.push_str(&format!("d{root}"));
            } else {
                self.write(script, root, &shared, real, &mut text)?;
            }
            text.push_str(")\n");
        }
        Ok(text)
    }

    /// Writes `top` as abstract source; its children by name when abstracted or shared.
    fn write(
        &self,
        script: &Script,
        top: Id,
        shared: &HashSet<Id>,
        real: bool,
        text: &mut String,
    ) -> Result<(), String> {
        enum Step {
            Term(Id, bool),
            Close,
        }
        let arena = &script.arena;
        let mut steps = vec![Step::Term(top, true)];
        while let Some(step) = steps.pop() {
            let id = match step {
                Step::Close => {
                    text.push(')');
                    continue;
                }
                Step::Term(id, first) => {
                    if !first {
                        text.push(' ');
                    }
                    id
                }
            };
            if let Some(name) = self.symbols.get(&id) {
                text.push_str(name);
                continue;
            }
            if id != top && shared.contains(&id) {
                text.push_str(&format!("d{id}"));
                continue;
            }
            match arena.node(id) {
                Node::Number(n) => text.push_str(&number(n, real)),
                Node::Bool(b) => text.push_str(if *b { "true" } else { "false" }),
                Node::Var(_) => text.push_str(&format!("v{id}")),
                Node::Fresh(n) => text.push_str(&format!("w{n}")),
                Node::Param(..) => return Err("a parameter outside its definition".into()),
                Node::App(head, args) => {
                    if arena.sort(id).is_array() {
                        return Err("an array term outside a select or an equality".into());
                    }
                    text.push('(');
                    text.push_str(head);
                    steps.push(Step::Close);
                    for &a in args.iter().rev() {
                        steps.push(Step::Term(a, false));
                    }
                }
            }
        }
        Ok(())
    }

    /// An integer candidate from the abstract problem solved over the reals: independent integer
    /// scalars rounded to the nearest integer, every root true on the recomputed values. A
    /// falsified candidate fixes one fractional scalar at its nearest integer before the next
    /// solve; a refuted fix is retried once at the scalar's other integer neighbour, so each scalar
    /// takes at most two values. Before the check's first such retry, the integer lane decides the
    /// round within its abstraction-sized work: it returns a candidate or ends the relaxation on refutation. None for
    /// integer-only operators and for array terms, whose rounded candidates cost more refinement
    /// rounds than the integer lane's.
    fn relaxed(
        &self,
        script: &mut Script,
        roots: &[Id],
        control: &Rc<CheckControl>,
        probe: &mut Probe,
    ) -> Option<Valued> {
        self.relaxed_prepared(script, roots, control, probe, None)
    }

    fn relaxed_prepared(
        &self,
        script: &mut Script,
        roots: &[Id],
        control: &Rc<CheckControl>,
        probe: &mut Probe,
        mut preparation: Option<&mut IncrementalPreparation>,
    ) -> Option<Valued> {
        for (index, &live) in self.reachable.iter().enumerate() {
            let id = index as Id;
            if live
                && (script.arena.sort(id).is_array()
                    || matches!(script.arena.node(id), Node::App(head, _) if matches!(head.as_str(), "div" | "mod" | "abs")))
            {
                return None;
            }
        }
        let mut text = self.print(script, roots, true).ok()?;
        let mut fixed = HashSet::new();
        // The text before the latest fix, and that fix at the other neighbour, while untried.
        let mut retry: Option<(usize, String)> = None;
        let satisfies = |candidate: &Valued| {
            roots
                .iter()
                .all(|&id| matches!(candidate.nodes[id as usize], Some(Value::Bool(true))))
        };
        loop {
            let model = match decide(script, &text, true, None, control) {
                Ok(model) => model,
                Err(_) => {
                    let (length, other) = retry.take()?;
                    if *probe == Probe::Untried {
                        *probe = Probe::Unanswered;
                        let budget = self.probe_work();
                        let round = match preparation.as_deref_mut() {
                            Some(preparation) => self.integer_within_prepared(
                                script,
                                roots,
                                control,
                                budget,
                                Some(preparation),
                            ),
                            None => self.integer_within(script, roots, control, budget),
                        };
                        match round {
                            IntegerRound::Candidate(valued) => {
                                *probe = Probe::Answered;
                                return Some(valued);
                            }
                            IntegerRound::Refuted => {
                                *probe = Probe::Answered;
                                return None;
                            }
                            IntegerRound::Unanswered => {}
                        }
                    }
                    text.truncate(length);
                    text.push_str(&other);
                    continue;
                }
            };
            let valued = self.values(script, &model, true).ok()?;
            if satisfies(&valued) {
                return Some(valued);
            }
            let (id, symbol, value) = self.fractional(script, &model, &fixed)?;
            fixed.insert(id);
            // Keep the nearest-neighbour retry for a single fractional scalar.
            if fixed.len() == 1 && self.fractional(script, &model, &fixed).is_some() {
                control.poll().ok()?;
                if let Some(candidate) = self
                    .separate_fractions(script, &model, &valued)
                    .ok()
                    .filter(satisfies)
                {
                    return Some(candidate);
                }
            }
            let nearest = (value.clone() + Rational::from((1, 2))).floor();
            let other = if nearest > value {
                value.floor()
            } else {
                value.ceil()
            };
            let fix =
                |integer: &Rational| format!("(assert (= {symbol} {}))\n", number(integer, true));
            retry = Some((text.len(), fix(&other)));
            text.push_str(&fix(&nearest));
        }
    }

    fn probe_work(&self) -> usize {
        self.reachable.len().max(1)
    }

    /// The bounded integer round's candidate, unpublished refutation, or miss.
    fn integer_within(
        &self,
        script: &mut Script,
        roots: &[Id],
        control: &Rc<CheckControl>,
        budget: usize,
    ) -> IntegerRound {
        self.integer_within_prepared(script, roots, control, budget, None)
    }

    fn integer_within_prepared(
        &self,
        script: &mut Script,
        roots: &[Id],
        control: &Rc<CheckControl>,
        budget: usize,
        preparation: Option<&mut IncrementalPreparation>,
    ) -> IntegerRound {
        let Ok(text) = self.print(script, roots, false) else {
            return IntegerRound::Unanswered;
        };
        let limits = IntegerSearchLimits {
            branches: budget,
            pivots: budget.saturating_pow(2),
            ..IntegerSearchLimits::corpus()
        };
        let mut admitted = None;
        let result = match preparation {
            Some(preparation) => decide_prepared(
                script,
                &text,
                false,
                None,
                control,
                PreparedSearch {
                    limits: Some(limits),
                    preparation: Some(preparation),
                    admitted: &mut admitted,
                },
            ),
            None => decide_with_integer_limits(
                script,
                &text,
                false,
                None,
                control,
                Some(limits),
                &mut admitted,
            ),
        };
        match result {
            Ok(model) => match self.values(script, &model, false) {
                Ok(valued) => IntegerRound::Candidate(valued),
                Err(_) => IntegerRound::Unanswered,
            },
            Err(Outcome::Unknown(reason)) if reason == REFUTED => IntegerRound::Refuted,
            Err(_) => IntegerRound::Unanswered,
        }
    }

    /// The first independent integer scalar not yet fixed whose Real value is fractional.
    fn fractional(
        &self,
        script: &Script,
        model: &ScriptModel,
        fixed: &HashSet<Id>,
    ) -> Option<(Id, String, Rational)> {
        for (index, &live) in self.reachable.iter().enumerate() {
            let id = index as Id;
            if !live || fixed.contains(&id) || *script.arena.sort(id) != Sort::Int {
                continue;
            }
            let symbol = match script.arena.node(id) {
                Node::Var(_) => format!("v{id}"),
                Node::Fresh(n) => format!("w{n}"),
                Node::App(_, _) => match self.symbols.get(&id) {
                    Some(symbol) => symbol.clone(),
                    None => continue,
                },
                _ => continue,
            };
            let Value::Number(value) = parse(model.value(&symbol)?, &Sort::Int).ok()? else {
                return None;
            };
            if *value.denom() != 1 {
                return Some((id, symbol, value));
            }
        }
        None
    }

    fn values(
        &self,
        script: &Script,
        model: &ScriptModel,
        round_integers: bool,
    ) -> Result<Valued, String> {
        self.evaluate(script, model, |text, sort| {
            candidate_value(text, sort, round_integers)
        })
    }

    /// Nearest rounding can collapse many distinct function results. Translate
    /// each fractional class into its own integer range, preserving differences
    /// within a class. Order between classes and general arithmetic can change,
    /// so the caller must check all roots again.
    fn separate_fractions(
        &self,
        script: &Script,
        model: &ScriptModel,
        rounded: &Valued,
    ) -> Result<Valued, String> {
        let mut radius = Rational::from(0);
        for value in rounded.nodes.iter().flatten() {
            if let Value::Number(n) = value {
                radius = radius.max(n.clone().abs());
            }
        }
        // A floor differs from its nearest integer by at most one.
        let stride: Rational = radius.ceil() * 2 + 3;
        let mut classes = HashMap::new();
        self.evaluate(script, model, |text, sort| {
            let value = parse(text, sort)?;
            match value {
                Value::Number(n) if *sort == Sort::Int && n.denom() != &1 => {
                    let floor = n.clone().floor();
                    let index = classes.len() + 1;
                    let class = *classes.entry(n - &floor).or_insert(index);
                    Ok(Value::Number(floor + stride.clone() * class))
                }
                other => Ok(other),
            }
        })
    }

    fn evaluate(
        &self,
        script: &Script,
        model: &ScriptModel,
        mut scalar: impl FnMut(&str, &Sort) -> Result<Value, String>,
    ) -> Result<Valued, String> {
        let arena = &script.arena;
        let mut exceptional = model.exceptional().to_vec();
        let mut constants = HashMap::new();
        for (name, sort) in &script.constants {
            if !sort.is_array() {
                let symbol = format!("v{}", constant_id(script, name)?);
                let text = model
                    .value(&symbol)
                    .ok_or_else(|| format!("no arithmetic value for {symbol}"))?;
                constants.insert(name.clone(), scalar(text, sort)?);
            }
        }
        let mut nodes: Vec<Option<Value>> = vec![None; self.reachable.len()];
        for (index, &live) in self.reachable.iter().enumerate() {
            let id = index as Id;
            let sort = arena.sort(id);
            if !live || sort.is_array() {
                continue;
            }
            let value = if let Some(symbol) = self.symbols.get(&id) {
                let text = model
                    .value(symbol)
                    .ok_or_else(|| format!("no arithmetic value for {symbol}"))?;
                scalar(text, sort)?
            } else {
                match arena.node(id) {
                    Node::Number(n) => Value::Number(n.clone()),
                    Node::Bool(b) => Value::Bool(*b),
                    Node::Var(name) => constants
                        .get(name)
                        .cloned()
                        .ok_or_else(|| format!("no arithmetic value for {name}"))?,
                    Node::Fresh(n) => {
                        let symbol = format!("w{n}");
                        let text = model
                            .value(&symbol)
                            .ok_or_else(|| format!("no arithmetic value for {symbol}"))?;
                        scalar(text, sort)?
                    }
                    Node::Param(..) => return Err("a parameter outside its definition".into()),
                    Node::App(head, args) => {
                        let values: Vec<&Value> = args
                            .iter()
                            .map(|&a| nodes[a as usize].as_ref())
                            .collect::<Option<_>>()
                            .ok_or("an operator over an unvalued term")?;
                        builtin(head, &values).or_else(|reason| match values.as_slice() {
                            [Value::Number(numerator), Value::Number(divisor)] if *divisor == 0 => {
                                ExceptionalModel::at_zero(&mut exceptional, head, numerator)
                                    .map(Value::Number)
                                    .ok_or(reason)
                            }
                            _ => Err(reason),
                        })?
                    }
                }
            };
            nodes[index] = Some(value);
        }
        Ok(Valued {
            nodes,
            constants,
            exceptional,
        })
    }
}

fn arithmetic_sort(sort: &Sort, real: bool) -> String {
    if real && *sort == Sort::Int {
        "Real".into()
    } else {
        sort.text()
    }
}

fn candidate_value(text: &str, sort: &Sort, round_integers: bool) -> Result<Value, String> {
    let value = parse(text, sort)?;
    match value {
        Value::Number(number) if round_integers && *sort == Sort::Int => {
            Ok(Value::Number((number + Rational::from((1, 2))).floor()))
        }
        value => Ok(value),
    }
}

/// The node of declared constant `name`; the reader interns one per declaration.
fn constant_id(script: &Script, name: &str) -> Result<Id, String> {
    script
        .arena
        .lookup(&Node::Var(name.to_owned()))
        .ok_or_else(|| format!("constant {name} has no node"))
}

fn number(n: &Rational, real: bool) -> String {
    let magnitude = rug::Integer::from(n.numer().abs_ref());
    let text = match (real, *n.denom() == 1) {
        (false, _) => magnitude.to_string(),
        (true, true) => format!("{magnitude}.0"),
        (true, false) => format!("(/ {magnitude}.0 {}.0)", n.denom()),
    };
    if *n.numer() < 0 {
        format!("(- {text})")
    } else {
        text
    }
}

/// A printed arithmetic model value: a numeral or decimal, `(- v)`, `(/ a b)`, or a Boolean.
fn parse(text: &str, sort: &Sort) -> Result<Value, String> {
    if *sort == Sort::Bool {
        return match text {
            "true" => Ok(Value::Bool(true)),
            "false" => Ok(Value::Bool(false)),
            other => Err(format!("a Bool value {other}")),
        };
    }
    fn rational(text: &str) -> Option<Rational> {
        let text = text.trim();
        if let Some(inner) = text.strip_prefix("(- ").and_then(|t| t.strip_suffix(')')) {
            return rational(inner).map(|v| -v);
        }
        if let Some(inner) = text.strip_prefix("(/ ").and_then(|t| t.strip_suffix(')')) {
            let (a, b) = inner.split_once(' ')?;
            let (a, b) = (rational(a)?, rational(b)?);
            return (b != 0).then(|| a / b);
        }
        if text.contains('.') {
            return super::term::decimal(text);
        }
        text.parse::<rug::Integer>().ok().map(Rational::from)
    }
    rational(text)
        .map(Value::Number)
        .ok_or_else(|| format!("an arithmetic value {text}"))
}

fn number_of(value: &Value) -> Result<&Rational, String> {
    match value {
        Value::Number(n) => Ok(n),
        _ => Err("a number expected".into()),
    }
}

fn bool_of(value: &Value) -> Result<bool, String> {
    match value {
        Value::Bool(b) => Ok(*b),
        _ => Err("a Boolean expected".into()),
    }
}

/// The value of a built-in operator; `/`, `div` and `mod` by zero are refused, since their value
/// is the model's choice.
pub(super) fn builtin(head: &str, values: &[&Value]) -> Result<Value, String> {
    let numbers = || {
        values
            .iter()
            .map(|v| number_of(v))
            .collect::<Result<Vec<_>, _>>()
    };
    let bools = || {
        values
            .iter()
            .map(|v| bool_of(v))
            .collect::<Result<Vec<_>, _>>()
    };
    let chain = |test: fn(&Rational, &Rational) -> bool| -> Result<Value, String> {
        let n = numbers()?;
        Ok(Value::Bool(n.windows(2).all(|w| test(w[0], w[1]))))
    };
    Ok(match head {
        "not" => Value::Bool(!bool_of(values[0])?),
        "and" => Value::Bool(bools()?.into_iter().all(|b| b)),
        "or" => Value::Bool(bools()?.into_iter().any(|b| b)),
        "xor" => Value::Bool(bools()?.into_iter().fold(false, |a, b| a ^ b)),
        "=>" => {
            let b = bools()?;
            let (last, premises) = b.split_last().expect("arity checked");
            Value::Bool(premises.iter().rev().fold(*last, |acc, &p| !p || acc))
        }
        "=" => Value::Bool(values.windows(2).all(|w| w[0] == w[1])),
        "distinct" => {
            let mut seen = HashSet::new();
            Value::Bool(values.iter().all(|v| seen.insert(*v)))
        }
        "<" => chain(|a, b| a < b)?,
        "<=" => chain(|a, b| a <= b)?,
        ">" => chain(|a, b| a > b)?,
        ">=" => chain(|a, b| a >= b)?,
        "+" => Value::Number(numbers()?.into_iter().fold(Rational::new(), |a, b| a + b)),
        "*" => Value::Number(numbers()?.into_iter().fold(Rational::from(1), |a, b| a * b)),
        "-" => {
            let n = numbers()?;
            if n.len() == 1 {
                Value::Number(-n[0].clone())
            } else {
                Value::Number(n[1..].iter().fold(n[0].clone(), |a, &b| a - b))
            }
        }
        "/" => {
            let n = numbers()?;
            let mut acc = n[0].clone();
            for &d in &n[1..] {
                if *d == 0 {
                    return Err("division by zero".into());
                }
                acc /= d;
            }
            Value::Number(acc)
        }
        "div" | "mod" => {
            let n = numbers()?;
            let (a, b) = (n[0].numer(), n[1].numer());
            if *b == 0 {
                return Err("integer division by zero".into());
            }
            // Euclidean: the remainder is non-negative.
            let mut r = rug::Integer::from(a % b);
            if r < 0 {
                r += rug::Integer::from(b.abs_ref());
            }
            let q = rug::Integer::from(a - &r) / b;
            Value::Number(Rational::from(if head == "div" { q } else { r }))
        }
        "abs" => Value::Number(Rational::from(number_of(values[0])?.abs_ref())),
        "ite" => {
            if bool_of(values[0])? {
                values[1].clone()
            } else {
                values[2].clone()
            }
        }
        other => return Err(format!("operator {other}")),
    })
}

/// A read of an array class at one index value. A select `select(a, i)` reads `a`; a store
/// `store(b, j, e)` reads itself at `j` with the value of `e` (read over write, hit). A read moves
/// from a store's class to its base's class and back at every index value other than the store's,
/// retaining the store and equality edges needed to derive elementary read clauses on a conflict.
#[derive(Clone)]
struct Read {
    /// The term the read's value is: the select, or the stored element.
    origin: Id,
    /// The read's index term.
    index: Id,
    at: Rational,
    value: Read2,
    /// The array term where the read entered its current class.
    arrived: Id,
    path: Vec<ReadStep>,
}

#[derive(Clone, Copy)]
enum ReadStep {
    Hit(Id),
    Miss(Id),
    Equality(Id),
}

#[derive(Clone)]
enum Read2 {
    Scalar(Value),
    /// An array read by a nested select or stored as an element, compared by class.
    Array(Id),
}

#[derive(Default)]
struct Arrays {
    parent: HashMap<Id, Id>,
    /// Asserted-true array equalities: each array term's neighbours, with the equality atom.
    edges: HashMap<Id, Vec<(Id, Id)>>,
    members: HashMap<Id, Vec<Id>>,
    /// The first read of each class at each index value.
    reads: HashMap<Id, HashMap<Rational, Read>>,
    values: HashMap<Id, Rc<ArrayValue>>,
    /// Classes joined by store-to-base steps share a default: one per family root.
    family: HashMap<Id, Id>,
    defaults: HashMap<Id, Value>,
}

impl Arrays {
    fn find(&mut self, id: Id) -> Id {
        let mut root = id;
        while let Some(&p) = self.parent.get(&root) {
            if p == root {
                break;
            }
            root = p;
        }
        let mut node = id;
        while node != root {
            let next = *self.parent.get(&node).unwrap_or(&root);
            self.parent.insert(node, root);
            node = next;
        }
        self.parent.entry(root).or_insert(root);
        root
    }

    fn union(&mut self, a: Id, b: Id) {
        let (ra, rb) = (self.find(a), self.find(b));
        if ra != rb {
            self.parent.insert(ra, rb);
        }
    }

    fn family_root(&mut self, class: Id) -> Id {
        let mut root = class;
        while let Some(&p) = self.family.get(&root) {
            if p == root {
                break;
            }
            root = p;
        }
        self.family.insert(class, root);
        root
    }

    /// The asserted equalities joining `a` to `b`, two terms of one class (breadth-first over
    /// true equalities).
    fn path(&self, a: Id, b: Id) -> Result<Vec<Id>, String> {
        if a == b {
            return Ok(Vec::new());
        }
        let mut previous: HashMap<Id, (Id, Id)> = HashMap::new();
        let mut queue = VecDeque::from([a]);
        let mut visited = HashSet::from([a]);
        while let Some(node) = queue.pop_front() {
            if node == b {
                break;
            }
            for &(next, atom) in self.edges.get(&node).into_iter().flatten() {
                if visited.insert(next) {
                    previous.insert(next, (node, atom));
                    queue.push_back(next);
                }
            }
        }
        let mut atoms = Vec::new();
        let mut node = b;
        while node != a {
            let &(from, atom) = previous
                .get(&node)
                .ok_or("two array terms of one class without an equality path")?;
            atoms.push(atom);
            node = from;
        }
        Ok(atoms)
    }
}

struct Finder<'a> {
    script: &'a mut Script,
    abstraction: &'a Abstraction,
    vals: &'a [Option<Value>],
    /// Instances without a record.
    lemmas: Vec<Id>,
    /// Instances requested by record: the kernel derives their clauses.
    records: Vec<LemmaRecord>,
    requested: HashSet<LemmaRecord>,
    witnesses: &'a mut kernel::Witnesses,
    arrays: Arrays,
}

impl Finder<'_> {
    fn lemma_limit(&self) -> usize {
        lemma_limit(self.abstraction.reachable.len())
    }

    fn val(&self, id: Id) -> Option<&Value> {
        self.vals.get(id as usize).and_then(Option::as_ref)
    }

    fn live(&self, id: Id) -> bool {
        self.abstraction
            .reachable
            .get(id as usize)
            .copied()
            .unwrap_or(false)
    }

    fn lemma(&mut self, premises: Vec<Id>, conclusion: Id) {
        if self.lemmas.len() + self.records.len() < self.lemma_limit() {
            let lemma = self.script.arena.implies(premises, conclusion);
            self.lemmas.push(lemma);
        }
    }

    fn orient_equality(&mut self, atom: Id) -> Result<(), String> {
        let terms = Terms {
            arena: &mut self.script.arena,
            functions: &self.script.functions,
        };
        let (left, right) = match terms.array_equality(atom) {
            Some([left, right]) => (*left, *right),
            _ => return Err("invalid array equality orientation".into()),
        };
        if self.script.arena.equal(left, right) == atom {
            return Ok(());
        }
        let record = LemmaRecord::ArrayEqualityOrientation { equality: atom };
        self.record(record);
        if !self.requested.contains(&record) {
            return Err("array lemma work bound".into());
        }
        Ok(())
    }

    fn record(&mut self, record: LemmaRecord) {
        if self.lemmas.len() + self.records.len() < self.lemma_limit()
            && self.requested.insert(record)
        {
            self.records.push(record);
        }
    }

    fn read_at(&mut self, array: Id, index: Id) -> Id {
        let element = self
            .script
            .arena
            .sort(array)
            .element()
            .cloned()
            .expect("an array");
        self.script.arena.app("select", vec![array, index], element)
    }

    fn read_step(&mut self, step: ReadStep, index: Id) -> Result<[Id; 2], String> {
        let edge = match step {
            ReadStep::Hit(array) => {
                let read = self.read_at(array, index);
                self.record(LemmaRecord::RowHit { read });
                let Node::App(_, args) = self.script.arena.node(array) else {
                    unreachable!("a store")
                };
                [read, args[2]]
            }
            ReadStep::Miss(array) => {
                let read = self.read_at(array, index);
                self.record(LemmaRecord::RowMiss { read });
                let Node::App(_, args) = self.script.arena.node(array) else {
                    unreachable!("a store")
                };
                let base = args[0];
                [read, self.read_at(base, index)]
            }
            ReadStep::Equality(atom) => {
                self.orient_equality(atom)?;
                let Node::App(_, args) = self.script.arena.node(atom) else {
                    unreachable!("an array equality")
                };
                let (left, right) = (args[0], args[1]);
                let first = self.read_at(left, index);
                let second = self.read_at(right, index);
                if first != second {
                    self.record(LemmaRecord::ReadCongruence { first, second });
                }
                [first, second]
            }
        };
        Ok(edge)
    }

    fn read_path(&mut self, path: &[Id], index: Id) -> Result<Vec<[Id; 2]>, String> {
        let mut edges = Vec::with_capacity(path.len());
        for &atom in path {
            edges.push(self.read_step(ReadStep::Equality(atom), index)?);
        }
        Ok(edges)
    }

    fn close_array_path(
        &mut self,
        mut first: Id,
        mut second: Id,
        mut edges: Vec<[Id; 2]>,
    ) -> Result<(), String> {
        while self.script.arena.sort(first).is_array() {
            let witness = self.extensionality(first, second)?;
            first = self.read_at(first, witness);
            second = self.read_at(second, witness);
            for edge in &mut edges {
                edge[0] = self.read_at(edge[0], witness);
                edge[1] = self.read_at(edge[1], witness);
                if edge[0] != edge[1] {
                    self.record(LemmaRecord::ReadCongruence {
                        first: edge[0],
                        second: edge[1],
                    });
                }
            }
        }
        Ok(())
    }

    fn read_premises(&mut self, read: &Read) -> Vec<Id> {
        let mut premises = Vec::new();
        for &step in &read.path {
            match step {
                ReadStep::Hit(_) => {}
                ReadStep::Equality(atom) => premises.push(atom),
                ReadStep::Miss(store) => {
                    let Node::App(_, args) = self.script.arena.node(store) else {
                        unreachable!("a store")
                    };
                    let equal = self.script.arena.equal(read.index, args[1]);
                    premises.push(self.script.arena.bool_app("not", vec![equal]));
                }
            }
        }
        premises
    }

    fn read_conflict(&mut self, first: &Read, second: &Read) -> Result<(), String> {
        let path = self.arrays.path(first.arrived, second.arrived)?;
        let mut premises = self.read_premises(first);
        premises.extend(self.read_premises(second));
        premises.extend(&path);
        if first.index != second.index {
            premises.push(self.script.arena.equal(first.index, second.index));
        }
        let conclusion = self.script.arena.equal(first.origin, second.origin);
        self.lemma(premises, conclusion);
        let mut edges = Vec::new();
        for read in [first, second] {
            for &step in &read.path {
                edges.push(self.read_step(step, read.index)?);
            }
        }
        edges.extend(self.read_path(&path, first.index)?);
        let left = self.read_at(second.arrived, first.index);
        let right = self.read_at(second.arrived, second.index);
        if left != right {
            self.record(LemmaRecord::ReadCongruence {
                first: left,
                second: right,
            });
        }
        edges.push([left, right]);
        self.close_array_path(first.origin, second.origin, edges)?;
        Ok(())
    }

    fn extensionality(&mut self, left: Id, right: Id) -> Result<Id, String> {
        let (left, right) = (left.min(right), left.max(right));
        if self.lemmas.len() + self.records.len() >= self.lemma_limit() {
            return Err("array lemma work bound".into());
        }
        let number = self
            .witnesses
            .number(
                &Terms {
                    arena: &mut self.script.arena,
                    functions: &self.script.functions,
                },
                left,
                right,
            )
            .map_err(|reason| format!("array witness refused: {reason:?}"))?;
        self.record(LemmaRecord::Extensionality { left, right });
        Ok(self.script.arena.intern(Node::Fresh(number), Sort::Int))
    }

    fn run(&mut self, constants: &HashMap<String, Value>) -> Result<Option<Model>, String> {
        let live: Vec<Id> = (0..self.abstraction.reachable.len())
            .filter(|&i| self.abstraction.reachable[i])
            .map(|i| i as Id)
            .collect();
        self.arrays_phase(&live)?;
        if !self.lemmas.is_empty() || !self.records.is_empty() {
            // Array values are not built yet: collect scalar congruence records too.
            self.congruence(&live, true)?;
            return Ok(None);
        }
        let groups = self.congruence(&live, false)?;
        if !self.lemmas.is_empty() || !self.records.is_empty() {
            return Ok(None);
        }
        let mut model = Model::default();
        for (name, sort) in &self.script.constants.clone() {
            let value = if sort.is_array() {
                let var = self
                    .script
                    .arena
                    .intern(Node::Var(name.clone()), sort.clone());
                if self.live(var) {
                    Value::Array(self.array_value(var)?)
                } else {
                    zero(sort)
                }
            } else {
                constants
                    .get(name)
                    .cloned()
                    .ok_or_else(|| format!("no value for {name}"))?
            };
            model.constants.insert(name.clone(), value);
        }
        for name in &self.script.function_order {
            model.functions.insert(name.clone(), Table::default());
        }
        for ((name, arguments), (_, result)) in groups {
            let table = model.functions.get_mut(&name).expect("a declared function");
            table.rows.push((arguments, result));
        }
        Ok(Some(model))
    }

    fn scalar(&self, id: Id) -> Result<Value, String> {
        self.val(id)
            .cloned()
            .ok_or_else(|| "an unvalued scalar term".into())
    }

    fn read_value(&self, id: Id) -> Result<Read2, String> {
        if self.script.arena.sort(id).is_array() {
            Ok(Read2::Array(id))
        } else {
            Ok(Read2::Scalar(self.scalar(id)?))
        }
    }

    fn differs(&mut self, a: &Read2, b: &Read2) -> bool {
        match (a, b) {
            (Read2::Scalar(x), Read2::Scalar(y)) => x != y,
            (Read2::Array(x), Read2::Array(y)) => self.arrays.find(*x) != self.arrays.find(*y),
            _ => true,
        }
    }

    fn arrays_phase(&mut self, live: &[Id]) -> Result<(), String> {
        let arena = &self.script.arena;
        let terms: Vec<Id> = live
            .iter()
            .copied()
            .filter(|&id| arena.sort(id).is_array())
            .collect();
        if terms.is_empty() {
            return Ok(());
        }
        let mut false_atoms = Vec::new();
        for &id in live {
            let Node::App(head, args) = self.script.arena.node(id) else {
                continue;
            };
            if head != "=" || !self.script.arena.sort(args[0]).is_array() {
                continue;
            }
            if args.len() != 2 {
                return Err("an array equality of arity other than 2".into());
            }
            let (a, b) = (args[0], args[1]);
            match self.val(id) {
                Some(Value::Bool(true)) => {
                    self.arrays.union(a, b);
                    self.arrays.edges.entry(a).or_default().push((b, id));
                    self.arrays.edges.entry(b).or_default().push((a, id));
                }
                Some(Value::Bool(false)) => false_atoms.push((id, a, b)),
                _ => return Err("an unvalued array equality".into()),
            }
        }
        // Classes, their stores, and the stores over each class.
        let mut stores_in: HashMap<Id, Vec<Id>> = HashMap::new();
        let mut stores_over: HashMap<Id, Vec<Id>> = HashMap::new();
        let mut queue: VecDeque<Read> = VecDeque::new();
        for &t in &terms {
            let class = self.arrays.find(t);
            self.arrays.members.entry(class).or_default().push(t);
            if let Node::App(head, args) = self.script.arena.node(t).clone() {
                if head == "store" {
                    let base = self.arrays.find(args[0]);
                    stores_in.entry(class).or_default().push(t);
                    stores_over.entry(base).or_default().push(t);
                    let (rc, rb) = (
                        self.arrays.family_root(class),
                        self.arrays.family_root(base),
                    );
                    if rc != rb {
                        self.arrays.family.insert(rc, rb);
                    }
                    queue.push_back(Read {
                        origin: args[2],
                        index: args[1],
                        at: number_of(&self.scalar(args[1])?)?.clone(),
                        value: self.read_value(args[2])?,
                        arrived: t,
                        path: vec![ReadStep::Hit(t)],
                    });
                }
            }
        }
        for &id in live {
            if let Node::App(head, args) = self.script.arena.node(id).clone() {
                if head == "select" {
                    queue.push_back(Read {
                        origin: id,
                        index: args[1],
                        at: number_of(&self.scalar(args[1])?)?.clone(),
                        value: self.read_value(id)?,
                        arrived: args[0],
                        path: Vec::new(),
                    });
                }
            }
        }
        // Propagate every read to a fixed point; a disagreement is a lemma, and stops that read.
        let mut seen: HashSet<(Id, Id, Id)> = HashSet::new();
        while let Some(read) = queue.pop_front() {
            if self.lemmas.len() + self.records.len() >= self.lemma_limit() {
                return Ok(());
            }
            let class = self.arrays.find(read.arrived);
            if !seen.insert((read.origin, read.index, class)) {
                continue;
            }
            let first = self
                .arrays
                .reads
                .get(&class)
                .and_then(|reads| reads.get(&read.at))
                .cloned();
            if let Some(first) = first {
                if first.origin != read.origin && self.differs(&first.value, &read.value) {
                    self.read_conflict(&first, &read)?;
                }
                continue;
            }
            self.arrays
                .reads
                .entry(class)
                .or_default()
                .insert(read.at.clone(), read.clone());
            let down: Vec<Id> = stores_in.get(&class).cloned().unwrap_or_default();
            let up: Vec<Id> = stores_over.get(&class).cloned().unwrap_or_default();
            for (store, downward) in down
                .into_iter()
                .map(|s| (s, true))
                .chain(up.into_iter().map(|s| (s, false)))
            {
                let Node::App(_, args) = self.script.arena.node(store).clone() else {
                    unreachable!("a store")
                };
                let (base, key) = (args[0], args[1]);
                if *number_of(&self.scalar(key)?)? == read.at {
                    continue;
                }
                // Down: from the store's class to its base. Up: from the base's class to the store.
                let (from, to) = if downward {
                    (store, base)
                } else {
                    (base, store)
                };
                let mut path = read.path.clone();
                path.extend(
                    self.arrays
                        .path(read.arrived, from)?
                        .into_iter()
                        .map(ReadStep::Equality),
                );
                path.push(ReadStep::Miss(store));
                queue.push_back(Read {
                    arrived: to,
                    path,
                    ..read.clone()
                });
            }
        }
        // An equality asserted false between arrays of one class.
        for &(atom, a, b) in &false_atoms {
            if self.arrays.find(a) == self.arrays.find(b) {
                let path = self.arrays.path(a, b)?;
                self.lemma(path.clone(), atom);
                if a != b {
                    self.orient_equality(atom)?;
                    let witness = self.extensionality(a, b)?;
                    let edges = self.read_path(&path, witness)?;
                    let first = self.read_at(a, witness);
                    let second = self.read_at(b, witness);
                    self.close_array_path(first, second, edges)?;
                }
            }
        }
        if !self.lemmas.is_empty() || !self.records.is_empty() {
            return Ok(());
        }
        // Distinct defaults per family: arrays of different families differ at an index nobody
        // reads; a two-valued element sort keeps one default, so distinct families can share a
        // value and fall back to the extensionality lemmas below.
        let mut bound = Rational::from(1);
        for value in self.vals.iter().flatten() {
            if let Value::Number(n) = value {
                let magnitude = Rational::from(n.abs_ref());
                if magnitude >= bound {
                    bound = magnitude + 1;
                }
            }
        }
        let mut classes: Vec<Id> = self.arrays.members.keys().copied().collect();
        classes.sort_unstable();
        let mut ordinals: HashMap<Id, usize> = HashMap::new();
        for &class in &classes {
            let root = self.arrays.family_root(class);
            let next = ordinals.len();
            let ordinal = *ordinals.entry(root).or_insert(next);
            let sort = self.script.arena.sort(class).clone();
            let element = sort.element().expect("an array sort").clone();
            let fresh = Value::Number(bound.clone() + Rational::from(ordinal));
            let default = match &element {
                Sort::Array(_, _) => Value::Array(Rc::new(ArrayValue::constant(fresh))),
                Sort::Bool => Value::Bool(false),
                _ => fresh,
            };
            self.arrays.defaults.insert(class, default);
        }
        for &t in &terms {
            self.array_value(t)?;
        }
        // Extensionality: an equality asserted false between equal values needs a witness.
        for &(atom, a, b) in &false_atoms {
            if self.array_value(a)? == self.array_value(b)? {
                self.orient_equality(atom)?;
                let witness = self.extensionality(a, b)?;
                let first = self.read_at(a, witness);
                let second = self.read_at(b, witness);
                let equal = self.script.arena.equal(first, second);
                let differ = self.script.arena.bool_app("not", vec![equal]);
                let lemma = self.script.arena.bool_app("or", vec![atom, differ]);
                self.lemmas.push(lemma);
            }
        }
        Ok(())
    }

    /// The value of the class of array term `id`: its family's default with every read of the
    /// class. Stores hold by construction: a store's own element is a read of its class, and
    /// every other index value is read alike in the store's class and its base's.
    fn array_value(&mut self, id: Id) -> Result<Rc<ArrayValue>, String> {
        let class = self.arrays.find(id);
        if let Some(value) = self.arrays.values.get(&class) {
            return Ok(value.clone());
        }
        let default = self
            .arrays
            .defaults
            .get(&class)
            .cloned()
            .ok_or("an array class without a default")?;
        let mut value = ArrayValue::constant(default);
        let reads: Vec<(Rational, Read2)> = self
            .arrays
            .reads
            .get(&class)
            .into_iter()
            .flatten()
            .map(|(at, read)| (at.clone(), read.value.clone()))
            .collect();
        for (at, read) in reads {
            let element = match read {
                Read2::Scalar(v) => v,
                // An element array has a sort of smaller depth: no cycle.
                Read2::Array(inner) => Value::Array(self.array_value(inner)?),
            };
            value.set(at, element);
        }
        let value = Rc::new(value);
        self.arrays.values.insert(class, value.clone());
        Ok(value)
    }

    fn term_value(&mut self, id: Id) -> Result<Value, String> {
        if self.script.arena.sort(id).is_array() {
            Ok(Value::Array(self.array_value(id)?))
        } else {
            self.scalar(id)
        }
    }

    /// Congruence: applications of one function to equal argument values have equal results.
    /// Returns each function's rows, keyed by argument values, in first-seen order.
    #[allow(clippy::type_complexity)]
    fn congruence(
        &mut self,
        live: &[Id],
        scalars_only: bool,
    ) -> Result<Vec<((String, Vec<Value>), (Id, Value))>, String> {
        let mut groups: HashMap<(String, Vec<Value>), usize> = HashMap::new();
        let mut rows: Vec<((String, Vec<Value>), (Id, Value))> = Vec::new();
        for &id in live {
            let Node::App(head, args) = self.script.arena.node(id).clone() else {
                continue;
            };
            if !self.script.functions.contains_key(head.as_str()) {
                continue;
            }
            if scalars_only && args.iter().any(|&a| self.script.arena.sort(a).is_array()) {
                continue;
            }
            let mut key = Vec::with_capacity(args.len());
            for &a in &args {
                key.push(self.term_value(a)?);
            }
            let result = self.term_value(id)?;
            let group = (head.to_string(), key);
            match groups.get(&group) {
                None => {
                    groups.insert(group.clone(), rows.len());
                    rows.push((group, (id, result)));
                }
                Some(&row) => {
                    let (first, first_result) = rows[row].1.clone();
                    if first_result != result {
                        self.record(LemmaRecord::Congruence { first, second: id });
                    }
                }
            }
        }
        Ok(rows)
    }
}

/// A test's alteration of a refinement round before its admission. Only a round that carries a
/// `Refinement` reaches it, on either arithmetic lane; relaxations and bounded probes never do.
#[cfg(test)]
pub(super) mod tamper {
    use std::cell::Cell;

    use super::{Id, Script};

    /// Alters a round's printed text and its lemma list.
    pub(in super::super) type Tamper = fn(&mut Script, &mut String, &mut [Id]);

    thread_local! {
        static TAMPER: Cell<Option<Tamper>> = const { Cell::new(None) };
    }

    /// Installs `tamper` for the rounds this thread decides from now on.
    pub(in super::super) fn set(tamper: Option<Tamper>) {
        TAMPER.with(|slot| slot.set(tamper));
    }

    pub(super) fn apply(
        script: &mut Script,
        text: &str,
        lemmas: &[Id],
    ) -> Option<(String, Vec<Id>)> {
        let tamper = TAMPER.with(Cell::get)?;
        let (mut text, mut lemmas) = (text.to_owned(), lemmas.to_vec());
        tamper(script, &mut text, &mut lemmas);
        Some((text, lemmas))
    }
}

#[cfg(test)]
#[path = "refine_tests.rs"]
mod tests;

#[cfg(test)]
#[path = "integer_tests.rs"]
mod integer_tests;

#[cfg(test)]
#[path = "array_refinement_tests.rs"]
mod array_tests;
