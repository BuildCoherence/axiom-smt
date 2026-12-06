use std::collections::HashMap;

use super::{AtomId, Formula, Incomplete, Lowering, GROUND_QUERY_NODES, MAX_DEPTH};
use crate::certify::bv_eval::uf::{ArrayValue, UfInterpretation};
use crate::certify::bv_eval::{Value, Word};
use crate::certify::quantified::{
    GroundIdentity, GroundQuery, InstanceBudget, QuantifiedChecker, QuantifiedRefutation,
};
use crate::certify::quantified_eval::bit_vector as evaluator;
use crate::check_control::CheckControl;
use crate::engine::aig::AigBudget;
use crate::engine::bv_compose::{
    self, BvOutcome, Candidate, CertifiedBvOutcome, ComposeError, ComposeLimits, DecodedNode,
    ExtendingBv, Searched,
};
use crate::engine::bv_preprocess::Walk;
use crate::engine::bv_query::{self, LoweredQuery};
use crate::engine::hash::FxHashMap;
use crate::engine::ir::{IrId, StableBvIds};
use crate::query::{CheckLimits, Logic, QuerySnapshot, SessionConfig};
use crate::session::{QuantifiedBvGroundOutcome, Session};
use crate::term::{Declaration, Operator, Sort, Term};
use rug::Integer;

const LEMMAS: usize = 4096;
const EVALUATION_NODES: usize = 1_000_000;
const INITIAL_TERMS_PER_SORT: usize = 32;

#[path = "bit_vector_samples.rs"]
mod samples;

pub(crate) enum Outcome {
    Unsat(QuantifiedRefutation),
    Candidate {
        interpretation: evaluator::Interpretation,
        witnesses: Vec<Vec<Value>>,
    },
    Unknown,
}

fn private_session() -> Session {
    Session::try_with_config(SessionConfig {
        logic: Logic::QfBv,
        ..Default::default()
    })
    .expect("admitted bit-vector configuration")
}

fn lower(snapshot: &QuerySnapshot, control: &CheckControl) -> Result<LoweredQuery, Incomplete> {
    let lowered = bv_query::lower(snapshot, control).map_err(|_| Incomplete::Originals)?;
    crate::engine::bv_binding::bind(snapshot, &lowered.problem, control)
        .map_err(|_| Incomplete::Originals)?;
    Ok(lowered)
}

fn decide_lowered(
    lowered: &LoweredQuery,
    control: &CheckControl,
) -> Result<CertifiedBvOutcome, Incomplete> {
    let budget = AigBudget::CONTROLLED;
    let (answer, _) = bv_compose::decide_bv_certified_with_limits(
        &lowered.problem,
        &budget,
        &ComposeLimits::for_budget(&budget),
        control,
    )
    .map_err(|_| Incomplete::Originals)?;
    Ok(answer)
}

fn decide(
    snapshot: &QuerySnapshot,
    control: &CheckControl,
) -> Result<(CertifiedBvOutcome, LoweredQuery), Incomplete> {
    let lowered = lower(snapshot, control)?;
    Ok((decide_lowered(&lowered, control)?, lowered))
}

/// The pure bit-vector ground decisions of one quantified check. A round's ground query holds
/// every earlier round's facts, so its problem in stable identities extends the kept search's.
/// The original assertions still judge a kept candidate, and a kept refutation only sends the
/// round to the checker's fresh ground replay.
struct GroundRounds<'a> {
    /// The kept search and its nodes' stable identities, until a round fails to extend it.
    kept: Option<(StableBvIds<GroundIdentity>, ExtendingBv<'a>)>,
    /// Whether the last round's decision came from the kept search.
    last_kept: bool,
    /// Whether the next round decides fresh while the kept search stays kept.
    fresh_next: bool,
}

impl<'a> GroundRounds<'a> {
    fn new(control: &'a CheckControl) -> Self {
        let limits = ComposeLimits::for_budget(&AigBudget::CONTROLLED);
        Self {
            kept: StableBvIds::try_new()
                .ok()
                .map(|ids| (ids, ExtendingBv::new(limits, control))),
            last_kept: false,
            fresh_next: false,
        }
    }

    /// Whether the last round's decision came from the kept search; the same round then decides
    /// fresh once, since a kept model that yields no new instance need not be the only model.
    fn retry_fresh(&mut self) -> bool {
        self.fresh_next = std::mem::take(&mut self.last_kept);
        self.fresh_next
    }

    /// The round's decision over `lowered`'s nodes: from the kept search while each round extends
    /// it, and fresh from the first round that does not or when [`Self::retry_fresh`] asks.
    fn decide(
        &mut self,
        ground: &GroundQuery,
        lowered: &LoweredQuery,
        control: &CheckControl,
    ) -> Result<BvOutcome, Incomplete> {
        self.last_kept = false;
        let fresh = std::mem::take(&mut self.fresh_next);
        if let Some((ids, search)) = self.kept.as_mut().filter(|_| !fresh) {
            match kept_search(ids, search, ground, lowered, control) {
                Ok(Some(candidate)) => {
                    self.last_kept = true;
                    return Ok(BvOutcome::Satisfiable(candidate));
                }
                Ok(None) => return Ok(BvOutcome::Unsatisfiable),
                Err(ComposeError::Stopped(reason)) => return Err(Incomplete::Stopped(reason)),
                Err(_) => self.kept = None,
            }
        }
        decide_lowered(lowered, control).map(BvOutcome::from)
    }
}

/// A candidate over `lowered`'s nodes, or `None` when the kept search refutes the round. A round
/// whose problem does not extend the kept one is refused.
fn kept_search(
    ids: &mut StableBvIds<GroundIdentity>,
    search: &mut ExtendingBv<'_>,
    ground: &GroundQuery,
    lowered: &LoweredQuery,
    control: &CheckControl,
) -> Result<Option<Candidate>, ComposeError> {
    let identities = ground.identities();
    let (problem, image) = ids
        .renumber(
            &lowered.problem,
            |declaration| identities.get(&declaration).cloned(),
            control,
        )
        .map_err(ComposeError::Stopped)?
        .ok_or(ComposeError::SourceChanged)?;
    search.append(&problem, control)?;
    let Searched::Satisfiable(candidate) = search.search(control)? else {
        return Ok(None);
    };
    let values: FxHashMap<IrId, &DecodedNode> = candidate
        .nodes
        .iter()
        .map(|node| (node.source, node))
        .collect();
    let mut walk = Walk::new(control);
    let mut nodes = Vec::with_capacity(lowered.problem.nodes().len());
    for node in lowered.problem.nodes() {
        walk.visit().map_err(ComposeError::Stopped)?;
        let value = image
            .get(&node.id)
            .and_then(|stable| values.get(stable))
            .ok_or(ComposeError::SourceChanged)?;
        nodes.push(DecodedNode {
            source: node.id,
            width: value.width,
            bits: value.bits.clone(),
        });
    }
    Ok(Some(Candidate { nodes }))
}

fn integer(word: &Word) -> Integer {
    match word {
        Word::Narrow { bits, .. } => Integer::from(*bits),
        Word::Wide { value, .. } => value.clone(),
    }
}

pub(crate) fn value_term(session: &mut Session, value: &Value) -> Result<Term, Incomplete> {
    match value {
        Value::Bool(value) => session.bool_const(*value),
        Value::Word(word) => session.bit_vector_literal(&integer(word).to_string(), word.width()),
    }
    .map_err(|_| Incomplete::Originals)
}

fn literal(snapshot: &mut QuerySnapshot, sort: Sort, value: &Value) -> Result<Formula, Incomplete> {
    let operator = match value {
        Value::Bool(value) if sort == snapshot.bool_sort() => Operator::BoolConst(*value),
        Value::Word(word) if snapshot.bit_vector_width(sort) == Some(word.width()) => snapshot
            .extend_bit_vector_literal(sort, &integer(word).to_string())
            .map_err(|_| Incomplete::Originals)?,
        _ => return Err(Incomplete::Originals),
    };
    Ok(Formula::Ground {
        operator,
        sort,
        arguments: Box::new([]),
    })
}

fn decoded(
    snapshot: &QuerySnapshot,
    lowered: &LoweredQuery,
    candidate: &crate::engine::bv_compose::Candidate,
) -> Result<HashMap<Declaration, Value>, Incomplete> {
    let values: HashMap<_, _> = candidate
        .nodes
        .iter()
        .map(|node| (node.source, node))
        .collect();
    let mut constants = HashMap::new();
    for &(term, source) in &lowered.terms {
        let node = snapshot.term(term).ok_or(Incomplete::Originals)?;
        let Operator::Apply(declaration) = node.operator else {
            continue;
        };
        if !node.arguments.is_empty() {
            return Err(Incomplete::Originals);
        }
        let decoded = values.get(&source).ok_or(Incomplete::Originals)?;
        let value = if let Some(width) = snapshot.bit_vector_width(node.sort) {
            if decoded.width != Some(width) || decoded.bits.len() != width as usize {
                return Err(Incomplete::Originals);
            }
            let mut value = Integer::new();
            for (index, &bit) in decoded.bits.iter().enumerate() {
                if bit {
                    value.set_bit(index as u32, true);
                }
            }
            Value::Word(Word::try_from_int(width, value).map_err(|_| Incomplete::Originals)?)
        } else {
            if decoded.width.is_some() || decoded.bits.len() != 1 {
                return Err(Incomplete::Originals);
            }
            Value::Bool(decoded.bits[0])
        };
        constants.insert(declaration, value);
    }
    Ok(constants)
}

struct Counterexample<'a> {
    session: Session,
    snapshot: &'a QuerySnapshot,
    constants: &'a HashMap<Declaration, Value>,
    functions: &'a HashMap<Declaration, UfInterpretation>,
    witnesses: &'a HashMap<u32, Value>,
    bound: Vec<Term>,
    control: &'a CheckControl,
    nodes: usize,
    /// Whether nested quantified subformulas are free Booleans rather than refused.
    free_nested: bool,
    /// The free Booleans standing for nested quantified subformulas.
    free: usize,
}

impl Counterexample<'_> {
    fn formula(&mut self, formula: &Formula, depth: usize) -> Result<Term, Incomplete> {
        self.control.poll().map_err(Incomplete::Stopped)?;
        if self.nodes >= EVALUATION_NODES {
            return Err(Incomplete::Budget);
        }
        self.nodes += 1;
        if depth > MAX_DEPTH {
            return Err(Incomplete::Depth);
        }
        match formula {
            Formula::Bound { index, .. } => self
                .bound
                .len()
                .checked_sub(*index as usize + 1)
                .and_then(|index| self.bound.get(index))
                .copied()
                .ok_or(Incomplete::Originals),
            Formula::Witness { symbol, .. } => value_term(
                &mut self.session,
                self.witnesses.get(symbol).ok_or(Incomplete::Originals)?,
            ),
            Formula::Ground {
                operator: Operator::Apply(declaration),
                arguments,
                ..
            } => {
                if arguments.is_empty() {
                    return value_term(
                        &mut self.session,
                        self.constants
                            .get(declaration)
                            .ok_or(Incomplete::Originals)?,
                    );
                }
                let functions = self.functions;
                let function = functions.get(declaration).ok_or(Incomplete::Originals)?;
                let arguments = arguments
                    .iter()
                    .map(|argument| self.formula(argument, depth + 1))
                    .collect::<Result<Vec<_>, _>>()?;
                let mut value = value_term(&mut self.session, &function.default)?;
                for row in function.rows.iter().rev() {
                    if row.arguments.len() != arguments.len() {
                        return Err(Incomplete::Originals);
                    }
                    let mut equalities = Vec::new();
                    for (&argument, expected) in arguments.iter().zip(&row.arguments) {
                        let expected = value_term(&mut self.session, expected)?;
                        equalities.push(
                            self.session
                                .construct(Operator::Equal, &[argument, expected])
                                .map_err(|_| Incomplete::Originals)?,
                        );
                    }
                    let condition = if equalities.len() == 1 {
                        equalities[0]
                    } else {
                        self.session
                            .construct(Operator::And, &equalities)
                            .map_err(|_| Incomplete::Originals)?
                    };
                    let result = value_term(&mut self.session, &row.result)?;
                    value = self
                        .session
                        .construct(Operator::Ite, &[condition, result, value])
                        .map_err(|_| Incomplete::Originals)?;
                }
                Ok(value)
            }
            Formula::Ground {
                operator,
                arguments,
                ..
            } => {
                let arguments = arguments
                    .iter()
                    .map(|child| self.formula(child, depth + 1))
                    .collect::<Result<Vec<_>, _>>()?;
                match operator {
                    Operator::BitVector(operation) => self.session.copy_bit_vector_operation(
                        self.snapshot,
                        *operation,
                        &arguments,
                    ),
                    operator => self.session.construct(*operator, &arguments),
                }
                .map_err(|_| Incomplete::Originals)
            }
            // A nested quantified subformula is a free Boolean: the search then finds binder
            // values at which the body is false under some truth of its nested quantifiers. Such
            // values only propose an instance, and every instance of the atom is sound.
            Formula::Forall { .. } | Formula::Atom(_) if self.free_nested => {
                let sort = self.session.bool_sort();
                let declaration = self
                    .session
                    .declare(format!("q{}", self.free), &[], sort)
                    .map_err(|_| Incomplete::Originals)?;
                self.free += 1;
                self.session
                    .apply(declaration, &[])
                    .map_err(|_| Incomplete::Originals)
            }
            Formula::Forall { .. } | Formula::Atom(_) => Err(Incomplete::Originals),
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn counterexample(
    snapshot: &QuerySnapshot,
    lowering: &Lowering,
    atom: AtomId,
    constants: &HashMap<Declaration, Value>,
    functions: &HashMap<Declaration, UfInterpretation>,
    witnesses: &HashMap<u32, Value>,
    free_nested: bool,
    control: &CheckControl,
) -> Result<Option<Vec<Value>>, Incomplete> {
    let entry = &lowering.atoms[atom.0 as usize];
    let mut query = Counterexample {
        session: private_session(),
        snapshot,
        constants,
        functions,
        witnesses,
        bound: Vec::new(),
        control,
        nodes: 0,
        free_nested,
        free: 0,
    };
    let mut declarations = Vec::new();
    for &sort in &entry.binders {
        let mapped = if sort == snapshot.bool_sort() {
            query.session.bool_sort()
        } else {
            query
                .session
                .bit_vector_sort(
                    snapshot
                        .bit_vector_width(sort)
                        .ok_or(Incomplete::Originals)?,
                )
                .map_err(|_| Incomplete::Originals)?
        };
        let declaration = query
            .session
            .declare(format!("v{}", declarations.len()), &[], mapped)
            .map_err(|_| Incomplete::Originals)?;
        query.bound.push(
            query
                .session
                .apply(declaration, &[])
                .map_err(|_| Incomplete::Originals)?,
        );
        declarations.push(declaration);
    }
    let body = query.formula(&entry.body, 0)?;
    if free_nested && query.free == 0 {
        // Without nested quantifiers the search is the one already made.
        return Ok(None);
    }
    let negated = query
        .session
        .construct(Operator::Not, &[body])
        .map_err(|_| Incomplete::Originals)?;
    query
        .session
        .assert(negated, None)
        .map_err(|_| Incomplete::Originals)?;
    let capture = query
        .session
        .prepare_query(&[], CheckLimits::default())
        .map_err(|_| Incomplete::Originals)?;
    let (answer, lowered) = decide(&capture, control)?;
    match answer {
        CertifiedBvOutcome::Satisfiable(candidate) => {
            let mut values = decoded(&capture, &lowered, &candidate)?;
            declarations
                .into_iter()
                .map(|declaration| values.remove(&declaration).ok_or(Incomplete::Originals))
                .collect::<Result<Vec<_>, _>>()
                .map(Some)
        }
        CertifiedBvOutcome::Unsatisfiable(_) => Ok(None),
        _ => Err(Incomplete::Originals),
    }
}

fn seeds(snapshot: &QuerySnapshot, binders: &[Sort], ones: bool) -> Result<Vec<Value>, Incomplete> {
    binders
        .iter()
        .map(|&sort| {
            if sort == snapshot.bool_sort() {
                return Ok(Value::Bool(ones));
            }
            let width = snapshot
                .bit_vector_width(sort)
                .ok_or(Incomplete::Originals)?;
            if width > bv_query::MAX_BV_WIDTH {
                return Err(Incomplete::Originals);
            }
            let value = if ones {
                (Integer::from(1) << width) - 1
            } else {
                Integer::new()
            };
            Word::try_from_int(width, value)
                .map(Value::Word)
                .map_err(|_| Incomplete::Originals)
        })
        .collect()
}

fn one_seeds(snapshot: &QuerySnapshot, binders: &[Sort]) -> Result<Vec<Value>, Incomplete> {
    binders
        .iter()
        .map(|&sort| {
            if sort == snapshot.bool_sort() {
                Ok(Value::Bool(true))
            } else {
                let width = snapshot
                    .bit_vector_width(sort)
                    .ok_or(Incomplete::Originals)?;
                if width > bv_query::MAX_BV_WIDTH {
                    return Err(Incomplete::Originals);
                }
                Ok(Value::Word(Word::from_u64(width, 1)))
            }
        })
        .collect()
}

fn original_interpretation(
    snapshot: &QuerySnapshot,
    ground: &crate::certify::quantified::GroundQuery,
    private: &evaluator::Interpretation,
) -> Result<evaluator::Interpretation, Incomplete> {
    let mut interpretation = evaluator::Interpretation::default();
    for (declaration, signature) in snapshot.live_declarations() {
        if snapshot.captured_arrays().iter().any(|captured| {
            captured.roles.select == declaration
                || captured.roles.store == declaration
                || captured.roles.constant_array == Some(declaration)
        }) {
            continue;
        }
        let mapped = ground.declarations().get(&declaration);
        if let Some(captured) = snapshot
            .captured_arrays()
            .iter()
            .find(|captured| captured.roles.array == signature.result)
        {
            if !signature.arguments.is_empty() {
                return Err(Incomplete::Originals);
            }
            let value = mapped
                .and_then(|mapped| private.arrays.get(mapped))
                .cloned()
                .unwrap_or(ArrayValue {
                    default: seeds(snapshot, &[captured.roles.element], false)?.remove(0),
                    rows: HashMap::new(),
                });
            interpretation.arrays.insert(declaration, value);
        } else if signature.arguments.is_empty() {
            let value = match mapped
                .and_then(|mapped| private.constants.get(mapped))
                .cloned()
            {
                Some(value) => value,
                None => seeds(snapshot, &[signature.result], false)?.remove(0),
            };
            interpretation.constants.insert(declaration, value);
        } else {
            for &sort in signature.arguments.iter() {
                evaluator::sort(snapshot, sort).map_err(|_| Incomplete::Originals)?;
            }
            let value = match mapped
                .and_then(|mapped| private.functions.get(mapped))
                .cloned()
            {
                Some(value) => value,
                None => UfInterpretation {
                    default: seeds(snapshot, &[signature.result], false)?.remove(0),
                    rows: Vec::new(),
                },
            };
            interpretation.functions.insert(declaration, value);
        }
    }
    Ok(interpretation)
}

fn inverse(
    operator: crate::term::BitVectorOperator,
    position: usize,
    target: &Word,
    other: Option<&Word>,
) -> Option<Word> {
    use crate::certify::bv_eval::{evaluate_arithmetic, BvKind};
    use crate::term::BitVectorOperator as O;
    if other.is_some_and(|other| other.width() != target.width()) {
        return None;
    }
    match (operator, position, other) {
        (O::Add, 0 | 1, Some(other)) => evaluate_arithmetic(BvKind::BvSub, target, other),
        (O::Subtract, 0, Some(other)) => evaluate_arithmetic(BvKind::BvAdd, target, other),
        (O::Subtract, 1, Some(other)) => evaluate_arithmetic(BvKind::BvSub, other, target),
        (O::XorBits, 0 | 1, Some(other)) => {
            Word::try_from_int(target.width(), integer(target) ^ integer(other)).ok()
        }
        (O::NotBits, 0, None) => {
            let mask = (Integer::from(1) << target.width()) - 1;
            Word::try_from_int(target.width(), mask ^ integer(target)).ok()
        }
        _ => None,
    }
}

fn closed_value(
    snapshot: &QuerySnapshot,
    formula: &Formula,
    constants: &HashMap<Declaration, Value>,
    witnesses: &HashMap<u32, Value>,
    control: &CheckControl,
    depth: usize,
) -> Option<Value> {
    if depth > MAX_DEPTH {
        return None;
    }
    match formula {
        Formula::Witness { symbol, .. } => witnesses.get(symbol).cloned(),
        Formula::Ground {
            operator: Operator::Apply(declaration),
            arguments,
            ..
        } if arguments.is_empty() => constants.get(declaration).cloned(),
        Formula::Ground {
            operator,
            sort,
            arguments,
        } => {
            let values = arguments
                .iter()
                .map(|child| {
                    closed_value(snapshot, child, constants, witnesses, control, depth + 1)
                })
                .collect::<Option<Vec<_>>>()?;
            evaluator::operation(
                snapshot,
                *operator,
                *sort,
                &values,
                control,
                EVALUATION_NODES,
            )
            .ok()
        }
        _ => None,
    }
}

fn inversions(
    snapshot: &QuerySnapshot,
    entry: &super::AtomEntry,
    constants: &HashMap<Declaration, Value>,
    witnesses: &HashMap<u32, Value>,
    control: &CheckControl,
) -> Result<Vec<Vec<Value>>, Incomplete> {
    let mut pending = vec![&entry.body];
    let mut tuples = Vec::new();
    while let Some(formula) = pending.pop() {
        control.poll().map_err(Incomplete::Stopped)?;
        let Formula::Ground {
            operator,
            arguments,
            ..
        } = formula
        else {
            continue;
        };
        pending.extend(arguments.iter());
        if *operator != Operator::Equal || arguments.len() != 2 {
            continue;
        }
        for (expression, target) in [
            (&arguments[0], &arguments[1]),
            (&arguments[1], &arguments[0]),
        ] {
            let Some(Value::Word(target)) =
                closed_value(snapshot, target, constants, witnesses, control, 0)
            else {
                continue;
            };
            let Formula::Ground {
                operator: Operator::BitVector(operation),
                arguments,
                ..
            } = expression
            else {
                continue;
            };
            let Some(descriptor) = snapshot.bit_vector_descriptor(*operation) else {
                continue;
            };
            let Some(operator) = descriptor.operator else {
                continue;
            };
            for (position, child) in arguments.iter().enumerate() {
                let Formula::Bound { index, sort } = child else {
                    continue;
                };
                if snapshot.bit_vector_width(*sort) != Some(target.width()) {
                    continue;
                }
                let other = if arguments.len() == 2 {
                    match closed_value(
                        snapshot,
                        &arguments[1 - position],
                        constants,
                        witnesses,
                        control,
                        0,
                    ) {
                        Some(Value::Word(word)) => Some(word),
                        _ => continue,
                    }
                } else if arguments.len() == 1 {
                    None
                } else {
                    continue;
                };
                let Some(value) = inverse(operator, position, &target, other.as_ref()) else {
                    continue;
                };
                let Some(variable) = entry.binders.len().checked_sub(*index as usize + 1) else {
                    continue;
                };
                let mut tuple = seeds(snapshot, &entry.binders, false)?;
                tuple[variable] = Value::Word(value);
                tuples.push(tuple);
            }
        }
    }
    Ok(tuples)
}

fn diagonal_instances(
    lowering: &mut Lowering,
    lemma_budget: usize,
    control: &CheckControl,
) -> Result<(), Incomplete> {
    let mut sorts = Vec::new();
    for atom in &lowering.atoms {
        if atom.binders.len() > 1 {
            let sort = atom.binders[0];
            if atom.binders.iter().all(|&binder| binder == sort) && !sorts.contains(&sort) {
                super::reserve(&mut sorts, 1, control)?;
                sorts.push(sort);
            }
        }
    }
    let terms = lowering.ground_term_prefixes_with(&sorts, INITIAL_TERMS_PER_SORT, control)?;
    for index in 0..lowering.atoms.len() {
        let binders = &lowering.atoms[index].binders;
        if binders.len() <= 1 {
            continue;
        }
        let sort = binders[0];
        if !binders.iter().all(|&binder| binder == sort) {
            continue;
        }
        let arity = binders.len();
        for term in terms
            .get(&sort)
            .into_iter()
            .flatten()
            .take(INITIAL_TERMS_PER_SORT)
        {
            let mut tuple = Vec::new();
            super::reserve(&mut tuple, arity, control)?;
            for _ in 0..arity {
                tuple.push(term.copy_with(control)?);
            }
            lowering.instantiate_with(AtomId(index as u32), &tuple, lemma_budget, control)?;
        }
    }
    Ok(())
}

fn constant_permutations(
    lowering: &mut Lowering,
    atom: AtomId,
    terms: &[Formula],
    tuple: &mut Vec<Formula>,
    used: u8,
    budget: usize,
    control: &CheckControl,
) -> Result<(), Incomplete> {
    if tuple.len() == terms.len() {
        return lowering.instantiate_with(atom, tuple, budget, control);
    }
    for (index, term) in terms.iter().enumerate() {
        control.poll().map_err(Incomplete::Stopped)?;
        let bit = 1 << index;
        if used & bit == 0 {
            super::reserve(tuple, 1, control)?;
            tuple.push(term.copy_with(control)?);
            let result =
                constant_permutations(lowering, atom, terms, tuple, used | bit, budget, control);
            tuple.pop();
            result?;
        }
    }
    Ok(())
}

/// Pair distinct symbolic constants across small blocks before chasing model-value tuples.
/// A fixed instance allowance bounds the product; all tuples use the normal checked lowering.
fn constant_product_instances(
    lowering: &mut Lowering,
    lemma_budget: usize,
    control: &CheckControl,
) -> Result<(), Incomplete> {
    let mut sorts = Vec::new();
    for atom in &lowering.atoms {
        if (2..=4).contains(&atom.binders.len()) {
            for &sort in &atom.binders {
                if !sorts.contains(&sort) {
                    super::reserve(&mut sorts, 1, control)?;
                    sorts.push(sort);
                }
            }
        }
    }
    let mut terms = lowering.ground_term_prefixes_with(&sorts, INITIAL_TERMS_PER_SORT, control)?;
    for values in terms.values_mut() {
        values.retain(|term| {
            matches!(term, Formula::Ground {
                operator: Operator::Apply(_) | Operator::BoolConst(_),
                arguments, ..
            } if arguments.is_empty())
        });
        values.truncate(4);
    }
    let budget = lowering.instances.saturating_add(64).min(lemma_budget);
    let levels = terms.values().map(Vec::len).max().unwrap_or(0);
    for level in 0..levels {
        for index in 0..lowering.atoms.len() {
            if !(2..=3).contains(&lowering.atoms[index].binders.len()) {
                continue;
            }
            let sorts = super::copied_values(&lowering.atoms[index].binders, control)?;
            lowering.instantiate_level(
                AtomId(index as u32),
                &sorts,
                &terms,
                &mut Vec::new(),
                super::Level {
                    level,
                    reached: false,
                },
                budget,
                control,
            )?;
        }
    }
    // Four constants have 256 four-variable tuples, but only 24 permutations. Try that
    // diverse subset within the same allowance, after the smaller complete products.
    for index in 0..lowering.atoms.len() {
        let binders = &lowering.atoms[index].binders;
        if binders.len() != 4 || !binders.iter().all(|&sort| sort == binders[0]) {
            continue;
        }
        if let Some(values) = terms.get(&binders[0]).filter(|values| values.len() == 4) {
            constant_permutations(
                lowering,
                AtomId(index as u32),
                values,
                &mut Vec::new(),
                0,
                budget,
                control,
            )?;
        }
    }
    Ok(())
}

type AlterSteps = fn(&mut Vec<crate::certify::quantified::QuantifiedStep>) -> bool;

pub(crate) fn solve(
    snapshot: &QuerySnapshot,
    control: &CheckControl,
    alter: Option<AlterSteps>,
) -> Outcome {
    solve_inner(snapshot, control, alter, LEMMAS, true).unwrap_or(Outcome::Unknown)
}

pub(crate) fn refute(
    snapshot: &QuerySnapshot,
    control: &CheckControl,
) -> Option<QuantifiedRefutation> {
    match solve_inner(snapshot, control, None, LEMMAS, false).ok()? {
        Outcome::Unsat(receipt) => Some(receipt),
        Outcome::Candidate { .. } | Outcome::Unknown => None,
    }
}

fn solve_inner(
    snapshot: &QuerySnapshot,
    control: &CheckControl,
    alter: Option<AlterSteps>,
    lemma_budget: usize,
    symbolic: bool,
) -> Result<Outcome, Incomplete> {
    solve_inner_with_ground_nodes(
        snapshot,
        control,
        alter,
        lemma_budget,
        symbolic,
        GROUND_QUERY_NODES,
    )
}

fn solve_inner_with_ground_nodes(
    snapshot: &QuerySnapshot,
    control: &CheckControl,
    alter: Option<AlterSteps>,
    lemma_budget: usize,
    symbolic: bool,
    ground_nodes: u64,
) -> Result<Outcome, Incomplete> {
    let mut snapshot = snapshot.clone();
    if symbolic
        && matches!(
            snapshot.config().logic,
            Logic::Bv | Logic::QfBv | Logic::UfBv | Logic::QfUfBv
        )
        && {
            let preflight = super::preflight_query(&snapshot, control)?;
            preflight.may_help() || matches!(snapshot.config().logic, Logic::UfBv | Logic::QfUfBv)
        }
    {
        match evaluator::propose_universal(&snapshot, control, EVALUATION_NODES, lemma_budget) {
            Ok(Some(interpretation)) => {
                return Ok(Outcome::Candidate {
                    interpretation,
                    witnesses: Vec::new(),
                })
            }
            Err(evaluator::Failure::Stopped(reason)) => return Err(Incomplete::Stopped(reason)),
            _ => {}
        }
        if let Some(proof) = samples::refute(&snapshot, control, ground_nodes) {
            return Ok(Outcome::Unsat(proof));
        }
        control.poll().map_err(Incomplete::Stopped)?;
    }
    let mut lowering = Lowering::of_query_controlled(&snapshot, control)?;
    for atom in &lowering.atoms {
        for &sort in atom.binders.iter() {
            evaluator::sort(&snapshot, sort).map_err(|_| Incomplete::Originals)?;
        }
    }
    if symbolic {
        if let Ok(Some(evaluation)) =
            evaluator::validate_closed_points(&snapshot, control, EVALUATION_NODES)
        {
            if !evaluation.roots.is_empty() && evaluation.roots.iter().all(|&value| value) {
                return Ok(Outcome::Candidate {
                    interpretation: evaluator::Interpretation::default(),
                    witnesses: Vec::new(),
                });
            }
        }
        control.poll().map_err(Incomplete::Stopped)?;
    }
    let uf_arrays = matches!(
        snapshot.config().logic,
        Logic::UfBv | Logic::Abv | Logic::Aufbv | Logic::QfUfBv | Logic::QfAbv | Logic::QfAufbv
    );
    lowering.limit_lemmas(lemma_budget);
    let mut initial_sorts = Vec::new();
    for atom in &lowering.atoms {
        if let &[sort] = atom.binders.as_ref() {
            if !initial_sorts.contains(&sort) {
                super::reserve(&mut initial_sorts, 1, control)?;
                initial_sorts.push(sort);
            }
        }
    }
    let terms =
        lowering.ground_term_prefixes_with(&initial_sorts, INITIAL_TERMS_PER_SORT, control)?;
    let mut batch = (|| {
        for index in 0..lowering.atoms.len() {
            if let &[sort] = lowering.atoms[index].binders.as_ref() {
                for term in terms
                    .get(&sort)
                    .into_iter()
                    .flatten()
                    .take(INITIAL_TERMS_PER_SORT)
                {
                    lowering.instantiate_with(
                        AtomId(index as u32),
                        std::slice::from_ref(term),
                        lemma_budget,
                        control,
                    )?;
                }
            }
        }
        if uf_arrays {
            constant_product_instances(&mut lowering, lemma_budget, control)?;
        }
        Ok(())
    })();
    let mut ground_rounds = GroundRounds::new(control);
    let mut comparison_instances = comparison::Instances::default();
    let mut first_round = true;
    loop {
        control.poll().map_err(Incomplete::Stopped)?;
        match batch {
            // Growth stops preserve accepted lemmas for one final checked solve.
            Ok(()) | Err(Incomplete::Budget | Incomplete::Lemmas) => {}
            Err(error) => return Err(error),
        }
        let mut steps = lowering.certificate_with(&snapshot, ground_nodes, control)?;
        if let Some(alter) = alter {
            alter(&mut steps);
        }
        let mut checker = QuantifiedChecker::new(&snapshot);
        let mut facts = Vec::new();
        for step in steps {
            facts.extend(
                checker
                    .step(step, &InstanceBudget::default(), control)
                    .map_err(|_| Incomplete::Originals)?,
            );
        }
        let ground = checker
            .ground_query(
                &facts,
                &InstanceBudget {
                    nodes: ground_nodes,
                },
                control,
            )
            .map_err(|_| Incomplete::Originals)?;
        let private = if uf_arrays {
            match crate::session::decide_quantified_bv_ground(ground.snapshot(), control) {
                Some(QuantifiedBvGroundOutcome::Sat(interpretation)) => Some(interpretation),
                Some(QuantifiedBvGroundOutcome::Unsat(_)) => None,
                _ => return Ok(Outcome::Unknown),
            }
        } else {
            let lowered = lower(ground.snapshot(), control)?;
            match ground_rounds.decide(&ground, &lowered, control)? {
                BvOutcome::Satisfiable(candidate) => Some(evaluator::Interpretation {
                    constants: decoded(ground.snapshot(), &lowered, &candidate)?,
                    ..Default::default()
                }),
                BvOutcome::Unsatisfiable => None,
                _ => return Ok(Outcome::Unknown),
            }
        };
        let Some(private) = private else {
            // The replay decides the round afresh; the kept search must not share its memory peak.
            drop(ground_rounds);
            checker
                .ground_bv_refuted(ground, control)
                .map_err(|_| Incomplete::Originals)?;
            return checker
                .finalize()
                .map(Outcome::Unsat)
                .map_err(|_| Incomplete::Originals);
        };
        let interpretation = original_interpretation(&snapshot, &ground, &private)?;
        let witnesses: HashMap<_, _> = ground
            .symbols()
            .filter_map(|(symbol, declaration)| {
                private
                    .constants
                    .get(&declaration)
                    .cloned()
                    .map(|value| (symbol, value))
            })
            .collect();
        let tuples: Vec<Vec<Value>> = lowering
            .sources
            .iter()
            .filter(|source| source.skolem)
            .filter_map(|source| {
                source
                    .tuple
                    .iter()
                    .map(|term| match term {
                        Formula::Witness { symbol, .. } => witnesses.get(symbol).cloned(),
                        _ => None,
                    })
                    .collect()
            })
            .collect();
        let evaluation = evaluator::evaluate_interpretation(
            &snapshot,
            &interpretation,
            control,
            EVALUATION_NODES,
            &tuples,
        );
        if evaluation
            .as_ref()
            .is_ok_and(|evaluation| evaluation.roots.iter().all(|value| *value))
        {
            return Ok(Outcome::Candidate {
                interpretation,
                witnesses: tuples,
            });
        }
        if lowering.lemmas.len() >= lemma_budget {
            return Ok(Outcome::Unknown);
        }
        let mut proposed = Vec::new();
        for index in 0..lowering.atoms.len() {
            let atom = AtomId(index as u32);
            let binders = &lowering.atoms[index].binders;
            if first_round {
                proposed.push((atom, seeds(&snapshot, binders, false)?));
                proposed.push((atom, seeds(&snapshot, binders, true)?));
                if uf_arrays {
                    proposed.push((atom, one_seeds(&snapshot, binders)?));
                }
            }
            if let Ok(Some(tuple)) = counterexample(
                &snapshot,
                &lowering,
                atom,
                &interpretation.constants,
                &interpretation.functions,
                &witnesses,
                false,
                control,
            ) {
                proposed.push((atom, tuple));
            }
            proposed.extend(
                inversions(
                    &snapshot,
                    &lowering.atoms[index],
                    &interpretation.constants,
                    &witnesses,
                    control,
                )?
                .into_iter()
                .map(|tuple| (atom, tuple)),
            );
        }
        drop(ground);
        drop(checker);
        let before = lowering.lemmas.len();
        batch = (|| {
            if first_round {
                diagonal_instances(&mut lowering, lemma_budget, control)?;
            }
            match comparison_instances.extend(
                &mut snapshot,
                &mut lowering,
                (&interpretation.constants, &witnesses),
                lemma_budget,
                control,
            ) {
                Ok(()) | Err(Incomplete::Depth) => {}
                Err(error) => return Err(error),
            }
            lowering.skolemize_all(control)?;
            if matches!(snapshot.config().logic, Logic::Bv | Logic::QfBv) {
                match comparison_instances.extend_affine(
                    &mut snapshot,
                    &mut lowering,
                    lemma_budget,
                    control,
                ) {
                    Ok(()) | Err(Incomplete::Depth) => {}
                    Err(error) => return Err(error),
                }
                match comparison_instances.extend_invertibility(
                    &mut snapshot,
                    &mut lowering,
                    lemma_budget,
                    control,
                ) {
                    Ok(()) | Err(Incomplete::Depth) => {}
                    Err(error) => return Err(error),
                }
            }
            for (atom, values) in proposed {
                let binders = &lowering.atoms[atom.0 as usize].binders;
                let tuple = values
                    .iter()
                    .zip(binders.iter())
                    .map(|(value, &sort)| literal(&mut snapshot, sort, value))
                    .collect::<Result<Vec<_>, _>>()?;
                lowering.instantiate_with(atom, &tuple, lemma_budget, control)?;
            }
            Ok(())
        })();
        if lowering.lemmas.len() == before {
            if symbolic
                && !uf_arrays
                && matches!(evaluation, Err(evaluator::Failure::Budget))
                && evaluator::validate_symbolically(
                    &snapshot,
                    &interpretation,
                    control,
                    EVALUATION_NODES,
                )
                .is_ok_and(|evaluation| evaluation.roots.iter().all(|value| *value))
            {
                return Ok(Outcome::Candidate {
                    interpretation,
                    witnesses: tuples,
                });
            }
            if ground_rounds.retry_fresh() {
                continue;
            }
            // No instance is new: before giving up, propose counterexamples that leave the
            // atoms' nested quantified subformulas free.
            for index in 0..lowering.atoms.len() {
                let atom = AtomId(index as u32);
                let Ok(Some(values)) = counterexample(
                    &snapshot,
                    &lowering,
                    atom,
                    &interpretation.constants,
                    &interpretation.functions,
                    &witnesses,
                    true,
                    control,
                ) else {
                    continue;
                };
                let binders = lowering.atoms[index].binders.clone();
                let tuple = values
                    .iter()
                    .zip(binders.iter())
                    .map(|(value, &sort)| literal(&mut snapshot, sort, value))
                    .collect::<Result<Vec<_>, _>>()?;
                match lowering.instantiate_with(atom, &tuple, lemma_budget, control) {
                    Ok(()) | Err(Incomplete::Budget | Incomplete::Lemmas) => {}
                    Err(error) => return Err(error),
                }
            }
            if lowering.lemmas.len() == before {
                return Ok(Outcome::Unknown);
            }
        }
        first_round = false;
    }
}

#[cfg(test)]
#[path = "bit_vector_tests.rs"]
mod tests;

#[path = "bit_vector_comparison.rs"]
mod comparison;

#[cfg(test)]
#[path = "bit_vector_comparison_tests.rs"]
mod comparison_tests;

#[cfg(test)]
#[path = "bit_vector_affine_tests.rs"]
mod affine_tests;

#[cfg(test)]
#[path = "bit_vector_roundtrip_tests.rs"]
mod roundtrip_tests;

#[cfg(test)]
#[path = "bit_vector_uf_array_tests.rs"]
mod uf_array_tests;
