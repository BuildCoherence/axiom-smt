use std::collections::HashMap;

use crate::certify::bv_eval::uf::{UfModel, UfNode};
use crate::certify::bv_eval::{Value, Word};
use crate::certify::quantified_eval::bit_vector::Interpretation;
use crate::certify::uf_bv::ArrayRole;
use crate::check_control::CheckControl;
use crate::engine::aig::AigBudget;
use crate::engine::bv_compose::{
    self, AcceptedBvUnsat, Candidate, CertifiedBvOutcome, ComposeLimits,
};
use crate::engine::ir::{BvProblem, IrArena, IrId, IrKind};
use crate::engine::uf_bv::{
    self, AcceptedUfUnsat, CertifiedOutcome, Limits, Original, Source, Stats,
};
use crate::engine::{bv_binding, bv_query};
use crate::query::{Logic, QueryCaptureIdentity, QuerySnapshot};
use crate::term::{Context, Declaration, Operator};

pub(crate) enum Outcome {
    Unsat(Box<CheckedGround>),
    Sat(Interpretation),
    Unknown,
}

enum Evidence {
    Bv {
        problem: BvProblem,
        receipt: Box<AcceptedBvUnsat>,
    },
    Uf(Box<UfEvidence>),
}

struct UfEvidence {
    _context: Context,
    arena: IrArena,
    roots: Vec<IrId>,
    declarations: Vec<Declaration>,
    _functions: Vec<Declaration>,
    _roles: Vec<ArrayRole>,
    receipt: Box<AcceptedUfUnsat>,
}

/// The bound, checked refutation of a private ground capture.
pub(crate) struct CheckedGround {
    capture: QueryCaptureIdentity,
    evidence: Evidence,
}

impl CheckedGround {
    /// A wide unsigned quotient or remainder can often be decided by the checked
    /// arithmetic refinement in the function solver, without a divider.
    pub(crate) fn wide_unsigned_division(
        snapshot: &QuerySnapshot,
        control: &CheckControl,
    ) -> Result<bool, crate::check_control::StopReason> {
        let table = snapshot.term_table();
        for i in 0..table.query_len() {
            if i % 256 == 0 {
                control.poll()?;
            }
            let Ok(index) = u32::try_from(i) else {
                return Ok(false);
            };
            let node = table.node(index);
            if let Operator::BitVector(op) = node.operator {
                use crate::term::BitVectorOperator as O;
                if matches!(
                    snapshot.bit_vector_descriptor(op).and_then(|d| d.operator),
                    Some(O::Urem | O::Udiv)
                ) && snapshot
                    .bit_vector_width(node.sort)
                    .is_some_and(|w| w >= 32)
                {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    pub(crate) fn check(snapshot: &QuerySnapshot, control: &CheckControl) -> Option<Self> {
        let Outcome::Unsat(checked) = decide(snapshot, control)? else {
            return None;
        };
        checked.matches(snapshot).then_some(*checked)
    }

    pub(crate) fn matches(&self, snapshot: &QuerySnapshot) -> bool {
        self.capture.same_capture(snapshot)
            && match &self.evidence {
                Evidence::Bv { problem, receipt } => receipt.matches(problem),
                Evidence::Uf(evidence) => evidence.receipt.matches(
                    &evidence.roots,
                    &evidence.declarations,
                    evidence.arena.epoch(),
                ),
            }
    }
}

pub(crate) fn decide(snapshot: &QuerySnapshot, control: &CheckControl) -> Option<Outcome> {
    if snapshot.is_quantified() {
        return None;
    }
    if snapshot.config().logic == Logic::QfBv
        && !CheckedGround::wide_unsigned_division(snapshot, control).ok()?
    {
        let lowered = bv_query::lower(snapshot, control).ok()?;
        bv_binding::bind(snapshot, &lowered.problem, control).ok()?;
        let budget = AigBudget::CONTROLLED;
        let (outcome, _) = bv_compose::decide_bv_certified_with_limits(
            &lowered.problem,
            &budget,
            &ComposeLimits::for_budget(&budget),
            control,
        )
        .ok()?;
        return Some(match outcome {
            CertifiedBvOutcome::Unsatisfiable(receipt) => {
                let checked = CheckedGround {
                    capture: snapshot.capture_identity(),
                    evidence: Evidence::Bv {
                        problem: lowered.problem,
                        receipt,
                    },
                };
                if !checked.matches(snapshot) {
                    return None;
                }
                Outcome::Unsat(Box::new(checked))
            }
            CertifiedBvOutcome::Satisfiable(candidate) => {
                let constants = decode_bv(snapshot, &lowered, &candidate, control)?;
                Outcome::Sat(Interpretation {
                    constants,
                    arrays: HashMap::new(),
                    functions: HashMap::new(),
                })
            }
            CertifiedBvOutcome::Unknown(_) | CertifiedBvOutcome::CertificateUnknown(_) => {
                Outcome::Unknown
            }
        });
    }
    if !matches!(
        snapshot.config().logic,
        Logic::QfBv | Logic::QfUfBv | Logic::QfAbv | Logic::QfAufbv
    ) {
        return None;
    }
    let roles = snapshot.captured_arrays();
    let mut query = bv_query::lower_private_arrays(snapshot, roles, control).ok()?;
    bv_query::check_binding_arrays(snapshot, roles, &mut query, control).ok()?;
    let private_roles: Vec<_> = query.arrays.iter().map(|&(_, role)| role).collect();
    let mut functions = Vec::new();
    let mut declarations = Vec::new();
    for &(captured, private) in &query.declarations {
        control.poll().ok()?;
        let signature = snapshot.declaration(captured)?;
        if !signature.arguments.is_empty()
            && !private_roles
                .iter()
                .any(|role| role.select == private || role.store == private)
        {
            functions.push(private);
        }
        declarations.push(private);
    }
    match uf_bv::solve_certified_with_arrays(
        &mut query.context,
        &mut query.arena,
        &Original {
            roots: &query.roots,
            functions: &functions,
            declarations: &declarations,
        },
        &private_roles,
        control,
        &Limits::public(),
        &mut Stats::default(),
    )
    .ok()?
    {
        CertifiedOutcome::Unsat(receipt) => {
            let checked = CheckedGround {
                capture: snapshot.capture_identity(),
                evidence: Evidence::Uf(Box::new(UfEvidence {
                    _context: query.context,
                    arena: query.arena,
                    roots: query.roots,
                    declarations,
                    _functions: functions,
                    _roles: private_roles,
                    receipt,
                })),
            };
            checked
                .matches(snapshot)
                .then(|| Outcome::Unsat(Box::new(checked)))
        }
        CertifiedOutcome::Sat { source, model } => {
            decode_uf(&query.arena, &query.declarations, &source, model, control).map(Outcome::Sat)
        }
    }
}

fn decode_bv(
    snapshot: &QuerySnapshot,
    lowered: &bv_query::LoweredQuery,
    candidate: &Candidate,
    control: &CheckControl,
) -> Option<HashMap<Declaration, Value>> {
    let values: HashMap<_, _> = candidate
        .nodes
        .iter()
        .map(|node| (node.source, node))
        .collect();
    let mut constants = HashMap::new();
    for &(term, source) in &lowered.terms {
        control.poll().ok()?;
        let node = snapshot.term(term)?;
        let Operator::Apply(declaration) = node.operator else {
            continue;
        };
        if !node.arguments.is_empty() {
            return None;
        }
        let decoded = values.get(&source)?;
        let value = if let Some(width) = snapshot.bit_vector_width(node.sort) {
            if decoded.width != Some(width) || decoded.bits.len() != width as usize {
                return None;
            }
            let mut value = rug::Integer::new();
            for (index, &bit) in decoded.bits.iter().enumerate() {
                control.poll().ok()?;
                if bit {
                    value.set_bit(index as u32, true);
                }
            }
            Value::Word(Word::try_from_int(width, value).ok()?)
        } else {
            if decoded.width.is_some() || decoded.bits.len() != 1 {
                return None;
            }
            Value::Bool(decoded.bits[0])
        };
        constants.insert(declaration, value);
    }
    Some(constants)
}

fn decode_uf(
    arena: &IrArena,
    images: &[(Declaration, Declaration)],
    source: &Source,
    model: UfModel,
    control: &CheckControl,
) -> Option<Interpretation> {
    let captured: HashMap<_, _> = images
        .iter()
        .map(|&(captured, private)| (private, captured))
        .collect();
    let mut constants = HashMap::new();
    for &variable in &source.variables {
        control.poll().ok()?;
        let IrKind::Ground(Operator::Apply(private)) = arena.view(variable).ok()?.kind else {
            return None;
        };
        let position = *source.positions.get(&variable)? as usize;
        let value = model.values.get(position)?.clone()?;
        constants.insert(*captured.get(&private)?, value);
    }
    let mut arrays = HashMap::new();
    for (&original, &position) in &source.positions {
        control.poll().ok()?;
        let (UfNode::Array(_), Some(value)) = (
            source.query.nodes.get(position as usize)?,
            source.arrays.get(position as usize)?.clone(),
        ) else {
            continue;
        };
        let IrKind::Ground(Operator::Apply(private)) = arena.view(original).ok()?.kind else {
            return None;
        };
        arrays.insert(*captured.get(&private)?, value);
    }
    if source.functions.len() != model.functions.len() {
        return None;
    }
    let mut functions = HashMap::new();
    for (private, interpretation) in source.functions.iter().zip(model.functions) {
        control.poll().ok()?;
        functions.insert(*captured.get(private)?, interpretation);
    }
    Some(Interpretation {
        constants,
        arrays,
        functions,
    })
}

#[cfg(test)]
#[path = "quantified_bv_ground_tests.rs"]
mod tests;
