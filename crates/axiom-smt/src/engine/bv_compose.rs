#[cfg(test)]
use crate::certify::bitblast::check_bit_blast;
use crate::certify::bitblast::{
    check_bit_blast_with, AcceptedBitBlast, BitBlast, BitBlastError, BitRoot, BitWire, WireLit,
};
use crate::certify::bitblast_compare::{AcceptedCircuitOp, CircuitChecker, CompareError};
#[cfg(test)]
use crate::certify::bitblast_ops::check_bv_op;
use crate::certify::bitblast_ops::{
    check_bv_op_with, BvOp, BvOpError, BvOpRecord, BvParameter, BvParameterizedOperation, BvResult,
    CutScratch, BV_WIDTH_BOUND,
};
use crate::certify::bitblast_work::{Work, WorkError};
use crate::certify::SatLiteral;
use crate::check_control::ProducerFailure;
use std::cell::RefCell;
use std::time::Instant;

mod extend;
mod resources;
mod shared_payload;
pub(crate) use extend::{ExtendingBv, Searched};
use shared_payload::SharedPayload;
#[path = "bv_compose/wide.rs"]
mod wide;
use crate::check_control::{CheckControl, StopReason};
use crate::engine::aig::RootValue;
use crate::engine::aig::{Aig, AigBudget, AigError, AigLit, CircuitStyle, LoweredAig, NodeKind};
use crate::engine::bitblast::{self as circuits, Word, WordError};
use crate::engine::encode::bv_terminal::{BveRemains, Elimination};
use crate::engine::hash::FxHashMap;
use crate::engine::ir::{
    AtomId, AtomKind, BvComparison, BvKind, BvOverflow, BvProblem, IrId, IrKind,
};
#[cfg(any(test, not(feature = "certify")))]
use crate::engine::sat::{SolveResult, Solver};
#[cfg(any(test, not(feature = "certify")))]
use crate::engine::theory::NoTheory;
use crate::engine::{LBool, Var};
use crate::term::{Operator, Sort};
use resources::ProjectionView;
pub(crate) use wide::kind as independent_kind;
pub(crate) use wide::{ComposeLimits, Metrics};

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum ComposeError {
    UnsupportedNode(IrId),
    ArityMismatch {
        node: IrId,
        expected: usize,
        got: usize,
    },
    Word(WordError),
    Lower(AigError),
    GateCheck(BitBlastError),
    BindingRejected(binding::BindingError),
    RootNormalization(crate::certify::bv_roots::Error),
    PayloadChanged,
    SourceChanged,
    ManifestChanged,
    OperationRejected(IrId),
    UnrepresentableOperation(IrId),
    OperationBindingChanged,
    MissingNode(IrId),
    MissingBit(IrId),
    WidthMismatch(IrId),
    MissingVariable(u32),
    UndefinedBit(u32),
    FirstLayer(IrId, BvOpError),
    ValueMismatch(IrId),
    RootFalse(u32),
    Stopped(StopReason),
    IncompleteSolver,
    ModelProposal(crate::engine::encode::bv_terminal::Reason),
    Compare(IrId, CompareError),
    NodeBudget {
        limit: usize,
    },
    ModelNodeBudget {
        limit: usize,
    },
    EvaluatorUnsupported(IrId, IrKind),
    EvaluatorArtifact {
        node: u32,
        reason: crate::certify::bv_eval::BvArtifactReason,
    },
    ModelIncomplete {
        node: u32,
        reason: crate::certify::bv_eval::BvIncompleteReason,
    },
}

impl From<WordError> for ComposeError {
    fn from(value: WordError) -> Self {
        Self::Word(value)
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct NodeProjection {
    pub(crate) source: IrId,
    pub(crate) width: Option<u32>,
    pub(crate) edges: Vec<AigLit>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Manifest {
    pub(crate) epoch: u64,
    pub(crate) template_version: u32,
    pub(crate) widths: Vec<(Sort, u32)>,
    pub(crate) nodes: Vec<NodeProjection>,
    pub(crate) roots: Vec<(u32, IrId, AigLit)>,
    pub(crate) atoms: Vec<(AtomId, AigLit)>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct OperationRecord {
    pub(crate) source: IrId,
    pub(crate) operator: &'static str,
    pub(crate) width: u32,
    pub(crate) bit_index: Option<u32>,
    pub(crate) parameter: BvParameter,
    pub(crate) operands: Vec<Vec<BitRoot>>,
    pub(crate) result: Vec<BitRoot>,
}

impl OperationRecord {
    fn check_width(&self) -> u32 {
        let largest = self
            .operands
            .iter()
            .map(Vec::len)
            .chain(std::iter::once(self.result.len()))
            .max()
            .unwrap_or(1);
        u32::try_from(largest).unwrap_or(u32::MAX).max(self.width)
    }
}

pub(crate) struct CompiledBv {
    limits: ComposeLimits,
    metrics: RefCell<Metrics>,
    problem: BvProblem,
    pub(crate) manifest: Manifest,
    #[cfg(not(feature = "certify"))]
    encoding: LoweredAig,
    sealed_manifest: Manifest,
    pub(crate) payload: SharedPayload,
    sealed_payload: SharedPayload,
    pub(crate) operations: Vec<OperationRecord>,
    sealed_operations: Vec<OperationRecord>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct DecodedNode {
    pub(crate) source: IrId,
    pub(crate) width: Option<u32>,
    pub(crate) bits: Vec<bool>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Candidate {
    pub(crate) nodes: Vec<DecodedNode>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum BvOutcome {
    Satisfiable(Candidate),
    Unsatisfiable,
    Unknown(StopReason),
    CertificateUnknown(crate::engine::encode::bv_terminal::Reason),
}

/// The terminal's accepted receipt with the frozen problem it refutes.
#[derive(Debug)]
pub(crate) struct AcceptedBvUnsat {
    terminal: Box<crate::engine::encode::bv_terminal::AcceptedUnsat>,
    problem: BvProblem,
    preprocessing: Option<super::bv_preprocess::CheckedPreprocessing>,
}

impl AcceptedBvUnsat {
    #[cfg(feature = "certify")]
    pub(super) fn refuting_problem(&self) -> &BvProblem {
        self.bound_problem()
    }

    pub(crate) fn validates(&self) -> bool {
        self.terminal.validates()
            && self
                .preprocessing
                .as_ref()
                .is_none_or(|checked| checked.matches_target(&self.problem))
    }

    fn bound_problem(&self) -> &BvProblem {
        self.preprocessing
            .as_ref()
            .map_or(&self.problem, |checked| checked.source())
    }

    pub(super) fn through_preprocessing(
        mut self,
        checked: super::bv_preprocess::CheckedPreprocessing,
    ) -> Result<Self, ComposeError> {
        if self.preprocessing.is_some() || !checked.matches_target(&self.problem) {
            return Err(ComposeError::SourceChanged);
        }
        self.preprocessing = Some(checked);
        Ok(self)
    }

    /// Whether the receipt validates and refutes exactly `problem`.
    pub(crate) fn matches(&self, problem: &BvProblem) -> bool {
        self.validates() && *self.bound_problem() == *problem
    }
}

/// [`BvOutcome`] whose UNSAT carries the accepted receipt.
pub(crate) enum CertifiedBvOutcome {
    Satisfiable(Candidate),
    Unsatisfiable(Box<AcceptedBvUnsat>),
    Unknown(StopReason),
    CertificateUnknown(crate::engine::encode::bv_terminal::Reason),
}

impl From<CertifiedBvOutcome> for BvOutcome {
    fn from(outcome: CertifiedBvOutcome) -> Self {
        match outcome {
            CertifiedBvOutcome::Satisfiable(candidate) => Self::Satisfiable(candidate),
            CertifiedBvOutcome::Unsatisfiable(_) => Self::Unsatisfiable,
            CertifiedBvOutcome::Unknown(reason) => Self::Unknown(reason),
            CertifiedBvOutcome::CertificateUnknown(reason) => Self::CertificateUnknown(reason),
        }
    }
}

#[cfg(test)]
fn projection(nodes: &[NodeProjection], id: IrId) -> Result<&NodeProjection, ComposeError> {
    let control = CheckControl::new(&crate::query::CheckLimits::default());
    let index = resources::projection_index(nodes, &control)?;
    index
        .get(&id)
        .and_then(|&index| nodes.get(index))
        .ok_or(ComposeError::MissingNode(id))
}

fn word(nodes: impl resources::Projections, id: IrId) -> Result<Word, ComposeError> {
    let node = nodes.projection(id)?;
    if node.width != Some(node.edges.len() as u32) {
        return Err(ComposeError::WidthMismatch(id));
    }
    let mut bits = crate::engine::bitblast::reserve_word_edges(node.edges.len())
        .map_err(|_| ComposeError::Word(crate::engine::bitblast::WordError::AllocationFailed))?;
    bits.extend_from_slice(&node.edges);
    Ok(Word::new(bits)?)
}

fn boolean(nodes: impl resources::Projections, id: IrId) -> Result<AigLit, ComposeError> {
    let node = nodes.projection(id)?;
    if node.width.is_some() || node.edges.len() != 1 {
        return Err(ComposeError::WidthMismatch(id));
    }
    Ok(node.edges[0])
}

fn operation_name(kind: IrKind, id: IrId) -> Result<Option<&'static str>, ComposeError> {
    Ok(Some(match kind {
        IrKind::BitVector(BvKind::Constant(_))
        | IrKind::Ground(Operator::Apply(_) | Operator::BoolConst(_)) => return Ok(None),
        IrKind::BitVector(BvKind::Negate) => "bvneg",
        IrKind::BitVector(BvKind::Udiv) => "bvudiv",
        IrKind::BitVector(BvKind::Urem) => "bvurem",
        IrKind::BitVector(BvKind::Sdiv) => "bvsdiv",
        IrKind::BitVector(BvKind::Srem) => "bvsrem",
        IrKind::BitVector(BvKind::Smod) => "bvsmod",
        IrKind::BitVector(BvKind::Not) => "bvnot",
        IrKind::BitVector(BvKind::And) => "bvand",
        IrKind::BitVector(BvKind::Or) => "bvor",
        IrKind::BitVector(BvKind::Xor) => "bvxor",
        IrKind::BitVector(BvKind::Nand) => "bvnand",
        IrKind::BitVector(BvKind::Nor) => "bvnor",
        IrKind::BitVector(BvKind::Xnor) => "bvxnor",
        IrKind::BitVector(BvKind::Comp) => "bvcomp",
        IrKind::BitVector(BvKind::Concat) => "concat",
        IrKind::BitVector(BvKind::Extract(..)) => "extract",
        IrKind::BitVector(BvKind::Repeat(..)) => "repeat",
        IrKind::BitVector(BvKind::ZeroExtend(..)) => "zero_extend",
        IrKind::BitVector(BvKind::SignExtend(..)) => "sign_extend",
        IrKind::BitVector(BvKind::RotateLeft(..)) => "rotate_left",
        IrKind::BitVector(BvKind::RotateRight(..)) => "rotate_right",
        IrKind::BitVector(BvKind::Add) => "bvadd",
        IrKind::BitVector(BvKind::Subtract) => "bvsub",
        IrKind::BitVector(BvKind::Multiply) => "bvmul",
        IrKind::BitVector(BvKind::Shl) => "bvshl",
        IrKind::BitVector(BvKind::LShr) => "bvlshr",
        IrKind::BitVector(BvKind::AShr) => "bvashr",
        IrKind::BitVector(BvKind::Overflow(kind)) => match kind {
            BvOverflow::Nego => "bvnego",
            BvOverflow::Uaddo => "bvuaddo",
            BvOverflow::Saddo => "bvsaddo",
            BvOverflow::Usubo => "bvusubo",
            BvOverflow::Ssubo => "bvssubo",
            BvOverflow::Umulo => "bvumulo",
            BvOverflow::Smulo => "bvsmulo",
            BvOverflow::Sdivo => "bvsdivo",
        },
        IrKind::BitVector(BvKind::Compare(kind)) => match kind {
            BvComparison::Ult => "bvult",
            BvComparison::Ule => "bvule",
            BvComparison::Ugt => "bvugt",
            BvComparison::Uge => "bvuge",
            BvComparison::Slt => "bvslt",
            BvComparison::Sle => "bvsle",
            BvComparison::Sgt => "bvsgt",
            BvComparison::Sge => "bvsge",
        },
        IrKind::BitVector(BvKind::BitSelect(_)) => "bit",
        IrKind::Ground(op) => match op {
            Operator::Equal => "equal",
            Operator::Distinct => "distinct",
            Operator::Not => "not",
            Operator::And => "and",
            Operator::Or => "or",
            Operator::Xor => "xor",
            Operator::Implies => "implies",
            Operator::Ite => "ite",
            _ => return Err(ComposeError::UnsupportedNode(id)),
        },
        _ => return Err(ComposeError::UnsupportedNode(id)),
    }))
}

fn compile_node(
    aig: &mut Aig,
    nodes: impl resources::Projections + Copy,
    kind: IrKind,
    id: IrId,
    args: &[IrId],
    width: Option<u32>,
    constant: Option<&[bool]>,
) -> Result<Vec<AigLit>, ComposeError> {
    let result = match kind {
        IrKind::Ground(Operator::Apply(_)) => {
            if let Some(width) = width {
                circuits::input_word(aig, width)?
            } else {
                Word::new(vec![aig.new_input()])?
            }
        }
        IrKind::BitVector(BvKind::Constant(_)) => {
            let constant = constant.ok_or(ComposeError::MissingBit(id))?;
            let mut bits = crate::engine::bitblast::reserve_word_edges(constant.len())
                .map_err(|_| ComposeError::Word(WordError::AllocationFailed))?;
            for &bit in constant {
                bits.push(if bit { AigLit::TRUE } else { AigLit::FALSE });
            }
            Word::new(bits)?
        }
        IrKind::BitVector(BvKind::Udiv) => {
            circuits::division::bvudiv(aig, &word(nodes, args[0])?, &word(nodes, args[1])?)?
        }
        IrKind::BitVector(BvKind::Urem) => {
            circuits::division::bvurem(aig, &word(nodes, args[0])?, &word(nodes, args[1])?)?
        }
        IrKind::BitVector(BvKind::Sdiv) => {
            circuits::division::bvsdiv(aig, &word(nodes, args[0])?, &word(nodes, args[1])?)?
        }
        IrKind::BitVector(BvKind::Srem) => {
            circuits::division::bvsrem(aig, &word(nodes, args[0])?, &word(nodes, args[1])?)?
        }
        IrKind::BitVector(BvKind::Smod) => {
            circuits::division::bvsmod(aig, &word(nodes, args[0])?, &word(nodes, args[1])?)?
        }
        IrKind::BitVector(BvKind::And) => {
            circuits::bitwise_and(aig, &word(nodes, args[0])?, &word(nodes, args[1])?)?
        }
        IrKind::BitVector(BvKind::Or) => {
            circuits::bitwise_or(aig, &word(nodes, args[0])?, &word(nodes, args[1])?)?
        }
        IrKind::BitVector(BvKind::Xor) => {
            circuits::bitwise_xor(aig, &word(nodes, args[0])?, &word(nodes, args[1])?)?
        }
        IrKind::BitVector(BvKind::Nand) => {
            circuits::bitwise_nand(aig, &word(nodes, args[0])?, &word(nodes, args[1])?)?
        }
        IrKind::BitVector(BvKind::Nor) => {
            circuits::bitwise_nor(aig, &word(nodes, args[0])?, &word(nodes, args[1])?)?
        }
        IrKind::BitVector(BvKind::Xnor) => {
            circuits::bitwise_xnor(aig, &word(nodes, args[0])?, &word(nodes, args[1])?)?
        }
        IrKind::BitVector(BvKind::Comp) => {
            circuits::comp(aig, &word(nodes, args[0])?, &word(nodes, args[1])?)?
        }
        IrKind::BitVector(BvKind::Negate) => circuits::negate(aig, &word(nodes, args[0])?)?,
        IrKind::BitVector(BvKind::Not) => circuits::not(&word(nodes, args[0])?)?,
        IrKind::BitVector(BvKind::Concat) => {
            circuits::concat(&word(nodes, args[0])?, &word(nodes, args[1])?)?
        }
        IrKind::BitVector(BvKind::Extract(high, low)) => {
            circuits::extract(&word(nodes, args[0])?, high, low)?
        }
        IrKind::BitVector(BvKind::Repeat(count)) => {
            circuits::repeat(&word(nodes, args[0])?, count)?
        }
        IrKind::BitVector(BvKind::ZeroExtend(count)) => {
            circuits::zero_extend(&word(nodes, args[0])?, count)?
        }
        IrKind::BitVector(BvKind::SignExtend(count)) => {
            circuits::sign_extend(&word(nodes, args[0])?, count)?
        }
        IrKind::BitVector(BvKind::RotateLeft(count)) => {
            circuits::rotate_left(&word(nodes, args[0])?, count)?
        }
        IrKind::BitVector(BvKind::RotateRight(count)) => {
            circuits::rotate_right(&word(nodes, args[0])?, count)?
        }
        IrKind::Ground(Operator::Ite) if width.is_some() => circuits::choose(
            aig,
            boolean(nodes, args[0])?,
            &word(nodes, args[1])?,
            &word(nodes, args[2])?,
        )?,
        IrKind::BitVector(BvKind::Add) => {
            circuits::add(aig, &word(nodes, args[0])?, &word(nodes, args[1])?)?
        }
        IrKind::BitVector(BvKind::Subtract) => {
            circuits::sub(aig, &word(nodes, args[0])?, &word(nodes, args[1])?)?
        }
        IrKind::BitVector(BvKind::Multiply) => {
            circuits::multiply(aig, &word(nodes, args[0])?, &word(nodes, args[1])?)?
        }
        IrKind::BitVector(BvKind::Shl) => {
            circuits::shift::bvshl(aig, &word(nodes, args[0])?, &word(nodes, args[1])?)?
        }
        IrKind::BitVector(BvKind::LShr) => {
            circuits::shift::bvlshr(aig, &word(nodes, args[0])?, &word(nodes, args[1])?)?
        }
        IrKind::BitVector(BvKind::AShr) => {
            circuits::shift::bvashr(aig, &word(nodes, args[0])?, &word(nodes, args[1])?)?
        }
        _ => {
            let edge = match kind {
                IrKind::BitVector(BvKind::Compare(comparison)) => {
                    let a = word(nodes, args[0])?;
                    let b = word(nodes, args[1])?;
                    match comparison {
                        BvComparison::Ult => circuits::bvult(aig, &a, &b)?,
                        BvComparison::Ule => circuits::bvule(aig, &a, &b)?,
                        BvComparison::Ugt => circuits::bvugt(aig, &a, &b)?,
                        BvComparison::Uge => circuits::bvuge(aig, &a, &b)?,
                        BvComparison::Slt => circuits::bvslt(aig, &a, &b)?,
                        BvComparison::Sle => circuits::bvsle(aig, &a, &b)?,
                        BvComparison::Sgt => circuits::bvsgt(aig, &a, &b)?,
                        BvComparison::Sge => circuits::bvsge(aig, &a, &b)?,
                    }
                }
                IrKind::BitVector(BvKind::Overflow(overflow)) => {
                    let a = word(nodes, args[0])?;
                    match overflow {
                        BvOverflow::Nego => circuits::neg_overflow(aig, &a),
                        _ => {
                            let b = word(nodes, args[1])?;
                            match overflow {
                                BvOverflow::Uaddo => circuits::add_unsigned_overflow(aig, &a, &b)?,
                                BvOverflow::Saddo => circuits::add_signed_overflow(aig, &a, &b)?,
                                BvOverflow::Usubo => circuits::sub_unsigned_overflow(aig, &a, &b)?,
                                BvOverflow::Ssubo => circuits::sub_signed_overflow(aig, &a, &b)?,
                                BvOverflow::Umulo => circuits::mul_unsigned_overflow(aig, &a, &b)?,
                                BvOverflow::Smulo => circuits::mul_signed_overflow(aig, &a, &b)?,
                                BvOverflow::Sdivo => circuits::div_signed_overflow(aig, &a, &b)?,
                                _ => unreachable!("handled by the outer match"),
                            }
                        }
                    }
                }
                IrKind::BitVector(BvKind::BitSelect(index)) => {
                    word(nodes, args[0])?.bit(index as usize)
                }
                IrKind::Ground(Operator::Equal) if nodes.projection(args[0])?.width.is_some() => {
                    circuits::equal(aig, &word(nodes, args[0])?, &word(nodes, args[1])?)?
                }
                IrKind::Ground(Operator::Distinct)
                    if nodes.projection(args[0])?.width.is_some() =>
                {
                    let words = args
                        .iter()
                        .map(|&id| word(nodes, id))
                        .collect::<Result<Vec<_>, _>>()?;
                    circuits::distinct(aig, &words)?
                }
                IrKind::Ground(Operator::BoolConst(true)) => AigLit::TRUE,
                IrKind::Ground(Operator::BoolConst(false)) => AigLit::FALSE,
                IrKind::Ground(op) => {
                    let edges = args
                        .iter()
                        .map(|&id| boolean(nodes, id))
                        .collect::<Result<Vec<_>, _>>()?;
                    match op {
                        Operator::Not => edges[0].negate(),
                        Operator::And => edges
                            .iter()
                            .fold(AigLit::TRUE, |acc, &edge| aig.and(acc, edge)),
                        Operator::Or => edges.iter().fold(AigLit::FALSE, |acc, &edge| {
                            aig.and(acc.negate(), edge.negate()).negate()
                        }),
                        Operator::Xor => circuits::add(
                            aig,
                            &Word::new(vec![edges[0]])?,
                            &Word::new(vec![edges[1]])?,
                        )?
                        .bit(0),
                        Operator::Implies => {
                            let antecedent = edges[..edges.len() - 1]
                                .iter()
                                .fold(AigLit::TRUE, |acc, &edge| aig.and(acc, edge));
                            aig.and(antecedent, edges[edges.len() - 1].negate())
                                .negate()
                        }
                        Operator::Ite => {
                            let left = aig.and(edges[0], edges[1]);
                            let right = aig.and(edges[0].negate(), edges[2]);
                            aig.and(left.negate(), right.negate()).negate()
                        }
                        Operator::Equal => circuits::add(
                            aig,
                            &Word::new(vec![edges[0]])?,
                            &Word::new(vec![edges[1]])?,
                        )?
                        .bit(0)
                        .negate(),
                        Operator::Distinct => {
                            if edges.len() > 2 {
                                AigLit::FALSE
                            } else {
                                circuits::add(
                                    aig,
                                    &Word::new(vec![edges[0]])?,
                                    &Word::new(vec![edges[1]])?,
                                )?
                                .bit(0)
                            }
                        }
                        _ => return Err(ComposeError::UnsupportedNode(id)),
                    }
                }
                _ => return Err(ComposeError::UnsupportedNode(id)),
            };
            Word::new(vec![edge])?
        }
    };
    let mut bits = crate::engine::bitblast::reserve_word_edges(result.width() as usize)
        .map_err(|_| ComposeError::Word(WordError::AllocationFailed))?;
    for bit in 0..result.width() as usize {
        bits.push(result.bit(bit));
    }
    Ok(bits)
}

fn indexed_wire_ref(
    edge: AigLit,
    payload: &BitBlast<u32>,
    index: &FxHashMap<u32, u32>,
) -> Result<BitRoot, ComposeError> {
    if edge.is_constant() {
        return wire_ref(edge, payload);
    }
    let wire = *index
        .get(&edge.node())
        .ok_or(ComposeError::MissingVariable(edge.node()))?;
    Ok(BitRoot::Wire(WireLit {
        wire,
        negated: edge.negated(),
    }))
}

fn wire_ref(edge: AigLit, payload: &BitBlast<u32>) -> Result<BitRoot, ComposeError> {
    if edge.is_constant() {
        return Ok(if edge.negated() {
            BitRoot::True
        } else {
            BitRoot::False
        });
    }
    let wire = payload
        .identities
        .iter()
        .position(|&node| node == edge.node())
        .ok_or(ComposeError::MissingVariable(edge.node()))?;
    Ok(BitRoot::Wire(WireLit {
        wire: wire as u32,
        negated: edge.negated(),
    }))
}

/// Deep field-wise copy of the manifest's independent snapshot.
/// Each edge vector is reserved and copied fallibly; every retained leaf is
/// copied so the sealed snapshot is never aliasable with the live manifest.
fn sealed_manifest(work: &mut Work<'_>, manifest: &Manifest) -> Result<Manifest, WorkError> {
    let mut widths = work.vector(manifest.widths.len())?;
    for &(sort, width) in &manifest.widths {
        work.step()?;
        widths.push((sort, width));
    }
    let mut nodes = work.vector(manifest.nodes.len())?;
    for node in &manifest.nodes {
        work.step()?;
        nodes.push(NodeProjection {
            source: node.source,
            width: node.width,
            edges: work.copy(&node.edges)?,
        });
    }
    let roots = work.copy(&manifest.roots)?;
    let atoms = work.copy(&manifest.atoms)?;
    Ok(Manifest {
        epoch: manifest.epoch,
        template_version: manifest.template_version,
        widths,
        nodes,
        roots,
        atoms,
    })
}

/// Deep field-wise copy of the sealed operation records.
fn sealed_operations(
    work: &mut Work<'_>,
    operations: &[OperationRecord],
) -> Result<Vec<OperationRecord>, WorkError> {
    let mut sealed = work.vector(operations.len())?;
    for operation in operations {
        work.step()?;
        let mut operands = work.vector(operation.operands.len())?;
        for bits in &operation.operands {
            work.step()?;
            operands.push(work.copy(bits)?);
        }
        sealed.push(OperationRecord {
            source: operation.source,
            operator: operation.operator,
            width: operation.width,
            bit_index: operation.bit_index,
            parameter: operation.parameter,
            operands,
            result: work.copy(&operation.result)?,
        });
    }
    Ok(sealed)
}

pub(crate) fn compile_bv(
    problem: &BvProblem,
    budget: &AigBudget,
    control: &CheckControl,
) -> Result<CompiledBv, ComposeError> {
    compile_bv_with_limits(problem, budget, &ComposeLimits::for_budget(budget), control)
}

#[allow(clippy::disallowed_methods, reason = "R B101")]
pub(crate) fn compile_bv_with_limits(
    problem: &BvProblem,
    budget: &AigBudget,
    limits: &ComposeLimits,
    control: &CheckControl,
) -> Result<CompiledBv, ComposeError> {
    #[allow(clippy::disallowed_methods, reason = "R B100")]
    let started = Instant::now();
    control.poll().map_err(ComposeError::Stopped)?;
    if problem.nodes().len() > limits.max_nodes {
        return Err(ComposeError::NodeBudget {
            limit: limits.max_nodes,
        });
    }
    resources::preflight(problem, budget, control)?;
    resources::check_admitted_arities(problem, control)?;
    let mut aig = Aig::controlled_with_style(control, limits.circuit_style);
    let mut nodes = Vec::new();
    let mut node_index = FxHashMap::default();
    for node in problem.nodes() {
        control.poll().map_err(ComposeError::Stopped)?;
        let edges = compile_node(
            &mut aig,
            ProjectionView::new(&nodes, &node_index),
            node.kind,
            node.id,
            &node.arguments,
            node.width.map(|w| w.get()),
            node.constant.as_deref(),
        );
        aig.check().map_err(ComposeError::Lower)?;
        let edges = edges?;
        crate::certify::bitblast::preflight_storage(
            usize::try_from(aig.node_count()).unwrap().saturating_sub(1),
            0,
            problem.roots().len(),
            control,
        )
        .map_err(ComposeError::Stopped)?;
        if usize::try_from(aig.node_count()).unwrap().saturating_sub(1) > limits.max_gates {
            return Err(ComposeError::Lower(AigError::Exhausted {
                kind: crate::engine::aig::AigBudgetKind::Vars,
                needed: usize::try_from(aig.node_count()).unwrap().saturating_sub(1),
                allowed: limits.max_gates,
            }));
        }
        node_index.insert(node.id, nodes.len());
        nodes.push(NodeProjection {
            source: node.id,
            width: node.width.map(|w| w.get()),
            edges,
        });
    }
    let projections = ProjectionView::new(&nodes, &node_index);
    let roots = problem
        .roots()
        .iter()
        .map(|root| Ok((root.ordinal, root.node, boolean(projections, root.node)?)))
        .collect::<Result<Vec<_>, ComposeError>>()?;
    let mut equality_index = FxHashMap::default();
    for (count, node) in problem.nodes().iter().enumerate() {
        resources::poll(control, count)?;
        if node.kind == IrKind::Ground(Operator::Equal) && node.arguments.len() >= 2 {
            let left = node.arguments[0];
            let right = node.arguments[1];
            equality_index.entry((left, right)).or_insert(node.id);
            equality_index.entry((right, left)).or_insert(node.id);
        }
    }
    let mut atoms = Vec::new();
    for (count, &(id, kind)) in problem.atoms().iter().enumerate() {
        resources::poll(control, count)?;
        let edge = match kind {
            AtomKind::Boolean(node) => boolean(projections, node)?,
            AtomKind::Equality(left, right) => {
                let source = *equality_index
                    .get(&(left, right))
                    .ok_or(ComposeError::MissingNode(left))?;
                boolean(projections, source)?
            }
        };
        atoms.push((id, edge));
    }
    let manifest = Manifest {
        epoch: problem.epoch(),
        template_version: 1,
        widths: problem
            .widths()
            .iter()
            .map(|&(sort, w)| (sort, w.get()))
            .collect(),
        nodes,
        roots,
        atoms,
    };
    let mut gates = 0usize;
    for node in 0..aig.node_count() {
        resources::poll(control, node as usize)?;
        if matches!(aig.node_kind(node), NodeKind::And(..)) {
            gates += 1;
        }
    }
    crate::certify::bitblast::preflight_storage(
        usize::try_from(aig.node_count()).unwrap().saturating_sub(1),
        gates,
        manifest.roots.len(),
        control,
    )
    .map_err(ComposeError::Stopped)?;
    // Extra roots retain reconstruction edges without imposing assertions.
    let mut lowering_roots: Vec<_> = manifest.roots.iter().map(|root| root.2).collect();
    lowering_roots.extend(
        manifest
            .nodes
            .iter()
            .flat_map(|node| node.edges.iter().copied()),
    );
    let mut lowered = aig
        .lower(&lowering_roots, budget, control)
        .map_err(|error| match error {
            AigError::Stopped(reason) => ComposeError::Stopped(reason),
            error => ComposeError::Lower(error),
        })?;
    lowered
        .retain_root_prefix(manifest.roots.len())
        .ok_or(ComposeError::ManifestChanged)?;
    let (payload, operations, operations_above_four) = {
        let payload = bridge_with(&aig, &lowered, control)?;
        let work = Work::new(control, usize::MAX)
            .map_err(|error| ComposeError::Stopped(error.stop(control)))?;
        let mut wire_index = FxHashMap::default();
        work.map(&mut wire_index, payload.identities.len())
            .map_err(|error| ComposeError::Stopped(error.stop(control)))?;
        for (wire, &identity) in payload.identities.iter().enumerate() {
            resources::poll(control, wire)?;
            wire_index.insert(identity, u32::try_from(wire).unwrap());
        }
        let operation_index = resources::projection_index(&manifest.nodes, control)?;
        let operations = build_operation_records(
            problem,
            ProjectionView::new(&manifest.nodes, &operation_index),
            &payload,
            &wire_index,
            control,
        )?;
        let operations_above_four = operations
            .iter()
            .filter(|operation| operation.check_width() > BV_WIDTH_BOUND)
            .count();
        (payload, operations, operations_above_four)
    };
    let payload = SharedPayload::from(payload);
    let mut sealed_work = Work::new(control, usize::MAX)
        .map_err(|error| ComposeError::Stopped(error.stop(control)))?;
    let sealed_manifest = sealed_manifest(&mut sealed_work, &manifest)
        .map_err(|error| ComposeError::Stopped(error.stop(control)))?;
    let sealed_operations = sealed_operations(&mut sealed_work, &operations)
        .map_err(|error| ComposeError::Stopped(error.stop(control)))?;
    let compiled = CompiledBv {
        limits: *limits,
        metrics: RefCell::new(Metrics {
            compile_ns: started.elapsed().as_nanos(),
            operations_above_four,
            gates,
            ..Metrics::default()
        }),
        problem: problem.clone(),
        #[cfg(not(feature = "certify"))]
        encoding: lowered,
        sealed_manifest,
        manifest,
        sealed_payload: payload.clone(),
        payload,
        sealed_operations,
        operations,
    };
    control.poll().map_err(ComposeError::Stopped)?;
    Ok(compiled)
}

fn build_operation_records(
    problem: &BvProblem,
    projections: ProjectionView<'_>,
    payload: &BitBlast<u32>,
    wire_index: &FxHashMap<u32, u32>,
    control: &CheckControl,
) -> Result<Vec<OperationRecord>, ComposeError> {
    let mut operations = Vec::new();
    for (count, node) in problem.nodes().iter().enumerate() {
        resources::poll(control, count)?;
        let Some(operator) = operation_name(node.kind, node.id)? else {
            continue;
        };
        let source = projections.get(node.id)?;
        let operands = node
            .arguments
            .iter()
            .map(|&id| {
                projections
                    .get(id)?
                    .edges
                    .iter()
                    .map(|&edge| indexed_wire_ref(edge, payload, wire_index))
                    .collect::<Result<Vec<_>, _>>()
            })
            .collect::<Result<Vec<_>, _>>()?;
        let width_operand = if node.kind == IrKind::Ground(Operator::Ite) {
            1
        } else {
            0
        };
        let width = node
            .arguments
            .get(width_operand)
            .map(|&id| projections.get(id).map(|node| node.width.unwrap_or(1)))
            .transpose()?
            .unwrap_or(1);
        operations.push(OperationRecord {
            source: node.id,
            operator,
            width,
            parameter: match node.kind {
                IrKind::BitVector(BvKind::Extract(high, low)) => BvParameter::Extract { high, low },
                IrKind::BitVector(
                    BvKind::Repeat(count)
                    | BvKind::ZeroExtend(count)
                    | BvKind::SignExtend(count)
                    | BvKind::RotateLeft(count)
                    | BvKind::RotateRight(count),
                ) => BvParameter::Count(count),
                _ => BvParameter::None,
            },
            bit_index: match node.kind {
                IrKind::BitVector(BvKind::BitSelect(index)) => Some(index),
                _ => None,
            },
            operands,
            result: source
                .edges
                .iter()
                .map(|&edge| indexed_wire_ref(edge, payload, wire_index))
                .collect::<Result<Vec<_>, _>>()?,
        });
    }
    Ok(operations)
}

fn op_of(operator: &str) -> Option<BvOp> {
    Some(match operator {
        "bvneg" => BvOp::Neg,
        "bvudiv" => BvOp::Udiv,
        "bvurem" => BvOp::Urem,
        "bvsdiv" => BvOp::Sdiv,
        "bvsrem" => BvOp::Srem,
        "bvsmod" => BvOp::Smod,
        "bvnot" => BvOp::Not,
        "bvand" => BvOp::And,
        "bvor" => BvOp::Or,
        "bvxor" => BvOp::Xor,
        "bvnand" => BvOp::Nand,
        "bvnor" => BvOp::Nor,
        "bvxnor" => BvOp::Xnor,
        "bvcomp" => BvOp::Comp,
        "concat" => BvOp::Concat,
        "extract" => BvOp::Extract,
        "repeat" => BvOp::Repeat,
        "zero_extend" => BvOp::ZeroExtend,
        "sign_extend" => BvOp::SignExtend,
        "rotate_left" => BvOp::RotateLeft,
        "rotate_right" => BvOp::RotateRight,
        "bvadd" => BvOp::Add,
        "bvsub" => BvOp::Sub,
        "bvmul" => BvOp::Mul,
        "bvshl" => BvOp::Shl,
        "bvlshr" => BvOp::Lshr,
        "bvashr" => BvOp::Ashr,
        "bvnego" => BvOp::NegOv,
        "bvuaddo" => BvOp::AddUOv,
        "bvsaddo" => BvOp::AddSOv,
        "bvusubo" => BvOp::SubUOv,
        "bvssubo" => BvOp::SubSOv,
        "bvumulo" => BvOp::MulUOv,
        "bvsmulo" => BvOp::MulSOv,
        "bvsdivo" => BvOp::DivSOv,
        "bvult" => BvOp::Ult,
        "bvule" => BvOp::Ule,
        "bvugt" => BvOp::Ugt,
        "bvuge" => BvOp::Uge,
        "bvslt" => BvOp::Slt,
        "bvsle" => BvOp::Sle,
        "bvsgt" => BvOp::Sgt,
        "bvsge" => BvOp::Sge,
        "equal" => BvOp::Equal,
        "distinct" => BvOp::Distinct,
        _ => return None,
    })
}

fn wires_of(work: &mut Work<'_>, bits: &[BitRoot]) -> Result<Vec<BitRoot>, WorkError> {
    work.copy(bits)
}

fn bv_record(
    operation: &OperationRecord,
    control: &CheckControl,
) -> Result<BvOpRecord<u32, BitRoot, BvParameterizedOperation>, ComposeError> {
    use crate::certify::bitblast_ops::BvOpKind;
    let op = op_of(operation.operator)
        .map(BvOpKind::Bv)
        .or_else(|| {
            Some(match operation.operator {
                "not" => BvOpKind::Not,
                "and" => BvOpKind::And,
                "or" => BvOpKind::Or,
                "xor" => BvOpKind::Xor,
                "implies" => BvOpKind::Implies,
                "ite" => BvOpKind::Ite,
                "bit" => BvOpKind::Bit,
                _ => return None,
            })
        })
        .ok_or(ComposeError::UnrepresentableOperation(operation.source))?;
    let mut work = Work::new(control, usize::MAX)
        .map_err(|error| ComposeError::Stopped(error.stop(control)))?;
    let word_result = op.word_result() || (op == BvOpKind::Ite && operation.result.len() > 1);
    if !word_result && operation.result.len() != 1 {
        return Err(ComposeError::UnrepresentableOperation(operation.source));
    }
    let mut operands = work
        .vector(operation.operands.len())
        .map_err(|error| ComposeError::Stopped(error.stop(control)))?;
    for bits in &operation.operands {
        work.step()
            .map_err(|error| ComposeError::Stopped(error.stop(control)))?;
        operands.push(
            wires_of(&mut work, bits)
                .map_err(|error| ComposeError::Stopped(error.stop(control)))?,
        );
    }
    let result = if word_result {
        BvResult::Word(
            wires_of(&mut work, &operation.result)
                .map_err(|error| ComposeError::Stopped(error.stop(control)))?,
        )
    } else {
        BvResult::Predicate(operation.result[0])
    };
    let width = if op == BvOpKind::Ite {
        operation
            .operands
            .get(1)
            .map_or(operation.width, |bits| bits.len() as u32)
    } else {
        operation.width
    };
    Ok(BvOpRecord {
        op: BvParameterizedOperation {
            kind: op,
            parameter: operation
                .bit_index
                .map_or(operation.parameter, BvParameter::Bit),
        },
        width,
        operands,
        result,
        ident: 0,
    })
}

fn check_operation_records_inner(
    compiled: &CompiledBv,
    accepted: &AcceptedBitBlast<u32>,
    control: &CheckControl,
) -> Result<usize, ComposeError> {
    let mut checker = CircuitChecker::new(accepted);
    check_operations(
        compiled,
        accepted,
        control,
        |_, record, max_work, control| checker.check(record, max_work, control),
    )
}

fn check_operations(
    compiled: &CompiledBv,
    accepted: &AcceptedBitBlast<u32>,
    control: &CheckControl,
    mut compare: impl FnMut(
        &AcceptedBitBlast<u32>,
        &BvOpRecord<u32, BitRoot, BvParameterizedOperation>,
        usize,
        &CheckControl,
    ) -> Result<
        AcceptedCircuitOp<u32, BitRoot, BvParameterizedOperation>,
        CompareError,
    >,
) -> Result<usize, ComposeError> {
    if compiled.operations != compiled.sealed_operations {
        return Err(ComposeError::OperationBindingChanged);
    }
    let mut checked = 0;
    let mut scratch = CutScratch::default();
    #[allow(clippy::disallowed_methods, reason = "R B103")]
    for operation in &compiled.operations {
        control.poll().map_err(ComposeError::Stopped)?;
        let record = bv_record(operation, control)?;
        #[allow(clippy::disallowed_methods, reason = "R B102")]
        let started = Instant::now();
        let exhaustive = if operation.check_width() <= BV_WIDTH_BOUND {
            match check_bv_op_with(accepted, &record, &mut scratch) {
                Ok(_) => Some(Ok(())),
                Err(BvOpError::WordMismatch { .. } | BvOpError::PredicateMismatch { .. }) => None,
                Err(error) => Some(Err(ComposeError::FirstLayer(operation.source, error))),
            }
        } else {
            None
        };
        let result = if let Some(result) = exhaustive {
            result
        } else {
            let compared = compare(accepted, &record, compiled.limits.compare_work, control);
            control.poll().map_err(ComposeError::Stopped)?;
            match compared {
                Ok(checked) if checked.matches(accepted, &record) => {
                    compiled.metrics.borrow_mut().compare_accepted += 1;
                    Ok(())
                }
                Ok(_) => Err(ComposeError::OperationBindingChanged),
                Err(error) => match control.poll() {
                    Err(reason) => Err(ComposeError::Stopped(reason)),
                    Ok(()) => Err(ComposeError::Compare(operation.source, error)),
                },
            }
        };
        compiled.metrics.borrow_mut().compare_ns += started.elapsed().as_nanos();
        result?;
        checked += 1;
    }
    Ok(checked)
}

#[cfg(test)]
fn insert_accepted(
    compiled: &CompiledBv,
    accepted: &AcceptedBitBlast<u32>,
    solver: &mut Solver<NoTheory>,
    control: &CheckControl,
) -> Result<(), ComposeError> {
    if !accepted.matches(&compiled.payload) {
        return Err(ComposeError::PayloadChanged);
    }
    if compiled.payload != compiled.sealed_payload {
        return Err(ComposeError::PayloadChanged);
    }
    if compiled.manifest != compiled.sealed_manifest {
        return Err(ComposeError::ManifestChanged);
    }
    check_operation_records(compiled, accepted, control)?;
    control.poll().map_err(ComposeError::Stopped)?;
    let wire_index: FxHashMap<_, _> = compiled
        .payload
        .identities
        .iter()
        .enumerate()
        .map(|(wire, &identity)| (identity, u32::try_from(wire).unwrap()))
        .collect();
    let mut frozen = Vec::new();
    for edge in compiled.manifest.nodes.iter().flat_map(|node| &node.edges) {
        if let BitRoot::Wire(lit) = indexed_wire_ref(*edge, &compiled.payload, &wire_index)? {
            frozen.push(Var(compiled.payload.var_of[lit.wire as usize]));
        }
    }
    for _ in 0..compiled.payload.num_vars {
        solver.new_var();
    }
    for var in frozen {
        solver.freeze_var(var);
    }
    for clause in &compiled.payload.clauses {
        let clause: Vec<_> = clause
            .iter()
            .map(|lit| Var(lit.variable).lit(!lit.positive))
            .collect();
        solver.add_clause(&clause);
    }
    Ok(())
}

#[cfg(any(test, feature = "certify"))]
pub(crate) fn check_compiled(
    compiled: &CompiledBv,
    control: &CheckControl,
) -> Result<BvOutcome, ComposeError> {
    match check_compiled_inner(compiled, control) {
        Err(ComposeError::Stopped(reason)) => Ok(BvOutcome::Unknown(reason)),
        result => result,
    }
}

#[cfg(any(test, feature = "certify"))]
fn check_compiled_inner(
    compiled: &CompiledBv,
    control: &CheckControl,
) -> Result<BvOutcome, ComposeError> {
    if let Err(reason) = control.poll() {
        return Ok(BvOutcome::Unknown(reason));
    }
    let accepted = accept_compiled(compiled, control)?;
    #[cfg(feature = "certify")]
    {
        decide_checked(compiled, &accepted, Elimination::Run, control)
    }
    #[cfg(not(feature = "certify"))]
    {
        let mut solver = Solver::new(NoTheory);
        let insertion_started = Instant::now();
        let compare_before = compiled.metrics.borrow().compare_ns;
        if let Err(error) = insert_accepted(compiled, &accepted, &mut solver, control) {
            return match error {
                ComposeError::Stopped(reason) => Ok(BvOutcome::Unknown(reason)),
                error => Err(error),
            };
        }
        let compare_elapsed = compiled.metrics.borrow().compare_ns - compare_before;
        compiled.metrics.borrow_mut().compile_ns += insertion_started
            .elapsed()
            .as_nanos()
            .saturating_sub(compare_elapsed);
        decide_owned(compiled, &mut solver, control)
    }
}

fn same_input(
    expected: &BvProblem,
    actual: &BvProblem,
    control: &CheckControl,
) -> Result<(), ComposeError> {
    fn same<T: Eq>(left: &[T], right: &[T], control: &CheckControl) -> Result<(), ComposeError> {
        if left.len() != right.len() {
            return Err(ComposeError::SourceChanged);
        }
        for (left, right) in left.iter().zip(right) {
            control.poll().map_err(ComposeError::Stopped)?;
            if left != right {
                return Err(ComposeError::SourceChanged);
            }
        }
        Ok(())
    }
    control.poll().map_err(ComposeError::Stopped)?;
    if expected.epoch() != actual.epoch()
        || expected.bool_sort() != actual.bool_sort()
        || expected.nodes().len() != actual.nodes().len()
    {
        return Err(ComposeError::SourceChanged);
    }
    same(expected.widths(), actual.widths(), control)?;
    same(expected.roots(), actual.roots(), control)?;
    same(expected.atoms(), actual.atoms(), control)?;
    for (left, right) in expected.nodes().iter().zip(actual.nodes()) {
        control.poll().map_err(ComposeError::Stopped)?;
        if left.id != right.id
            || left.kind != right.kind
            || left.sort != right.sort
            || left.width != right.width
        {
            return Err(ComposeError::SourceChanged);
        }
        same(&left.arguments, &right.arguments, control)?;
        match (&left.constant, &right.constant) {
            (Some(left), Some(right)) => same(left, right, control)?,
            (None, None) => {}
            _ => return Err(ComposeError::SourceChanged),
        }
    }
    control.poll().map_err(ComposeError::Stopped)
}

#[cfg(feature = "certify")]
fn check_compiled_for_input(
    expected: &BvProblem,
    compiled: &CompiledBv,
    control: &CheckControl,
) -> Result<BvOutcome, ComposeError> {
    match same_input(expected, &compiled.problem, control) {
        Err(ComposeError::Stopped(reason)) => Ok(BvOutcome::Unknown(reason)),
        Err(error) => Err(error),
        Ok(()) => check_compiled(compiled, control),
    }
}

#[cfg(feature = "certify")]
fn decide_checked(
    compiled: &CompiledBv,
    accepted: &AcceptedBitBlast<u32>,
    elimination: Elimination,
    control: &CheckControl,
) -> Result<BvOutcome, ComposeError> {
    decide_checked_with_remains(compiled, accepted, elimination, false, control)
        .map(|(outcome, _)| outcome)
}

fn decide_checked_with_remains(
    compiled: &CompiledBv,
    accepted: &AcceptedBitBlast<u32>,
    elimination: Elimination,
    edge_pivots: bool,
    control: &CheckControl,
) -> Result<(BvOutcome, Option<BveRemains>), ComposeError> {
    decide_certified(compiled, accepted, elimination, edge_pivots, control)
        .map(|(outcome, remains)| (outcome.into(), remains))
}

/// The variables the terminal keeps frozen under `elimination`, one list for its planner, prefix
/// checker, reduced search and original search. `Skip`, or a caller without `edge_pivots`, freezes
/// every manifest node edge; otherwise `Run` and `Bounded` freeze only root and atom literals for
/// every search, because the terminal reconstructs every eliminated edge and checks the original
/// CNF before the model is decoded.
pub(crate) fn terminal_frozen(
    compiled: &CompiledBv,
    elimination: Elimination,
    edge_pivots: bool,
    control: &CheckControl,
) -> Result<Vec<Var>, ComposeError> {
    let mut wire_index = FxHashMap::default();
    for (wire, &identity) in compiled.payload.identities.iter().enumerate() {
        control.poll().map_err(ComposeError::Stopped)?;
        wire_index.insert(identity, u32::try_from(wire).unwrap());
    }
    let mut frozen = Vec::new();
    let mut freeze = |edge: AigLit| {
        control.poll().map_err(ComposeError::Stopped)?;
        if let BitRoot::Wire(lit) = indexed_wire_ref(edge, &compiled.payload, &wire_index)? {
            frozen.push(Var(compiled.payload.var_of[lit.wire as usize]));
        }
        Ok::<_, ComposeError>(())
    };
    if elimination == Elimination::Skip || !edge_pivots {
        for &edge in compiled.manifest.nodes.iter().flat_map(|node| &node.edges) {
            freeze(edge)?;
        }
    } else {
        for &(_, _, edge) in &compiled.manifest.roots {
            freeze(edge)?;
        }
        for &(_, edge) in &compiled.manifest.atoms {
            freeze(edge)?;
        }
    }
    Ok(frozen)
}

#[allow(clippy::disallowed_methods, reason = "R B105")]
fn prepare_terminal(
    compiled: &CompiledBv,
    accepted: &AcceptedBitBlast<u32>,
    elimination: Elimination,
    edge_pivots: bool,
    control: &CheckControl,
) -> Result<Vec<Var>, ComposeError> {
    if !accepted.matches(&compiled.payload) || compiled.payload != compiled.sealed_payload {
        return Err(ComposeError::PayloadChanged);
    }
    if compiled.manifest != compiled.sealed_manifest {
        return Err(ComposeError::ManifestChanged);
    }
    #[allow(clippy::disallowed_methods, reason = "R B104")]
    let insertion_started = Instant::now();
    let compare_before = compiled.metrics.borrow().compare_ns;
    check_operation_records(compiled, accepted, control)?;
    let frozen = terminal_frozen(compiled, elimination, edge_pivots, control)?;
    let compare_elapsed = compiled.metrics.borrow().compare_ns - compare_before;
    compiled.metrics.borrow_mut().compile_ns += insertion_started
        .elapsed()
        .as_nanos()
        .saturating_sub(compare_elapsed);
    Ok(frozen)
}

#[allow(clippy::disallowed_methods, reason = "R B105")]
fn decide_certified(
    compiled: &CompiledBv,
    accepted: &AcceptedBitBlast<u32>,
    elimination: Elimination,
    edge_pivots: bool,
    control: &CheckControl,
) -> Result<(CertifiedBvOutcome, Option<BveRemains>), ComposeError> {
    use crate::engine::encode::bv_terminal::{self, CertifiedOutcome as Outcome, Reason};
    let frozen = prepare_terminal(compiled, accepted, elimination, edge_pivots, control)?;
    let result = bv_terminal::solve_certified(
        accepted,
        &compiled.payload,
        &frozen,
        elimination,
        control,
        #[cfg(test)]
        census::phase,
    );
    {
        let mut metrics = compiled.metrics.borrow_mut();
        metrics.certificate_ns += result.check_ns;
        metrics.search_ns += result.search_ns;
    }
    #[cfg(test)]
    census::update(|counters| {
        counters.decisions = result.decisions;
        counters.conflicts = result.conflicts;
        counters.bve_variables = result.bve_variables;
        counters.bve_prefix_checked = result.bve_prefix_checked;
        counters.bve_fallback = result.bve_fallback;
        let wire_index: FxHashMap<_, _> = compiled
            .payload
            .identities
            .iter()
            .enumerate()
            .map(|(wire, &identity)| (identity, u32::try_from(wire).unwrap()))
            .collect();
        let variable = |edge: AigLit| match indexed_wire_ref(edge, &compiled.payload, &wire_index) {
            Ok(BitRoot::Wire(lit)) => Some(Var(compiled.payload.var_of[lit.wire as usize])),
            _ => None,
        };
        let edges: crate::engine::hash::FxHashSet<Var> = compiled
            .manifest
            .nodes
            .iter()
            .flat_map(|node| node.edges.iter().copied())
            .filter_map(variable)
            .collect();
        let roots: crate::engine::hash::FxHashSet<Var> = compiled
            .manifest
            .roots
            .iter()
            .map(|root| root.2)
            .chain(compiled.manifest.atoms.iter().map(|atom| atom.1))
            .filter_map(variable)
            .collect();
        if let Some((plan, _, _)) = &result.remains {
            for step in &plan.steps {
                counters.bve_edge_pivots += usize::from(edges.contains(&step.pivot));
                counters.bve_root_pivots += usize::from(roots.contains(&step.pivot));
            }
        }
    });
    let outcome = match result.outcome {
        Outcome::Sat(model) => CertifiedBvOutcome::Satisfiable(decode_controlled(
            compiled,
            &compiled.manifest,
            &model,
            control,
        )?),
        Outcome::Unsat(terminal) => CertifiedBvOutcome::Unsatisfiable(Box::new(AcceptedBvUnsat {
            terminal,
            problem: compiled.problem.clone(),
            preprocessing: None,
        })),
        Outcome::Unknown(Reason::Stopped(reason)) => CertifiedBvOutcome::Unknown(reason),
        Outcome::Unknown(reason) => CertifiedBvOutcome::CertificateUnknown(reason),
    };
    Ok((outcome, result.remains))
}

#[cfg(test)]
fn decide_owned(
    compiled: &CompiledBv,
    solver: &mut Solver<NoTheory>,
    control: &CheckControl,
) -> Result<BvOutcome, ComposeError> {
    decide_search(compiled, solver, control, |model| {
        decode_controlled(compiled, &compiled.manifest, model, control)
    })
}

#[cfg(any(test, not(feature = "certify")))]
#[allow(clippy::disallowed_methods, reason = "R B107")]
fn decide_search(
    compiled: &CompiledBv,
    solver: &mut Solver<NoTheory>,
    control: &CheckControl,
    decode: impl FnOnce(&[LBool]) -> Result<Candidate, ComposeError>,
) -> Result<BvOutcome, ComposeError> {
    #[cfg(test)]
    census::phase("search");
    #[allow(clippy::disallowed_methods, reason = "R B106")]
    let started = Instant::now();
    let result = solver.solve(&[], &mut || control.poll().is_err());
    compiled.metrics.borrow_mut().search_ns += started.elapsed().as_nanos();
    #[cfg(test)]
    census::update(|counters| {
        counters.decisions = solver.stats().decisions;
        counters.conflicts = solver.stats().conflicts;
    });
    if let Err(reason) = control.poll() {
        return Ok(BvOutcome::Unknown(reason));
    }
    match result {
        #[cfg(not(feature = "certify"))]
        SolveResult::Unsat => Ok(BvOutcome::Unsatisfiable),
        #[cfg(feature = "certify")]
        SolveResult::Unsat => Ok(BvOutcome::CertificateUnknown(
            crate::engine::encode::bv_terminal::Reason::Certificate(
                crate::certify::TransientCertificateFailure::MISSING_PAYLOAD,
            ),
        )),
        SolveResult::Unknown => Err(ComposeError::IncompleteSolver),
        SolveResult::Sat => {
            #[cfg(test)]
            census::phase("model");
            let model: Vec<_> = (0..solver.num_vars())
                .map(|var| solver.model_value(Var(var).pos()))
                .collect();
            Ok(BvOutcome::Satisfiable(decode(&model)?))
        }
    }
}

#[cfg(not(feature = "certify"))]
fn decide_native(compiled: &CompiledBv, control: &CheckControl) -> Result<BvOutcome, ComposeError> {
    match decide_native_inner(compiled, control) {
        Err(ComposeError::Stopped(reason)) => Ok(BvOutcome::Unknown(reason)),
        result => result,
    }
}

#[cfg(not(feature = "certify"))]
#[allow(clippy::disallowed_methods, reason = "R B109")]
fn decide_native_inner(
    compiled: &CompiledBv,
    control: &CheckControl,
) -> Result<BvOutcome, ComposeError> {
    #[cfg(test)]
    census::phase("first_check");
    #[allow(clippy::disallowed_methods, reason = "R B108")]
    let started = Instant::now();
    let mut solver = Solver::new(NoTheory);
    for _ in 0..compiled.encoding.num_vars() {
        control.poll().map_err(ComposeError::Stopped)?;
        solver.new_var();
    }
    for edge in compiled.manifest.nodes.iter().flat_map(|node| &node.edges) {
        control.poll().map_err(ComposeError::Stopped)?;
        if !edge.is_constant() {
            let literal = compiled
                .encoding
                .lit_of(*edge)
                .ok_or(ComposeError::MissingVariable(edge.node()))?;
            solver.freeze_var(literal.var());
        }
    }
    for clause in compiled.encoding.clauses() {
        control.poll().map_err(ComposeError::Stopped)?;
        solver.add_clause(clause);
    }
    compiled.metrics.borrow_mut().compile_ns += started.elapsed().as_nanos();
    decide_search(compiled, &mut solver, control, |model| {
        decode_mapped(compiled, &compiled.manifest, model, control, |edge| {
            compiled
                .encoding
                .lit_of(edge)
                .ok_or(ComposeError::MissingVariable(edge.node()))
        })
    })
}

pub(crate) fn decide_bv(
    problem: &BvProblem,
    budget: &AigBudget,
    control: &CheckControl,
) -> Result<BvOutcome, ComposeError> {
    let compiled = match compile_bv(problem, budget, control) {
        Ok(compiled) => compiled,
        Err(ComposeError::Stopped(reason)) => return Ok(BvOutcome::Unknown(reason)),
        Err(error) => return Err(error),
    };
    #[cfg(feature = "certify")]
    {
        check_compiled_for_input(problem, &compiled, control)
    }
    #[cfg(not(feature = "certify"))]
    {
        decide_native(&compiled, control)
    }
}

fn decode(
    compiled: &CompiledBv,
    manifest: &Manifest,
    model: &[LBool],
) -> Result<Candidate, ComposeError> {
    decode_controlled(
        compiled,
        manifest,
        model,
        &CheckControl::new(&crate::query::CheckLimits::default()),
    )
}

fn decode_controlled(
    compiled: &CompiledBv,
    manifest: &Manifest,
    model: &[LBool],
    control: &CheckControl,
) -> Result<Candidate, ComposeError> {
    let wire_index: FxHashMap<_, _> = compiled
        .payload
        .identities
        .iter()
        .enumerate()
        .map(|(wire, &identity)| (identity, u32::try_from(wire).unwrap()))
        .collect();
    decode_mapped(
        compiled,
        manifest,
        model,
        control,
        |edge| match indexed_wire_ref(edge, &compiled.payload, &wire_index)? {
            BitRoot::Wire(lit) => {
                Ok(Var(compiled.payload.var_of[lit.wire as usize]).lit(lit.negated))
            }
            _ => Err(ComposeError::MissingVariable(edge.node())),
        },
    )
}

#[allow(clippy::disallowed_methods, reason = "R B111")]
fn decode_mapped(
    compiled: &CompiledBv,
    manifest: &Manifest,
    model: &[LBool],
    control: &CheckControl,
    mut literal: impl FnMut(AigLit) -> Result<crate::engine::Lit, ComposeError>,
) -> Result<Candidate, ComposeError> {
    #[allow(clippy::disallowed_methods, reason = "R B110")]
    let started = Instant::now();
    let projection_index = resources::projection_index(&manifest.nodes, control)?;
    resources::check_projection_widths(
        &compiled.problem,
        ProjectionView::new(&manifest.nodes, &projection_index),
        control,
    )?;
    if *manifest != compiled.sealed_manifest {
        return Err(ComposeError::ManifestChanged);
    }
    let mut nodes = Vec::new();
    for node in &manifest.nodes {
        control.poll().map_err(ComposeError::Stopped)?;
        let mut bits = Vec::new();
        for &edge in &node.edges {
            control.poll().map_err(ComposeError::Stopped)?;
            let bit = match edge {
                AigLit::TRUE => true,
                AigLit::FALSE => false,
                edge => {
                    let lit = literal(edge)?;
                    let var = lit.var().0;
                    let value = *model
                        .get(var as usize)
                        .ok_or(ComposeError::MissingVariable(var))?;
                    match value {
                        LBool::True => !lit.is_negated(),
                        LBool::False => lit.is_negated(),
                        LBool::Undef => return Err(ComposeError::UndefinedBit(var)),
                    }
                }
            };
            bits.push(bit);
        }
        nodes.push(DecodedNode {
            source: node.source,
            width: node.width,
            bits,
        });
    }
    let candidate = Candidate { nodes };
    compiled.metrics.borrow_mut().model_ns += started.elapsed().as_nanos();
    wide::timed_validate(compiled, &candidate, control)?;
    Ok(candidate)
}

fn validate_candidate(problem: &BvProblem, candidate: &Candidate) -> Result<(), ComposeError> {
    let control = CheckControl::new(&crate::query::CheckLimits::default());
    wide::validate_candidate_controlled(problem, candidate, &control, usize::MAX)
}

fn operand_ref(lit: AigLit, index_of_node: &[Option<usize>]) -> WireLit {
    let Some(index) = index_of_node[lit.node() as usize] else {
        panic!("operand outside the lowered cone");
    };
    WireLit {
        wire: index as u32,
        negated: lit.negated(),
    }
}

#[cfg(test)]
pub(crate) fn bridge(aig: &Aig, lowered: &LoweredAig) -> BitBlast<u32> {
    bridge_with(
        aig,
        lowered,
        &CheckControl::new(&crate::query::CheckLimits::default()),
    )
    .expect("bridge storage available")
}

pub(crate) fn bridge_with(
    aig: &Aig,
    lowered: &LoweredAig,
    control: &CheckControl,
) -> Result<BitBlast<u32>, ComposeError> {
    let mut work = Work::new(control, usize::MAX)
        .map_err(|error| ComposeError::Stopped(error.stop(control)))?;
    let result = (|| -> Result<BitBlast<u32>, WorkError> {
        let node_count = aig.node_count() as usize;
        let wire_count = lowered.num_vars() as usize;
        let mut index_of_node: Vec<Option<usize>> = work.filled(node_count, None)?;
        let mut wires = work.vector(wire_count)?;
        let mut identities = work.vector(wire_count)?;
        let mut var_of = work.vector(wire_count)?;
        for node in 1..node_count {
            work.step()?;
            let Some(lit) = lowered.lit_of(AigLit::of(node as u32, false)) else {
                continue;
            };
            let wire = match aig.node_kind(node as u32) {
                NodeKind::False => panic!("node zero is not lowered"),
                NodeKind::Input => BitWire::Input,
                NodeKind::And(left, right) => BitWire::And(
                    operand_ref(left, &index_of_node),
                    operand_ref(right, &index_of_node),
                ),
            };
            index_of_node[node] = Some(wires.len());
            wires.push(wire);
            identities.push(node as u32);
            var_of.push(lit.var().0);
        }
        let mut index_of_var: Vec<Option<usize>> = work.filled(wire_count, None)?;
        for (index, &var) in var_of.iter().enumerate() {
            work.step()?;
            index_of_var[var as usize] = Some(index);
        }
        let mut roots = work.vector(lowered.roots().len())?;
        for root in lowered.roots() {
            work.step()?;
            roots.push(match root {
                RootValue::True => BitRoot::True,
                RootValue::False => BitRoot::False,
                RootValue::Lit(lit) => BitRoot::Wire(WireLit {
                    wire: index_of_var[lit.var().0 as usize].expect("root inside the cone") as u32,
                    negated: lit.is_negated(),
                }),
            });
        }
        let mut clauses = crate::certify::bitblast::Clauses::with_capacity(
            lowered.clauses().len(),
            lowered.clauses().literal_count(),
            &work,
        )?;
        let writer = clauses.writer(&mut work)?;
        for clause in lowered.clauses() {
            writer.append_mapped(clause, |&literal| SatLiteral::from(literal), &mut work)?;
        }
        work.poll()?;
        Ok(BitBlast {
            wires,
            identities,
            var_of,
            roots,
            clauses,
            num_vars: lowered.num_vars(),
        })
    })();
    result.map_err(|error| ComposeError::Stopped(error.stop(control)))
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod shared_payload_tests;

#[cfg(test)]
mod formulas;

mod binding;

#[cfg(test)]
mod binding_review_tests;

#[cfg(test)]
mod recompute_tests;

pub(crate) fn decide_bv_with_limits(
    problem: &BvProblem,
    budget: &AigBudget,
    limits: &ComposeLimits,
    control: &CheckControl,
) -> Result<(BvOutcome, Metrics), ComposeError> {
    let compiled = match compile_bv_with_limits(problem, budget, limits, control) {
        Ok(compiled) => compiled,
        Err(ComposeError::Stopped(reason)) => {
            return Ok((BvOutcome::Unknown(reason), Metrics::default()));
        }
        Err(error) => return Err(error),
    };
    #[cfg(feature = "certify")]
    let result = check_compiled_for_input(problem, &compiled, control)?;
    #[cfg(not(feature = "certify"))]
    let result = decide_native(&compiled, control)?;
    let metrics = *compiled.metrics.borrow();
    Ok((result, metrics))
}

#[cfg(test)]
#[path = "bv_compose/wide_tests.rs"]
mod wide_tests;

#[cfg(test)]
#[path = "bv_compose/admission_plants.rs"]
mod admission_plants;

#[cfg(test)]
mod resource_tests;

#[cfg(test)]
pub(crate) mod census;

#[cfg(test)]
use crate::certify::bitblast_compare::check_bv_op_circuit_controlled;

#[cfg(test)]
#[path = "bv_compose/batch_tests.rs"]
mod batch_tests;

#[cfg(all(test, feature = "certify"))]
mod terminal_tests;

pub(crate) fn decide_bv_checked_with_limits(
    problem: &BvProblem,
    budget: &AigBudget,
    limits: &ComposeLimits,
    control: &CheckControl,
) -> Result<(BvOutcome, Metrics), ComposeError> {
    decide_bv_checked_with_remains(problem, budget, limits, control)
        .map(|(outcome, metrics, _)| (outcome, metrics))
}

/// [`decide_bv_checked_with_limits`], also returning the decided check's remains for the caller
/// to free after the answer.
pub(crate) fn decide_bv_checked_with_remains(
    problem: &BvProblem,
    budget: &AigBudget,
    limits: &ComposeLimits,
    control: &CheckControl,
) -> Result<(BvOutcome, Metrics, Option<BveRemains>), ComposeError> {
    decide_bv_certified_with_remains(problem, budget, limits, control)
        .map(|(outcome, metrics, remains)| (outcome.into(), metrics, remains))
}

/// [`decide_bv_checked_with_limits`] returning the accepted receipt with an UNSAT.
pub(crate) fn decide_bv_certified_with_limits(
    problem: &BvProblem,
    budget: &AigBudget,
    limits: &ComposeLimits,
    control: &CheckControl,
) -> Result<(CertifiedBvOutcome, Metrics), ComposeError> {
    decide_bv_certified_with_remains(problem, budget, limits, control)
        .map(|(outcome, metrics, _)| (outcome, metrics))
}

/// [`decide_bv_checked_with_remains`] returning the accepted receipt with an UNSAT.
fn decide_bv_certified_with_remains(
    problem: &BvProblem,
    budget: &AigBudget,
    limits: &ComposeLimits,
    control: &CheckControl,
) -> Result<(CertifiedBvOutcome, Metrics, Option<BveRemains>), ComposeError> {
    let compiled = compile_bv_with_limits(problem, budget, limits, control)?;
    #[cfg(test)]
    let compiled = apply_public_fault(compiled);
    same_input(problem, &compiled.problem, control)?;
    let accepted = accept_compiled(&compiled, control)?;
    let (outcome, remains) = decide_certified(
        &compiled,
        &accepted,
        limits.elimination,
        limits.edge_pivots,
        control,
    )?;
    let metrics = *compiled.metrics.borrow();
    Ok((outcome, metrics, remains))
}

/// Proposes only values, retaining the checked circuit and operation bindings. The terminal
/// cannot supply a refutation; the caller must independently evaluate a returned candidate.
pub(crate) fn propose_model(
    problem: &BvProblem,
    budget: &AigBudget,
    limits: &ComposeLimits,
    control: &CheckControl,
) -> Result<Option<Candidate>, ComposeError> {
    let compiled = compile_bv_with_limits(problem, budget, limits, control)?;
    #[cfg(test)]
    let compiled = apply_public_fault(compiled);
    same_input(problem, &compiled.problem, control)?;
    let accepted = accept_compiled(&compiled, control)?;
    let frozen = prepare_terminal(
        &compiled,
        &accepted,
        limits.elimination,
        limits.edge_pivots,
        control,
    )?;
    let Some(model) = crate::engine::encode::bv_terminal::propose(
        &accepted,
        &compiled.payload,
        &frozen,
        limits.elimination,
        control,
    )
    .map_err(ComposeError::ModelProposal)?
    else {
        return Ok(None);
    };
    decode_controlled(&compiled, &compiled.manifest, &model, control).map(Some)
}

#[allow(clippy::disallowed_methods, reason = "R B113")]
fn accept_compiled(
    compiled: &CompiledBv,
    control: &CheckControl,
) -> Result<AcceptedBitBlast<u32>, ComposeError> {
    control.poll().map_err(ComposeError::Stopped)?;
    #[allow(clippy::disallowed_methods, reason = "R B112")]
    let started = Instant::now();
    let accepted =
        check_bit_blast_with(&compiled.payload, control).map_err(|error| match error {
            ProducerFailure::Invalid(error) => ComposeError::GateCheck(error),
            ProducerFailure::Stopped(reason) => ComposeError::Stopped(reason),
        })?;
    binding::check_binding(
        &compiled.problem,
        &compiled.manifest,
        &compiled.operations,
        &compiled.payload,
    )
    .map_err(|error| {
        if compiled.payload != compiled.sealed_payload {
            ComposeError::PayloadChanged
        } else if compiled.manifest != compiled.sealed_manifest {
            ComposeError::ManifestChanged
        } else if compiled.operations != compiled.sealed_operations {
            ComposeError::OperationBindingChanged
        } else {
            ComposeError::BindingRejected(error)
        }
    })?;
    compiled.metrics.borrow_mut().gate_check_ns += started.elapsed().as_nanos();
    Ok(accepted)
}

fn check_compiled_inner_checked(
    compiled: &CompiledBv,
    elimination: Elimination,
    control: &CheckControl,
) -> Result<(BvOutcome, Option<BveRemains>), ComposeError> {
    let accepted = accept_compiled(compiled, control)?;
    decide_checked_with_remains(compiled, &accepted, elimination, false, control)
}

#[cfg(test)]
thread_local! {
    static PUBLIC_FAULT: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

#[cfg(test)]
pub(crate) fn plant_public_template_fault() {
    PUBLIC_FAULT.set(true);
}

#[cfg(test)]
fn apply_public_fault(mut compiled: CompiledBv) -> CompiledBv {
    if PUBLIC_FAULT.replace(false) {
        compiled.manifest.template_version = compiled.manifest.template_version.wrapping_add(1);
    }
    compiled
}

#[cfg(feature = "certify")]
mod root_hint;
#[cfg(all(test, feature = "certify"))]
pub(crate) use root_hint::cone_refutes;
#[cfg(feature = "certify")]
pub(crate) use root_hint::{root_hint, HintLimits};

#[cfg(not(test))]
use self::check_operation_records_inner as check_operation_records;

#[cfg(test)]
fn check_operation_records(
    compiled: &CompiledBv,
    accepted: &AcceptedBitBlast<u32>,
    control: &CheckControl,
) -> Result<usize, ComposeError> {
    use crate::certify::bitblast_replay::{BatchRecorder, Route};
    if compiled.operations == compiled.sealed_operations {
        if let Some(mut recorder) = BatchRecorder::begin_from_env(accepted.payload(), control)
            .expect("open checker replay artifact")
        {
            for operation in &compiled.operations {
                control.poll().map_err(ComposeError::Stopped)?;
                let record = bv_record(operation, control)?;
                let route = if operation.check_width() <= BV_WIDTH_BOUND {
                    Route::Exhaustive
                } else {
                    Route::Structural
                };
                recorder
                    .write_record(&record, compiled.limits.compare_work, route, control)
                    .expect("write checker replay record");
            }
            recorder
                .finish(control)
                .expect("finish checker replay artifact");
        }
    }
    check_operation_records_inner(compiled, accepted, control)
}
