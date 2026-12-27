use std::collections::BTreeMap;

use crate::check_control::{CheckControl, StopReason};

use crate::engine::lra::atoms::{Expression, Relation};
use crate::exact::{ExactInteger, ExactRational};

mod arithmetic;
pub(super) mod backend;
#[cfg(test)]
mod binding_tests;
#[cfg(test)]
mod event_tests;
#[cfg(test)]
mod evidence;
mod finite_ite;
mod model_seed;
#[cfg(test)]
mod model_tests;
pub(super) mod original;
mod overload;
mod pipe;
#[cfg(test)]
mod printer;
mod refinement;
#[cfg(test)]
mod refinement_reference;
#[cfg(test)]
mod refinement_shared_tests;
#[cfg(test)]
mod refinement_tests;
mod reuse;
mod rewrite_search;
#[cfg(test)]
mod tests;

pub(super) use pipe::{
    propose_relaxation, run_nonlinear_refinement, run_relaxation, run_relaxation_with_preparation,
    RelaxationBinding,
};
pub(crate) use pipe::{
    run, run_for_core, run_incremental, run_quantified_candidate, run_refinement,
    run_refinement_full, run_refinement_incremental, run_script, Limits, Outcome,
};
#[cfg(test)]
use printer::equivalence_script;
pub(crate) use reuse::IncrementalPreparation;
pub(crate) use rewrite_search::RewriteSession;

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Refusal {
    QuantifiedArithmetic,
    UninterpretedFunction {
        symbol: usize,
        name: String,
        arguments: Vec<super::model::RealSyntaxSort>,
        result: super::model::RealSyntaxSort,
    },
    DeclaredSort {
        sort: usize,
    },
    DefinedFunctionAtDeclaredSort {
        definition: usize,
    },
    /// The backend problem is not bound to the assertions as read.
    Unbound(String),
    /// The parsed relaxation is not bound to the originals it relaxes.
    RelaxationBinding {
        reason: String,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Failure {
    Refused(Refusal),
    Stopped(StopReason),
    Incomplete { stage: &'static str, bound: usize },
    Defect(String),
}

pub(super) struct Meter<'a> {
    pub(super) control: &'a CheckControl,
    pub(super) used: usize,
    pub(super) bound: usize,
    pub(super) bits: usize,
}

impl Meter<'_> {
    #[inline]
    pub(super) fn take(&mut self, count: usize) -> Result<(), Failure> {
        self.control.poll().map_err(Failure::Stopped)?;
        self.used = self.used.checked_add(count).ok_or(Failure::Incomplete {
            stage: "work",
            bound: self.bound,
        })?;
        if self.used > self.bound {
            return Err(Failure::Incomplete {
                stage: "work",
                bound: self.bound,
            });
        }
        Ok(())
    }

    pub(super) fn value(&self, value: &ExactRational) -> Result<(), Failure> {
        if usize::try_from(value.numerator().to_rug().significant_bits()).unwrap() > self.bits {
            return Err(Failure::Incomplete {
                stage: "value-bits",
                bound: self.bits,
            });
        }
        Ok(())
    }
}

fn q(value: i64) -> ExactRational {
    ExactRational::from_integer(ExactInteger::from(value))
}

fn constant(value: ExactRational) -> Expression {
    Expression {
        terms: Vec::new(),
        constant: value,
    }
}

/// What one integer variable of the lowered input stands for, for the binding to check.
#[derive(Clone, Debug)]
pub(super) enum Claim {
    /// The declared constant with this original symbol.
    Symbol(u32),
    /// `div` of the expression by the nonzero integer.
    Quotient(Expression, ExactRational),
    /// `mod` of the expression by the nonzero integer.
    Remainder(Expression, ExactRational),
    /// The `ite` of the Boolean input node and the two expressions.
    Ite(usize, Expression, Expression),
}

/// An n-ary conjunction or disjunction the lowering folded into binary nodes, for the binding to rebuild.
#[derive(Clone, Debug)]
pub(super) struct Chain {
    /// A conjunction, or else a disjunction.
    pub(super) conjunction: bool,
    /// The fold's last node.
    pub(super) head: usize,
    /// The folded operands, in folding order: `head` is ((m0 op m1) op m2) ...
    pub(super) members: Vec<usize>,
}

#[derive(Clone)]
pub(super) enum Value {
    Integer(Expression),
    Boolean(usize),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in crate::elaboration::real_syntax) enum RowSource {
    Root(usize),
    Definition,
    Lemma { record: usize, clause: usize },
}

pub(super) struct Lowered {
    pub(super) input: Input,
    /// One claim per integer variable, by variable.
    pub(super) claims: Vec<Claim>,
    /// Every conjunction and disjunction of two or more operands that the lowering folded.
    pub(super) chains: Vec<Chain>,
    pub(super) values: Vec<Value>,
    pub(super) integer_symbols: BTreeMap<u32, u32>,
    pub(super) boolean_symbols: BTreeMap<u32, u32>,
    pub(super) original_roots: Vec<usize>,
    pub(super) sources: Vec<RowSource>,
}

impl Lowered {
    fn append_operation(
        &mut self,
        node: &crate::certify::real_eval::RealNode,
        meter: &mut Meter<'_>,
    ) -> Result<(), Failure> {
        meter.take(1)?;
        let value = self.operation(node, meter)?;
        if let Value::Integer(expression) = &value {
            meter.value(&expression.constant)?;
            for (_, coefficient) in &expression.terms {
                meter.take(1)?;
                meter.value(coefficient)?;
            }
        }
        self.values.push(value);
        Ok(())
    }

    pub(super) fn new() -> Self {
        Self {
            input: Input {
                integer_variables: 0,
                boolean_variables: 0,
                atoms: Vec::new(),
                nodes: Vec::new(),
                assertions: Vec::new(),
            },
            claims: Vec::new(),
            chains: Vec::new(),
            values: Vec::new(),
            integer_symbols: BTreeMap::new(),
            boolean_symbols: BTreeMap::new(),
            original_roots: Vec::new(),
            sources: Vec::new(),
        }
    }

    pub(super) fn boolean(
        &mut self,
        node: Boolean,
        meter: &mut Meter<'_>,
    ) -> Result<usize, Failure> {
        meter.take(1)?;
        let id = self.input.nodes.len();
        self.input.nodes.push(node);
        Ok(id)
    }

    pub(super) fn atom(
        &mut self,
        left: Expression,
        relation: Relation,
        right: Expression,
        meter: &mut Meter<'_>,
    ) -> Result<usize, Failure> {
        meter.take(1)?;
        let id = self.input.atoms.len();
        self.input.atoms.push((left, relation, right));
        self.boolean(Boolean::Atom(id), meter)
    }

    pub(super) fn fresh(
        &mut self,
        claim: Claim,
        meter: &mut Meter<'_>,
    ) -> Result<Expression, Failure> {
        meter.take(1)?;
        let id = self.input.integer_variables;
        self.input.integer_variables = id
            .checked_add(1)
            .ok_or_else(|| Failure::Defect("integer variable capacity".into()))?;
        self.claims.push(claim);
        Ok(Expression {
            terms: vec![(id, q(1))],
            constant: q(0),
        })
    }

    pub(super) fn int(&self, id: u32) -> Result<Expression, Failure> {
        match self.values.get(usize::try_from(id).unwrap()) {
            Some(Value::Integer(value)) => Ok(value.clone()),
            _ => Err(Failure::Defect("expected Integer operand".into())),
        }
    }

    pub(super) fn bool(&self, id: u32) -> Result<usize, Failure> {
        match self.values.get(usize::try_from(id).unwrap()) {
            Some(Value::Boolean(value)) => Ok(*value),
            _ => Err(Failure::Defect("expected Boolean operand".into())),
        }
    }

    pub(super) fn assert(&mut self, node: usize, meter: &mut Meter<'_>) -> Result<(), Failure> {
        meter.take(1)?;
        self.input.assertions.push(node);
        self.sources.push(RowSource::Definition);
        Ok(())
    }
}

fn lower(originals: &original::Originals, meter: &mut Meter<'_>) -> Result<Lowered, Failure> {
    lower_bundle(originals, &[], meter)
}

fn lower_bundle(
    originals: &original::Originals,
    lemmas: &[Vec<u32>],
    meter: &mut Meter<'_>,
) -> Result<Lowered, Failure> {
    let mut result = Lowered::new();
    for node in &originals.nodes {
        result.append_operation(node, meter)?;
    }
    append_roots(&mut result, originals, lemmas, meter)?;
    Ok(result)
}

fn append_roots(
    result: &mut Lowered,
    originals: &original::Originals,
    lemmas: &[Vec<u32>],
    meter: &mut Meter<'_>,
) -> Result<(), Failure> {
    for (position, root) in originals.roots.iter().enumerate() {
        let root = result.bool(root.node)?;
        result.original_roots.push(root);
        result.assert(root, meter)?;
        *result.sources.last_mut().expect("asserted") = RowSource::Root(position);
    }
    for (record, clauses) in lemmas.iter().enumerate() {
        for (clause, &node) in clauses.iter().enumerate() {
            let root = result.bool(node)?;
            result.assert(root, meter)?;
            *result.sources.last_mut().expect("asserted") = RowSource::Lemma { record, clause };
        }
    }
    Ok(())
}

#[derive(Clone, Debug)]
pub(super) enum Boolean {
    Constant(bool),
    Variable(u32),
    Atom(usize),
    Not(usize),
    And(usize, usize),
    Or(usize, usize),
    Xor(usize, usize),
    Implies(usize, usize),
}

pub(super) struct Input {
    pub(super) integer_variables: u32,
    pub(super) boolean_variables: u32,
    pub(super) atoms: Vec<(Expression, Relation, Expression)>,
    pub(super) nodes: Vec<Boolean>,
    pub(super) assertions: Vec<usize>,
}

#[cfg(test)]
#[cfg(feature = "certify")]
mod integer_handoff_tests;
