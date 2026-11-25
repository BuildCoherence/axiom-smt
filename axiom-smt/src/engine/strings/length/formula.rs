//! The length formula: the script's integer formulas over the string
//! lengths, and for each string variable the disjunction of its lasso
//! pairs, `len = c1 + c2 * k` with a fresh `k >= 0` per periodic pair.
//! Variables: the string lengths first, then the integer variables, then
//! one `k` per periodic pair.

use std::collections::BTreeMap;

use super::lasso::LassoPair;
use super::{Formula, IntRelation, IntTerm, LengthRefusal, Script};
use crate::check_control::{CheckControl, StopReason};
use crate::exact::ExactInteger;

/// `sum(coefficient * variable) relation constant`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct LinearAtom {
    pub(super) terms: Vec<(u32, ExactInteger)>,
    pub(super) relation: IntRelation,
    pub(super) constant: ExactInteger,
}

/// One node of the formula's Boolean structure; operands name earlier
/// nodes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum BoolNode {
    Atom(u32),
    Not(u32),
    And(u32, u32),
    Or(u32, u32),
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) struct LengthFormula {
    pub(super) variables: u32,
    pub(super) atoms: Vec<LinearAtom>,
    pub(super) nodes: Vec<BoolNode>,
    pub(super) assertions: Vec<usize>,
}

impl LengthFormula {
    pub(super) fn accepts(
        &self,
        values: &[ExactInteger],
        control: &CheckControl,
    ) -> Result<bool, StopReason> {
        control.poll()?;
        if values.len() != self.variables as usize {
            return Ok(false);
        }
        let mut atoms = Vec::with_capacity(self.atoms.len());
        for atom in &self.atoms {
            control.poll()?;
            let mut sum = ExactInteger::from(0);
            for (variable, coefficient) in &atom.terms {
                control.poll()?;
                let Some(value) = values.get(*variable as usize) else {
                    return Ok(false);
                };
                sum = sum.add(&coefficient.mul(value));
            }
            atoms.push(match atom.relation {
                IntRelation::Le => sum <= atom.constant,
                IntRelation::Lt => sum < atom.constant,
                IntRelation::Ge => sum >= atom.constant,
                IntRelation::Gt => sum > atom.constant,
                IntRelation::Eq => sum == atom.constant,
                IntRelation::Distinct => sum != atom.constant,
            });
        }
        let mut nodes: Vec<bool> = Vec::with_capacity(self.nodes.len());
        for node in &self.nodes {
            control.poll()?;
            let value = match *node {
                BoolNode::Atom(atom) => atoms.get(atom as usize).copied(),
                BoolNode::Not(child) => nodes.get(child as usize).map(|value| !value),
                BoolNode::And(a, b) => nodes
                    .get(a as usize)
                    .zip(nodes.get(b as usize))
                    .map(|(a, b)| *a && *b),
                BoolNode::Or(a, b) => nodes
                    .get(a as usize)
                    .zip(nodes.get(b as usize))
                    .map(|(a, b)| *a || *b),
            };
            let Some(value) = value else {
                return Ok(false);
            };
            nodes.push(value);
        }
        for &root in &self.assertions {
            control.poll()?;
            if nodes.get(root) != Some(&true) {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

/// A node, or a truth value the structure folded to.
#[derive(Clone, Copy)]
enum Built {
    Node(u32),
    Const(bool),
}

/// A linear term: coefficients per variable and a constant.
#[derive(Clone)]
struct Linear {
    terms: BTreeMap<u32, ExactInteger>,
    constant: ExactInteger,
}

impl Linear {
    fn scaled(mut self, factor: &ExactInteger) -> Self {
        for value in self.terms.values_mut() {
            *value = value.mul(factor);
        }
        self.constant = self.constant.mul(factor);
        self
    }

    fn plus(mut self, other: Linear) -> Self {
        for (var, value) in other.terms {
            let sum = match self.terms.get(&var) {
                Some(old) => old.add(&value),
                None => value,
            };
            self.terms.insert(var, sum);
        }
        self.constant = self.constant.add(&other.constant);
        self
    }

    fn is_constant(&self) -> bool {
        self.terms.values().all(|c| *c == ExactInteger::from(0))
    }
}

struct Lowering {
    first_int: u32,
    formula: LengthFormula,
}

impl Lowering {
    fn node(&mut self, node: BoolNode) -> Built {
        self.formula.nodes.push(node);
        Built::Node(self.formula.nodes.len() as u32 - 1)
    }

    fn atom(&mut self, atom: LinearAtom) -> Built {
        self.formula.atoms.push(atom);
        let index = self.formula.atoms.len() as u32 - 1;
        self.node(BoolNode::Atom(index))
    }

    fn linear(&self, term: &IntTerm) -> Result<Linear, LengthRefusal> {
        Ok(match term {
            IntTerm::Const(c) => constant(c.clone()),
            IntTerm::Len(x) => variable(*x),
            IntTerm::Var(i) => variable(self.first_int + *i),
            IntTerm::Add(parts) => {
                let mut sum = constant(ExactInteger::from(0));
                for part in parts {
                    sum = sum.plus(self.linear(part)?);
                }
                sum
            }
            IntTerm::Sub(parts) => {
                let Some((first, rest)) = parts.split_first() else {
                    return Ok(constant(ExactInteger::from(0)));
                };
                let mut out = self.linear(first)?;
                for part in rest {
                    out = out.plus(self.linear(part)?.scaled(&ExactInteger::from(-1)));
                }
                out
            }
            IntTerm::Neg(inner) => self.linear(inner)?.scaled(&ExactInteger::from(-1)),
            IntTerm::Mul(parts) => {
                let mut out = constant(ExactInteger::from(1));
                for part in parts {
                    let factor = self.linear(part)?;
                    out = if factor.is_constant() {
                        out.scaled(&factor.constant)
                    } else if out.is_constant() {
                        factor.scaled(&out.constant)
                    } else {
                        return Err(LengthRefusal::NonlinearTerm);
                    };
                }
                out
            }
        })
    }

    fn compare(
        &mut self,
        left: &IntTerm,
        relation: IntRelation,
        right: &IntTerm,
    ) -> Result<Built, LengthRefusal> {
        let difference = self
            .linear(left)?
            .plus(self.linear(right)?.scaled(&ExactInteger::from(-1)));
        let constant = difference.constant.neg();
        let terms: Vec<(u32, ExactInteger)> = difference
            .terms
            .into_iter()
            .filter(|(_, c)| *c != ExactInteger::from(0))
            .collect();
        if terms.is_empty() {
            let zero = ExactInteger::from(0);
            return Ok(Built::Const(match relation {
                IntRelation::Le => zero <= constant,
                IntRelation::Lt => zero < constant,
                IntRelation::Ge => zero >= constant,
                IntRelation::Gt => zero > constant,
                IntRelation::Eq => zero == constant,
                IntRelation::Distinct => zero != constant,
            }));
        }
        Ok(self.atom(LinearAtom {
            terms,
            relation,
            constant,
        }))
    }

    fn not(&mut self, inner: Built) -> Built {
        match inner {
            Built::Const(b) => Built::Const(!b),
            Built::Node(n) => self.node(BoolNode::Not(n)),
        }
    }

    /// The conjunction (`and_`) or disjunction of the parts, folding
    /// truth values.
    fn join(&mut self, parts: Vec<Built>, and_: bool) -> Built {
        let mut acc: Option<u32> = None;
        for part in parts {
            match part {
                Built::Const(b) if b == and_ => {}
                Built::Const(_) => return Built::Const(!and_),
                Built::Node(n) => {
                    acc = Some(match acc {
                        None => n,
                        Some(a) => match self.node(if and_ {
                            BoolNode::And(a, n)
                        } else {
                            BoolNode::Or(a, n)
                        }) {
                            Built::Node(m) => m,
                            Built::Const(_) => unreachable!("a pushed node"),
                        },
                    });
                }
            }
        }
        acc.map_or(Built::Const(and_), Built::Node)
    }

    fn formula(&mut self, f: &Formula) -> Result<Built, LengthRefusal> {
        Ok(match f {
            Formula::Bool(b) => Built::Const(*b),
            Formula::Compare(left, relation, right) => self.compare(left, *relation, right)?,
            Formula::Not(inner) => {
                let built = self.formula(inner)?;
                self.not(built)
            }
            Formula::And(parts) | Formula::Or(parts) => {
                let built = parts
                    .iter()
                    .map(|p| self.formula(p))
                    .collect::<Result<Vec<_>, _>>()?;
                self.join(built, matches!(f, Formula::And(_)))
            }
            Formula::InRe { .. } | Formula::InConcat { .. } | Formula::WordIs { .. } => {
                return Err(LengthRefusal::MembershipUnderConnective)
            }
        })
    }

    fn assert(&mut self, built: Built) -> bool {
        match built {
            Built::Const(b) => b,
            Built::Node(n) => {
                self.formula.assertions.push(n as usize);
                true
            }
        }
    }
}

fn constant(value: ExactInteger) -> Linear {
    Linear {
        terms: BTreeMap::new(),
        constant: value,
    }
}

fn variable(var: u32) -> Linear {
    Linear {
        terms: BTreeMap::from([(var, ExactInteger::from(1))]),
        constant: ExactInteger::from(0),
    }
}

/// The length formula of the script's integer formulas and each string
/// variable's lasso pairs; `Ok(None)` when an assertion folds to false.
pub(super) fn length_formula(
    script: &Script,
    integer: &[&Formula],
    pairs: &[Vec<LassoPair>],
) -> Result<Option<LengthFormula>, LengthRefusal> {
    let first_int = script.string_vars;
    let mut next = first_int + script.int_vars;
    let mut lowering = Lowering {
        first_int,
        formula: LengthFormula::default(),
    };
    for (var, var_pairs) in pairs.iter().enumerate() {
        // Every pair's offset and `k` are nonnegative, so the chosen
        // pair bounds the length below by zero.
        let len = var as u32;
        let mut choices = Vec::new();
        for pair in var_pairs {
            let mut terms = vec![(len, ExactInteger::from(1))];
            if pair.period > 0 {
                let k = next;
                next += 1;
                terms.push((k, ExactInteger::from(-i64::from(pair.period))));
                let k_nonnegative = lowering.atom(LinearAtom {
                    terms: vec![(k, ExactInteger::from(1))],
                    relation: IntRelation::Ge,
                    constant: ExactInteger::from(0),
                });
                lowering.assert(k_nonnegative);
            }
            choices.push(lowering.atom(LinearAtom {
                terms,
                relation: IntRelation::Eq,
                constant: ExactInteger::from(i64::from(pair.offset)),
            }));
        }
        let choice = lowering.join(choices, false);
        if !lowering.assert(choice) {
            return Ok(None);
        }
    }
    for f in integer {
        let built = lowering.formula(f)?;
        if !lowering.assert(built) {
            return Ok(None);
        }
    }
    lowering.formula.variables = next;
    Ok(Some(lowering.formula))
}

#[cfg(test)]
#[path = "formula_model_tests.rs"]
mod model_tests;
