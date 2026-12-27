use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use crate::check_control::{CheckControl, StopReason};
use crate::exact::ExactRational;

use super::lra_farkas::{LraFarkasRefusal, LraSide};
use super::real_eval::{RealNode, RealNodeKind, RealRational, RealRoot, RealRoots, RealSort};
use super::{AtomRef, Clause, Literal, SatClause, SatLiteral};

#[path = "real_arithmetic_boolean.rs"]
mod boolean;
#[path = "real_arithmetic_conflict.rs"]
mod conflict;
#[path = "real_arithmetic_definition.rs"]
mod definition;
#[path = "real_arithmetic_hall.rs"]
mod hall;
#[path = "real_arithmetic_recipe.rs"]
mod recipe;
#[path = "real_arithmetic_sums.rs"]
mod sums;

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(crate) enum RealRelation {
    LessEqual,
    Less,
    GreaterEqual,
    Greater,
    Equal,
    Distinct,
}

impl RealRelation {
    fn complement(self) -> Self {
        match self {
            Self::LessEqual => Self::Greater,
            Self::Less => Self::GreaterEqual,
            Self::GreaterEqual => Self::Less,
            Self::Greater => Self::LessEqual,
            Self::Equal => Self::Distinct,
            Self::Distinct => Self::Equal,
        }
    }

    fn flipped(self) -> Self {
        match self {
            Self::LessEqual => Self::GreaterEqual,
            Self::Less => Self::Greater,
            Self::GreaterEqual => Self::LessEqual,
            Self::Greater => Self::Less,
            Self::Equal | Self::Distinct => self,
        }
    }

    fn holds(self, left: &RealRational, right: &RealRational) -> bool {
        match self {
            Self::LessEqual => left <= right,
            Self::Less => left < right,
            Self::GreaterEqual => left >= right,
            Self::Greater => left > right,
            Self::Equal => left == right,
            Self::Distinct => left != right,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(crate) enum RealSource {
    Original(u32),
    /// An atom of a theory lemma the route re-derived and bound beside the
    /// original roots: reachable from a lemma root, with no original authority.
    Lemma(u32),
    Split {
        origin: u32,
        relation: RealRelation,
    },
    IntegerSynthetic(u32),
    /// One defining inequality of a real `ite` node read as an opaque column:
    /// the column against the branch the flag selects, `<=` or `>=`.
    Definition {
        ite: u32,
        branch: bool,
        relation: RealRelation,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct RealBound {
    pub(crate) tag: u32,
    pub(crate) source: RealSource,
    pub(crate) literal: SatLiteral,
    pub(crate) variable: Option<u32>,
    pub(crate) terms: Box<[(u32, ExactRational)]>,
    pub(crate) side: LraSide,
    pub(crate) value: ExactRational,
    pub(crate) strict: bool,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct RealBoundRecipe {
    pub(crate) source: RealSource,
    pub(crate) literal: SatLiteral,
    pub(crate) row: Option<u32>,
    pub(crate) bounds: Box<[RealBound]>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct RealRow {
    pub(crate) slack: u32,
    pub(crate) terms: Box<[(u32, ExactRational)]>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct RealPremise {
    pub(crate) tag: u32,
    pub(crate) multiplier: ExactRational,
}

/// An integer cut: the rounding of a nonnegative combination of checked non-strict bounds, and of cuts listed
/// before it in the same evidence, whose coefficients are integers over integer variables. Dividing the
/// combination `c.x <= d` by the gcd `g` of its coefficients gives `(c/g).x <= floor(d/g)`; the cut states that
/// bound, scaled by a positive factor.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct RealCut {
    /// The cut's tag in the final combination; no checked bound of the evidence carries it.
    pub(crate) tag: u32,
    pub(crate) terms: Box<[(u32, ExactRational)]>,
    pub(crate) side: LraSide,
    pub(crate) value: ExactRational,
    pub(crate) combination: Box<[RealPremise]>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum RealArithmeticEvidence {
    Conflict {
        clause: Clause,
        rows: Box<[RealRow]>,
        bounds: Box<[RealBound]>,
        premises: Box<[RealPremise]>,
    },
    /// A Farkas conflict whose premises may also name integer cuts derived from its checked bounds.
    CutConflict {
        clause: Clause,
        rows: Box<[RealRow]>,
        bounds: Box<[RealBound]>,
        cuts: Box<[RealCut]>,
        premises: Box<[RealPremise]>,
    },
    Split {
        clause: Clause,
        sources: Box<[RealSource]>,
        literals: Box<[SatLiteral]>,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum RealBooleanStep {
    Gate {
        node: u32,
        output: SatLiteral,
        arguments: Box<[SatLiteral]>,
        clauses: Box<[SatClause]>,
    },
    Assertion {
        position: usize,
        literal: SatLiteral,
        clause: SatClause,
    },
    Assumption {
        position: usize,
        literal: SatLiteral,
        clause: SatClause,
    },
    /// The unit clause of the lemma root at `position`: a theory lemma the
    /// route re-derived, never an original assertion.
    Lemma {
        position: usize,
        literal: SatLiteral,
        clause: SatClause,
    },
    /// The defining clause of one inequality of a real `ite` node:
    /// `(not c) or e` for the true branch, `c or e` for the false branch,
    /// where `c` is the condition's literal and `e` the inequality's.
    Definition {
        node: u32,
        branch: bool,
        relation: RealRelation,
        condition: SatLiteral,
        bound: SatLiteral,
        clause: SatClause,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum RealArithmeticRefusal {
    SourceTable,
    SourceOutOfTable(u32),
    SourceUnreachable(u32),
    UnsupportedSource(u32),
    VariableCensus,
    BindingConflict(u32),
    MissingBinding(u32),
    SourceBindingMismatch,
    BoundRecipeMismatch,
    RowMismatch,
    UnknownCheckedBound(u32),
    BoundChanged(u32),
    ClauseMismatch,
    ClauseMultiplicity,
    SplitMismatch,
    BooleanBinding,
    BooleanStepMismatch,
    RootMismatch,
    Farkas(LraFarkasRefusal),
    Stopped(StopReason),
    Incomplete,
    IntegerRounding,
    IntegerVariable,
    IntegerAtomMismatch,
    CutMismatch,
}

#[derive(Clone)]
struct Affine {
    terms: BTreeMap<u32, RealRational>,
    constant: RealRational,
}

fn zero() -> RealRational {
    RealRational::from_parts(rug::Integer::from(0), rug::Integer::from(1))
}

fn one() -> RealRational {
    RealRational::from_parts(rug::Integer::from(1), rug::Integer::from(1))
}

// The stored pair is always canonical, so the rational parts move straight
// across without a decimal round trip.
fn exact(value: &RealRational) -> ExactRational {
    ExactRational::from_rug(rug::Rational::from((
        value.numerator().clone(),
        value.denominator().clone(),
    )))
}

impl Affine {
    fn constant(value: RealRational) -> Self {
        Self {
            terms: BTreeMap::new(),
            constant: value,
        }
    }

    fn scaled(&self, factor: &RealRational) -> Self {
        Self {
            terms: self
                .terms
                .iter()
                .filter_map(|(&variable, coefficient)| {
                    let value = coefficient.mul(factor);
                    (!value.is_zero()).then_some((variable, value))
                })
                .collect(),
            constant: self.constant.mul(factor),
        }
    }

    // A variadic sum owns its accumulator. Reuse it for every argument so
    // that building a wide row never copies each preceding prefix.
    fn add(mut self, other: &Self) -> Self {
        use std::collections::btree_map::Entry;
        for (&variable, coefficient) in &other.terms {
            match self.terms.entry(variable) {
                Entry::Vacant(slot) => {
                    slot.insert(coefficient.clone());
                }
                Entry::Occupied(mut slot) => {
                    let next = slot.get().add(coefficient);
                    if next.is_zero() {
                        slot.remove();
                    } else {
                        slot.insert(next);
                    }
                }
            }
        }
        self.constant = self.constant.add(&other.constant);
        self
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct Canonical {
    terms: Box<[(u32, ExactRational)]>,
    value: ExactRational,
    relation: RealRelation,
}

impl Canonical {
    fn complement(&self) -> Self {
        Self {
            relation: self.relation.complement(),
            ..self.clone()
        }
    }
}

#[derive(Clone)]
pub(crate) struct RealArithmeticContext {
    nodes: Vec<RealNode>,
    roots: RealRoots,
    /// The lemma roots, apart from the original roots.
    lemmas: Box<[RealRoot]>,
    boolean_bindings: BTreeMap<u32, Vec<(u32, bool)>>,
    /// The closure of the original roots and sources: original authority.
    reachable: BTreeSet<u32>,
    /// The closure of the lemma roots: lemma authority only.
    lemma_reachable: BTreeSet<u32>,
    /// The closure of the lemma roots whose lemma step passed: the lemma atoms a conflict or a
    /// split may read.
    lemma_earned: BTreeSet<u32>,
    forms: Vec<Option<Affine>>,
    problem_variables: u32,
    bindings: BTreeMap<u32, Vec<(RealSource, SatLiteral, Canonical)>>,
    checked_bounds: BTreeMap<u32, RealBound>,
    integer_variables: BTreeSet<u32>,
    /// Each source's integer bindings in binding order, so a lookup reads
    /// only its own source's entries.
    integer_bindings: BTreeMap<RealSource, Vec<(SatLiteral, Canonical)>>,
    /// Integer binding entries read by lookups so far.
    integer_reads: std::cell::Cell<usize>,
    rows: BTreeMap<u32, Box<[(u32, ExactRational)]>>,
    control: Rc<CheckControl>,
    budget: usize,
}

impl RealArithmeticContext {
    pub(crate) fn new(
        nodes: Vec<RealNode>,
        roots: RealRoots,
        solver_symbols: Vec<u32>,
        control: Rc<CheckControl>,
        budget: usize,
    ) -> Result<Self, RealArithmeticRefusal> {
        Self::new_with_sources(nodes, roots, solver_symbols, Vec::new(), control, budget)
    }

    pub(crate) fn new_with_sources(
        nodes: Vec<RealNode>,
        roots: RealRoots,
        solver_symbols: Vec<u32>,
        sources: Vec<u32>,
        control: Rc<CheckControl>,
        budget: usize,
    ) -> Result<Self, RealArithmeticRefusal> {
        Self::new_with_lemmas(
            nodes,
            roots,
            Box::new([]),
            solver_symbols,
            sources,
            control,
            budget,
        )
    }

    /// `new_with_sources` with lemma roots: their closure admits gates,
    /// definitions and `Lemma` atoms, and never an `Original` source.
    pub(crate) fn new_with_lemmas(
        nodes: Vec<RealNode>,
        roots: RealRoots,
        lemmas: Box<[RealRoot]>,
        solver_symbols: Vec<u32>,
        sources: Vec<u32>,
        control: Rc<CheckControl>,
        budget: usize,
    ) -> Result<Self, RealArithmeticRefusal> {
        // The census doubles as the variable index: the census guarantees the
        // symbols are unique, so the symbol's rank is its variable number.
        let mut symbol_index: BTreeMap<u32, u32> = BTreeMap::new();
        for (index, &symbol) in solver_symbols.iter().enumerate() {
            control.poll().map_err(RealArithmeticRefusal::Stopped)?;
            symbol_index.insert(
                symbol,
                u32::try_from(index).map_err(|_| RealArithmeticRefusal::VariableCensus)?,
            );
        }
        if symbol_index.len() != solver_symbols.len() {
            return Err(RealArithmeticRefusal::VariableCensus);
        }
        let declared = u32::try_from(solver_symbols.len())
            .map_err(|_| RealArithmeticRefusal::VariableCensus)?;
        // Each real `ite` the forms cannot fold is read as one opaque column,
        // in node order past every declared symbol: one column per node.
        let mut columns = 0u32;
        let mut forms = Vec::<Option<Affine>>::with_capacity(nodes.len());
        for (index, node) in nodes.iter().enumerate() {
            control.poll().map_err(RealArithmeticRefusal::Stopped)?;
            if node
                .args
                .iter()
                .any(|&argument| usize::try_from(argument).map_or(true, |at| at >= index))
            {
                return Err(RealArithmeticRefusal::SourceTable);
            }
            let form = if node.sort != RealSort::Real {
                None
            } else if Self::definitional(node, &nodes[..index]) {
                let column = declared
                    .checked_add(columns)
                    .ok_or(RealArithmeticRefusal::VariableCensus)?;
                columns += 1;
                Some(Affine {
                    terms: BTreeMap::from([(column, one())]),
                    constant: zero(),
                })
            } else {
                Self::read_form(node, &nodes[..index], &forms, &symbol_index, &control)?
            };
            forms.push(form);
        }
        let mut reachable = BTreeSet::new();
        let mut pending = Vec::new();
        for &source in &sources {
            control.poll().map_err(RealArithmeticRefusal::Stopped)?;
            if nodes
                .get(
                    usize::try_from(source)
                        .map_err(|_| RealArithmeticRefusal::SourceOutOfTable(source))?,
                )
                .is_none_or(|node| node.sort != RealSort::Boolean)
            {
                return Err(RealArithmeticRefusal::UnsupportedSource(source));
            }
            pending.push(source);
        }
        for roots in [&roots.assertions, &roots.assumptions, &lemmas] {
            for (position, root) in roots.iter().enumerate() {
                control.poll().map_err(RealArithmeticRefusal::Stopped)?;
                if root.position != position {
                    return Err(RealArithmeticRefusal::SourceTable);
                }
            }
        }
        for root in roots.assertions.iter().chain(roots.assumptions.iter()) {
            control.poll().map_err(RealArithmeticRefusal::Stopped)?;
            let at = usize::try_from(root.node)
                .map_err(|_| RealArithmeticRefusal::SourceOutOfTable(root.node))?;
            if nodes
                .get(at)
                .is_none_or(|node| node.sort != RealSort::Boolean)
            {
                return Err(RealArithmeticRefusal::SourceOutOfTable(root.node));
            }
            pending.push(root.node);
        }
        let problem_variables = declared
            .checked_add(columns)
            .ok_or(RealArithmeticRefusal::VariableCensus)?;
        let closure = |pending: &mut Vec<u32>, reachable: &mut BTreeSet<u32>| {
            while let Some(at) = pending.pop() {
                control.poll().map_err(RealArithmeticRefusal::Stopped)?;
                if reachable.insert(at) {
                    pending.extend_from_slice(
                        &nodes[usize::try_from(at).expect("checked node index")].args,
                    );
                }
            }
            Ok(())
        };
        closure(&mut pending, &mut reachable)?;
        let mut lemma_reachable = BTreeSet::new();
        for root in lemmas.iter() {
            control.poll().map_err(RealArithmeticRefusal::Stopped)?;
            let at = usize::try_from(root.node)
                .map_err(|_| RealArithmeticRefusal::SourceOutOfTable(root.node))?;
            if nodes
                .get(at)
                .is_none_or(|node| node.sort != RealSort::Boolean)
            {
                return Err(RealArithmeticRefusal::SourceOutOfTable(root.node));
            }
            pending.push(root.node);
        }
        closure(&mut pending, &mut lemma_reachable)?;
        Ok(Self {
            nodes,
            roots,
            lemmas,
            boolean_bindings: BTreeMap::new(),
            reachable,
            lemma_reachable,
            lemma_earned: BTreeSet::new(),
            forms,
            problem_variables,
            bindings: BTreeMap::new(),
            checked_bounds: BTreeMap::new(),
            integer_variables: BTreeSet::new(),
            integer_bindings: BTreeMap::new(),
            integer_reads: std::cell::Cell::new(0),
            rows: BTreeMap::new(),
            control,
            budget,
        })
    }

    fn read_form(
        node: &RealNode,
        earlier: &[RealNode],
        forms: &[Option<Affine>],
        symbol_index: &BTreeMap<u32, u32>,
        control: &CheckControl,
    ) -> Result<Option<Affine>, RealArithmeticRefusal> {
        let argument = |index: usize| {
            node.args
                .get(index)
                .and_then(|at| usize::try_from(*at).ok())
                .and_then(|at| forms.get(at))
                .and_then(Option::as_ref)
        };
        let unary = |operation: fn(&Affine) -> Affine| {
            (node.args.len() == 1)
                .then(|| argument(0).map(operation))
                .flatten()
        };
        Ok(match node.kind {
            RealNodeKind::Variable(symbol) if node.args.is_empty() => {
                symbol_index.get(&symbol).copied().map(|index| Affine {
                    terms: BTreeMap::from([(index, one())]),
                    constant: zero(),
                })
            }
            RealNodeKind::RealNumeral if node.args.is_empty() => {
                let value = node
                    .constant
                    .as_ref()
                    .ok_or(RealArithmeticRefusal::SourceTable)?;
                if value.denominator() <= &rug::Integer::from(0)
                    || (value.numerator().is_zero()
                        && value.denominator() != &rug::Integer::from(1))
                    || value.numerator().clone().abs().gcd(value.denominator()) != 1
                {
                    return Err(RealArithmeticRefusal::SourceTable);
                }
                Some(Affine::constant(value.clone()))
            }
            RealNodeKind::UnaryMinus => unary(|form| form.scaled(&one().negated())),
            RealNodeKind::Add => {
                let mut result = Some(Affine::constant(zero()));
                for index in 0..node.args.len() {
                    control.poll().map_err(RealArithmeticRefusal::Stopped)?;
                    result = result.zip(argument(index)).map(|(sum, part)| sum.add(part));
                }
                result
            }
            RealNodeKind::Sub if node.args.len() == 2 => argument(0)
                .zip(argument(1))
                .map(|(left, right)| left.clone().add(&right.scaled(&one().negated()))),
            RealNodeKind::Mul if node.args.len() == 2 => {
                argument(0).zip(argument(1)).and_then(|(left, right)| {
                    if left.terms.is_empty() {
                        Some(right.scaled(&left.constant))
                    } else if right.terms.is_empty() {
                        Some(left.scaled(&right.constant))
                    } else {
                        None
                    }
                })
            }
            RealNodeKind::Div if node.args.len() == 2 => {
                argument(0).zip(argument(1)).and_then(|(left, right)| {
                    (right.terms.is_empty() && !right.constant.is_zero())
                        .then(|| left.scaled(&one().divide(&right.constant)))
                })
            }
            RealNodeKind::Itte if node.args.len() == 3 => {
                if node.args[1] == node.args[2] {
                    argument(1).cloned()
                } else {
                    match earlier[usize::try_from(node.args[0]).expect("arguments checked")].kind {
                        RealNodeKind::BoolLiteral(value) => {
                            argument(if value { 1 } else { 2 }).cloned()
                        }
                        _ => None,
                    }
                }
            }
            _ => None,
        })
    }

    /// Whether a node is in the closure of the original roots or of the
    /// lemma roots: what gates, definitions and splits may read.
    fn admitted(&self, at: u32) -> bool {
        self.reachable.contains(&at) || self.lemma_reachable.contains(&at)
    }

    /// Whether `at` is reachable from an original root or source: the only
    /// nodes an `Original` source may name.
    pub(crate) fn original_reaches(&self, at: u32) -> bool {
        self.reachable.contains(&at)
    }

    /// Whether a conflict or a split may read `source`: a lemma atom, or a split of one, only
    /// below a lemma root whose lemma step passed.
    fn source_earned(&self, source: RealSource) -> Result<(), RealArithmeticRefusal> {
        let at = match source {
            RealSource::Lemma(at) => at,
            RealSource::Split { origin, .. } if !self.reachable.contains(&origin) => origin,
            _ => return Ok(()),
        };
        if self.lemma_earned.contains(&at) {
            Ok(())
        } else {
            Err(RealArithmeticRefusal::SourceUnreachable(at))
        }
    }

    /// Records the closure of the lemma root at `node` once its lemma step passed.
    fn earn_lemma(&mut self, node: u32) -> Result<(), RealArithmeticRefusal> {
        let mut pending = vec![node];
        while let Some(at) = pending.pop() {
            self.control
                .poll()
                .map_err(RealArithmeticRefusal::Stopped)?;
            if self.lemma_earned.insert(at) {
                pending.extend_from_slice(
                    &self.nodes[usize::try_from(at).expect("checked node index")].args,
                );
            }
        }
        Ok(())
    }

    fn source_canonical(&self, source: RealSource) -> Result<Canonical, RealArithmeticRefusal> {
        // An original source needs an original root's closure, a lemma source
        // a lemma root's; a split's origin is an atom one of the two earned.
        let (at, override_relation, earned) = match source {
            RealSource::Original(at) => (at, None, self.reachable.contains(&at)),
            RealSource::Lemma(at) => (at, None, self.lemma_reachable.contains(&at)),
            RealSource::Split { origin, relation } => {
                (origin, Some(relation), self.admitted(origin))
            }
            RealSource::IntegerSynthetic(_) => {
                return Err(RealArithmeticRefusal::SourceBindingMismatch);
            }
            RealSource::Definition {
                ite,
                branch,
                relation,
            } => return self.definition_canonical(ite, branch, relation),
        };
        if !earned {
            return Err(RealArithmeticRefusal::SourceUnreachable(at));
        }
        let node = self
            .nodes
            .get(usize::try_from(at).map_err(|_| RealArithmeticRefusal::SourceOutOfTable(at))?)
            .ok_or(RealArithmeticRefusal::SourceOutOfTable(at))?;
        let mut relation = match node.kind {
            RealNodeKind::LessEqual => RealRelation::LessEqual,
            RealNodeKind::LessThan => RealRelation::Less,
            RealNodeKind::GreaterEqual => RealRelation::GreaterEqual,
            RealNodeKind::GreaterThan => RealRelation::Greater,
            RealNodeKind::Equal => RealRelation::Equal,
            RealNodeKind::Distinct => RealRelation::Distinct,
            _ => return Err(RealArithmeticRefusal::UnsupportedSource(at)),
        };
        if let Some(overridden) = override_relation {
            if !matches!(relation, RealRelation::Equal | RealRelation::Distinct)
                || !matches!(
                    overridden,
                    RealRelation::Less | RealRelation::Greater | RealRelation::Equal
                )
            {
                return Err(RealArithmeticRefusal::UnsupportedSource(at));
            }
            relation = overridden;
        }
        if node.sort != RealSort::Boolean || node.args.len() != 2 {
            return Err(RealArithmeticRefusal::UnsupportedSource(at));
        }
        let form = |argument: u32| {
            self.forms
                .get(usize::try_from(argument).expect("source arguments checked"))
                .and_then(Option::as_ref)
                .ok_or(RealArithmeticRefusal::UnsupportedSource(argument))
        };
        Ok(Self::canonical(
            form(node.args[0])?,
            relation,
            form(node.args[1])?,
        ))
    }

    /// `left relation right` as one row over the problem variables, divided
    /// by its first coefficient.
    fn canonical(left: &Affine, relation: RealRelation, right: &Affine) -> Canonical {
        let mut relation = relation;
        let mut difference = left.clone().add(&right.scaled(&one().negated()));
        let mut value = difference.constant.negated();
        if let Some(divisor) = difference.terms.values().next().cloned() {
            if divisor < zero() {
                relation = relation.flipped();
            }
            value = value.divide(&divisor);
            for coefficient in difference.terms.values_mut() {
                *coefficient = coefficient.divide(&divisor);
            }
        }
        Canonical {
            terms: difference
                .terms
                .iter()
                .map(|(&variable, coefficient)| (variable, exact(coefficient)))
                .collect(),
            value: exact(&value),
            relation,
        }
    }

    pub(crate) fn bind_atom(
        &mut self,
        source: RealSource,
        literal: SatLiteral,
    ) -> Result<(), RealArithmeticRefusal> {
        let canonical = self.atom_canonical(source, literal)?;
        self.bind_canonical(source, literal, canonical)
    }

    fn bind_canonical(
        &mut self,
        source: RealSource,
        literal: SatLiteral,
        canonical: Canonical,
    ) -> Result<(), RealArithmeticRefusal> {
        if self.boolean_bindings.contains_key(&literal.variable)
            && !self.bindings.contains_key(&literal.variable)
        {
            return Err(RealArithmeticRefusal::BindingConflict(literal.variable));
        }
        let positive = if literal.positive {
            canonical.clone()
        } else {
            canonical.complement()
        };
        match self.bindings.get(&literal.variable) {
            Some(held) => {
                for (_, old, shape) in held.iter() {
                    self.control
                        .poll()
                        .map_err(RealArithmeticRefusal::Stopped)?;
                    let old_positive = if old.positive {
                        shape.clone()
                    } else {
                        shape.complement()
                    };
                    if old_positive != positive {
                        return Err(RealArithmeticRefusal::BindingConflict(literal.variable));
                    }
                }
                if !held.iter().any(|(old_source, old_literal, _)| {
                    *old_source == source && *old_literal == literal
                }) {
                    self.bindings
                        .get_mut(&literal.variable)
                        .expect("binding checked above")
                        .push((source, literal, canonical));
                }
            }
            None => {
                self.bindings
                    .insert(literal.variable, vec![(source, literal, canonical)]);
            }
        }
        if let RealSource::Original(node) | RealSource::Lemma(node) = source {
            self.record_boolean(node, literal);
        }
        Ok(())
    }

    fn bound_canonical(
        &self,
        source: RealSource,
        literal: SatLiteral,
    ) -> Result<Canonical, RealArithmeticRefusal> {
        let bindings = self
            .bindings
            .get(&literal.variable)
            .ok_or(RealArithmeticRefusal::MissingBinding(literal.variable))?;
        let (_, original, shape) = bindings
            .iter()
            .find(|(held, _, _)| *held == source)
            .ok_or(RealArithmeticRefusal::SourceBindingMismatch)?;
        Ok(if original.positive == literal.positive {
            shape.clone()
        } else {
            shape.complement()
        })
    }

    fn record_boolean(&mut self, node: u32, literal: SatLiteral) {
        let held = self.boolean_bindings.entry(literal.variable).or_default();
        if !held.contains(&(node, literal.positive)) {
            held.push((node, literal.positive));
        }
    }

    fn boolean_matches(&self, node: u32, literal: SatLiteral) -> bool {
        self.boolean_bindings
            .get(&literal.variable)
            .is_some_and(|held| held.contains(&(node, literal.positive)))
    }

    pub(crate) fn bind_boolean_atom(
        &mut self,
        node: u32,
        literal: SatLiteral,
    ) -> Result<(), RealArithmeticRefusal> {
        let source = self
            .nodes
            .get(usize::try_from(node).map_err(|_| RealArithmeticRefusal::SourceOutOfTable(node))?)
            .ok_or(RealArithmeticRefusal::SourceOutOfTable(node))?;
        if !self.admitted(node)
            || source.sort != RealSort::Boolean
            || !matches!(source.kind, RealNodeKind::Variable(_))
            || !source.args.is_empty()
            || self.bindings.contains_key(&literal.variable)
            || self
                .boolean_bindings
                .get(&literal.variable)
                .is_some_and(|held| held.iter().any(|&old| old != (node, literal.positive)))
        {
            return Err(RealArithmeticRefusal::BooleanBinding);
        }
        self.record_boolean(node, literal);
        Ok(())
    }
}

#[path = "real_arithmetic_integer.rs"]
mod integer;
pub(crate) use integer::{IntegerAtomRecord, IntegerRounding};

#[cfg(test)]
#[path = "real_arithmetic_boolean_recipe_tests.rs"]
mod boolean_recipe_tests;
#[cfg(test)]
#[path = "real_arithmetic_definition_tests.rs"]
mod definition_tests;
#[cfg(test)]
#[path = "real_arithmetic_stop_tests.rs"]
mod stop_tests;
#[cfg(test)]
#[path = "real_arithmetic_tests.rs"]
mod tests;
