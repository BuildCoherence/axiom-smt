//! The lowering of prepared Real graphs to the engine's linear real kinds.
//!
//! As the bit-vector lane's lowering: one node per prepared node
//! (sharing kept), no recursion on depth, the caller's CheckControl polled on
//! a count, a node budget honoured. A stop is `Stopped`, a budget is
//! `Incomplete`, never an answer.

use std::collections::HashMap;

use super::{
    PreparedRealSyntaxGraph, PreparedRealSyntaxNode, RealSyntaxEnvironment, RealSyntaxOperator,
    RealSyntaxSort,
};
use crate::check_control::{CheckControl, StopReason};
use crate::engine::ir::{IrArena, IrError, IrId, RealComparison, RealError};
use crate::exact::{ExactInteger, ExactRational};
use crate::term::{Context, Operator as Ground, Sort as EngineSort, TermError};

mod binding;
mod breakage;
mod driver;
#[cfg(test)]
mod join_driver;
pub(crate) mod pipe;
#[cfg(test)]
mod printer;
#[cfg(test)]
mod tests;
#[cfg(test)]
mod tests_binding;
#[cfg(test)]
mod tests_controls;
#[cfg(test)]
mod tests_meaning;
#[cfg(test)]
mod tests_refinement;

pub(super) use binding::{
    bind_integer, bind_integer_refinement, bind_integer_search_view,
    polynomial_inequality_candidate, positive_sum_candidate, Bound, NonlinearSource,
    PolynomialInequalitySearch, PositiveSumSearch, Unbound,
};
pub(in crate::elaboration::real_syntax) use driver::decide_checked_refinement;
pub(crate) use driver::RelaxationBinding;
#[allow(
    unused_imports,
    reason = "Only the tests read the node budget through the lowering."
)]
pub(crate) use driver::{decide, decide_for_core, NODE_BUDGET};
pub(crate) use driver::{
    decide_model, decide_model_with_bounds, decide_quantified_candidate, decide_refinement,
    decide_relaxation, propose_model,
};
#[cfg(test)]
pub(crate) use driver::{decide_on, decide_within, Route};

const POLL_INTERVAL: usize = 256;

/// A typed refusal of a form the kinds cannot hold.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Refusal {
    /// Application of a declared function, by symbol id: a UF over Real or at a
    /// declared sort.
    UninterpretedFunction(usize),
    /// A declared constant at a declared sort, by sort id.
    ConstantAtDeclaredSort(usize),
    /// A `define-fun` use with a declared sort in its signature, by definition id.
    DefinedFunctionAtDeclaredSort(usize),
    /// `=` at a declared sort, by sort id.
    EqualityAtDeclaredSort(usize),
    /// `distinct` at a declared sort, by sort id.
    DistinctAtDeclaredSort(usize),
    /// `ite` at a declared sort, by sort id.
    IteAtDeclaredSort(usize),
    /// A refusal of the kinds' own constructors.
    Engine(RealError),
    /// An `Argument` node with no binding, by parameter index.
    UnboundParameter(usize),
    /// An integer-sorted term or an integer-only operator: the lowering
    /// targets the real kinds only.
    IntegerArithmetic,
    QuantifiedArithmetic,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Failure {
    Refused(Refusal),
    Stopped(StopReason),
    Incomplete { bound: usize },
}

impl From<RealError> for Failure {
    fn from(error: RealError) -> Self {
        Self::Refused(Refusal::Engine(error))
    }
}

impl From<IrError> for Failure {
    fn from(error: IrError) -> Self {
        Self::Refused(Refusal::Engine(RealError::Ir(error)))
    }
}

impl From<TermError> for Failure {
    fn from(error: TermError) -> Self {
        Self::Refused(Refusal::Engine(error.into()))
    }
}

/// A test-side switch that plants one broken lowering; `Faithful` is the truth.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Breakage {
    Faithful,
    /// A chain or distinct keeps only its first pair.
    ChainAsFirstPair,
    /// An n-ary minus lowers right-nested.
    RightNestedMinus,
    /// `>` lowers to `>=`.
    GtAsGe,
    /// A scale factor p/q is stored as q/p.
    InvertedScale,
    /// A distinct expansion adds a false self-pair.
    DistinctExtraSelfPair,
}

#[derive(Clone, Debug)]
pub(crate) struct Variable {
    pub(crate) name: String,
    pub(crate) sort: RealSyntaxSort,
    pub(crate) node: IrId,
}

#[derive(Debug)]
pub(crate) struct Lowered {
    pub(crate) roots: Vec<IrId>,
    pub(crate) variables: Vec<Variable>,
    pub(crate) prepared_nodes: usize,
}

struct Instance<'a> {
    nodes: &'a [PreparedRealSyntaxNode],
    parameters: Vec<IrId>,
    resolved: HashMap<usize, IrId>,
}

enum Step {
    Visit(usize, usize),
    Finish(usize, usize),
    Return(usize, usize, usize, (usize, Vec<IrId>)),
}

struct Builder<'a> {
    context: &'a mut Context,
    arena: &'a mut IrArena,
    real_sort: EngineSort,
    control: &'a CheckControl,
    budget: usize,
    used: usize,
    work: usize,
    prepared_nodes: usize,
    variables: Vec<Variable>,
    /// Pre-declared constant symbol nodes, by symbol id; `None` for declared
    /// sorts (refused at use) and for declared functions.
    names: Vec<Option<IrId>>,
    /// Defined-function application cache: (definition id, arguments) -> result.
    calls: HashMap<(usize, Vec<IrId>), IrId>,
    breakage: Breakage,
}

impl Builder<'_> {
    fn tick(&mut self) -> Result<(), Failure> {
        if self.work.is_multiple_of(POLL_INTERVAL) {
            self.control.poll().map_err(Failure::Stopped)?;
        }
        self.work = self.work.wrapping_add(1);
        Ok(())
    }

    fn take(&mut self) -> Result<(), Failure> {
        self.tick()?;
        if self.used >= self.budget {
            return Err(Failure::Incomplete { bound: self.budget });
        }
        self.used += 1;
        Ok(())
    }

    fn ground(
        &mut self,
        operator: Ground,
        sort: EngineSort,
        args: &[IrId],
    ) -> Result<IrId, Failure> {
        self.take()?;
        Ok(self.arena.intern_ground(operator, sort, args)?)
    }

    fn declare_constant(
        &mut self,
        id: usize,
        sort: RealSyntaxSort,
        environment: &RealSyntaxEnvironment,
    ) -> Result<(), Failure> {
        // Declared sorts and integers are refused at use, not at declaration.
        if matches!(
            sort,
            RealSyntaxSort::Uninterpreted(_) | RealSyntaxSort::Integer
        ) {
            return Ok(());
        }
        let symbol = &environment.symbols[id];
        let engine_sort = match sort {
            RealSyntaxSort::Boolean => self.context.bool_sort(),
            _ => self.real_sort,
        };
        self.take()?;
        let declaration = self
            .context
            .declare(symbol.name.as_ref(), &[], engine_sort)?;
        let node = match sort {
            RealSyntaxSort::Boolean => {
                self.arena
                    .intern_application(declaration, &[], engine_sort, &[])?
            }
            _ => self.arena.intern_real_variable(self.context, declaration)?,
        };
        self.names[id] = Some(node);
        self.variables.push(Variable {
            name: symbol.name.to_string(),
            sort,
            node,
        });
        Ok(())
    }

    /// Left-fold the pair atoms with the existing ground `And`.
    fn chain_paired(
        &mut self,
        pairs: impl IntoIterator<Item = (IrId, IrId)>,
        boolean: EngineSort,
        pair: impl Fn(&mut Self, IrId, IrId) -> Result<IrId, Failure>,
    ) -> Result<IrId, Failure> {
        let count = if self.breakage == Breakage::ChainAsFirstPair {
            1
        } else {
            usize::MAX
        };
        let mut result = None;
        for (left, right) in pairs.into_iter().take(count) {
            self.tick()?;
            let atom = pair(self, left, right)?;
            result = Some(match result {
                None => atom,
                Some(join) => self.ground(Ground::And, boolean, &[join, atom])?,
            });
        }
        Ok(result.expect("a prepared pair sequence is nonempty"))
    }

    fn distinct(&mut self, args: &[IrId]) -> Result<IrId, Failure> {
        let extra = self.breakage == Breakage::DistinctExtraSelfPair;
        let cost = args
            .len()
            .checked_mul(args.len().saturating_sub(1))
            .map(|twice_pairs| twice_pairs / 2)
            .and_then(|pairs| pairs.checked_add(usize::from(extra)))
            .and_then(|pairs| pairs.checked_mul(2))
            .and_then(|nodes| nodes.checked_sub(1));
        if cost.is_none_or(|nodes| nodes > self.budget.saturating_sub(self.used)) {
            return Err(Failure::Incomplete { bound: self.budget });
        }
        let pairs = args
            .iter()
            .enumerate()
            .flat_map(|(index, &left)| args[index + 1..].iter().map(move |&right| (left, right)))
            .chain(extra.then_some((args[0], args[0])));
        let boolean = self.context.bool_sort();
        self.chain_paired(pairs, boolean, |builder, left, right| {
            builder.ground(Ground::Distinct, boolean, &[left, right])
        })
    }

    fn comparison(&self, operator: RealSyntaxOperator) -> RealComparison {
        match operator {
            RealSyntaxOperator::Lt => RealComparison::Lt,
            RealSyntaxOperator::Leq => RealComparison::Le,
            RealSyntaxOperator::Gt => {
                if self.breakage == Breakage::GtAsGe {
                    RealComparison::Ge
                } else {
                    RealComparison::Gt
                }
            }
            RealSyntaxOperator::Geq => RealComparison::Ge,
            _ => unreachable!("comparisons only"),
        }
    }

    fn equal(&mut self, args: &[IrId], sort: RealSyntaxSort) -> Result<IrId, Failure> {
        let boolean = self.context.bool_sort();
        match sort {
            RealSyntaxSort::Real => self.chain_paired(
                args.windows(2).map(|pair| (pair[0], pair[1])),
                boolean,
                |builder, left, right| {
                    builder.take()?;
                    Ok(builder.arena.intern_real_equal(left, right)?)
                },
            ),
            RealSyntaxSort::Boolean => self.chain_paired(
                args.windows(2).map(|pair| (pair[0], pair[1])),
                boolean,
                |builder, left, right| builder.ground(Ground::Equal, boolean, &[left, right]),
            ),
            RealSyntaxSort::Uninterpreted(id) => {
                Err(Failure::Refused(Refusal::EqualityAtDeclaredSort(id)))
            }
            RealSyntaxSort::Integer => Err(Failure::Refused(Refusal::IntegerArithmetic)),
        }
    }

    fn order(&mut self, operator: RealSyntaxOperator, args: &[IrId]) -> Result<IrId, Failure> {
        let boolean = self.context.bool_sort();
        let comparison = self.comparison(operator);
        self.chain_paired(
            args.windows(2).map(|pair| (pair[0], pair[1])),
            boolean,
            |builder, left, right| {
                builder.take()?;
                Ok(builder.arena.intern_real_compare(comparison, left, right)?)
            },
        )
    }

    fn apply(
        &mut self,
        operator: RealSyntaxOperator,
        args: &[IrId],
        sort: RealSyntaxSort,
    ) -> Result<IrId, Failure> {
        let boolean = self.context.bool_sort();
        match operator {
            RealSyntaxOperator::True => self.ground(Ground::BoolConst(true), boolean, &[]),
            RealSyntaxOperator::False => self.ground(Ground::BoolConst(false), boolean, &[]),
            RealSyntaxOperator::Not => self.ground(Ground::Not, boolean, args),
            RealSyntaxOperator::And => self.ground(Ground::And, boolean, args),
            RealSyntaxOperator::Or => self.ground(Ground::Or, boolean, args),
            RealSyntaxOperator::Implies => {
                // `=>` associates to the right: (=> a b c) is (=> a (=> b c)).
                let mut result = *args.last().expect("prepared implication has operands");
                for &premise in args[..args.len() - 1].iter().rev() {
                    self.tick()?;
                    result = self.ground(Ground::Implies, boolean, &[premise, result])?;
                }
                Ok(result)
            }
            RealSyntaxOperator::Xor => {
                let mut result = *args.first().expect("prepared xor has operands");
                for &next in &args[1..] {
                    self.tick()?;
                    result = self.ground(Ground::Xor, boolean, &[result, next])?;
                }
                Ok(result)
            }
            RealSyntaxOperator::Equal => self.equal(args, sort),
            RealSyntaxOperator::Lt
            | RealSyntaxOperator::Leq
            | RealSyntaxOperator::Gt
            | RealSyntaxOperator::Geq => self.order(operator, args),
            RealSyntaxOperator::Distinct => {
                if args.len() > 2 && self.arena.view(args[0])?.sort == self.real_sort {
                    self.distinct(args)
                } else {
                    self.ground(Ground::Distinct, boolean, args)
                }
            }
            RealSyntaxOperator::Ite => match sort {
                RealSyntaxSort::Real => {
                    self.take()?;
                    Ok(self.arena.intern_real_ite(args[0], args[1], args[2])?)
                }
                RealSyntaxSort::Boolean => self.ground(Ground::Ite, boolean, args),
                RealSyntaxSort::Uninterpreted(id) => {
                    Err(Failure::Refused(Refusal::IteAtDeclaredSort(id)))
                }
                RealSyntaxSort::Integer => Err(Failure::Refused(Refusal::IntegerArithmetic)),
            },
            RealSyntaxOperator::Add => {
                self.take()?;
                Ok(self.arena.intern_real_add(args)?)
            }
            RealSyntaxOperator::Sub => match args.len() {
                1 => {
                    self.take()?;
                    Ok(self.arena.intern_real_negate(args[0])?)
                }
                _ if self.breakage == Breakage::RightNestedMinus => {
                    // right-nested: a1 - (a2 - (a3 - ...))
                    let mut result = *args.last().expect("at least two operands");
                    for &left in args[..args.len() - 1].iter().rev() {
                        self.tick()?;
                        self.take()?;
                        result = self.arena.intern_real_subtract(left, result)?;
                    }
                    Ok(result)
                }
                _ => {
                    let mut result = args[0];
                    for &next in &args[1..] {
                        self.tick()?;
                        self.take()?;
                        result = self.arena.intern_real_subtract(result, next)?;
                    }
                    Ok(result)
                }
            },
            RealSyntaxOperator::Mul => {
                if self.breakage == Breakage::InvertedScale {
                    let mut result = args[0];
                    for &next in &args[1..] {
                        self.tick()?;
                        result = self.broken_pair_product(result, next)?;
                    }
                    return Ok(result);
                }
                let mut result = args[0];
                for &next in &args[1..] {
                    self.tick()?;
                    self.take()?;
                    result = self.arena.intern_real_mul(result, next)?;
                }
                Ok(result)
            }
            RealSyntaxOperator::Div => {
                if self.breakage == Breakage::InvertedScale {
                    // broken: scale by the divisor itself, not its reciprocal
                    let divisor = self
                        .constant_of(args[1])
                        .map_err(|_| Failure::Refused(Refusal::Engine(RealError::NonLinear)))?;
                    self.take()?;
                    return Ok(self.arena.intern_real_scale(args[0], divisor)?);
                }
                // `/` associates to the left: (/ a b c) is (/ (/ a b) c).
                let mut result = args[0];
                for &divisor in &args[1..] {
                    self.tick()?;
                    self.take()?;
                    result = self.arena.intern_real_div(result, divisor)?;
                }
                Ok(result)
            }
            RealSyntaxOperator::IntegerDiv
            | RealSyntaxOperator::Mod
            | RealSyntaxOperator::Abs
            | RealSyntaxOperator::Divisible => Err(Failure::Refused(Refusal::IntegerArithmetic)),
            RealSyntaxOperator::Symbol(_) | RealSyntaxOperator::DefinedFunction(_) => {
                unreachable!("resolved on finish, not on apply")
            }
        }
    }

    fn graph(
        &mut self,
        definitions: &PreparedRealSyntaxGraph,
        graph: &PreparedRealSyntaxGraph,
        environment: &RealSyntaxEnvironment,
    ) -> Result<IrId, Failure> {
        let mut instances = vec![Instance {
            nodes: &graph.nodes,
            parameters: Vec::new(),
            resolved: HashMap::new(),
        }];
        let mut steps = vec![Step::Visit(0, graph.root)];
        while let Some(step) = steps.pop() {
            self.tick()?;
            match step {
                Step::Visit(instance, id) => {
                    if instances[instance].resolved.contains_key(&id) {
                        continue;
                    }
                    let node = &instances[instance].nodes[id];
                    if matches!(
                        node,
                        PreparedRealSyntaxNode::Bound { .. }
                            | PreparedRealSyntaxNode::Quantifier { .. }
                    ) {
                        return Err(Failure::Refused(Refusal::QuantifiedArithmetic));
                    }
                    if let PreparedRealSyntaxNode::Application {
                        operator,
                        sort,
                        children,
                        ..
                    } = node
                    {
                        // `=` and `distinct` result in Boolean; the declared
                        // sort is on the operands, not the node's result sort.
                        let declared = if matches!(
                            *operator,
                            RealSyntaxOperator::Equal | RealSyntaxOperator::Distinct
                        ) {
                            children.first().and_then(|&child| {
                                match &instances[instance].nodes[child] {
                                    PreparedRealSyntaxNode::Application { sort, .. }
                                    | PreparedRealSyntaxNode::Argument { sort, .. } => {
                                        if let RealSyntaxSort::Uninterpreted(sort_id) = *sort {
                                            Some(sort_id)
                                        } else {
                                            None
                                        }
                                    }
                                    PreparedRealSyntaxNode::Literal { .. }
                                    | PreparedRealSyntaxNode::IntegerLiteral { .. }
                                    | PreparedRealSyntaxNode::IndexedApplication { .. }
                                    | PreparedRealSyntaxNode::Annotated { .. }
                                    | PreparedRealSyntaxNode::Bound { .. }
                                    | PreparedRealSyntaxNode::Quantifier { .. } => None,
                                }
                            })
                        } else if let RealSyntaxSort::Uninterpreted(sort_id) = *sort {
                            if matches!(*operator, RealSyntaxOperator::Ite) {
                                Some(sort_id)
                            } else {
                                None
                            }
                        } else {
                            None
                        };
                        if let Some(sort_id) = declared {
                            let refusal = match *operator {
                                RealSyntaxOperator::Equal => {
                                    Refusal::EqualityAtDeclaredSort(sort_id)
                                }
                                RealSyntaxOperator::Distinct => {
                                    Refusal::DistinctAtDeclaredSort(sort_id)
                                }
                                _ => Refusal::IteAtDeclaredSort(sort_id),
                            };
                            return Err(Failure::Refused(refusal));
                        }
                    }
                    if let PreparedRealSyntaxNode::Argument { index, .. } = node {
                        self.take()?;
                        self.prepared_nodes += 1;
                        let result = *instances[instance]
                            .parameters
                            .get(*index)
                            .ok_or(Failure::Refused(Refusal::UnboundParameter(*index)))?;
                        instances[instance].resolved.insert(id, result);
                        continue;
                    }
                    steps.push(Step::Finish(instance, id));
                    if let PreparedRealSyntaxNode::Application { children, .. }
                    | PreparedRealSyntaxNode::Annotated { children, .. } = node
                    {
                        for &child in children.iter().rev() {
                            self.tick()?;
                            steps.push(Step::Visit(instance, child));
                        }
                    }
                }
                Step::Finish(instance, id) => {
                    let node = &instances[instance].nodes[id];
                    let result = match node {
                        PreparedRealSyntaxNode::Literal { value, .. } => {
                            self.take()?;
                            self.arena
                                .intern_real_constant(self.real_sort, value.clone())?
                        }
                        PreparedRealSyntaxNode::Application {
                            operator,
                            children,
                            sort,
                            constant,
                        } => {
                            // The reader's constant definition (a term built
                            // from literals by the arithmetic operators
                            // only) and the engine's (a Constant node) are
                            // joined here: a constant subterm materializes
                            // as a constant with its exact value, so the
                            // kinds' own rules fold it. The reader's fold is
                            // exact except for a unary minus, whose value is
                            // the negation of its child's.
                            let constant_value: Option<ExactRational> = if matches!(
                                *operator,
                                RealSyntaxOperator::Add
                                    | RealSyntaxOperator::Sub
                                    | RealSyntaxOperator::Mul
                                    | RealSyntaxOperator::Div
                            ) {
                                constant.clone()
                            } else {
                                None
                            };
                            if let Some(mut value) = constant_value {
                                if matches!(*operator, RealSyntaxOperator::Sub)
                                    && children.len() == 1
                                {
                                    let child = instances[instance].resolved[&children[0]];
                                    value = ExactRational::from_integer(ExactInteger::from(0)).sub(
                                        &self
                                            .arena
                                            .real_constant(child)
                                            .expect("a constant subterm"),
                                    );
                                }
                                self.take()?;
                                self.arena.intern_real_constant(self.real_sort, value)?
                            } else {
                                let mut args = Vec::with_capacity(children.len());
                                for &child in children {
                                    self.tick()?;
                                    args.push(instances[instance].resolved[&child]);
                                }
                                match operator {
                                    RealSyntaxOperator::Symbol(id) => {
                                        let symbol = &environment.symbols[*id];
                                        if !args.is_empty() || !symbol.arg_sorts.is_empty() {
                                            return Err(Failure::Refused(
                                                Refusal::UninterpretedFunction(*id),
                                            ));
                                        }
                                        if let RealSyntaxSort::Uninterpreted(sort_id) =
                                            symbol.result_sort
                                        {
                                            return Err(Failure::Refused(
                                                Refusal::ConstantAtDeclaredSort(sort_id),
                                            ));
                                        }
                                        if symbol.result_sort == RealSyntaxSort::Integer {
                                            return Err(Failure::Refused(
                                                Refusal::IntegerArithmetic,
                                            ));
                                        }
                                        self.take()?;
                                        *self.names[*id]
                                            .as_ref()
                                            .expect("a constant is pre-declared")
                                    }
                                    RealSyntaxOperator::DefinedFunction(definition_id) => {
                                        self.take()?;
                                        let definition = &environment.definitions[*definition_id];
                                        if definition.params.iter().any(|(_, parameter)| {
                                            matches!(parameter, RealSyntaxSort::Uninterpreted(_))
                                        }) || matches!(
                                            definition.result_sort,
                                            RealSyntaxSort::Uninterpreted(_)
                                        ) {
                                            return Err(Failure::Refused(
                                                Refusal::DefinedFunctionAtDeclaredSort(
                                                    *definition_id,
                                                ),
                                            ));
                                        }
                                        let key = (*definition_id, args.clone());
                                        if let Some(&result) = self.calls.get(&key) {
                                            self.prepared_nodes += 1;
                                            instances[instance].resolved.insert(id, result);
                                            continue;
                                        }
                                        let next = instances.len();
                                        instances.push(Instance {
                                            nodes: &definitions.nodes,
                                            parameters: args,
                                            resolved: HashMap::new(),
                                        });
                                        steps.push(Step::Return(instance, id, next, key));
                                        steps.push(Step::Visit(
                                            next,
                                            definitions.definitions[*definition_id].body,
                                        ));
                                        continue;
                                    }
                                    _ => self.apply(*operator, &args, *sort)?,
                                }
                            }
                        }
                        // An annotation (`!`) is transparent: the annotated
                        // term's node.
                        PreparedRealSyntaxNode::Annotated { children, .. } => {
                            self.tick()?;
                            instances[instance].resolved[&children[0]]
                        }
                        PreparedRealSyntaxNode::IntegerLiteral { .. }
                        | PreparedRealSyntaxNode::IndexedApplication { .. } => {
                            return Err(Failure::Refused(Refusal::IntegerArithmetic));
                        }
                        PreparedRealSyntaxNode::Bound { .. }
                        | PreparedRealSyntaxNode::Quantifier { .. } => {
                            return Err(Failure::Refused(Refusal::QuantifiedArithmetic));
                        }
                        PreparedRealSyntaxNode::Argument { .. } => {
                            unreachable!("parameters are resolved on visit")
                        }
                    };
                    self.prepared_nodes += 1;
                    instances[instance].resolved.insert(id, result);
                }
                Step::Return(instance, id, child, key) => {
                    let body = definitions.definitions[key.0].body;
                    let result = instances[child].resolved[&body];
                    self.calls.insert(key, result);
                    self.prepared_nodes += 1;
                    instances[instance].resolved.insert(id, result);
                }
            }
        }
        Ok(instances[0].resolved[&graph.root])
    }
}

/// The faithful lowering of prepared graphs to the engine's real kinds.
pub(crate) fn lower(
    definitions: &PreparedRealSyntaxGraph,
    graphs: &[PreparedRealSyntaxGraph],
    environment: &RealSyntaxEnvironment,
    context: &mut Context,
    arena: &mut IrArena,
    control: &CheckControl,
    node_budget: usize,
) -> Result<Lowered, Failure> {
    lower_broken(
        definitions,
        graphs,
        environment,
        context,
        arena,
        control,
        node_budget,
        Breakage::Faithful,
    )
}

/// The lowering with one planted breakage (test side); `Breakage::Faithful` is
/// the faithful path.
#[allow(clippy::too_many_arguments)]
pub(crate) fn lower_broken(
    definitions: &PreparedRealSyntaxGraph,
    graphs: &[PreparedRealSyntaxGraph],
    environment: &RealSyntaxEnvironment,
    context: &mut Context,
    arena: &mut IrArena,
    control: &CheckControl,
    node_budget: usize,
    breakage: Breakage,
) -> Result<Lowered, Failure> {
    control.poll().map_err(Failure::Stopped)?;
    let real_sort = arena.intern_real_sort(context)?;
    let mut builder = Builder {
        context,
        arena,
        real_sort,
        control,
        budget: node_budget,
        used: 0,
        work: 0,
        prepared_nodes: 0,
        variables: Vec::new(),
        names: vec![None; environment.symbols.len()],
        calls: HashMap::new(),
        breakage,
    };
    for (id, symbol) in environment.symbols.iter().enumerate() {
        if symbol.arg_sorts.is_empty() {
            builder.declare_constant(id, symbol.result_sort, environment)?;
        }
    }
    let mut roots = Vec::with_capacity(graphs.len());
    for graph in graphs {
        roots.push(builder.graph(definitions, graph, environment)?);
    }
    control.poll().map_err(Failure::Stopped)?;
    Ok(Lowered {
        roots,
        variables: builder.variables,
        prepared_nodes: builder.prepared_nodes,
    })
}
