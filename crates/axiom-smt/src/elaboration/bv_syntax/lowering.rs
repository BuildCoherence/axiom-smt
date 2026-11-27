use std::collections::HashMap;

use super::{Environment, Id, Kind, Operator, Prepared, Sort, Symbol};
use crate::check_control::{CheckControl, StopReason};
use crate::engine::ir::{BvComparison, BvError, BvOverflow, IrArena, IrError, IrId};
use crate::term::{Context, Declaration, Operator as Ground, Sort as EngineSort};

mod pipe;
mod tests;
mod uf;
mod uf_tests;

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Refusal {
    Engine(BvError),
    UnboundParameter(usize),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Failure {
    Refused(Refusal),
    Stopped(StopReason),
    Incomplete { bound: usize },
}

impl From<BvError> for Failure {
    fn from(error: BvError) -> Self {
        Self::Refused(Refusal::Engine(error))
    }
}

impl From<IrError> for Failure {
    fn from(error: IrError) -> Self {
        BvError::Ir(error).into()
    }
}

pub(crate) fn refusal(_operator: Operator) -> Option<Refusal> {
    None
}

#[derive(Clone, Debug)]
pub(crate) struct Variable {
    pub(crate) name: String,
    pub(crate) sort: Sort,
    pub(crate) node: IrId,
}

#[derive(Clone, Debug)]
pub(crate) struct Function {
    pub(crate) declaration: Declaration,
    pub(crate) name: String,
    pub(crate) argument_sorts: Vec<Sort>,
    pub(crate) result: Sort,
}

#[derive(Debug)]
pub(crate) struct Lowered {
    pub(crate) roots: Vec<IrId>,
    pub(crate) variables: Vec<Variable>,
    pub(crate) functions: Vec<Function>,
    pub(crate) prepared_nodes: usize,
}

struct Instance<'a> {
    graph: &'a Prepared,
    parameters: Vec<IrId>,
    resolved: HashMap<Id, IrId>,
}

enum Step {
    Visit(usize, Id),
    Finish(usize, Id),
    Return(usize, Id, usize, (usize, Vec<IrId>)),
}

struct Builder<'a> {
    context: &'a mut Context,
    arena: &'a mut IrArena,
    control: &'a CheckControl,
    budget: usize,
    used: usize,
    work: usize,
    prepared_nodes: usize,
    sorts: HashMap<Sort, EngineSort>,
    variables: Vec<Variable>,
    functions: Vec<Function>,
    names: HashMap<String, IrId>,
    calls: HashMap<(usize, Vec<IrId>), IrId>,
}

impl Builder<'_> {
    fn tick(&mut self) -> Result<(), Failure> {
        if self.work.is_multiple_of(super::POLL_INTERVAL) {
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

    fn sort(&mut self, sort: Sort) -> Result<EngineSort, Failure> {
        if let Some(&result) = self.sorts.get(&sort) {
            return Ok(result);
        }
        let result = match sort {
            Sort::Bool => self.context.bool_sort(),
            Sort::BitVector(width) => self.arena.intern_bv_sort(self.context, width.get())?,
            Sort::Array(_) | Sort::Uninterpreted(_) => {
                unreachable!("the reference lowering supports only Boolean and bit-vector sorts")
            }
        };
        self.sorts.insert(sort, result);
        Ok(result)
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

    fn equal(&mut self, left: IrId, right: IrId) -> Result<IrId, Failure> {
        if self.arena.bv_width(left).is_ok() {
            self.take()?;
            Ok(self.arena.intern_bv_equal(left, right)?)
        } else {
            self.ground(Ground::Equal, self.context.bool_sort(), &[left, right])
        }
    }

    fn apply(&mut self, operator: Operator, args: &[IrId], sort: Sort) -> Result<IrId, Failure> {
        use BvComparison as C;
        use BvOverflow as O;
        use Operator as P;
        if let Some(reason) = refusal(operator) {
            return Err(Failure::Refused(reason));
        }
        let boolean = self.context.bool_sort();
        match operator {
            P::Equal => {
                let mut result = None;
                for pair in args.windows(2) {
                    self.tick()?;
                    let equality = self.equal(pair[0], pair[1])?;
                    result = Some(match result {
                        None => equality,
                        Some(left) => self.ground(Ground::And, boolean, &[left, equality])?,
                    });
                }
                return Ok(result.expect("prepared equality has at least two operands"));
            }
            P::Implies => {
                let mut right = *args.last().expect("prepared implication has operands");
                for &left in args[..args.len() - 1].iter().rev() {
                    self.tick()?;
                    right = self.ground(Ground::Implies, boolean, &[left, right])?;
                }
                return Ok(right);
            }
            P::Not | P::And | P::Or | P::Xor | P::Ite => {
                let op = match operator {
                    P::Not => Ground::Not,
                    P::And => Ground::And,
                    P::Or => Ground::Or,
                    P::Xor => Ground::Xor,
                    P::Ite => Ground::Ite,
                    _ => unreachable!(),
                };
                let sort = self.sort(sort)?;
                return self.ground(op, sort, args);
            }
            P::Distinct => {
                self.take()?;
                return if self.arena.bv_width(args[0]).is_ok() {
                    Ok(self.arena.intern_bv_distinct(args)?)
                } else {
                    Ok(self.arena.intern_ground(Ground::Distinct, boolean, args)?)
                };
            }
            _ => {}
        }
        self.take()?;
        Ok(match operator {
            P::Negate => self.arena.intern_bv_negate(args[0])?,
            P::Comp => self.arena.intern_bv_comp(self.context, args[0], args[1])?,
            P::Udiv => self.arena.intern_bv_udiv(args[0], args[1])?,
            P::Urem => self.arena.intern_bv_urem(args[0], args[1])?,
            P::Sdiv => self.arena.intern_bv_sdiv(args[0], args[1])?,
            P::Srem => self.arena.intern_bv_srem(args[0], args[1])?,
            P::Smod => self.arena.intern_bv_smod(args[0], args[1])?,
            P::Add => self.arena.intern_bv_add(args[0], args[1])?,
            P::Subtract => self.arena.intern_bv_subtract(args[0], args[1])?,
            P::Multiply => self.arena.intern_bv_multiply(args[0], args[1])?,
            P::Shl => self.arena.intern_bv_shl(args[0], args[1])?,
            P::Lshr => self.arena.intern_bv_lshr(args[0], args[1])?,
            P::Ashr => self.arena.intern_bv_ashr(args[0], args[1])?,
            P::NotBits => self.arena.intern_bv_not(args[0])?,
            P::AndBits => self.arena.intern_bv_and(args[0], args[1])?,
            P::OrBits => self.arena.intern_bv_or(args[0], args[1])?,
            P::XorBits => self.arena.intern_bv_xor(args[0], args[1])?,
            P::Nand => self.arena.intern_bv_nand(args[0], args[1])?,
            P::Nor => self.arena.intern_bv_nor(args[0], args[1])?,
            P::Xnor => self.arena.intern_bv_xnor(args[0], args[1])?,
            P::Concat => self
                .arena
                .intern_bv_concat(self.context, args[0], args[1])?,
            P::Extract(high, low) => {
                self.arena
                    .intern_bv_extract(self.context, args[0], high, low)?
            }
            P::Repeat(count) => self.arena.intern_bv_repeat(self.context, args[0], count)?,
            P::ZeroExtend(count) => {
                self.arena
                    .intern_bv_zero_extend(self.context, args[0], count)?
            }
            P::SignExtend(count) => {
                self.arena
                    .intern_bv_sign_extend(self.context, args[0], count)?
            }
            P::RotateLeft(count) => self.arena.intern_bv_rotate_left(args[0], count)?,
            P::RotateRight(count) => self.arena.intern_bv_rotate_right(args[0], count)?,
            P::Ult | P::Ule | P::Ugt | P::Uge | P::Slt | P::Sle | P::Sgt | P::Sge => {
                let comparison = match operator {
                    P::Ult => C::Ult,
                    P::Ule => C::Ule,
                    P::Ugt => C::Ugt,
                    P::Uge => C::Uge,
                    P::Slt => C::Slt,
                    P::Sle => C::Sle,
                    P::Sgt => C::Sgt,
                    P::Sge => C::Sge,
                    _ => unreachable!(),
                };
                self.arena.intern_bv_compare(comparison, args[0], args[1])?
            }
            P::Nego
            | P::Uaddo
            | P::Saddo
            | P::Usubo
            | P::Ssubo
            | P::Umulo
            | P::Smulo
            | P::Sdivo => {
                let overflow = match operator {
                    P::Nego => O::Nego,
                    P::Uaddo => O::Uaddo,
                    P::Saddo => O::Saddo,
                    P::Usubo => O::Usubo,
                    P::Ssubo => O::Ssubo,
                    P::Umulo => O::Umulo,
                    P::Smulo => O::Smulo,
                    P::Sdivo => O::Sdivo,
                    _ => unreachable!(),
                };
                self.arena.intern_bv_overflow(overflow, args)?
            }
            _ => unreachable!("Core and refusals were handled before word construction"),
        })
    }

    fn graph(&mut self, graph: &Prepared, environment: &Environment) -> Result<IrId, Failure> {
        let mut instances = vec![Instance {
            graph,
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
                    let node = &instances[instance].graph.nodes[id];
                    if let Kind::Parameter(index) = node.kind {
                        self.take()?;
                        self.prepared_nodes += 1;
                        let result = *instances[instance]
                            .parameters
                            .get(index)
                            .ok_or(Failure::Refused(Refusal::UnboundParameter(index)))?;
                        instances[instance].resolved.insert(id, result);
                        continue;
                    }
                    steps.push(Step::Finish(instance, id));
                    match &node.kind {
                        Kind::Apply { arguments, .. }
                        | Kind::Call { arguments, .. }
                        | Kind::Function { arguments, .. } => {
                            for &child in arguments.iter().rev() {
                                self.tick()?;
                                steps.push(Step::Visit(instance, child));
                            }
                        }
                        _ => {}
                    }
                }
                Step::Finish(instance, id) => {
                    let node = &instances[instance].graph.nodes[id];
                    let result = match &node.kind {
                        Kind::Array { .. } => {
                            unreachable!("the reference lowering has no array operations")
                        }
                        Kind::Boolean(value) => {
                            self.ground(Ground::BoolConst(*value), self.context.bool_sort(), &[])?
                        }
                        Kind::Literal(value) => {
                            self.take()?;
                            let sort = self.sort(node.sort)?;
                            let Sort::BitVector(width) = node.sort else {
                                unreachable!()
                            };
                            let literal_width =
                                usize::try_from(width.get()).map_err(|_| IrError::IdExhausted)?;
                            if literal_width > self.budget.saturating_sub(self.used) {
                                return Err(Failure::Incomplete { bound: self.budget });
                            }
                            self.used += literal_width;
                            let mut bits = Vec::new();
                            bits.try_reserve_exact(literal_width)
                                .map_err(|_| IrError::IdExhausted)?;
                            for bit in 0..width.get() {
                                self.tick()?;
                                bits.push(value.bit(u64::from(bit)));
                            }
                            self.arena.intern_bv_constant(sort, &bits)?
                        }
                        Kind::Symbol(name) => {
                            self.take()?;
                            self.names[name]
                        }
                        Kind::Apply {
                            operator,
                            arguments,
                        } => {
                            let mut args = Vec::with_capacity(arguments.len());
                            for child in arguments.iter() {
                                self.tick()?;
                                args.push(instances[instance].resolved[child]);
                            }
                            self.apply(*operator, &args, node.sort)?
                        }
                        Kind::Function {
                            function,
                            arguments,
                        } => {
                            let mut args = Vec::with_capacity(arguments.len());
                            for child in arguments.iter() {
                                self.tick()?;
                                args.push(instances[instance].resolved[child]);
                            }
                            self.take()?;
                            let declaration = self.functions[*function].declaration;
                            let signature = self
                                .context
                                .declaration(declaration)
                                .map_err(BvError::from)?;
                            self.arena.intern_application(
                                declaration,
                                signature.arguments,
                                signature.result,
                                &args,
                            )?
                        }
                        Kind::Call {
                            definition,
                            arguments,
                        } => {
                            self.take()?;
                            let mut args = Vec::with_capacity(arguments.len());
                            for child in arguments.iter() {
                                self.tick()?;
                                args.push(instances[instance].resolved[child]);
                            }
                            let key = (*definition, args);
                            if let Some(&result) = self.calls.get(&key) {
                                result
                            } else {
                                let body = &environment.definitions[*definition].body;
                                let next = instances.len();
                                instances.push(Instance {
                                    graph: body,
                                    parameters: key.1.clone(),
                                    resolved: HashMap::new(),
                                });
                                steps.push(Step::Return(instance, id, next, key));
                                steps.push(Step::Visit(next, body.root));
                                continue;
                            }
                        }
                        Kind::Parameter(_) => unreachable!("parameters are resolved on visit"),
                    };
                    self.prepared_nodes += 1;
                    instances[instance].resolved.insert(id, result);
                }
                Step::Return(instance, id, child, key) => {
                    let root = instances[child].graph.root;
                    let result = instances[child].resolved[&root];
                    self.calls.insert(key, result);
                    self.prepared_nodes += 1;
                    instances[instance].resolved.insert(id, result);
                }
            }
        }
        Ok(instances[0].resolved[&graph.root])
    }
}

pub(crate) fn lower(
    graphs: &[Prepared],
    environment: &Environment,
    context: &mut Context,
    arena: &mut IrArena,
    control: &CheckControl,
    node_budget: usize,
) -> Result<Lowered, Failure> {
    control.poll().map_err(Failure::Stopped)?;
    let mut builder = Builder {
        context,
        arena,
        control,
        budget: node_budget,
        used: 0,
        work: 0,
        prepared_nodes: 0,
        sorts: HashMap::new(),
        variables: Vec::new(),
        functions: Vec::new(),
        names: HashMap::new(),
        calls: HashMap::new(),
    };
    let mut first_occurrences = HashMap::new();
    for graph in environment
        .definitions
        .iter()
        .map(|definition| &definition.body)
        .chain(graphs.iter())
    {
        for node in &graph.nodes {
            builder.tick()?;
            if let Kind::Symbol(name) = &node.kind {
                first_occurrences
                    .entry(name)
                    .and_modify(|position: &mut usize| *position = (*position).min(node.span.start))
                    .or_insert(node.span.start);
            }
        }
    }
    let mut symbols = std::collections::BTreeMap::new();
    for (name, symbol) in &environment.symbols {
        builder.tick()?;
        let occurrence = first_occurrences.get(name).copied().unwrap_or(usize::MAX);
        symbols.insert((occurrence, name), symbol);
    }
    for ((_, name), symbol) in symbols {
        let Symbol::Constant(sort) = symbol else {
            continue;
        };
        let sort = *sort;
        builder.take()?;
        let engine_sort = builder.sort(sort)?;
        let declaration = builder
            .context
            .declare(name, &[], engine_sort)
            .map_err(BvError::from)?;
        let node = match sort {
            Sort::Bool => builder
                .arena
                .intern_application(declaration, &[], engine_sort, &[])?,
            Sort::BitVector(_) => builder
                .arena
                .intern_bv_variable(builder.context, declaration)?,
            Sort::Array(_) | Sort::Uninterpreted(_) => {
                unreachable!("the reference lowering supports only Boolean and bit-vector sorts")
            }
        };
        builder.names.insert(name.clone(), node);
        builder.variables.push(Variable {
            name: name.clone(),
            sort,
            node,
        });
    }
    for function in &environment.functions {
        builder.take()?;
        let mut argument_sorts = Vec::with_capacity(function.argument_sorts.len());
        for &sort in &function.argument_sorts {
            builder.tick()?;
            argument_sorts.push(builder.sort(sort)?);
        }
        let result = builder.sort(function.result)?;
        let declaration = builder
            .context
            .declare(&function.name, &argument_sorts, result)
            .map_err(BvError::from)?;
        builder.functions.push(Function {
            declaration,
            name: function.name.clone(),
            argument_sorts: function.argument_sorts.clone(),
            result: function.result,
        });
    }
    let mut roots = Vec::with_capacity(graphs.len());
    for graph in graphs {
        roots.push(builder.graph(graph, environment)?);
    }
    control.poll().map_err(Failure::Stopped)?;
    Ok(Lowered {
        roots,
        variables: builder.variables,
        functions: builder.functions,
        prepared_nodes: builder.prepared_nodes,
    })
}
