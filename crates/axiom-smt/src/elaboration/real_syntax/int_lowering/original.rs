use std::collections::HashMap;

use super::super::model::*;
use super::{Failure, Meter, Refusal};
use crate::certify::real_eval::{
    RealNode, RealNodeKind, RealRational, RealRoot, RealSort, RealSymbol,
};
use crate::exact::ExactInteger;

pub(crate) use crate::certify::real_rewrite::Originals;

enum Cache {
    Dense(Vec<Option<u32>>),
    Sparse(HashMap<usize, u32>),
}

impl Cache {
    fn get(&self, node: usize) -> Option<u32> {
        match self {
            Self::Dense(slots) => slots.get(node).copied().flatten(),
            Self::Sparse(slots) => slots.get(&node).copied(),
        }
    }
    fn insert(&mut self, node: usize, value: u32) {
        match self {
            Self::Dense(slots) => slots[node] = Some(value),
            Self::Sparse(slots) => {
                slots.insert(node, value);
            }
        }
    }
}

struct Instance {
    definition: bool,
    arguments: Vec<u32>,
    cache: Cache,
}

enum Work {
    Visit(usize, usize),
    Finish(usize, usize),
    Return {
        caller: usize,
        node: usize,
        callee: usize,
        body: usize,
        key: (usize, Vec<u32>),
    },
}

impl Originals {
    fn push(&mut self, node: RealNode, meter: &mut Meter<'_>) -> Result<u32, Failure> {
        meter.take(1)?;
        let id = u32::try_from(self.nodes.len())
            .map_err(|_| Failure::Defect("original node capacity".into()))?;
        self.nodes.push(node);
        Ok(id)
    }

    fn numeral(&mut self, integer: &ExactInteger, meter: &mut Meter<'_>) -> Result<u32, Failure> {
        let value = integer.to_rug();
        if usize::try_from(value.significant_bits()).unwrap() > meter.bits {
            return Err(Failure::Incomplete {
                stage: "original-bits",
                bound: meter.bits,
            });
        }
        self.push(
            RealNode {
                kind: RealNodeKind::IntNumeral,
                sort: RealSort::Int,
                args: Box::new([]),
                constant: Some(RealRational::from_parts(value, rug::Integer::from(1))),
            },
            meter,
        )
    }

    fn sort(sort: RealSyntaxSort) -> Result<RealSort, Failure> {
        match sort {
            RealSyntaxSort::Integer => Ok(RealSort::Int),
            RealSyntaxSort::Boolean => Ok(RealSort::Boolean),
            RealSyntaxSort::Uninterpreted(sort) => {
                Err(Failure::Refused(Refusal::DeclaredSort { sort }))
            }
            RealSyntaxSort::Real => Ok(RealSort::Real),
        }
    }

    fn symbol(
        &mut self,
        id: usize,
        env: &RealSyntaxEnvironment,
        meter: &mut Meter<'_>,
    ) -> Result<u32, Failure> {
        let symbol = env
            .symbols
            .get(id)
            .ok_or_else(|| Failure::Defect("symbol index".into()))?;
        if !symbol.arg_sorts.is_empty() {
            return Err(Failure::Refused(Refusal::UninterpretedFunction {
                symbol: id,
                name: symbol.name.to_string(),
                arguments: symbol.arg_sorts.clone(),
                result: symbol.result_sort,
            }));
        }
        if let Some(&value) = self.symbol_ids.get(&id) {
            return Ok(value);
        }
        meter.take(1)?;
        let value = u32::try_from(self.symbols.len())
            .map_err(|_| Failure::Defect("original symbol capacity".into()))?;
        self.symbols.push(RealSymbol {
            name: symbol.name.to_string(),
            result_sort: Self::sort(symbol.result_sort)?,
            argument_sorts: Box::new([]),
        });
        self.symbol_ids.insert(id, value);
        Ok(value)
    }

    pub(in super::super) fn append(
        &mut self,
        graph: &PreparedRealSyntaxGraph,
        definitions: &PreparedRealSyntaxGraph,
        env: &RealSyntaxEnvironment,
        ordinal: usize,
        meter: &mut Meter<'_>,
    ) -> Result<(), Failure> {
        self.append_with_work(graph, definitions, env, ordinal, graph.nodes.len(), meter)
    }

    pub(in super::super) fn append_with_work(
        &mut self,
        graph: &PreparedRealSyntaxGraph,
        definitions: &PreparedRealSyntaxGraph,
        env: &RealSyntaxEnvironment,
        ordinal: usize,
        prepared_nodes: usize,
        meter: &mut Meter<'_>,
    ) -> Result<(), Failure> {
        let root = self.append_term_with_work(graph, definitions, env, prepared_nodes, meter)?;
        self.roots.push(RealRoot {
            node: root,
            position: ordinal,
        });
        Ok(())
    }

    pub(in super::super) fn append_term(
        &mut self,
        graph: &PreparedRealSyntaxGraph,
        definitions: &PreparedRealSyntaxGraph,
        env: &RealSyntaxEnvironment,
        meter: &mut Meter<'_>,
    ) -> Result<u32, Failure> {
        self.append_term_with_work(graph, definitions, env, graph.nodes.len(), meter)
    }

    pub(in super::super) fn append_term_with_work(
        &mut self,
        graph: &PreparedRealSyntaxGraph,
        definitions: &PreparedRealSyntaxGraph,
        env: &RealSyntaxEnvironment,
        prepared_nodes: usize,
        meter: &mut Meter<'_>,
    ) -> Result<u32, Failure> {
        // Separate definition storage retains the joined graph's logical work charge.
        meter.take(prepared_nodes)?;
        if graph.root >= graph.nodes.len() {
            return Err(Failure::Defect("prepared root index".into()));
        }
        let mut instances = vec![Instance {
            definition: false,
            arguments: Vec::new(),
            cache: Cache::Dense(vec![None; graph.nodes.len()]),
        }];
        let mut calls = HashMap::<(usize, Vec<u32>), u32>::new();
        let mut work = vec![Work::Visit(0, graph.root)];
        while let Some(step) = work.pop() {
            meter.take(1)?;
            match step {
                Work::Visit(instance, id) => {
                    if instances[instance].cache.get(id).is_some() {
                        continue;
                    }
                    let nodes = if instances[instance].definition {
                        &definitions.nodes
                    } else {
                        &graph.nodes
                    };
                    let node = nodes
                        .get(id)
                        .ok_or_else(|| Failure::Defect("prepared child index".into()))?;
                    if matches!(
                        node,
                        PreparedRealSyntaxNode::Bound { .. }
                            | PreparedRealSyntaxNode::Quantifier { .. }
                    ) {
                        return Err(Failure::Refused(Refusal::QuantifiedArithmetic));
                    }
                    if let PreparedRealSyntaxNode::Argument { index, .. } = node {
                        let value = instances[instance]
                            .arguments
                            .get(*index)
                            .copied()
                            .ok_or_else(|| Failure::Defect("unbound prepared argument".into()))?;
                        instances[instance].cache.insert(id, value);
                        continue;
                    }
                    // Capability checks precede operand descent, including dead branches.
                    Self::sort(node.sort())?;
                    if let PreparedRealSyntaxNode::Application {
                        operator: RealSyntaxOperator::Symbol(s),
                        ..
                    } = node
                    {
                        self.symbol(*s, env, meter)?;
                    }
                    work.push(Work::Finish(instance, id));
                    for &child in node.children().iter().rev() {
                        meter.take(1)?;
                        work.push(Work::Visit(instance, child));
                    }
                }
                Work::Finish(instance, id) => {
                    let nodes = if instances[instance].definition {
                        &definitions.nodes
                    } else {
                        &graph.nodes
                    };
                    let node = &nodes[id];
                    let mut args = Vec::with_capacity(node.children().len());
                    for &child in node.children() {
                        meter.take(1)?;
                        args.push(
                            instances[instance].cache.get(child).ok_or_else(|| {
                                Failure::Defect("unfinished prepared child".into())
                            })?,
                        );
                    }
                    if let PreparedRealSyntaxNode::Application {
                        operator: RealSyntaxOperator::DefinedFunction(d),
                        ..
                    } = node
                    {
                        let definition = definitions
                            .definitions
                            .get(*d)
                            .ok_or_else(|| Failure::Defect("prepared definition index".into()))?;
                        if definition.params.len() != args.len() {
                            return Err(Failure::Defect("prepared definition arity".into()));
                        }
                        if definition
                            .params
                            .iter()
                            .any(|(_, s)| matches!(s, RealSyntaxSort::Uninterpreted(_)))
                            || matches!(definition.result_sort, RealSyntaxSort::Uninterpreted(_))
                        {
                            return Err(Failure::Refused(Refusal::DefinedFunctionAtDeclaredSort {
                                definition: *d,
                            }));
                        }
                        let key = (*d, args.clone());
                        if let Some(&value) = calls.get(&key) {
                            instances[instance].cache.insert(id, value);
                        } else {
                            let callee = instances.len();
                            instances.push(Instance {
                                definition: true,
                                arguments: args,
                                cache: Cache::Sparse(HashMap::new()),
                            });
                            work.push(Work::Return {
                                caller: instance,
                                node: id,
                                callee,
                                body: definition.body,
                                key,
                            });
                            work.push(Work::Visit(callee, definition.body));
                        }
                    } else {
                        let value = self.translate(node, args, env, meter)?;
                        instances[instance].cache.insert(id, value);
                    }
                }
                Work::Return {
                    caller,
                    node,
                    callee,
                    body,
                    key,
                } => {
                    let value = instances[callee]
                        .cache
                        .get(body)
                        .ok_or_else(|| Failure::Defect("unfinished definition body".into()))?;
                    calls.insert(key, value);
                    instances[caller].cache.insert(node, value);
                }
            }
        }
        let root = instances[0]
            .cache
            .get(graph.root)
            .ok_or_else(|| Failure::Defect("unfinished original root".into()))?;
        if self.nodes[usize::try_from(root).unwrap()].sort != RealSort::Boolean {
            return Err(Failure::Defect("non-Boolean assertion".into()));
        }
        Ok(root)
    }

    fn translate(
        &mut self,
        node: &PreparedRealSyntaxNode,
        args: Vec<u32>,
        env: &RealSyntaxEnvironment,
        meter: &mut Meter<'_>,
    ) -> Result<u32, Failure> {
        let (operator, sort) = match node {
            PreparedRealSyntaxNode::Literal { value, .. } => {
                meter.value(value)?;
                return self.push(
                    RealNode {
                        kind: RealNodeKind::RealNumeral,
                        sort: RealSort::Real,
                        args: Box::new([]),
                        constant: Some(RealRational::from_parts(
                            value.numerator().to_rug(),
                            value.denominator().to_rug(),
                        )),
                    },
                    meter,
                );
            }
            PreparedRealSyntaxNode::IntegerLiteral { value, .. } => {
                return self.numeral(value, meter)
            }
            PreparedRealSyntaxNode::Annotated { .. } => {
                return args
                    .first()
                    .copied()
                    .ok_or_else(|| Failure::Defect("annotation without body".into()))
            }
            PreparedRealSyntaxNode::IndexedApplication {
                operator: RealSyntaxOperator::Divisible,
                index,
                ..
            } => {
                if args.len() != 1 || index <= &ExactInteger::from(0) {
                    return Err(Failure::Defect("divisibility shape".into()));
                }
                let divisor = self.numeral(index, meter)?;
                let remainder = self.push(
                    RealNode {
                        kind: RealNodeKind::IntMod,
                        sort: RealSort::Int,
                        args: vec![args[0], divisor].into(),
                        constant: None,
                    },
                    meter,
                )?;
                let zero = self.numeral(&ExactInteger::from(0), meter)?;
                return self.push(
                    RealNode {
                        kind: RealNodeKind::Equal,
                        sort: RealSort::Boolean,
                        args: vec![remainder, zero].into(),
                        constant: None,
                    },
                    meter,
                );
            }
            PreparedRealSyntaxNode::Application { operator, sort, .. } => {
                (*operator, Self::sort(*sort)?)
            }
            _ => return Err(Failure::Defect("unsupported prepared node shape".into())),
        };
        use RealNodeKind as K;
        use RealSyntaxOperator as P;
        if matches!(operator, P::IntegerDiv | P::Div)
            || operator == P::Mul && sort == RealSort::Int && args.len() > 2
        {
            if args.len() < 2 {
                return Err(Failure::Defect("division arity".into()));
            }
            let mut value = args[0];
            for &right in &args[1..] {
                meter.take(1)?;
                value = self.push(
                    RealNode {
                        kind: match operator {
                            P::Mul => K::Mul,
                            P::Div => K::Div,
                            _ => K::IntDiv,
                        },
                        sort,
                        args: vec![value, right].into(),
                        constant: None,
                    },
                    meter,
                )?;
            }
            return Ok(value);
        }
        let kind = match operator {
            P::True => K::BoolLiteral(true),
            P::False => K::BoolLiteral(false),
            P::Not => K::Not,
            P::And => K::And,
            P::Or => K::Or,
            P::Xor => K::Xor,
            P::Implies => K::Implies,
            P::Equal => K::Equal,
            P::Distinct => K::Distinct,
            P::Ite => K::Itte,
            P::Add => K::Add,
            P::Sub if args.len() == 1 => K::UnaryMinus,
            P::Sub => K::Sub,
            P::Mul => K::Mul,
            P::Mod => K::IntMod,
            P::Abs => K::IntAbs,
            P::Lt => K::LessThan,
            P::Leq => K::LessEqual,
            P::Gt => K::GreaterThan,
            P::Geq => K::GreaterEqual,
            P::Symbol(symbol) => K::Variable(self.symbol(symbol, env, meter)?),
            _ => {
                return Err(Failure::Defect(format!(
                    "unexpected prepared operator {operator:?}"
                )))
            }
        };
        self.push(
            RealNode {
                kind,
                sort,
                args: args.into(),
                constant: None,
            },
            meter,
        )
    }
}
