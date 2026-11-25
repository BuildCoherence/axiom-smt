use super::model::*;
use super::prepare::error;
use crate::check_control::{CheckControl, StopReason};
use crate::exact::{ExactInteger, ExactRational};
use crate::reader::Node;
use std::collections::HashMap;
use std::sync::Arc;

#[derive(Clone)]
struct Summary {
    key: usize,
    affine: Option<Affine>,
}
#[derive(Clone)]
struct Affine {
    constant: ExactRational,
    coefficients: HashMap<usize, ExactRational>,
}
fn whole(value: i64) -> ExactRational {
    ExactRational::from_integer(ExactInteger::from(value))
}
impl Affine {
    fn literal(value: ExactRational) -> Self {
        Self {
            constant: value,
            coefficients: HashMap::new(),
        }
    }
    fn leaf(id: usize) -> Self {
        Self {
            constant: whole(0),
            coefficients: HashMap::from([(id, whole(1))]),
        }
    }
    fn scaled(mut self, scale: &ExactRational) -> Self {
        self.constant = self.constant.mul(scale);
        for coefficient in self.coefficients.values_mut() {
            *coefficient = coefficient.mul(scale);
        }
        self.coefficients.retain(|_, c| !c.numerator().is_zero());
        self
    }
    fn plus(mut self, other: &Self, subtract: bool) -> Self {
        self.constant = if subtract {
            self.constant.sub(&other.constant)
        } else {
            self.constant.add(&other.constant)
        };
        for (&id, coefficient) in &other.coefficients {
            let old = self.coefficients.entry(id).or_insert(whole(0));
            *old = if subtract {
                old.sub(coefficient)
            } else {
                old.add(coefficient)
            };
        }
        self.coefficients.retain(|_, c| !c.numerator().is_zero());
        self
    }
    /// Whether `self - other` has one variable, or two with opposite coefficients; `unit`
    /// admits only coefficients of magnitude one.
    fn difference_of(
        &self,
        other: &Self,
        unit: bool,
        control: &CheckControl,
    ) -> Result<bool, StopReason> {
        let coefficients = self
            .coefficients
            .iter()
            .map(|(id, left)| (Some(left), other.coefficients.get(id)))
            .chain(
                other
                    .coefficients
                    .iter()
                    .filter(|(id, _)| !self.coefficients.contains_key(*id))
                    .map(|(_, right)| (None, Some(right))),
            );
        let mut first: Option<ExactRational> = None;
        let mut count = 0;
        for (left, right) in coefficients {
            control.poll()?;
            let coefficient = match (left, right) {
                (Some(left), Some(right)) => left.sub(right),
                (Some(left), None) => left.clone(),
                (None, Some(right)) => right.neg(),
                (None, None) => unreachable!(),
            };
            if coefficient.numerator().is_zero() {
                continue;
            }
            if count == 2 || (unit && coefficient.abs() != whole(1)) {
                return Ok(false);
            }
            count += 1;
            match &first {
                None => first = Some(coefficient),
                Some(first) if !first.add(&coefficient).numerator().is_zero() => return Ok(false),
                Some(_) => {}
            }
        }
        Ok(true)
    }
}

/// Summaries of one term's nodes and macro uses, kept across the checks of its relations.
#[derive(Default)]
pub(super) struct DifferenceCache {
    intern: HashMap<String, usize>,
    term: HashMap<usize, Summary>,
    calls: HashMap<(usize, Vec<usize>), Summary>,
}

pub(super) fn validate_operator(
    node: &PreparedRealSyntaxNode,
    at: Node<'_>,
) -> Result<(), RealSyntaxOutcome> {
    let operator = match node {
        PreparedRealSyntaxNode::Application { operator, .. }
        | PreparedRealSyntaxNode::IndexedApplication { operator, .. } => *operator,
        _ => return Ok(()),
    };
    if matches!(
        operator,
        RealSyntaxOperator::Mul
            | RealSyntaxOperator::Divisible
            | RealSyntaxOperator::IntegerDiv
            | RealSyntaxOperator::Mod
            | RealSyntaxOperator::Abs
    ) {
        return Err(error(
            at,
            RealSyntaxErrorKind::NotDifferenceLogic {
                form: Arc::from(format!("{operator:?}")),
            },
        ));
    }
    Ok(())
}

/// Analyze macro bodies with actual arguments. UF and ite values are canonical
/// purified leaves; source operators remain in the prepared graph.
#[allow(clippy::too_many_arguments)]
pub(super) fn validate(
    term_nodes: &[PreparedRealSyntaxNode],
    root: usize,
    defs: &DefinitionSet,
    cache: &mut DifferenceCache,
    logic: RealSyntaxLogic,
    control: &CheckControl,
    at: Node<'_>,
) -> Result<(), RealSyntaxOutcome> {
    struct Context {
        body: bool,
        call: Option<(usize, Vec<usize>)>,
        args: Vec<Summary>,
        cache: HashMap<usize, Summary>,
    }
    enum Work {
        Visit(usize, usize),
        Finish(usize, usize),
        Return(usize, usize, usize, usize),
    }
    let mut contexts = vec![Context {
        body: false,
        call: None,
        args: vec![],
        cache: std::mem::take(&mut cache.term),
    }];
    let mut work = vec![Work::Visit(0, root)];
    let numeric = logic.numeric_sort();
    while let Some(frame) = work.pop() {
        control.poll().map_err(RealSyntaxOutcome::Stopped)?;
        match frame {
            Work::Visit(context, id) => {
                if contexts[context].cache.contains_key(&id) {
                    continue;
                }
                let nodes = if contexts[context].body {
                    &defs.graph.nodes
                } else {
                    term_nodes
                };
                validate_operator(&nodes[id], at)?;
                if let PreparedRealSyntaxNode::Argument { index, .. } = &nodes[id] {
                    let value = contexts[context].args[*index].clone();
                    contexts[context].cache.insert(id, value);
                } else {
                    work.push(Work::Finish(context, id));
                    for &child in nodes[id].children().iter().rev() {
                        work.push(Work::Visit(context, child));
                    }
                }
            }
            Work::Finish(context, id) => {
                let nodes = if contexts[context].body {
                    &defs.graph.nodes
                } else {
                    term_nodes
                };
                let node = &nodes[id];
                let values: Vec<_> = node
                    .children()
                    .iter()
                    .map(|id| contexts[context].cache[id].clone())
                    .collect();
                if let PreparedRealSyntaxNode::Application {
                    operator: RealSyntaxOperator::DefinedFunction(definition),
                    ..
                } = node
                {
                    let call = (*definition, values.iter().map(|value| value.key).collect());
                    if let Some(summary) = cache.calls.get(&call) {
                        contexts[context].cache.insert(id, summary.clone());
                        continue;
                    }
                    let nested = contexts.len();
                    contexts.push(Context {
                        body: true,
                        call: Some(call),
                        args: values,
                        cache: HashMap::new(),
                    });
                    let body = defs.graph.definitions[*definition].body;
                    work.push(Work::Return(context, id, nested, body));
                    work.push(Work::Visit(nested, body));
                    continue;
                }
                let shape = match node {
                    PreparedRealSyntaxNode::IntegerLiteral { value, .. } => {
                        format!("literal:{value}")
                    }
                    PreparedRealSyntaxNode::Application { operator, .. } => format!(
                        "{operator:?}:{:?}",
                        values.iter().map(|v| v.key).collect::<Vec<_>>()
                    ),
                    PreparedRealSyntaxNode::Annotated { .. } => {
                        contexts[context].cache.insert(id, values[0].clone());
                        continue;
                    }
                    PreparedRealSyntaxNode::IndexedApplication { index, .. } => format!(
                        "divisible:{index}:{:?}",
                        values.iter().map(|v| v.key).collect::<Vec<_>>()
                    ),
                    _ => format!("node:{id}"),
                };
                let next = cache.intern.len();
                let key = *cache.intern.entry(shape).or_insert(next);
                let mut affine = if node.sort() == numeric {
                    node.constant().map(Affine::literal)
                } else {
                    None
                };
                if matches!(node, PreparedRealSyntaxNode::Bound { .. }) && node.sort() == numeric {
                    affine = Some(Affine::leaf(key));
                }
                if let PreparedRealSyntaxNode::Application { operator, .. } = node {
                    use RealSyntaxOperator::*;
                    if affine.is_none() && node.sort() == numeric {
                        let constants: Vec<_> = values
                            .iter()
                            .map(|v| {
                                v.affine
                                    .as_ref()
                                    .filter(|a| a.coefficients.is_empty())
                                    .map(|a| a.constant.clone())
                            })
                            .collect();
                        affine = if logic.is_integer() {
                            super::applications::fold_integer(*operator, &constants)
                        } else {
                            super::applications::bounded_fold(*operator, &constants, false)?
                        }
                        .map(Affine::literal);
                    }
                    if affine.is_none() && node.sort() == numeric {
                        affine = match operator {
                            Add | Sub => {
                                let parts: Option<Vec<_>> =
                                    values.iter().map(|v| v.affine.clone()).collect();
                                parts.map(|parts| {
                                    let mut total = parts[0].clone();
                                    if *operator == Sub && parts.len() == 1 {
                                        total = total.scaled(&whole(-1));
                                    }
                                    for part in &parts[1..] {
                                        total = total.plus(part, *operator == Sub);
                                    }
                                    total
                                })
                            }
                            Mul => {
                                let parts: Option<Vec<_>> =
                                    values.iter().map(|v| v.affine.clone()).collect();
                                parts.and_then(|parts| {
                                    let mut scale = whole(1);
                                    let mut variable = None;
                                    for part in parts {
                                        if part.coefficients.is_empty() {
                                            scale = scale.mul(&part.constant);
                                        } else if variable.is_none() {
                                            variable = Some(part);
                                        } else {
                                            return None;
                                        }
                                    }
                                    Some(
                                        variable
                                            .unwrap_or(Affine::literal(whole(1)))
                                            .scaled(&scale),
                                    )
                                })
                            }
                            Div => {
                                let parts: Option<Vec<_>> =
                                    values.iter().map(|v| v.affine.clone()).collect();
                                parts.and_then(|parts| {
                                    let mut total = parts[0].clone();
                                    for divisor in &parts[1..] {
                                        if !divisor.coefficients.is_empty() {
                                            return None;
                                        }
                                        total =
                                            total.scaled(&whole(1).div(&divisor.constant).ok()?);
                                    }
                                    Some(total)
                                })
                            }
                            Symbol(_) | Ite => Some(Affine::leaf(key)),
                            _ => None,
                        };
                    }
                    if matches!(operator, Equal | Distinct | Lt | Leq | Gt | Geq)
                        && !node.children().is_empty()
                        && nodes[node.children()[0]].sort() == numeric
                    {
                        for i in 0..values.len() - 1 {
                            let end = if *operator == Distinct {
                                values.len()
                            } else {
                                i + 2
                            };
                            for j in i + 1..end {
                                control.poll().map_err(RealSyntaxOutcome::Stopped)?;
                                let difference =
                                    match (values[i].affine.as_ref(), values[j].affine.as_ref()) {
                                        (Some(left), Some(right)) => left
                                            .difference_of(right, logic.is_integer(), control)
                                            .map_err(RealSyntaxOutcome::Stopped)?,
                                        _ => false,
                                    };
                                if !difference {
                                    return Err(error(
                                        at,
                                        RealSyntaxErrorKind::NotDifferenceLogic {
                                            form: Arc::from(format!("{operator:?}")),
                                        },
                                    ));
                                }
                            }
                        }
                    }
                }
                contexts[context].cache.insert(id, Summary { key, affine });
            }
            Work::Return(context, id, nested, body) => {
                assert_eq!(nested, contexts.len() - 1);
                let finished = contexts.pop().expect("completed shape summary");
                let summary = finished.cache[&body].clone();
                if let Some(call) = finished.call {
                    cache.calls.insert(call, summary.clone());
                }
                contexts[context].cache.insert(id, summary);
            }
        }
    }
    cache.term = std::mem::take(&mut contexts[0].cache);
    Ok(())
}
