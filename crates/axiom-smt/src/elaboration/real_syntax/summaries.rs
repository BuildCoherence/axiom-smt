use super::model::*;
use crate::check_control::CheckControl;
use crate::exact::ExactRational;
use std::collections::HashMap;

/// Evaluate macro bodies at their uses, without expanding or recursively walking source.
pub(super) fn definition_constant(
    definition: usize,
    args: Vec<Option<ExactRational>>,
    set: &DefinitionSet,
    logic: RealSyntaxLogic,
    control: &CheckControl,
    at: crate::reader::Node<'_>,
) -> Result<Option<ExactRational>, RealSyntaxOutcome> {
    struct Call {
        definition: usize,
        args: Vec<Option<ExactRational>>,
        cache: HashMap<usize, Option<ExactRational>>,
    }
    enum Work {
        Visit(usize, usize),
        Finish(usize, usize),
        Return(usize, usize, usize),
    }
    let root_key = (definition, args.clone());
    let mut calls = vec![Call {
        definition,
        args,
        cache: HashMap::new(),
    }];
    control.poll().map_err(RealSyntaxOutcome::Stopped)?;
    let mut memo = set.summaries.borrow_mut();
    if let Some(value) = memo.get(&root_key) {
        return Ok(value.clone());
    }
    let root = set.graph.definitions[definition].body;
    let mut work = vec![Work::Visit(0, root)];
    while let Some(frame) = work.pop() {
        control.poll().map_err(RealSyntaxOutcome::Stopped)?;
        match frame {
            Work::Visit(call, node) => {
                if calls[call].cache.contains_key(&node) {
                    continue;
                }
                let source = &set.graph.nodes[node];
                match source {
                    PreparedRealSyntaxNode::Argument { index, .. } => {
                        let value = calls[call].args[*index].clone();
                        calls[call].cache.insert(node, value);
                    }
                    PreparedRealSyntaxNode::Literal { .. }
                    | PreparedRealSyntaxNode::IntegerLiteral { .. } => {
                        calls[call].cache.insert(node, source.constant());
                    }
                    _ => {
                        work.push(Work::Finish(call, node));
                        for &child in source.children().iter().rev() {
                            work.push(Work::Visit(call, child));
                        }
                    }
                }
            }
            Work::Finish(call, node) => {
                let source = &set.graph.nodes[node];
                let values: Vec<_> = source
                    .children()
                    .iter()
                    .map(|id| calls[call].cache[id].clone())
                    .collect();
                let value = match source {
                    PreparedRealSyntaxNode::Application {
                        operator: RealSyntaxOperator::DefinedFunction(id),
                        ..
                    } => {
                        if let Some(value) = memo.get(&(*id, values.clone())) {
                            calls[call].cache.insert(node, value.clone());
                            continue;
                        }
                        let nested = calls.len();
                        calls.push(Call {
                            definition: *id,
                            args: values,
                            cache: HashMap::new(),
                        });
                        let body = set.graph.definitions[*id].body;
                        work.push(Work::Return(call, node, nested));
                        work.push(Work::Visit(nested, body));
                        continue;
                    }
                    PreparedRealSyntaxNode::Application { operator, .. } => {
                        super::applications::validate(*operator, &values, logic)
                            .map_err(|kind| super::prepare::error(at, kind))?;
                        super::applications::bounded_fold(*operator, &values, logic.is_integer())?
                    }
                    PreparedRealSyntaxNode::Annotated { .. } => values[0].clone(),
                    _ => None,
                };
                calls[call].cache.insert(node, value);
            }
            Work::Return(call, node, nested) => {
                let PreparedRealSyntaxNode::Application {
                    operator: RealSyntaxOperator::DefinedFunction(id),
                    ..
                } = &set.graph.nodes[node]
                else {
                    unreachable!()
                };
                let body = set.graph.definitions[*id].body;
                assert_eq!(nested, calls.len() - 1);
                let finished = calls.pop().expect("completed macro");
                let value = finished.cache[&body].clone();
                memo.insert((finished.definition, finished.args), value.clone());
                calls[call].cache.insert(node, value);
            }
        }
    }
    let value = calls[0].cache[&root].clone();
    memo.insert(root_key, value.clone());
    Ok(value)
}
